/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Balog–Szemerédi–Gowers for finite sets, with the graph refinement

Source: O'Regan–Shmerkin–Wang (arXiv:2511.21656), Proposition 2.5, citing Tao–Vu, *Additive
Combinatorics*, Theorem 2.29 and Exercise 6.4.10. The source gives no proof; this file proves the
finite form with explicit constants.

* `exists_paths` (Gowers' paths-of-length-three lemma, Tao–Vu Lemma 6.19 style): for a bipartite
  graph `G ⊆ A × B` of density `α`, there are `A' ⊆ A`, `B' ⊆ B` with `|A'| ≥ α|A|/6`,
  `|B'| ≥ α|B|/4`, `|G ∩ (A' × B')| ≥ α²|A||B|/24`, and at least `α⁵|A||B|/12288` paths
  `a – b' – a' – b` in `G` between any `a ∈ A'` and `b ∈ B'`.
* `bsg`: if moreover `|A||B| ≤ K|G|`, then `|A' + B'| |A| |B| ≤ 12288 K⁵ |S|³` where
  `S = {a + b : (a,b) ∈ G}`.
-/

open Finset
open scoped Pointwise

namespace Kolmogorov.PointToSet

noncomputable section

section Graph

variable {β γ : Type*}

/-- Counting a filtered Cartesian product by its rows, used in the proof of
O'Regan–Shmerkin–Wang, arXiv:2511.21656, Proposition 2.5. -/
theorem card_filter_product (A : Finset β) (B : Finset γ) (p : β × γ → Prop) [DecidablePred p] :
    ((A ×ˢ B).filter p).card = ∑ a ∈ A, (B.filter fun b => p (a, b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

/-- The row and column counts of a finite bipartite relation agree
(O'Regan–Shmerkin–Wang, arXiv:2511.21656, Proposition 2.5). -/
theorem sum_card_filter_comm (A : Finset β) (B : Finset γ) (r : β → γ → Prop)
    [∀ a b, Decidable (r a b)] :
    ∑ b ∈ B, (A.filter fun a => r a b).card = ∑ a ∈ A, (B.filter fun b => r a b).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem sum_filter_complement_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (p : ι → Prop) [DecidablePred p] (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x ∈ s, ¬ p x → f x ≤ c) :
    (∑ x ∈ s, f x) ≤ (∑ x ∈ s.filter p, f x) + (s.card : ℝ) * c := by
  have hsplit : (∑ x ∈ s.filter p, f x) + (∑ x ∈ s.filter (fun x => ¬ p x), f x) =
      ∑ x ∈ s, f x := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : p x <;> simp [hx]
  have hsmall : (∑ x ∈ s.filter (fun x => ¬ p x), f x) ≤ (s.card : ℝ) * c := by
    calc
      _ ≤ ∑ _x ∈ s.filter (fun x => ¬ p x), c :=
        sum_le_sum fun x hx => h x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      _ ≤ ∑ _x ∈ s, c :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hc
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  linarith only [hsplit, hsmall]

private theorem half_card_filter_of_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (p : ι → Prop) [DecidablePred p] (c : ℝ) (hc : 0 < c)
    (hf : ∀ x ∈ s, 0 ≤ f x)
    (hlarge : ∀ x ∈ s, ¬ p x → c ≤ f x)
    (hsum : (∑ x ∈ s, f x) ≤ ((s.card : ℝ) / 2) * c) :
    (s.card : ℝ) / 2 ≤ (s.filter p).card := by
  let R := s.filter fun x => ¬ p x
  have hR : (R.card : ℝ) * c ≤ (s.card : ℝ) / 2 * c := by
    calc
      _ = ∑ _x ∈ R, c := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ R, f x :=
        sum_le_sum fun x hx => hlarge x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      _ ≤ ∑ x ∈ s, f x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hf x hx
      _ ≤ _ := hsum
  have hRcard : (R.card : ℝ) ≤ (s.card : ℝ) / 2 :=
    le_of_mul_le_mul_right hR hc
  have hsplit : ((s.filter p).card : ℝ) + R.card = s.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := s) p)
  linarith only [hsplit, hRcard]

-- Averaging the square of a degree with a penalty for bad ordered pairs.
private theorem exists_large_neighborhood {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (f Y : ι → ℝ) (α nA : ℝ) (hα : 0 < α) (hnA : 0 < nA)
    (hf : ∀ b ∈ B, 0 ≤ f b) (hY : ∀ b ∈ B, 0 ≤ Y b)
    (hdeg : α * nA * B.card / 2 ≤ ∑ b ∈ B, f b)
    (hbad : (∑ b ∈ B, Y b) ≤ nA ^ 2 * (α ^ 3 * B.card / 256)) :
    ∃ b ∈ B, α * nA / 3 ≤ f b ∧ Y b ≤ α * (f b) ^ 2 / 32 := by
  have hBpos : 0 < (B.card : ℝ) := by
    exact_mod_cast (card_pos.mpr hB)
  have hCS : (α * nA * B.card / 2) ^ 2 ≤ (B.card : ℝ) * ∑ b ∈ B, (f b) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hdeg 2).trans
      (sq_sum_le_card_mul_sum_sq (s := B) (f := f))
  have hsquares : α ^ 2 * nA ^ 2 * B.card / 4 ≤ ∑ b ∈ B, (f b) ^ 2 := by
    apply le_of_mul_le_mul_left ?_ hBpos
    calc
      (B.card : ℝ) * (α ^ 2 * nA ^ 2 * B.card / 4) =
          (α * nA * B.card / 2) ^ 2 := by ring
      _ ≤ _ := hCS
  let lam : ℝ := 32 / α
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have hpenalty : lam * (∑ b ∈ B, Y b) ≤ α ^ 2 * nA ^ 2 * B.card / 8 := by
    calc
      _ ≤ lam * (nA ^ 2 * (α ^ 3 * B.card / 256)) :=
        mul_le_mul_of_nonneg_left hbad hlam
      _ = _ := by dsimp [lam]; field_simp [ne_of_gt hα]; ring
  have hpick : (∑ _b ∈ B, α ^ 2 * nA ^ 2 / 8) ≤
      ∑ b ∈ B, ((f b) ^ 2 - lam * Y b) := by
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
    linarith only [hsquares, hpenalty]
  obtain ⟨b, hb, hbval⟩ : ∃ b ∈ B, α ^ 2 * nA ^ 2 / 8 ≤ (f b) ^ 2 - lam * Y b := by
    by_contra h
    have hlt : ∀ b ∈ B, (f b) ^ 2 - lam * Y b < α ^ 2 * nA ^ 2 / 8 := by
      intro b hb
      exact lt_of_not_ge fun he => h ⟨b, hb, he⟩
    exact (not_lt_of_ge hpick) (sum_lt_sum_of_nonempty hB hlt)
  have hnn : 0 ≤ lam * Y b := mul_nonneg hlam (hY b hb)
  have hsq : α ^ 2 * nA ^ 2 / 8 ≤ (f b) ^ 2 := by linarith only [hbval, hnn]
  have hcard : α * nA / 3 ≤ f b := by
    by_contra! hlt
    have hstrict : (f b) ^ 2 < (α * nA / 3) ^ 2 := by
      have hpos : 0 < α * nA / 3 := by positivity
      have hadd : 0 < α * nA / 3 + f b := by
        linarith only [hpos, hf b hb]
      have hprod := mul_pos (sub_pos.mpr hlt) hadd
      nlinarith only [hprod]
    nlinarith only [hsq, hstrict, sq_nonneg (α * nA)]
  have hbound : lam * Y b ≤ (f b) ^ 2 := by
    have hzero : 0 ≤ α ^ 2 * nA ^ 2 / 8 := by positivity
    linarith only [hbval, hzero]
  dsimp [lam] at hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ hα] at hbound
  exact ⟨b, hb, hcard, by linarith only [hbound]⟩

variable [DecidableEq β] [DecidableEq γ]

private def rowDegree (B : Finset γ) (G : Finset (β × γ)) (a : β) : ℝ :=
  (B.filter fun b => (a, b) ∈ G).card

private def columnNeighbors (A : Finset β) (G : Finset (β × γ)) (b : γ) : Finset β :=
  A.filter fun a => (a, b) ∈ G

private def commonDegree (B : Finset γ) (G : Finset (β × γ)) (a a' : β) : ℝ :=
  (B.filter fun b => (a, b) ∈ G ∧ (a', b) ∈ G).card

private def badPairCount (N : Finset β) (bad : β → β → Prop) [DecidableRel bad] : ℝ :=
  ∑ a ∈ N, ((N.filter (bad a)).card : ℝ)

private theorem sum_column_degrees (A : Finset β) (B : Finset γ) (G : Finset (β × γ)) :
    (∑ b ∈ B, ((columnNeighbors A G b).card : ℝ)) = ∑ a ∈ A, rowDegree B G a := by
  unfold columnNeighbors rowDegree
  exact_mod_cast (sum_card_filter_comm A B (fun a b => (a, b) ∈ G))

private theorem graph_card_eq_sum (A : Finset β) (B : Finset γ) (G : Finset (β × γ))
    (hG : G ⊆ A ×ˢ B) : (G.card : ℝ) = ∑ a ∈ A, rowDegree B G a := by
  have he : G = (A ×ˢ B).filter (· ∈ G) := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => ⟨hG h, h⟩, fun h => h.2⟩
  calc
    (G.card : ℝ) = (((A ×ˢ B).filter (· ∈ G)).card : ℝ) := congrArg (fun s : Finset (β × γ) => (s.card : ℝ)) he
    _ = ∑ a ∈ A, rowDegree B G a := by
      unfold rowDegree
      exact_mod_cast (card_filter_product A B (· ∈ G))

private theorem bad_pair_count_eq (A : Finset β) (G : Finset (β × γ))
    (bad : β → β → Prop) [DecidableRel bad] (b : γ) :
    badPairCount (columnNeighbors A G b) bad =
      ∑ a ∈ A, ∑ a' ∈ A,
        (if bad a a' ∧ (a, b) ∈ G ∧ (a', b) ∈ G then (1 : ℝ) else 0) := by
  unfold badPairCount columnNeighbors
  simp only [filter_filter, Finset.natCast_card_filter, Finset.sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : (a, b) ∈ G
  · rw [ite_eq_left ha]
    refine sum_congr rfl fun a' _ => ?_
    by_cases ha' : (a', b) ∈ G <;> by_cases hab : bad a a' <;> simp [ha, ha', hab]
  · rw [ite_eq_right ha]
    symm
    exact sum_eq_zero fun a' _ => by simp [ha]

private theorem sum_bad_pairs (A : Finset β) (B : Finset γ) (G : Finset (β × γ))
    (bad : β → β → Prop) [DecidableRel bad] (t : ℝ) (ht : 0 ≤ t)
    (hbad : ∀ a ∈ A, ∀ a' ∈ A, bad a a' → commonDegree B G a a' ≤ t) :
    (∑ b ∈ B, badPairCount (columnNeighbors A G b) bad) ≤ (A.card : ℝ) ^ 2 * t := by
  calc
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ a' ∈ A,
        (if bad a a' ∧ (a, b) ∈ G ∧ (a', b) ∈ G then (1 : ℝ) else 0) :=
      sum_congr rfl fun b _ => bad_pair_count_eq A G bad b
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ a' ∈ A,
        (if bad a a' ∧ (a, b) ∈ G ∧ (a', b) ∈ G then (1 : ℝ) else 0) :=
      Finset.sum_comm
    _ = ∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B,
        (if bad a a' ∧ (a, b) ∈ G ∧ (a', b) ∈ G then (1 : ℝ) else 0) :=
      sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ a ∈ A, ∑ a' ∈ A, t := by
      refine sum_le_sum fun a ha => sum_le_sum fun a' ha' => ?_
      by_cases hh : bad a a'
      · simpa only [commonDegree, Finset.natCast_card_filter, hh, true_and] using
          hbad a ha a' ha' hh
      · simpa only [hh, false_and, ite_false, sum_const_zero] using ht
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

-- A dense set of rows with few bad neighbors inside a single neighborhood.
private theorem exists_dense_rows (A : Finset β) (B : Finset γ) (G : Finset (β × γ))
    (α : ℝ) (hα : 0 < α) (hA : A.Nonempty) (hB : B.Nonempty)
    (hGα : α * A.card * B.card ≤ G.card) (hG : G ⊆ A ×ˢ B)
    (bad : β → β → Prop) [DecidableRel bad]
    (hbad : ∀ a a', bad a a' → commonDegree B G a a' ≤ α ^ 3 * B.card / 256) :
    ∃ C ⊆ A, ∃ N : Finset β, C ⊆ N ∧
      α * A.card / 6 ≤ C.card ∧ (N.card : ℝ) ≤ 2 * C.card ∧
      (∀ a ∈ C, α * B.card / 2 ≤ rowDegree B G a) ∧
      ∀ a ∈ C, ((N.filter (bad a)).card : ℝ) ≤ α * N.card / 16 := by
  classical
  let A₁ := A.filter fun a => α * B.card / 2 ≤ rowDegree B G a
  have hA₁ : A₁ ⊆ A := filter_subset _ _
  have hApos : 0 < (A.card : ℝ) := by exact_mod_cast (card_pos.mpr hA)
  have hdeg : α * A.card * B.card / 2 ≤ ∑ a ∈ A₁, rowDegree B G a := by
    have htotal := hGα.trans_eq (graph_card_eq_sum A B G hG)
    have htrunc := sum_filter_complement_bound A (rowDegree B G)
      (fun a => α * B.card / 2 ≤ rowDegree B G a)
      (α * B.card / 2) (by positivity)
      (fun a _ ha => le_of_lt (lt_of_not_ge ha))
    change (∑ a ∈ A, rowDegree B G a) ≤
      (∑ a ∈ A₁, rowDegree B G a) + (A.card : ℝ) * (α * B.card / 2) at htrunc
    linarith only [htotal, htrunc]
  have hcols : α * A.card * B.card / 2 ≤
      ∑ b ∈ B, ((columnNeighbors A₁ G b).card : ℝ) := by
    rw [sum_column_degrees]
    exact hdeg
  have ht : 0 ≤ α ^ 3 * (B.card : ℝ) / 256 := by positivity
  have hAc : (A₁.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hA₁
  have hY : (∑ b ∈ B, badPairCount (columnNeighbors A₁ G b) bad) ≤
      (A.card : ℝ) ^ 2 * (α ^ 3 * B.card / 256) := by
    apply (sum_bad_pairs A₁ B G bad _ ht (fun a _ a' _ hh => hbad a a' hh)).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hAc 2) ht
  obtain ⟨b, _, hbcard, hbp⟩ := exists_large_neighborhood B hB
    (fun b => ((columnNeighbors A₁ G b).card : ℝ))
    (fun b => badPairCount (columnNeighbors A₁ G b) bad) α A.card hα hApos
    (fun _ _ => Nat.cast_nonneg _)
    (fun b _ => by unfold badPairCount; exact sum_nonneg fun _ _ => Nat.cast_nonneg _)
    hcols hY
  let N := columnNeighbors A₁ G b
  let C := N.filter fun a => ((N.filter (bad a)).card : ℝ) ≤ α * N.card / 16
  have hCN : C ⊆ N := filter_subset _ _
  have hNA₁ : N ⊆ A₁ := filter_subset _ _
  have hNpos : 0 < (N.card : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < α * (A.card : ℝ) / 3) hbcard
  have hsum : (∑ a ∈ N, ((N.filter (bad a)).card : ℝ)) ≤
      ((N.card : ℝ) / 2) * (α * N.card / 16) := by
    change badPairCount N bad ≤ _
    calc
      _ ≤ α * (N.card : ℝ) ^ 2 / 32 := hbp
      _ = _ := by ring
  have hhalf : (N.card : ℝ) / 2 ≤ C.card :=
    half_card_filter_of_sum N (fun a => ((N.filter (bad a)).card : ℝ))
      (fun a => ((N.filter (bad a)).card : ℝ) ≤ α * N.card / 16)
      (α * N.card / 16) (by positivity) (fun _ _ => Nat.cast_nonneg _)
      (fun a _ ha => le_of_lt (lt_of_not_ge ha)) hsum
  refine ⟨C, hCN.trans (hNA₁.trans hA₁), N, hCN, ?_, ?_, ?_, ?_⟩
  · linarith only [hhalf, hbcard]
  · linarith only [hhalf]
  · intro a ha
    exact (mem_filter.mp (hNA₁ (hCN ha))).2
  · intro a ha
    exact (mem_filter.mp ha).2

-- Count the three-edge walks once the two degrees and the bad-neighbor bound are known.
private theorem card_three_step_paths (A : Finset β) (B : Finset γ) (G : Finset (β × γ))
    (C N : Finset β) (hCA : C ⊆ A) (hCN : C ⊆ N)
    (α : ℝ) (hα : 0 < α) (hC : α * A.card / 6 ≤ C.card)
    (hN : (N.card : ℝ) ≤ 2 * C.card)
    (bad : β → β → Prop) [DecidableRel bad]
    (hcodeg : ∀ a a', ¬ bad a a' → α ^ 3 * B.card / 256 ≤ commonDegree B G a a')
    (a : β) (b : γ)
    (hbp : ((N.filter (bad a)).card : ℝ) ≤ α * N.card / 16)
    (hdb : α * C.card / 4 ≤ (columnNeighbors C G b).card) :
    α ^ 5 * A.card * B.card / 12288 ≤
      ((A ×ˢ B).filter fun q => (a, q.2) ∈ G ∧ q ∈ G ∧ (q.1, b) ∈ G).card := by
  let good := C.filter fun a' => (a', b) ∈ G ∧ ¬ bad a a'
  let t : ℝ := α ^ 3 * B.card / 256
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsub : columnNeighbors C G b ⊆ good ∪ N.filter (bad a) := by
    intro a' ha'
    have hh : a' ∈ C ∧ (a', b) ∈ G := mem_filter.mp ha'
    by_cases hb' : bad a a'
    · exact mem_union_right _ (mem_filter.mpr ⟨hCN hh.1, hb'⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hh.1, hh.2, hb'⟩)
  have hcount : ((columnNeighbors C G b).card : ℝ) ≤ good.card + (N.filter (bad a)).card := by
    exact_mod_cast ((card_le_card hsub).trans (card_union_le _ _))
  have hsmall : α * (N.card : ℝ) / 16 ≤ α * C.card / 8 := by
    have hm := mul_le_mul_of_nonneg_left hN hα.le
    linarith only [hm]
  have hgood : α * (C.card : ℝ) / 8 ≤ good.card := by
    linarith only [hcount, hdb, hbp, hsmall]
  have hscaled : α * (α * (A.card : ℝ) / 6) / 8 ≤ α * C.card / 8 := by
    have hm := mul_le_mul_of_nonneg_left hC hα.le
    linarith only [hm]
  rw [card_filter_product]
  simp only [Nat.cast_sum]
  calc
    α ^ 5 * (A.card : ℝ) * B.card / 12288 =
        (α * (α * A.card / 6) / 8) * t := by dsimp [t]; ring
    _ ≤ (α * C.card / 8) * t := mul_le_mul_of_nonneg_right hscaled ht
    _ ≤ (good.card : ℝ) * t := mul_le_mul_of_nonneg_right hgood ht
    _ = ∑ _a' ∈ good, t := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a' ∈ good,
        ((B.filter fun b' => (a, b') ∈ G ∧ (a', b') ∈ G ∧ (a', b) ∈ G).card : ℝ) := by
      refine sum_le_sum fun a' ha' => ?_
      have hh : a' ∈ C ∧ ((a', b) ∈ G ∧ ¬ bad a a') := mem_filter.mp ha'
      have he : (B.filter fun b' => (a, b') ∈ G ∧ (a', b') ∈ G ∧ (a', b) ∈ G) =
          B.filter fun b' => (a, b') ∈ G ∧ (a', b') ∈ G := by
        ext b'
        simp only [mem_filter, hh.2.1, and_true]
      rw [he]
      exact hcodeg a a' hh.2.2
    _ ≤ ∑ a' ∈ A,
        ((B.filter fun b' => (a, b') ∈ G ∧ (a', b') ∈ G ∧ (a', b) ∈ G).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hCA)
        fun _ _ _ => Nat.cast_nonneg _

private theorem exists_dense_columns (A : Finset β) (B : Finset γ) (G : Finset (β × γ))
    (C N : Finset β) (hCA : C ⊆ A) (hCN : C ⊆ N)
    (α : ℝ) (hα : 0 < α) (hCpos : 0 < (C.card : ℝ))
    (hC : α * A.card / 6 ≤ C.card)
    (hN : (N.card : ℝ) ≤ 2 * C.card)
    (hdeg : ∀ a ∈ C, α * B.card / 2 ≤ rowDegree B G a)
    (bad : β → β → Prop) [DecidableRel bad]
    (hcodeg : ∀ a a', ¬ bad a a' → α ^ 3 * B.card / 256 ≤ commonDegree B G a a')
    (hbp : ∀ a ∈ C, ((N.filter (bad a)).card : ℝ) ≤ α * N.card / 16) :
    ∃ D ⊆ B, α * B.card / 4 ≤ D.card ∧
      α ^ 2 * A.card * B.card / 24 ≤ (G.filter fun p => p.1 ∈ C ∧ p.2 ∈ D).card ∧
      ∀ a ∈ C, ∀ b ∈ D, α ^ 5 * A.card * B.card / 12288 ≤
        ((A ×ˢ B).filter fun q => (a, q.2) ∈ G ∧ q ∈ G ∧ (q.1, b) ∈ G).card := by
  classical
  let d : γ → ℝ := fun b => ((columnNeighbors C G b).card : ℝ)
  let D := B.filter fun b => α * C.card / 4 ≤ d b
  have hDB : D ⊆ B := filter_subset _ _
  have htotal : α * (C.card : ℝ) * B.card / 2 ≤ ∑ b ∈ B, d b := by
    calc
      _ = ∑ _a ∈ C, α * (B.card : ℝ) / 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ C, rowDegree B G a := sum_le_sum hdeg
      _ = _ := (sum_column_degrees C B G).symm
  have he : α * (C.card : ℝ) * B.card / 4 ≤ ∑ b ∈ D, d b := by
    have htrunc := sum_filter_complement_bound B d (fun b => α * C.card / 4 ≤ d b)
      (α * C.card / 4) (by positivity) (fun b _ hb => le_of_lt (lt_of_not_ge hb))
    change (∑ b ∈ B, d b) ≤ (∑ b ∈ D, d b) + (B.card : ℝ) * (α * C.card / 4) at htrunc
    linarith only [htotal, htrunc]
  have hupper : (∑ b ∈ D, d b) ≤ (D.card : ℝ) * C.card := by
    calc
      _ ≤ ∑ _b ∈ D, (C.card : ℝ) := by
        refine sum_le_sum fun b _ => ?_
        change ((C.filter fun a => (a, b) ∈ G).card : ℝ) ≤ C.card
        exact_mod_cast card_filter_le C (fun a => (a, b) ∈ G)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hDcard : α * (B.card : ℝ) / 4 ≤ D.card := by
    apply le_of_mul_le_mul_right ?_ hCpos
    calc
      (α * (B.card : ℝ) / 4) * C.card = α * C.card * B.card / 4 := by ring
      _ ≤ _ := he.trans hupper
  have hGC : ((G.filter fun p => p.1 ∈ C ∧ p.2 ∈ D).card : ℝ) = ∑ b ∈ D, d b := by
    have heq : G.filter (fun p => p.1 ∈ C ∧ p.2 ∈ D) =
        (C ×ˢ D).filter (· ∈ G) := by
      ext p
      simp only [mem_filter, mem_product]
      tauto
    rw [heq, card_filter_product]
    simp only [Nat.cast_sum]
    exact (sum_column_degrees C D G).symm
  refine ⟨D, hDB, hDcard, ?_, ?_⟩
  · rw [hGC]
    calc
      α ^ 2 * (A.card : ℝ) * B.card / 24 = (α * A.card / 6) * (α * B.card / 4) := by ring
      _ ≤ (C.card : ℝ) * (α * B.card / 4) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = α * C.card * B.card / 4 := by ring
      _ ≤ _ := he
  · intro a ha b hb
    exact card_three_step_paths A B G C N hCA hCN α hα hC hN bad hcodeg a b
      (hbp a ha) (mem_filter.mp hb).2

/-- **Paths of length three** (Gowers; Tao–Vu Lemma 6.19 form, with the edge refinement,
as used in O'Regan–Shmerkin–Wang, arXiv:2511.21656, Proposition 2.5). -/
theorem exists_paths (A : Finset β) (B : Finset γ) (G : Finset (β × γ)) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hGα : α * A.card * B.card ≤ G.card) (hG : G ⊆ A ×ˢ B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, α * A.card / 6 ≤ A'.card ∧ α * B.card / 4 ≤ B'.card ∧
      α ^ 2 * A.card * B.card / 24 ≤ (G.filter fun p => p.1 ∈ A' ∧ p.2 ∈ B').card ∧
      ∀ a ∈ A', ∀ b ∈ B', α ^ 5 * A.card * B.card / 12288 ≤
        ((A ×ˢ B).filter fun q => (a, q.2) ∈ G ∧ q ∈ G ∧ (q.1, b) ∈ G).card := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · let bad : β → β → Prop := fun a a' => commonDegree B G a a' < α ^ 3 * B.card / 256
      have hbad : ∀ a a', bad a a' → commonDegree B G a a' ≤ α ^ 3 * B.card / 256 :=
        fun _ _ h => le_of_lt h
      have hcodeg : ∀ a a', ¬ bad a a' → α ^ 3 * B.card / 256 ≤ commonDegree B G a a' :=
        fun _ _ h => le_of_not_gt h
      obtain ⟨C, hCA, N, hCN, hC, hN, hdeg, hbp⟩ :=
        exists_dense_rows A B G α hα hA hB hGα hG bad hbad
      have hApos : 0 < (A.card : ℝ) := by exact_mod_cast (card_pos.mpr hA)
      have hCpos : 0 < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hC
      obtain ⟨D, hDB, hD, he, hp⟩ :=
        exists_dense_columns A B G C N hCA hCN α hα hCpos hC hN hdeg bad hcodeg hbp
      exact ⟨C, hCA, D, hDB, hC, hD, he, hp⟩
    · have hB0 : B = ∅ := not_nonempty_iff_eq_empty.mp hB
      subst B
      refine ⟨A, subset_refl _, ∅, subset_refl _, ?_, ?_, ?_, ?_⟩
      · have hh := mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg A.card)
        linarith only [hh, (Nat.cast_nonneg A.card : 0 ≤ (A.card : ℝ))]
      · simp
      · simp
      · intro _ _ b hb
        simp at hb
  · have hA0 : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    subst A
    refine ⟨∅, subset_refl _, B, subset_refl _, ?_, ?_, ?_, ?_⟩
    · simp
    · have hh := mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg B.card)
      linarith only [hh, (Nat.cast_nonneg B.card : 0 ≤ (B.card : ℝ))]
    · simp
    · intro a ha _ _
      simp at ha

end Graph

section Additive

variable {α : Type*} [AddCommGroup α] [DecidableEq α]

private theorem sumset_card_mul_le_of_paths (A B C D : Finset α) (G : Finset (α × α))
    (c : ℝ) (hpaths : ∀ a ∈ C, ∀ b ∈ D, c ≤
      ((A ×ˢ B).filter fun q => (a, q.2) ∈ G ∧ q ∈ G ∧ (q.1, b) ∈ G).card) :
    ((C + D).card : ℝ) * c ≤ ((G.image fun p => p.1 + p.2).card : ℝ) ^ 3 := by
  classical
  let S := G.image fun p => p.1 + p.2
  have hrep : ∀ s ∈ C + D, ∃ r : α × α, r.1 ∈ C ∧ r.2 ∈ D ∧ r.1 + r.2 = s := by
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
    exact ⟨(x, y), hx, hy, rfl⟩
  choose! rep hrepA hrepB hrepS using hrep
  let P : α × α → Finset (α × α) := fun r =>
    (A ×ˢ B).filter fun q => (r.1, q.2) ∈ G ∧ q ∈ G ∧ (q.1, r.2) ∈ G
  let T := ((C + D) ×ˢ (A ×ˢ B)).filter fun z => z.2 ∈ P (rep z.1)
  have hT : (T.card : ℝ) = ∑ s ∈ C + D, ((P (rep s)).card : ℝ) := by
    change (((((C + D) ×ˢ (A ×ˢ B)).filter fun z => z.2 ∈ P (rep z.1)).card) : ℝ) = _
    rw [card_filter_product]
    simp only [Nat.cast_sum]
    refine sum_congr rfl fun s _ => ?_
    have he : ((A ×ˢ B).filter fun q => q ∈ P (rep s)) = P (rep s) := by
      ext q
      simp only [P, mem_filter]
      tauto
    rw [he]
  have hlow : ((C + D).card : ℝ) * c ≤ T.card := by
    calc
      _ = ∑ _s ∈ C + D, c := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ C + D, ((P (rep s)).card : ℝ) :=
        sum_le_sum fun s hs => hpaths _ (hrepA s hs) _ (hrepB s hs)
      _ = _ := hT.symm
  have hup : T.card ≤ (S ×ˢ (S ×ˢ S)).card := by
    refine card_le_card_of_injOn
      (fun z => ((rep z.1).1 + z.2.2, z.2.1 + z.2.2, z.2.1 + (rep z.1).2)) ?_ ?_
    · intro z hz
      change z ∈ T at hz
      have hp : z.2 ∈ P (rep z.1) := (mem_filter.mp hz).2
      change z.2 ∈ (A ×ˢ B).filter
        (fun q => ((rep z.1).1, q.2) ∈ G ∧ q ∈ G ∧ (q.1, (rep z.1).2) ∈ G) at hp
      obtain ⟨g₁, g₂, g₃⟩ := (mem_filter.mp hp).2
      change ((rep z.1).1 + z.2.2, z.2.1 + z.2.2, z.2.1 + (rep z.1).2) ∈ S ×ˢ (S ×ˢ S)
      exact mem_product.mpr ⟨mem_image_of_mem _ g₁,
        mem_product.mpr ⟨mem_image_of_mem _ g₂, mem_image_of_mem _ g₃⟩⟩
    · intro z hz w hw hzw
      change z ∈ T at hz
      change w ∈ T at hw
      have hzS : z.1 ∈ C + D := (mem_product.mp (mem_filter.mp hz).1).1
      have hwS : w.1 ∈ C + D := (mem_product.mp (mem_filter.mp hw).1).1
      change ((rep z.1).1 + z.2.2, z.2.1 + z.2.2, z.2.1 + (rep z.1).2) =
        ((rep w.1).1 + w.2.2, w.2.1 + w.2.2, w.2.1 + (rep w.1).2) at hzw
      simp only [Prod.mk.injEq] at hzw
      obtain ⟨e₁, e₂, e₃⟩ := hzw
      have hs : z.1 = w.1 := by
        calc
          z.1 = (rep z.1).1 + (rep z.1).2 := (hrepS z.1 hzS).symm
          _ = ((rep z.1).1 + z.2.2) - (z.2.1 + z.2.2) + (z.2.1 + (rep z.1).2) := by abel
          _ = ((rep w.1).1 + w.2.2) - (w.2.1 + w.2.2) + (w.2.1 + (rep w.1).2) := by
            rw [e₁, e₂, e₃]
          _ = (rep w.1).1 + (rep w.1).2 := by abel
          _ = w.1 := hrepS w.1 hwS
      have hq₂ : z.2.2 = w.2.2 := by rw [hs] at e₁; exact add_left_cancel e₁
      have hq₁ : z.2.1 = w.2.1 := by rw [hs] at e₃; exact add_right_cancel e₃
      exact Prod.ext hs (Prod.ext hq₁ hq₂)
  have hupR : (T.card : ℝ) ≤ ((S ×ˢ (S ×ˢ S)).card : ℝ) := by exact_mod_cast hup
  have hS3 : ((S ×ˢ (S ×ˢ S)).card : ℝ) = (S.card : ℝ) ^ 3 := by
    simp only [card_product, Nat.cast_mul]
    ring
  exact hlow.trans (hupR.trans_eq hS3)

/-- **Balog–Szemerédi–Gowers** (finite, with explicit constants and the edge refinement;
O'Regan–Shmerkin–Wang, arXiv:2511.21656, Proposition 2.5, citing Tao–Vu, Theorem 2.29
and Exercise 6.4.10). If G is a bipartite subgraph with |A||B| ≤ K|G|, there are subsets
of the stated sizes retaining at least |A||B|/(24K²) edges and having the stated sumset bound. -/
theorem bsg (A B : Finset α) (G : Finset (α × α)) (hG : G ⊆ A ×ˢ B) {K : ℝ} (hK : 1 ≤ K)
    (hGK : (A.card : ℝ) * B.card ≤ K * G.card) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (A.card : ℝ) ≤ 6 * K * A'.card ∧ (B.card : ℝ) ≤ 4 * K * B'.card ∧
      (A.card : ℝ) * B.card ≤ 24 * K ^ 2 * (G.filter fun p => p.1 ∈ A' ∧ p.2 ∈ B').card ∧
      ((A' + B').card : ℝ) * (A.card * B.card) ≤
        12288 * K ^ 5 * ((G.image fun p => p.1 + p.2).card : ℝ) ^ 3 := by
  classical
  have hK0 : 0 < K := by linarith only [hK]
  let a₀ : ℝ := 1 / K
  have ha₀0 : 0 < a₀ := by dsimp [a₀]; positivity
  have ha₀1 : a₀ ≤ 1 := (div_le_one hK0).mpr hK
  have hGα : a₀ * A.card * B.card ≤ G.card := by
    calc
      _ = ((A.card : ℝ) * B.card) / K := by dsimp [a₀]; ring
      _ ≤ _ := (div_le_iff₀ hK0).mpr (by rwa [mul_comm (G.card : ℝ) K])
  obtain ⟨A', hA', B', hB', h1, h2, h3, h4⟩ := exists_paths A B G ha₀0 ha₀1 hGα hG
  have hKa : K * a₀ = 1 := by dsimp [a₀]; field_simp [ne_of_gt hK0]
  refine ⟨A', hA', B', hB', ?_, ?_, ?_, ?_⟩
  · calc
      (A.card : ℝ) = 6 * K * (a₀ * A.card / 6) := by
        rw [show 6 * K * (a₀ * A.card / 6) = (K * a₀) * A.card by ring, hKa, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · calc
      (B.card : ℝ) = 4 * K * (a₀ * B.card / 4) := by
        rw [show 4 * K * (a₀ * B.card / 4) = (K * a₀) * B.card by ring, hKa, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · calc
      (A.card : ℝ) * B.card = 24 * K ^ 2 * (a₀ ^ 2 * A.card * B.card / 24) := by
        rw [show 24 * K ^ 2 * (a₀ ^ 2 * A.card * B.card / 24) =
          (K * a₀) ^ 2 * (A.card * B.card) by ring, hKa, one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · let S := G.image fun p => p.1 + p.2
    have hsum : ((A' + B').card : ℝ) * (a₀ ^ 5 * A.card * B.card / 12288) ≤ (S.card : ℝ) ^ 3 :=
      sumset_card_mul_le_of_paths A B A' B' G _ h4
    have hK5 : K ^ 5 * a₀ ^ 5 = 1 := by rw [← mul_pow, hKa, one_pow]
    have hkey : ((A' + B').card : ℝ) * (A.card * B.card) * a₀ ^ 5 ≤
        12288 * (S.card : ℝ) ^ 3 := by
      calc
        _ = 12288 * (((A' + B').card : ℝ) * (a₀ ^ 5 * A.card * B.card / 12288)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)
    calc
      ((A' + B').card : ℝ) * (A.card * B.card) =
          K ^ 5 * (((A' + B').card : ℝ) * (A.card * B.card) * a₀ ^ 5) := by
        rw [show K ^ 5 * (((A' + B').card : ℝ) * (A.card * B.card) * a₀ ^ 5) =
          (K ^ 5 * a₀ ^ 5) * (((A' + B').card : ℝ) * (A.card * B.card)) by ring, hK5, one_mul]
      _ ≤ K ^ 5 * (12288 * (S.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by ring

end Additive

end

end Kolmogorov.PointToSet
