/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSIncidenceCount

/-!
# Orponen–Shmerkin, §4: thick tubes and coarse squares

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, §4 (the covering of a δ-configuration by Δ-tubes,
Proposition 4.1). In the dyadic encoding of `OSDualTubes`, the Δ-square (`Δ = 2⁻ᵐ`) containing a
δ-square `p` and the Δ-tube containing a δ-tube `T` are both the `m`-level dyadic ancestors.

* `osMeets_ancestor`: incidence passes to ancestors.
* `OSUnitCell_ancestor`, `OSSlopeOK_ancestor`: the normalizations pass to ancestors.
* `osAnc_comp`: ancestors compose.
* `nonconc_image_of_fibre`: if every fibre of `F ⊆ S` over its ancestor set `A` has between `N` and
  `2N` elements, then `A` inherits nonconcentration with constant `2 C |S| / |F|`.
* `exists_dyadic_fibre_class`: the dyadic pigeonhole on fibre sizes.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The `m`-level ancestor in the `OSDualTubes` encoding. -/
abbrev osAnc (m n : ℕ) (a : ℤ × ℤ) : ℤ × ℤ := dyadicAncestor m n a

theorem osAnc_eq (m n : ℕ) (a : ℤ × ℤ) :
    osAnc m n a = (a.1 / 2 ^ (n - m), a.2 / 2 ^ (n - m)) := os_dyadicAncestor_eq a

theorem osAnc_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (a : ℤ × ℤ) :
    osAnc l m (osAnc m n a) = osAnc l n a := by
  simp only [osAnc_eq]
  have e : n - l = (n - m) + (m - l) := by omega
  rw [e, pow_add, Int.ediv_ediv_of_nonneg (by positivity),
    Int.ediv_ediv_of_nonneg (by positivity)]

/-- Integer floor division: `⌊x/K⌋ ≤ x/K` and `x + 1 ≤ (⌊x/K⌋ + 1) K`. -/
theorem ediv_real_bounds {K x : ℤ} (hK : 0 < K) :
    ((x / K : ℤ) : ℝ) * K ≤ x ∧ (x : ℝ) + 1 ≤ (((x / K : ℤ) : ℝ) + 1) * K := by
  have h1 := Int.ediv_mul_le x hK.ne'
  have h2 := Int.lt_ediv_add_one_mul_self x hK
  constructor
  · exact_mod_cast h1
  · have : x + 1 ≤ (x / K + 1) * K := by omega
    exact_mod_cast this

theorem side_eq_side_div {m n : ℕ} (hmn : m ≤ n) :
    FrostmanDyadic.side m = FrostmanDyadic.side n * (2 : ℝ) ^ (n - m) := by
  have := side_eq_mul_two_pow (n := n) (k := n - m) (by omega)
  rw [show n - (n - m) = m by omega] at this; exact this

/-- **Incidence passes to the coarse scale.** -/
theorem osMeets_ancestor {m n : ℕ} (hmn : m ≤ n) {p T : ℤ × ℤ} (h : osMeets n p T) :
    osMeets m (osAnc m n p) (osAnc m n T) := by
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hy1, hy2⟩ := h
  set K : ℤ := 2 ^ (n - m) with hKdef
  have hK : 0 < K := by positivity
  have hKr : (K : ℝ) = (2 : ℝ) ^ (n - m) := by simp [hKdef]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsd : FrostmanDyadic.side m = FrostmanDyadic.side n * K := by
    rw [hKr]; exact side_eq_side_div hmn
  have hsn := FrostmanDyadic.side_pos n
  simp only [osAnc_eq, ← hKdef]
  obtain ⟨p1a, p1b⟩ := ediv_real_bounds (x := p.1) hK
  obtain ⟨p2a, p2b⟩ := ediv_real_bounds (x := p.2) hK
  obtain ⟨t1a, t1b⟩ := ediv_real_bounds (x := T.1) hK
  obtain ⟨t2a, t2b⟩ := ediv_real_bounds (x := T.2) hK
  refine ⟨X / K, a, B / K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hKpos]; linarith
  · rw [div_lt_iff₀ hKpos]; linarith
  · rw [hsd]; nlinarith [mul_le_mul_of_nonneg_right t1a hsn.le]
  · rw [hsd]
    have : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n ≤
        (((T.1 / K : ℤ) : ℝ) + 1) * K * FrostmanDyadic.side n :=
      mul_le_mul_of_nonneg_right t1b hsn.le
    nlinarith
  · rw [le_div_iff₀ hKpos]; linarith
  · rw [div_lt_iff₀ hKpos]; linarith
  · have : a * (X / K) + B / K = (a * X + B) / K := by field_simp
    rw [this, le_div_iff₀ hKpos]; linarith
  · have : a * (X / K) + B / K = (a * X + B) / K := by field_simp
    rw [this, div_lt_iff₀ hKpos]; linarith

theorem OSUnitCell_ancestor {m n : ℕ} (hmn : m ≤ n) {p : ℤ × ℤ} (h : OSUnitCell n p) :
    OSUnitCell m (osAnc m n p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [osAnc_eq]
  have hK : (0 : ℤ) < 2 ^ (n - m) := by positivity
  have e : (2 : ℤ) ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add]; congr 1; omega
  refine ⟨Int.ediv_nonneg h1 hK.le, ?_, Int.ediv_nonneg h3 hK.le, ?_⟩
  · rw [Int.ediv_lt_iff_lt_mul hK, ← e]; exact h2
  · rw [Int.ediv_lt_iff_lt_mul hK, ← e]; exact h4

theorem OSSlopeOK_ancestor {m n : ℕ} (hmn : m ≤ n) {T : ℤ × ℤ} (h : OSSlopeOK n T) :
    OSSlopeOK m (osAnc m n T) := by
  obtain ⟨h1, h2⟩ := h
  rw [osAnc_eq]
  have hK : (0 : ℤ) < 2 ^ (n - m) := by positivity
  have e : (2 : ℤ) ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add]; congr 1; omega
  constructor
  · rw [Int.le_ediv_iff_mul_le hK, neg_mul, ← e]; exact h1
  · rw [Int.ediv_lt_iff_lt_mul hK, ← e]; exact h2

/-- Descendants at level `l` of the ancestor image `A = osAnc m n '' F`, counted with fibre weights. -/
theorem card_desc_image_mul_le {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (F : Finset (ℤ × ℤ))
    {N : ℕ} (hN : ∀ U ∈ F.image (osAnc m n), N ≤ (F.filter (fun T => osAnc m n T = U)).card)
    (Q : ℤ × ℤ) :
    (dyadicDescendants l m (F.image (osAnc m n)) Q).card * N ≤
      (dyadicDescendants l n F Q).card := by
  classical
  set A := F.image (osAnc m n)
  set D := dyadicDescendants l m A Q
  calc D.card * N = ∑ _U ∈ D, N := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ U ∈ D, (F.filter (fun T => osAnc m n T = U)).card :=
        sum_le_sum fun U hU => hN U (mem_filter.mp hU).1
    _ = (D.biUnion fun U => F.filter (fun T => osAnc m n T = U)).card := by
        rw [card_biUnion]
        intro U _ V _ hUV
        exact disjoint_filter.mpr fun T _ h1 h2 => hUV (h1.symm.trans h2)
    _ ≤ (dyadicDescendants l n F Q).card := by
        apply card_le_card
        intro T hT
        simp only [mem_biUnion, mem_filter] at hT
        obtain ⟨U, hU, hTF, hTU⟩ := hT
        simp only [D, dyadicDescendants, mem_filter] at hU
        simp only [dyadicDescendants, mem_filter]
        refine ⟨hTF, ?_⟩
        have := osAnc_comp hlm hmn T
        simp only [osAnc] at this hTU
        rw [← this, hTU, hU.2]

/-- **Nonconcentration of thick tubes from uniform fibres.** -/
theorem nonconc_image_of_fibre {m n : ℕ} (hmn : m ≤ n) {s C : ℝ} {S F : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C S) (hFS : F ⊆ S) (hF : F.Nonempty) {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ U ∈ F.image (osAnc m n), N ≤ (F.filter (fun T => osAnc m n T = U)).card)
    (hN2 : ∀ U ∈ F.image (osAnc m n), (F.filter (fun T => osAnc m n T = U)).card ≤ 2 * N) :
    IsDyadicNonconcentrated m s (2 * C * S.card / F.card) (F.image (osAnc m n)) := by
  classical
  set A := F.image (osAnc m n)
  obtain ⟨_, hs, hC, hcount⟩ := hS
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  -- `|F| ≤ 2N|A|`
  have hFA : (F.card : ℝ) ≤ 2 * N * A.card := by
    have : F.card ≤ ∑ U ∈ A, (F.filter (fun T => osAnc m n T = U)).card := by
      rw [← card_biUnion (fun U _ V _ hUV => disjoint_filter.mpr fun T _ h1 h2 =>
        hUV (h1.symm.trans h2))]
      apply card_le_card
      intro T hT; simp only [mem_biUnion, mem_filter]
      exact ⟨osAnc m n T, mem_image_of_mem _ hT, hT, rfl⟩
    have h2 : ∑ U ∈ A, (F.filter (fun T => osAnc m n T = U)).card ≤ ∑ _U ∈ A, 2 * N :=
      sum_le_sum hN2
    rw [sum_const, smul_eq_mul] at h2
    have : F.card ≤ A.card * (2 * N) := this.trans h2
    have : (F.card : ℝ) ≤ A.card * (2 * N) := by exact_mod_cast this
    linarith
  refine ⟨hF.image _, hs, by positivity, fun l hl Q => ?_⟩
  have h1 := card_desc_image_mul_le hl hmn F hN Q
  have h2 : ((dyadicDescendants l n F Q).card : ℝ) ≤ (dyadicDescendants l n S Q).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hFS)
  have h3 := hcount l (hl.trans hmn) Q
  have h1' : ((dyadicDescendants l m A Q).card : ℝ) * N ≤ (dyadicDescendants l n F Q).card := by
    exact_mod_cast h1
  have hsp : 0 ≤ (FrostmanDyadic.side l) ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le _
  -- `|D| ≤ C side^s |S| / N` and `1/N ≤ 2|A|/|F|`
  have hD : ((dyadicDescendants l m A Q).card : ℝ) ≤ C * (FrostmanDyadic.side l) ^ s * S.card / N := by
    rw [le_div_iff₀ hNpos]; linarith
  refine hD.trans ?_
  rw [div_le_iff₀ hNpos]
  have e : 2 * C * S.card / F.card * (FrostmanDyadic.side l) ^ s * A.card * N =
      (C * (FrostmanDyadic.side l) ^ s * S.card) * (2 * N * A.card / F.card) := by
    field_simp
  have hge : (1 : ℝ) ≤ 2 * N * A.card / F.card := by rw [le_div_iff₀ hFpos]; linarith
  have h0 : 0 ≤ C * (FrostmanDyadic.side l) ^ s * S.card := by positivity
  have := mul_le_mul_of_nonneg_left hge h0
  simp only [A] at e ⊢
  linarith

/-- **Dyadic pigeonhole on fibre sizes.** For a map `f` on a nonempty finite set `S`, some dyadic
class `S_j = {x ∈ S : 2^j ≤ |fibre(f x)| < 2^{j+1}}` keeps a `1/(log₂|S| + 1)` fraction of `S`; inside it,
every fibre is a full fibre of `S`. -/
theorem exists_dyadic_fibre_class {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (f : α → β) :
    ∃ j : ℕ, j ≤ Nat.log 2 S.card ∧
      S.card ≤ (Nat.log 2 S.card + 1) *
        (S.filter fun x => 2 ^ j ≤ (S.filter fun y => f y = f x).card ∧
          (S.filter fun y => f y = f x).card < 2 ^ (j + 1)).card := by
  set L := Nat.log 2 S.card
  set w : α → ℕ := fun x => Nat.log 2 (S.filter fun y => f y = f x).card
  have hcls : ∀ x ∈ S, ∀ j, (2 ^ j ≤ (S.filter fun y => f y = f x).card ∧
      (S.filter fun y => f y = f x).card < 2 ^ (j + 1)) ↔ w x = j := by
    intro x hx j
    have hpos : (S.filter fun y => f y = f x).card ≠ 0 :=
      (card_pos.mpr ⟨x, mem_filter.mpr (⟨hx, rfl⟩ : x ∈ S ∧ f x = f x)⟩).ne'
    simp only [w]
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hpos⟩)]
  have hw : ∀ x ∈ S, w x ∈ range (L + 1) := by
    intro x hx
    simp only [mem_range, w]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (card_le_card (filter_subset _ _)))
  have hsum : S.card = ∑ j ∈ range (L + 1), (S.filter fun x => w x = j).card :=
    card_eq_sum_card_fiberwise hw
  by_contra hcon
  push Not at hcon
  have : ∑ j ∈ range (L + 1), (L + 1) * (S.filter fun x => w x = j).card <
      ∑ _j ∈ range (L + 1), S.card := by
    apply sum_lt_sum_of_nonempty (by simp)
    intro j hj
    have hj' : j ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have e : (S.filter fun x => 2 ^ j ≤ (S.filter fun y => f y = f x).card ∧
        (S.filter fun y => f y = f x).card < 2 ^ (j + 1)) = S.filter fun x => w x = j :=
      filter_congr fun x hx => hcls x hx j
    have := hcon j hj'
    rw [e] at this; exact this
  rw [← mul_sum, ← hsum, sum_const, card_range, smul_eq_mul] at this
  exact lt_irrefl _ (this.trans_le (by rw [mul_comm]))

end

end Kolmogorov.PointToSet
