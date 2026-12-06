/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Lutz–Mayordomo, Lemma 6.3: the geometric packing bound

Lutz and Mayordomo, *Dimensions of points in self-similar fractals*
(47-page author manuscript), Lemma 6.3: let `G` be a collection of disjoint
open sets in `ℝⁿ` and `r, a, b ∈ (0, ∞)`.  If every element of `G` contains a
ball of radius `ar` and is contained in a ball of radius `br`, then no ball of
radius `r` meets more than `((1 + 2b)/a)ⁿ` of the closures of the elements
of `G`.

## Proof

Let `B` be a ball of radius `r` about `x` and let `V ∈ G` with `V̄ ∩ B ≠ ∅`.
If `V ⊆ B(d, br)` then `V̄ ⊆ B̄(d, br)`, so `|d - x| ≤ br + r` and
`V ⊆ B̄(x, (1 + 2b) r)`.  The inner balls `B(c_V, ar) ⊆ V` are pairwise
disjoint, so for any finite set of such `V` the volume comparison gives
`m · (ar)ⁿ ≤ ((1 + 2b) r)ⁿ`, i.e. `m ≤ ((1 + 2b)/a)ⁿ`.  Hence the family of
such `V` is finite and has at most that many elements.

The general form below allows closed balls in the hypotheses on the outer
balls and on the meeting ball; it implies the printed statement for either
reading of "ball".
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Kolmogorov
namespace LutzMayordomo

variable {n : ℕ}

private theorem packing_finset_card_le (G : Set (Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : G.PairwiseDisjoint id) {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 ≤ b)
    (hin : ∀ V ∈ G, ∃ c, ball c (a * r) ⊆ V)
    (hout : ∀ V ∈ G, ∃ c, V ⊆ closedBall c (b * r))
    (x : EuclideanSpace ℝ (Fin n)) (F : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (hF : ∀ V ∈ F, V ∈ G ∧ (closure V ∩ closedBall x r).Nonempty) :
    (F.card : ℝ) ≤ ((1 + 2 * b) / a) ^ n := by
  classical
  choose! c hc using hin
  choose! d hd using hout
  have hsub : ∀ V ∈ F, ball (c V) (a * r) ⊆ closedBall x ((1 + 2 * b) * r) := by
    intro V hV y hy
    obtain ⟨hVG, z, hzcl, hzx⟩ := hF V hV
    have hcl : closure V ⊆ closedBall (d V) (b * r) :=
      closure_minimal (hd V hVG) isClosed_closedBall
    have hzd := hcl hzcl
    have hyd := hd V hVG (hc V hVG hy)
    rw [mem_closedBall] at hzd hyd hzx ⊢
    have h4 := dist_triangle4 y (d V) z x
    rw [dist_comm (d V) z] at h4
    nlinarith
  have hpd : (F : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint
      (fun V => ball (c V) (a * r)) := by
    intro V hV W hW hne
    have hVW : Disjoint V W := hdisj (hF V hV).1 (hF W hW).1 hne
    exact hVW.mono (hc V (hF V hV).1) (hc W (hF W hW).1)
  have hsum : ∑ V ∈ F, volume (ball (c V) (a * r)) ≤
      volume (closedBall x ((1 + 2 * b) * r)) := by
    rw [← measure_biUnion_finset hpd (fun V _ => measurableSet_ball)]
    exact measure_mono (iUnion₂_subset hsub)
  have har : 0 < a * r := mul_pos ha hr
  have hR : 0 ≤ (1 + 2 * b) * r := by positivity
  simp only [Measure.addHaar_ball_of_pos volume _ har, Measure.addHaar_closedBall volume _ hR,
    Finset.sum_const, nsmul_eq_mul, finrank_euclideanSpace_fin] at hsum
  have hB0 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (measure_ball_pos volume 0 one_pos).ne'
  have hBtop : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hB0 hBtop, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have hpow : 0 < (a * r) ^ n := pow_pos har n
  have heq : ((1 + 2 * b) / a) ^ n = ((1 + 2 * b) * r) ^ n / (a * r) ^ n := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [heq, le_div_iff₀ hpow]
  exact hsum

/-- Lemma 6.3 with closed outer balls and a closed meeting ball (this implies
the printed statement for open balls). -/
theorem lutzMayordomo_lemma6_3_closedBall (G : Set (Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : G.PairwiseDisjoint id) {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 ≤ b)
    (hin : ∀ V ∈ G, ∃ c, ball c (a * r) ⊆ V)
    (hout : ∀ V ∈ G, ∃ c, V ⊆ closedBall c (b * r))
    (x : EuclideanSpace ℝ (Fin n)) :
    {V ∈ G | (closure V ∩ closedBall x r).Nonempty}.Finite ∧
      ({V ∈ G | (closure V ∩ closedBall x r).Nonempty}.ncard : ℝ) ≤
        ((1 + 2 * b) / a) ^ n := by
  classical
  set T := {V ∈ G | (closure V ∩ closedBall x r).Nonempty} with hT
  have hbound : ∀ F : Finset (Set (EuclideanSpace ℝ (Fin n))), (F : Set _) ⊆ T →
      (F.card : ℝ) ≤ ((1 + 2 * b) / a) ^ n := fun F hFT =>
    packing_finset_card_le G hdisj hr ha hb hin hout x F fun V hV => hFT hV
  have hfin : T.Finite := by
    by_contra hinf
    obtain ⟨m, hm⟩ := exists_nat_gt (((1 + 2 * b) / a) ^ n)
    obtain ⟨F, hFT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf m
    have h := hbound F hFT
    rw [hcard] at h
    linarith
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card T hfin]
  exact hbound _ (by simp)

/-- **Lutz–Mayordomo, Lemma 6.3.**  Let `G` be a collection of disjoint open
sets in `ℝⁿ` and `r, a, b > 0`.  If every element of `G` contains a ball of
radius `ar` and is contained in a ball of radius `br`, then no ball of radius
`r` meets more than `((1 + 2b)/a)ⁿ` of the closures of the elements of `G`. -/
theorem lutzMayordomo_lemma6_3 (G : Set (Set (EuclideanSpace ℝ (Fin n))))
    (_hopen : ∀ V ∈ G, IsOpen V) (hdisj : G.PairwiseDisjoint id) {r a b : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hin : ∀ V ∈ G, ∃ c, ball c (a * r) ⊆ V)
    (hout : ∀ V ∈ G, ∃ c, V ⊆ ball c (b * r))
    (x : EuclideanSpace ℝ (Fin n)) :
    {V ∈ G | (closure V ∩ ball x r).Nonempty}.Finite ∧
      ({V ∈ G | (closure V ∩ ball x r).Nonempty}.ncard : ℝ) ≤ ((1 + 2 * b) / a) ^ n := by
  have hout' : ∀ V ∈ G, ∃ c, V ⊆ closedBall c (b * r) := fun V hV => by
    obtain ⟨c, hc⟩ := hout V hV
    exact ⟨c, hc.trans ball_subset_closedBall⟩
  obtain ⟨hfin, hcard⟩ := lutzMayordomo_lemma6_3_closedBall G hdisj hr ha hb.le hin hout' x
  have hsub : {V ∈ G | (closure V ∩ ball x r).Nonempty} ⊆
      {V ∈ G | (closure V ∩ closedBall x r).Nonempty} := fun V ⟨hVG, hne⟩ =>
    ⟨hVG, hne.mono (inter_subset_inter_right _ ball_subset_closedBall)⟩
  refine ⟨hfin.subset hsub, le_trans ?_ hcard⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

end LutzMayordomo
end Kolmogorov
