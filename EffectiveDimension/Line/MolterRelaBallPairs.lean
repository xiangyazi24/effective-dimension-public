/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.FurstenbergSets
import EffectiveDimension.Projections.NormalizedDisplacement
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Two-ball direction counting for generalized Furstenberg sets

Molter and Rela, *Furstenberg sets for a fractal set of directions*,
arXiv:1009.0481, Lemma 4.2 and Theorem 4.3. A pair of balls containing
two separated points on a line constrains its unit direction to two
small neighborhoods. The finite count exchanges the order of summation
over directions and ordered pairs of balls.
These estimates support Lutz–Stull, arXiv:1612.00143v3, Theorem 11.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators ENNReal NNReal

/-- The centers of two radius-`δ` balls that contain separated points on a
line determine a unit direction up to error `4δ/s` and sign. This is the
continuous direction estimate in Molter–Rela, arXiv:1009.0481, Lemma 4.2. -/
theorem molterRela_direction_near_normalized_ball_pair
    {p q x y e : PlanePoint} {δ s t : ℝ}
    (hδ : 0 < δ) (hs : 2 * δ ≤ s) (he : ‖e‖ = 1)
    (hsep : s ≤ dist y x) (hx : x ∈ Metric.ball p δ)
    (hy : y ∈ Metric.ball q δ) (hline : y - x = t • e) :
    q - p ≠ 0 ∧
      (dist e (‖q - p‖⁻¹ • (q - p)) < 4 * δ / s ∨
        dist e (- (‖q - p‖⁻¹ • (q - p))) < 4 * δ / s) := by
  have hx' : ‖p - x‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hx
  have hy' : ‖q - y‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hy
  rw [dist_eq_norm] at hsep
  obtain ⟨hne, hdist⟩ := normalizedDisplacement_error hδ hs hsep hy' hx'
  have hnorm : ‖y - x‖ = |t| := by rw [hline, norm_smul, Real.norm_eq_abs, he, mul_one]
  have ht : t ≠ 0 := by
    intro ht
    rw [hnorm, ht, abs_zero] at hsep
    linarith only [hδ, hs, hsep]
  refine ⟨hne, ?_⟩
  by_cases hpos : 0 < t
  · left
    have hnormalize : ‖y - x‖⁻¹ • (y - x) = e := by
      rw [hnorm, hline, abs_of_pos hpos, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [hnormalize] at hdist
    rw [dist_comm, dist_eq_norm]
    exact hdist
  · right
    have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ht
    have hnormalize : ‖y - x‖⁻¹ • (y - x) = -e := by
      rw [hnorm, hline, abs_of_neg hneg, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ ht,
        neg_one_smul]
    rw [hnormalize] at hdist
    rw [dist_eq_norm, sub_neg_eq_add]
    simpa only [sub_neg_eq_add, add_comm] using hdist

open Classical in
/-- The number of directions times a lower bound on their ordered ball
pairs is bounded by the number of ordered pairs times their maximum
directional multiplicity. Molter–Rela, arXiv:1009.0481, inequalities
(17)–(18). -/
theorem molterRela_ballPair_count {D B : Type*}
    (directions : Finset D) (balls : Finset B) (hit : D → B × B → Prop)
    (L U : ℕ)
    (hLower : ∀ d ∈ directions, L ≤ ((balls ×ˢ balls).filter (hit d)).card)
    (hUpper : ∀ p ∈ balls ×ˢ balls, (directions.filter (fun d => hit d p)).card ≤ U) :
    directions.card * L ≤ balls.card ^ 2 * U := by
  classical
  let P := balls ×ˢ balls
  let f (d : D) (p : B × B) : ℕ := if hit d p then 1 else 0
  have hrow (d : D) : (∑ p ∈ P, f d p) = (P.filter (hit d)).card := by
    exact Finset.sum_boole (R := ℕ) (hit d) P
  have hcol (p : B × B) : (∑ d ∈ directions, f d p) =
      (directions.filter (fun d => hit d p)).card := by
    exact Finset.sum_boole (R := ℕ) (fun d => hit d p) directions
  calc
    directions.card * L = ∑ _d ∈ directions, L := by simp
    _ ≤ ∑ d ∈ directions, ∑ p ∈ P, f d p := by
      apply Finset.sum_le_sum
      intro d hd
      rw [hrow]
      exact hLower d hd
    _ = ∑ p ∈ P, ∑ d ∈ directions, f d p := Finset.sum_comm
    _ ≤ ∑ _p ∈ P, U := by
      apply Finset.sum_le_sum
      intro p hp
      rw [hcol]
      exact hUpper p hp
    _ = balls.card ^ 2 * U := by simp [P, pow_two]

open Classical in
/-- A pair contributes to at most two directions of a separated net, one
near each orientation of the displacement of the two centers. This gives
the finite two-ball inequality in Molter–Rela, arXiv:1009.0481, Lemma 4.2,
when the net is taken at radius `8δ/s`. -/
theorem molterRela_separatedDirections_ballPair_count {B : Type*}
    (directions : Finset PlanePoint) (balls : Finset B)
    (center : B → PlanePoint) (hit : PlanePoint → B × B → Prop)
    (δ s : ℝ) (L : ℕ) (hδ : 0 < δ) (hs : 2 * δ ≤ s)
    (hunit : ∀ e ∈ directions, ‖e‖ = 1)
    (hnet : ∀ e ∈ directions, ∀ f ∈ directions, e ≠ f → 8 * δ / s ≤ dist e f)
    (hwitness : ∀ e ∈ directions, ∀ p ∈ balls ×ˢ balls, hit e p →
      ∃ x ∈ Metric.ball (center p.1) δ, ∃ y ∈ Metric.ball (center p.2) δ,
        s ≤ dist y x ∧ ∃ t : ℝ, y - x = t • e)
    (hLower : ∀ e ∈ directions, L ≤ ((balls ×ˢ balls).filter (hit e)).card) :
    directions.card * L ≤ balls.card ^ 2 * 2 := by
  classical
  apply molterRela_ballPair_count directions balls hit L 2 hLower
  intro p hp
  let v : PlanePoint := center p.2 - center p.1
  let u : PlanePoint := ‖v‖⁻¹ • v
  let plus := directions.filter (fun e => dist e u < 4 * δ / s)
  let minus := directions.filter (fun e => dist e (-u) < 4 * δ / s)
  have hcard (z : PlanePoint) :
      (directions.filter (fun e => dist e z < 4 * δ / s)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e he f hf => ?_
    obtain ⟨hed, hez⟩ := Finset.mem_filter.mp he
    obtain ⟨hfd, hfz⟩ := Finset.mem_filter.mp hf
    by_contra hne
    have hdist := hnet e hed f hfd hne
    have htriangle := dist_triangle e z f
    rw [dist_comm z f] at htriangle
    have hsum : 4 * δ / s + 4 * δ / s = 8 * δ / s := by ring
    exact (not_lt_of_ge hdist) (htriangle.trans_lt ((add_lt_add hez hfz).trans_eq hsum))
  have hsub : directions.filter (fun e => hit e p) ⊆ plus ∪ minus := by
    intro e he
    obtain ⟨hed, hhit⟩ := Finset.mem_filter.mp he
    obtain ⟨x, hx, y, hy, hxy, t, ht⟩ := hwitness e hed p hp hhit
    obtain ⟨_, hnear⟩ :=
      molterRela_direction_near_normalized_ball_pair hδ hs (hunit e hed) hxy hx hy ht
    exact Finset.mem_union.mpr (hnear.imp
      (fun h => Finset.mem_filter.mpr ⟨hed, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨hed, h⟩))
  calc
    _ ≤ (plus ∪ minus).card := Finset.card_le_card hsub
    _ ≤ plus.card + minus.card := Finset.card_union_le _ _
    _ ≤ 2 := add_le_add (hcard u) (hcard (-u))

/-- A totally bounded set of directions has a finite separated covering
net with centers in the set. This is the covering net used at each scale in
Molter–Rela, arXiv:1009.0481, interchanging pair and direction counts. -/
theorem molterRela_exists_separated_cover
    (J : Set PlanePoint) (hJ : TotallyBounded J) (ε : ℝ≥0) (hε : ε ≠ 0) :
    ∃ D : Finset PlanePoint, (↑D : Set PlanePoint) ⊆ J ∧
      Metric.IsCover (2 * ε) J (↑D : Set PlanePoint) ∧
      ∀ e ∈ D, ∀ f ∈ D, e ≠ f → (2 * (ε : ℝ)) ≤ dist e f := by
  classical
  obtain ⟨C, _, hCfin, hCover⟩ := Metric.exists_finite_isCover_of_totallyBounded hε hJ
  have hfinite : Metric.packingNumber (2 * ε) J ≠ ⊤ := by
    have hbound := (Metric.packingNumber_two_mul_le_externalCoveringNumber ε J).trans
      hCover.externalCoveringNumber_le_encard
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hCfin) hbound
  let D := Metric.maximalSeparatedSet (2 * ε) J
  have hDfin : D.Finite := by
    apply Set.encard_ne_top_iff.mp
    change (Metric.maximalSeparatedSet (2 * ε) J).encard ≠ ⊤
    rw [Metric.encard_maximalSeparatedSet hfinite]
    exact hfinite
  have hDsub : D ⊆ J := Metric.maximalSeparatedSet_subset
  have hDcover : Metric.IsCover (2 * ε) J D := Metric.isCover_maximalSeparatedSet hfinite
  have hDsep : Metric.IsSeparated ((2 * ε : ℝ≥0) : ℝ≥0∞) D :=
    Metric.isSeparated_maximalSeparatedSet
  refine ⟨hDfin.toFinset, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hDsub
  · simpa only [Set.Finite.coe_toFinset] using hDcover
  · intro e he f hf hne
    have hi := hDsep (hDfin.mem_toFinset.mp he) (hDfin.mem_toFinset.mp hf) hne
    change (↑(2 * ε) : ℝ≥0∞) < edist e f at hi
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat] at hi
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hi).le

end Kolmogorov.PointToSet
