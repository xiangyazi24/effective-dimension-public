/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDefinitions
import EffectiveDimension.Distance.PinnedAngularGeometry
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Gauge.GaugedPointToSetLower
import EffectiveDimension.Projections.ProjectionScaleConsequences
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The constant-distance obstruction

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3.
The origin and a point of positive relative dimension on its unit
circle contradict the stated mixed-precision inequality. The base
oracle may already contain the origin's point oracle, making the
retention property independent of any computability convention
for point names.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov Filter Metric
open scoped ENNReal Computability Topology

noncomputable section

private abbrev planarSphere : Set PlanePoint := Metric.sphere 0 1

private theorem sphere_coordinate_lipschitz :
    LipschitzWith 1 (fun x : PlanePoint => x 0) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [NNReal.coe_one, one_mul] using
    euclidean_coordinate_dist_le x y (0 : Fin 2)

private theorem sphere_coordinate_covers_interval :
    Metric.ball (0 : ℝ) 1 ⊆ (fun x : PlanePoint => x 0) '' planarSphere := by
  intro t ht
  have ht' : |t| < 1 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have hnonneg : 0 ≤ 1 - t^2 := by
    have ha := abs_nonneg t
    have hm := mul_nonneg (sub_nonneg.mpr ht'.le)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) ha)
    nlinarith only [hm, sq_abs t]
  let x : PlanePoint := WithLp.toLp 2
    (fun j : Fin 2 => if j = 0 then t else Real.sqrt (1 - t^2))
  have hx0 : x 0 = t := by simp [x]
  have hx1 : x 1 = Real.sqrt (1 - t^2) := by
    simp [x, show (1 : Fin 2) ≠ 0 by decide]
  have hsq : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx0, hx1,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt hnonneg]
    ring
  have hx : ‖x‖ = 1 := by
    nlinarith [norm_nonneg x]
  exact ⟨x, by simpa only [planarSphere, Metric.mem_sphere, dist_zero_right] using hx,
    hx0⟩

/-- The unit circle has Hausdorff dimension at least one.
The coordinate image contains an open real interval. -/
theorem cholak_unitCircle_dimH_ge_one : (1 : ℝ≥0∞) ≤ dimH planarSphere := by
  have hi : dimH (Metric.ball (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
    simp
  rw [← hi]
  exact (dimH_mono sphere_coordinate_covers_interval).trans
    (sphere_coordinate_lipschitz.dimH_image_le planarSphere)

/-- For every oracle there is a unit vector with relative lower
point dimension strictly above one half. -/
theorem cholak_exists_unit_direction_dim_gt_half (A : Set ℕ) :
    ∃ x : PlanePoint, ‖x‖ = 1 ∧
      ENNReal.ofReal (1 / 2 : ℝ) <
        (staticPointDimensions (euclideanPresentation 2) A x).1 := by
  by_contra h
  have hs : (⨆ x ∈ planarSphere,
      (staticPointDimensions (euclideanPresentation 2) A x).1) ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
    refine iSup₂_le ?_
    intro x hx
    apply le_of_not_gt
    intro hd
    exact h ⟨x, by
      simpa only [planarSphere, Metric.mem_sphere, dist_zero_right] using hx, hd⟩
  have hd := (cholak_unitCircle_dimH_ge_one.trans
    (hausdorffLeSupPointDimension (euclideanPresentation 2) planarSphere A)).trans hs
  have hstrict : ENNReal.ofReal (1 / 2 : ℝ) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 (by norm_num)
  exact (not_le_of_gt hstrict) hd

private theorem rational_unit_precision_bounded (A : Set ℕ) :
    ∃ c : ℕ, ∀ r : ℕ,
      precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne 1) (dyadicRadius r) ≤ c := by
  let q : Fin 1 → ℚ := fun _ => 1
  let i := @Encodable.encode (Fin 1 → ℚ) (@Primcodable.toEncodable _ _) q
  have hi : (euclideanPresentation 1).ι i = euclideanOne 1 := by
    ext j
    simp [i, q, euclideanPresentation, euclideanOne]
  refine ⟨oracleNatComplexity A i, fun r => ?_⟩
  apply gaugedPrecisionComplexity_le_center
  rw [hi, dist_self]
  exact dyadicRadius_pos r

/-- Theorem 3 is false with the origin as pin, loss 1/100,
and error 1/8. The direction is a unit point of relative dimension
greater than 1/2, and the distance is exactly one.
Taking the origin's oracle as base avoids needing to compute
a particular numbering of rational point names. -/
theorem cholak_theorem3_origin_counterexample :
    ∃ x : PlanePoint, ‖x‖ = 1 ∧
      ¬ Theorem3 (pointOracle (0 : PlanePoint)) x 0 (1 / 100) (1 / 8) := by
  let A := pointOracle (0 : PlanePoint)
  let J := oracleJoin A A
  have hAJ : charOracle A ≤ᵀ charOracle J := oracle_joins A A
  have hJA : charOracle J ≤ᵀ charOracle A :=
    oracle_joins_least A A A (TuringReducible.refl _) (TuringReducible.refl _)
  obtain ⟨x,hunit,hdim⟩ := cholak_exists_unit_direction_dim_gt_half J
  refine ⟨x,hunit,?_⟩
  change ¬ Theorem3 A x 0 (1 / 100) (1 / 8)
  intro hth
  have hx : x ≠ 0 := by
    intro he
    simp [he] at hunit
  have hdir : pinnedRadialDirection 0 x = x := by
    simp [pinnedRadialDirection, hunit]
  have hdist : dist x (0 : PlanePoint) = 1 := by
    simpa only [dist_zero_right] using hunit
  have hb : ENNReal.ofReal (6 * ((1 / 100 : ℚ) : ℝ) /
      ((1 / 8 : ℚ) : ℝ)) <
      (staticPointDimensions (euclideanPresentation 2)
        (oracleJoin A (pointOracle (0 : PlanePoint)))
        (pinnedRadialDirection 0 x)).1 := by
    rw [hdir]
    change _ < (staticPointDimensions (euclideanPresentation 2) J x).1
    refine lt_trans ?_ hdim
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1/2)).2 (by norm_num)
  obtain ⟨R,hR⟩ := hth hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hb
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) J x hdim
  obtain ⟨a,ha⟩ := oracle_monotonicity A J hAJ
  obtain ⟨b,hb'⟩ := oracle_monotonicity J A hJA
  obtain ⟨c,hc⟩ := precisionComplexity_le_coarse_add_conditional
    2 (by decide) A
  obtain ⟨d,hd⟩ := conditionalPrecisionComplexityNat_le_precisionComplexity
    1 (by decide) J
  obtain ⟨k,hk⟩ := rational_unit_precision_bounded J
  let P := euclideanPresentation 2
  let L : ℝ := precisionComplexityNat P A x (dyadicRadius 1)
  let T : ℝ := 100 * (b : ℝ) +
    8 * ((a : ℝ) + L + |c| + 2 * (k : ℝ) + 2 * (d : ℝ) + 1)
  obtain ⟨n,hn⟩ := exists_nat_gt T
  let r := max R (max N n)
  have hrR : R ≤ r := le_max_left _ _
  have hrN : N ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrn : n ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hrT : T < (r : ℝ) := hn.trans_le (by exact_mod_cast hrn)
  have hKJA := precisionComplexityNat_le_of_oracleNatComplexity_le
    P J A b (fun j => hb' (natBits j)) x (dyadicRadius r) (dyadicRadius_pos r)
  have hKJA' : (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat P J x (dyadicRadius r) : ℝ) + (b : ℝ) := by
    exact_mod_cast hKJA
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hret : RetainsPointAt A 0 x (1 / 100) r := by
    unfold RetainsPointAt
    change (precisionComplexityNat P A x (dyadicRadius r) : ℝ) -
        (((1 / 100 : ℚ) : ℝ) * (r : ℝ)) ≤
      (precisionComplexityNat P J x (dyadicRadius r) : ℝ)
    norm_num
    dsimp only [T] at hrT
    linarith [show 0 ≤ (a : ℝ) by positivity,
      show 0 ≤ (k : ℝ) by positivity, show 0 ≤ (d : ℝ) by positivity,
      abs_nonneg c, hL]
  have hhalf := hR r hrR hret 1
  unfold MixedHalfAt at hhalf
  rw [hdist] at hhalf
  change (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A x x r 1 : ℝ) / 2 - (((1 / 8 : ℚ) : ℝ) * (r : ℝ)) ≤
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        J (euclideanOne 1) (euclideanOne 1) r 1 : ℝ) at hhalf
  have hK := precisionComplexityNat_le_of_oracleNatComplexity_le
    P A J a (fun j => ha (natBits j)) x (dyadicRadius r) (dyadicRadius_pos r)
  have hK' : (precisionComplexityNat P J x (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ) + (a : ℝ) := by
    exact_mod_cast hK
  have hC := hc x r 1
  have hlow := hN r hrN
  have hsmall := (hd (euclideanOne 1) r 1).trans (Nat.add_le_add_right (hk r) d)
  have hsmall' :
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        J (euclideanOne 1) (euclideanOne 1) r 1 : ℝ) ≤
        (k : ℝ) + (d : ℝ) := by
    exact_mod_cast hsmall
  change (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
      L + (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x x r 1 : ℝ) + c at hC
  norm_num at hhalf
  dsimp only [T] at hrT
  change (1 / 2 : ℝ) * (r : ℝ) ≤
      (precisionComplexityNat P J x (dyadicRadius r) : ℝ) at hlow
  linarith only [hhalf,hK',hC,hlow,hsmall',hrT,le_abs_self c,
    show 0 ≤ (b : ℝ) by positivity, show 0 ≤ (a : ℝ) by positivity,
    show 0 ≤ (k : ℝ) by positivity, show 0 ≤ (d : ℝ) by positivity,
    hL, abs_nonneg c]

end

end Kolmogorov.PointToSet.Cholak
