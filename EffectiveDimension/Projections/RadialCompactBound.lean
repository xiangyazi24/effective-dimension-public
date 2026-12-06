/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialPairBound
import EffectiveDimension.Projections.RadialFrostmanPairs

/-!
# The radial bound for compact Frostman pieces

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
proof of Theorem 1.3, for compactly supported Frostman probability
measures `μ` on the pins and `ν` on the targets with `μ(L) ν(L) < 1` for
every line `L`. Some pin `x ∈ X` satisfies
`dim_H π_x(Y \ {x}) ≥ min {t_Y, (t_X + t_Y)/2, 1}`.

The pin comes from the good pair of Lemma 4.1 (`exists_radial_good_pair`),
with the auxiliary oracle at `x` the Hausdorff oracle of the lines joining
`x` to `Y` (`exists_radialLineHausdorffOracle`). The pointwise bound at the
pair is `radial_pair_lower`, and the Hausdorff oracle turns it into a bound
on the Hausdorff dimension of the radial projection.

The estimate is conditional on the Ren–Wang incidence estimate. The
Orponen–Shmerkin–Wang thin-tube estimate enters only with some positive
exponent, which is proved in `osw_thin_tubes_positive`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal Computability

/-- Csörnyei–Stull, proof of Theorem 1.3 for compact Frostman pieces: some
pin `x ∈ X` has `dim_H π_x(Y \ {x}) ≥ min {t_Y, (t_X + t_Y)/2, 1}`. -/
theorem radial_frostman_bound (hRW : RenWangIncidenceEstimate)
    {X Y : Set PlanePoint} (hX : IsCompact X) (hY : IsCompact Y)
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {tX tY : ℝ≥0} {CX CY : ℝ}
    (hμ : FrostmanBallBound μ tX CX) (hν : FrostmanBallBound ν tY CY)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1) :
    ∃ x ∈ X, ENNReal.ofReal (min (tY : ℝ) (min (((tX : ℝ) + tY) / 2) 1)) ≤
      dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  let H : PlanePoint → Set ℕ := fun x =>
    Classical.choose (exists_radialLineHausdorffOracle x Y)
  have hH : ∀ x, _ := fun x => Classical.choose_spec (exists_radialLineHausdorffOracle x Y)
  obtain ⟨B, -, x, hxX, y, hyY, hxy, hdx, hdy, hret, t, hchart, hslope, hpos⟩ :=
    exists_radial_good_pair hX hY μ ν hμX hνY hμ hν hline ∅ H
  refine ⟨x, hxX, ?_⟩
  have ha : (0 : ℝ) < tX := hμ.exponent_pos
  have hb : (0 : ℝ) ≤ tY := tY.2
  have hax : ENNReal.ofReal (tX : ℝ) ≤
      (staticPointDimensions (euclideanPresentation 2) B x).1 := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hby : ENNReal.ofReal (tY : ℝ) ≤
      (staticPointDimensions (euclideanPresentation 2) B y).1 := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hpair := radial_pair_lower hRW B (H x) x y t ha hb hax hby hret hchart hslope hpos
  have hHJ : charOracle (H x) ≤ᵀ
      charOracle (oracleJoin (oracleJoin B (H x)) (pointOracle x)) :=
    (oracle_joins_right B (H x)).trans (oracle_joins _ _)
  exact hpair.trans (hH x _ hHJ y hyY (Ne.symm hxy) t hchart hslope)

end Kolmogorov.PointToSet
