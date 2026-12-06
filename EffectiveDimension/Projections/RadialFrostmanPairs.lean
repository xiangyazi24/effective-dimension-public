/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullEndpoints
import EffectiveDimension.Projections.OSWThinPositive
import EffectiveDimension.Projections.RadialOracleRetention
import EffectiveDimension.Projections.RadialLineParameters
import EffectiveDimension.Distance.FiedlerStullRadialFibre
import EffectiveDimension.Distance.FrostmanPointDimension
import EffectiveDimension.Distance.OSWCoordinateSwap

/-!
# Good pin–target pairs from thin tubes

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
Lemma 4.1 and Remark 4.2, in the form used by the proof of Theorem 1.3.

Given compactly supported Frostman probability measures `μ, ν` on the pin
and target sets with `μ(L) ν(L) < 1` for every line, the thin-tube estimate
of Theorem 2.2 with a positive exponent (`osw_thin_tubes_positive`) produces a pin `x` and a target `y ≠ x` such that, for one
base oracle `B` fixed before `x` and an oracle `J` computing `B`, the pin
and an arbitrary auxiliary oracle `H` (chosen after `x`),

* C1: `d^B(x) ≥ t_X` and `d^B(y) ≥ t_Y`;
* C2: in some admissible chart, the parameters of the line joining `x`
  and `y` have positive effective dimension relative to `J`;
* C3: `K^B_r(y) ≤ K^J_r(y) + O(log r)`.

The auxiliary oracle is used for the Hausdorff oracle of the joining
lines, see `exists_radialLineHausdorffOracle`. Recording C2 for the line
rather than the direction avoids an effective comparison of the two:
the classical comparison in `RadialLineParameters` suffices.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal Computability

/-- A Frostman bound for a probability measure persists at every smaller
positive exponent, with constant `max C 1`. -/
theorem FrostmanBallBound.of_exponent_le {μ : Measure PlanePoint}
    [IsProbabilityMeasure μ] {t s : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) (hs : 0 < s) (hst : s ≤ t) :
    FrostmanBallBound μ s (max C 1) := by
  refine ⟨hs, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro z r hr
  by_cases hr1 : r ≤ 1
  · refine (h.bound z r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : r ^ (t : ℝ) ≤ r ^ (s : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by exact_mod_cast hst)
    have hp : 0 ≤ r ^ (s : ℝ) := Real.rpow_nonneg hr.le _
    calc C * r ^ (t : ℝ) ≤ max C 1 * r ^ (t : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)
      _ ≤ max C 1 * r ^ (s : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one (le_max_right _ _))
  · rw [not_le] at hr1
    have hone : (1 : ℝ) ≤ max C 1 * r ^ (s : ℝ) := by
      have h1 : (1 : ℝ) ≤ r ^ (s : ℝ) := Real.one_le_rpow hr1.le (by positivity)
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max C 1 * r ^ (s : ℝ) :=
          mul_le_mul (le_max_right _ _) h1 zero_le_one
            (le_trans zero_le_one (le_max_right _ _))
    calc μ (Metric.ball z r) ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hone

/-- **Good pairs** (Csörnyei–Stull, Lemma 4.1 and Remark 4.2, as used in the
proof of Theorem 1.3). The base oracle `B` is chosen before the pin; the
oracle `J` depends on the pin and on the auxiliary oracle `H x`. -/
theorem exists_radial_good_pair
    {X Y : Set PlanePoint} (hX : IsCompact X) (hY : IsCompact Y)
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {tX tY : ℝ≥0} {CX CY : ℝ}
    (hμ : FrostmanBallBound μ tX CX) (hν : FrostmanBallBound ν tY CY)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)
    (A : Set ℕ) (H : PlanePoint → Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧
      (tX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
      (tY : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B y).1 ∧
      OracleRetention B (oracleJoin (oracleJoin B (H x)) (pointOracle x)) y ∧
      ∃ t : Bool, (radialChartPoint t y) 0 ≠ (radialChartPoint t x) 0 ∧
        |radialChartSlope t x y| ≤ 1 ∧
        0 < (staticPointDimensions (euclideanPresentation 2)
          (oracleJoin (oracleJoin B (H x)) (pointOracle x))
          (radialJoiningParameters t x y)).1 := by
  obtain ⟨B, hAB, hret⟩ := probabilityMeasureRetention_allOracles ν (by simp) A
  refine ⟨B, hAB, ?_⟩
  -- the common exponent
  let s : ℝ≥0 := min (min tX tY) 1
  have hs0 : 0 < s := lt_min (lt_min hμ.exponent_pos hν.exponent_pos) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hμs := hμ.of_exponent_le hs0 ((min_le_left _ _).trans (min_le_left _ _))
  have hνs := hν.of_exponent_le hs0 ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨σt, hσt0, E, hEm, hEpos, C, hC, htube⟩ := osw_thin_tubes_positive s μ ν _ _ hs1
    inferInstance inferInstance ⟨X, hX, hμX⟩ ⟨Y, hY, hνY⟩ hμs hνs hline
  have hF := pin_fibreMass_pos_of_prod_pos μ ν E hEm hEpos
  have hXae : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr (by simpa only [Set.compl_def] using hμX)
  obtain ⟨x, ⟨hxE, hxX, hxd⟩⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hF.ne'
    (ae_restrict_of_ae (hXae.and (frostman_point_dimension_ae_of_ball_bound hμ B)))
  refine ⟨x, hxX, ?_⟩
  let J := oracleJoin (oracleJoin B (H x)) (pointOracle x)
  let G : Set PlanePoint := Prod.mk x ⁻¹' E
  have hGm : MeasurableSet G := measurable_prodMk_left hEm
  have hGpos : 0 < ν G := hxE
  -- the radial pushforward of the fibre is Frostman
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hY.isBounded
  have hMpos : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hYae : ∀ᵐ y ∂ν, y ∈ Y := ae_iff.mpr (by simpa only [Set.compl_def] using hνY)
  have hneq : ∀ᵐ y ∂ν, x ≠ y := by
    apply ae_iff.mpr
    simpa [eq_comm] using hν.measure_singleton_eq_zero x
  have hbound : ∀ᵐ y ∂ν.restrict G, x ≠ y ∧ dist y x ≤ max 1 M := by
    apply ae_restrict_of_ae
    filter_upwards [hYae, hneq] with y hy hne
    exact ⟨hne, (Metric.mem_closedBall.mp (hM hy)).trans (le_max_right _ _)⟩
  let τ : ℝ≥0 := Real.toNNReal σt
  have hτ : ((τ : ℝ≥0) : ℝ) = σt := Real.coe_toNNReal _ hσt0.le
  have hτpos : 0 < τ := Real.toNNReal_pos.mpr hσt0
  have htube' : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ q : ℝ, 0 < q →
      (ν.restrict G) (pinLineTube x e q) ≤ ENNReal.ofReal (C * q ^ (τ : ℝ)) := by
    intro e he q hq
    rw [Measure.restrict_apply (measurableSet_pinLineTube x e q), hτ, inter_comm]
    exact htube x e he q hq
  have hf := radialPushforward_frostman_of_pinLineTube (ν.restrict G) x hτpos hC
    hMpos hbound htube'
  have hae := (ae_restrict_of_ae (μ := ν) (s := G)
      (hYae.and (hneq.and ((frostman_point_dimension_ae_of_ball_bound hν B).and (hret J))))).and
    (ae_radialLine_dimension_gt_of_frostman (σ := 0) J x (by exact_mod_cast hτpos) hf)
  obtain ⟨y, -, ⟨hyY, hyx, hyd, hyret⟩, hline⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hGpos.ne' hae
  exact ⟨y, hyY, hyx, hxd, hyd, hyret, hline hyx⟩

end Kolmogorov.PointToSet
