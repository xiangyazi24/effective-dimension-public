/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialLineCharts
import EffectiveDimension.Distance.FiedlerStullRadialFibre
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet

/-!
# Joining-line parameters versus radial directions

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
§§3–4. For a fixed pin `x`, the joining line `ℓ` of `x` and a target `y`
is recorded by its slope/intercept parameters in one of the two
coordinate charts, with slope in `[-1, 1]`. Two classical facts replace
the effective comparison of lines and directions:

* the radial direction is a `2`-Lipschitz function of the line
  parameters (for each chart and orientation), so a Frostman radial
  pushforward gives the line parameters of almost every target positive
  effective dimension relative to any oracle;
* conversely, on each chart and orientation the line parameters are a
  Lipschitz function of the direction, so the set of joining lines has
  Hausdorff dimension at most that of the radial image, and a Hausdorff
  oracle for that set bounds the effective dimension of every joining
  line.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal Computability

noncomputable section

/-- The radial direction recovered from line parameters in chart `t` with
orientation `o`. -/
def radialLineDirectionMap (t o : Bool) (z : PlanePoint) : PlanePoint :=
  radialChartPoint t (if o then -radialSlopeDirection (z 0) else radialSlopeDirection (z 0))

/-- The direction map is `2`-Lipschitz. -/
theorem radialLineDirectionMap_lipschitz (t o : Bool) :
    LipschitzWith 2 (radialLineDirectionMap t o) := by
  have h1 : LipschitzWith 1 (fun z : PlanePoint => z 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [Real.dist_eq, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs,
      NNReal.coe_one, one_mul] using (PiLp.norm_apply_le (z - w) (0 : Fin 2))
  have h : LipschitzWith (2 * 1) (radialLineDirectionMap t o) :=
    (radialChartDirection_lipschitz t o).comp h1
  simpa only [mul_one] using h

/-- In any admissible chart the radial direction is the direction map of
the joining-line parameters for one of the two orientations.
Csörnyei–Stull, §§3–5. -/
theorem pinnedRadialDirection_eq_lineDirectionMap (p x : PlanePoint) (t : Bool)
    (ht : (radialChartPoint t x) 0 ≠ (radialChartPoint t p) 0) :
    ∃ o : Bool, pinnedRadialDirection p x =
      radialLineDirectionMap t o (radialJoiningParameters t p x) := by
  have hn : ‖radialChartPoint t x - radialChartPoint t p‖ = ‖x - p‖ := by
    rw [← radialChartPoint_sub, radialChartPoint_norm]
  have he : radialChartPoint t (pinnedRadialDirection p x) =
      ‖radialChartPoint t x - radialChartPoint t p‖⁻¹ •
        (radialChartPoint t x - radialChartPoint t p) := by
    simp only [pinnedRadialDirection, radialChartPoint_smul, radialChartPoint_sub, hn]
  have h0 : (radialChartPoint t x - radialChartPoint t p) 0 ≠ 0 :=
    sub_ne_zero.mpr ht
  have hslope : radialJoiningParameters t p x 0 = radialChartSlope t p x := by
    simp only [radialJoiningParameters, lineParameters_zero]
  have hback (v : PlanePoint) (hv : radialChartPoint t (pinnedRadialDirection p x) = v) :
      pinnedRadialDirection p x = radialChartPoint t v := by
    rw [← hv, radialChartPoint_involutive t]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · refine ⟨true, ?_⟩
    have h := radialSlopeDirection_normalize_neg
      (radialChartPoint t x - radialChartPoint t p) hneg
    simp only [PiLp.sub_apply] at h
    rw [hback _ (he.trans h)]
    simp only [radialLineDirectionMap, ite_true, hslope, radialChartSlope]
  · refine ⟨false, ?_⟩
    have h := radialSlopeDirection_normalize_pos
      (radialChartPoint t x - radialChartPoint t p) hpos
    simp only [PiLp.sub_apply] at h
    rw [hback _ (he.trans h)]
    simp only [radialLineDirectionMap, Bool.false_eq_true, ite_false, hslope, radialChartSlope]

/-- **Line parameters of almost every target have large dimension.** If the
radial pushforward of `ν` from the pin `x` is `τ`-Frostman and `σ < τ`, then
for `ν`-almost every target `y ≠ x` there is an admissible chart in which
the joining-line parameters have effective dimension above `σ` relative to
any prescribed oracle `J`. Csörnyei–Stull, Lemma 4.1 and Remark 4.2. -/
theorem ae_radialLine_dimension_gt_of_frostman {ν : Measure PlanePoint}
    (J : Set ℕ) (x : PlanePoint) {σ : ℝ≥0∞} {τ : ℝ≥0} {C : ℝ}
    (hστ : σ < (τ : ℝ≥0∞))
    (hf : FrostmanBallBound (radialPushforward ν x) τ C) :
    ∀ᵐ y ∂ν, x ≠ y → ∃ t : Bool,
      (radialChartPoint t y) 0 ≠ (radialChartPoint t x) 0 ∧
      |radialChartSlope t x y| ≤ 1 ∧
      σ < (staticPointDimensions (euclideanPresentation 2) J
        (radialJoiningParameters t x y)).1 := by
  let S : Set PlanePoint :=
    {z | (staticPointDimensions (euclideanPresentation 2) J z).1 ≤ σ}
  have hHD : dimH S ≤ σ :=
    (hausdorffLeSupPointDimension (euclideanPresentation 2) S J).trans
      (iSup_le fun z => iSup_le fun hz => hz)
  let T : Set PlanePoint := ⋃ q : Bool × Bool, radialLineDirectionMap q.1 q.2 '' S
  have hTD : dimH T ≤ σ := by
    rw [dimH_iUnion]
    exact iSup_le fun q =>
      ((radialLineDirectionMap_lipschitz q.1 q.2).lipschitzOnWith.dimH_image_le).trans hHD
  let μ := radialPushforward ν x
  have hT : μ T = 0 := hf.measure_zero_of_dimH_lt (hTD.trans_lt hστ)
  let U := toMeasurable μ T
  have hUn : μ U = 0 := by simpa only [U, measure_toMeasurable] using hT
  have hUp : ν (pinnedRadialDirection x ⁻¹' U) = 0 := by
    rw [← radialPushforward_apply (measurableSet_toMeasurable μ T)]
    exact hUn
  have hae : ∀ᵐ y ∂ν, y ∉ pinnedRadialDirection x ⁻¹' U :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hUp)
  filter_upwards [hae] with y hy hxy
  obtain ⟨t, ht, ha⟩ := radialChartSlope_cover x y (Ne.symm hxy)
  obtain ⟨o, he⟩ := pinnedRadialDirection_eq_lineDirectionMap x y t ht
  refine ⟨t, ht, ha, lt_of_not_ge fun hle => hy (subset_toMeasurable μ T ?_)⟩
  show pinnedRadialDirection x y ∈ T
  rw [he]
  exact mem_iUnion.mpr ⟨(t, o), mem_image_of_mem _ hle⟩

/-! ### The set of joining lines -/

/-- Joining-line parameters of a pin with the targets of `Y`, in every
admissible chart with slope in `[-1, 1]`. -/
def radialLineSet (x : PlanePoint) (Y : Set PlanePoint) : Set PlanePoint :=
  {z | ∃ y ∈ Y, y ≠ x ∧ ∃ t : Bool,
    (radialChartPoint t y) 0 ≠ (radialChartPoint t x) 0 ∧
    |radialChartSlope t x y| ≤ 1 ∧ z = radialJoiningParameters t x y}

/-- The slope of a direction read in chart `t`. -/
def radialDirectionSlope (t : Bool) (e : PlanePoint) : ℝ :=
  (radialChartPoint t e) 1 / (radialChartPoint t e) 0

/-- Line parameters through the pin with the slope of a direction. -/
def radialLineOfDirection (t : Bool) (x e : PlanePoint) : PlanePoint :=
  lineParameters (radialDirectionSlope t e)
    (radialChartIntercept t x (radialDirectionSlope t e))

/-- The bounded slope arc in a chart and orientation. -/
def radialDirectionArc (t o : Bool) : Set PlanePoint :=
  {e | (if o then -radialChartPoint t e else radialChartPoint t e) ∈
    radialSlopeDirection '' Icc (-1) 1}

private theorem radialLineParameters_sub (c0 c1 a a' : ℝ) :
    lineParameters a (c1 - a * c0) - lineParameters a' (c1 - a' * c0) =
      (a - a') • lineParameters 1 (-c0) := by
  ext i
  fin_cases i <;> simp; ring

/-- On each bounded arc the line of a direction is Lipschitz in the
direction. -/
theorem radialLineOfDirection_lipschitzOn (t o : Bool) (x : PlanePoint) :
    LipschitzOnWith (4 * ‖lineParameters 1 (-(radialChartPoint t x) 0)‖₊)
      (radialLineOfDirection t x) (radialDirectionArc t o) := by
  set v := lineParameters 1 (-(radialChartPoint t x) 0)
  have hq : ∀ e ∈ radialDirectionArc t o, ∀ e' ∈ radialDirectionArc t o,
      |radialDirectionSlope t e - radialDirectionSlope t e'| ≤ 4 * dist e e' := by
    intro e he e' he'
    have hL := radialSlopeDirection_inverse_lipschitz.dist_le_mul _ he _ he'
    rw [Real.dist_eq] at hL
    cases o
    · simp only [Bool.false_eq_true, ite_false] at hL
      simpa only [radialDirectionSlope, radialChartPoint_dist, NNReal.coe_ofNat] using hL
    · simp only [ite_true, PiLp.neg_apply, neg_div_neg_eq, dist_neg_neg] at hL
      simpa only [radialDirectionSlope, radialChartPoint_dist, NNReal.coe_ofNat] using hL
  apply LipschitzOnWith.of_dist_le_mul
  intro e he e' he'
  rw [dist_eq_norm]
  unfold radialLineOfDirection radialChartIntercept
  rw [radialLineParameters_sub, norm_smul, Real.norm_eq_abs]
  push_cast
  have hv : 0 ≤ ‖v‖ := norm_nonneg _
  calc |radialDirectionSlope t e - radialDirectionSlope t e'| * ‖v‖
      ≤ (4 * dist e e') * ‖v‖ := mul_le_mul_of_nonneg_right (hq e he e' he') hv
    _ = 4 * ‖v‖ * dist e e' := by ring

/-- Every joining line is the line of its radial direction, which lies on
a bounded arc. -/
theorem radialLineSet_subset (x : PlanePoint) (Y : Set PlanePoint) :
    radialLineSet x Y ⊆ ⋃ q : Bool × Bool, radialLineOfDirection q.1 x ''
      (pinnedRadialDirection x '' (Y \ {x}) ∩ radialDirectionArc q.1 q.2) := by
  rintro z ⟨y, hyY, hyx, t, ht, ha, rfl⟩
  obtain ⟨o, he⟩ := pinnedRadialDirection_eq_lineDirectionMap x y t ht
  refine mem_iUnion.mpr ⟨(t, o), pinnedRadialDirection x y,
    ⟨⟨y, ⟨hyY, hyx⟩, rfl⟩, ?_⟩, ?_⟩
  · have hc : radialChartPoint t (pinnedRadialDirection x y) =
        if o then -radialSlopeDirection (radialJoiningParameters t x y 0)
        else radialSlopeDirection (radialJoiningParameters t x y 0) := by
      rw [he, radialLineDirectionMap, radialChartPoint_involutive t]
    have hmem : radialSlopeDirection (radialJoiningParameters t x y 0) ∈
        radialSlopeDirection '' Icc (-1) 1 := by
      refine mem_image_of_mem _ (abs_le.mp ?_)
      simpa only [radialJoiningParameters, lineParameters_zero] using ha
    cases o <;> simpa [radialDirectionArc, hc] using hmem
  · have hc : radialChartPoint t (pinnedRadialDirection x y) =
        if o then -radialSlopeDirection (radialJoiningParameters t x y 0)
        else radialSlopeDirection (radialJoiningParameters t x y 0) := by
      rw [he, radialLineDirectionMap, radialChartPoint_involutive t]
    have hs : radialDirectionSlope t (pinnedRadialDirection x y) =
        radialChartSlope t x y := by
      have h0 := radialSlopeDirection_slope (radialJoiningParameters t x y 0)
      have hz : radialJoiningParameters t x y 0 = radialChartSlope t x y := by
        simp only [radialJoiningParameters, lineParameters_zero]
      rw [hz] at h0
      cases o
      · simpa [radialDirectionSlope, hc, hz] using h0
      · simpa [radialDirectionSlope, hc, hz, neg_div_neg_eq] using h0
    simp only [radialLineOfDirection, hs, radialJoiningParameters]

/-- The joining lines have Hausdorff dimension at most that of the radial
image. Csörnyei–Stull, proof of Theorem 1.3. -/
theorem dimH_radialLineSet_le (x : PlanePoint) (Y : Set PlanePoint) :
    dimH (radialLineSet x Y) ≤ dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  refine (dimH_mono (radialLineSet_subset x Y)).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun q => ?_
  refine ((radialLineOfDirection_lipschitzOn q.1 q.2 x).mono inter_subset_right).dimH_image_le.trans ?_
  exact dimH_mono inter_subset_left

/-- **Radial line Hausdorff oracle.** For a pin `x` and a target set `Y`
there is an oracle `H` such that, relative to every oracle computing `H`,
the parameters of every joining line in an admissible chart have effective
dimension at most `dim_H R_x(Y)`. Hausdorff point-to-set principle;
Csörnyei–Stull, (8), used in the final step of the proof of Theorem 1.3. -/
theorem exists_radialLineHausdorffOracle (x : PlanePoint) (Y : Set PlanePoint) :
    ∃ H : Set ℕ, ∀ J : Set ℕ, charOracle H ≤ᵀ charOracle J →
      ∀ y ∈ Y, y ≠ x → ∀ t : Bool,
        (radialChartPoint t y) 0 ≠ (radialChartPoint t x) 0 →
        |radialChartSlope t x y| ≤ 1 →
        (staticPointDimensions (euclideanPresentation 2) J
          (radialJoiningParameters t x y)).1 ≤
        dimH (pinnedRadialDirection x '' (Y \ {x})) := by
  obtain ⟨H, hH⟩ := hausdorffAchievingOracle (euclideanPresentation 2) (radialLineSet x Y)
  refine ⟨H, fun J hJ y hy hyx t ht ha => ?_⟩
  have hs := hausdorffAchievingOracle_stable (euclideanPresentation 2)
    (radialLineSet x Y) H J hH hJ
  exact ((le_iSup₂_of_le (radialJoiningParameters t x y)
    ⟨y, hy, hyx, t, ht, ha, rfl⟩ le_rfl).trans hs).trans (dimH_radialLineSet_le x Y)

end

end Kolmogorov.PointToSet
