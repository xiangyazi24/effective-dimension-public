/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.FurstenbergSets
import EffectiveDimension.Line.FurstenbergGeometry
import EffectiveDimension.Line.FurstenbergNormalization
import EffectiveDimension.Line.FurstenbergSelection
import EffectiveDimension.Line.PointsOnLines
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Dimension lower bounds for generalized Furstenberg sets

An oracle-wise lower bound for an (α, β)-generalized Furstenberg
set is obtained by choosing a high-dimensional direction,
transferring its dimension to the slope/intercept parameters,
and applying the lower point spectrum estimate on the resulting
line section. The point-to-set principle then yields the
classical Hausdorff dimension lower bound.

Reference: N. Lutz and D. M. Stull, "Bounding the dimension of
points on a line", Information and Computation 275 (2020),
Theorem 4.3.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal

/-- Letting the directional dimension slack tend to zero
recovers the closed lower bound involving α + min β α.
This is the final supremum step of Lutz–Stull (2020),
Theorem 4.3. -/
private theorem generalizedFurstenberg_endpoint
    (α β : ℝ) (hβ : 0 < β) (U : ℝ≥0∞)
    (happrox : ∀ ε : ℝ, 0 < ε → ε < β →
      ENNReal.ofReal (α + min (β - ε) α) ≤ U) :
    ENNReal.ofReal (α + min β α) ≤ U := by
  by_cases htop : U = ⊤
  · simp [htop]
  · apply (ENNReal.ofReal_le_iff_le_toReal htop).2
    by_contra hle
    have hgap : 0 < α + min β α - U.toReal := by
      have hlt : U.toReal < α + min β α := lt_of_not_ge hle
      linarith only [hlt]
    let ε : ℝ :=
      min (β / 2) ((α + min β α - U.toReal) / 2)
    have hεpos : 0 < ε := by
      dsimp only [ε]
      exact lt_min (half_pos hβ) (half_pos hgap)
    have hεβ : ε < β := by
      have hh : ε ≤ β / 2 := min_le_left _ _
      linarith only [hh, hβ]
    have hεgap : ε < α + min β α - U.toReal := by
      have hh :
          ε ≤ (α + min β α - U.toReal) / 2 := min_le_right _ _
      linarith only [hh, hgap]
    have hmin :
        min β α ≤ min (β - ε) α + ε := by
      rcases le_total β α with hβα | hαβ
      · have hsub : β - ε ≤ α := by
          linarith only [hβα, hεpos.le]
        rw [min_eq_left hβα, min_eq_left hsub]
        linarith
      · rw [min_eq_right hαβ]
        rcases le_total (β - ε) α with hsub | hsub
        · rw [min_eq_left hsub]
          linarith only [hαβ]
        · rw [min_eq_right hsub]
          linarith only [hεpos.le]
    have hbound :
        α + min (β - ε) α ≤ U.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (happrox ε hεpos hεβ)
    linarith only [hmin, hεgap, hbound]

/-- Every fixed oracle sees a point of sufficiently large lower
effective dimension in an (α, β)-generalized Furstenberg set.
The direction and the entire selected line section use the same
ambient oracle. Lutz–Stull (2020), Theorem 4.3, oracle-wise step. -/
theorem generalizedFurstenberg_oracle_pointSpectrum_lower
    (A : Set ℕ) (E : Set PlanePoint) (α β : ℝ)
    (hα : 0 < α ∧ α ≤ 1) (hβ : 0 < β ∧ β ≤ 1)
    (hF : IsGeneralizedFurstenberg α β E) :
    ENNReal.ofReal (α + min β α) ≤
      ⨆ z ∈ E,
        (staticPointDimensions (euclideanPresentation 2) A z).1 := by
  classical
  obtain ⟨J, hunit, hdimJ, hsections⟩ := hF
  let U : ℝ≥0∞ :=
    ⨆ z ∈ E,
      (staticPointDimensions (euclideanPresentation 2) A z).1
  change ENNReal.ofReal (α + min β α) ≤ U
  apply generalizedFurstenberg_endpoint α β hβ.1 U
  intro ε hεpos hεβ
  obtain ⟨e, heJ, hedim⟩ :=
    exists_direction_of_dimH A J β ε hdimJ ⟨hεpos, hεβ⟩
  have hnonvertical : e 0 ≠ 0 := by
    intro hvertical
    have hz :=
      vertical_unit_direction_lowerDimension_zero
        A e (hunit e heJ) hvertical
    rw [hz] at hedim
    exact ENNReal.not_lt_zero hedim
  obtain ⟨p, hp⟩ := hsections e heJ
  let a : ℝ := e 1 / e 0
  let b : ℝ := p 1 - a * p 0
  let S : Set RealPoint := lineAbscissas E a b
  have hparameters :
      ENNReal.ofReal (β - ε) ≤
        (staticPointDimensions (euclideanPresentation 2) A
          (lineParameters a b)).1 := by
    calc
      ENNReal.ofReal (β - ε) ≤
          (staticPointDimensions (euclideanPresentation 2) A e).1 :=
        hedim.le
      _ ≤ (staticPointDimensions (euclideanPresentation 1) A
          (euclideanOne a)).1 := by
        simpa only [a] using
          (unit_direction_dimension_le_slope A e
            (hunit e heJ) hnonvertical)
      _ ≤ (staticPointDimensions (euclideanPresentation 2) A
          (lineParameters a b)).1 :=
        slope_dimension_le_lineParameters A a b
  have hsection : ENNReal.ofReal α ≤ dimH S := by
    change ENNReal.ofReal α ≤ dimH (lineAbscissas E a b)
    rw [lineAbscissas_dimH]
    change ENNReal.ofReal α ≤
      dimH (E ∩ {z : PlanePoint |
        z 1 = (e 1 / e 0) * z 0 +
          (p 1 - (e 1 / e 0) * p 0)})
    rw [← lineCarrier_eq_graph_of_nonvertical p e hnonvertical]
    exact hp
  have hmin_nonneg : 0 ≤ min (β - ε) α :=
    le_min (sub_nonneg.mpr hεβ.le) hα.1.le
  have hmin :
      ENNReal.ofReal (min (β - ε) α) ≤
        min
          (staticPointDimensions (euclideanPresentation 2) A
            (lineParameters a b)).1
          (dimH S) := by
    apply le_min
    · exact (ENNReal.ofReal_le_ofReal
        (min_le_left (β - ε) α)).trans hparameters
    · exact (ENNReal.ofReal_le_ofReal
        (min_le_right (β - ε) α)).trans hsection
  have hlower :
      ENNReal.ofReal (α + min (β - ε) α) ≤
        dimH S +
          min
            (staticPointDimensions (euclideanPresentation 2) A
              (lineParameters a b)).1
            (dimH S) := by
    rw [ENNReal.ofReal_add hα.1.le hmin_nonneg]
    exact add_le_add hsection hmin
  have hline :=
    lineSection_pointSpectrum_lower A a b S
  have hsubset :
      (⨆ x ∈ S,
        (staticPointDimensions (euclideanPresentation 2) A
          (linePoint a b (x 0))).1) ≤ U := by
    refine iSup_le fun x => iSup_le fun hx => ?_
    have hxE : linePoint a b (x 0) ∈ E := hx
    exact le_iSup₂
      (f := fun z (_ : z ∈ E) =>
        (staticPointDimensions (euclideanPresentation 2) A z).1)
      (linePoint a b (x 0)) hxE
  calc
    ENNReal.ofReal (α + min (β - ε) α) ≤
        dimH S +
          min
            (staticPointDimensions (euclideanPresentation 2) A
              (lineParameters a b)).1
            (dimH S) := hlower
    _ ≤ (⨆ x ∈ S,
        (staticPointDimensions (euclideanPresentation 2) A
          (linePoint a b (x 0))).1) := hline
    _ ≤ U := hsubset

/-- Every (α, β)-generalized Furstenberg set in the plane has
Hausdorff dimension at least α + min β α.
This is Lutz–Stull (2020), Theorem 4.3. -/
theorem generalizedFurstenberg_dimH_lower
    (E : Set PlanePoint) (α β : ℝ)
    (hα : 0 < α ∧ α ≤ 1) (hβ : 0 < β ∧ β ≤ 1)
    (hF : IsGeneralizedFurstenberg α β E) :
    ENNReal.ofReal (α + min β α) ≤ dimH E := by
  obtain ⟨A, hA⟩ :=
    hausdorffAchievingOracle (euclideanPresentation 2) E
  exact
    (generalizedFurstenberg_oracle_pointSpectrum_lower
      A E α β hα hβ hF).trans hA

/-- When β/2 is strictly smaller than α and both parameters
are below one, the Lutz–Stull (2020), Theorem 4.3 bound
strictly improves the preceding maximum of the two classical
expressions for generalized Furstenberg sets. -/
theorem generalizedFurstenberg_strict_improvement (α β : ℝ)
    (hα : 0 < α ∧ α < 1) (hβ : 0 < β ∧ β < 1)
    (h : β / 2 < α) :
    α + max (β / 2) (α + β - 1) <
      α + min β α := by
  have hhalf : β / 2 < min β α :=
    lt_min (by linarith only [hβ.1]) h
  have hother : α + β - 1 < min β α :=
    lt_min (by linarith only [hα.2])
      (by linarith only [hβ.2])
  have hmax :
      max (β / 2) (α + β - 1) < min β α := by
    rcases le_total (β / 2) (α + β - 1) with hle | hle
    · rw [max_eq_right hle]
      exact hother
    · rw [max_eq_left hle]
      exact hhalf
  exact by linarith only [hmax]

end Kolmogorov.PointToSet
