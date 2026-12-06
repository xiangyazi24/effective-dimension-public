/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.PlanarDirectionRate

/-! # Exceptional directions for planar projections -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem axisDirections_dimH :
    dimH {e : Plane | e ∈ Metric.sphere 0 1 ∧ ∃ i, e i = 0} = 0 := by
  let f : Fin 4 → Plane := ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1],
    WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
  apply le_antisymm _ bot_le
  have hsub : {e : Plane | e ∈ Metric.sphere 0 1 ∧ ∃ i, e i = 0} ⊆ Set.range f := by
    rintro e ⟨he, i, hi⟩
    have hn : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using he
    have hs : (e 0)^2 + (e 1)^2 = 1 := by
      simpa only [hn, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) e).symm
    fin_cases i
    · have hz : e 0 = 0 := hi
      rw [hz, zero_pow (by decide), zero_add] at hs
      have hc : e 1 = 1 ∨ e 1 = -1 := by
        have h : (e 1 - 1) * (e 1 + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp h with h | h
        · left; linarith
        · right; linarith
      rcases hc with hc | hc
      · refine ⟨0, ?_⟩
        ext j
        fin_cases j <;> simp [f, hz, hc]
      · refine ⟨1, ?_⟩
        ext j
        fin_cases j <;> simp [f, hz, hc]
    · have hz : e 1 = 0 := hi
      rw [hz, zero_pow (by decide), add_zero] at hs
      have hc : e 0 = 1 ∨ e 0 = -1 := by
        have h : (e 0 - 1) * (e 0 + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp h with h | h
        · left; linarith
        · right; linarith
      rcases hc with hc | hc
      · refine ⟨2, ?_⟩
        ext j
        fin_cases j <;> simp [f, hz, hc]
      · refine ⟨3, ?_⟩
        ext j
        fin_cases j <;> simp [f, hz, hc]
  exact (dimH_mono hsub).trans_eq (Set.finite_range f).dimH_zero

/-- The directions with scalar projection dimension strictly below the threshold
have Hausdorff dimension at most that threshold. -/
theorem fiedlerStullTheorem27 (E : Set (EuclideanSpace ℝ (Fin 2))) (B : Set ℕ)
    (hB : OptimalHausdorffOracle (euclideanPresentation 2) E B)
    (s : ℝ≥0∞) (hs : 0 < s) (hsE : s ≤ dimH E) (hs1 : s ≤ 1) :
    dimH {e : EuclideanSpace ℝ (Fin 2) | e ∈ Metric.sphere 0 1 ∧
      dimH ((fun z => inner ℝ e z) '' E) < s} ≤ s := by
  classical
  let X : Set Plane := {e | e ∈ Metric.sphere 0 1 ∧ dimH ((fun z => inner ℝ e z) '' E) < s}
  let Y : Set Plane := {e | (staticPointDimensions (euclideanPresentation 2) B e).1 ≤ s}
  let Z : Set Plane := {e | e ∈ Metric.sphere 0 1 ∧ ∃ i, e i = 0}
  let F (π : Equiv.Perm (Fin 2)) := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π
  have hY : dimH Y ≤ s := (hausdorffLeSupPointDimension (euclideanPresentation 2) Y B).trans
    (iSup_le fun e => iSup_le fun (he : e ∈ Y) => he)
  have hBad : dimH (Z ∪ ⋃ π, (F π) ⁻¹' Y) ≤ s := by
    rw [dimH_union, dimH_iUnion]
    refine max_le ((axisDirections_dimH.trans_lt hs).le) (iSup_le fun π => ?_)
    exact ((F π).toIsometryEquiv.dimH_preimage Y).le.trans hY
  change dimH X ≤ s
  by_contra! hX
  have hsub : ¬ X ⊆ Z ∪ ⋃ π, (F π) ⁻¹' Y :=
    fun h => (not_lt_of_ge ((dimH_mono h).trans hBad)) hX
  obtain ⟨e, (he : e ∈ X), heout⟩ := Set.not_subset.mp hsub
  obtain ⟨heSphere, heProjection⟩ := he
  have hnorm : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using heSphere
  have hne : ∀ i, e i ≠ 0 := fun i hi => heout (Or.inl ⟨heSphere, i, hi⟩)
  have hDim (π : Equiv.Perm (Fin 2)) : s <
      (staticPointDimensions (euclideanPresentation 2) B (F π e)).1 := by
    apply lt_of_not_ge
    intro h
    exact heout (Or.inr (Set.mem_iUnion.mpr ⟨π, h⟩))
  let c := s.toReal
  have hsfin : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs1
  have hcs : ENNReal.ofReal c = s := ENNReal.ofReal_toReal hsfin
  have hc1 : c ≤ 1 := by simpa [c] using ENNReal.toReal_mono ENNReal.one_ne_top hs1
  obtain ⟨t, ht₀, hpt, hts⟩ := ENNReal.lt_iff_exists_real_btwn.mp heProjection
  have ht : 0 < t := lt_of_le_of_ne ht₀ (by
    intro h
    simp [← h] at hpt)
  have htc : t < c := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht₀).mp (hts.trans_eq hcs.symm)
  obtain ⟨b, htb, hbc⟩ := exists_between htc
  have htE : t ≤ (dimH E).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Real.dimH_ne_top E)]
    exact hts.le.trans hsE
  obtain ⟨D, hD, hSlope⟩ := planar_directionSlope_of_permutedDimension B e
    (hbc.le.trans hc1) hbc
    (fun π => hcs.trans_lt (hDim π))
  exact hpt.not_ge (projectionDimH_ge_of_optimalOracle_directionSlope E B hB e hnorm hne
    t b D ht htE htb (hbc.le.trans hc1) hD hSlope)

/-- The same exceptional-set estimate for a set admitting some optimal oracle. -/
theorem fiedlerStullTheorem1 (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hE : ∃ B, OptimalHausdorffOracle (euclideanPresentation 2) E B)
    (s : ℝ≥0∞) (hs : 0 < s) (hsE : s ≤ dimH E) (hs1 : s ≤ 1) :
    dimH {e : EuclideanSpace ℝ (Fin 2) | e ∈ Metric.sphere 0 1 ∧
      dimH ((fun z => inner ℝ e z) '' E) < s} ≤ s := by
  obtain ⟨B, hB⟩ := hE
  exact fiedlerStullTheorem27 E B hB s hs hsE hs1

end Kolmogorov.PointToSet
