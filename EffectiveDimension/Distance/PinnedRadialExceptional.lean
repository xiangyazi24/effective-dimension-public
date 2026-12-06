/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRadialMeasure

/-! Borel exceptional sets for the radial projection bound of Orponen,
Theorem 1.11. -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal NNReal

/-- Any finite upper bound on the Hausdorff dimension of a planar set
persists after passing to a Borel superset. -/
theorem exists_measurable_superset_dimH_le
    {S : Set PlanePoint} {d : ℝ≥0} (hS : dimH S ≤ (d : ℝ≥0∞)) :
    ∃ B : Set PlanePoint, MeasurableSet B ∧ S ⊆ B ∧ dimH B ≤ (d : ℝ≥0∞) := by
  let q (n : ℕ) : ℝ≥0 := d + 1 / ((n : ℝ≥0) + 1)
  let T (n : ℕ) := toMeasurable (Measure.hausdorffMeasure (q n : ℝ)) S
  let B := ⋂ n, T n
  refine ⟨B, MeasurableSet.iInter (fun n => measurableSet_toMeasurable _ _), ?_, ?_⟩
  · exact subset_iInter fun n => subset_toMeasurable _ _
  · apply dimH_le
    intro e he
    by_contra h
    have hde : d < e := by exact_mod_cast lt_of_not_ge h
    have hdere : (d : ℝ) < (e : ℝ) := by exact_mod_cast hde
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hdere)
    have hqn : q n < e := by
      have hqr : (q n : ℝ) < (e : ℝ) := by
        change (↑(d + 1 / ((n : ℝ≥0) + 1)) : ℝ) < (e : ℝ)
        push_cast
        linarith
      exact_mod_cast hqr
    have hqd : (d : ℝ≥0∞) < (q n : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe]
      dsimp only [q]
      exact lt_add_of_pos_right _ (by positivity)
    have hz : Measure.hausdorffMeasure (q n : ℝ) B = 0 := by
      apply le_antisymm _ bot_le
      calc
        _ ≤ Measure.hausdorffMeasure (q n : ℝ) (T n) :=
          measure_mono (iInter_subset T n)
        _ = Measure.hausdorffMeasure (q n : ℝ) S := measure_toMeasurable _
        _ = 0 := hausdorffMeasure_of_dimH_lt (hS.trans_lt hqd)
    have hne : Measure.hausdorffMeasure (e : ℝ) B = 0 := by
      apply le_antisymm _ bot_le
      exact (Measure.hausdorffMeasure_mono (by exact_mod_cast hqn.le) _).trans_eq hz
    simp [hne] at he

/-- Centres outside the support whose radial pushforward fails absolute
continuity. This set does not depend on the energy exponent. -/
def radialBadCentres (μ : Measure PlanePoint) : Set PlanePoint :=
  {x | x ∉ μ.support ∧ ¬ radialPushforward μ x ≪ planarArcLength}

/-- Take the upper endpoint of dimension bounds for one fixed set. -/
theorem radial_dimension_bound_at_exponent
    {S : Set PlanePoint} {t : ℝ} (ht : 1 < t)
    (h : ∀ s : ℝ, 1 < s → s < t → dimH S ≤ ENNReal.ofReal (2 - s)) :
    dimH S ≤ ENNReal.ofReal (2 - t) := by
  by_contra hn
  obtain ⟨c, hc₁, hc₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge hn)
  have hcp : 0 < (c : ℝ) := by
    have hc : (0 : ℝ≥0∞) < (c : ℝ≥0∞) := bot_le.trans_lt hc₁
    exact_mod_cast hc
  have hc₁' : ENNReal.ofReal (2 - t) < ENNReal.ofReal (c : ℝ) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hc₁
  have htc : 2 - (c : ℝ) < t := by
    have hh := (ENNReal.ofReal_lt_ofReal_iff hcp).mp hc₁'
    linarith
  obtain ⟨s, hs₁, hs₂⟩ := exists_between (max_lt ht htc)
  have hsone : 1 < s := le_sup_left.trans_lt hs₁
  have hsc : ENNReal.ofReal (2 - s) < (c : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    apply (ENNReal.ofReal_lt_ofReal_iff hcp).mpr
    have hs₁' : 2 - (c : ℝ) < s := le_sup_right.trans_lt hs₁
    linarith
  exact (not_lt_of_ge (h s hsone hs₂)) (hsc.trans hc₂)

/-- The sharp Borel exceptional set follows from subcritical estimates
for the same bad-centre set. The subcritical estimates are the analytic
input of Orponen, Theorem 1.11. -/
theorem radialPushforward_ac_outside_of_subcritical_bounds
    (μ : Measure PlanePoint) {t : ℝ} (ht : 1 < t) (ht₂ : t ≤ 2)
    (h : ∀ s : ℝ, 1 < s → s < t →
      dimH (radialBadCentres μ) ≤ ENNReal.ofReal (2 - s)) :
    ∃ B : Set PlanePoint, MeasurableSet B ∧ dimH B ≤ ENNReal.ofReal (2 - t) ∧
      ∀ x : PlanePoint, x ∉ B ∪ μ.support →
        radialPushforward μ x ≪ planarArcLength := by
  classical
  let d : ℝ≥0 := ⟨2 - t, sub_nonneg.mpr ht₂⟩
  have hd : (d : ℝ≥0∞) = ENNReal.ofReal (2 - t) := by
    change (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  have hdim : dimH (radialBadCentres μ) ≤ (d : ℝ≥0∞) := by
    rw [hd]
    exact radial_dimension_bound_at_exponent ht h
  obtain ⟨B, hB, hsB, hdimB⟩ := exists_measurable_superset_dimH_le hdim
  refine ⟨B, hB, hdimB.trans_eq hd, ?_⟩
  intro x hx
  rw [mem_union, not_or] at hx
  by_contra hbad
  exact hx.1 (hsB ⟨hx.2, hbad⟩)


end Kolmogorov.PointToSet
