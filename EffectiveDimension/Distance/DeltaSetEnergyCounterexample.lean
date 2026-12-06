/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.DeltaSetEnergy
import EffectiveDimension.Geometry.DeltaRingExpansion

/-!
# Counterexample to O'Regan–Shmerkin–Wang, Lemma 2.7

A probability on an interval shorter than the diameter of a radius-`δ`
ball cannot have a nonempty union of such balls in its support, even if
its energy is finite.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- The one-dimensional instance of O'Regan–Shmerkin–Wang, Lemma 2.7,
with the constants in the two big-O bounds made explicit. -/
def oswLemma27PrintedOneDimensional : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∃ D : ℝ, 0 < D ∧
    ∀ δ K L : ℝ, 0 < δ → 1 ≤ K → 1 ≤ L →
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
        metricEnergy μ s ≤ ENNReal.ofReal K →
        ∃ A : Set ℝ, IsDeltaKappaSet δ (s / 2) (C * K * L) A ∧
          A ⊆ μ.support ∧ μ Aᶜ ≤ ENNReal.ofReal (D / L)

/-- O'Regan–Shmerkin–Wang, Lemma 2.7: the probability on the short
interval has finite energy but all radius-`1/2` delta-sets lying in its
support have complementary mass one, independently of the constant. -/
theorem osw_lemma27_interval_counterexample :
    ∃ (μ : Measure ℝ) (K : ℝ), IsProbabilityMeasure μ ∧ 1 ≤ K ∧
      metricEnergy μ (1 / 2) ≤ ENNReal.ofReal K ∧
      ∀ (C : ℝ) (A : Set ℝ), IsDeltaKappaSet (1 / 2) (1 / 4) C A →
        A ⊆ μ.support → μ Aᶜ = 1 := by
  set I : Set ℝ := Icc 0 (1 / 2) with hI
  set μ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict I with hμ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, hI, Real.volume_Icc, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hnull : μ Iᶜ = 0 := by
    rw [hμ, Measure.smul_apply, Measure.restrict_apply (measurableSet_Icc.compl),
      compl_inter_self, measure_empty, smul_eq_mul, mul_zero]
  have hsupp : μ.support ⊆ I :=
    Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.mpr hnull)
  have hb : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (4 * r ^ (1 : ℝ)) := by
    filter_upwards with x r hr
    rw [Real.rpow_one, hμ, Measure.smul_apply, smul_eq_mul]
    calc (2 : ℝ≥0∞) * (volume.restrict I) (ball x r)
        ≤ 2 * volume (ball x r) :=
          mul_le_mul_of_nonneg_left (Measure.restrict_le_self (ball x r)) bot_le
      _ = ENNReal.ofReal (4 * r) := by
        rw [Real.volume_ball, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hE := metricEnergy_le_of_prob (μ := μ) (C := 4) (t := 1 / 2) (s := 1)
    (by norm_num) (by norm_num) (by norm_num) hb
  have hfin : metricEnergy μ (1 / 2) < ⊤ :=
    hE.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energyConst_lt_top (by norm_num))⟩)
  let K := max 1 (metricEnergy μ (1 / 2)).toReal
  refine ⟨μ, K, hprob, le_max_left _ _, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · intro C A hA hsub
    obtain ⟨S, hS⟩ := hA.1
    have hempty : A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [hS] at hx
      obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hx
      have hball : closedBall c (1 / 2) ⊆ I := by
        intro y hy
        apply hsupp (hsub ?_)
        rw [hS]
        exact mem_iUnion₂.2 ⟨c, hc, hy⟩
      have hleft := hball (show c - 1 / 2 ∈ closedBall c (1 / 2) by
        rw [Real.closedBall_eq_Icc]; constructor <;> linarith)
      have hright := hball (show c + 1 / 2 ∈ closedBall c (1 / 2) by
        rw [Real.closedBall_eq_Icc]; constructor <;> linarith)
      have hl : 0 ≤ c - 1 / 2 := hleft.1
      have hr : c + 1 / 2 ≤ 1 / 2 := hright.2
      linarith
    simp [hempty]

/-- O'Regan–Shmerkin–Wang, Lemma 2.7 is false already in dimension one. -/
theorem osw_lemma27_printed_false : ¬ oswLemma27PrintedOneDimensional := by
  rintro ⟨C, -, h⟩
  obtain ⟨D, hD, hDprop⟩ := h (1 / 2) (by norm_num)
  obtain ⟨μ, K, hprob, hK, hE, hfail⟩ := osw_lemma27_interval_counterexample
  obtain ⟨A, hA, hsub, hmass⟩ :=
    hDprop (1 / 2) K (D + 1) (by norm_num) hK (by linarith) μ hprob hE
  have hA' : IsDeltaKappaSet (1 / 2) (1 / 4) (C * K * (D + 1)) A := by
    convert hA using 1; norm_num
  rw [hfail _ _ hA' hsub] at hmass
  have hlt : D / (D + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have : ENNReal.ofReal (D / (D + 1)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hlt
  exact (not_lt_of_ge hmass) this

end Kolmogorov.PointToSet
