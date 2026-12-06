/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWVerticalMultiplier
import Mathlib.MeasureTheory.Integral.Prod

/-! # Compact frequency kernels for an averaged line measure -/

namespace EffectiveDimension

open Set MeasureTheory
open scoped ENNReal SchwartzMap

/-- The phase from the intercept coordinate, in the Fourier
normalization with frequency multiplier 2π. -/
noncomputable def lineFrequencyPhase (τ v : ℝ) : ℂ :=
  Complex.exp ((↑(-(2*Real.pi*τ*v)) : ℂ) * Complex.I)

theorem norm_lineFrequencyPhase (τ v : ℝ) : ‖lineFrequencyPhase τ v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- A translated horizontal frequency profile averaged against the
line-coordinate measure, with an independent vertical multiplier. -/
noncomputable def lineFrequencyKernel
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) (p : ℝ × ℝ) : ℂ :=
  m p.2 * ∫ x : ℝ × ℝ, K (p.1 - p.2*x.1) * lineFrequencyPhase p.2 x.2 ∂ν

theorem measurable_lineFrequencyKernel
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    Measurable (lineFrequencyKernel m K ν) := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun p =>
    K (p.1.1 - p.1.2*p.2.1) * lineFrequencyPhase p.1.2 p.2.2
  have hξ : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 - p.1.2*p.2.1) :=
    continuous_fst.fst.sub (continuous_fst.snd.mul continuous_snd.fst)
  have hphase : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      lineFrequencyPhase p.1.2 p.2.2) := by
    unfold lineFrequencyPhase
    fun_prop
  have hF : Continuous F := (K.continuous.comp hξ).mul hphase
  have hG : Measurable (fun p : ℝ × ℝ => ∫ x, F (p,x) ∂ν) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  exact (m.continuous.measurable.comp measurable_snd).mul hG

theorem norm_lineFrequencyKernel_le
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (p : ℝ × ℝ) :
    ‖lineFrequencyKernel m K ν p‖ ≤
      (SchwartzMap.seminorm ℝ 0 0) m *
        ((SchwartzMap.seminorm ℝ 0 0) K * ν.real univ) := by
  have hK : ‖∫ x : ℝ × ℝ, K (p.1-p.2*x.1) * lineFrequencyPhase p.2 x.2 ∂ν‖ ≤
      (SchwartzMap.seminorm ℝ 0 0) K * ν.real univ := by
    apply norm_integral_le_of_norm_le_const
    apply ae_of_all
    intro x
    rw [norm_mul, norm_lineFrequencyPhase, mul_one]
    exact SchwartzMap.norm_le_seminorm ℝ K _
  rw [lineFrequencyKernel, norm_mul]
  refine mul_le_mul (SchwartzMap.norm_le_seminorm ℝ m _) hK (norm_nonneg _) ?_
  apply apply_nonneg

/-- Bounded slopes and one-dimensional cutoff radii place the kernel
inside an explicit compact frequency rectangle. -/
theorem lineFrequencyKernel_hasCompactSupport
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) {T X U : ℝ}
    (hT : 0 ≤ T) (hm : ∀ τ : ℝ, T ≤ |τ| → m τ = 0)
    (hK : ∀ ξ : ℝ, X ≤ |ξ| → K ξ = 0)
    (hν : ∀ᵐ x ∂ν, |x.1| ≤ U) :
    HasCompactSupport (lineFrequencyKernel m K ν) := by
  let A := X + T * max U 0
  refine HasCompactSupport.intro
    ((isCompact_Icc (a := -A) (b := A)).prod (isCompact_Icc (a := -T) (b := T))) ?_
  intro p hp
  by_cases ht : T ≤ |p.2|
  · rw [lineFrequencyKernel, hm p.2 ht, zero_mul]
  · have ht' : |p.2| ≤ T := le_of_lt (lt_of_not_ge ht)
    have hx : A ≤ |p.1| := by
      apply le_of_lt
      by_contra! hn
      exact hp ⟨abs_le.mp hn, abs_le.mp ht'⟩
    have hz : ∀ᵐ x : ℝ × ℝ ∂ν, K (p.1 - p.2*x.1) * lineFrequencyPhase p.2 x.2 = 0 := by
      filter_upwards [hν] with x hu
      have hprod : |p.2*x.1| ≤ T * max U 0 := by
        rw [abs_mul]
        exact mul_le_mul ht' (hu.trans (le_max_left _ _)) (abs_nonneg _) hT
      have hdiff : X ≤ |p.1-p.2*x.1| := by
        have htri : |p.1| ≤ |p.1-p.2*x.1| + |p.2*x.1| := by
          calc
            |p.1| = |(p.1-p.2*x.1) + p.2*x.1| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        dsimp [A] at hx
        linarith
      rw [hK _ hdiff, zero_mul]
    rw [lineFrequencyKernel, integral_congr_ae hz, integral_zero, mul_zero]

theorem lineFrequencyKernel_memLp_two
    (m K : 𝓢(ℝ, ℂ)) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {T X U : ℝ} (hT : 0 ≤ T) (hm : ∀ τ : ℝ, T ≤ |τ| → m τ = 0)
    (hK : ∀ ξ : ℝ, X ≤ |ξ| → K ξ = 0)
    (hν : ∀ᵐ x ∂ν, |x.1| ≤ U) :
    MemLp (lineFrequencyKernel m K ν) 2 volume :=
  (lineFrequencyKernel_hasCompactSupport m K ν hT hm hK hν).memLp_of_bound
    (measurable_lineFrequencyKernel m K ν).aestronglyMeasurable _
    (ae_of_all _ (norm_lineFrequencyKernel_le m K ν))

end EffectiveDimension
