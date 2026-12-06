/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWGaussianHighLow
import EffectiveDimension.Distance.RWGaussianSums

/-!
# Gaussian line measures and their spectra

For the Ren–Wang high–low inequality (arXiv:2308.08819v3, Proposition 2.6) a tube `T` with slope `a` and intercept `b`
is represented by the line measure `rwLineMeas a b`: the push-forward of `e^{-x²} dx` under `x ↦ (x, a x + b)`. Its
characteristic function is explicit (`charFun_rwLineMeas`):

  `ν̂_{a,b}(ξ) = √π · e^{i b ξ₁} · e^{-(ξ₀ + a ξ₁)²/4}`.

For a family of tubes `(kδ, jδ)` grouped by slope `k`, Cauchy–Schwarz over the slopes gives
(`norm_charFun_rwTubes_sq_le`)

  `|ν̂(ξ)|² ≤ π (Σ_k G_k(ξ)) (Σ_k G_k(ξ) |D_k(ξ₁)|²)`, `G_k = e^{-(ξ₀ + kδξ₁)²/4}`, `D_k(t) = Σ_j e^{i jδ t}`,

the pointwise form of the paper's "through each `ξ ∉ B` at most `S` many directions".
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Complex Finset
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

noncomputable section

/-- The Gaussian weight `e^{-x²} dx` on `ℝ`. -/
def rwGaussWeight : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-x ^ 2))

instance : IsFiniteMeasure rwGaussWeight := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  have h := integrable_exp_neg_mul_sq (b := 1) one_pos
  simpa using h.hasFiniteIntegral

/-- The point `(x, a x + b)` of the line `y = a x + b`. -/
def rwLinePt (a b x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, a * x + b]

theorem continuous_rwLinePt (a b : ℝ) : Continuous (rwLinePt a b) := by
  unfold rwLinePt
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

theorem inner_rwLinePt (a b x : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪rwLinePt a b x, ξ⟫_ℝ = x * ξ 0 + (a * x + b) * ξ 1 := by
  simp [rwLinePt, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- The Gaussian line measure of the line `y = a x + b`. -/
def rwLineMeas (a b : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) := rwGaussWeight.map (rwLinePt a b)

instance (a b : ℝ) : IsFiniteMeasure (rwLineMeas a b) := by
  unfold rwLineMeas; infer_instance

theorem integral_rwLineMeas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ)
    {g : EuclideanSpace ℝ (Fin 2) → E} (hg : Continuous g) :
    ∫ y, g y ∂(rwLineMeas a b) = ∫ x : ℝ, Real.exp (-x ^ 2) • g (rwLinePt a b x) := by
  rw [rwLineMeas, integral_map (continuous_rwLinePt a b).aemeasurable hg.aestronglyMeasurable,
    rwGaussWeight, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **The spectrum of a line measure.** -/
theorem charFun_rwLineMeas (a b : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (rwLineMeas a b) ξ = (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
      (Complex.exp (I * (b * ξ 1 : ℝ)) * (Real.exp (-((ξ 0 + a * ξ 1) ^ 2 / 4)) : ℂ)) := by
  rw [charFun_apply, integral_rwLineMeas a b (by fun_prop)]
  have e : ∀ x : ℝ, Real.exp (-x ^ 2) • Complex.exp (⟪rwLinePt a b x, ξ⟫_ℝ * I) =
      Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + (I * ((ξ 0 + a * ξ 1 : ℝ) : ℂ)) * x + I * ((b * ξ 1 : ℝ) : ℂ)) := by
    intro x
    rw [inner_rwLinePt, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [e]
  rw [integral_cexp_quadratic (by simp) _ _]
  have e2 : (Real.pi : ℂ) / -(-1 : ℂ) = (Real.pi : ℂ) := by ring
  rw [e2, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_pi_cpow_half : ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ ^ 2 = Real.pi := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  norm_num

/-- The tube family: one line measure per dual cell `T`, slope `T.1 δ`, intercept `T.2 δ`. -/
def rwTubes (δ : ℝ) (Tset : Finset (ℤ × ℤ)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ T ∈ Tset, rwLineMeas (T.1 * δ) (T.2 * δ)

instance (δ : ℝ) (Tset : Finset (ℤ × ℤ)) : IsFiniteMeasure (rwTubes δ Tset) := by
  unfold rwTubes; infer_instance

theorem charFun_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ i, IsFiniteMeasure (μ i)] (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (∑ i ∈ s, μ i) ξ = ∑ i ∈ s, charFun (μ i) ξ := by
  simp_rw [charFun_apply]
  rw [integral_finsetSum_measure]
  intro i _
  exact (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
    rw [Complex.norm_exp_ofReal_mul_I])

/-- The intercept sum `D_k(t) = Σ_{T ∈ Tset, T.1 = k} e^{i T.2 δ t}`. -/
def rwInterceptSum (δ : ℝ) (Tset : Finset (ℤ × ℤ)) (k : ℤ) (t : ℝ) : ℂ :=
  ∑ T ∈ Tset.filter (fun T => T.1 = k), Complex.exp (I * ((T.2 * δ * t : ℝ) : ℂ))

/-- The slope weight `G_k(ξ) = e^{-(ξ₀ + kδξ₁)²/4}`. -/
def rwSlopeWeight (δ : ℝ) (k : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-((ξ 0 + (k : ℝ) * δ * ξ 1) ^ 2 / 4))

theorem charFun_rwTubes (δ : ℝ) (Tset : Finset (ℤ × ℤ)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (rwTubes δ Tset) ξ = (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
      ∑ k ∈ Tset.image Prod.fst, (rwSlopeWeight δ k ξ : ℂ) * rwInterceptSum δ Tset k (ξ 1) := by
  rw [rwTubes, charFun_finset_sum]
  simp_rw [charFun_rwLineMeas]
  rw [← mul_sum]
  congr 1
  symm
  rw [sum_image' (f := fun k => (rwSlopeWeight δ k ξ : ℂ) * rwInterceptSum δ Tset k (ξ 1))
    (fun T : ℤ × ℤ => Complex.exp (I * ((T.2 * δ * ξ 1 : ℝ) : ℂ)) *
    (Real.exp (-((ξ 0 + T.1 * δ * ξ 1) ^ 2 / 4)) : ℂ))]
  intro T _
  rw [rwInterceptSum, mul_sum]
  refine sum_congr rfl fun T' hT' => ?_
  rw [(mem_filter.mp hT').2, rwSlopeWeight]
  ring

/-- **Cauchy–Schwarz over the slopes.** -/
theorem norm_charFun_rwTubes_sq_le (δ : ℝ) (Tset : Finset (ℤ × ℤ)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖charFun (rwTubes δ Tset) ξ‖ ^ 2 ≤ Real.pi *
      ((∑ k ∈ Tset.image Prod.fst, rwSlopeWeight δ k ξ) *
        ∑ k ∈ Tset.image Prod.fst, rwSlopeWeight δ k ξ * ‖rwInterceptSum δ Tset k (ξ 1)‖ ^ 2) := by
  rw [charFun_rwTubes, norm_mul, mul_pow, norm_pi_cpow_half]
  gcongr
  set K := Tset.image Prod.fst
  have hG : ∀ k, 0 ≤ rwSlopeWeight δ k ξ := fun k => (Real.exp_pos _).le
  calc ‖∑ k ∈ K, (rwSlopeWeight δ k ξ : ℂ) * rwInterceptSum δ Tset k (ξ 1)‖ ^ 2
      ≤ (∑ k ∈ K, Real.sqrt (rwSlopeWeight δ k ξ) *
          (Real.sqrt (rwSlopeWeight δ k ξ) * ‖rwInterceptSum δ Tset k (ξ 1)‖)) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG k), ← mul_assoc,
          Real.mul_self_sqrt (hG k)]
    _ ≤ (∑ k ∈ K, Real.sqrt (rwSlopeWeight δ k ξ) ^ 2) *
          ∑ k ∈ K, (Real.sqrt (rwSlopeWeight δ k ξ) * ‖rwInterceptSum δ Tset k (ξ 1)‖) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq K _ _
    _ = _ := by
        congr 1
        · exact sum_congr rfl fun k _ => Real.sq_sqrt (hG k)
        · exact sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hG k)]

end

end Kolmogorov.PointToSet
