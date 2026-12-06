/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWLineKernel

/-!
# Ren–Wang, Proposition 2.6: the high–low inequality for points and tubes

Ren–Wang, arXiv:2308.08819v3, Proposition 2.6 (text l. 268–330), in a Gaussian form. Points are cell corners `δp`
with weights `w_p ≥ 0` (`rwPoints`), tubes are Gaussian line measures of `y = (T.1 δ) x + T.2 δ` with
`|T.1 δ| ≤ 1` (`rwTubes`). Near-incidence at thickness `K` is a vertical offset at most `Kδ` (`RWNear`), and
`rwInc δ K P w T = Σ_p w_p #{T : RWNear δ K p T}` is the weighted incidence count.

`rw_high_low`: for `ρ > 0`, `D ≥ 0` and every `t > 0`, with `σ = δ² + 4ρ²`,

  `(4π/δ) e^{-(5+(K+1)²)} I_K ≤ (π/(δ²/4+ρ²)) √(2πσ) (I_D + e^{-(Dδ)²/(4σ)} (Σw) |T|)
      + (t/2) (64π/δ²) Σ w² + (1/(2t)) π (40 + 120ρ/δ) (16π/δ) |T|`.

The left side is the Gaussian pairing at scale `δ` (`lintegral_pair_rwPoints_rwTubes_ge`), the first term on the right the pairing
at scale `√(δ²+4ρ²)` (`lintegral_pair_rwPoints_rwTubes_le`, `sum_exp_offset_le`), and the last two the high-frequency part
(`gaussian_high_low`, `integral_highweight_rwPoints_le`, `integral_highweight_rwTubes_le`).

With `S = ρ/δ` and `t` chosen to balance the last two terms (`rw_high_low_sqrt`), the high part is
`≲ (S δ^{-1} |T| Σ w²)^{1/2}`, the printed form; the low part is the incidence count at thickness `D` divided by `S`,
plus a Gaussian tail that replaces the `δ^{10}` error of (4).
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

/-- The vertical offset of the cell corner `δp` from the line of `T`. -/
def rwOffset (δ : ℝ) (p T : ℤ × ℤ) : ℝ := (p.2 : ℝ) * δ - (T.1 * δ) * (p.1 * δ) - T.2 * δ

/-- Near-incidence at thickness `K`. -/
def RWNear (δ K : ℝ) (p T : ℤ × ℤ) : Prop := |rwOffset δ p T| ≤ K * δ

instance (δ K : ℝ) (p T : ℤ × ℤ) : Decidable (RWNear δ K p T) := by unfold RWNear; infer_instance

/-- The weighted incidence count. -/
def rwInc (δ K : ℝ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (Tset : Finset (ℤ × ℤ)) : ℝ :=
  ∑ p ∈ P, w p * ((Tset.filter (RWNear δ K p)).card : ℝ)

/-- The pair lintegral of points against tubes. -/
theorem lintegral_pair_rwPoints_rwTubes (δ σ : ℝ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (Tset : Finset (ℤ × ℤ)) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (Real.exp (-‖z.1 - z.2‖ ^ 2 / σ)) ∂((rwPoints δ P w).prod (rwTubes δ Tset)) =
      ∑ p ∈ P, ENNReal.ofReal (w p) * ∑ T ∈ Tset,
        ∫⁻ y, ENNReal.ofReal (Real.exp (-‖rwCell δ p - y‖ ^ 2 / σ)) ∂(rwLineMeas (T.1 * δ) (T.2 * δ)) := by
  rw [lintegral_prod _ (by fun_prop)]
  simp only [rwPoints, rwTubes, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac]
  rfl

theorem lintegral_pair_rwPoints_rwTubes_le {δ σ : ℝ} (hσ : 0 < σ) (P : Finset (ℤ × ℤ))
    {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p) {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, |(T.1 : ℝ) * δ| ≤ 1) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (Real.exp (-‖z.1 - z.2‖ ^ 2 / σ)) ∂((rwPoints δ P w).prod (rwTubes δ Tset)) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi * σ) *
        ∑ p ∈ P, w p * ∑ T ∈ Tset, Real.exp (-rwOffset δ p T ^ 2 / (4 * σ))) := by
  rw [lintegral_pair_rwPoints_rwTubes, mul_sum P,
    ENNReal.ofReal_sum_of_nonneg fun p _ => by have := hw p; positivity]
  refine sum_le_sum fun p _ => ?_
  rw [mul_left_comm (Real.sqrt _), ENNReal.ofReal_mul (hw p)]
  gcongr
  rw [mul_sum Tset, ENNReal.ofReal_sum_of_nonneg fun T _ => by positivity]
  gcongr with T hT'
  exact lintegral_kernel_rwLineMeas_le hσ (hT T hT') δ p

theorem lintegral_pair_rwPoints_rwTubes_ge {δ K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, 0 ≤ (p.1 : ℝ) * δ ∧ (p.1 : ℝ) * δ ≤ 1) {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p)
    {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, |(T.1 : ℝ) * δ| ≤ 1) :
    ENNReal.ofReal (δ * Real.exp (-(5 + (K + 1) ^ 2)) * rwInc δ K P w Tset) ≤
      ∫⁻ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (Real.exp (-‖z.1 - z.2‖ ^ 2 / δ ^ 2)) ∂((rwPoints δ P w).prod (rwTubes δ Tset)) := by
  rw [lintegral_pair_rwPoints_rwTubes, rwInc, mul_sum P,
    ENNReal.ofReal_sum_of_nonneg fun p _ => by have := hw p; positivity]
  refine sum_le_sum fun p hp => ?_
  rw [show δ * Real.exp (-(5 + (K + 1) ^ 2)) * (w p * ((Tset.filter (RWNear δ K p)).card : ℝ)) =
      w p * ∑ _T ∈ Tset.filter (RWNear δ K p), δ * Real.exp (-(5 + (K + 1) ^ 2)) by
    rw [sum_const, nsmul_eq_mul]; ring,
    ENNReal.ofReal_mul (hw p), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  gcongr
  refine (sum_le_sum fun T hT' => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
  have hT'' := mem_filter.mp hT'
  exact lintegral_kernel_rwLineMeas_ge hδ hδ1 (hT T hT''.1) (hP p hp).1 (hP p hp).2 hT''.2

/-- The far-tube sum splits into near tubes and a Gaussian tail. -/
theorem sum_exp_offset_le {δ σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D) (hδ : 0 < δ) (p : ℤ × ℤ)
    (Tset : Finset (ℤ × ℤ)) :
    ∑ T ∈ Tset, Real.exp (-rwOffset δ p T ^ 2 / (4 * σ)) ≤
      ((Tset.filter (RWNear δ D p)).card : ℝ) + Real.exp (-(D * δ) ^ 2 / (4 * σ)) * Tset.card := by
  rw [← sum_filter_add_sum_filter_not Tset (RWNear δ D p)]
  gcongr
  · calc ∑ T ∈ Tset.filter (RWNear δ D p), Real.exp (-rwOffset δ p T ^ 2 / (4 * σ))
        ≤ ∑ _T ∈ Tset.filter (RWNear δ D p), (1 : ℝ) := sum_le_sum fun T _ =>
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (rwOffset δ p T)])
            (by positivity))
      _ = _ := by simp
  · calc ∑ T ∈ Tset.filter (fun T => ¬RWNear δ D p T), Real.exp (-rwOffset δ p T ^ 2 / (4 * σ))
        ≤ ∑ _T ∈ Tset.filter (fun T => ¬RWNear δ D p T), Real.exp (-(D * δ) ^ 2 / (4 * σ)) := by
          refine sum_le_sum fun T hT => Real.exp_le_exp.mpr ?_
          have h := (mem_filter.mp hT).2
          simp only [RWNear, not_le] at h
          have h2 : (D * δ) ^ 2 ≤ rwOffset δ p T ^ 2 := by
            rw [← sq_abs (rwOffset δ p T)]
            exact pow_le_pow_left₀ (by positivity) h.le 2
          rw [div_le_div_iff_of_pos_right (by positivity)]
          linarith
      _ ≤ Real.exp (-(D * δ) ^ 2 / (4 * σ)) * Tset.card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
          gcongr
          exact filter_subset _ _

theorem gaussPair_eq_lintegral (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (b : ℝ) :
    gaussPair μ ν b = Real.pi / b * (∫⁻ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (Real.exp (-‖z.1 - z.2‖ ^ 2 / (4 * b))) ∂(μ.prod ν)).toReal := by
  rw [gaussPair, finrank_euclideanSpace_fin, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop)]
  norm_num

/-- **Ren–Wang, Proposition 2.6** (Gaussian form, any `t > 0`). -/
theorem rw_high_low {δ ρ K D t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D) (ht : 0 < t)
    {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, 0 ≤ (p.1 : ℝ) * δ ∧ (p.1 : ℝ) * δ ≤ 1) {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p) {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, |(T.1 : ℝ) * δ| ≤ 1) :
    4 * Real.pi / δ * Real.exp (-(5 + (K + 1) ^ 2)) * rwInc δ K P w Tset ≤
      Real.pi / (δ ^ 2 / 4 + ρ ^ 2) * Real.sqrt (2 * Real.pi * (δ ^ 2 + 4 * ρ ^ 2)) *
          (rwInc δ D P w Tset + Real.exp (-(D * δ) ^ 2 / (4 * (δ ^ 2 + 4 * ρ ^ 2))) *
            (∑ p ∈ P, w p) * Tset.card) +
        t / 2 * (4 * Real.pi / δ ^ 2 * (16 * ∑ p ∈ P, w p ^ 2)) +
        1 / (2 * t) * (Real.pi * (40 + 120 * (ρ / δ)) * (16 * Real.pi / δ * Tset.card)) := by
  set μ := rwPoints δ P w
  set ν := rwTubes δ Tset
  set b₁ := δ ^ 2 / 4
  set b₂ := δ ^ 2 / 4 + ρ ^ 2
  set σ := δ ^ 2 + 4 * ρ ^ 2
  have hb₁ : 0 < b₁ := by positivity
  have hσ : 0 < σ := by positivity
  have hW := sum_nonneg fun p (_ : p ∈ P) => hw p
  have hW2 := sum_nonneg fun p (_ : p ∈ P) => sq_nonneg (w p)
  have hHL := gaussian_high_low μ ν (b₂ := b₂) hb₁ (le_add_of_nonneg_right (sq_nonneg ρ)) ht
  have hA := integral_highweight_rwPoints_le (ρ := ρ) hδ P hw
  have hB := integral_highweight_rwTubes_le hδ hδ1 hρ hT
  -- the pairing at scale `δ`
  have h4b₁ : 4 * b₁ = δ ^ 2 := by ring
  have hfin₁ := lintegral_pair_rwPoints_rwTubes_le (δ := δ) (by positivity : 0 < δ ^ 2) P hw hT
  have hlow := lintegral_pair_rwPoints_rwTubes_ge (K := K) hδ hδ1 hP hw hT
  have hG₁ : Real.pi / b₁ * (δ * Real.exp (-(5 + (K + 1) ^ 2)) * rwInc δ K P w Tset) ≤
      gaussPair μ ν b₁ := by
    rw [gaussPair_eq_lintegral, h4b₁]
    gcongr
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin₁)).mp hlow
  -- the pairing at scale `√σ`
  have h4b₂ : 4 * b₂ = σ := by ring
  have hup := lintegral_pair_rwPoints_rwTubes_le hσ P hw hT
  have hFar : ∑ p ∈ P, w p * ∑ T ∈ Tset, Real.exp (-rwOffset δ p T ^ 2 / (4 * σ)) ≤
      rwInc δ D P w Tset + Real.exp (-(D * δ) ^ 2 / (4 * σ)) * (∑ p ∈ P, w p) * Tset.card := by
    rw [rwInc, mul_assoc, sum_mul, mul_sum P, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    calc w p * ∑ T ∈ Tset, Real.exp (-rwOffset δ p T ^ 2 / (4 * σ))
        ≤ w p * (((Tset.filter (RWNear δ D p)).card : ℝ) + Real.exp (-(D * δ) ^ 2 / (4 * σ)) * Tset.card) :=
          mul_le_mul_of_nonneg_left (sum_exp_offset_le hσ hD hδ p Tset) (hw p)
      _ = _ := by ring
  have hG₂ : gaussPair μ ν b₂ ≤ Real.pi / b₂ * Real.sqrt (2 * Real.pi * σ) *
      (rwInc δ D P w Tset + Real.exp (-(D * δ) ^ 2 / (4 * σ)) * (∑ p ∈ P, w p) * Tset.card) := by
    rw [gaussPair_eq_lintegral, h4b₂, mul_assoc]
    gcongr
    refine (ENNReal.toReal_le_of_le_ofReal (by
      have : 0 ≤ ∑ p ∈ P, w p * ∑ T ∈ Tset, Real.exp (-rwOffset δ p T ^ 2 / (4 * σ)) :=
        sum_nonneg fun p _ => mul_nonneg (hw p) (sum_nonneg fun _ _ => (Real.exp_pos _).le)
      positivity) hup).trans ?_
    exact mul_le_mul_of_nonneg_left hFar (Real.sqrt_nonneg _)
  have e₁ : Real.pi / b₁ * (δ * Real.exp (-(5 + (K + 1) ^ 2)) * rwInc δ K P w Tset) =
      4 * Real.pi / δ * Real.exp (-(5 + (K + 1) ^ 2)) * rwInc δ K P w Tset := by
    simp only [b₁]; field_simp
  have ht2 : 0 ≤ t / 2 := by positivity
  have ht3 : 0 ≤ 1 / (2 * t) := by positivity
  rw [← e₁]
  linarith [mul_le_mul_of_nonneg_left hA ht2, mul_le_mul_of_nonneg_left hB ht3]

/-- Optimizing `t a + b/t` over `t > 0`. -/
theorem le_add_two_sqrt_of_forall {X Y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t > 0, X ≤ Y + t * a + b / t) : X ≤ Y + 2 * Real.sqrt (a * b) := by
  rcases ha.eq_or_lt with ha0 | ha0
  · have : X ≤ Y := le_of_forall_pos_le_add fun ε hε => by
      have h1 := h (b / ε + 1) (by positivity)
      have h2 : b / (b / ε + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
      rw [← ha0] at h1; linarith
    linarith [Real.sqrt_nonneg (a * b)]
  rcases hb.eq_or_lt with hb0 | hb0
  · have : X ≤ Y := le_of_forall_pos_le_add fun ε hε => by
      have h1 := h (ε / (a + 1)) (by positivity)
      have h2 : ε / (a + 1) * a ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      rw [← hb0, zero_div] at h1; linarith
    linarith [Real.sqrt_nonneg (a * b)]
  have hsa := Real.sqrt_pos.mpr ha0
  have hsb := Real.sqrt_pos.mpr hb0
  have h1 := h (Real.sqrt b / Real.sqrt a) (by positivity)
  have ea : Real.sqrt b / Real.sqrt a * a = Real.sqrt a * Real.sqrt b := by
    field_simp; rw [Real.sq_sqrt ha]
  have eb : b / (Real.sqrt b / Real.sqrt a) = Real.sqrt a * Real.sqrt b := by
    field_simp; rw [Real.sq_sqrt hb]
  rw [ea, eb] at h1
  rw [Real.sqrt_mul ha]; linarith

/-- **Ren–Wang, Proposition 2.6**, with the high part balanced: the high-frequency term is
`2 √((32π/δ²) Σ w² · 8π² (40 + 120ρ/δ) |T|/δ)`, i.e. `≈ (S δ^{-1} |T| Σ w²)^{1/2}` after dividing by `δ^{-1}`. -/
theorem rw_high_low_sqrt {δ ρ K D : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, 0 ≤ (p.1 : ℝ) * δ ∧ (p.1 : ℝ) * δ ≤ 1) {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p) {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, |(T.1 : ℝ) * δ| ≤ 1) :
    4 * Real.pi / δ * Real.exp (-(5 + (K + 1) ^ 2)) * rwInc δ K P w Tset ≤
      Real.pi / (δ ^ 2 / 4 + ρ ^ 2) * Real.sqrt (2 * Real.pi * (δ ^ 2 + 4 * ρ ^ 2)) *
          (rwInc δ D P w Tset + Real.exp (-(D * δ) ^ 2 / (4 * (δ ^ 2 + 4 * ρ ^ 2))) *
            (∑ p ∈ P, w p) * Tset.card) +
        2 * Real.sqrt (32 * Real.pi / δ ^ 2 * ∑ p ∈ P, w p ^ 2) *
          Real.sqrt (8 * Real.pi ^ 2 * (40 + 120 * (ρ / δ)) / δ * Tset.card) := by
  have hW2 := sum_nonneg fun p (_ : p ∈ P) => sq_nonneg (w p)
  have hb : 0 ≤ 8 * Real.pi ^ 2 * (40 + 120 * (ρ / δ)) / δ * Tset.card := by positivity
  have key := le_add_two_sqrt_of_forall (X := 4 * Real.pi / δ * Real.exp (-(5 + (K + 1) ^ 2)) *
      rwInc δ K P w Tset) (Y := Real.pi / (δ ^ 2 / 4 + ρ ^ 2) *
        Real.sqrt (2 * Real.pi * (δ ^ 2 + 4 * ρ ^ 2)) * (rwInc δ D P w Tset +
          Real.exp (-(D * δ) ^ 2 / (4 * (δ ^ 2 + 4 * ρ ^ 2))) * (∑ p ∈ P, w p) * Tset.card))
      (a := 32 * Real.pi / δ ^ 2 * ∑ p ∈ P, w p ^ 2) (by positivity) hb ?_
  · rwa [Real.sqrt_mul (by positivity) (8 * Real.pi ^ 2 * (40 + 120 * (ρ / δ)) / δ * Tset.card),
      ← mul_assoc] at key
  intro t ht
  have h := rw_high_low (K := K) hδ hδ1 hρ hD ht hP hw hT
  have e1 : t / 2 * (4 * Real.pi / δ ^ 2 * (16 * ∑ p ∈ P, w p ^ 2)) =
      t * (32 * Real.pi / δ ^ 2 * ∑ p ∈ P, w p ^ 2) := by ring
  have e2 : 1 / (2 * t) * (Real.pi * (40 + 120 * (ρ / δ)) * (16 * Real.pi / δ * Tset.card)) =
      8 * Real.pi ^ 2 * (40 + 120 * (ρ / δ)) / δ * Tset.card / t := by
    field_simp; ring
  rw [e1, e2] at h
  linarith

end

end Kolmogorov.PointToSet
