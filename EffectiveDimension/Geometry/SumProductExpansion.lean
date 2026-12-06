/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CubeMarstrand
import EffectiveDimension.Distance.MetricEnergy
import EffectiveDimension.Geometry.SumProductIteration

/-!
# Sum–product expansion (O'Regan–Shmerkin–Wang, arXiv:2511.21656, Theorem 1.1)

If `μ` is a probability measure on `ℝ` with `μ(B(x,r)) ≤ C r^κ` on its compact support
`K ⊆ [-C, C]`, then the signed product set `M·K^P − M·K^P` has Lebesgue measure at least `c`,
where `M`, `P`, `c > 0` depend only on `κ` and `C`.

Route: the product measure `μ^{⊗(m+2)}` (with `(m+2)κ > 1`) has finite `1`-energy
(`metricEnergy_le_of_prob`), so some direction `v ∈ [1/2,1]^{m+2}` gives a projection of
`K^{m+2}` of measure `≳ 1/I_1` (`exists_dirCube_le_volume_image`); then `m+1` elimination steps
(`ElimBounds.step`, `ElimInvariant.iterate`) bring the dimension down to one.

The source states the conclusion with one `N` for both the number of summands and the number
of factors; its proof produces the two parameters separately (see the errata file).
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-- A `(κ,C)` ball bound forces the support to have diameter at least `(2C)^{-1/κ}`. -/
theorem nonempty_and_diam_ge_of_ball_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hb : ∀ x ∈ K, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ κ)) :
    K.Nonempty ∧ (2 * C)⁻¹ ^ κ⁻¹ ≤ sSup K - sInf K := by
  have hKfull : (1 : ℝ≥0∞) ≤ μ K := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ K + μ Kᶜ := by rw [← union_compl_self K]; exact measure_union_le _ _
      _ = μ K := by rw [hμK, add_zero]
  have hne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hKfull
  refine ⟨hne, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := hne
  set D := (2 * C)⁻¹ ^ κ⁻¹
  have hD : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  have hsub : K ⊆ ball x D := by
    intro y hy
    rw [mem_ball, Real.dist_eq]
    have h1 := csInf_le hK.bddBelow hy
    have h2 := le_csSup hK.bddAbove hy
    have h3 := csInf_le hK.bddBelow hx
    have h4 := le_csSup hK.bddAbove hx
    rw [abs_lt]
    constructor <;> linarith
  have hDk : C * D ^ κ = 1 / 2 := by
    rw [Real.rpow_inv_rpow (by positivity) hκ.ne']
    field_simp
  have := (hKfull.trans (measure_mono hsub)).trans (hb x hx D hD)
  rw [hDk, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

/-- Ball bound for the product measure in the sup metric. -/
theorem pi_measure_ball_le {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}
    {C κ : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ K, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ κ))
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ K) {r : ℝ} (hr : 0 < r) :
    Measure.pi (fun _ => μ) (ball x r) ≤ ENNReal.ofReal (C ^ n * r ^ ((n : ℝ) * κ)) := by
  rw [ball_pi x hr, Measure.pi_pi]
  calc ∏ i, μ (ball (x i) r) ≤ ∏ _i : Fin n, ENNReal.ofReal (C * r ^ κ) :=
        Finset.prod_le_prod fun i _ => hb _ (hx i) r hr
    _ = ENNReal.ofReal (C ^ n * r ^ ((n : ℝ) * κ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity), mul_pow, mul_comm (n : ℝ) κ,
          Real.rpow_mul_natCast hr.le]

theorem elimIter_pos : ∀ (m : ℕ) (p : ElimParams), 0 < p.lam → 0 < p.Dlo →
    0 < (elimIter m p).lam ∧ 0 < (elimIter m p).Dlo
  | 0, _, hl, hD => ⟨hl, hD⟩
  | m + 1, p, hl, hD => elimIter_pos m (elimStep m p) (mul_pos hD hl) (pow_pos hD 2)

/-- Number of elimination steps used for exponent `κ`: the dimension is `m+2` with
`(m+2)κ > 1`. -/
noncomputable def expansionDim (κ : ℝ) : ℕ := ⌊κ⁻¹⌋₊

/-- The energy constant of `μ^{⊗(m+2)}`. -/
noncomputable def expansionEnergy (κ C : ℝ) : ℝ :=
  1 + C ^ (expansionDim κ + 2) *
    (energyConst 1 (((expansionDim κ + 2 : ℕ) : ℝ) * κ)).toReal

/-- Starting parameters. -/
noncomputable def expansionStart (κ C : ℝ) : ElimParams where
  lam := 1 / (8 * expansionEnergy κ C)
  Dlo := (2 * C)⁻¹ ^ κ⁻¹
  Mabs := C
  Mk := 1
  P := 1

/-- Final parameters, depending only on `κ` and `C`. -/
noncomputable def expansionParams (κ C : ℝ) : ElimParams :=
  elimIter (expansionDim κ + 1) (expansionStart κ C)

theorem one_lt_expansionDim_mul {κ : ℝ} (hκ : 0 < κ) :
    1 < ((expansionDim κ + 2 : ℕ) : ℝ) * κ := by
  have h1 : κ⁻¹ < (expansionDim κ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : 1 = κ⁻¹ * κ := (inv_mul_cancel₀ hκ.ne').symm
  push_cast
  nlinarith

theorem expansionEnergy_pos {κ C : ℝ} (hC : 0 < C) : 0 < expansionEnergy κ C := by
  unfold expansionEnergy
  have : 0 ≤ C ^ (expansionDim κ + 2) *
      (energyConst 1 (((expansionDim κ + 2 : ℕ) : ℝ) * κ)).toReal := by positivity
  linarith

/-- **O'Regan–Shmerkin–Wang, Theorem 1.1** (corrected statement). For every `κ > 0` and `C > 0`
there are `M, P ∈ ℕ` and `c > 0` such that for every probability measure `μ` on `ℝ` supported on a
compact `K ⊆ [-C, C]` with `μ(B(x,r)) ≤ C r^κ` for `x ∈ K`, `r > 0`,
`|M·K^P − M·K^P| ≥ c`. -/
theorem sumProduct_expansion {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    ∃ (M P : ℕ) (c : ℝ), 0 < c ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : Set ℝ),
      IsCompact K → K ⊆ Icc (-C) C → μ Kᶜ = 0 →
      (∀ x ∈ K, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ κ)) →
      ENNReal.ofReal c ≤ volume (M • K ^ P - M • K ^ P) := by
  set m := expansionDim κ
  set J := expansionEnergy κ C
  have hJ : 0 < J := expansionEnergy_pos hC
  have hD0 : 0 < (2 * C)⁻¹ ^ κ⁻¹ := Real.rpow_pos_of_pos (by positivity) _
  have hlam0 : 0 < 1 / (8 * J) := by positivity
  obtain ⟨hcpos, -⟩ := elimIter_pos (m + 1) (expansionStart κ C) hlam0 hD0
  refine ⟨(expansionParams κ C).Mk, (expansionParams κ C).P, (expansionParams κ C).lam,
    hcpos, ?_⟩
  intro μ _ K hK hKC hμK hb
  -- product measure and its energy
  set ν : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ => μ
  set K' : Set (Fin (m + 2) → ℝ) := Set.pi univ fun _ => K
  have hK' : IsCompact K' := isCompact_univ_pi fun _ => hK
  have hμK1 : μ K = 1 := (prob_compl_eq_zero_iff hK.measurableSet).1 hμK
  have hνK : ν K'ᶜ = 0 := by
    refine (prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => hK.measurableSet)).2 ?_
    simp [ν, Measure.pi_pi, hμK1]
  have hae : ∀ᵐ x ∂ν, x ∈ K' := mem_ae_iff.2 hνK
  have hball : ∀ᵐ x ∂ν, ∀ r : ℝ, 0 < r →
      ν (ball x r) ≤ ENNReal.ofReal (C ^ (m + 2) * r ^ (((m + 2 : ℕ) : ℝ) * κ)) :=
    hae.mono fun x hx r hr => pi_measure_ball_le hC.le hb (fun i => hx i trivial) hr
  have hE := metricEnergy_le_of_prob (by positivity) zero_le_one
    (one_lt_expansionDim_mul hκ) hball
  have hEJ : metricEnergy ν 1 ≤ ENNReal.ofReal J := by
    refine hE.trans (le_of_eq ?_)
    have hfin := (energyConst_lt_top (one_lt_expansionDim_mul hκ)).ne
    simp only [J, expansionEnergy, m]
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]
  -- a good direction
  obtain ⟨v, hv, hS⟩ := exists_dirCube_le_volume_image hK' hνK hJ hEJ
  -- first elimination step, on `K` itself
  obtain ⟨hne, hdiam⟩ := nonempty_and_diam_ge_of_ball_bound hK hμK hC hκ hb
  have hB0 : ElimBounds (expansionStart κ C) K :=
    { compact := hK
      nonempty := hne
      abs_le := fun a ha => abs_le.2 (hKC ha)
      diam := hdiam
      Dlo_pos := hD0
      lam_pos := hlam0 }
  obtain ⟨hB1, hS1⟩ := hB0.step hv hS
  have hI1 : ElimInvariant K (elimStep m (expansionStart κ C))
      (prodDiff K (elimStepN m (expansionStart κ C))) := by
    refine ⟨hB1, ?_⟩
    show prodDiff K _ ⊆
      sdiffSet (4 * elimStepN m (expansionStart κ C) * (1 * 1)) (K ^ (2 * 1))
    rw [mul_one, mul_one, pow_two]
    exact prodDiff_mono hne (by omega)
  exact ElimInvariant.iterate K m hI1 (dirCube_tail hv) hS1

end Kolmogorov.PointToSet
