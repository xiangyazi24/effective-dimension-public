/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionEnergy
import EffectiveDimension.Geometry.DeltaAdditive
import Mathlib.MeasureTheory.Function.Floor

/-!
# Orponen–Shmerkin, Proposition 3.9: the δ-discretised Kaufman estimate

Source: T. Orponen, P. Shmerkin, *Projections, Furstenberg sets, and the ABC sum-product problem*,
arXiv:2301.10199, Proposition 3.9 and its proof (text l. 780–853).

For a cell set `P` with `|E ∩ B(x,r)| ≤ C₁ r^β |E|` (`E = ⋃ P`, `r ≥ δ`) and an `(α, C₂)`-Frostman
probability measure `ν` on the slopes `[−Λ, Λ]`, at least half of the `ν`-mass consists of slopes `t`
such that every `Q ⊆ P` with `|Q| ≥ a|P|` has

  `N_δ(p_t(⋃ Q)) ≥ a² δ^{-κ} / T`,   `p_t(x, y) = x + t y`,

for a constant `T` depending only on `κ, α, β, C₁, C₂, Λ`. This is the paper's statement with `κ < min(α, β)`
in place of `κ = s` and the factor `log²(1/δ)`; Proposition 3.7 has room for this.

* `ofReal_mul_sq_le_card_mul_metricEnergy`: `δ^{-κ} ρ(ℝ)² ≤ N · I_κ(ρ)` when `ρ` lives on `N` cells
  (pairs in one cell, then Cauchy–Schwarz; the paper's last display);
* `deltaCount_proj_ge`: the projected cell measure of small energy covers many cells;
* `measure_energyBad_le_slope`: Kaufman with Markov for slopes in `[−Λ, Λ]` (rescaling `y ↦ Λ y`);
* `os_prop_39`, `os_prop_39_count`: the proposition.

The good set has positive `ν`-measure, so Proposition 3.7 can take a slope realised by its exceptional
configurations, not only one in `spt ν`.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace Kolmogorov.PointToSet

variable {δ κ : ℝ}

/-! ### Energy against the number of cells -/

/-- The `δ`-cell `[kδ, (k+1)δ)` of the line. -/
def lineCell (δ : ℝ) (k : ℤ) : Set ℝ := {y | ⌊y / δ⌋ = k}

theorem measurableSet_lineCell (δ : ℝ) (k : ℤ) : MeasurableSet (lineCell δ k) :=
  ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const δ)) (measurableSet_singleton k)

theorem dist_lt_of_floor_eq (hδ : 0 < δ) {x y : ℝ} (h : ⌊x / δ⌋ = ⌊y / δ⌋) : dist x y < δ := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h1
  rwa [Real.dist_eq]

theorem ofReal_rpow_le_of_dist_lt (hκ : 0 < κ) {x y : ℝ} (h : dist x y < δ) :
    ENNReal.ofReal (δ ^ (-κ)) ≤ (ENNReal.ofReal (dist x y)) ^ (-κ) := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | h0
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]; exact le_top
  · rw [ENNReal.ofReal_rpow_of_pos h0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h0 h.le (by linarith))

/-- **Energy against cell count** (OS, proof of Proposition 3.9, last display): a finite measure on `N`
cells of length `δ` has `δ^{-κ} ρ(ℝ)² ≤ N · I_κ(ρ)`. -/
theorem ofReal_mul_sq_le_card_mul_metricEnergy (hδ : 0 < δ) (hκ : 0 < κ) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] (S : Finset ℤ) (hS : ρ {y | ⌊y / δ⌋ ∉ S} = 0) :
    ENNReal.ofReal (δ ^ (-κ)) * ρ univ ^ 2 ≤ S.card * metricEnergy ρ κ := by
  classical
  set c := ENNReal.ofReal (δ ^ (-κ))
  have h1 : c * ∑ k ∈ S, ρ (lineCell δ k) ^ 2 ≤ metricEnergy ρ κ := by
    unfold metricEnergy
    calc c * ∑ k ∈ S, ρ (lineCell δ k) ^ 2
        = ∫⁻ x, ∑ k ∈ S, (lineCell δ k).indicator (fun _ => c * ρ (lineCell δ k)) x ∂ρ := by
          rw [lintegral_finsetSum _ fun k _ =>
            (measurable_const.indicator (measurableSet_lineCell δ k)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_indicator_const (measurableSet_lineCell δ k), sq, mul_assoc]
      _ ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-κ) ∂ρ ∂ρ := by
          refine lintegral_mono fun x => ?_
          have e : ∑ k ∈ S, (lineCell δ k).indicator (fun _ => c * ρ (lineCell δ k)) x =
              if ⌊x / δ⌋ ∈ S then c * ρ (lineCell δ ⌊x / δ⌋) else 0 := by
            simp only [indicator_apply, lineCell, mem_ofPred_eq]
            exact Finset.sum_ite_eq S _ _
          rw [e]
          split_ifs
          · calc c * ρ (lineCell δ ⌊x / δ⌋)
                = ∫⁻ y, (lineCell δ ⌊x / δ⌋).indicator (fun _ => c) y ∂ρ := by
                  rw [lintegral_indicator_const (measurableSet_lineCell δ _)]
              _ ≤ _ := lintegral_mono fun y => by
                  by_cases hy : y ∈ lineCell δ ⌊x / δ⌋
                  · rw [indicator_of_mem hy]
                    exact ofReal_rpow_le_of_dist_lt hκ (dist_lt_of_floor_eq hδ hy.symm)
                  · rw [indicator_of_notMem hy]; exact zero_le
          · exact zero_le
  have h2 : ρ univ ≤ ∑ k ∈ S, ρ (lineCell δ k) := by
    calc ρ univ ≤ ρ ({y | ⌊y / δ⌋ ∉ S} ∪ ⋃ k ∈ S, lineCell δ k) := by
          refine measure_mono fun y _ => ?_
          by_cases hy : ⌊y / δ⌋ ∈ S
          · exact Or.inr (mem_iUnion₂.2 ⟨_, hy, rfl⟩)
          · exact Or.inl hy
      _ ≤ ρ {y | ⌊y / δ⌋ ∉ S} + ρ (⋃ k ∈ S, lineCell δ k) := measure_union_le _ _
      _ ≤ _ := by rw [hS, zero_add]; exact measure_biUnion_finset_le _ _
  have h3 : (∑ k ∈ S, ρ (lineCell δ k)) ^ 2 ≤ S.card * ∑ k ∈ S, ρ (lineCell δ k) ^ 2 := by
    set f : ℤ → ℝ≥0 := fun k => (ρ (lineCell δ k)).toNNReal
    have hf : ∀ k, (f k : ℝ≥0∞) = ρ (lineCell δ k) := fun k => ENNReal.coe_toNNReal (measure_ne_top _ _)
    simp_rw [← hf]
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
    exact_mod_cast h
  calc c * ρ univ ^ 2 ≤ c * (∑ k ∈ S, ρ (lineCell δ k)) ^ 2 := by gcongr
    _ ≤ c * (S.card * ∑ k ∈ S, ρ (lineCell δ k) ^ 2) := by gcongr
    _ = S.card * (c * ∑ k ∈ S, ρ (lineCell δ k) ^ 2) := by ring
    _ ≤ S.card * metricEnergy ρ κ := by gcongr

/-- **Small projected energy gives many cells.** If `I_κ(p_t μ_Q) ≤ E` then `N_δ(p_t(⋃ Q)) ≥ δ^{-κ}/E`. -/
theorem deltaCount_proj_ge (hδ : 0 < δ) (hκ : 0 < κ) {Q : Finset (ℤ × ℤ)} (hQ : Q.Nonempty) (t : ℝ)
    {E : ℝ} (hE0 : 0 < E)
    (hE : metricEnergy ((cellMeasure δ Q).map (bourgainProj t)) κ ≤ ENNReal.ofReal E) :
    δ ^ (-κ) / E ≤ deltaCount δ (bourgainProj t '' cellUnion2 δ Q) := by
  classical
  have := isProbabilityMeasure_cellMeasure' hδ hQ
  have hm := (continuous_bourgainProj t).measurable
  set X := bourgainProj t '' cellUnion2 δ Q
  have hfin : (deltaCells δ X).Finite :=
    deltaCells_finite_of_bounded hδ ((isCompact_cellUnion2 δ Q).image (continuous_bourgainProj t)).isBounded
  set S := hfin.toFinset
  have hcount : deltaCount δ X = S.card := by
    rw [deltaCount, ncard_eq_toFinset_card _ hfin]
  set ρ := (cellMeasure δ Q).map (bourgainProj t)
  have : IsProbabilityMeasure ρ := inferInstance
  have hmeas : MeasurableSet {y : ℝ | ⌊y / δ⌋ ∉ S} :=
    ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const δ)) (MeasurableSet.of_discrete (s := {k | k ∉ S}))
  have hS : ρ {y | ⌊y / δ⌋ ∉ S} = 0 := by
    rw [Measure.map_apply hm hmeas]
    refine measure_mono_null (t := (cellUnion2 δ Q)ᶜ) ?_ (cellMeasure_compl δ Q)
    intro p hp hpE
    refine hp ?_
    exact hfin.mem_toFinset.2 ⟨_, ⟨p, hpE, rfl⟩, rfl⟩
  have key := ofReal_mul_sq_le_card_mul_metricEnergy hδ hκ ρ S hS
  rw [measure_univ, one_pow, mul_one] at key
  have key2 : ENNReal.ofReal (δ ^ (-κ)) ≤ ENNReal.ofReal (S.card * E) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact key.trans (by gcongr)
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key2
  rw [hcount, div_le_iff₀ hE0]
  exact hle

/-- The sub-cell-set version: `|Q| ≥ a|P|` and `I_κ(p_t μ_P) ≤ T` give `N_δ(p_t(⋃ Q)) ≥ a² δ^{-κ}/T`. -/
theorem deltaCount_proj_sub_ge (hδ : 0 < δ) (hκ : 0 < κ) {P Q : Finset (ℤ × ℤ)} (hQP : Q ⊆ P)
    (hQ : Q.Nonempty) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (hcard : a * P.card ≤ Q.card) (t : ℝ)
    (hE : metricEnergy ((cellMeasure δ P).map (bourgainProj t)) κ ≤ ENNReal.ofReal T) :
    a ^ 2 * δ ^ (-κ) / T ≤ deltaCount δ (bourgainProj t '' cellUnion2 δ Q) := by
  have hq : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hp : (0 : ℝ) < P.card := by exact_mod_cast (hQ.mono hQP).card_pos
  have hr : P.card / Q.card ≤ 1 / a := by
    rw [div_le_div_iff₀ hq ha]; linarith
  have hE' : metricEnergy ((cellMeasure δ Q).map (bourgainProj t)) κ ≤ ENNReal.ofReal (T / a ^ 2) := by
    refine (metricEnergy_map_cellMeasure_le hδ hQP hQ t κ).trans ?_
    calc ENNReal.ofReal (P.card / Q.card) ^ 2 * metricEnergy ((cellMeasure δ P).map (bourgainProj t)) κ
        ≤ ENNReal.ofReal (1 / a) ^ 2 * ENNReal.ofReal T := by gcongr
      _ = ENNReal.ofReal (T / a ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
  have := deltaCount_proj_ge hδ hκ hQ t (by positivity) hE'
  calc a ^ 2 * δ ^ (-κ) / T = δ ^ (-κ) / (T / a ^ 2) := by field_simp
    _ ≤ _ := this

/-! ### Slopes in `[−Λ, Λ]` -/

/-- The stretch `(x, y) ↦ (x, Λ y)`. -/
def slopeStretch (Λ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, Λ * p.2)

theorem measurable_slopeStretch (Λ : ℝ) : Measurable (slopeStretch Λ) := by
  unfold slopeStretch; fun_prop

theorem bourgainProj_slopeStretch {Λ : ℝ} (hΛ : Λ ≠ 0) (t : ℝ) :
    bourgainProj (t / Λ) ∘ slopeStretch Λ = bourgainProj t := by
  funext p
  simp only [Function.comp, bourgainProj, slopeStretch]
  field_simp

theorem dist_le_dist_slopeStretch {Λ : ℝ} (hΛ : 1 ≤ Λ) (p q : ℝ × ℝ) :
    dist p q ≤ dist (slopeStretch Λ p) (slopeStretch Λ q) := by
  simp only [Prod.dist_eq, slopeStretch, Real.dist_eq]
  refine max_le_max le_rfl ?_
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < Λ by linarith)]
  exact le_mul_of_one_le_left (abs_nonneg _) hΛ

/-- An expanding map does not increase the energy. -/
theorem metricEnergy_map_slopeStretch_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (hκ : 0 < κ) (μ : Measure (ℝ × ℝ))
    [SFinite μ] : metricEnergy (μ.map (slopeStretch Λ)) κ ≤ metricEnergy μ κ := by
  have hm := measurable_slopeStretch Λ
  have hk : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => (ENNReal.ofReal (dist q.1 q.2)) ^ (-κ) :=
    (continuous_dist.measurable.ennreal_ofReal).pow_const _
  unfold metricEnergy
  rw [lintegral_map' _ hm.aemeasurable]
  · refine lintegral_mono fun x => ?_
    rw [lintegral_map' _ hm.aemeasurable]
    · refine lintegral_mono fun y => ?_
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | h0
      · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]; exact le_top
      · have h1 := dist_le_dist_slopeStretch hΛ x y
        rw [ENNReal.ofReal_rpow_of_pos h0, ENNReal.ofReal_rpow_of_pos (h0.trans_le h1)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h0 h1 (by linarith))
    · exact (hk.comp (measurable_const.prodMk measurable_id)).aemeasurable
  · exact hk.lintegral_prod_right'.aemeasurable

/-- **Kaufman and Markov for slopes in `[−Λ, Λ]`.** -/
theorem measure_energyBad_le_slope {ν : Measure ℝ} [IsFiniteMeasure ν] {α C Λ : ℝ} (hκ : 0 < κ)
    (hκα : κ < α) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ)
    (hν : ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ α))
    (hνI : ν (Icc (-Λ) Λ)ᶜ = 0) (μ : Measure (ℝ × ℝ)) [SFinite μ] {T : ℝ≥0∞} (hT : T ≠ 0)
    (hT' : T ≠ ⊤) :
    ν {t | T ≤ metricEnergy (μ.map (bourgainProj t)) κ} ≤
      kaufmanConst (ν.map fun t => t / Λ) κ α (C * Λ ^ α) * metricEnergy μ κ / T := by
  have hΛ0 : 0 < Λ := by linarith
  have hd : Measurable fun t : ℝ => t / Λ := measurable_id.div_const Λ
  set ν' := ν.map fun t => t / Λ
  set μ' := μ.map (slopeStretch Λ)
  have hB' : MeasurableSet {u | T ≤ metricEnergy (μ'.map (bourgainProj u)) κ} :=
    measurableSet_le measurable_const (measurable_metricEnergy_map μ' κ)
  have hpre : (fun t : ℝ => t / Λ) ⁻¹' {u | T ≤ metricEnergy (μ'.map (bourgainProj u)) κ} =
      {t | T ≤ metricEnergy (μ.map (bourgainProj t)) κ} := by
    ext t
    simp only [mem_preimage, mem_ofPred_eq, μ']
    rw [Measure.map_map (continuous_bourgainProj _).measurable (measurable_slopeStretch Λ),
      bourgainProj_slopeStretch hΛ0.ne' t]
  have hν' : ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν' (ball x r) ≤ ENNReal.ofReal (C * Λ ^ α * r ^ α) := by
    intro x r hr
    rw [Measure.map_apply hd measurableSet_ball]
    calc ν ((fun t : ℝ => t / Λ) ⁻¹' ball x r) ≤ ν (ball (Λ * x) (Λ * r)) := by
          refine measure_mono fun t ht => ?_
          simp only [mem_preimage, mem_ball, Real.dist_eq] at ht ⊢
          have e : t - Λ * x = Λ * (t / Λ - x) := by field_simp
          rw [e, abs_mul, abs_of_pos hΛ0]
          exact mul_lt_mul_of_pos_left ht hΛ0
      _ ≤ ENNReal.ofReal (C * (Λ * r) ^ α) := hν _ _ (by positivity)
      _ = _ := by rw [Real.mul_rpow hΛ0.le hr.le, mul_assoc]
  have hνI' : ν' (Icc (-1) 1)ᶜ = 0 := by
    rw [Measure.map_apply hd measurableSet_Icc.compl]
    refine measure_mono_null (t := (Icc (-Λ) Λ)ᶜ) ?_ hνI
    intro t ht htI
    refine ht ?_
    simp only [mem_Icc] at htI ⊢
    constructor
    · rw [le_div_iff₀ hΛ0]; linarith
    · rw [div_le_iff₀ hΛ0]; linarith
  have hC' : 0 ≤ C * Λ ^ α := by positivity
  calc ν {t | T ≤ metricEnergy (μ.map (bourgainProj t)) κ}
      = ν' {u | T ≤ metricEnergy (μ'.map (bourgainProj u)) κ} := by
        rw [Measure.map_apply hd hB', hpre]
    _ ≤ kaufmanConst ν' κ α (C * Λ ^ α) * metricEnergy μ' κ / T :=
        measure_energyBad_le hκ hκα hC' hν' hνI' μ' hT hT'
    _ ≤ _ := by gcongr; exact metricEnergy_map_slopeStretch_le hΛ hκ μ

/-! ### Proposition 3.9 -/

/-- The constant `T = 2 · 4^κ (1 + C₂ Λ^α c(κ,α)) (1 + 4 C₁ c(κ,β))` of Proposition 3.9. -/
noncomputable def os39Const (κ α β C₁ C₂ Λ : ℝ) : ℝ :=
  2 * ((4 : ℝ) ^ κ * (1 + C₂ * Λ ^ α * (energyConst κ α).toReal) * (1 + 4 * C₁ * (energyConst κ β).toReal))

theorem os39Const_pos {κ α β C₁ C₂ Λ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hΛ : 0 ≤ Λ) :
    0 < os39Const κ α β C₁ C₂ Λ := by
  unfold os39Const; positivity

/-- **Orponen–Shmerkin, Proposition 3.9** (`κ < min(α, β)`): the slopes `t` with
`I_κ(p_t μ_P) < T` carry at least half of `ν`. -/
theorem os_prop_39 (hδ : 0 < δ) (hκ : 0 < κ) {α β C₁ C₂ Λ : ℝ} (hκα : κ < α) (hκβ : κ < β)
    (hβ2 : β ≤ 2) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hΛ : 1 ≤ Λ) {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hE : ∀ x ∈ cellUnion2 δ P, ∀ r : ℝ, δ ≤ r →
      volume (cellUnion2 δ P ∩ ball x r) ≤ ENNReal.ofReal (C₁ * r ^ β) * volume (cellUnion2 δ P))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C₂ * r ^ α))
    (hνI : ν (Icc (-Λ) Λ)ᶜ = 0) :
    1 / 2 ≤ ν {t | metricEnergy ((cellMeasure δ P).map (bourgainProj t)) κ <
      ENNReal.ofReal (os39Const κ α β C₁ C₂ Λ)} := by
  have := isProbabilityMeasure_cellMeasure' hδ hP
  set T := os39Const κ α β C₁ C₂ Λ
  have hT := os39Const_pos (κ := κ) (α := α) (β := β) hC₁ hC₂ (by linarith : (0 : ℝ) ≤ Λ)
  set K₀ : ℝ := (4 : ℝ) ^ κ * (1 + C₂ * Λ ^ α * (energyConst κ α).toReal) *
    (1 + 4 * C₁ * (energyConst κ β).toReal)
  have hTK : T = 2 * K₀ := rfl
  have hK0 : 0 < K₀ := by positivity
  set μ := cellMeasure δ P
  have hea : energyConst κ α = ENNReal.ofReal (energyConst κ α).toReal :=
    (ENNReal.ofReal_toReal (energyConst_lt_top hκα).ne).symm
  have heb : energyConst κ β = ENNReal.ofReal (energyConst κ β).toReal :=
    (ENNReal.ofReal_toReal (energyConst_lt_top hκβ).ne).symm
  have hμE : metricEnergy μ κ ≤ ENNReal.ofReal (1 + 4 * C₁ * (energyConst κ β).toReal) := by
    refine (metricEnergy_cellMeasure_le hδ hβ2 hC₁ hκ.le hκβ hP hE).trans_eq ?_
    rw [heb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hKc : kaufmanConst (ν.map fun t => t / Λ) κ α (C₂ * Λ ^ α) ≤
      ENNReal.ofReal ((4 : ℝ) ^ κ * (1 + C₂ * Λ ^ α * (energyConst κ α).toReal)) := by
    have hd : Measurable fun t : ℝ => t / Λ := measurable_id.div_const Λ
    unfold kaufmanConst
    rw [Measure.map_apply hd MeasurableSet.univ, preimage_univ, measure_univ, hea,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hbad := measure_energyBad_le_slope hκ hκα hC₂ hΛ hν hνI μ
    (T := ENNReal.ofReal T) (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top
  have hhalf : ν {t | ENNReal.ofReal T ≤ metricEnergy (μ.map (bourgainProj t)) κ} ≤ 1 / 2 := by
    refine hbad.trans ?_
    calc kaufmanConst (ν.map fun t => t / Λ) κ α (C₂ * Λ ^ α) * metricEnergy μ κ / ENNReal.ofReal T
        ≤ ENNReal.ofReal K₀ / ENNReal.ofReal T := by
          gcongr
          calc _ ≤ ENNReal.ofReal ((4 : ℝ) ^ κ * (1 + C₂ * Λ ^ α * (energyConst κ α).toReal)) *
                ENNReal.ofReal (1 + 4 * C₁ * (energyConst κ β).toReal) := by gcongr
            _ = ENNReal.ofReal K₀ := (ENNReal.ofReal_mul (by positivity)).symm
      _ = 1 / 2 := by
          have h12 : K₀ / os39Const κ α β C₁ C₂ Λ = 1 / 2 := by
            rw [show os39Const κ α β C₁ C₂ Λ = 2 * K₀ from rfl]; field_simp
          rw [← ENNReal.ofReal_div_of_pos hT, h12]
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hmeas : MeasurableSet {t | ENNReal.ofReal T ≤ metricEnergy (μ.map (bourgainProj t)) κ} :=
    measurableSet_le measurable_const (measurable_metricEnergy_map μ κ)
  have hcompl : {t | metricEnergy (μ.map (bourgainProj t)) κ < ENNReal.ofReal T} =
      {t | ENNReal.ofReal T ≤ metricEnergy (μ.map (bourgainProj t)) κ}ᶜ := by
    ext t; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [hcompl, prob_compl_eq_one_sub hmeas]
  calc (1 : ℝ≥0∞) / 2 = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
    _ ≤ _ := tsub_le_tsub_left hhalf 1

/-- **Proposition 3.9, the count.** At a slope of the good set every `Q ⊆ P` with `|Q| ≥ a|P|` has
`N_δ(p_t(⋃ Q)) ≥ a² δ^{-κ} / T`. -/
theorem os_prop_39_count (hδ : 0 < δ) (hκ : 0 < κ) {α β C₁ C₂ Λ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΛ : 0 ≤ Λ) {P : Finset (ℤ × ℤ)} {t : ℝ}
    (ht : metricEnergy ((cellMeasure δ P).map (bourgainProj t)) κ <
      ENNReal.ofReal (os39Const κ α β C₁ C₂ Λ))
    {Q : Finset (ℤ × ℤ)} (hQP : Q ⊆ P) (hQ : Q.Nonempty) {a : ℝ} (ha : 0 < a)
    (hcard : a * P.card ≤ Q.card) :
    a ^ 2 * δ ^ (-κ) / os39Const κ α β C₁ C₂ Λ ≤ deltaCount δ (bourgainProj t '' cellUnion2 δ Q) :=
  deltaCount_proj_sub_ge hδ hκ hQP hQ ha (os39Const_pos hC₁ hC₂ hΛ) hcard t ht.le

end Kolmogorov.PointToSet
