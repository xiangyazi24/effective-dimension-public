/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmB1PlateIteration

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Shmerkin, Theorem B.1: normalization of the direction from the pin,
extended by zero at the pin. -/
noncomputable def shmRadialDirection {d : ℕ} (x y : V[d]) : V[d] :=
  ‖y - x‖⁻¹ • (y - x)

private theorem shmRadialDirection_measurable {d : ℕ} (x : V[d]) :
    Measurable (shmRadialDirection x) := by
  have h : Measurable (fun y : V[d] => y - x) := measurable_id.sub measurable_const
  exact h.norm.inv.smul h

/-- Shmerkin, Theorem B.1: the compact graph and normalized spherical
plate estimate in Euclidean dimension `d`. -/
def ShmSphericalGraph {d : ℕ} (k : ℕ) (μ ν : Measure V[d]) (ε η r₀ : ℝ) : Prop :=
  ∃ (E : Set V[d]) (G : Set (V[d] × V[d])),
    IsCompact E ∧ IsCompact G ∧ E ⊆ closedBall 0 1 ∧ G ⊆ E ×ˢ closedBall 0 1 ∧
    ENNReal.ofReal (1 - ε) ≤ μ E ∧
    (∀ x ∈ E, ENNReal.ofReal (1 - ε) ≤ ν (Prod.mk x ⁻¹' G)) ∧
    ∀ x ∈ E, ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ((ν (Prod.mk x ⁻¹' G))⁻¹ • ν.restrict (Prod.mk x ⁻¹' G)).map (shmRadialDirection x) (shmPlaneTube 0 U r) ≤
          ENNReal.ofReal (r ^ η)

private theorem ShmSphericalGraph.mono {d k : ℕ} {μ ν : Measure V[d]}
    {ε η η' r₀ r₀' : ℝ} (h : ShmSphericalGraph k μ ν ε η r₀)
    (he : η' ≤ η) (hr : r₀' ≤ r₀) (hr1 : r₀' ≤ 1) :
    ShmSphericalGraph k μ ν ε η' r₀' := by
  obtain ⟨E, G, hE, hG, hEB, hGB, hEm, hGm, hdec⟩ := h
  refine ⟨E, G, hE, hG, hEB, hGB, hEm, hGm, ?_⟩
  intro x hx U hU r hrp hrr
  exact (hdec x hx U hU r hrp (hrr.trans hr)).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hrp (hrr.trans hr1) he))

private theorem ball_subset_shmPlate {d : ℕ} (p : V[d]) (U : Submodule ℝ V[d]) (r : ℝ) :
    ball p r ⊆ shmPlaneTube p U r := by
  intro y hy
  exact ⟨0, U.zero_mem, by simpa [dist_eq_norm] using hy⟩

/-- Shmerkin, Theorem B.1: passage from pinned-plate decay to radial
decay, after compact refinement and a fixed shrinkage of radius. -/
theorem shm_B1_compact_radial {d k : ℕ} {μ ν : Measure V[d]}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε β δ ρ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hβ : 0 < β)
    (hρ : ∀ r : ℝ, 0 < r → r ≤ ρ → (1 - ε)⁻¹ * r ^ (β / 4) ≤ 1)
    (hνB : ν (closedBall 0 1)ᶜ = 0)
    {E : Set V[d]} {G : Set (V[d] × V[d])}
    (hE : MeasurableSet E) (hEB : E ⊆ closedBall 0 1) (hG : MeasurableSet G)
    (hEm : ENNReal.ofReal (1 - ε / 2) ≤ μ E)
    (hGm : ∀ x ∈ E, ENNReal.ofReal (1 - ε / 2) ≤ ν (Prod.mk x ⁻¹' G))
    (htube : ∀ x ∈ E, ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
      ∀ r : ℝ, 0 < r → r ≤ δ →
        ν (shmPlaneTube x U r ∩ Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (r ^ β)) :
    ShmSphericalGraph k μ ν ε (β / 4) (min (min (δ / 2) (1 / 4)) ρ) := by
  obtain ⟨F, H, hF, hH, hFE, hHG, hHB, hFm, hHm⟩ :=
    shm_b1_compact_refinement hE hG hνB hε hε1.le hEm hGm
  refine ⟨F, H, hF, hH, hFE.trans hEB, hHB, hFm, hHm, ?_⟩
  intro x hx U hU r hr hrle
  have hm := shmPlaneTube_measurable (0 : V[d]) U r
  have hf := shmRadialDirection_measurable x
  rw [Measure.map_apply hf hm, Measure.smul_apply, Measure.restrict_apply (hf hm), smul_eq_mul]
  have hsub : (shmRadialDirection x ⁻¹' shmPlaneTube 0 U r) ∩ Prod.mk x ⁻¹' H ⊆
      shmPlaneTube x U (2 * r) ∩ Prod.mk x ⁻¹' G := by
    rintro y ⟨hy, hyH⟩
    refine ⟨?_, hHG hyH⟩
    by_cases hyx : y = x
    · subst y
      rw [shmPlaneTube_iff]; simp [hr]
    · have hD : ‖y - x‖ ≤ 2 := by
        have hxB : ‖x‖ ≤ 1 := by simpa using hEB (hFE hx)
        have hyB : ‖y‖ ≤ 1 := by simpa using (hHB hyH).2
        linarith [norm_sub_le y x]
      have hnorm : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hyx)
      have hrepr : ‖y - x‖ • shmRadialDirection x y = y - x := by
        rw [shmRadialDirection, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
      have hy' : ‖Uᗮ.starProjection (shmRadialDirection x y)‖ < r := by
        change shmRadialDirection x y ∈ shmPlaneTube 0 U r at hy
        simpa only [sub_zero] using (shmPlaneTube_iff 0 (shmRadialDirection x y) U r).1 hy
      apply (shmPlaneTube_iff x y U (2 * r)).2
      rw [← hrepr, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hy' (by norm_num))
  have hrmin : r ≤ min (δ / 2) (1 / 4) := hrle.trans (min_le_left _ _)
  have hrδ : 2 * r ≤ δ := by linarith [hrmin.trans (min_le_left _ _)]
  have hb := (measure_mono hsub).trans (htube x (hFE hx) U hU (2 * r) (by positivity) hrδ)
  have h4 : r ≤ 1 / 4 := hrmin.trans (min_le_right _ _)
  have hsq : (2 * r) ^ 2 ≤ r := by
    nlinarith [mul_le_mul_of_nonneg_right h4 hr.le]
  have hle : 2 * r ≤ Real.sqrt r := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rwa [Real.sq_sqrt hr.le]
  have hpow : (2 * r) ^ β ≤ r ^ (β / 2) := by
    refine (Real.rpow_le_rpow (by positivity) hle hβ.le).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1
    ring
  calc
    _ ≤ (ENNReal.ofReal (1 - ε))⁻¹ * ENNReal.ofReal ((2 * r) ^ β) := by
      exact mul_le_mul' (ENNReal.inv_le_inv.2 (hHm x hx)) hb
    _ ≤ (ENNReal.ofReal (1 - ε))⁻¹ * ENNReal.ofReal (r ^ (β / 2)) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow) _
    _ = ENNReal.ofReal ((1 - ε)⁻¹ * r ^ (β / 2)) := by
      rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < 1 - ε),
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (r ^ (β / 4)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [show r ^ (β / 2) = r ^ (β / 4) * r ^ (β / 4) by
        rw [← Real.rpow_add hr]; congr 1; ring, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hρ r hr (hrle.trans (min_le_right _ _)))
        (Real.rpow_nonneg hr.le _)).trans_eq (one_mul _)

private theorem shm_plate_bound_weaken {d k : ℕ} {μ : Measure V[d]} {a b C D : ℝ}
    (h : ShmPlateBound μ k a C) (hab : b ≤ a) (hCD : C ≤ D) (hD : 0 ≤ D) :
    ShmPlateBound μ k b D := by
  intro p U hU r hr hr1
  refine (h p U hU r hr hr1).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hr.le _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hab) hD)

/-- Shmerkin, Theorem B.1: a fixed dyadic choice of the exponent,
with a radius uniform over measures and over larger decay exponents. -/
theorem shm_B1_dyadic {d k : ℕ} (hkd : k ≤ d) {N : ℕ} (hN : 0 < N)
    (hβsmall : 2 * ((1 : ℝ) / 2) ^ N ≤ 1 / 100)
    (Cμ Cν ε δt : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδt : 0 < δt) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (μ ν : Measure V[d]) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (α κ : ℝ), 200 * ((1 : ℝ) / 2) ^ N ≤ α → 200 * ((1 : ℝ) / 2) ^ N ≤ κ →
        ShmPlateBound μ (k - 1) κ Cμ → ShmPlateBound ν (k - 1) α Cν →
        μ (closedBall 0 1)ᶜ = 0 → ν (closedBall 0 1)ᶜ = 0 →
        (∀ x : V[d], ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
          ν (shmPlaneTube x U δt) ≤ ENNReal.ofReal (1 / (4 * N) * ε)) →
        ShmSphericalGraph k μ ν ε (((1 : ℝ) / 2) ^ N / 4) r₀ := by
  set β : ℝ := ((1 : ℝ) / 2) ^ N with hβdef
  have hβ : 0 < β := by positivity
  set p := 200 * β with hpdef
  have hp : 0 < p := by positivity
  obtain ⟨δ₁, hδ₁, hB2⟩ := shm_prop_B2_plates (d := d) hkd
    (α := p) (κ := p) (η := 2 * β) (Cμ := max 1 Cμ) (Cν := max 1 Cν)
    (by positivity) (by rw [hpdef]; linarith) (by rw [hpdef]; linarith)
    hβsmall (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  obtain ⟨δ₀, hδ₀, hiter⟩ := shm_B1_plate_iteration hp hN hβdef hε hε1.le hδt hδ₁ hB2
  obtain ⟨ρ, hρ, hρpow⟩ := exists_mul_rpow_le_one ((1 - ε)⁻¹)
    (show 0 < β / 4 by positivity)
  refine ⟨min (min (δ₀ / 2) (1 / 4)) ρ, by positivity, ?_⟩
  intro μ ν _ _ α κ hα hκ hμ hν hμB hνB hthin
  have hμ' := shm_plate_bound_weaken hμ hκ (le_max_right 1 Cμ)
    (zero_le_one.trans (le_max_left _ _))
  have hν' := shm_plate_bound_weaken hν hα (le_max_right 1 Cν)
    (zero_le_one.trans (le_max_left _ _))
  obtain ⟨E, G, hE, hEB, hG, hEm, hGm, hdec⟩ :=
    hiter μ ν hμ' hν' hμB hνB hthin
  exact shm_B1_compact_radial hε hε1 hβ hρpow hνB hE hEB hG hEm hGm hdec

/-- The continuous smallness constant for Shmerkin, Theorem B.1. -/
noncomputable def shmB1c (α κ : ℝ) : ℝ := min (min α κ) 1 / 1600

/-- The continuous spherical decay exponent for Shmerkin, Theorem B.1. -/
noncomputable def shmB1eta (α κ : ℝ) : ℝ := min (min α κ) 1 / 1600

/-- Shmerkin, Theorem B.1: both selected constants vary continuously
with the two positive input exponents. -/
theorem shmB1_constants_continuous :
    Continuous (fun z : ℝ × ℝ => shmB1c z.1 z.2) ∧
    Continuous (fun z : ℝ × ℝ => shmB1eta z.1 z.2) := by
  unfold shmB1c shmB1eta
  constructor <;> fun_prop

/-- Shmerkin, Theorem B.1: a positive dyadic exponent below the input
decays gives the selected continuous constants. -/
theorem shmB1_choose_dyadic {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    ∃ N : ℕ, 0 < N ∧ 2 * ((1 : ℝ) / 2) ^ N ≤ 1 / 100 ∧
      200 * ((1 : ℝ) / 2) ^ N ≤ α ∧ 200 * ((1 : ℝ) / 2) ^ N ≤ κ ∧
      shmB1c α κ ≤ 1 / (4 * N) ∧ shmB1eta α κ ≤ ((1 : ℝ) / 2) ^ N / 4 := by
  classical
  let m := min (min α κ) 1
  have hm : 0 < m := lt_min (lt_min hα hκ) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmα : m ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hmκ : m ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have hex : ∃ N : ℕ, ((1 : ℝ) / 2) ^ N ≤ m / 200 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < m / 200 by positivity)
      (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨n, hn.le⟩
  let N := Nat.find hex
  have hNhi : ((1 : ℝ) / 2) ^ N ≤ m / 200 := Nat.find_spec hex
  have hN0 : 0 < N := by
    by_contra hn
    have he : N = 0 := by omega
    rw [he, pow_zero] at hNhi
    linarith
  have hNlo : m / 400 < ((1 : ℝ) / 2) ^ N := by
    have hmin := Nat.find_min hex (show N - 1 < Nat.find hex by change N - 1 < N; omega)
    have hprev : m / 200 < ((1 : ℝ) / 2) ^ (N - 1) := lt_of_not_ge hmin
    have he : N = (N - 1) + 1 := by omega
    calc
      m / 400 < ((1 : ℝ) / 2) ^ (N - 1) * (1 / 2) := by linarith
      _ = ((1 : ℝ) / 2) ^ N := by rw [← pow_succ, ← he]
  have hNb : (N : ℝ) * ((1 : ℝ) / 2) ^ N ≤ 1 := by
    have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self : N < 2 ^ N).le
    rw [div_pow, one_pow]
    exact (mul_le_mul_of_nonneg_right hN2 (by positivity : 0 ≤ 1 / (2 : ℝ) ^ N)).trans_eq
      (by field_simp)
  refine ⟨N, hN0, by linarith, by linarith, by linarith, ?_, ?_⟩
  · change m / 1600 ≤ 1 / (4 * (N : ℝ))
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hNlo.le (show 0 ≤ (N : ℝ) by positivity)
    nlinarith
  · change m / 1600 ≤ _
    linarith


private theorem shm_finite_radius {I : Type*} (S : Finset I) (P : I → ℝ → Prop)
    (hm : ∀ i r t, r ≤ t → r ≤ 1 → P i t → P i r)
    (h : ∀ i ∈ S, ∃ t : ℝ, 0 < t ∧ P i t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i ∈ S, P i r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨r, hr, hr1, hrS⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨t, ht, htP⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨min r t, lt_min hr ht, (min_le_left _ _).trans hr1, ?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with hij | hj
    · subst j
      exact hm i _ _ (min_le_right _ _) ((min_le_left _ _).trans hr1) htP
    · exact hm j _ _ (min_le_left _ _) ((min_le_left _ _).trans hr1) (hrS j hj)

private theorem shm_plate_cover_bounds_N {d k N : ℕ} (hkd : k ≤ d)
    {ν : Measure V[d]} [IsProbabilityMeasure ν] (hνB : ν (closedBall 0 1)ᶜ = 0)
    {ε δt : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : 0 < N)
    (C : Finset V[d]) (hC : closedBall 0 1 ⊆ ⋃ p ∈ C, ball p δt)
    (hthin : ∀ x : V[d], ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
      ν (shmPlaneTube x U δt) ≤ ENNReal.ofReal (1 / (4 * N) * ε)) :
    N ≤ C.card := by
  obtain ⟨U, hU⟩ := shm_exists_direction hkd
  have hmass : ν (closedBall (0 : V[d]) 1) = 1 := by
    have h := measure_inter_conull (μ := ν) (s := univ) hνB
    simpa using h
  have hb : 1 ≤ ENNReal.ofReal ((C.card : ℝ) * (1 / (4 * N) * ε)) := by
    calc
      1 = ν (closedBall (0 : V[d]) 1) := hmass.symm
      _ ≤ ν (⋃ p ∈ C, ball p δt) := measure_mono hC
      _ ≤ ∑ p ∈ C, ν (ball p δt) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ C, ENNReal.ofReal (1 / (4 * N) * ε) := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact (measure_mono (ball_subset_shmPlate p U δt)).trans (hthin p U hU)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hNpos : 0 < (4 * (N : ℝ)) := by positivity
  have hle : 1 ≤ (C.card : ℝ) / (4 * N) := by
    calc
      1 ≤ (C.card : ℝ) * (1 / (4 * N) * ε) := hreal
      _ ≤ (C.card : ℝ) * (1 / (4 * N) * 1) := by gcongr
      _ = _ := by ring
  have h4 := (le_div_iff₀ hNpos).1 hle
  have hh : (N : ℝ) ≤ C.card := by linarith
  exact_mod_cast hh

/-- **Shmerkin, Theorem B.1**, in all dimensions. The two positive
constants are continuous functions of the positive decay exponents.
The small radius is chosen before the measures, both decay exponents,
and the plate dimension; in particular it has the uniform dependencies
in the paper. The compact graph has a large set of pins and a large
fibre at every pin, and the spherical plate decay has coefficient one. -/
theorem shm_thm_B1_printed (d : ℕ) :
    ∃ c η : ℝ → ℝ → ℝ,
      Continuous (fun z : ℝ × ℝ => c z.1 z.2) ∧
      Continuous (fun z : ℝ × ℝ => η z.1 z.2) ∧
      (∀ α κ : ℝ, 0 < α → 0 < κ → 0 < c α κ ∧ 0 < η α κ) ∧
      ∀ Cμ Cν ε δt : ℝ, 0 < ε → ε < 1 → 0 < δt →
        ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ k : ℕ, 1 ≤ k → k < d →
          ∀ α κ : ℝ, 0 < α → 0 < κ →
          ∀ (μ ν : Measure V[d]) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
            ShmPlateBound μ (k - 1) κ Cμ → ShmPlateBound ν (k - 1) α Cν →
            μ (closedBall 0 1)ᶜ = 0 → ν (closedBall 0 1)ᶜ = 0 →
            (∀ x : V[d], ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
              ν (shmPlaneTube x U δt) ≤ ENNReal.ofReal (c α κ * ε)) →
            ShmSphericalGraph k μ ν ε (η α κ) r₀ := by
  classical
  refine ⟨shmB1c, shmB1eta, shmB1_constants_continuous.1, shmB1_constants_continuous.2, ?_, ?_⟩
  · intro α κ hα hκ
    have h : 0 < min (min α κ) 1 := lt_min (lt_min hα hκ) one_pos
    exact ⟨by unfold shmB1c; positivity, by unfold shmB1eta; positivity⟩
  intro Cμ Cν ε δt hε hε1 hδt
  have hcover : closedBall (0 : V[d]) 1 ⊆ ⋃ p : V[d], ball p δt := by
    intro z hz
    exact mem_iUnion.2 ⟨z, by simpa using hδt⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V[d]) 1).elim_finite_subcover
    (fun p : V[d] => ball p δt) (fun _ => isOpen_ball) hcover
  let S := (Finset.range (d + 1)) ×ˢ (Finset.range (C.card + 1))
  let P := fun (i : ℕ × ℕ) (r : ℝ) =>
    i.1 ≤ d → 0 < i.2 → 2 * ((1 : ℝ) / 2) ^ i.2 ≤ 1 / 100 →
    ∀ (μ ν : Measure V[d]) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (α κ : ℝ), 200 * ((1 : ℝ) / 2) ^ i.2 ≤ α → 200 * ((1 : ℝ) / 2) ^ i.2 ≤ κ →
      ShmPlateBound μ (i.1 - 1) κ Cμ → ShmPlateBound ν (i.1 - 1) α Cν →
      μ (closedBall 0 1)ᶜ = 0 → ν (closedBall 0 1)ᶜ = 0 →
      (∀ x : V[d], ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = i.1 →
        ν (shmPlaneTube x U δt) ≤ ENNReal.ofReal (1 / (4 * i.2) * ε)) →
      ShmSphericalGraph i.1 μ ν ε (((1 : ℝ) / 2) ^ i.2 / 4) r
  have hPmono : ∀ i r t, r ≤ t → r ≤ 1 → P i t → P i r := by
    intro i r t hrt hr1 ht hd hN hβ μ ν _ _ α κ hα hκ hμ hν hμB hνB hthin
    exact (ht hd hN hβ μ ν α κ hα hκ hμ hν hμB hνB hthin).mono le_rfl hrt hr1
  have hP : ∀ i ∈ S, ∃ t : ℝ, 0 < t ∧ P i t := by
    intro i hi
    by_cases hvalid : i.1 ≤ d ∧ 0 < i.2 ∧ 2 * ((1 : ℝ) / 2) ^ i.2 ≤ 1 / 100
    · obtain ⟨t, ht, h⟩ := shm_B1_dyadic (d := d) hvalid.1 hvalid.2.1 hvalid.2.2
        Cμ Cν ε δt hε hε1 hδt
      exact ⟨t, ht, fun _ _ _ => h⟩
    · exact ⟨1, one_pos, fun hd hN hβ => False.elim (hvalid ⟨hd, hN, hβ⟩)⟩
  obtain ⟨r₀, hr₀, hr₀1, hr₀P⟩ := shm_finite_radius S P hPmono hP
  refine ⟨r₀, hr₀, ?_⟩
  intro k hk hkd α κ hα hκ μ ν _ _ hμ hν hμB hνB hthin
  obtain ⟨N, hN, hβs, hα', hκ', hc, hη⟩ := shmB1_choose_dyadic hα hκ
  have hthin' : ∀ x : V[d], ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
      ν (shmPlaneTube x U δt) ≤ ENNReal.ofReal (1 / (4 * N) * ε) := by
    intro x U hU
    exact (hthin x U hU).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hε.le))
  have hNle : N ≤ C.card := shm_plate_cover_bounds_N hkd.le hνB hε hε1.le hN C hC hthin'
  have hi : (k, N) ∈ S := Finset.mem_product.2
    ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  have hgraph := hr₀P (k, N) hi hkd.le hN hβs μ ν α κ hα' hκ' hμ hν hμB hνB hthin'
  exact hgraph.mono hη le_rfl hr₀1

end Kolmogorov.PointToSet
