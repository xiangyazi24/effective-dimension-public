/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.SumProductExpansion

/-!
# Marstrand over a set of directions, and sums of dilates

The Marstrand step of O'Regan–Shmerkin–Wang (arXiv:2511.21656), Proposition 4.1: the directions
must come from a prescribed set (there, `M·K^P − M·K^P`), not from the whole cube. The Markov
argument of `CubeMarstrand` works on any measurable `T ⊆ [1/2,1]^(n)` of positive measure, with the
lower bound scaled by `|T|`. Applied to the uniform measure on `A^(n)` for a compact `A ⊆ ℝ` with
`|A ∩ B(x,r)| ≤ C r^κ |A|` (`nκ > 1`), this gives `v ∈ S^n` with
`|v₁A + ⋯ + v_nA| ≳ |S|^n / I_1`.
-/

open MeasureTheory Set Metric Filter
open scoped Pointwise ENNReal Topology

namespace Kolmogorov.PointToSet

variable {m : ℕ}

/-- Directions in `T` with small collision probability fill half of `T`. -/
theorem half_le_volume_collision_lt_of_subset (ν : Measure (Fin (m + 1) → ℝ)) [SFinite ν]
    {ε J η : ℝ} (hε : 0 < ε) (hJ : 0 < J) (hη : 0 < η)
    (hI : metricEnergy ν 1 ≤ ENNReal.ofReal J) {T : Set (Fin (m + 1) → ℝ)}
    (hT : T ⊆ dirCube (m + 1)) (hTη : ENNReal.ofReal η ≤ volume T) :
    ENNReal.ofReal (η / 2) ≤ (volume.restrict T)
      {v | collision ν v ε < ENNReal.ofReal (8 * ε * ((1 / 2) ^ m * J / (2 * η)))} := by
  set ρ := volume.restrict T
  set X := ENNReal.ofReal (η / 2) with hX
  set t := ENNReal.ofReal (8 * ε * ((1 / 2) ^ m * J / (2 * η)))
  have hPm : Measurable fun v => collision ν v ε :=
    measurable_measure_prodMk_left (measurableSet_collisionSet ε)
  have ht0 : t ≠ 0 := by simp [t]; positivity
  have hmarkov : ρ {v | t ≤ collision ν v ε} ≤ X := by
    refine (meas_ge_le_lintegral_div hPm.aemeasurable ht0 ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ v in T, collision ν v ε ≤ ∫⁻ v in dirCube (m + 1), collision ν v ε :=
          lintegral_mono_set hT
      _ ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) ^ m * metricEnergy ν 1 :=
          lintegral_collision_le ν hε
      _ ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) ^ m * ENNReal.ofReal J := by gcongr
      _ = X * t := by
        rw [hX, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring
  have huniv : ENNReal.ofReal η ≤ ρ univ := by
    rw [Measure.restrict_apply_univ]; exact hTη
  have hXX : ENNReal.ofReal η = X + X := by
    rw [hX, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hcov : ρ univ ≤ ρ {v | collision ν v ε < t} + ρ {v | t ≤ collision ν v ε} := by
    refine (measure_mono fun v _ => ?_).trans (measure_union_le _ _)
    rcases lt_or_ge (collision ν v ε) t with h | h
    · exact Or.inl h
    · exact Or.inr h
  rw [hXX] at huniv
  exact (ENNReal.add_le_add_iff_right (by simp [hX])).1
    ((huniv.trans hcov).trans (add_le_add le_rfl hmarkov))

/-- **Marstrand over a set of directions.** If `T ⊆ [1/2,1]^(m+1)` is measurable with `|T| ≥ η`
and `ν` is a probability measure concentrated on a compact `K` with `I_1(ν) ≤ J`, then some
`v ∈ T` has `|v · K| ≥ η / (4J)`. -/
theorem exists_mem_le_volume_image {ν : Measure (Fin (m + 1) → ℝ)} [IsProbabilityMeasure ν]
    {K : Set (Fin (m + 1) → ℝ)} (hK : IsCompact K) (hνK : ν Kᶜ = 0) {J η : ℝ} (hJ : 0 < J)
    (hη : 0 < η) (hI : metricEnergy ν 1 ≤ ENNReal.ofReal J) {T : Set (Fin (m + 1) → ℝ)}
    (hTm : MeasurableSet T) (hT : T ⊆ dirCube (m + 1)) (hTη : ENNReal.ofReal η ≤ volume T) :
    ∃ v ∈ T, ENNReal.ofReal (η / (4 * J)) ≤ volume (dirProj v '' K) := by
  set J' := (1 / 2) ^ m * J / (2 * η)
  have hJ' : 0 < J' := by positivity
  set ρ := volume.restrict T
  set X := ENNReal.ofReal (η / 2)
  have hX0 : X ≠ 0 := by simp [X]; positivity
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have heps : ∀ k, 0 < eps k := fun k => by positivity
  let H : ℕ → Set (Fin (m + 1) → ℝ) :=
    fun k => {v | collision ν v (eps k) < ENNReal.ofReal (8 * eps k * J')}
  have hHm : ∀ k, MeasurableSet (H k) := fun k =>
    measurableSet_lt (measurable_measure_prodMk_left (measurableSet_collisionSet _))
      measurable_const
  have hHX : ∀ k, X ≤ ρ (H k) := fun k =>
    half_le_volume_collision_lt_of_subset ν (heps k) hJ hη hI hT hTη
  let s : ℕ → Set (Fin (m + 1) → ℝ) := fun M => ⋃ k ≥ M, H k
  have hs_anti : Antitone s := fun M N hMN =>
    iUnion₂_subset fun k hk => subset_biUnion_of_mem (hMN.trans hk)
  have hsm : ∀ M, NullMeasurableSet (s M) ρ := fun M =>
    (MeasurableSet.biUnion (to_countable _) fun k _ => hHm k).nullMeasurableSet
  have hlim : X ≤ ρ (⋂ M, s M) := by
    have hfin : ρ (s 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
      rw [Measure.restrict_apply_univ]
      refine ne_top_of_le_ne_top ?_ (measure_mono hT)
      rw [volume_dirCube]; finiteness
    rw [hs_anti.measure_iInter hsm ⟨0, hfin⟩]
    exact le_iInf fun M =>
      (hHX M).trans (measure_mono (subset_biUnion_of_mem (u := H) (show M ≥ M from le_rfl)))
  have hpos : ρ (⋂ M, s M) ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hX0) hlim).ne'
  rw [Measure.restrict_apply' hTm] at hpos
  obtain ⟨v, hvs, hvT⟩ := nonempty_of_measure_ne_zero hpos
  refine ⟨v, hvT, ?_⟩
  have hS : IsCompact (dirProj v '' K) := hK.image (continuous_dirProj v)
  have hall : ∀ ε > 0, ENNReal.ofReal (1 / (8 * J')) ≤
      volume (cthickening ε (dirProj v '' K)) := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    have hvM := mem_iInter.1 hvs M
    simp only [s, mem_iUnion] at hvM
    obtain ⟨k, hk, hvk⟩ := hvM
    refine (le_volume_cthickening_of_collision_lt hK hνK (heps k) hJ' hvk).trans
      (measure_mono (cthickening_mono ?_ _))
    calc eps k = 1 / ((k : ℝ) + 1) := rfl
      _ ≤ 1 / ((M : ℝ) + 1) := by gcongr
      _ ≤ ε := hM.le
  have ht := (tendsto_measure_cthickening_of_isCompact (μ := volume) hS).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h1 := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hall ε hε)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  have hq : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq0 : 0 < (1 / 2 : ℝ) ^ m := by positivity
  rw [show 1 / (8 * J') = η / (4 * ((1 / 2) ^ m * J)) by simp only [J']; field_simp; ring]
  gcongr
  nlinarith

/-- The energy constant of the uniform measure on `A^(n)`. -/
noncomputable def marstrandEnergy (n : ℕ) (κ C : ℝ) : ℝ :=
  1 + C ^ n * (energyConst 1 ((n : ℝ) * κ)).toReal

theorem marstrandEnergy_pos {n : ℕ} {κ C : ℝ} (hC : 0 ≤ C) : 0 < marstrandEnergy n κ C := by
  unfold marstrandEnergy
  have : 0 ≤ C ^ n * (energyConst 1 ((n : ℝ) * κ)).toReal := by positivity
  linarith

theorem dirProj_image_pi_subset (v : Fin (m + 1) → ℝ) (A : Set ℝ) :
    dirProj v '' Set.pi univ (fun _ => A) ⊆ ∑ j, v j • A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (Set.mem_fintype_sum _ _).2
    ⟨fun j => v j * x j, fun j => Set.smul_mem_smul_set (hx j trivial), rfl⟩

/-- **Sums of dilates with directions in `S`.** Let `A ⊆ ℝ` be compact with `|A| > 0` and
`|A ∩ B(x,r)| ≤ C r^κ |A|` for `x ∈ A`, `r > 0`, and `(m+1)κ > 1`. If `S ⊆ [1/2,1]` is measurable
with `|S| ≥ η`, then some `v ∈ S^(m+1)` has `|v₀A + ⋯ + v_mA| ≥ η^(m+1) / (4 I)`, where
`I = marstrandEnergy (m+1) κ C`. -/
theorem exists_mem_le_volume_sum {κ C : ℝ} (hmκ : 1 < ((m + 1 : ℕ) : ℝ) * κ) (hC : 0 ≤ C)
    {A : Set ℝ} (hA : IsCompact A) (hA0 : volume A ≠ 0)
    (hb : ∀ x ∈ A, ∀ r : ℝ, 0 < r → volume (A ∩ ball x r) ≤ ENNReal.ofReal (C * r ^ κ) * volume A)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc (1 / 2) 1) {η : ℝ} (hη : 0 < η)
    (hSη : ENNReal.ofReal η ≤ volume S) :
    ∃ v : Fin (m + 1) → ℝ, (∀ j, v j ∈ S) ∧
      ENNReal.ofReal (η ^ (m + 1) / (4 * marstrandEnergy (m + 1) κ C)) ≤
        volume (∑ j, v j • A) := by
  have hAfin : volume A ≠ ⊤ := hA.measure_lt_top.ne
  set μA : Measure ℝ := (volume A)⁻¹ • volume.restrict A
  have : IsProbabilityMeasure μA :=
    ⟨by simp [μA, ENNReal.inv_mul_cancel hA0 hAfin]⟩
  have hμball : ∀ x ∈ A, ∀ r : ℝ, 0 < r → μA (ball x r) ≤ ENNReal.ofReal (C * r ^ κ) := by
    intro x hx r hr
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_ball, smul_eq_mul, inter_comm]
    calc (volume A)⁻¹ * volume (A ∩ ball x r)
        ≤ (volume A)⁻¹ * (ENNReal.ofReal (C * r ^ κ) * volume A) := by gcongr; exact hb x hx r hr
      _ = ENNReal.ofReal (C * r ^ κ) := by
        rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hA0 hAfin, mul_one]
  have hμA : μA Aᶜ = 0 := by
    simp [μA, Measure.restrict_apply hA.measurableSet.compl]
  set ν : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ => μA
  set K' : Set (Fin (m + 1) → ℝ) := Set.pi univ fun _ => A
  have hK' : IsCompact K' := isCompact_univ_pi fun _ => hA
  have hμK1 : μA A = 1 := (prob_compl_eq_zero_iff hA.measurableSet).1 hμA
  have hνK : ν K'ᶜ = 0 := by
    refine (prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => hA.measurableSet)).2 ?_
    simp [ν, Measure.pi_pi, hμK1]
  have hae : ∀ᵐ x ∂ν, x ∈ K' := mem_ae_iff.2 hνK
  have hball : ∀ᵐ x ∂ν, ∀ r : ℝ, 0 < r →
      ν (ball x r) ≤ ENNReal.ofReal (C ^ (m + 1) * r ^ (((m + 1 : ℕ) : ℝ) * κ)) :=
    hae.mono fun x hx r hr => pi_measure_ball_le hC hμball (fun i => hx i trivial) hr
  set J := marstrandEnergy (m + 1) κ C
  have hJ : 0 < J := marstrandEnergy_pos hC
  have hE := metricEnergy_le_of_prob (by positivity) zero_le_one hmκ hball
  have hEJ : metricEnergy ν 1 ≤ ENNReal.ofReal J := by
    refine hE.trans (le_of_eq ?_)
    have hfin := (energyConst_lt_top hmκ).ne
    simp only [J, marstrandEnergy]
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]
  set T : Set (Fin (m + 1) → ℝ) := Set.pi univ fun _ => S
  have hTm : MeasurableSet T := MeasurableSet.univ_pi fun _ => hSm
  have hTc : T ⊆ dirCube (m + 1) := fun v hv i _ => hS (hv i trivial)
  have hTη : ENNReal.ofReal (η ^ (m + 1)) ≤ volume T := by
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hη.le]
    gcongr
  obtain ⟨v, hvT, hv⟩ := exists_mem_le_volume_image hK' hνK hJ (by positivity) hEJ hTm hTc hTη
  exact ⟨v, fun j => hvT j trivial, hv.trans (measure_mono (dirProj_image_pi_subset v A))⟩

end Kolmogorov.PointToSet
