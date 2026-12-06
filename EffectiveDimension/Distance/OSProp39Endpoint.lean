/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp39
import EffectiveDimension.Distance.OSProp39EndpointConstants
import EffectiveDimension.Distance.OSProp39CircleEnergy
import EffectiveDimension.Distance.OSProp39CellFrostman

/-!
# Orponen–Shmerkin, Proposition 3.9: the logarithmic endpoint

The scale-dependent subcritical energy argument yields the two logarithmic
factors with a common good set of circle directions for all dense subsets.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

private theorem os39_subset_energy {δ : ℝ} (hδ : 0 < δ)
    {P Q : Finset (ℤ × ℤ)} (hQP : Q ⊆ P) (hQ : Q.Nonempty)
    (e : PlanePoint) (κ : ℝ) :
    metricEnergy ((cellMeasure δ Q).map (os39CircleProj e)) κ ≤
      ENNReal.ofReal (P.card / Q.card) ^ 2 *
        metricEnergy ((cellMeasure δ P).map (os39CircleProj e)) κ := by
  have hm := (continuous_os39CircleProj e).measurable
  calc metricEnergy ((cellMeasure δ Q).map (os39CircleProj e)) κ
      ≤ metricEnergy ((ENNReal.ofReal (P.card / Q.card) • cellMeasure δ P).map
            (os39CircleProj e)) κ :=
        metricEnergy_mono (Measure.map_mono (cellMeasure_le_smul hδ hQP hQ) hm) κ
    _ = _ := by
      rw [Measure.map_smul, metricEnergy_smul ENNReal.ofReal_ne_top]
      exact hm.aemeasurable

/-- Orponen–Shmerkin Proposition 3.9: energy bounds the projected count of the
half-open dyadic squares, simultaneously for every sufficiently large subset. -/
theorem os39_endpoint_count {δ κ a T : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (ha : 0 < a) (hT : 0 < T) {P Q : Finset (ℤ × ℤ)}
    (hP : P.Nonempty) (hQP : Q ⊆ P) (hcard : a * P.card ≤ Q.card)
    (e : PlanePoint)
    (hE : metricEnergy ((cellMeasure δ P).map (os39CircleProj e)) κ ≤ ENNReal.ofReal T) :
    a ^ 2 * δ ^ (-κ) / T ≤ deltaCount δ (os39CircleProj e '' os39HalfOpenUnion δ Q) := by
  classical
  have hp : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hq : (0 : ℝ) < Q.card := (mul_pos ha hp).trans_le hcard
  have hQ : Q.Nonempty := Finset.card_pos.mp (by exact_mod_cast hq)
  have hr : (P.card : ℝ) / Q.card ≤ 1 / a := by
    rw [div_le_div_iff₀ hq ha]; nlinarith
  have hE' : metricEnergy ((cellMeasure δ Q).map (os39CircleProj e)) κ ≤
      ENNReal.ofReal (T / a ^ 2) := by
    refine (os39_subset_energy hδ hQP hQ e κ).trans ?_
    calc ENNReal.ofReal (P.card / Q.card) ^ 2 *
          metricEnergy ((cellMeasure δ P).map (os39CircleProj e)) κ
        ≤ ENNReal.ofReal (1 / a) ^ 2 * ENNReal.ofReal T := by gcongr
      _ = ENNReal.ofReal (T / a ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
  have := isProbabilityMeasure_cellMeasure' hδ hQ
  have hm := (continuous_os39CircleProj e).measurable
  set X := os39CircleProj e '' os39HalfOpenUnion δ Q
  have hbounded : Bornology.IsBounded X := by
    refine ((isCompact_cellUnion2 δ Q).image (continuous_os39CircleProj e)).isBounded.subset ?_
    exact image_mono (os39_halfOpen_subset δ Q)
  have hfin : (deltaCells δ X).Finite := deltaCells_finite_of_bounded hδ hbounded
  set S := hfin.toFinset
  have hcount : deltaCount δ X = S.card := by
    rw [deltaCount, ncard_eq_toFinset_card _ hfin]
  set ρ := (cellMeasure δ Q).map (os39CircleProj e)
  have : IsProbabilityMeasure ρ := inferInstance
  have hmeas : MeasurableSet {y : ℝ | ⌊y / δ⌋ ∉ S} :=
    ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const δ))
      (MeasurableSet.of_discrete (s := {k | k ∉ S}))
  have hS : ρ {y | ⌊y / δ⌋ ∉ S} = 0 := by
    rw [Measure.map_apply hm hmeas]
    refine measure_mono_null (t := (os39HalfOpenUnion δ Q)ᶜ) ?_
      (os39_cellMeasure_compl_halfOpenUnion hδ Q)
    intro p hp' hpE
    refine hp' ?_
    exact hfin.mem_toFinset.2 ⟨_, ⟨p, hpE, rfl⟩, rfl⟩
  have key := ofReal_mul_sq_le_card_mul_metricEnergy hδ hκ ρ S hS
  rw [measure_univ, one_pow, mul_one] at key
  have key2 : ENNReal.ofReal (δ ^ (-κ)) ≤ ENNReal.ofReal (S.card * (T / a ^ 2)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact key.trans (by gcongr)
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key2
  have hres : δ ^ (-κ) / (T / a ^ 2) ≤ (deltaCount δ X : ℝ) := by
    rw [hcount, div_le_iff₀ (by positivity : 0 < T / a ^ 2)]
    exact hle
  calc a ^ 2 * δ ^ (-κ) / T = δ ^ (-κ) / (T / a ^ 2) := by field_simp
    _ ≤ _ := hres

/-- Orponen–Shmerkin Proposition 3.9, with a positive-measure good set.
The multiplicative constant depends only on `s`; at least half the direction
mass works for all positive density parameters and corresponding subsets.
The dyadic level is the base-two logarithm of the reciprocal scale. -/
theorem os_prop_39_endpoint {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      ∀ C₁ C₂ : ℝ, 1 ≤ C₁ → 1 ≤ C₂ →
      ∀ P : Finset (ℤ × ℤ), P.Nonempty →
      OS39DeltaSet ((1 / 2 : ℝ) ^ n) s C₁ P →
      ∀ (ν : Measure PlanePoint) [IsProbabilityMeasure ν],
      ν.support ⊆ {e | ‖e‖ = 1} →
      (∀ x : PlanePoint, ∀ r : ℝ, 0 < r →
        ν (ball x r) ≤ ENNReal.ofReal (C₂ * r ^ s)) →
      ∃ G : Set PlanePoint, MeasurableSet G ∧ G ⊆ ν.support ∧ 1 / 2 ≤ ν G ∧
        ∀ e ∈ G, ∀ a : ℝ, 0 < a → ∀ Q : Finset (ℤ × ℤ),
          Q ⊆ P → a * P.card ≤ Q.card →
          a ^ 2 * ((1 / 2 : ℝ) ^ n) ^ (-s) / (K * C₁ * C₂ * (n : ℝ) ^ 2) ≤
            deltaCount ((1 / 2 : ℝ) ^ n)
              (os39CircleProj e '' os39HalfOpenUnion ((1 / 2 : ℝ) ^ n) Q) := by
  obtain ⟨A, hA, hexp⟩ := os39_endpoint_exponent hs hs1
  refine ⟨272 * (1 + A) ^ 2, by positivity, ?_⟩
  intro n hn C₁ C₂ hC₁ hC₂ P hP hPset ν _ hνsupp hν
  obtain ⟨κ, hκ, hκs, hE, hpow⟩ := hexp n hn
  let δ : ℝ := (1 / 2 : ℝ) ^ n
  have hδ : 0 < δ := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let L := (1 + A) * (n : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  let B := 68 * C₁ * C₂ * L ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  let T := 2 * B
  have hT : 0 < T := by dsimp [T]; positivity
  let E := (energyConst κ s).toReal
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hEL : 1 + E ≤ L := by
    dsimp [L, E]
    linarith
  have hce : energyConst κ s = ENNReal.ofReal E :=
    (ENNReal.ofReal_toReal (energyConst_lt_top hκs).ne).symm
  let μ := cellMeasure δ P
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cellMeasure' hδ hP
  have hμE : metricEnergy μ κ ≤ ENNReal.ofReal (17 * C₁ * L) := by
    have h₀ := metricEnergy_cellMeasure_le hδ (by linarith : s ≤ 2)
      (by linarith : 0 ≤ 4 * C₁) hκ.le hκs hP
        (fun x _ r hr => os39_volume_ball_le hδ hs.le hs1.le hC₁ hPset x hr)
    refine h₀.trans ?_
    rw [hce, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 + 4 * (4 * C₁) * E ≤ 17 * C₁ * (1 + E) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hC₁) hE0]
    exact h1.trans (by gcongr)
  have hνae : ∀ᵐ e ∂ν, e ∈ ν.support := ae_iff.mpr Measure.measure_compl_support
  have hνunit : ∀ᵐ e ∂ν, ‖e‖ = 1 := hνae.mono fun e he => hνsupp he
  have havg : ∫⁻ e, metricEnergy (μ.map (os39CircleProj e)) κ ∂ν ≤ ENNReal.ofReal B := by
    refine (os39_circle_average hκ hκs hs1 hC₂ hν hνunit μ).trans ?_
    calc ENNReal.ofReal (4 * C₂ * (1 + E)) * metricEnergy μ κ
        ≤ ENNReal.ofReal (4 * C₂ * L) * ENNReal.ofReal (17 * C₁ * L) := by gcongr
      _ = ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [B]
        ring
  let bad := {e | ENNReal.ofReal T ≤ metricEnergy (μ.map (os39CircleProj e)) κ}
  have hm := measurable_os39CircleEnergy μ κ
  have hbadmeas : MeasurableSet bad := measurableSet_le measurable_const hm
  have hbad : ν bad ≤ 1 / 2 := by
    refine (meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.2 hT).ne'
      ENNReal.ofReal_ne_top).trans ?_
    calc _ ≤ ENNReal.ofReal B / ENNReal.ofReal T := by gcongr
      _ = 1 / 2 := by
        rw [← ENNReal.ofReal_div_of_pos hT]
        have heq : B / T = 1 / 2 := by dsimp [T]; field_simp
        rw [heq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  let G := badᶜ ∩ ν.support
  have hG : MeasurableSet G := hbadmeas.compl.inter Measure.isClosed_support.measurableSet
  have hGhalf : 1 / 2 ≤ ν G := by
    dsimp [G]
    rw [measure_inter_conull Measure.measure_compl_support, prob_compl_eq_one_sub hbadmeas]
    calc (1 : ℝ≥0∞) / 2 = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
      _ ≤ _ := tsub_le_tsub_left hbad 1
  refine ⟨G, hG, inter_subset_right, hGhalf, ?_⟩
  intro e he a ha Q hQP hcard
  have hgood : metricEnergy (μ.map (os39CircleProj e)) κ ≤ ENNReal.ofReal T := by
    have : ¬ ENNReal.ofReal T ≤ metricEnergy (μ.map (os39CircleProj e)) κ := he.1
    exact (lt_of_not_ge this).le
  have hcount := os39_endpoint_count hδ hκ ha hT hP hQP hcard e hgood
  have hden : 272 * (1 + A) ^ 2 * C₁ * C₂ * (n : ℝ) ^ 2 = 2 * T := by
    dsimp [T, B, L]
    ring
  rw [hden]
  refine le_trans ?_ hcount
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * T) hT]
  have hp : δ ^ (-s) ≤ 2 * δ ^ (-κ) := hpow
  calc a ^ 2 * δ ^ (-s) * T ≤ a ^ 2 * (2 * δ ^ (-κ)) * T := by gcongr
    _ = a ^ 2 * δ ^ (-κ) * (2 * T) := by ring

/-- Orponen–Shmerkin Proposition 3.9, as printed: a single direction in the
support works for every subset of the prescribed relative size. The proof
even permits any finite family of dyadic squares, not just in the unit square. -/
theorem os_prop_39_printed {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      ∀ a C₁ C₂ : ℝ, 0 < a → 1 ≤ C₁ → 1 ≤ C₂ →
      ∀ P : Finset (ℤ × ℤ), P.Nonempty →
      OS39DeltaSet ((1 / 2 : ℝ) ^ n) s C₁ P →
      ∀ (ν : Measure PlanePoint) [IsProbabilityMeasure ν],
      ν.support ⊆ {e | ‖e‖ = 1} →
      (∀ x : PlanePoint, ∀ r : ℝ, 0 < r →
        ν (ball x r) ≤ ENNReal.ofReal (C₂ * r ^ s)) →
      ∃ e ∈ ν.support, ∀ ε : ℝ, 0 < ε →
        ∀ Q : Finset (ℤ × ℤ), Q ⊆ P → a * P.card ≤ Q.card →
        a ^ 2 * ((1 / 2 : ℝ) ^ n) ^ (-s) / (K * C₁ * C₂ * (n : ℝ) ^ 2) ≤
          deltaCount ((1 / 2 : ℝ) ^ n)
            (os39CircleProj e '' os39HalfOpenUnion ((1 / 2 : ℝ) ^ n) Q) := by
  obtain ⟨K, hK, h⟩ := os_prop_39_endpoint hs hs1
  refine ⟨K, hK, ?_⟩
  intro n hn a C₁ C₂ ha hC₁ hC₂ P hP hPset ν _ hνsupp hν
  obtain ⟨G, _, hGS, hGhalf, hG⟩ :=
    h n hn C₁ C₂ hC₁ hC₂ P hP hPset ν hνsupp hν
  obtain ⟨e, he⟩ := nonempty_of_measure_ne_zero
    (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) hGhalf).ne'
  exact ⟨e, hGS he, fun _ _ Q hQP hcard => hG e he a ha Q hQP hcard⟩

end Kolmogorov.PointToSet
