/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp36Seed
import EffectiveDimension.Distance.OSProp36
import EffectiveDimension.Distance.OSProp37Rescale
import EffectiveDimension.Distance.OSWCor218

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Proposition 3.6 of Orponen–Shmerkin: at a coarse scale chosen as an
inverse power of the Frostman parameter, tube smallness suffices for
all-scale thin tubes, with polynomial constant and loss. -/
theorem os36_coarse_tubes {t s σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hσ : 0 < σ) (hσs : σ < s) (hs1 : s ≤ 1) :
    ∃ a H L : ℝ, 1 ≤ a ∧ 1 ≤ H ∧ 1 ≤ L ∧
      ∀ (U : ℝ), H ≤ U →
        ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
          (X Y : Set PlanePoint), MeasurableSet X → MeasurableSet Y →
          X ⊆ box3 → Y ⊆ box3 → μ Xᶜ = 0 → ν Yᶜ = 0 →
          (∀ x ∈ X, ∀ y ∈ Y, 1 / U ≤ ‖y - x‖) →
          (∀ z r, 0 < r → μ (ball z r) ≤ ENNReal.ofReal (U * r ^ s)) →
          (∀ z r, 0 < r → ν (ball z r) ≤ ENNReal.ofReal (U * r ^ s)) →
          (∀ x e : PlanePoint, ‖e‖ = 1 →
            μ (pinLineTube x e (U ^ (-a))) ≤ ENNReal.ofReal (U * (U ^ (-a)) ^ t) ∧
            ν (pinLineTube x e (U ^ (-a))) ≤ ENNReal.ofReal (U * (U ^ (-a)) ^ t)) →
          OSWThin μ ν σ (U ^ L) (1 - L / U) ∧ OSWThin ν μ σ (U ^ L) (1 - L / U) := by
  have hs : 0 < s := hσ.trans hσs
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < s * s / 40)
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN
      have hh : s * s ≤ 1 := by nlinarith
      linarith
    · exact h
  let β : ℝ := ((1 : ℝ) / 2) ^ N
  have hβ : 0 < β := by dsimp [β]; positivity
  have hsN : 0 < ((s.toNNReal : ℝ≥0) : ℝ) := by simpa using hs
  have hsN1 : ((s.toNNReal : ℝ≥0) : ℝ) ≤ 1 := by rwa [Real.coe_toNNReal _ hs.le]
  obtain ⟨A, hA, hseed⟩ := os36_seed_poly hsN hsN1 hNpos (β := β) rfl
    (by rw [Real.coe_toNNReal _ hs.le]; exact hN.le)
  obtain ⟨k, B, P, hB, hP, hpoly⟩ := os_prop_36_poly hβ hσ hσs hs1
  let a : ℝ := 3 / t
  have ha : 1 ≤ a := by dsimp [a]; rw [le_div_iff₀ ht]; linarith
  let H : ℝ := max 100000 (max (4 * N) (max B (10 * 5 ^ k)))
  have hH : 1 ≤ H := by dsimp [H]; linarith [le_max_left (100000 : ℝ) (max (4 * N) (max B (10 * 5 ^ k)))]
  let J := (a + 1) * (A * β)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let L := max (1 + (3 + J) * P) (5 ^ k)
  have hL : 1 ≤ L := by
    have hh : 0 ≤ (3 + J) * P := by positivity
    exact le_trans (by linarith only [hh]) (le_max_left _ _)
  refine ⟨a, H, L, ha, hH, hL, ?_⟩
  intro U hU μ ν _ _ X Y hX hY hXb hYb hμX hνY hsep hμ hν htube
  have hU1 : 1 ≤ U := hH.trans hU
  have hU0 : 0 < U := by linarith
  have hUbig : 100000 ≤ U := (le_max_left _ _).trans hU
  have hUN : 4 * (N : ℝ) ≤ U := ((le_max_left _ _).trans (le_max_right _ _)).trans hU
  have hUB : B ≤ U := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hU
  have hUk : 10 * (5 : ℝ) ^ k ≤ U :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hU
  have : IsProbabilityMeasure (μ.map box3Hom) := (Measure.isProbabilityMeasure_map_iff measurable_box3Hom.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map box3Hom) := (Measure.isProbabilityMeasure_map_iff measurable_box3Hom.aemeasurable).2 inferInstance
  let C := max (max 1 (U * 7 ^ s)) (7 / (1 / U))
  have hS : OSWPairSetting (μ.map box3Hom) (ν.map box3Hom) (box3Set X) (box3Set Y) s C :=
    oswPairSetting_box3 hX hY hXb hYb hμX hνY (by positivity) hsep hs hμ hν
  have hC : C ≤ 7 * U := by
    have h7 : (7 : ℝ) ^ s ≤ 7 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 7) hs1
    dsimp [C]
    rw [div_div_eq_mul_div, div_one]
    exact max_le (max_le (by linarith) (by
      rw [mul_comm U]
      exact mul_le_mul_of_nonneg_right h7 hU0.le)) le_rfl
  let D := U ^ (a + 1)
  have hd1 : U ≤ D := by
    simpa using Real.rpow_le_rpow_of_exponent_le hU1 (show 1 ≤ a + 1 from by linarith)
  have hd2 : U ^ (2 : ℝ) ≤ D :=
    Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have hCD : C ≤ D := hC.trans (by rw [Real.rpow_two] at hd2; nlinarith [mul_nonneg hU0.le (show 0 ≤ U - 7 from by linarith)])
  have hD : 100000 ≤ D := hUbig.trans hd1
  have hD0 : 0 < D := by linarith
  let R := U ^ (-a)
  have hDR : 1 / D ≤ R / 7 := by
    have hDR' : D * R = U := by
      dsimp [D, R]
      rw [← Real.rpow_add hU0, show a + 1 + -a = 1 from by ring, Real.rpow_one]
    rw [div_le_div_iff₀ hD0 (by norm_num : (0 : ℝ) < 7)]
    linarith
  have htube' : ∀ (ρ : Measure PlanePoint),
      (∀ x e : PlanePoint, ‖e‖ = 1 → ρ (pinLineTube x e R) ≤ ENNReal.ofReal (U * R ^ t)) →
      ∀ x e : PlanePoint, ‖e‖ = 1 →
        ((ρ.map box3Hom).map fun y => y - oswSqCentre) (pinLineTube x e (R / 7)) ≤
          ENNReal.ofReal (1 / (4 * N) * (1 / U)) := by
    intro ρ hρ x e he
    rw [Measure.map_apply (by fun_prop) (measurableSet_pinLineTube _ _ _), preimage_sub_pinLineTube,
      Measure.map_apply measurable_box3Hom (measurableSet_pinLineTube _ _ _),
      box3Hom, preimage_oswHom_pinLineTube (by norm_num) he,
      mul_div_cancel₀ R (by norm_num : (7 : ℝ) ≠ 0)]
    refine (hρ _ e he).trans (ENNReal.ofReal_le_ofReal ?_)
    have ha' : a * t = 3 := by dsimp [a]; field_simp
    have hpow : R ^ t = U ^ (-3 : ℝ) := by
      dsimp [R]; rw [← Real.rpow_mul hU0.le, neg_mul, ha']
    rw [hpow, Real.rpow_neg hU0.le]
    have ht3 : U ^ (3 : ℝ) = U ^ (3 : ℕ) := by norm_num
    rw [ht3]
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast hNpos
    calc U * (U ^ (3 : ℕ))⁻¹ = (1 / U) * (1 / U) := by field_simp
      _ ≤ (1 / (4 * N)) * (1 / U) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hUN) (by positivity)
  have hseedgen : ∀ (ρ τ : Measure PlanePoint) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ],
      FrostmanBallBound (ρ.map box3Hom) s.toNNReal C →
      FrostmanBallBound (τ.map box3Hom) s.toNNReal C →
      (ρ.map box3Hom) oswUnitSqᶜ = 0 → (τ.map box3Hom) oswUnitSqᶜ = 0 →
      (∀ x e : PlanePoint, ‖e‖ = 1 → τ (pinLineTube x e R) ≤ ENNReal.ofReal (U * R ^ t)) →
      OSWThin (ρ.map box3Hom) (τ.map box3Hom) β (U ^ J) (1 - 1 / U) := by
    intro ρ τ _ _ hρ hτ hρS hτS hτT
    have : IsProbabilityMeasure (ρ.map box3Hom) := (Measure.isProbabilityMeasure_map_iff measurable_box3Hom.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (τ.map box3Hom) := (Measure.isProbabilityMeasure_map_iff measurable_box3Hom.aemeasurable).2 inferInstance
    have hf : Measurable fun y : PlanePoint => y - oswSqCentre := by fun_prop
    have : IsProbabilityMeasure ((ρ.map box3Hom).map fun y => y - oswSqCentre) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((τ.map box3Hom).map fun y => y - oswSqCentre) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    have h := hseed _ _ (hρ.map_sub _) (hτ.map_sub _)
      (map_sub_centre_compl_closedBall hρS) (map_sub_centre_compl_closedBall hτS)
      hD hCD hCD (by exact div_le_div_of_nonneg_left zero_le_one hU0 hd1)
      (by rw [div_le_one hU0]; exact hU1) hDR (htube' τ hτT)
    have h' := OSWThin.of_map_sub oswSqCentre h
    have heq : D ^ (A * β) = U ^ J := by dsimp [D, J]; rw [← Real.rpow_mul hU0.le]
    rwa [heq] at h'
  have g₁ := hseedgen μ ν hS.frostman_left hS.symm.frostman_left hS.null_left hS.symm.null_left
    (fun x e he => (htube x e he).2)
  have g₂ := hseedgen ν μ hS.symm.frostman_left hS.frostman_left hS.symm.null_left hS.null_left
    (fun x e he => (htube x e he).1)
  have hsmall : (5 : ℝ) ^ k * (1 / U) ≤ 1 / 10 := by
    rw [mul_one_div, div_le_iff₀ hU0]; linarith
  obtain ⟨o₁, o₂⟩ := hpoly _ _ _ _ C (U ^ J) (1 / U) hS
    (Real.one_le_rpow hU1 hJ) (by positivity) hsmall g₁ g₂
  have hC2 : C ≤ U ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith [mul_nonneg hU0.le (show 0 ≤ U - 7 from by linarith)]
  have hbase : C * U ^ J / (1 / U) ≤ U ^ (3 + J) := by
    calc
      _ ≤ U ^ (2 : ℝ) * U ^ J / (1 / U) := by gcongr
      _ = _ := by
        have h1 : U ^ (2 : ℝ) * U ^ J / (1 / U) = U ^ (2 + J) * U := by
          rw [div_div_eq_mul_div, div_one, ← Real.rpow_add hU0]
        rw [h1]
        calc U ^ (2 + J) * U = U ^ (2 + J) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hU0]; congr 1; ring
  have hbound : B * (C * U ^ J / (1 / U)) ^ P ≤ U ^ L := by
    calc
      _ ≤ U * (U ^ (3 + J)) ^ P := mul_le_mul hUB
        (Real.rpow_le_rpow (by positivity) hbase hP) (by positivity) hU0.le
      _ = U ^ (1 + (3 + J) * P) := by
        calc U * (U ^ (3 + J)) ^ P = U ^ (1 : ℝ) * U ^ ((3 + J) * P) := by
              rw [Real.rpow_one, Real.rpow_mul hU0.le]
          _ = _ := by rw [← Real.rpow_add hU0]
      _ ≤ U ^ L := Real.rpow_le_rpow_of_exponent_le hU1 (le_max_left _ _)
  have hc : 1 - L / U ≤ 1 - 5 ^ k * (1 / U) := by
    rw [mul_one_div]
    linarith [div_le_div_of_nonneg_right (le_max_right (1 + (3 + J) * P) ((5 : ℝ) ^ k)) hU0.le]
  exact ⟨((o₁.mono_K hbound).mono_c hc).of_map_box3Hom hσ.le (by positivity),
    ((o₂.mono_K hbound).mono_c hc).of_map_box3Hom hσ.le (by positivity)⟩

end Kolmogorov.PointToSet
