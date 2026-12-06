/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DilutionDimensions
import EffectiveDimension.Optimal.CHNonoptimalPacking
import EffectiveDimension.Projections.OptimalHausdorffOracle
import EffectiveDimension.Projections.OptimalPackingOracle

/-!
# Dilution preserves the failure of optimal oracles

For `0 < ρ < 1` and a set `S ⊆ [0,1)`, the image `E = dilutedReal ρ '' S` has
Hausdorff and packing dimension `ρ` times those of `S`, and every optimal
Hausdorff (respectively packing) oracle for `E` is an optimal Hausdorff
(respectively packing) oracle for `S`.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
proof of Theorem 41.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

/-- A fixed constant is eventually below a positive linear rate. -/
theorem dilution_const_eventually (c δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, c ≤ δ * (r : ℝ) := by
  filter_upwards [eventually_ge_atTop ⌈c / δ⌉₊] with r hr
  have h1 : c / δ ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have := (div_le_iff₀ hδ).1 h1
  linarith only [this]

/-- A one-sided retention inequality transfers along an index change. -/
theorem DilutionScale.retention {fA gA fB gB : ℕ → ℝ} {ρ CA CB : ℝ}
    {m : ℕ → ℕ} (hA : DilutionScale fA gA ρ CA m)
    (hB : DilutionScale fB gB ρ CB m) {ε c : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ r : ℕ in atTop, gA r ≤ gB r + c + (ρ * ε / 8) * (r : ℝ)) :
    ∀ᶠ n : ℕ in atTop, fA n ≤ fB n + ε * (n : ℝ) := by
  have hρ := hA.rho_pos
  have hδ : 0 < ρ * ε / 8 := by positivity
  have e1 := dilution_logError_eventually CA (ρ * ε / 8) hδ
  have e2 := dilution_logError_eventually CB (ρ * ε / 8) hδ
  have e3 := dilution_logError_eventually CA (ρ / 2) (by positivity)
  have e4 := dilution_const_eventually c (ρ * ε / 8) hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (e1.and (e2.and (e3.and e4))))
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨r, hr, hmr⟩ := hA.hit n
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN r (hn.trans hr)
  have x1 := hA.ext r
  have x2 := hB.ins r
  have x3 := hA.lower r
  rw [hmr] at x1 x2 x3
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hρr : ρ * (r : ℝ) ≤ 2 * (n : ℝ) := by linarith only [x3, h4]
  have h6 := mul_nonneg hε.le (sub_nonneg.2 hρr)
  nlinarith only [x1, x2, h1, h2, h3, h5, h6]

/-- Retention along the real presentation transfers from a dilution to its
source. -/
theorem dilutedReal_retention_transfer (A A' : Set ℕ) {ρ x ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx0 : 0 ≤ x) (hx1 : x < 1) (hε : 0 < ε)
    (h : ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat realPresentation A (dilutedReal ρ x)
        (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat realPresentation A' (dilutedReal ρ x)
          (dyadicRadius r) : ℝ) + (ρ * ε / 16) * (r : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (precisionComplexityNat realPresentation A x (dyadicRadius n) : ℝ) ≤
        (precisionComplexityNat realPresentation A' x (dyadicRadius n) : ℝ) +
          ε * (n : ℝ) := by
  obtain ⟨cA, hcA⟩ := precisionComplexityNat_real_euclideanOne_equiv A
  obtain ⟨cA', hcA'⟩ := precisionComplexityNat_real_euclideanOne_equiv A'
  obtain ⟨C1, hS1⟩ := dilutedReal_scale A hρ0 hρ1 hx0 hx1
  obtain ⟨C2, hS2⟩ := dilutedReal_scale A' hρ0 hρ1 hx0 hx1
  have hret := DilutionScale.retention hS1 hS2 (ε := ε / 2) (half_pos hε)
    (c := (cA : ℝ) + cA') (by
      filter_upwards [h] with r hr
      have a1 : ((precisionComplexityNat realPresentation A (dilutedReal ρ x)
          (dyadicRadius r) : ℕ) : ℝ) ≤ _ := hr
      have a2 : (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (dilutedReal ρ x)) (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat realPresentation A (dilutedReal ρ x)
            (dyadicRadius r) : ℝ) + cA := by
        exact_mod_cast (hcA _ r).2
      have a3 : (precisionComplexityNat realPresentation A'
          (dilutedReal ρ x) (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 1) A'
            (euclideanOne (dilutedReal ρ x)) (dyadicRadius r) : ℝ) + cA' := by
        exact_mod_cast (hcA' _ r).1
      linarith only [a1, a2, a3])
  have hc := dilution_const_eventually ((cA : ℝ) + cA') (ε / 2) (half_pos hε)
  filter_upwards [hret, hc] with n h1 h2
  have b1 : (precisionComplexityNat realPresentation A x (dyadicRadius n) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne x)
        (dyadicRadius n) : ℝ) + cA := by
    exact_mod_cast (hcA x n).1
  have b2 : (precisionComplexityNat (euclideanPresentation 1) A'
      (euclideanOne x) (dyadicRadius n) : ℝ) ≤
      (precisionComplexityNat realPresentation A' x (dyadicRadius n) : ℝ) +
        cA' := by
    exact_mod_cast (hcA' x n).2
  linarith only [b1, b2, h1, h2]

/-- The supremum of relative lower dimensions scales with the dilution. -/
theorem dilutedReal_image_iSup_lower (B : Set ℕ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1) :
    (⨆ y ∈ dilutedReal ρ '' S,
        (staticPointDimensions realPresentation B y).1) =
      ENNReal.ofReal ρ * ⨆ x ∈ S,
        (staticPointDimensions realPresentation B x).1 := by
  rw [iSup_image, ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun hx =>
    (dilutedReal_staticPointDimensions_real B hρ0 hρ1 (hS x hx).1
      (hS x hx).2).1

/-- The supremum of relative upper dimensions scales with the dilution. -/
theorem dilutedReal_image_iSup_upper (B : Set ℕ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1) :
    (⨆ y ∈ dilutedReal ρ '' S,
        (staticPointDimensions realPresentation B y).2) =
      ENNReal.ofReal ρ * ⨆ x ∈ S,
        (staticPointDimensions realPresentation B x).2 := by
  rw [iSup_image, ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun hx =>
    (dilutedReal_staticPointDimensions_real B hρ0 hρ1 (hS x hx).1
      (hS x hx).2).2

/-- Dilution by `ρ` multiplies the Hausdorff dimension by `ρ`. -/
theorem dimH_dilutedReal_image {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1) :
    _root_.dimH (dilutedReal ρ '' S) = ENNReal.ofReal ρ * _root_.dimH S := by
  apply le_antisymm
  · obtain ⟨A, hA⟩ := hausdorffAchievingOracle realPresentation S
    refine (hausdorffLeSupPointDimension realPresentation _ A).trans ?_
    rw [dilutedReal_image_iSup_lower A hρ0 hρ1 hS]
    exact mul_le_mul' le_rfl hA
  · obtain ⟨A, hA⟩ :=
      hausdorffAchievingOracle realPresentation (dilutedReal ρ '' S)
    rw [dilutedReal_image_iSup_lower A hρ0 hρ1 hS] at hA
    exact (mul_le_mul' le_rfl
      (hausdorffLeSupPointDimension realPresentation S A)).trans hA

/-- Dilution by `ρ` multiplies the packing dimension by `ρ`. -/
theorem metricPackingDimension_dilutedReal_image {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1) :
    metricPackingDimension (dilutedReal ρ '' S) =
      ENNReal.ofReal ρ * metricPackingDimension S := by
  apply le_antisymm
  · obtain ⟨A, hA⟩ := packingAchievingOracle realPresentation S
    refine (packingLeSupPointDimension realPresentation _ A).trans ?_
    rw [dilutedReal_image_iSup_upper A hρ0 hρ1 hS]
    exact mul_le_mul' le_rfl hA
  · obtain ⟨A, hA⟩ :=
      packingAchievingOracle realPresentation (dilutedReal ρ '' S)
    rw [dilutedReal_image_iSup_upper A hρ0 hρ1 hS] at hA
    exact (mul_le_mul' le_rfl
      (packingLeSupPointDimension realPresentation S A)).trans hA

private theorem ofReal_pos_ne (ρ : ℝ) (hρ : 0 < ρ) :
    ENNReal.ofReal ρ ≠ 0 ∧ ENNReal.ofReal ρ ≠ ⊤ :=
  ⟨(ENNReal.ofReal_pos.2 hρ).ne', ENNReal.ofReal_ne_top⟩

/-- An optimal Hausdorff oracle for a dilution is optimal for the source. -/
theorem optimalHausdorffOracle_of_dilutedReal_image {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1) {A : Set ℕ}
    (hA : OptimalHausdorffOracle realPresentation (dilutedReal ρ '' S) A) :
    OptimalHausdorffOracle realPresentation S A := by
  obtain ⟨h0, hinf⟩ := ofReal_pos_ne ρ hρ0
  obtain ⟨hsup, hret⟩ := hA
  refine ⟨?_, ?_⟩
  · rw [dilutedReal_image_iSup_lower A hρ0 hρ1 hS,
      dimH_dilutedReal_image hρ0 hρ1 hS] at hsup
    exact (ENNReal.mul_right_inj h0 hinf).1 hsup
  · intro B ε hε
    obtain ⟨y, hy, hdim, hr⟩ := hret B (ρ * ε / 16) (by positivity)
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, hx, ?_, ?_⟩
    · rw [dimH_dilutedReal_image hρ0 hρ1 hS,
        (dilutedReal_staticPointDimensions_real (oracleJoin A B) hρ0 hρ1
          (hS x hx).1 (hS x hx).2).1,
        show ENNReal.ofReal (ρ * ε / 16) =
          ENNReal.ofReal ρ * ENNReal.ofReal (ε / 16) by
          rw [← ENNReal.ofReal_mul hρ0.le]; ring_nf,
        ← mul_add] at hdim
      refine ((ENNReal.mul_le_mul_iff_right h0 hinf).1 hdim).trans ?_
      exact add_le_add le_rfl
        (ENNReal.ofReal_le_ofReal (by linarith only [hε]))
    · exact dilutedReal_retention_transfer A (oracleJoin A B) hρ0 hρ1
        (hS x hx).1 (hS x hx).2 hε hr

/-- An optimal packing oracle for a dilution is optimal for the source. -/
theorem optimalPackingOracle_of_dilutedReal_image {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1) {A : Set ℕ}
    (hA : OptimalPackingOracle realPresentation (dilutedReal ρ '' S) A) :
    OptimalPackingOracle realPresentation S A := by
  obtain ⟨h0, hinf⟩ := ofReal_pos_ne ρ hρ0
  obtain ⟨hsup, hret⟩ := hA
  refine ⟨?_, ?_⟩
  · rw [dilutedReal_image_iSup_upper A hρ0 hρ1 hS,
      metricPackingDimension_dilutedReal_image hρ0 hρ1 hS] at hsup
    exact (ENNReal.mul_right_inj h0 hinf).1 hsup
  · intro B ε hε
    obtain ⟨y, ⟨hy, hr⟩, hdim⟩ := hret B (ρ * ε / 16) (by positivity)
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, ⟨hx, ?_⟩, ?_⟩
    · exact dilutedReal_retention_transfer A (oracleJoin A B) hρ0 hρ1
        (hS x hx).1 (hS x hx).2 hε hr
    · rw [metricPackingDimension_dilutedReal_image hρ0 hρ1 hS,
        (dilutedReal_staticPointDimensions_real (oracleJoin A B) hρ0 hρ1
          (hS x hx).1 (hS x hx).2).2,
        show ENNReal.ofReal (ρ * ε / 16) =
          ENNReal.ofReal ρ * ENNReal.ofReal (ε / 16) by
          rw [← ENNReal.ofReal_mul hρ0.le]; ring_nf,
        ← mul_add] at hdim
      refine ((ENNReal.mul_le_mul_iff_right h0 hinf).1 hdim).trans ?_
      exact add_le_add le_rfl
        (ENNReal.ofReal_le_ofReal (by linarith only [hε]))

end Kolmogorov.PointToSet
