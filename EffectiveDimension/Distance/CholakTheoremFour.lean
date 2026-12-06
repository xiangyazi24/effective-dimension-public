/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakTheoremFourScale
import EffectiveDimension.Distance.CholakExceptionalProjections
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Line.LocalizedEnumerationInformation

/-!
# Theorem 4 and Theorem 13

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4 (§5) and Theorem 13
(§7). The one-scale dichotomy (`theorem4_scale`) is used with the parent
precision `q = ⌊εr/2⌋`. Its first alternative contradicts `ε > 2δ`, which
follows from `4δ/ε < dim^A(e) ≤ 2`. Its second contradicts a lower slope
`γ` of `e` with `γε/2 > 2δ`. When the condition precision exceeds the
output precision the self-conditional cost is bounded, and the estimate
holds at every large precision. Theorem 13 then holds unconditionally
through `theorem13_of_theorem4`.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability InnerProductSpace RealInnerProductSpace

noncomputable section

theorem dyadicRadius_le_of_le {r s : ℕ} (h : r ≤ s) : dyadicRadius s ≤ dyadicRadius r := by
  rw [dyadicRadius_eq, dyadicRadius_eq]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- With the condition at least as precise as the output, the
self-conditional cost is bounded. -/
theorem self_conditional_bounded (A : Set ℕ) :
    ∃ B : ℕ, ∀ (x : PlanePoint) (r s : ℕ), r ≤ s →
      conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x r s ≤ B := by
  obtain ⟨C, -, hC⟩ := oraclePrefixComplexityNat_self_bound A
  refine ⟨⌈C⌉₊, fun x r s hrs => ?_⟩
  apply conditionalPrecisionComplexityNat_le_of_approximants
  intro j hj
  refine ⟨j, lt_of_lt_of_le hj (dyadicRadius_le_of_le hrs), ?_⟩
  unfold oracleConditionalIndexComplexity
  exact Nat.cast_le.mp ((hC _).trans (Nat.le_ceil C))

/-- Theorem 4 of Cholak et al., for every oracle, point, direction and
pair of rational parameters. -/
theorem cholak_theorem4 (A : Set ℕ) (x e : PlanePoint) (δ ε : ℚ) : Theorem4 A x e δ ε := by
  intro he hδ hδ1 hε hε1 hdim
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1R : (ε : ℝ) < 1 := by exact_mod_cast hε1
  -- the lower slope of e
  have hdim2 : (staticPointDimensions (euclideanPresentation 2) A e).1 ≤ 2 := by
    have h1 := euclidean_lower_relative_dimension_le_upper 2 A e
    have h2 := euclidean_upper_relative_dimension_le_ambient 2 A e
    exact h1.trans (by exact_mod_cast h2)
  obtain ⟨γ, hγ0, hγlo, hγhi⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdim
  have hγlt2 : γ < 2 := by
    have h : ENNReal.ofReal γ < ENNReal.ofReal 2 := by
      rw [ENNReal.ofReal_ofNat]; exact hγhi.trans_le hdim2
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp h
  have h4γ : 4 * (δ : ℝ) / ε < γ := (ENNReal.ofReal_lt_ofReal_iff'.mp hγlo).1
  have hγε : 4 * (δ : ℝ) < γ * ε := (div_lt_iff₀ hεR).mp h4γ
  have hγpos : 0 < γ := by
    have : 0 < 4 * (δ : ℝ) / ε := by positivity
    linarith
  have h2δε : 2 * (δ : ℝ) < ε := by nlinarith
  obtain ⟨N₁, hN₁⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A e
    hγhi
  -- the one-scale dichotomy and the bounded case
  obtain ⟨C, _hC0, hscale⟩ := theorem4_scale A he x δ ε hε.le
  obtain ⟨B, hB⟩ := self_conditional_bounded A
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ : ℝ, κ = (ε : ℝ) - 2 * δ := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ : ℝ, κ = γ * ε / 2 - 2 * δ := ⟨_, rfl⟩
  have hκ₁0 : 0 < κ₁ := by rw [hκ₁]; linarith
  have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; linarith
  obtain ⟨R₁, hR₁⟩ := eventually_logarithmic_precision_bound C (κ₁ / 2) (by positivity)
  obtain ⟨R₂, hR₂⟩ := eventually_logarithmic_precision_bound (C + 3 * γ) (κ₂ / 2) (by positivity)
  obtain ⟨R₃, hR₃⟩ := exists_nat_ge
    ((2 * N₁ + 8) / (ε : ℝ) + 8 / (1 - ε) + B / ε + 5)
  refine ⟨max R₁ (max R₂ R₃), fun r hr hret s => ?_⟩
  have hr1 : R₁ ≤ r := le_of_max_le_left hr
  have hr2 : R₂ ≤ r := le_of_max_le_left (le_of_max_le_right hr)
  have hr3 : R₃ ≤ r := le_of_max_le_right (le_of_max_le_right hr)
  have hr3R : (2 * N₁ + 8) / (ε : ℝ) + 8 / (1 - ε) + B / ε + 5 ≤ r :=
    hR₃.trans (by exact_mod_cast hr3)
  have hp1 : 0 ≤ (2 * N₁ + 8) / (ε : ℝ) := by positivity
  have hp2 : 0 ≤ 8 / (1 - (ε : ℝ)) := div_nonneg (by norm_num) (by linarith)
  have hp3 : 0 ≤ (B : ℝ) / ε := by positivity
  have hrN : (2 * N₁ + 8 : ℝ) ≤ ε * r := by
    have h : (2 * N₁ + 8) / (ε : ℝ) ≤ r := by linarith
    rw [div_le_iff₀ hεR] at h
    linarith
  have hr8 : 8 ≤ (1 - (ε : ℝ)) * r := by
    have h : 8 / (1 - (ε : ℝ)) ≤ r := by linarith
    rw [div_le_iff₀ (by linarith)] at h
    linarith
  have hrB : (B : ℝ) ≤ ε * r := by
    have h : (B : ℝ) / ε ≤ r := by linarith
    rw [div_le_iff₀ hεR] at h
    linarith
  have hr5R : (5 : ℝ) ≤ r := by linarith
  have hr5 : 5 ≤ r := by exact_mod_cast hr5R
  have hrpos : (0 : ℝ) < r := by linarith
  by_cases hsr : s ≤ r
  · by_contra hnot
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌊(ε : ℝ) * r / 2⌋₊ := ⟨_, rfl⟩
    have hεr0 : 0 ≤ (ε : ℝ) * r / 2 := by positivity
    have hqle : (q : ℝ) ≤ (ε : ℝ) * r / 2 := hq ▸ Nat.floor_le hεr0
    have hqgt : (ε : ℝ) * r / 2 - 1 < q := hq ▸ Nat.sub_one_lt_floor _
    have hN0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg N₁
    have hq2 : 2 ≤ q := by
      have : (1 : ℝ) < q := by linarith
      have : 1 < q := by exact_mod_cast this
      omega
    have hq8 : 2 * q + 8 ≤ r := by
      have : (2 * q + 8 : ℝ) ≤ r := by linarith
      exact_mod_cast this
    have hL0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    rcases hscale r s q hsr hr5 hq2 hq8 hret hnot with h | h
    · have hb := hR₁ r hr1
      have hpos : 0 < κ₁ * r := mul_pos hκ₁0 hrpos
      rw [hκ₁] at hb hpos
      linarith
    · have hN : N₁ ≤ q - 2 := by
        have : (N₁ : ℝ) + 3 < q := by linarith
        have : N₁ + 3 < q := by exact_mod_cast this
        omega
      have hlow := hN₁ (q - 2) hN
      rw [Nat.cast_sub hq2] at hlow
      push_cast at hlow
      have key : γ * ((ε : ℝ) * r / 2 - 3) ≤ γ * ((q : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ0
      have hb := hR₂ r hr2
      have hpos : 0 < κ₂ * r := mul_pos hκ₂0 hrpos
      have hγL : 0 ≤ γ * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hγ0 hL0
      rw [hκ₂] at hb hpos
      nlinarith
  · rw [not_le] at hsr
    unfold MixedHalfAt
    have h1 : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x r s : ℝ) ≤ B := by
      exact_mod_cast hB x r s hsr.le
    have h2 : (0 : ℝ) ≤ (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        (oracleJoin A (pointOracle e)) (euclideanOne ⟪e, x⟫_ℝ) (euclideanOne ⟪e, x⟫_ℝ) r s : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- Theorem 13 of Cholak et al.: the exceptional projection directions
for `dimH(p_e E) < dimH(E)/2` have Hausdorff dimension zero. -/
theorem cholak_theorem13 (E : Set PlanePoint) : Theorem13 E :=
  theorem13_of_theorem4 cholak_theorem4 E

end

end Kolmogorov.PointToSet.Cholak
