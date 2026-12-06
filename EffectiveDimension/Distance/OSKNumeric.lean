/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Orponen–Shmerkin 2301.10199, §4.10: the exponent bookkeeping

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, (4.79), (4.86), (4.88), (4.90), (4.92)–(4.94).

`osk_numeric` checks, for large `h`, the five numeric inequalities `hbA`–`hbF` of `osk_contra`
with the concrete constants of the branch counter at scale `δ = 2^{-2h}` (Frostman and regularity
constant `C = 2^{2κh}`, high multiplicity `M = 2^{2σ'h}`), together with the two comparisons of
`2^{-2εh}` with `2^{-2κh}` used in the Theorem 4.21 step. The proof takes logarithms: every
quantity is a product of powers of `2`, so each inequality becomes a linear inequality in
`h log 2` whose leading coefficient is one of the gaps assumed.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- `K ≤ g h log 2` for large `h`. -/
theorem osk_eventually_le (K : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → K ≤ g * ((h : ℝ) * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h₀, hh₀⟩ := exists_nat_ge (K / (g * Real.log 2))
  refine ⟨h₀, fun h hh => ?_⟩
  have h1 : K / (g * Real.log 2) ≤ h := hh₀.trans (by exact_mod_cast hh)
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- **(4.79)–(4.94)**: the numeric inequalities of `osk_contra` for large `h`. -/
theorem osk_numeric {κ σ σ' t ω' α χ η ε : ℝ} (hω' : 0 ≤ ω')
    (hA : t - σ + 2 * (σ - σ') + 2 * κ < α) (hB : 2 * η + 2 * (σ - σ') + 20 * κ < χ)
    (hC : 2 * (σ - σ') + 22 * κ < χ) (hG : 8 * (σ - σ') + 44 * κ < χ)
    (hF : 4 * (σ - σ') + 22 * κ < χ) (hε : κ < ε) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ {C lam D Q Wc Mc M Nb NA Cf G Δ : ℝ} {j₀ : ℕ},
      C = (2 : ℝ) ^ (κ * (2 * h)) → lam = (2 : ℝ) ^ (-(κ * (2 * h))) / 2 →
      D = C * (2 : ℝ) ^ (t * h) → Q = 4 * (2 : ℝ) ^ (σ * h) * (C * (2 : ℝ) ^ (-(t * (2 * h)))) →
      Wc = C * (2 : ℝ) ^ (-(t * h)) → Mc = 4 * (2 : ℝ) ^ (σ * h) →
      M = (2 : ℝ) ^ (σ' * (2 * h)) →
      Nb = (2 * ω' + 2) * (C * (2 : ℝ) ^ (t * (2 * h + 1))) / M →
      NA = (2 * ω' + 2) * (8 + 2 * (2 : ℝ) ^ (t * 5)) * (2 : ℝ) ^ (σ * h) *
        (C * (2 : ℝ) ^ (t * h)) / M →
      Cf = C * 2 → G = lam ^ 2 / (4 * C) * (lam ^ 2 / (4 * C) / (2 * D * Q)) / (6 * Nb) →
      Δ = (2 : ℝ) ^ (-(h : ℝ)) → (j₀ : ℝ) ≤ η * (2 * h) + 1 →
      NA ≤ Δ ^ (-α) ∧
      24 * 2 ^ j₀ * (2 : ℝ) ^ (σ * h) / (G / 2 / Wc) ≤ Δ ^ (-χ) ∧
      Cf * (2 * (Mc * Wc) / G) ≤ Δ ^ (-χ) ∧
      Δ ^ χ * (NA * Mc) ≤ G / 2 / (2 * Mc * Q) * (G / 2 / (2 * NA * Q)) ∧
      4 * NA < Δ ^ (-χ) * (G / 2 / (2 * Mc * Q)) ∧
      (2 : ℝ) ^ (-(ε * (2 * h))) ≤ lam ∧ C * 2 ≤ (2 : ℝ) ^ (ε * (2 * h)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  set cW := Real.log (2 * ω' + 2) with hcW
  set cT := Real.log (8 + 2 * (2 : ℝ) ^ (t * 5)) with hcT
  have hcW0 : 0 ≤ cW := Real.log_nonneg (by linarith)
  have hcT0 : 0 ≤ cT := Real.log_nonneg (by have : (0 : ℝ) < 2 ^ (t * 5) := by positivity
                                            linarith)
  set K := 2000 + 20 * cW + 20 * cT + 20 * |t| with hK
  obtain ⟨hA₀, hhA⟩ := osk_eventually_le K (sub_pos.2 hA)
  obtain ⟨hB₀, hhB⟩ := osk_eventually_le K (sub_pos.2 hB)
  obtain ⟨hC₀, hhC⟩ := osk_eventually_le K (sub_pos.2 hC)
  obtain ⟨hG₀, hhG⟩ := osk_eventually_le K (sub_pos.2 hG)
  obtain ⟨hF₀, hhF⟩ := osk_eventually_le K (sub_pos.2 hF)
  obtain ⟨hE₀, hhE⟩ := osk_eventually_le K (sub_pos.2 hε)
  refine ⟨max (max (max hA₀ hB₀) (max hC₀ hG₀)) (max hF₀ hE₀), fun h hh => ?_⟩
  simp only [max_le_iff] at hh
  have gA := hhA h hh.1.1.1
  have gB := hhB h hh.1.1.2
  have gC := hhC h hh.1.2.1
  have gG := hhG h hh.1.2.2
  have gF := hhF h hh.2.1
  have gE := hhE h hh.2.2
  intro C lam D Q Wc Mc M Nb NA Cf G Δ j₀ eC elam eD eQ eWc eMc eM eNb eNA eCf eG eΔ hj₀
  have hj : (j₀ : ℝ) * Real.log 2 ≤ (η * (2 * h) + 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hj₀ hl.le
  have ht : |t * Real.log 2| ≤ |t| := by
    rw [abs_mul, abs_of_pos hl]; exact mul_le_of_le_one_right (abs_nonneg _) hl1
  rw [abs_le] at ht
  have l4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have l6 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
  have l24 : Real.log 24 ≤ 23 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24)]
  have l4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have l6' : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have l24' : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have htt : 0 ≤ |t| := abs_nonneg t
  subst eC elam eD eQ eWc eMc eM eNb eNA eCf eG eΔ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    | rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  all_goals
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow]
    push_cast
  all_goals linarith

end

end Kolmogorov.PointToSet
