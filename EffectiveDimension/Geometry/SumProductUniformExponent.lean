/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.SumProductExpansion

/-!
# A common exponent and summand count in sum–product expansion

O'Regan–Shmerkin–Wang, Theorem 1.1 (arXiv:2511.21656).
Padding products by a uniformly nonzero support point and padding signed
sums by identical summands gives the single-parameter conclusion.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

private theorem repeatedFactor_mem {K : Set ℝ} {a : ℝ} (ha : a ∈ K) (n : ℕ) :
    a ^ n ∈ K ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Set.mul_mem_mul ih ha

private theorem paddedSignedSum {K : Set ℝ} {a : ℝ} (ha : a ∈ K) (M P q : ℕ)
    (hM : M ≤ q + P) :
    a ^ q • (M • K ^ P - M • K ^ P) ⊆
      (q + P) • K ^ (q + P) - (q + P) • K ^ (q + P) := by
  rw [← image_smul]
  rintro _ ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
  have hb := repeatedFactor_mem ha q
  have hs' := mem_nsmul_of_mul_mem hb M hs
  have ht' := mem_nsmul_of_mul_mem hb M ht
  rw [← pow_add] at hs' ht'
  have hw : ((q + P - M) • a ^ (q + P)) ∈ (q + P - M) • K ^ (q + P) :=
    Set.nsmul_mem_nsmul (repeatedFactor_mem ha (q + P))
  have hN : (q + P) • K ^ (q + P) =
      M • K ^ (q + P) + (q + P - M) • K ^ (q + P) := by
    rw [← add_nsmul, Nat.add_sub_cancel' hM]
  refine ⟨a ^ q * s + (q + P - M) • a ^ (q + P), ?_,
    a ^ q * t + (q + P - M) • a ^ (q + P), ?_, ?_⟩
  · rw [hN]
    exact Set.add_mem_add hs' hw
  · rw [hN]
    exact Set.add_mem_add ht' hw
  · simp only [smul_eq_mul]
    ring

/-- **O'Regan–Shmerkin–Wang, Theorem 1.1.** For every positive `κ` and `C`
there is one positive integer `N` and a positive lower bound `c`, both
depending only on these constants, such that
`|N·K^N − N·K^N| ≥ c` for every probability measure supported on a compact
`K ⊆ [-C, C]` satisfying the ball bound with exponent `κ` and constant `C`. -/
theorem sumProduct_expansion_single_parameter {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    ∃ (N : ℕ) (c : ℝ), 0 < N ∧ 0 < c ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : Set ℝ),
        IsCompact K → K ⊆ Icc (-C) C → μ Kᶜ = 0 →
        (∀ x ∈ K, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ κ)) →
        ENNReal.ofReal c ≤ volume (N • K ^ N - N • K ^ N) := by
  obtain ⟨M, P, c, hc, hExp⟩ := sumProduct_expansion hκ hC
  let d : ℝ := (2 * C)⁻¹ ^ κ⁻¹ / 4
  have hd : 0 < d := div_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num)
  let q : ℕ := M + 1
  refine ⟨q + P, d ^ q * c, by dsimp [q]; omega, mul_pos (pow_pos hd _) hc, ?_⟩
  intro μ _ K hK hKC hμK hb
  obtain ⟨hne, hdiam⟩ := nonempty_and_diam_ge_of_ball_bound hK hμK hC hκ hb
  have ha : ∃ a ∈ K, d ≤ |a| := by
    by_contra h
    push Not at h
    have hsup : sSup K ≤ d := csSup_le hne fun x hx => (abs_lt.mp (h x hx)).2.le
    have hinf : -d ≤ sInf K := le_csInf hne fun x hx => (abs_lt.mp (h x hx)).1.le
    have hD : 4 * d ≤ sSup K - sInf K := by
      dsimp [d]
      linarith
    linarith
  obtain ⟨a, haK, hda⟩ := ha
  have hM : M ≤ q + P := by dsimp [q]; omega
  have hsub := paddedSignedSum haK M P q hM
  have hscale : d ^ q ≤ |a ^ q| := by
    rw [abs_pow]
    exact pow_le_pow_left₀ hd.le hda q
  calc
    ENNReal.ofReal (d ^ q * c) = ENNReal.ofReal (d ^ q) * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal |a ^ q| * volume (M • K ^ P - M • K ^ P) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hscale) (hExp μ K hK hKC hμK hb)
    _ = volume (a ^ q • (M • K ^ P - M • K ^ P)) := by
      rw [Measure.addHaar_smul, Module.finrank_self, pow_one]
    _ ≤ volume ((q + P) • K ^ (q + P) - (q + P) • K ^ (q + P)) :=
      measure_mono hsub

end Kolmogorov.PointToSet
