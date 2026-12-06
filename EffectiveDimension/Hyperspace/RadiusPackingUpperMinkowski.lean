/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.RadiusPackingUpperBound

/-!
# Specified-radius packing dimension is at most the upper Minkowski dimension

Lutz, Lutz and Mayordomo (2023), Theorem 5.2, repaired proof, equation (4.10). If `Ψ` has a
precision family and `Ψ_t(2r) = O(Ψ_s(r))` for `s < t`, then for every subset `Z` of a metric
space the specified-radius packing premeasure of `Z` at every index above the upper
`Ψ`-Minkowski dimension vanishes, and so
`dim_P^{Ψ,SR} Z ≤ dim_M^Ψ Z`.
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal NNReal

variable {Y : Type*} [MetricSpace Y]

/-- Above the upper gauged Minkowski dimension the specified-radius packing premeasure
vanishes. Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention),
equations (4.5)–(4.9). -/
theorem radiusPackingPremeasure_eq_zero_of_upperMinkowski_lt (Ψ : GaugeFamily)
    (hprec : HasPrecisionFamily Ψ) (hcross : GaugeCrossScale Ψ) (Z : Set Y)
    (t : PositiveGaugeIndex)
    (ht : gaugedUpperMinkowskiDimension Ψ Z < ENNReal.ofReal t.1) :
    radiusPackingPremeasure (Ψ.gaugeAt t) Z = 0 := by
  obtain ⟨α⟩ := hprec
  obtain ⟨u, hut, hu0⟩ := exists_limsup_zero_of_gaugedUpperMinkowskiDimension_lt Ψ Z ht
  have hut' : u.1 < t.1 := (ENNReal.ofReal_lt_ofReal_iff t.2).mp hut
  have hgap : 0 < t.1 - u.1 := by linarith
  let v : PositiveGaugeIndex := ⟨u.1 + (t.1 - u.1) / 3, by have := u.2; positivity⟩
  let w : PositiveGaugeIndex := ⟨u.1 + 2 * (t.1 - u.1) / 3, by have := u.2; positivity⟩
  have huv : u.1 < v.1 := by change u.1 < u.1 + (t.1 - u.1) / 3; linarith
  have hvw : v.1 < w.1 := by
    change u.1 + (t.1 - u.1) / 3 < u.1 + 2 * (t.1 - u.1) / 3; linarith
  have hwt : w.1 < t.1 := by change u.1 + 2 * (t.1 - u.1) / 3 < t.1; linarith
  -- the precision radii of the index `v`
  let a : ℕ → ℝ := fun k => (α.alpha v k : ℝ)
  have ha0 : ∀ k, 0 < a k := fun k => by
    change (0 : ℝ) < (α.alpha v k : ℝ)
    exact_mod_cast α.alpha_pos v k
  have hat : Tendsto a atTop (𝓝 0) := α.alpha_zero v
  have hat' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hat, Eventually.of_forall ha0⟩
  have hb : Tendsto (fun k : ℕ => a (k + 1) / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using (hat.comp (tendsto_add_atTop_nat 1)).div_const 2
    · have := ha0 (k + 1)
      show 0 < a (k + 1) / 2
      positivity
  -- the four eventual estimates
  have hlt1 : limsup (fun r : ℝ =>
      openBallCoveringNumber Z r * (Ψ.gaugeAt u).weight (ENNReal.ofReal r))
      (𝓝[>] (0 : ℝ)) < 1 := by
    rw [hu0]; exact zero_lt_one
  have hE1 : ∀ᶠ r : ℝ in 𝓝[>] 0,
      openBallCoveringNumber Z r * (Ψ.gaugeAt u).weight (ENNReal.ofReal r) ≤ 1 :=
    (eventually_lt_of_limsup_lt hlt1).mono fun _ h => h.le
  obtain ⟨M₂, hM₂, hE2⟩ := hcross u v huv
  obtain ⟨M₁, hM₁, hE3⟩ := hcross w t hwt
  obtain ⟨M, hMpos, hE4⟩ := α.next_cost v
  have hE1' := hb.eventually hE1
  have hE2' := hb.eventually hE2
  have hE3' := hat'.eventually hE3
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp
    (hE1'.and (hE2'.and (hE3'.and hE4)))
  -- positivity of the weights
  have hwpos : ∀ (s : PositiveGaugeIndex) (r : ℝ), 0 < r →
      (Ψ.gaugeAt s).weight (ENNReal.ofReal r) ≠ 0 ∧
        (Ψ.gaugeAt s).weight (ENNReal.ofReal r) ≠ ⊤ := fun s r hr =>
    ⟨((Ψ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_lt_top).1.ne',
      ((Ψ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_lt_top).2.ne⟩
  -- the shell ratios
  let ratio : ℕ → ℝ≥0∞ := fun k =>
    (Ψ.gaugeAt w).weight (ENNReal.ofReal (a k)) *
      ((Ψ.gaugeAt v).weight (ENNReal.ofReal (a k)))⁻¹
  have hratio : ∀ k, ratio k = ENNReal.ofReal
      (((Ψ.gaugeAt w).weight (ENNReal.ofReal (a k))).toReal /
        ((Ψ.gaugeAt v).weight (ENNReal.ofReal (a k))).toReal) := fun k =>
    mul_inv_eq_ofReal_toReal_div (hwpos w _ (ha0 k)).2 (hwpos v _ (ha0 k)).2
      (hwpos v _ (ha0 k)).1
  have hratio_fin : ∑' k, ratio k ≠ ⊤ := by
    have hsum := α.cross_summable v w hvw
    have hnonneg : ∀ k, 0 ≤ ((Ψ.gaugeAt w).weight (ENNReal.ofReal (a k))).toReal /
        ((Ψ.gaugeAt v).weight (ENNReal.ofReal (a k))).toReal := fun k =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [tsum_congr hratio, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
    exact ENNReal.ofReal_ne_top
  let C0 : ℝ≥0∞ := (M₁ : ℝ≥0∞) * (ENNReal.ofReal M * (M₂ : ℝ≥0∞))
  have hC0 : C0 ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.coe_ne_top)
  -- the cost of one shell
  have hshell : ∀ k, K0 ≤ k →
      openBallCoveringNumber Z (a (k + 1) / 2) *
          (Ψ.gaugeAt t).weight (ENNReal.ofReal (2 * a k)) ≤ C0 * ratio k := by
    intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hK0 k hk
    have h2' : (Ψ.gaugeAt v).weight (ENNReal.ofReal (a (k + 1))) ≤
        (M₂ : ℝ≥0∞) * (Ψ.gaugeAt u).weight (ENNReal.ofReal (a (k + 1) / 2)) := by
      have := h2
      rwa [show 2 * (a (k + 1) / 2) = a (k + 1) by ring] at this
    exact shell_cost_le (hwpos v _ (ha0 k)).1 (hwpos v _ (ha0 k)).2 h1 h2' h4 h3
  have htail := ENNReal.tendsto_sum_nat_add ratio hratio_fin
  have hC := ENNReal.Tendsto.const_mul htail (Or.inr hC0)
  rw [mul_zero] at hC
  have hle : ∀ N : ℕ, K0 ≤ N →
      radiusPackingPremeasure (Ψ.gaugeAt t) Z ≤ C0 * ∑' k, ratio (k + N) := by
    intro N hN
    refine (radiusPackingPremeasure_le_content _ Z (ha0 N)).trans ?_
    refine iSup₂_le fun F hF => ?_
    refine (radiusPacking_tsum_le_shellSum (Ψ.gaugeAt t) a hat N hF (fun k => C0 * ratio k)
      (fun k hk => hshell k (hN.trans hk))).trans (le_of_eq ?_)
    exact ENNReal.tsum_mul_left
  exact le_antisymm (ge_of_tendsto hC (eventually_atTop.mpr ⟨K0, hle⟩)) bot_le

/-- Lutz–Lutz–Mayordomo (2023), Theorem 5.2, repaired proof, equation (4.10): for a gauge family
with a precision family and the cross-parameter scale condition, the specified-radius packing
dimension of any subset of a metric space is at most its upper gauged Minkowski dimension. -/
theorem radiusPackingDimension_le_gaugedUpperMinkowskiDimension (Ψ : GaugeFamily)
    (hprec : HasPrecisionFamily Ψ) (hcross : GaugeCrossScale Ψ) (Z : Set Y) :
    radiusPackingDimension Ψ Z ≤ gaugedUpperMinkowskiDimension Ψ Z := by
  refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
  by_cases hxt : x = ⊤
  · simp [hxt]
  have hxpos : 0 < x.toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hx)) hxt
  let t : PositiveGaugeIndex := ⟨x.toReal, hxpos⟩
  have hxt' : ENNReal.ofReal t.1 = x := ENNReal.ofReal_toReal hxt
  have ht : gaugedUpperMinkowskiDimension Ψ Z < ENNReal.ofReal t.1 := by rwa [hxt']
  have h0 := radiusPackingPremeasure_eq_zero_of_upperMinkowski_lt Ψ hprec hcross Z t ht
  calc radiusPackingDimension Ψ Z ≤ ENNReal.ofReal t.1 :=
        radiusPackingDimension_le_of_outerMeasure_eq_zero Ψ
          (radiusPackingOuterMeasure_eq_zero_of_premeasure _ h0)
    _ = x := hxt'

end Kolmogorov.PointToSet
