/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedPointToSetLower

/-! # Sampling gauged point mass on a precision family
The adjacent-weight bound, not antitonicity of the radii, controls
the first down-crossing. Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

private theorem gaugedPrecision_crossing (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hN : δ ≤ a N) :
    ∃ k : ℕ, N ≤ k ∧ δ ≤ a k ∧ a (k+1) < δ := by
  have hx : ∃ j : ℕ, N ≤ j ∧ a j < δ :=
    ((eventually_ge_atTop N).and (ha.eventually (eventually_lt_nhds hδ))).exists
  have hm := Nat.find_spec hx
  have hlt : N < Nat.find hx := lt_of_le_of_ne hm.1 (by
    intro he
    exact (not_lt_of_ge hN) (he ▸ hm.2))
  let k := Nat.find hx - 1
  have hk : k+1 = Nat.find hx := by dsimp [k]; omega
  have hkN : N ≤ k := by dsimp [k]; omega
  have hab : δ ≤ a k := by
    by_contra! h
    have hh : Nat.find hx ≤ k := Nat.find_min' hx ⟨hkN,h⟩
    omega
  exact ⟨k,hkN,hab,hk ▸ hm.2⟩

private theorem gaugedPrecision_complexity_antitone {X : Type*} [MetricSpace X]
    (P : Presentation X) (A : Set ℕ) (x : X) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    precisionComplexityNat P A x s ≤ precisionComplexityNat P A x r := by
  obtain ⟨i, _, hi⟩ := staticPointDimensions_attained P A x r hr
  exact ENat.toNat_le_toNat (staticPointDimensions_antitone P A x hrs)
    (by rw [hi]; exact ENat.natCast_ne_top _)

/-- Vanishing lower mass along positive radii gives arbitrarily small
sampled mass on every tail of the paper's precision sequence. No
monotonicity of the sequence is required. Lutz–Lutz–Mayordomo,
Theorem 4.1, precision sampling step. -/
theorem gaugedPointZero_precisionFamily_frequently_lt
    {X : Type*} [MetricSpace X] (P : Presentation X) (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (A : Set ℕ) (x : X) (s : PositiveGaugeIndex)
    (h : GaugedPointZero P φ A x s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, gaugedPointMass P φ A x s (α.alpha s k : ℝ) < ε := by
  obtain ⟨M,hM,hnext⟩ := α.next_cost s
  let C := ENNReal.ofReal M
  have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
  have hC' : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmall : 0 < ε / C := ENNReal.div_pos_iff.mpr ⟨hε.ne',hC'⟩
  have hz : liminf (gaugedPointMass P φ A x s) (𝓝[>] (0:ℝ)) < ε/C :=
    h.trans_lt hsmall
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp hnext
  apply frequently_atTop.mpr
  intro L
  let K := max L N
  have hK : 0 < (α.alpha s K : ℝ) := by exact_mod_cast α.alpha_pos s K
  have hδevent : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < (α.alpha s K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hK)] with δ hδ hδK
    exact ⟨hδ,hδK⟩
  obtain ⟨δ,hδmass,hδ,hδK⟩ := (hfreq.and_eventually hδevent).exists
  obtain ⟨k,hk,hδk,hkδ⟩ := gaugedPrecision_crossing
    (fun j => (α.alpha s j : ℝ)) (α.alpha_zero s) K hδ hδK.le
  refine ⟨k,(le_max_left _ _).trans hk,?_⟩
  have hcost := gaugedPrecision_complexity_antitone P A x hδ hδk
  have hw := (φ.gaugeAt s).mono (ENNReal.ofReal_le_ofReal hkδ.le)
  have hm : C * (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s (k+1) : ℝ)) ≤
      C * (φ.gaugeAt s).weight (ENNReal.ofReal δ) := by gcongr
  have hnext' := (hN k ((le_max_right _ _).trans hk)).trans hm
  have hmass : gaugedPointMass P φ A x s (α.alpha s k : ℝ) ≤
      C * gaugedPointMass P φ A x s δ := by
    unfold gaugedPointMass
    calc
      _ ≤ (2 : ℝ≥0∞) ^ precisionComplexityNat P A x δ *
          (C * (φ.gaugeAt s).weight (ENNReal.ofReal δ)) :=
        by gcongr; norm_num
      _ = _ := by ac_rfl
  refine hmass.trans_lt ?_
  have hh := ENNReal.mul_lt_mul_right hC hC' hδmass
  rwa [ENNReal.mul_div_cancel hC hC'] at hh

/-- A paper precision family preserves the zero liminf of gauged
lower point mass. Lutz–Lutz–Mayordomo, Theorem 4.1. -/
theorem gaugedPointZero_precisionFamily
    {X : Type*} [MetricSpace X] (P : Presentation X) (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (A : Set ℕ) (x : X) (s : PositiveGaugeIndex)
    (h : GaugedPointZero P φ A x s) :
    liminf (fun k : ℕ => gaugedPointMass P φ A x s (α.alpha s k : ℝ)) atTop = 0 := by
  apply le_antisymm _ bot_le
  by_contra! hb
  obtain ⟨ε,hε,hεb⟩ := exists_between hb
  have hfreq := gaugedPointZero_precisionFamily_frequently_lt P φ α A x s h hε
  exact (not_le_of_gt hεb) (liminf_le_of_frequently_le' (hfreq.mono fun _ hk => hk.le))

end Kolmogorov.PointToSet
