/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.ExponentialGauge
import EffectiveDimension.Gauge.GaugedPointToSetLower
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Euclidean.PointChainRule

/-! # Exponential point dimension from binary vertex names
Lutz–Lutz–Mayordomo, Theorem 4.1, actual-diameter counterexample. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem exponentialPoint_name_cost (A : Set ℕ)
    (name : BitString → ℕ) (hname : Computable name) :
    ∃ C : ℝ, ∀ w : BitString,
      (oracleNatComplexity A (name w) : ℝ) ≤
        (w.length : ℝ) + 2 * Real.logb 2 ((w.length : ℝ)+1) + C := by
  obtain ⟨c,hc⟩ := oracleComplexity_le_length_add_log A
  obtain ⟨d,hd⟩ := oracle_output_map_le A (fun w => natBits (name w))
    (natBits_computable.comp hname)
  refine ⟨c+(d:ℝ),?_⟩
  intro w
  have hm : (oracleNatComplexity A (name w) : ℝ) ≤
      (oracleComplexity A w : ℝ) + (d : ℝ) := by
    exact_mod_cast hd w []
  linarith only [hm,hc w]

private theorem exponentialPoint_log_error (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 2 * Real.logb 2 ((k:ℝ)+1) + C ≤ ε * (k:ℝ) := by
  have ht₁ : Tendsto (fun k : ℕ => Real.logb 2 ((k:ℝ)+1)/(k:ℝ)) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_logb_div_mul_add_atTop
      (b := 2) 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,pow_one,one_mul,add_neg_cancel_right] using H
  have hn : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ =>
      2 * (Real.logb 2 ((k:ℝ)+1)/(k:ℝ)) + C * (k:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (ht₁.const_mul 2).add ((tendsto_inv_atTop_zero.comp hn).const_mul C)
  filter_upwards [ht.eventually_lt_const he, eventually_ge_atTop (1:ℕ)] with k hk hk1
  have hkp : (0:ℝ) < k := by exact_mod_cast hk1
  apply le_of_lt
  apply (div_lt_iff₀ hkp).mp
  convert hk using 1
  ring

/-- Binary prefix words of length (k) naming ideal points at distance
(1/(k+1)) force lower exponential-gauged point dimension at most one,
uniformly in the oracle. Lutz–Lutz–Mayordomo, Theorem 4.1, counterexample. -/
theorem gaugedPointDimension_exponential_le_one_of_prefix
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ)
    (x : X) (name : BitString → ℕ) (hname : Computable name)
    (w : ℕ → BitString) (hlen : ∀ k, (w k).length = k)
    (hd : ∀ k, dist (P.ι (name (w k))) x = 1 / ((k:ℝ)+1)) :
    gaugedPointDimension P exponentialGauge A x ≤ 1 := by
  obtain ⟨C,hC⟩ := exponentialPoint_name_cost A name hname
  apply le_of_not_gt
  intro hs
  obtain ⟨s,hs₀,hs₁,hsg⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs
  have h1s : 1 < s := by
    by_contra! hh
    exact (not_le_of_gt hs₁) (by simpa using ENNReal.ofReal_le_ofReal hh)
  let S : PositiveGaugeIndex := ⟨s, by linarith⟩
  let δ (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun k => by show 0 < δ k; dsimp [δ]; positivity)⟩
  have hzero : GaugedPointZero P exponentialGauge A x S := by
    refine gaugedPointZero_of_tendsto P exponentialGauge A x S δ hδ ?_
    let ε : ℝ := (s-1)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hdecay : Tendsto (fun k : ℕ => ENNReal.ofReal ((2:ℝ)^(-ε*((k:ℝ)+1))))
        atTop (𝓝 0) := by
      have hn : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      have hv : Tendsto (fun k : ℕ => -ε*((k:ℝ)+1)) atTop atBot := by
        simpa only [Function.comp_def, neg_mul] using (tendsto_neg_atTop_atBot.comp (hn.const_mul_atTop hε))
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_rpow_atBot_of_base_gt_one (2:ℝ) (by norm_num)).comp hv)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    · exact Eventually.of_forall (fun _ => bot_le)
    · obtain ⟨N,hN⟩ := eventually_atTop.mp (exponentialPoint_log_error C hε)
      filter_upwards [eventually_ge_atTop N] with k hk
      have hdk : 0 < δ k := by dsimp [δ]; positivity
      have hcen : dist (P.ι (name (w (k+1)))) x < δ k := by
        rw [hd]
        dsimp [δ]
        push_cast
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hK : (precisionComplexityNat P A x (δ k) : ℝ) ≤
          (k:ℝ)+1 + 2 * Real.logb 2 ((k:ℝ)+2) + C := by
        have h' : (precisionComplexityNat P A x (δ k) : ℝ) ≤
            (oracleNatComplexity A (name (w (k+1))) : ℝ) := by
          exact_mod_cast gaugedPrecisionComplexity_le_center P A x (δ k) _ hcen
        apply h'.trans
        simpa only [hlen, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hC (w (k+1))
      have hExp : (precisionComplexityNat P A x (δ k) : ℝ) - s / δ k ≤ -ε*((k:ℝ)+1) := by
        have hh : 2 * Real.logb 2 ((k:ℝ)+2) + C ≤ ε*((k:ℝ)+1) := by
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
            hN (k+1) (hk.trans (Nat.le_succ k))
        have hq : s / δ k = s*((k:ℝ)+1) := by dsimp [δ]; simp
        rw [hq]
        dsimp [ε] at *
        nlinarith only [hK,hh]
      unfold gaugedPointMass
      rw [exponentialGauge_weight_ofReal S hdk, ← (show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num), ← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by simpa only [S, neg_div, ← sub_eq_add_neg] using hExp))
  exact (not_le_of_gt hsg) (gaugedPointDimension_le_of_zero P exponentialGauge A x S hzero)

/-- Binary prefix vertex names make the exponential mass tend to zero
at every sufficiently small positive radius whenever (s>1).
Lutz–Lutz–Mayordomo, Theorem 4.2(ii), actual-diameter counterexample. -/
theorem exponentialPointMass_tendsto_zero_of_prefix
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ)
    (x : X) (name : BitString → ℕ) (hname : Computable name)
    (w : ℕ → BitString) (hlen : ∀ k, (w k).length = k)
    (hd : ∀ k, dist (P.ι (name (w k))) x = 1 / ((k:ℝ)+1))
    (s : PositiveGaugeIndex) (hs : 1 < s.1) :
    Tendsto (gaugedPointMass P exponentialGauge A x s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC⟩ := exponentialPoint_name_cost A name hname
  let ε := (s.1-1)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (exponentialPoint_log_error C hε)
  have hInv : Tendsto (fun δ : ℝ => δ⁻¹) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have huv : Tendsto (fun δ : ℝ => -ε * δ⁻¹) (𝓝[>] (0:ℝ)) atBot := by
    simpa only [Function.comp_def, neg_mul] using
      (tendsto_neg_atTop_atBot.comp (hInv.const_mul_atTop hε))
  have hdecay : Tendsto (fun δ : ℝ => ENNReal.ofReal ((2:ℝ)^(-ε*δ⁻¹)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_rpow_atBot_of_base_gt_one (2:ℝ) (by norm_num)).comp huv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
  · exact Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [self_mem_nhdsWithin, hInv.eventually_ge_atTop (N:ℝ)] with δ hδ hδN
    have hp : 0 < δ := hδ
    let k := ⌊δ⁻¹⌋₊
    have hk : (k:ℝ) ≤ δ⁻¹ := Nat.floor_le (inv_nonneg.mpr hp.le)
    have hk' : δ⁻¹ < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hkN : N ≤ k := Nat.le_floor hδN
    have hcen : dist (P.ι (name (w k))) x < δ := by
      rw [hd]
      apply (div_lt_iff₀ (by positivity)).2
      have H := mul_lt_mul_of_pos_right hk' hp
      rwa [inv_mul_cancel₀ hp.ne', mul_comm] at H
    have hcost : (precisionComplexityNat P A x δ : ℝ) ≤
        (oracleNatComplexity A (name (w k)) : ℝ) := by
      exact_mod_cast gaugedPrecisionComplexity_le_center P A x δ _ hcen
    have hname' := hC (w k)
    rw [hlen] at hname'
    have hK : (precisionComplexityNat P A x δ : ℝ) ≤ (1+ε)*δ⁻¹ := by
      have H := mul_le_mul_of_nonneg_left hk (show 0 ≤ 1+ε by positivity)
      linarith only [hcost,hname',hN k hkN,H]
    have hexp : (precisionComplexityNat P A x δ : ℝ) - s.1/δ ≤ -ε*δ⁻¹ := by
      rw [div_eq_mul_inv]
      have H : s.1 = 1+2*ε := by dsimp [ε]; ring
      rw [H]
      linarith only [hK]
    unfold gaugedPointMass
    rw [exponentialGauge_weight_ofReal s hp,
      ← (show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num),
      ← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa only [neg_div, ← sub_eq_add_neg] using hexp))

end Kolmogorov.PointToSet
