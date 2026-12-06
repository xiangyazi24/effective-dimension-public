/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedTreePacking
import EffectiveDimension.Gauge.GaugedPointToSetLower

/-! # Actual-diameter bins for gauged packing
The doubled-radius correction to Lutz–Lutz–Mayordomo (2023), Theorem 4.2(ii).
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- Consecutive precision samples bracket half the ball diameter,
without assuming that the sequence of precisions is monotone.
Lutz–Lutz–Mayordomo (2023), Theorem 4.2(ii), diameter correction. -/
theorem gaugedPackingBin_exists (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (N : ℕ) {d : ℝ} (hd : 0 < d) (hN : d ≤ 2 * a N) :
    ∃ k : ℕ, N ≤ k ∧ 2 * a (k+1) < d ∧ d ≤ 2 * a k := by
  have hhalf : 0 < d / 2 := by positivity
  have hex : ∃ j : ℕ, N ≤ j ∧ a j < d / 2 :=
    ((eventually_ge_atTop N).and (ha.eventually (eventually_lt_nhds hhalf))).exists
  have hj := Nat.find_spec hex
  have hlt : N < Nat.find hex := lt_of_le_of_ne hj.1 (by
    intro he
    have h := hj.2
    rw [← he] at h
    linarith)
  let k := Nat.find hex - 1
  have hk : k + 1 = Nat.find hex := by dsimp [k]; omega
  have hkN : N ≤ k := by dsimp [k]; omega
  refine ⟨k, hkN, ?_, ?_⟩
  · rw [hk]
    linarith [hj.2]
  · by_contra! h
    have hh : Nat.find hex ≤ k := Nat.find_min' hex ⟨hkN, by linarith⟩
    omega

/-- An approximation within half a ball's actual diameter is inside
the ball. The cutoff uses actual diameter, not nominal radius.
Lutz–Lutz–Mayordomo (2023), Theorem 4.2(ii), diameter correction. -/
theorem mem_packingBall_of_dist_lt_half_ediam {x y : X} {R r : ℝ}
    (hR : 0 < R)
    (h : ENNReal.ofReal (2*r) ≤ ediam (ball x R)) (hy : dist y x < r) :
    y ∈ ball x R := by
  have hdiam : ediam (ball x R) ≤ ENNReal.ofReal (2*R) := by
    rw [← Metric.eball_ofReal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [ENNReal.ofReal_ofNat] using
      (Metric.ediam_eball_le (x := x) (r := ENNReal.ofReal R))
  have hrad := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*R)).mp
    (h.trans hdiam)
  exact Metric.mem_ball.mpr (hy.trans_le (by linarith))

/-- Within one diameter bin, disjoint packing balls have distinct
approximant names; Kraft bounds their total actual-diameter cost.
Lutz–Lutz–Mayordomo (2023), Theorem 4.2(ii), diameter correction. -/
theorem gaugedPackingBin_tsum_le
    (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s t : PositiveGaugeIndex) (r R : ℝ) (hr : 0 < r)
    (F : Set (X × ℝ))
    (hdisj : F.Pairwise (fun p q => Disjoint (ball p.1 p.2) (ball q.1 q.2)))
    (hbin : ∀ p ∈ F, 0 < p.2 ∧
      ENNReal.ofReal (2*r) ≤ ediam (ball p.1 p.2) ∧
      ediam (ball p.1 p.2) ≤ ENNReal.ofReal (2*R) ∧
      gaugedPointMass P φ A p.1 s r ≤ 1) :
    (∑' p : F, (φ.gaugeAt t).weight (ediam (ball p.1.1 p.1.2))) ≤
      (φ.gaugeAt t).weight (ENNReal.ofReal (2*R)) /
        (φ.gaugeAt s).weight (ENNReal.ofReal r) := by
  classical
  let a := (φ.gaugeAt s).weight (ENNReal.ofReal r)
  let b := (φ.gaugeAt t).weight (ENNReal.ofReal (2*R))
  obtain ⟨ha, hat⟩ := (φ.gaugeAt s).pos_finite (ENNReal.ofReal r)
    (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_lt_top
  have hex (p : F) : ∃ i : ℕ, dist (P.ι i) p.1.1 < r ∧
      (2 : ℝ≥0∞) ^ oracleNatComplexity A i * a ≤ 1 := by
    obtain ⟨i, hi, heq⟩ := staticPointDimensions_attained P A p.1.1 r hr
    have hK : precisionComplexityNat P A p.1.1 r = oracleNatComplexity A i := by
      unfold precisionComplexityNat
      rw [heq, ENat.toNat_natCast]
    have hm := (hbin p.1 p.2).2.2.2
    unfold gaugedPointMass at hm
    rw [hK] at hm
    exact ⟨i, hi, hm⟩
  choose f hf using hex
  have hmem (p : F) : P.ι (f p) ∈ ball p.1.1 p.1.2 :=
    mem_packingBall_of_dist_lt_half_ediam (hbin p.1 p.2).1 (hbin p.1 p.2).2.1 (hf p).1
  have hfinj : Function.Injective f := by
    intro p q he
    by_contra hne
    have hd := hdisj p.2 q.2 (fun e => hne (Subtype.ext e))
    exact Set.disjoint_left.mp hd (hmem p) (he ▸ hmem q)
  have hterm (p : F) : (φ.gaugeAt t).weight (ediam (ball p.1.1 p.1.2)) ≤
      (b/a) * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (f p) := by
    have hA : a ≤ (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (f p) := by
      rw [← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le, mul_comm]
      exact (hf p).2
    calc
      _ ≤ b := (φ.gaugeAt t).mono (hbin p.1 p.2).2.2.1
      _ = (b/a)*a := (ENNReal.div_mul_cancel ha.ne' hat.ne).symm
      _ ≤ _ := mul_le_mul' le_rfl hA
  calc
    _ ≤ ∑' p : F, (b/a)*(2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (f p) :=
      ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' i : ℕ, (b/a)*(2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i :=
      ENNReal.summable.tsum_le_tsum_of_inj f hfinj (by simp) (fun _ => le_rfl) ENNReal.summable
    _ = (b/a) * (∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i) := ENNReal.tsum_mul_left
    _ ≤ (b/a)*1 := mul_le_mul' le_rfl (oracle_kraft A)
    _ = _ := mul_one _

/-- The adjacent-cost inequality permits paying a finer denominator
with the coarser sampled denominator up to its uniform multiplier.
Lutz–Lutz–Mayordomo (2023), Theorem 4.2(ii), diameter correction. -/
theorem gaugedPackingBin_ratio_le {a a' b M : ℝ≥0∞}
    (ha : a ≠ 0) (hat : a ≠ ⊤) (ha' : a' ≠ 0) (ha't : a' ≠ ⊤)
    (h : a ≤ M * a') : b / a' ≤ M * (b / a) := by
  apply (ENNReal.div_le_iff_le_mul (Or.inl ha') (Or.inl ha't)).mpr
  calc
    b = (b / a) * a := (ENNReal.div_mul_cancel ha hat).symm
    _ ≤ (b / a) * (M * a') := mul_le_mul' le_rfl h
    _ = (M * (b / a)) * a' := by ac_rfl

end Kolmogorov.PointToSet
