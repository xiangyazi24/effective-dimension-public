/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.AlgorithmicRandomness.LowerSemicomputableFun
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.Entropy.PairDistributions
import KolmogorovMathlib.Oracle.Basic
import KolmogorovMathlib.Solomonoff.KL
import KolmogorovMathlib.StoppingComplexity.CeilLog
import Mathlib.Tactic

/-!
# Entropy control of discarded Frostman mass

In a fixed-oracle approach to Fiedler–Stull, arXiv:2309.11701, Lemma 39,
two nearly optimal probability vectors have a small entropy gain at their
midpoint. That gain bounds the mass of coordinates whose probabilities
are underestimated by more than a factor of two.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Kolmogorov.ComputableReals Finset
open scoped BigOperators Computability

private noncomputable def entropyMidpointGain (p q : ℝ) : ℝ :=
  negMulLog2 ((p + q) / 2) - (negMulLog2 p + negMulLog2 q) / 2

private theorem mul_log_half_ratio (a : ℝ) :
    a * Real.log (a / (1 / 2)) = a * Real.log 2 - Real.log 2 * negMulLog2 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul, negMulLog2_zero, mul_zero, sub_zero]
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [Real.log_div ha (by norm_num), hlog, negMulLog2_eq, Real.logb]
  have hlog₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp [hlog₂]
  ring

private theorem entropyMidpointGain_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p + q) :
    (p - q) ^ 2 / (4 * (p + q)) ≤ Real.log 2 * entropyMidpointGain p q := by
  let S := p + q
  let b := p / S
  have hS : 0 < S := hs
  have hb₀ : 0 ≤ b := div_nonneg hp hS.le
  have hb₁ : b ≤ 1 := (div_le_one hS).mpr (by dsimp only [S]; linarith)
  have hbq : 1 - b = q / S := by
    dsimp only [b]
    field_simp [hS.ne']
    dsimp only [S]
    ring
  have hparts : S * (negMulLog2 b + negMulLog2 (1 - b)) =
      negMulLog2 p + negMulLog2 q + S * Real.logb 2 S := by
    rw [hbq, mul_add]
    change S * negMulLog2 (p / S) + S * negMulLog2 (q / S) = _
    rw [mul_negMulLog2_div hS, mul_negMulLog2_div hS]
    dsimp only [S]
    ring
  have hmid : negMulLog2 (S / 2) = (S / 2) * (1 - Real.logb 2 S) := by
    rw [negMulLog2_eq, Real.logb_div hS.ne' (by norm_num),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hgain : entropyMidpointGain p q =
      (S / 2) * (1 - (negMulLog2 b + negMulLog2 (1 - b))) := by
    change negMulLog2 (S / 2) - (negMulLog2 p + negMulLog2 q) / 2 = _
    rw [hmid]
    linear_combination hparts / 2
  have hbern := two_mul_sq_sub_le_bernoulliKL hb₀ hb₁
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hbin : 2 * (b - 1 / 2) ^ 2 ≤ Real.log 2 *
      (1 - (negMulLog2 b + negMulLog2 (1 - b))) := by
    calc
      _ ≤ (1 - b) * Real.log ((1 - b) / (1 / 2)) + b * Real.log (b / (1 / 2)) := by
        simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hbern
      _ = _ := by rw [mul_log_half_ratio, mul_log_half_ratio]; ring
  have hdiff : b - 1 / 2 = (p - q) / (2 * S) := by
    dsimp only [b]
    field_simp [hS.ne']
    dsimp only [S]
    ring
  calc
    (p - q) ^ 2 / (4 * (p + q)) = (S / 2) * (2 * (b - 1 / 2) ^ 2) := by
      rw [hdiff]
      change (p - q) ^ 2 / (4 * S) = _
      field_simp [hS.ne']
      ring
    _ ≤ (S / 2) * (Real.log 2 * (1 - (negMulLog2 b + negMulLog2 (1 - b)))) :=
      mul_le_mul_of_nonneg_left hbin (by positivity)
    _ = _ := by rw [hgain]; ring

private theorem entropyMidpointGain_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ entropyMidpointGain p q := by
  rcases eq_or_lt_of_le (add_nonneg hp hq) with h | hs
  · have hp₀ : p = 0 := by linarith
    have hq₀ : q = 0 := by linarith
    simp only [hp₀, hq₀, entropyMidpointGain, add_zero, zero_div, negMulLog2_zero, sub_zero, le_refl]
  · exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (p - q) ^ 2 / (4 * (p + q))).trans
      (entropyMidpointGain_lower hp hq hs)) (Real.log_pos (by norm_num : (1 : ℝ) < 2))

private theorem mul_entropyMidpointGain_of_underestimated {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hbad : 2 * q < p) : p ≤ 24 * Real.log 2 * entropyMidpointGain p q := by
  have hs : 0 < p + q := by linarith
  have hdiff : p / 2 ≤ p - q := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ p / 2 by positivity) hdiff 2
  have hmul : p * (p + q) ≤ p * (3 * p / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hp
  have haux : p * (p + q) ≤ 6 * (p - q) ^ 2 := by nlinarith only [hsq, hmul]
  have hscaled : p ≤ 24 * ((p - q) ^ 2 / (4 * (p + q))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 4 * (p + q))]
    linarith only [haux]
  exact hscaled.trans ((mul_le_mul_of_nonneg_left (entropyMidpointGain_lower hp hq hs)
    (by norm_num : (0 : ℝ) ≤ 24)).trans_eq (by ring))

/-- The mass given by `p` to the coordinates where `q` underestimates it by
more than a factor of two is bounded by the entropy gain at the midpoint. -/
theorem sum_underestimated_le_entropyMidpointGain {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    ∑ a ∈ Finset.univ.filter (fun a => 2 * q a < p a), p a ≤
      24 * Real.log 2 * (entropyDist (fun a => (p a + q a) / 2) -
        (entropyDist p + entropyDist q) / 2) := by
  classical
  calc
    _ ≤ ∑ a : ι, 24 * Real.log 2 * entropyMidpointGain (p a) (q a) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro a _
      by_cases h : 2 * q a < p a
      · rw [ite_eq_left h]
        exact mul_entropyMidpointGain_of_underestimated (hp a) (hq a) h
      · rw [ite_eq_right h]
        exact mul_nonneg (by positivity) (entropyMidpointGain_nonneg (hp a) (hq a))
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [entropyDist, entropyMidpointGain]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]

private def entropyLogScale (q : ℚ) (p : ℕ) : ℕ :=
  2 ^ p * (q.num.natAbs + 1)

private theorem entropyLogScale_pos (q : ℚ) (p : ℕ) : 0 < entropyLogScale q p := by
  unfold entropyLogScale
  positivity

private theorem entropyLogScale_computable : Computable₂ entropyLogScale := by
  have hnum : Computable (fun z : ℚ × ℕ => z.1.num.natAbs) :=
    primrec_intNatAbs.to_comp.comp (computable_ratNum.comp Computable.fst)
  exact Primrec.nat_mul.to_comp.comp (comp_pow.comp Computable.snd) (Computable.succ.comp hnum)

private def entropyLogDifference (q : ℚ) (k : ℕ) : ℤ :=
  (Nat.log 2 (q.num.natAbs ^ k) : ℤ) - (Nat.log 2 (q.den ^ k) : ℤ)

private theorem entropyLogDifference_computable : Computable₂ entropyLogDifference := by
  have hnum : Computable (fun z : ℚ × ℕ => z.1.num.natAbs) :=
    primrec_intNatAbs.to_comp.comp (computable_ratNum.comp Computable.fst)
  have hden : Computable (fun z : ℚ × ℕ => z.1.den) := computable_ratDen.comp Computable.fst
  have hn : Computable (fun z : ℚ × ℕ => z.1.num.natAbs ^ z.2) :=
    nat_pow_primrec₂.to_comp.comp hnum Computable.snd
  have hd : Computable (fun z : ℚ × ℕ => z.1.den ^ z.2) :=
    nat_pow_primrec₂.to_comp.comp hden Computable.snd
  exact primrec_intSubNat.to_comp.comp (computable_natLogTwo.comp hn) (computable_natLogTwo.comp hd)

private def entropyLogQuotient (z : ℚ × ℕ) : ℚ :=
  (entropyLogDifference z.1 (entropyLogScale z.1 z.2) : ℚ) / (entropyLogScale z.1 z.2 : ℚ)

private theorem entropyLogQuotient_computable : Computable entropyLogQuotient := by
  have hk : Computable (fun z : ℚ × ℕ => entropyLogScale z.1 z.2) := entropyLogScale_computable
  have hlog : Computable (fun z : ℚ × ℕ => entropyLogDifference z.1 (entropyLogScale z.1 z.2)) :=
    entropyLogDifference_computable.comp Computable.fst hk
  exact computable_of_num_den hlog hk (fun z => entropyLogScale_pos z.1 z.2) (fun _ => rfl)

private def entropyApproximation (z : ℚ × ℕ) : ℚ :=
  (-z.1) * entropyLogQuotient z

private theorem entropyApproximation_computable : Computable entropyApproximation := by
  have hneg : Computable (fun z : ℚ × ℕ => -z.1) :=
    (computable₂_ratSub.comp (Computable.const 0) Computable.fst).of_eq (fun z => zero_sub z.1)
  exact computable₂_ratMul.comp hneg entropyLogQuotient_computable

private theorem nat_log_bounds_logb {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
      Real.logb 2 (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
  have hl : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hu : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) n
  have hbase : (1 : ℝ) < 2 := by norm_num
  have h₁ := Real.logb_le_logb_of_le hbase (by positivity) hl
  have h₂ := Real.logb_lt_logb hbase (by exact_mod_cast hn) hu
  simpa only [Real.logb_pow, Real.logb_self_eq_one hbase, mul_one, Nat.cast_add, Nat.cast_one]
    using And.intro h₁ h₂

/-- The binary entropy summand of a rational is uniformly computable as a
real. Integer logarithms of powered numerator and denominator give strict
dyadic error bounds without deciding inequalities of arbitrary real numbers. -/
theorem computableRealFamilyIn_rationalEntropySummand (A : Set ℕ) :
    IsComputableRealFamilyIn A (fun q : ℚ => negMulLog2 (q : ℝ)) := by
  refine ⟨entropyApproximation, entropyApproximation_computable.computableIn, fun q p => ?_⟩
  by_cases hzero : q = 0
  · subst q
    simp [entropyApproximation]
  let n := q.num.natAbs
  let d := q.den
  let k := entropyLogScale q p
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    have hnum := Int.natAbs_eq_zero.mp hn
    apply hzero
    rw [← Rat.num_div_den q, hnum, Int.cast_zero, zero_div]
  have hd : 0 < d := Rat.den_pos q
  have hk : 0 < (k : ℝ) := by exact_mod_cast entropyLogScale_pos q p
  have hqreal : (q : ℝ) = (q.num : ℝ) / (d : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  have habs : |(q : ℝ)| = (n : ℝ) / (d : ℝ) := by
    rw [hqreal, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    simp only [n, Nat.cast_natAbs, Int.cast_abs]
  have hlogq : Real.logb 2 (q : ℝ) = Real.logb 2 (n : ℝ) - Real.logb 2 (d : ℝ) := by
    rw [← Real.logb_abs, habs, Real.logb_div (by positivity) (by positivity)]
  let δ : ℝ := (Nat.log 2 (n ^ k) : ℝ) - (Nat.log 2 (d ^ k) : ℝ)
  have hlog : |δ - (k : ℝ) * Real.logb 2 (q : ℝ)| < 1 := by
    have hN := nat_log_bounds_logb (pow_pos hn k)
    have hD := nat_log_bounds_logb (pow_pos hd k)
    rw [Nat.cast_pow, Real.logb_pow] at hN
    rw [Nat.cast_pow, Real.logb_pow] at hD
    rw [hlogq, abs_lt]
    dsimp only [δ]
    constructor <;> nlinarith only [hN.1, hN.2, hD.1, hD.2]
  have herr : (entropyApproximation (q, p) : ℝ) - negMulLog2 (q : ℝ) =
      -(q : ℝ) * ((δ - (k : ℝ) * Real.logb 2 (q : ℝ)) / (k : ℝ)) := by
    simp only [entropyApproximation, entropyLogQuotient, entropyLogDifference, negMulLog2_eq]
    push_cast
    change -(q : ℝ) * (δ / (k : ℝ)) - (-(q : ℝ) * Real.logb 2 (q : ℝ)) = _
    have hquot : (δ - (k : ℝ) * Real.logb 2 (q : ℝ)) / (k : ℝ) =
        δ / (k : ℝ) - Real.logb 2 (q : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hk.ne']
    rw [hquot, mul_sub]
  have hqle : |(q : ℝ)| ≤ (n : ℝ) := by
    rw [habs]
    exact div_le_self (Nat.cast_nonneg n) (by exact_mod_cast Nat.succ_le_of_lt hd)
  have hsmall : (n : ℝ) / (k : ℝ) < (2 : ℝ)⁻¹ ^ p := by
    rw [div_lt_iff₀ hk, inv_pow]
    change (n : ℝ) < ((2 : ℝ) ^ p)⁻¹ * ((entropyLogScale q p : ℕ) : ℝ)
    rw [entropyLogScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ p ≠ 0), one_mul]
    push_cast
    change (n : ℝ) < (n : ℝ) + 1
    linarith
  rw [herr, abs_mul, abs_neg, abs_div, abs_of_pos hk]
  exact (mul_le_mul hqle (div_le_div_of_nonneg_right hlog.le hk.le) (by positivity)
    (Nat.cast_nonneg n)).trans_lt (by simpa only [mul_one_div] using hsmall)

private theorem negMulLog_add_le {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    Real.negMulLog (x + z) ≤ Real.negMulLog x + Real.negMulLog z := by
  rcases hx.eq_or_lt with h | hx
  · rw [← h, Real.negMulLog_zero, zero_add, zero_add]
  rcases hz.eq_or_lt with h | hz
  · rw [← h, Real.negMulLog_zero, add_zero, add_zero]
  have hxlog := Real.log_le_log hx (le_add_of_nonneg_right hz.le)
  have hzlog := Real.log_le_log hz (le_add_of_nonneg_left hx.le)
  have h₁ := mul_le_mul_of_nonneg_left hxlog hx.le
  have h₂ := mul_le_mul_of_nonneg_left hzlog hz.le
  simp only [Real.negMulLog]
  nlinarith only [h₁, h₂]

private theorem negMulLog_sub_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.negMulLog x - Real.negMulLog y ≤ y - x := by
  rcases hx.eq_or_lt with h | hx
  · have hy0 : 0 ≤ y := h.le.trans hxy
    rw [← h, Real.negMulLog_zero, zero_sub, sub_zero]
    exact (neg_nonpos.mpr (Real.negMulLog_nonneg hy0 hy)).trans hy0
  have hypos := hx.trans_le hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hypos hx)
  rw [Real.log_div hypos.ne' hx.ne'] at hlog
  have hterm := mul_le_mul_of_nonneg_left hlog hx.le
  have hcancel : x * (y / x - 1) = y - x := by
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hx.ne']
  rw [hcancel] at hterm
  have hsign := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (Real.log_nonpos hypos.le hy)
  simp only [Real.negMulLog]
  nlinarith only [hterm, hsign]

private theorem negMulLog_le_sqrt (x : ℝ) (hx : 0 ≤ x) : Real.negMulLog x ≤ 2 * Real.sqrt x := by
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsub := (Real.negMulLog_le_one_sub_self hs).trans (sub_le_self _ hs)
  have hprod := mul_le_mul_of_nonneg_left hsub hs
  conv_lhs => rw [← Real.mul_self_sqrt hx, Real.negMulLog_mul]
  linarith only [hprod]

private theorem negMulLog2_modulus_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |negMulLog2 x - negMulLog2 y| ≤ 4 * Real.sqrt (y - x) := by
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hd1 : y - x ≤ 1 := by linarith
  have hs1 : Real.sqrt (y - x) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hd1
    rwa [Real.sqrt_one] at h
  have hd_le_sqrt : y - x ≤ Real.sqrt (y - x) := by
    calc y - x = Real.sqrt (y - x) * Real.sqrt (y - x) := (Real.mul_self_sqrt hd).symm
         _ ≤ Real.sqrt (y - x) * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
         _ = Real.sqrt (y - x) := mul_one _
  have hup : Real.negMulLog y - Real.negMulLog x ≤ 2 * Real.sqrt (y - x) := by
    have h := negMulLog_add_le hx hd
    rw [show x + (y - x) = y by ring] at h
    linarith only [h, negMulLog_le_sqrt _ hd]
  have hlow := (negMulLog_sub_le_of_le hx hxy hy).trans hd_le_sqrt
  have hn : |Real.negMulLog x - Real.negMulLog y| ≤ 2 * Real.sqrt (y - x) := by
    apply abs_le.mpr
    constructor <;> linarith [Real.sqrt_nonneg (y - x)]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [negMulLog2, ← sub_div, abs_div, abs_of_pos hlog]
  apply (div_le_iff₀ hlog).mpr
  have hfactor := mul_le_mul_of_nonneg_right
    (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Real.sqrt_nonneg (y - x))
  nlinarith only [hn, hfactor]

/-- The entropy summand on `[0,1]` has an explicit square-root modulus of
continuity, so a fine rational grid gives a certified entropy approximation. -/
theorem negMulLog2_abs_sub_le_sqrt {x y : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    |negMulLog2 x - negMulLog2 y| ≤ 4 * Real.sqrt |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact negMulLog2_modulus_of_le hx h hy₁
  · rw [abs_sub_comm (negMulLog2 x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact negMulLog2_modulus_of_le hy h hx₁

/-- A coordinatewise error bound controls the error in the entropy score
of a finite probability vector. -/
theorem entropyDist_abs_sub_le_of_coordinate_bound {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ a, p a ∈ Set.Icc 0 1) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : ∀ a, |p a - q a| ≤ δ) :
    |entropyDist p - entropyDist q| ≤ (Fintype.card ι : ℝ) * (4 * Real.sqrt δ) := by
  rw [entropyDist, entropyDist, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : ι, |negMulLog2 (p a) - negMulLog2 (q a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ι, 4 * Real.sqrt δ := by
      apply Finset.sum_le_sum
      intro a _
      exact (negMulLog2_abs_sub_le_sqrt (hp a).1 (hp a).2 (hq a).1 (hq a).2).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hδ a)) (by norm_num))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Rounding the two endpoints of a cumulative mass interval down to the
same denominator preserves nonnegativity and every cap on that grid. The
length changes by less than one grid step. -/
theorem cumulative_mass_floor_difference {a b : ℝ} (hab : a ≤ b) {Q : ℕ} (hQ : 0 < Q) :
    0 ≤ ⌊(Q : ℝ) * b⌋ - ⌊(Q : ℝ) * a⌋ ∧
      |(((⌊(Q : ℝ) * b⌋ - ⌊(Q : ℝ) * a⌋ : ℤ) : ℝ) / (Q : ℝ)) - (b - a)| <
        (Q : ℝ)⁻¹ ∧
      ∀ c : ℤ, (Q : ℝ) * (b - a) ≤ (c : ℝ) →
        ⌊(Q : ℝ) * b⌋ - ⌊(Q : ℝ) * a⌋ ≤ c := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  refine ⟨sub_nonneg.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left hab hQr.le)), ?_, ?_⟩
  · have hloA := Int.floor_le ((Q : ℝ) * a)
    have hloB := Int.floor_le ((Q : ℝ) * b)
    have hhiA := Int.lt_floor_add_one ((Q : ℝ) * a)
    have hhiB := Int.lt_floor_add_one ((Q : ℝ) * b)
    let D : ℤ := ⌊(Q : ℝ) * b⌋ - ⌊(Q : ℝ) * a⌋
    change |(D : ℝ) / (Q : ℝ) - (b - a)| < (Q : ℝ)⁻¹
    have he : (D : ℝ) / (Q : ℝ) - (b - a) =
        ((D : ℝ) - (Q : ℝ) * (b - a)) / (Q : ℝ) := by
      field_simp [hQr.ne']
    rw [he, abs_div, abs_of_pos hQr, ← one_div, div_lt_div_iff_of_pos_right hQr, abs_lt]
    simp only [D, Int.cast_sub]
    constructor <;> nlinarith only [hloA, hloB, hhiA, hhiB]
  · intro c hc
    have hsum : (Q : ℝ) * b ≤ (Q : ℝ) * a + (c : ℝ) := by
      nlinarith only [hc]
    have hfloor := Int.floor_mono hsum
    rw [Int.floor_add_intCast] at hfloor
    omega

/-- Rounding cumulative weights gives a nonnegative integer probability
vector with total weight `Q`. Every interval of consecutive coordinates
keeps its grid cap and changes its normalized mass by less than `1 / Q`.
This applies in particular to the lexicographic interval of extensions of
each cylinder in a finite tree. -/
theorem exists_grid_masses_of_cumulative (C : ℕ → ℝ) (hC : Monotone C)
    {N : ℕ} (h₀ : C 0 = 0) (h₁ : C N = 1) {Q : ℕ} (hQ : 0 < Q) :
    ∃ w : ℕ → ℤ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ Finset.range N, w i) = (Q : ℤ) ∧
      ∀ l k : ℕ,
        |((∑ i ∈ Finset.range k, w (l + i) : ℤ) : ℝ) / (Q : ℝ) - (C (l + k) - C l)| <
          (Q : ℝ)⁻¹ ∧
        ∀ c : ℤ, (Q : ℝ) * (C (l + k) - C l) ≤ (c : ℝ) →
          (∑ i ∈ Finset.range k, w (l + i)) ≤ c := by
  let R (i : ℕ) : ℤ := ⌊(Q : ℝ) * C i⌋
  let w (i : ℕ) := R (i + 1) - R i
  have hsum (l k : ℕ) : (∑ i ∈ Finset.range k, w (l + i)) = R (l + k) - R l :=
    Finset.sum_range_sub (fun i => R (l + i)) k
  refine ⟨w, fun i => (cumulative_mass_floor_difference (hC (Nat.le_succ i)) hQ).1, ?_, ?_⟩
  · have h := hsum 0 N
    simpa [R, h₀, h₁] using h
  · intro l k
    rw [hsum]
    exact (cumulative_mass_floor_difference (hC (Nat.le_add_right l k)) hQ).2

private def entropyGridStep {α : Type*} (bound : α → ℕ) (admissible : α → ℕ → Bool)
    (score : α → ℕ → ℚ) (u : α) (state : ℕ × ℕ) : ℕ :=
  bif admissible u state.1 &&
      (decide (state.2 = bound u) || decide (score u state.2 < score u state.1))
    then state.1 else state.2

private def entropyGridBestBelow {α : Type*} (bound : α → ℕ) (admissible : α → ℕ → Bool)
    (score : α → ℕ → ℚ) (u : α) (n : ℕ) : ℕ :=
  Nat.rec (bound u) (fun i best => entropyGridStep bound admissible score u (i, best)) n

private theorem entropyGridBestBelow_spec {α : Type*} (bound : α → ℕ)
    (admissible : α → ℕ → Bool) (score : α → ℕ → ℚ) (u : α) {n : ℕ}
    (hn : n ≤ bound u) :
    let best := entropyGridBestBelow bound admissible score u n
    (best = bound u ∧ ∀ i < n, admissible u i = false) ∨
      (best < n ∧ admissible u best = true ∧
        ∀ i < n, admissible u i = true → score u i ≤ score u best) := by
  induction n with
  | zero =>
    exact Or.inl ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    let best := entropyGridBestBelow bound admissible score u n
    change let next := entropyGridStep bound admissible score u (n, best)
           (next = bound u ∧ ∀ i < n + 1, admissible u i = false) ∨
             (next < n + 1 ∧ admissible u next = true ∧
               ∀ i < n + 1, admissible u i = true → score u i ≤ score u next)
    rcases ih (Nat.le_of_succ_le hn) with ⟨he, hnone⟩ | ⟨hb, hadm, hmax⟩
    · change best = bound u at he
      cases ha : admissible u n with
      | false =>
        have hstep : entropyGridStep bound admissible score u (n, best) = bound u := by
          simp [entropyGridStep, ha, he]
        dsimp only
        rw [hstep]
        exact Or.inl ⟨rfl, fun i hi => by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact hnone i hlt
          · exact ha⟩
      | true =>
        have hstep : entropyGridStep bound admissible score u (n, best) = n := by
          simp [entropyGridStep, ha, he]
        dsimp only
        rw [hstep]
        exact Or.inr ⟨Nat.lt_succ_self n, ha, fun i hi ht => by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact (Bool.false_ne_true ((hnone i hlt).symm.trans ht)).elim
          · exact le_rfl⟩
    · change best < n at hb
      have hne : best ≠ bound u := by omega
      by_cases ha : admissible u n = true ∧ score u best < score u n
      · have hstep : entropyGridStep bound admissible score u (n, best) = n := by
          simp [entropyGridStep, ha.1, ha.2]
        dsimp only
        rw [hstep]
        exact Or.inr ⟨Nat.lt_succ_self n, ha.1, fun i hi ht => by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact (hmax i hlt ht).trans ha.2.le
          · exact le_rfl⟩
      · have htest : (admissible u n && decide (score u best < score u n)) = false := by
          cases h : admissible u n <;> simp_all
        have hstep : entropyGridStep bound admissible score u (n, best) = best := by
          simp [entropyGridStep, hne, htest]
        dsimp only
        rw [hstep]
        exact Or.inr ⟨hb.trans (Nat.lt_succ_self n), hadm, fun i hi ht => by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact hmax i hlt ht
          · exact le_of_not_gt (fun h => ha ⟨ht, h⟩)⟩

/-- Exhaustive bounded search computes a maximizer of the rational score on
admissible grid codes. The bound itself is returned if there is no such code.
Only the grid membership test and score computation use the fixed oracle. -/
theorem exists_computableIn_entropyGridMaximizer {α : Type*} [Primcodable α] (A : Set ℕ)
    (bound : α → ℕ) (admissible : α → ℕ → Bool) (score : α → ℕ → ℚ)
    (hb : Computable bound) (ha : ComputableIn₂ {charOracle A} admissible)
    (hs : ComputableIn₂ {charOracle A} score) :
    ∃ best : α → ℕ, ComputableIn {charOracle A} best ∧ ∀ u,
      (best u = bound u ∧ ∀ i < bound u, admissible u i = false) ∨
      (best u < bound u ∧ admissible u (best u) = true ∧
        ∀ i < bound u, admissible u i = true → score u i ≤ score u (best u)) := by
  refine ⟨fun u => entropyGridBestBelow bound admissible score u (bound u), ?_,
    fun u => entropyGridBestBelow_spec bound admissible score u le_rfl⟩
  let β := α × (ℕ × ℕ)
  let O : Set (ℕ →. ℕ) := {charOracle A}
  have hu : ComputableIn O (Prod.fst : β → α) := ComputableIn.fst
  have hi : ComputableIn O (fun z : β => z.2.1) := ComputableIn.fst.comp ComputableIn.snd
  have hj : ComputableIn O (fun z : β => z.2.2) := ComputableIn.snd.comp ComputableIn.snd
  have hdi : ComputableIn O (fun z : β => admissible z.1 z.2.1) := ha.comp hu hi
  have heq : Computable (fun z : ℕ × ℕ => decide (z.1 = z.2)) :=
    Primrec.eq.decide.to_comp
  have hsentinel : ComputableIn O (fun z : β => decide (z.2.2 = bound z.1)) :=
    heq.computableIn.comp (hj.pair (hb.computableIn.comp hu))
  have hbetter : ComputableIn O (fun z : β => decide (score z.1 z.2.2 < score z.1 z.2.1)) :=
    computable₂_ratLt.computableIn₂.comp (hs.comp hu hj) (hs.comp hu hi)
  have hor : Computable (fun z : Bool × Bool => z.1 || z.2) := Primrec.or.to_comp
  have hand : Computable (fun z : Bool × Bool => z.1 && z.2) := Primrec.and.to_comp
  have htest := hand.computableIn.comp (hdi.pair (hor.computableIn.comp (hsentinel.pair hbetter)))
  have hcond : Computable (fun z : Bool × ℕ × ℕ => cond z.1 z.2.1 z.2.2) :=
    (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have hstep : ComputableIn O (fun z : β => entropyGridStep bound admissible score z.1 z.2) :=
    hcond.computableIn.comp (htest.pair (hi.pair hj))
  exact ComputableIn.nat_rec hb.computableIn hb.computableIn hstep.to₂

end Kolmogorov.PointToSet
