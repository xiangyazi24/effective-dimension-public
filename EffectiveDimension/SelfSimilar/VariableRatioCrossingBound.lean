/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioLimitTransfer
import EffectiveDimension.SelfSimilar.VariableRatioPrefixComparison
import EffectiveDimension.SelfSimilar.VariableRatioLimits
import EffectiveDimension.Dimension.RelativeKaryMayordomo
import EffectiveDimension.Dimension.BillingsleyGale
import Mathlib.Computability.Primrec.List
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing estimates for variable-ratio stopping words

The crossing lower bound for complexity over similarity information at
the canonical stopping prefixes, and the resulting equality of lower
limits along stopping lengths and along all lengths. Lutz–Mayordomo (2008), Theorem 4.6,
equations (4.19)–(4.21).
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal Topology BigOperators Computability

noncomputable section

/-- The logarithm of the reciprocal largest ratio is positive. -/
private theorem variableRatioCrossing_max_log_pos {k : ℕ}
    (S : VariableRatioSystem k) :
    0 < Real.logb 2 (S.maxRatio⁻¹) := by
  have hinv : 1 < S.maxRatio⁻¹ :=
    (one_lt_inv₀ S.maxRatio_pos).2 S.maxRatio_lt_one
  have hlog :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) hinv
  simpa using hlog

/-- The logarithm of the reciprocal smallest ratio is positive. -/
private theorem variableRatioCrossing_min_log_pos {k : ℕ}
    (S : VariableRatioSystem k) :
    0 < Real.logb 2 (S.minRatio⁻¹) := by
  have hinv : 1 < S.minRatio⁻¹ :=
    (one_lt_inv₀ S.minRatio_pos).2
      (lt_of_le_of_lt
        (S.minRatio_le_ratio ⟨0, by have := S.card_ge_two; omega⟩)
        (S.ratio_lt_one _))
  have hlog :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) hinv
  simpa using hlog


private theorem variableRatioStoppingPrefix_take {k : ℕ}
    (T : KarySequence k) {m n : ℕ} (hmn : m ≤ n) :
    (kAryPrefix T n).take m = kAryPrefix T m := by
  simp only [kAryPrefix]
  rw [← List.map_take]
  simp [List.take_range, Nat.min_eq_left hmn]

private theorem variableRatio_crossing_lower_bound
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (a b : ℕ → ℝ) (C B c s : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hc : 0 ≤ c) (hs : 0 < s)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    (hlinearA : ∀ n : ℕ, a n ≤ c * ((n : ℝ) + 1))
    (hlinearB : ∀ n : ℕ, s * (n : ℝ) ≤ b n)
    (hnum : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      a (m r) ≤ a ell + C)
    (hden : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      b ell ≤ b (m r) + B) :
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ ell : ℕ in atTop,
        ENNReal.ofReal
            (a (m (variableRatioCrossing m hm ell)) /
              b (m (variableRatioCrossing m hm ell))) ≤
          ENNReal.ofReal (a ell / b ell) + e ell := by
  let E : ℝ := 8 * c * B / s ^ 2 + 4 * C / s
  let e : ℕ → ℝ≥0∞ :=
    fun n => ENNReal.ofReal (E / ((n : ℝ) + 1))
  have hE : 0 ≤ E := by
    dsimp [E]
    exact add_nonneg
      (div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hc) hB)
        (sq_nonneg s))
      (div_nonneg (mul_nonneg (by norm_num) hC) hs.le)
  have hrealTendsto :
      Tendsto (fun n : ℕ => E / ((n : ℝ) + 1))
        atTop (𝓝 0) := by
    have h :=
      (tendsto_const_div_atTop_nhds_zero_nat E).comp
        (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ENNReal.tendsto_ofReal hrealTendsto
  refine ⟨e, he, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / s)
  let N := max N₀ (max 1 (m 0))
  have hNsmall : 2 * B / s < (N : ℝ) := by
    have hle : N₀ ≤ N := le_max_left _ _
    exact lt_of_lt_of_le hN₀ (by exact_mod_cast hle)
  have hNone : 1 ≤ N :=
    le_trans (le_max_left 1 (m 0)) (le_max_right N₀ (max 1 (m 0)))
  have hNm : m 0 ≤ N :=
    le_trans (le_max_right 1 (m 0)) (le_max_right N₀ (max 1 (m 0)))
  filter_upwards [eventually_ge_atTop N] with ell hell
  have hellN : N ≤ ell := hell
  have hellOne : 1 ≤ ell := le_trans hNone hellN
  have hellPos : 0 < (ell : ℝ) := by exact_mod_cast (by omega : 0 < ell)
  have hellOneReal : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hellOne
  have hNtoEll : (N : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hellN
  have hratio : 2 * B / s < (ell : ℝ) :=
    lt_of_lt_of_le hNsmall hNtoEll
  have hBsmall : B ≤ s * (ell : ℝ) / 2 := by
    have hmul' := (div_lt_iff₀ hs).mp hratio
    have hmul : 2 * B < s * (ell : ℝ) := by
      simpa [mul_comm] using hmul'
    nlinarith
  have hm0ell : m 0 ≤ ell := le_trans hNm hellN
  let r := variableRatioCrossing m hm ell
  have hprev : m r ≤ ell :=
    variableRatioCrossing_previous m hm ell hm0ell
  have hnext : ell < m (r + 1) :=
    variableRatioCrossing_next m hm ell
  have hnum' := hnum r ell hprev hnext
  have hden' := hden r ell hprev hnext
  have hI : s * (ell : ℝ) ≤ b ell := hlinearB ell
  have hIpos : 0 < b ell :=
    lt_of_lt_of_le (mul_pos hs hellPos) hI
  have hIminusLower :
      s * (ell : ℝ) / 2 ≤ b ell - B := by linarith
  have hIminus : 0 < b ell - B := by
    have hsl : 0 < s * (ell : ℝ) := mul_pos hs hellPos
    linarith
  have hJlower :
      s * (ell : ℝ) / 2 ≤ b (m r) := by
    have hdenlower : b ell - B ≤ b (m r) := by linarith
    exact le_trans hIminusLower hdenlower
  have hJpos : 0 < b (m r) :=
    lt_of_lt_of_le
      (div_pos (mul_pos hs hellPos) (by norm_num)) hJlower
  have hratioBase :
      a (m r) / b (m r) ≤ (a ell + C) / (b ell - B) := by
    have hfirst :
        a (m r) / b (m r) ≤ (a ell + C) / b (m r) :=
      div_le_div_of_nonneg_right hnum' hJpos.le
    have hdenlower : b ell - B ≤ b (m r) := by linarith
    have hsecond :
        (a ell + C) / b (m r) ≤ (a ell + C) / (b ell - B) :=
      div_le_div_of_nonneg_left
        (add_nonneg (ha ell) hC) hIminus hdenlower
    exact le_trans hfirst hsecond
  have hidentity :
      (a ell + C) / (b ell - B) =
        a ell / b ell +
          (a ell * B + C * b ell) / (b ell * (b ell - B)) := by
    field_simp [ne_of_gt hIpos, ne_of_gt hIminus]
    ring
  have hAlinear : a ell ≤ 2 * c * (ell : ℝ) := by
    have hlen : (ell : ℝ) + 1 ≤ 2 * (ell : ℝ) := by linarith
    calc
      a ell ≤ c * ((ell : ℝ) + 1) := hlinearA ell
      _ ≤ c * (2 * (ell : ℝ)) := mul_le_mul_of_nonneg_left hlen hc
      _ = 2 * c * (ell : ℝ) := by ring
  have hdenProduct :
      (s * (ell : ℝ)) * (s * (ell : ℝ) / 2) ≤
        b ell * (b ell - B) :=
    mul_le_mul hI hIminusLower
      (le_of_lt (div_pos (mul_pos hs hellPos) (by norm_num))) hIpos.le
  have hdenProduct' :
      s ^ 2 * (ell : ℝ) ^ 2 / 2 ≤ b ell * (b ell - B) := by
    calc
      s ^ 2 * (ell : ℝ) ^ 2 / 2 =
          (s * (ell : ℝ)) * (s * (ell : ℝ) / 2) := by ring
      _ ≤ b ell * (b ell - B) := hdenProduct
  have hdenSmallPos :
      0 < s ^ 2 * (ell : ℝ) ^ 2 / 2 := by
    exact div_pos
      (mul_pos (pow_pos hs 2) (pow_pos hellPos 2)) (by norm_num)
  have hnumAB :
      a ell * B ≤ (2 * c * (ell : ℝ)) * B :=
    mul_le_mul_of_nonneg_right hAlinear hB
  have hterm1a :
      a ell * B / (b ell * (b ell - B)) ≤
        a ell * B / (s ^ 2 * (ell : ℝ) ^ 2 / 2) :=
    div_le_div_of_nonneg_left
      (mul_nonneg (ha ell) hB) hdenSmallPos hdenProduct'
  have hterm1b :
      a ell * B / (s ^ 2 * (ell : ℝ) ^ 2 / 2) ≤
        (2 * c * (ell : ℝ) * B) / (s ^ 2 * (ell : ℝ) ^ 2 / 2) :=
    div_le_div_of_nonneg_right hnumAB hdenSmallPos.le
  have hterm1eq :
      (2 * c * (ell : ℝ) * B) / (s ^ 2 * (ell : ℝ) ^ 2 / 2) =
        4 * c * B / (s ^ 2 * (ell : ℝ)) := by
    field_simp [ne_of_gt hs, ne_of_gt hellPos]
    ring
  have hfrac :
      1 / (ell : ℝ) ≤ 2 / ((ell : ℝ) + 1) := by
    apply (div_le_div_iff₀ hellPos (by positivity)).2
    nlinarith [hellOneReal]
  have hterm1base :
      4 * c * B / (s ^ 2 * (ell : ℝ)) ≤
        8 * c * B / (s ^ 2 * ((ell : ℝ) + 1)) := by
    have hcoef : 0 ≤ 4 * c * B / s ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) hB)
        (sq_nonneg s)
    calc
      4 * c * B / (s ^ 2 * (ell : ℝ)) =
          (4 * c * B / s ^ 2) * (1 / (ell : ℝ)) := by
            field_simp [ne_of_gt hs, ne_of_gt hellPos]
      _ ≤ (4 * c * B / s ^ 2) * (2 / ((ell : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hfrac hcoef
      _ = 8 * c * B / (s ^ 2 * ((ell : ℝ) + 1)) := by
            have hpos : ((ell : ℝ) + 1) ≠ 0 := by positivity
            field_simp [ne_of_gt hs, hpos]
            ring
  have hterm1 :
      a ell * B / (b ell * (b ell - B)) ≤
        8 * c * B / (s ^ 2 * ((ell : ℝ) + 1)) :=
    le_trans hterm1a (le_trans hterm1b (hterm1eq ▸ hterm1base))
  have hterm2a :
      C / (b ell - B) ≤ C / (s * (ell : ℝ) / 2) :=
    div_le_div_of_nonneg_left hC
      (div_pos (mul_pos hs hellPos) (by norm_num))
      hIminusLower
  have hterm2eq :
      C / (s * (ell : ℝ) / 2) = 2 * C / (s * (ell : ℝ)) := by
    field_simp [ne_of_gt hs, ne_of_gt hellPos]
  have hterm2base :
      2 * C / (s * (ell : ℝ)) ≤
        4 * C / (s * ((ell : ℝ) + 1)) := by
    have hcoef : 0 ≤ 2 * C / s :=
      div_nonneg (mul_nonneg (by norm_num) hC) hs.le
    calc
      2 * C / (s * (ell : ℝ)) =
          (2 * C / s) * (1 / (ell : ℝ)) := by
            field_simp [ne_of_gt hs, ne_of_gt hellPos]
      _ ≤ (2 * C / s) * (2 / ((ell : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hfrac hcoef
      _ = 4 * C / (s * ((ell : ℝ) + 1)) := by
            have hpos : ((ell : ℝ) + 1) ≠ 0 := by positivity
            field_simp [ne_of_gt hs, hpos]
            ring
  have hterm2 :
      C / (b ell - B) ≤ 4 * C / (s * ((ell : ℝ) + 1)) :=
    le_trans hterm2a (hterm2eq ▸ hterm2base)
  have hsplit :
      (a ell * B + C * b ell) / (b ell * (b ell - B)) =
        a ell * B / (b ell * (b ell - B)) + C / (b ell - B) := by
    field_simp [ne_of_gt hIpos, ne_of_gt hIminus]
  have herror :
      (a ell * B + C * b ell) / (b ell * (b ell - B)) ≤
        8 * c * B / (s ^ 2 * ((ell : ℝ) + 1)) +
          4 * C / (s * ((ell : ℝ) + 1)) := by
    rw [hsplit]
    exact add_le_add hterm1 hterm2
  have hEeq :
      8 * c * B / (s ^ 2 * ((ell : ℝ) + 1)) +
          4 * C / (s * ((ell : ℝ) + 1)) =
        E / ((ell : ℝ) + 1) := by
    dsimp [E]
    field_simp [ne_of_gt hs, ne_of_gt (by positivity : 0 < (ell : ℝ) + 1)]
  have hreal :
      a (m r) / b (m r) ≤ a ell / b ell + E / ((ell : ℝ) + 1) := by
    calc
      a (m r) / b (m r) ≤ (a ell + C) / (b ell - B) := hratioBase
      _ = a ell / b ell +
          (a ell * B + C * b ell) / (b ell * (b ell - B)) := hidentity
      _ ≤ a ell / b ell +
          (8 * c * B / (s ^ 2 * ((ell : ℝ) + 1)) +
            4 * C / (s * ((ell : ℝ) + 1))) :=
        add_le_add le_rfl herror
      _ = a ell / b ell + E / ((ell : ℝ) + 1) := by rw [hEeq]
  have hbaseNonneg : 0 ≤ a ell / b ell :=
    div_nonneg (ha ell) hIpos.le
  have herrorNonneg : 0 ≤ E / ((ell : ℝ) + 1) :=
    div_nonneg hE (by linarith)
  have hENN :
      ENNReal.ofReal (a (m r) / b (m r)) ≤
        ENNReal.ofReal (a ell / b ell) +
          ENNReal.ofReal (E / ((ell : ℝ) + 1)) := by
    calc
      ENNReal.ofReal (a (m r) / b (m r)) ≤
          ENNReal.ofReal (a ell / b ell + E / ((ell : ℝ) + 1)) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (a ell / b ell) +
            ENNReal.ofReal (E / ((ell : ℝ) + 1)) :=
        ENNReal.ofReal_add hbaseNonneg herrorNonneg
  simpa [e, r] using hENN

/-- The Billingsley probability determined by the similarity ratios.
Lutz–Mayordomo (2008), equation (1.8). -/
noncomputable def similarityBillingsleyProbability {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ)
    (hd : IsSimilarityDimension S d) : BillingsleyProbability k :=
  { weight := similarityProbability S d
    positive := fun i => similarityProbability_pos S d i
    sum_eq_one := similarityProbability_sum S d hd }

/-- Billingsley information for the similarity probability agrees
with the weighted stopping information.
Lutz–Mayordomo (2008), equations (1.9)–(1.11). -/
theorem similarityBillingsleyProbability_information_eq
    {k : ℕ} (S : VariableRatioSystem k) (d : ℝ)
    (hd : IsSimilarityDimension S d) (w : List (Fin k)) :
    billingsleyInformation (similarityBillingsleyProbability S d hd) w =
      variableInformation S d w := by
  have hweight :
      billingsleyCylinderWeight (similarityBillingsleyProbability S d hd) w =
        similarityProbabilityWord S d w := by
    induction w with
    | nil => simp [billingsleyCylinderWeight, similarityProbabilityWord]
    | cons i w ih =>
        change similarityProbability S d i *
          billingsleyCylinderWeight (similarityBillingsleyProbability S d hd) w =
          similarityProbability S d i * similarityProbabilityWord S d w
        rw [ih]
  rw [billingsleyInformation, hweight,
    ← variableInformation_eq_neg_logb_probabilityWord]

private theorem variableRatioCanonicalPrefix_stopping_sequence
    {k : ℕ} (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (hd : IsSimilarityDimension S d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S d α m₀)
    (T : KarySequence k) :
    ∃ L : ℕ,
      EqualRatioBoundedGaps
        (fun r => (canonicalApproxPrefix S A m₀ hm₀.1 r T).length) L ∧
      Tendsto
        (fun r => (canonicalApproxPrefix S A m₀ hm₀.1 r T).length)
        atTop atTop := by
  obtain ⟨L, hL, hLgap⟩ :=
    variableRatioCanonicalPrefix_bounded_stopping_gaps S A d α hd m₀ hm₀
  let stop : ℕ → List (Fin k) :=
    fun r => canonicalApproxPrefix S A m₀ hm₀.1 r T
  let m : ℕ → ℕ := fun r => (stop r).length
  have hgap : EqualRatioBoundedGaps m L := by
    refine ⟨hL, ?_⟩
    intro r
    have hw := canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 r T
    have hv := canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 (r + 1) T
    have hnest :=
      variableRatioCanonicalPrefix_nested S A m₀ r hm₀.1 T
        (stop r) (stop (r + 1)) hw hv
    constructor
    · simpa [m, stop] using hnest.2
    · simpa [m, stop] using (hLgap r T).2
  have hminlog : 0 < Real.logb 2 (S.minRatio⁻¹) :=
    variableRatioCrossing_min_log_pos S
  have hlinear : ∀ r : ℕ,
      (r : ℝ) < Real.logb 2 (S.minRatio⁻¹) * (m r : ℝ) := by
    intro r
    have hcanon := canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 r T
    have hband :=
      variableCanonicalPrefix_information_band S A d α hd m₀ hm₀
        r T (stop r) hcanon
    have hupper := variableInformation_length_upper S d hd (stop r)
    have hstep :
        (r : ℝ) * d <
          (d * Real.logb 2 (S.minRatio⁻¹)) * (m r : ℝ) := by
      calc
        (r : ℝ) * d < variableInformation S d (stop r) := hband.1
        _ ≤ (d * Real.logb 2 (S.minRatio⁻¹)) * (m r : ℝ) := by
          simpa [m, stop] using hupper
    have hstep' :
        d * (r : ℝ) <
          d * (Real.logb 2 (S.minRatio⁻¹) * (m r : ℝ)) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hstep
    exact (mul_lt_mul_iff_of_pos_left hd.1).mp hstep'
  have hscale :
      Tendsto
        (fun r : ℕ => (r : ℝ) / Real.logb 2 (S.minRatio⁻¹))
        atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((tendsto_const_mul_atTop_of_pos (one_div_pos.mpr hminlog)).2
        tendsto_natCast_atTop_atTop)
  have hmReal : Tendsto (fun r => (m r : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro R
    have hev := (Filter.tendsto_atTop.1 hscale) R
    filter_upwards [hev] with r hr
    have hdiv :
        (r : ℝ) / Real.logb 2 (S.minRatio⁻¹) < (m r : ℝ) :=
      (div_lt_iff₀ hminlog).2 (by simpa only [mul_comm] using hlinear r)
    exact le_trans hr hdiv.le
  have hm : Tendsto m atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro N
    have hev := (Filter.tendsto_atTop.1 hmReal) (N : ℝ)
    filter_upwards [hev] with r hr
    exact_mod_cast hr
  exact ⟨L, hgap, hm⟩

/-- The crossing lower bound for oracle complexity divided by
similarity information. The numerator changes by a bounded amount
under the reverse prefix comparison, and the denominator changes by
at most the adjacent stopping information increment.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.21). -/
theorem variableRatioCanonicalPrefix_crossing_lower_bound
    {k : ℕ} (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (hd : IsSimilarityDimension S d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S d α m₀)
    (T : KarySequence k) :
    let m : ℕ → ℕ :=
      fun r => (canonicalApproxPrefix S A m₀ hm₀.1 r T).length
    let π := similarityBillingsleyProbability S d hd
    ∃ L : ℕ, EqualRatioBoundedGaps m L ∧
      ∃ hm : Tendsto m atTop atTop,
        ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
          ∀ᶠ ell : ℕ in atTop,
            ENNReal.ofReal
              ((kAryWordComplexity k O
                (kAryPrefix T (m (variableRatioCrossing m hm ell))) : ℝ) /
                billingsleyInformation π
                  (kAryPrefix T (m (variableRatioCrossing m hm ell)))) ≤
            ENNReal.ofReal
              ((kAryWordComplexity k O (kAryPrefix T ell) : ℝ) /
                billingsleyInformation π (kAryPrefix T ell)) + e ell := by
  dsimp
  obtain ⟨L, hgap, hm⟩ :=
    variableRatioCanonicalPrefix_stopping_sequence S A d α hd m₀ hm₀ T
  obtain ⟨Cstep, hstep⟩ := variableRatio_word_complexity_extension_bound O k 1
  obtain ⟨Cback, hback⟩ := kAryWordComplexity_prefix_le_extension O k L
  let stop : ℕ → List (Fin k) :=
    fun r => canonicalApproxPrefix S A m₀ hm₀.1 r T
  let m : ℕ → ℕ := fun r => (stop r).length
  let a : ℕ → ℝ :=
    fun n => (kAryWordComplexity k O (kAryPrefix T n) : ℝ)
  let b : ℕ → ℝ := fun n => variableInformation S d (kAryPrefix T n)
  let B : ℝ := max 0 (d + α)
  let s : ℝ := d * Real.logb 2 (S.maxRatio⁻¹)
  let cNat : ℕ := kAryWordComplexity k O [] + Cstep
  let c : ℝ := cNat
  have hB : 0 ≤ B := by
    dsimp [B]
    exact le_max_left _ _
  have hC : 0 ≤ (Cback : ℝ) := by exact_mod_cast (Nat.zero_le Cback)
  have hc : 0 ≤ c := by
    dsimp [c]
    exact_mod_cast (Nat.zero_le cNat)
  have hs : 0 < s := by
    dsimp [s]
    exact mul_pos hd.1 (variableRatioCrossing_max_log_pos S)
  have hKnat :
      ∀ n : ℕ, kAryWordComplexity k O (kAryPrefix T n) ≤
        kAryWordComplexity k O [] + n * Cstep := by
    intro n
    induction n with
    | zero => simp [kAryPrefix]
    | succ n ih =>
        have hpre : kAryPrefix T n <+: kAryPrefix T (n + 1) := by
          rw [kAryPrefix_succ]
          exact List.prefix_append _ _
        have hlen :
            (kAryPrefix T (n + 1)).length ≤
              (kAryPrefix T n).length + 1 := by
          simp [kAryPrefix_length]
        have hnext :=
          hstep (kAryPrefix T n) (kAryPrefix T (n + 1)) hpre hlen
        have hsum :
            kAryWordComplexity k O (kAryPrefix T (n + 1)) ≤
              kAryWordComplexity k O [] + n * Cstep + Cstep := by omega
        simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hsum
  have hKnatLinear :
      ∀ n : ℕ, kAryWordComplexity k O (kAryPrefix T n) ≤ cNat * (n + 1) := by
    intro n
    have hzero : kAryWordComplexity k O [] ≤ cNat := by
      dsimp [cNat]
      omega
    have hstepBound : Cstep ≤ cNat := by
      dsimp [cNat]
      omega
    have hmul := Nat.mul_le_mul_left n hstepBound
    have hsum :
        kAryWordComplexity k O (kAryPrefix T n) ≤ cNat + n * cNat :=
      le_trans (hKnat n) (Nat.add_le_add hzero hmul)
    have heq : cNat + n * cNat = cNat * (n + 1) := by
      calc
        cNat + n * cNat = n * cNat + cNat := by omega
        _ = cNat * n + cNat := by rw [Nat.mul_comm n cNat]
        _ = cNat * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]
    exact heq ▸ hsum
  have hlinearA : ∀ n : ℕ, a n ≤ c * ((n : ℝ) + 1) := by
    intro n
    change
      (kAryWordComplexity k O (kAryPrefix T n) : ℝ) ≤
        (cNat : ℝ) * ((n : ℝ) + 1)
    exact_mod_cast hKnatLinear n
  have ha : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    change 0 ≤ (kAryWordComplexity k O (kAryPrefix T n) : ℝ)
    exact_mod_cast (Nat.zero_le (kAryWordComplexity k O (kAryPrefix T n)))
  have hlinearB : ∀ n : ℕ, s * (n : ℝ) ≤ b n := by
    intro n
    have h := variableInformation_length_lower S d hd (kAryPrefix T n)
    simpa [b, s, kAryPrefix_length] using h
  have hnum :
      ∀ r ell, m r ≤ ell → ell < m (r + 1) →
        a (m r) ≤ a ell + (Cback : ℝ) := by
    intro r ell hmr hnext
    let w := stop r
    have hw := canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 r T
    have hwPrefix : w = kAryPrefix T w.length := hw.2
    have htake :=
      variableRatioStoppingPrefix_take T (by simpa [m, stop, w] using hmr)
    have htake' :
        (kAryPrefix T ell).take w.length = kAryPrefix T w.length := by
      simpa [m, stop, w] using htake
    have hprefixEq : w = (kAryPrefix T ell).take w.length := by
      calc
        w = kAryPrefix T w.length := hwPrefix
        _ = (kAryPrefix T ell).take w.length := htake'.symm
    have hprefix : w <+: kAryPrefix T ell :=
      (List.prefix_iff_eq_take).mpr hprefixEq
    have hlenNat : ell ≤ w.length + L := by
      have hnextLen :
          (stop (r + 1)).length ≤ w.length + L := by
        have hgapLen := (hgap.2 r).2
        simpa [m, stop, w] using hgapLen
      have hnext' : ell < (stop (r + 1)).length := by
        simpa [m, stop] using hnext
      omega
    have hlen :
        (kAryPrefix T ell).length ≤ w.length + L := by
      simpa [kAryPrefix_length] using hlenNat
    have hK := hback w (kAryPrefix T ell) hprefix hlen
    have hwEq : w = kAryPrefix T (m r) := by
      simpa [w, m, stop] using hwPrefix
    have hK' :
        kAryWordComplexity k O (kAryPrefix T (m r)) ≤
          kAryWordComplexity k O (kAryPrefix T ell) + Cback := by
      simpa only [← hwEq] using hK
    change
      (kAryWordComplexity k O (kAryPrefix T (m r)) : ℝ) ≤
        (kAryWordComplexity k O (kAryPrefix T ell) : ℝ) + (Cback : ℝ)
    exact_mod_cast hK'
  have hden :
      ∀ r ell, m r ≤ ell → ell < m (r + 1) →
        b ell ≤ b (m r) + B := by
    intro r ell hmr hnext
    let w := stop r
    let v := stop (r + 1)
    have hw := canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 r T
    have hv := canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 (r + 1) T
    have hwPrefix : w = kAryPrefix T w.length := hw.2
    have hvPrefix : v = kAryPrefix T v.length := hv.2
    have htakeW :=
      variableRatioStoppingPrefix_take T (by simpa [m, stop, w] using hmr)
    have htakeW' :
        (kAryPrefix T ell).take w.length = kAryPrefix T w.length := by
      simpa [m, stop, w] using htakeW
    have hprefixWEq : w = (kAryPrefix T ell).take w.length := by
      calc
        w = kAryPrefix T w.length := hwPrefix
        _ = (kAryPrefix T ell).take w.length := htakeW'.symm
    have hellv : ell ≤ v.length := by
      have hnext' : ell < (stop (r + 1)).length := by
        simpa [m, stop] using hnext
      simpa [v, stop] using Nat.le_of_lt hnext'
    have htakeV := variableRatioStoppingPrefix_take T hellv
    have hprefixVEq :
        kAryPrefix T ell = v.take (kAryPrefix T ell).length := by
      calc
        kAryPrefix T ell = (kAryPrefix T v.length).take ell := htakeV.symm
        _ = v.take (kAryPrefix T ell).length := by
          rw [← hvPrefix]
          simp [kAryPrefix_length]
    have hprefixV : VariableListPrefix (kAryPrefix T ell) v :=
      ⟨hprefixVEq, by simpa [kAryPrefix_length] using hellv⟩
    have hinfoV :
        variableInformation S d (kAryPrefix T ell) ≤
          variableInformation S d v :=
      variableInformation_mono_of_prefix S d hd hprefixV
    have hinfoGap :=
      (variableRatioCanonicalPrefix_bounded_stopping_gaps
        S A d α hd m₀ hm₀).choose_spec.2 r T
    have hinfoNext :
        variableInformation S d v ≤ variableInformation S d w + B := by
      have hB' : d + α ≤ B := le_max_right _ _
      have hgapInfo :
          variableInformation S d v - variableInformation S d w ≤ B :=
        hinfoGap.1.trans hB'
      linarith
    have hwEq : w = kAryPrefix T (m r) := by
      simpa [w, m, stop] using hwPrefix
    have hinfo :
        variableInformation S d (kAryPrefix T ell) ≤
          variableInformation S d (kAryPrefix T (m r)) + B := by
      calc
        variableInformation S d (kAryPrefix T ell) ≤
            variableInformation S d v := hinfoV
        _ ≤ variableInformation S d w + B := hinfoNext
        _ = variableInformation S d (kAryPrefix T (m r)) + B := by rw [hwEq]
    exact hinfo
  obtain ⟨e, he, hcross⟩ :=
    variableRatio_crossing_lower_bound m hm a b (Cback : ℝ) B c s
      hC hB hc hs ha hlinearA hlinearB hnum hden
  let π := similarityBillingsleyProbability S d hd
  have hcrossπ :
      ∀ᶠ ell : ℕ in atTop,
        ENNReal.ofReal
          ((kAryWordComplexity k O
            (kAryPrefix T (m (variableRatioCrossing m hm ell))) : ℝ) /
            billingsleyInformation π
              (kAryPrefix T (m (variableRatioCrossing m hm ell)))) ≤
          ENNReal.ofReal
            ((kAryWordComplexity k O (kAryPrefix T ell) : ℝ) /
              billingsleyInformation π (kAryPrefix T ell)) + e ell := by
    filter_upwards [hcross] with ell hell
    simpa [a, b, π, similarityBillingsleyProbability_information_eq] using hell
  exact ⟨L, hgap, hm, e, he, hcrossπ⟩

/-- The lower normalized complexity rate along canonical stopping
prefixes equals the rate along all prefixes.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.21). -/
theorem variableRatioCanonicalPrefix_liminf_transfer
    {k : ℕ} (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (hd : IsSimilarityDimension S d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S d α m₀)
    (T : KarySequence k) :
    let _m : ℕ → ℕ :=
      fun r => (canonicalApproxPrefix S A m₀ hm₀.1 r T).length
    let π := similarityBillingsleyProbability S d hd
    liminf
        (fun r => ENNReal.ofReal
          ((kAryWordComplexity k O
            (canonicalApproxPrefix S A m₀ hm₀.1 r T) : ℝ) /
            billingsleyInformation π
              (canonicalApproxPrefix S A m₀ hm₀.1 r T))) atTop =
      liminf
        (fun n => ENNReal.ofReal
          ((kAryWordComplexity k O (kAryPrefix T n) : ℝ) /
            billingsleyInformation π (kAryPrefix T n))) atTop := by
  dsimp only
  let m : ℕ → ℕ :=
    fun r => (canonicalApproxPrefix S A m₀ hm₀.1 r T).length
  let π := similarityBillingsleyProbability S d hd
  let f : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal
      ((kAryWordComplexity k O (kAryPrefix T n) : ℝ) /
        billingsleyInformation π (kAryPrefix T n))
  have hcanonPrefix : ∀ r,
      canonicalApproxPrefix S A m₀ hm₀.1 r T = kAryPrefix T (m r) := by
    intro r
    have h := canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 r T
    exact h.2
  change
    liminf
      (fun r => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation π (canonicalApproxPrefix S A m₀ hm₀.1 r T))) atTop =
      liminf f atTop
  have hleft :
      (fun r => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation π (canonicalApproxPrefix S A m₀ hm₀.1 r T))) =
      (fun r => f (m r)) := by
    funext r
    simp [f, hcanonPrefix r]
  rw [hleft]
  have hdata :
      ∃ L : ℕ, EqualRatioBoundedGaps m L ∧
        ∃ hm : Tendsto m atTop atTop,
          ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
            ∀ᶠ ell : ℕ in atTop,
              f (m (variableRatioCrossing m hm ell)) ≤ f ell + e ell := by
    simpa [m, f, π] using
      (variableRatioCanonicalPrefix_crossing_lower_bound
        O S A d α hd m₀ hm₀ T)
  obtain ⟨L, hgap, hm, e, he, hcross⟩ := hdata
  exact variableRatio_liminf_stop_transfer_of_crossing_lower_bound
    m L hm hgap f e he hcross

end

end Kolmogorov.PointToSet
