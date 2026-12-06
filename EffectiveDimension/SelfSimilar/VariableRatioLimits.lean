/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.EqualRatioLimits
import EffectiveDimension.SelfSimilar.VariableRatioStoppingBounds
import EffectiveDimension.SelfSimilar.VariableRatioCoding
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal Topology BigOperators Computability

noncomputable section

private lemma variableRatio_max_log_pos {k : ℕ}
    (S : VariableRatioSystem k) :
    0 < Real.logb 2 (S.maxRatio⁻¹) := by
  have hinv : 1 < S.maxRatio⁻¹ := by
    exact (one_lt_inv₀ S.maxRatio_pos).2 S.maxRatio_lt_one
  have hlog :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) hinv
  simpa using hlog

private lemma variableRatio_min_log_pos {k : ℕ}
    (S : VariableRatioSystem k) :
    0 < Real.logb 2 (S.minRatio⁻¹) := by
  have hinv : 1 < S.minRatio⁻¹ := by
    exact (one_lt_inv₀ S.minRatio_pos).2
      (lt_of_le_of_lt (S.minRatio_le_ratio ⟨0, by have := S.card_ge_two; omega⟩)
        (S.ratio_lt_one _))
  have hlog :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) hinv
  simpa using hlog

/-- Taking an initial segment of a k-ary prefix recovers the shorter prefix.
Lutz–Mayordomo (2008), Lemma 4.5(ii). -/
private theorem variableStoppingPrefix_take_for_limits {k : ℕ}
    (T : KarySequence k) {m n : ℕ} (hmn : m ≤ n) :
    (kAryPrefix T n).take m = kAryPrefix T m := by
  simp only [kAryPrefix]
  rw [← List.map_take]
  simp [List.take_range, Nat.min_eq_left hmn]

/-- Adjacent canonical stopping words are nested.
Lutz–Mayordomo (2008), Lemma 4.5(ii). -/
theorem variableRatioCanonicalPrefix_nested {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (hm₀ : 2 ≤ m₀)
    (T : KarySequence k)
    (wr wrNext : List (Fin k))
    (hwr : CanonicalAt S A m₀ r T wr)
    (hnext : CanonicalAt S A m₀ (r + 1) T wrNext) :
    VariableListPrefix wr wrNext := by
  have hlen : wr.length ≤ wrNext.length := by
    by_contra hnot
    have hlt : wrNext.length < wr.length := Nat.lt_of_not_ge hnot
    have htake := variableStoppingPrefix_take_for_limits T (Nat.le_of_lt hlt)
    have hprefix : wrNext = wr.take wrNext.length := by
      calc
        wrNext = kAryPrefix T wrNext.length := hnext.2
        _ = (kAryPrefix T wr.length).take wrNext.length := by
          rw [← htake]
        _ = wr.take wrNext.length := by rw [← hwr.2]
    have hcross :=
      variableCanonicalPrefix_cross_level S A m₀ r (r + 1)
        hm₀ (Nat.lt_succ_self r) T wr wrNext hwr hnext
    exact hcross ⟨hprefix, hlt⟩
  constructor
  · have htake := variableStoppingPrefix_take_for_limits T hlen
    calc
      wr = kAryPrefix T wr.length := hwr.2
      _ = (kAryPrefix T wrNext.length).take wr.length := by
        rw [← htake]
      _ = wrNext.take wr.length := by rw [← hnext.2]
  · exact hlen

/-- Information is bounded below by the largest contraction cost per symbol.
Lutz–Mayordomo (2008), Theorem 4.6, equations (4.19)–(4.21). -/
theorem variableInformation_length_lower {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ)
    (hd : IsSimilarityDimension S d) (w : List (Fin k)) :
    (d * Real.logb 2 (S.maxRatio⁻¹)) * (w.length : ℝ) ≤
      variableInformation S d w := by
  induction w with
  | nil =>
      simp [variableInformation]
  | cons i w ih =>
      have hletter :=
        (variableInformation_symbol_bounds S d hd i).1
      have happend := variableInformation_append S d [i] w
      calc
        (d * Real.logb 2 (S.maxRatio⁻¹)) *
            ((i :: w).length : ℝ) =
          d * Real.logb 2 (S.maxRatio⁻¹) +
            (d * Real.logb 2 (S.maxRatio⁻¹)) * (w.length : ℝ) := by
              simp
              ring
        _ ≤ variableInformation S d [i] +
            variableInformation S d w := by
              apply add_le_add
              · simpa [variableInformation] using hletter
              · exact ih
        _ = variableInformation S d (i :: w) := by
              simpa using happend.symm

/-- Information is bounded above by the smallest contraction cost per symbol.
Lutz–Mayordomo (2008), Theorem 4.6, equations (4.19)–(4.21). -/
theorem variableInformation_length_upper {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ)
    (hd : IsSimilarityDimension S d) (w : List (Fin k)) :
    variableInformation S d w ≤
      (d * Real.logb 2 (S.minRatio⁻¹)) * (w.length : ℝ) := by
  induction w with
  | nil =>
      simp [variableInformation]
  | cons i w ih =>
      have hletter :=
        (variableInformation_symbol_bounds S d hd i).2
      have happend := variableInformation_append S d [i] w
      calc
        variableInformation S d (i :: w) =
            variableInformation S d [i] + variableInformation S d w := by
              simpa using happend
        _ ≤
            d * Real.logb 2 (S.minRatio⁻¹) +
              (d * Real.logb 2 (S.minRatio⁻¹)) * (w.length : ℝ) := by
              apply add_le_add
              · simpa [variableInformation] using hletter
              · exact ih
        _ = (d * Real.logb 2 (S.minRatio⁻¹)) *
              ((i :: w).length : ℝ) := by
              simp
              ring

/-- Information is monotone under extension of an address word.
Lutz–Mayordomo (2008), Theorem 4.6, item 10. -/
theorem variableInformation_mono_of_prefix {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ)
    (hd : IsSimilarityDimension S d)
    {u v : List (Fin k)} (huv : VariableListPrefix u v) :
    variableInformation S d u ≤ variableInformation S d v := by
  have hdecomp :
      v = u ++ v.drop u.length := by
    calc
      v = v.take u.length ++ v.drop u.length :=
        (List.take_append_drop u.length v).symm
      _ = u ++ v.drop u.length :=
        congrArg (fun t : List (Fin k) => t ++ v.drop u.length)
          huv.1.symm
  have hcoef :
      0 ≤ d * Real.logb 2 (S.maxRatio⁻¹) := by
    exact (mul_pos hd.1 (variableRatio_max_log_pos S)).le
  have htail :
      0 ≤ variableInformation S d (v.drop u.length) := by
    have hlow := variableInformation_length_lower S d hd (v.drop u.length)
    exact le_trans
      (mul_nonneg hcoef (by positivity))
      hlow
  rw [hdecomp, variableInformation_append]
  exact le_add_of_nonneg_right htail

/-- The adjacent canonical stopping lengths have one uniform
natural-number gap bound, determined before the address and precision.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.19). -/
theorem variableRatioCanonicalPrefix_bounded_stopping_gaps {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (hd : IsSimilarityDimension S d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S d α m₀) :
    ∃ L : ℕ, 0 < L ∧
      ∀ (r : ℕ) (T : KarySequence k),
        variableInformation S d
            (canonicalApproxPrefix S A m₀ hm₀.1 (r + 1) T) -
          variableInformation S d
            (canonicalApproxPrefix S A m₀ hm₀.1 r T) ≤ d + α ∧
        (canonicalApproxPrefix S A m₀ hm₀.1 (r + 1) T).length ≤
          (canonicalApproxPrefix S A m₀ hm₀.1 r T).length + L := by
  let B : ℝ := (d + α) / (d * Real.logb 2 (S.maxRatio⁻¹))
  let M : ℕ := Nat.ceil (max 0 B)
  refine ⟨M + 1, by omega, ?_⟩
  intro r T
  let w := canonicalApproxPrefix S A m₀ hm₀.1 r T
  let v := canonicalApproxPrefix S A m₀ hm₀.1 (r + 1) T
  have hw : CanonicalAt S A m₀ r T w :=
    canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 r T
  have hv : CanonicalAt S A m₀ (r + 1) T v :=
    canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 (r + 1) T
  have hprefix : VariableListPrefix w v :=
    variableRatioCanonicalPrefix_nested S A m₀ r hm₀.1 T w v hw hv
  have hlength : w.length ≤ v.length := hprefix.2
  have hinfo :
      variableInformation S d v - variableInformation S d w ≤ d + α :=
    variableCanonicalPrefix_information_gap
      S A d α hd m₀ hm₀ r T w v hw hv
  have hgap :
      ((v.length - w.length : ℕ) : ℝ) ≤ B := by
    simpa only [B] using
      variableCanonicalPrefix_length_gap
        S A d α hd m₀ hm₀ r T w v hw hv
  have hcast :
      ((v.length - w.length : ℕ) : ℝ) ≤ (M : ℝ) := by
    calc
      ((v.length - w.length : ℕ) : ℝ) ≤ B := hgap
      _ ≤ max 0 B := le_max_right _ _
      _ ≤ (Nat.ceil (max 0 B) : ℝ) := Nat.le_ceil _
      _ = (M : ℝ) := rfl
  have hnat : v.length - w.length ≤ M := by
    exact_mod_cast hcast
  have hlen : v.length ≤ w.length + (M + 1) := by omega
  exact ⟨hinfo, hlen⟩

private def variableRatioConcatBits
    (xs : List BitString) : BitString :=
  xs.getD 0 [] ++ xs.getD 1 []

private theorem variableRatioConcatBits_computable :
    Computable variableRatioConcatBits := by
  exact
    (Primrec.list_append.comp
      ((Primrec.list_getD ([] : BitString)).comp
        Primrec.id (Primrec.const 0))
      ((Primrec.list_getD ([] : BitString)).comp
        Primrec.id (Primrec.const 1))).to_comp

private theorem variableRatio_wordBits_append {k : ℕ}
    (u v : List (Fin k)) :
    wordBits (Fin k) (u ++ v) =
      wordBits (Fin k) u ++ wordBits (Fin k) v := by
  induction u with
  | nil =>
      simp [wordBits]
  | cons a u ih =>
      change
        alphabetCode (Fin k) a ++ wordBits (Fin k) (u ++ v) =
          (alphabetCode (Fin k) a ++ wordBits (Fin k) u) ++
            wordBits (Fin k) v
      rw [ih, List.append_assoc]

/-- A bounded-length extension changes fixed-width word complexity
by one additive constant, independent of the two words.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.21). -/
theorem variableRatio_word_complexity_extension_bound
    (O : Set ℕ) (k L : ℕ) :
    ∃ C : ℕ, ∀ u v : List (Fin k),
      u <+: v → v.length ≤ u.length + L →
      kAryWordComplexity k O v ≤ kAryWordComplexity k O u + C := by
  classical
  have hF :
      PartrecIn {charOracle O}
        (fun xs : List BitString =>
          Part.some (variableRatioConcatBits xs)) :=
    variableRatioConcatBits_computable.computableIn.partrecIn
  obtain ⟨cConcat, hcConcat⟩ :=
    oracle_tuple_bounds_composition O 2
      (fun xs : List BitString => Part.some (variableRatioConcatBits xs)) hF
  let W : Finset (List (Fin k)) :=
    (variableRatioFiniteWordsUpTo k L).toFinset
  let cTail : ℕ :=
    W.sup (fun s => oracleComplexity O (wordBits (Fin k) s))
  refine ⟨cTail + cConcat, ?_⟩
  intro u v huv hlen
  have htake : u = v.take u.length :=
    (List.prefix_iff_eq_take).mp huv
  have hdecomp :
      v = u ++ v.drop u.length := by
    calc
      v = v.take u.length ++ v.drop u.length :=
        (List.take_append_drop u.length v).symm
      _ = u ++ v.drop u.length :=
        congrArg (fun t : List (Fin k) => t ++ v.drop u.length)
          htake.symm
  have htailLen : (v.drop u.length).length ≤ L := by
    simp only [List.length_drop]
    omega
  have htailMem : v.drop u.length ∈ W := by
    simpa only [W, List.mem_toFinset] using
      (variableRatioFiniteWordsUpTo_mem k L (v.drop u.length)).2 htailLen
  have htail :
      oracleComplexity O (wordBits (Fin k) (v.drop u.length)) ≤ cTail := by
    exact Finset.le_sup (f := fun s : List (Fin k) =>
      oracleComplexity O (wordBits (Fin k) s)) htailMem
  have hconcatMem :
      wordBits (Fin k) u ++
          wordBits (Fin k) (v.drop u.length) ∈
        Part.some
          (variableRatioConcatBits
            [wordBits (Fin k) u,
              wordBits (Fin k) (v.drop u.length)]) := by
    simp [variableRatioConcatBits]
  have hconcat :=
    hcConcat
      [wordBits (Fin k) u, wordBits (Fin k) (v.drop u.length)]
      (wordBits (Fin k) u ++
        wordBits (Fin k) (v.drop u.length))
      (by simp) hconcatMem
  have hsum :
      oracleComplexity O
        (wordBits (Fin k) u ++ wordBits (Fin k) (v.drop u.length)) ≤
      oracleComplexity O (wordBits (Fin k) u) +
        oracleComplexity O (wordBits (Fin k) (v.drop u.length)) +
          cConcat := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, variableRatioConcatBits] using hconcat
  change
    oracleComplexity O (wordBits (Fin k) v) ≤
      oracleComplexity O (wordBits (Fin k) u) + (cTail + cConcat)
  rw [hdecomp, variableRatio_wordBits_append]
  omega

private theorem variableRatioCrossing_exists
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) : ∃ r : ℕ, ell < m (r + 1) := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1
      ((Filter.tendsto_atTop.1 hm) (ell + 1))
  exact ⟨N, lt_of_lt_of_le (Nat.lt_succ_self ell)
    (hN (N + 1) (Nat.le_succ N))⟩

private def variableRatioCrossing
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (ell : ℕ) : ℕ :=
  Nat.find (variableRatioCrossing_exists m hm ell)

private theorem variableRatioCrossing_next
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (ell : ℕ) :
    ell < m (variableRatioCrossing m hm ell + 1) :=
  Nat.find_spec (variableRatioCrossing_exists m hm ell)

private theorem variableRatioCrossing_previous
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) (hell : m 0 ≤ ell) :
    m (variableRatioCrossing m hm ell) ≤ ell := by
  classical
  let r := variableRatioCrossing m hm ell
  by_cases hr : r = 0
  · simpa only [r, hr] using hell
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hprev_idx : r - 1 < r := by omega
    have hprev_find :
        r - 1 < Nat.find (variableRatioCrossing_exists m hm ell) := by
      change r - 1 < r
      exact hprev_idx
    have hprev :
        ¬ ell < m ((r - 1) + 1) :=
      Nat.find_min (variableRatioCrossing_exists m hm ell) hprev_find
    have heq : (r - 1) + 1 = r := Nat.sub_add_cancel hrpos
    exact not_lt.mp (by simpa only [heq] using hprev)

private theorem variableRatioCrossing_tendsto
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hmono : Monotone m) :
    Tendsto (variableRatioCrossing m hm) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  filter_upwards [eventually_ge_atTop (m R)] with ell hell
  by_contra hbad
  have hlt : variableRatioCrossing m hm ell < R :=
    Nat.lt_of_not_ge hbad
  have hstep : variableRatioCrossing m hm ell + 1 ≤ R := hlt
  have hle :
      m (variableRatioCrossing m hm ell + 1) ≤ m R :=
    hmono hstep
  have hcross := variableRatioCrossing_next m hm ell
  omega

private theorem variableRatio_limsup_comp_le
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hmono : Monotone m) (f : ℕ → ℝ≥0∞) :
    limsup (fun ell => f (variableRatioCrossing m hm ell)) atTop ≤
      limsup f atTop := by
  have h :
      limsup (f ∘ variableRatioCrossing m hm) atTop ≤
        limsup f atTop :=
    (variableRatioCrossing_tendsto m hm hmono).limsup_comp_le_limsup
      (u := f) (by isBoundedDefault) (by isBoundedDefault)
  simpa only [Function.comp_def] using h

/-- Sampling along any index sequence tending to infinity
cannot decrease the lower limit of a normalized complexity rate.
Lutz–Mayordomo (2008), equation (4.21), subsequence inequality. -/
theorem variableRatio_liminf_all_le_stopping
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (a b : ℕ → ℝ) :
    liminf (fun n => ENNReal.ofReal (a n / b n)) atTop ≤
      liminf (fun r => ENNReal.ofReal (a (m r) / b (m r))) atTop := by
  exact hm.liminf_le_liminf_comp

/-- A bounded-gap stopping sequence preserves the upper normalized
weighted complexity rate under a one-sided upper increment bound.
The denominator is positive, monotone and divergent.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.21). -/
theorem variableRatio_limsup_stop_transfer
    (m : ℕ → ℕ) (L : ℕ)
    (hm : Tendsto m atTop atTop)
    (hgap : EqualRatioBoundedGaps m L)
    (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n)
    (hbpos : ∀ n, 0 < b n)
    (hbmono : Monotone b)
    (hbtop : Tendsto b atTop atTop)
    (hinc : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      a ell ≤ a (m r) + C) :
    limsup (fun r => ENNReal.ofReal (a (m r) / b (m r))) atTop =
      limsup (fun n => ENNReal.ofReal (a n / b n)) atTop := by
  have hmono : Monotone m :=
    equalRatioBoundedGaps_monotone hgap
  have hcross :
      Tendsto (variableRatioCrossing m hm) atTop atTop :=
    variableRatioCrossing_tendsto m hm hmono
  have hbcross :
      Tendsto
        (fun ell => b (m (variableRatioCrossing m hm ell)))
          atTop atTop :=
    hbtop.comp (hm.comp hcross)
  have hinv :
      Tendsto
        (fun ell => (b (m (variableRatioCrossing m hm ell)))⁻¹)
          atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hbcross
  have herrorReal :
      Tendsto
        (fun ell => C / b (m (variableRatioCrossing m hm ell)))
          atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := C)).mul hinv
  have herror :
      Tendsto
        (fun ell => ENNReal.ofReal
          (C / b (m (variableRatioCrossing m hm ell))))
          atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal herrorReal
  have hnear :
      ∀ᶠ ell : ℕ in atTop,
        ENNReal.ofReal (a ell / b ell) ≤
          ENNReal.ofReal
            (a (m (variableRatioCrossing m hm ell)) /
              b (m (variableRatioCrossing m hm ell))) +
          ENNReal.ofReal
            (C / b (m (variableRatioCrossing m hm ell))) := by
    filter_upwards [eventually_ge_atTop (m 0)] with ell hell
    let r := variableRatioCrossing m hm ell
    have hprev : m r ≤ ell :=
      variableRatioCrossing_previous m hm ell hell
    have hnext : ell < m (r + 1) :=
      variableRatioCrossing_next m hm ell
    have hnum : a ell ≤ a (m r) + C :=
      hinc r ell hprev hnext
    have hdenle : b (m r) ≤ b ell :=
      hbmono hprev
    have hfirst :
        a ell / b ell ≤ (a (m r) + C) / b ell :=
      div_le_div_of_nonneg_right hnum (hbpos ell).le
    have hsecond :
        (a (m r) + C) / b ell ≤
          (a (m r) + C) / b (m r) :=
      div_le_div_of_nonneg_left
        (add_nonneg (ha (m r)) hC)
        (hbpos (m r)) hdenle
    have hreal :
        a ell / b ell ≤
          a (m r) / b (m r) + C / b (m r) := by
      calc
        a ell / b ell ≤ (a (m r) + C) / b ell := hfirst
        _ ≤ (a (m r) + C) / b (m r) := hsecond
        _ = a (m r) / b (m r) + C / b (m r) := by ring
    have hbaseNonneg : 0 ≤ a (m r) / b (m r) :=
      div_nonneg (ha (m r)) (hbpos (m r)).le
    have herrorNonneg : 0 ≤ C / b (m r) :=
      div_nonneg hC (hbpos (m r)).le
    calc
      ENNReal.ofReal (a ell / b ell) ≤
          ENNReal.ofReal
            (a (m r) / b (m r) + C / b (m r)) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (a (m r) / b (m r)) +
            ENNReal.ofReal (C / b (m r)) :=
        ENNReal.ofReal_add hbaseNonneg herrorNonneg
  apply le_antisymm
  · exact hm.limsup_comp_le_limsup
      (u := fun n : ℕ => ENNReal.ofReal (a n / b n))
      (by isBoundedDefault) (by isBoundedDefault)
  · calc
      limsup (fun ell => ENNReal.ofReal (a ell / b ell)) atTop ≤
          limsup (fun ell =>
            ENNReal.ofReal
              (a (m (variableRatioCrossing m hm ell)) /
                b (m (variableRatioCrossing m hm ell))) +
            ENNReal.ofReal
              (C / b (m (variableRatioCrossing m hm ell)))) atTop :=
        Filter.limsup_le_limsup hnear
          (by isBoundedDefault) (by isBoundedDefault)
      _ = limsup (fun ell =>
            ENNReal.ofReal
              (a (m (variableRatioCrossing m hm ell)) /
                b (m (variableRatioCrossing m hm ell)))) atTop := by
        exact ENNReal.limsup_add_of_right_tendsto_zero herror
          (fun ell => ENNReal.ofReal
            (a (m (variableRatioCrossing m hm ell)) /
              b (m (variableRatioCrossing m hm ell))))
      _ ≤ limsup (fun r =>
            ENNReal.ofReal (a (m r) / b (m r))) atTop :=
        variableRatio_limsup_comp_le m hm hmono
          (fun r => ENNReal.ofReal (a (m r) / b (m r)))

end

end Kolmogorov.PointToSet
