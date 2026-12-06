/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetHausdorff
import EffectiveDimension.Projections.OptimalHausdorffOracle
import EffectiveDimension.Euclidean.PointChainRule
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure of optimal Hausdorff oracles for Stull's set

Two source intervals retained in a later splice have almost maximal joint
complexity: the copied interval comes from an earlier random source and
the fresh interval comes from the later source random relative to all
earlier data. The auxiliary oracle supplies the copied source, producing
an asymptotic loss of one minus the prescribed slope on infinitely many
assigned block endpoints. Earlier and current stages have zero joined
point dimension. These alternatives contradict Stull's optimality
criterion, and the result is packaged under the explicit CH hypothesis.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 18 and 20 and Definition 3.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem stullBinaryPrefix_interval_eq
    (u v : ℕ → Bool) (p r : ℕ) (hpr : p ≤ r)
    (hbits : ∀ i : ℕ, p ≤ i → i < r → u i = v i) :
    (binaryPrefix u r).drop p = (binaryPrefix v r).drop p := by
  have h := stullCopiedPrefix_eq u v p r hpr hbits
  have hdrop := congrArg (fun t : BitString => t.drop p) h
  change (binaryPrefix u r).drop p =
    (binaryPrefix u p ++ (binaryPrefix v r).drop p).drop p at hdrop
  rw [List.drop_left' (by simp only [binaryPrefix_length])] at hdrop
  exact hdrop

private def stullIntervalPairWords (xs : List BitString) : BitString :=
  pairCode ((xs.getD 0 []).drop (decodeBits (xs.getD 1 [])))
    (((xs.getD 0 []).take (decodeBits (xs.getD 1 []))).drop
      (decodeBits (xs.getD 2 [])))

private theorem stullIntervalPairWords_computable :
    Computable stullIntervalPairWords := by
  have hword := ((Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const 0)).to_comp
  have ha := decodeBits_computable.comp
    (((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 1)).to_comp)
  have hp := decodeBits_computable.comp
    (((Primrec.list_getD ([] : BitString)).comp
      Primrec.id (Primrec.const 2)).to_comp)
  have hleft := Primrec.list_drop.to_comp.comp ha hword
  have htake := Primrec.list_take.to_comp.comp ha hword
  have hright := Primrec.list_drop.to_comp.comp hp htake
  have h := pairCode_computable.comp (hleft.pair hright)
  exact h.of_eq fun _ => rfl

/-- Extracting the copied and fresh intervals costs only logarithmic
endpoint information. Stull, Lemma 20. -/
theorem stullIntervalPair_complexity (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : BitString) (p a b : ℕ),
      p ≤ b → a ≤ b →
      (oracleComplexity A
        (pairCode (v.drop a) ((v.take a).drop p)) : ℝ) ≤
        (oracleComplexity A v : ℝ) +
          4 * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨ccompose, hcompose⟩ := oracle_tuple_bounds_composition A 3
    (fun xs => Part.some (stullIntervalPairWords xs))
    stullIntervalPairWords_computable.partrecIn
  obtain ⟨clog, hlog⟩ := oracleNatComplexity_log_bound A
  refine ⟨2 * |clog| + (ccompose : ℝ), by positivity, ?_⟩
  intro v p a b hpb hab
  have heq : stullIntervalPairWords [v, natBits a, natBits p] =
      pairCode (v.drop a) ((v.take a).drop p) := by
    simp [stullIntervalPairWords, natBits, decodeBits_natBits]
  have hc := hcompose [v, natBits a, natBits p]
    (stullIntervalPairWords [v, natBits a, natBits p])
    (by simp) (Part.mem_some _)
  rw [heq] at hc
  have hr :
      (oracleComplexity A
        (pairCode (v.drop a) ((v.take a).drop p)) : ℝ) ≤
        (oracleComplexity A v : ℝ) +
          (oracleNatComplexity A a : ℝ) +
          (oracleNatComplexity A p : ℝ) + (ccompose : ℝ) := by
    have hc' := hc
    simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero,
      Nat.add_assoc] at hc'
    have hnat : oracleComplexity A (pairCode (v.drop a) ((v.take a).drop p)) ≤
        oracleComplexity A v + oracleNatComplexity A a +
          oracleNatComplexity A p + ccompose := by
      unfold oracleNatComplexity
      omega
    exact_mod_cast hnat
  have ha := hlog a
  have hp := hlog p
  have hla : Real.logb 2 ((a : ℝ) + 1) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (show a + 1 ≤ b + 2 by omega)
  have hlp : Real.logb 2 ((p : ℝ) + 1) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (show p + 1 ≤ b + 2 by omega)
  linarith only [hr, ha, hp, hla, hlp, le_abs_self clog]

/-- Two intervals from successive random sources retain their combined
length as joint complexity. Stull, Lemma 20. -/
theorem stullRelativeRandom_twoIntervals_lower
    (A R : Set ℕ) (x z : EuclideanSpace ℝ (Fin 1))
    (hx : IsRelativePrefixRandom A x)
    (hz : IsRelativePrefixRandom R z)
    (hAR : charOracle A ≤ᵀ charOracle R)
    (hxcomp : ComputableIn {charOracle R}
      (fun r => binaryPrefix (signedBinaryBit (x 0)) r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p a b : ℕ, p ≤ a → a ≤ b →
      (b : ℝ) - (p : ℝ) - C * Real.logb 2 ((b : ℝ) + 2) - C ≤
        (oracleComplexity A (pairCode
          ((binaryPrefix (signedBinaryBit (x 0)) b).drop a)
          ((binaryPrefix (signedBinaryBit (z 0)) a).drop p)) : ℝ) := by
  obtain ⟨cx, hcx, hxlower⟩ := stullRelativeRandom_interval_lower A x hx
  obtain ⟨cz, hcz, hzlower⟩ := stullRelativeRandom_interval_lower R z hz
  obtain ⟨cprior, hcprior, hprior⟩ := stullComputablePrefix_interval_upper R
    (fun r => binaryPrefix (signedBinaryBit (x 0)) r) hxcomp
  obtain ⟨ccondition, hcondition⟩ := stullConditionalOracle_cost A R hAR
  obtain ⟨cchain, hchain⟩ := oracle_string_chain_quantitative A
  obtain ⟨clog, hclog, hlog⟩ := stullWordComplexity_log_bound A
  let C : ℝ := cx + cz + 6 + cprior + (ccondition : ℝ) +
    2 * clog + |cchain|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro p a b hpa hab
  let W : BitString := (binaryPrefix (signedBinaryBit (x 0)) b).drop a
  let V : BitString := (binaryPrefix (signedBinaryBit (z 0)) a).drop p
  have hfirst := hxlower a b hab
  have hsecond := hzlower p a hpa
  have hlogab : Real.logb 2 ((a : ℝ) + 2) ≤
      Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (Nat.add_le_add_right hab 2)
  have hscaleZ := mul_le_mul_of_nonneg_left hlogab hcz
  have hsecond' : (a : ℝ) - (p : ℝ) -
      cz * Real.logb 2 ((b : ℝ) + 2) - cz ≤
      (oracleComplexity R V : ℝ) := by
    dsimp only [V]
    linarith only [hsecond, hscaleZ]
  have hprior' : (oracleComplexity R W : ℝ) ≤
      4 * Real.logb 2 ((b : ℝ) + 2) + cprior := hprior a b hab
  have hcondition' : (oracleComplexity R V : ℝ) ≤
      (oraclePrefixComplexityNat A V W : ℝ) +
        (oracleComplexity R W : ℝ) + (ccondition : ℝ) := by
    exact_mod_cast hcondition V W
  have hchain' := (hchain W V).2
  have hWlength : W.length ≤ b := by
    dsimp only [W]
    rw [List.length_drop, binaryPrefix_length]
    omega
  have hlog' := hlog W b hWlength
  have hL : 0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hcoeff : cx + cz + 6 ≤ C := by
    dsimp only [C]
    linarith only [hcprior, Nat.cast_nonneg (α := ℝ) ccondition,
      hclog, abs_nonneg cchain]
  have hconst : cx + cz + cprior + (ccondition : ℝ) +
      2 * clog + cchain ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cchain]
  have hscale := mul_le_mul_of_nonneg_right hcoeff hL
  change (b : ℝ) - (p : ℝ) -
    C * Real.logb 2 ((b : ℝ) + 2) - C ≤
      (oracleComplexity A (pairCode W V) : ℝ)
  linarith only [hfirst, hsecond', hprior', hcondition',
    hchain', hlog', hscale, hconst]

/-- A canonical splice containing the two retained source intervals has
almost maximal precision complexity at the copied endpoint.
Stull, Lemma 20. -/
theorem stullRelativeRandom_spliced_precision_lower
    (A R : Set ℕ) (x z : EuclideanSpace ℝ (Fin 1))
    (hx : IsRelativePrefixRandom A x)
    (hz : IsRelativePrefixRandom R z)
    (hAR : charOracle A ≤ᵀ charOracle R)
    (hxcomp : ComputableIn {charOracle R}
      (fun r => binaryPrefix (signedBinaryBit (x 0)) r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p a b : ℕ) (w : ℕ → Bool),
      p ≤ a → a ≤ b → 1 ≤ b → HasCanonicalBinaryExpansion w →
      (∀ i : ℕ, a ≤ i → i < b → w i = signedBinaryBit (x 0) i) →
      (∀ i : ℕ, p ≤ i → i < a → w i = signedBinaryBit (z 0) i) →
      (b : ℝ) - (p : ℝ) - C * Real.logb 2 ((b : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (binaryReal w)) (dyadicRadius b) : ℝ) := by
  obtain ⟨cjoint, hcjoint, hjoint⟩ :=
    stullRelativeRandom_twoIntervals_lower A R x z hx hz hAR hxcomp
  obtain ⟨cextract, hcextract, hextract⟩ := stullIntervalPair_complexity A
  obtain ⟨cgrid, hcgrid, hgrid⟩ := stullBinaryPrefix_precision_equiv A
  let C : ℝ := cjoint + cgrid + 4 + cextract
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro p a b w hpa hab hb hw hcopy hfresh
  have hcopied := stullBinaryPrefix_interval_eq w
    (signedBinaryBit (x 0)) a b hab hcopy
  have hfreshWord := stullBinaryPrefix_interval_eq w
    (signedBinaryBit (z 0)) p a hpa hfresh
  have htake : (binaryPrefix w b).take a = binaryPrefix w a := by
    unfold binaryPrefix
    rw [← List.map_take, List.take_range, Nat.min_eq_left hab]
  have hcost := hextract (binaryPrefix w b) p a b (hpa.trans hab) hab
  rw [htake, hcopied, hfreshWord] at hcost
  have hlower := hjoint p a b hpa hab
  have hgridUpper := (abs_le.mp (hgrid w hw b hb)).2
  have hL : 0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hcoeff : cjoint + cgrid + 4 ≤ C := by
    dsimp only [C]
    linarith only [hcextract]
  have hconst : cjoint + cgrid + cextract ≤ C := by
    dsimp only [C]
    linarith
  have hscale := mul_le_mul_of_nonneg_right hcoeff hL
  linarith only [hcost, hlower, hgridUpper, hscale, hconst]

/-- Endpoint bounds with one sublinear error force cofinally many strict
failures of every smaller retention slope. Stull, Definition 3. -/
theorem stullPrecisionLoss_frequently
    {Z : Type*} [MetricSpace Z] (P : Presentation Z)
    (A B : Set ℕ) (x : Z)
    (a b : ℕ → ℕ) (e : ℕ → ℝ) (s ε : ℝ)
    (hb : Tendsto b atTop atTop)
    (hratio : Tendsto (fun j =>
      (a j : ℝ) / (b j : ℝ)) atTop (𝓝 s))
    (herror : Tendsto (fun j => e j / (b j : ℝ)) atTop (𝓝 0))
    (hε : ε < 1 - s)
    (hlower : ∀ j, (b j : ℝ) - e j ≤
      (precisionComplexityNat P A x (dyadicRadius (b j)) : ℝ))
    (hupper : ∀ j,
      (precisionComplexityNat P B x (dyadicRadius (b j)) : ℝ) ≤
        (a j : ℝ) + e j) :
    ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat P B x (dyadicRadius r) : ℝ) +
        ε * (r : ℝ) <
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ) := by
  have hrate : Tendsto (fun j =>
      (a j : ℝ) / (b j : ℝ) +
        2 * (e j / (b j : ℝ)) + ε) atTop (𝓝 (s + ε)) := by
    simpa using (hratio.add (herror.const_mul 2)).add_const ε
  have hlt : ∀ᶠ j : ℕ in atTop,
      (a j : ℝ) / (b j : ℝ) +
        2 * (e j / (b j : ℝ)) + ε < 1 :=
    hrate.eventually (gt_mem_nhds (by linarith : s + ε < 1))
  have hdrop : ∀ᶠ j : ℕ in atTop,
      (precisionComplexityNat P B x (dyadicRadius (b j)) : ℝ) +
        ε * (b j : ℝ) <
      (precisionComplexityNat P A x (dyadicRadius (b j)) : ℝ) := by
    filter_upwards [hlt, hb.eventually (eventually_ge_atTop 1)] with j hj hjpos
    have hpos : (0 : ℝ) < (b j : ℝ) := by
      exact_mod_cast (show 0 < b j by omega)
    have heq : ((a j : ℝ) + 2 * e j + ε * (b j : ℝ)) /
        (b j : ℝ) =
        (a j : ℝ) / (b j : ℝ) +
          2 * (e j / (b j : ℝ)) + ε := by
      field_simp [hpos.ne']
    have hquot : ((a j : ℝ) + 2 * e j + ε * (b j : ℝ)) /
        (b j : ℝ) < 1 := by
      rw [heq]
      exact hj
    have hscaled : (a j : ℝ) + 2 * e j + ε * (b j : ℝ) <
        (b j : ℝ) := by
      simpa only [one_mul] using (div_lt_iff₀ hpos).mp hquot
    linarith only [hlower j, hupper j, hscaled]
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j, hj, hNj⟩ :=
    (hdrop.and (hb.eventually (eventually_ge_atTop N))).exists
  exact ⟨b j, hNj, hj⟩

/-- Exact copied and fresh intervals force infinitely many precision
losses after an oracle supplies the copied source. Stull, Lemma 20. -/
theorem stullRelativeRandom_spliced_precisionLoss
    (A R B : Set ℕ) (x z : EuclideanSpace ℝ (Fin 1))
    (hx : IsRelativePrefixRandom A x)
    (hz : IsRelativePrefixRandom R z)
    (hAR : charOracle A ≤ᵀ charOracle R)
    (hxR : ComputableIn {charOracle R}
      (fun r => binaryPrefix (signedBinaryBit (x 0)) r))
    (hxB : ComputableIn {charOracle B}
      (fun r => binaryPrefix (signedBinaryBit (x 0)) r))
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (p a b : ℕ → ℕ) (s ε : ℝ)
    (hb : Tendsto b atTop atTop)
    (hratio : Tendsto (fun j => (a j : ℝ) / (b j : ℝ)) atTop (𝓝 s))
    (hprevious : Tendsto (fun j => (p j : ℝ) / (b j : ℝ)) atTop (𝓝 0))
    (hbounds : ∀ j, p j ≤ a j ∧ a j ≤ b j ∧ 1 ≤ b j)
    (hcopy : ∀ j i, a j ≤ i → i < b j →
      w i = signedBinaryBit (x 0) i)
    (hfresh : ∀ j i, p j ≤ i → i < a j →
      w i = signedBinaryBit (z 0) i)
    (hε : ε < 1 - s) :
    ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) +
          ε * (r : ℝ) <
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) := by
  obtain ⟨cl, hcl, hl⟩ :=
    stullRelativeRandom_spliced_precision_lower A R x z hx hz hAR hxR
  obtain ⟨cu, hcu, hu⟩ :=
    stullCopiedBlock_precision_upper B (signedBinaryBit (x 0)) hxB
  let C : ℝ := cl + cu
  have hLog (j : ℕ) : 0 ≤ Real.logb 2 ((b j : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have h := Nat.cast_nonneg (α := ℝ) (b j)
    linarith
  have herror : Tendsto (fun j =>
      ((p j : ℝ) + C * Real.logb 2 ((b j : ℝ) + 2) + C) /
        (b j : ℝ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun j : ℕ =>
        (p j : ℝ) / (b j : ℝ) +
          C * (Real.logb 2 ((b j : ℝ) + 2) / (b j : ℝ)) +
          C / (b j : ℝ)) atTop (𝓝 0) := by
      have h := (hprevious.add
          ((stullCopiedBlock_logarithm_tendsto_zero.comp hb).const_mul C)).add
          ((tendsto_const_div_atTop_nhds_zero_nat C).comp hb)
      have h0 : (0 : ℝ) + C * 0 + 0 = 0 := by ring
      rw [h0] at h
      simpa only [Function.comp_def] using h
    have hEq : (fun j : ℕ =>
        ((p j : ℝ) + C * Real.logb 2 ((b j : ℝ) + 2) + C) /
          (b j : ℝ)) =
        (fun j : ℕ =>
          (p j : ℝ) / (b j : ℝ) +
            C * (Real.logb 2 ((b j : ℝ) + 2) / (b j : ℝ)) +
            C / (b j : ℝ)) := by
      funext j
      ring
    rw [hEq]
    exact hsum
  refine stullPrecisionLoss_frequently (euclideanPresentation 1) A B
    (euclideanOne (binaryReal w)) a b
    (fun j => (p j : ℝ) + C * Real.logb 2 ((b j : ℝ) + 2) + C)
    s ε hb hratio herror hε ?_ ?_
  · intro j
    have h := hl (p j) (a j) (b j) w (hbounds j).1
      (hbounds j).2.1 (hbounds j).2.2 hw (hcopy j) (hfresh j)
    have hmul := mul_nonneg hcu (hLog j)
    dsimp only [C]
    nlinarith only [h, hmul, hcu]
  · intro j
    have h := hu w hw (a j) (b j) (hbounds j).2.2
      (hbounds j).2.1 (hcopy j)
    have hmul := mul_nonneg hcl (hLog j)
    dsimp only [C]
    nlinarith only [h, hmul, hcl,
      Nat.cast_nonneg (α := ℝ) (p j)]

/-- Every later construction point has infinitely many copied endpoints
where joining the candidate-stage auxiliary oracle causes a linear
precision-complexity loss. Stull, Lemma 20. -/
theorem stullConstructionPoint_precisionLoss_later {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ))
    (A B : Set ℕ) (hAB : O.r A B)
    (ε : ℝ) (hε : ε < 1 - s) :
    ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
        (stullConstructionPoint s O B) (dyadicRadius r) : ℝ) +
          ε * (r : ℝ) <
      (precisionComplexityNat (euclideanPresentation 1) A
        (stullConstructionPoint s O B) (dyadicRadius r) : ℝ) := by
  let b : {C : Set ℕ // O.r C B} := ⟨A, hAB⟩
  have hAR := stullRandomnessOracle_computes_prior O
    (fun C : Set ℕ => C) (stullConstructionSource O) B A hAB
  have hxR : ComputableIn
      {charOracle (stullRandomnessOracle O (fun C : Set ℕ => C)
        (stullConstructionSource O) B)}
      (fun r => binaryPrefix
        (signedBinaryBit (stullConstructionSource O A 0)) r) := by
    apply stullBitOracle_prefix_computableIn
    simpa only [stullBitOracle_source] using
      stullRandomnessOracle_computes_source O
        (fun C : Set ℕ => C) (stullConstructionSource O) B A hAB
  simpa only [stullConstructionPoint, stullConstructionReal,
    stullConstructionStream, b] using
    stullRelativeRandom_spliced_precisionLoss A
      (stullRandomnessOracle O (fun C : Set ℕ => C)
        (stullConstructionSource O) B)
      (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
      (stullConstructionSource O A) (stullConstructionSource O B)
      (stullConstructionSource_random_current O A)
      (stullConstructionSource_random O B) hAR hxR
      (stullConstructionAuxiliaryOracle_sourcePrefix_computable_join
        s O A A)
      (stullConstructionStream s O B)
      (stullConstructionStream_canonical hs hsone O B)
      (stullAssignedPreviousEnd s O B b)
      (stullAssignedBlockStart s O B b)
      (stullAssignedBlockEnd s O B b) s ε
      (stullAssignedBlockEnd_tendsto hs hsone O B b)
      (stullAssignedBlock_ratio_tendsto hs hsone O B b)
      (stullAssignedPreviousEnd_end_ratio_tendsto hs hsone O B b)
      (fun j => ⟨stullPreviousBlockEnd_le_start hs hsone
          (stullAssignedBlockIndex O B b j),
        stullBlockStart_le_end hs hsone
          (stullAssignedBlockIndex O B b j),
        (stullBlockEnd_two_le hs hsone
          (stullAssignedBlockIndex O B b j)).trans' (by norm_num)⟩)
      (fun j i hleft hright =>
        stullAssignedBlock_copy hs hsone O
          (stullConstructionSource O) B b j i hleft hright)
      (fun j i hleft hright =>
        stullSplicedBits_fresh_before_block hs hsone O
          (stullConstructionSource O) B
          (stullAssignedBlockIndex O B b j) i hleft hright)
      hε

/-- No oracle is an optimal Hausdorff oracle for Stull's constructed set.
Stull, Lemma 20. -/
theorem stullSet_not_optimalHausdorffOracle {s : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (O : CountablePredecessorOrder (Set ℕ)) (A : Set ℕ) :
    ¬ OptimalHausdorffOracle realPresentation
      (stullSet s O stullRelativeChoices) A := by
  intro hOptimal
  let ε : ℝ := min s (1 - s) / 4
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  have hεs : ε < s := by
    have hmin := min_le_left s (1 - s)
    dsimp only [ε]
    linarith
  have hεloss : 2 * ε < 1 - s := by
    have hmin := min_le_right s (1 - s)
    dsimp only [ε]
    linarith
  obtain ⟨x, hx, hdim, hretain⟩ := hOptimal.2
    (stullConstructionAuxiliaryOracle s O A) ε hε
  rw [stullSet_eq_range] at hx
  rcases hx with ⟨B, rfl⟩
  let : IsWellOrder (Set ℕ) O.r := O.isWellOrder
  let : LinearOrder (Set ℕ) := IsWellOrder.linearOrder O.r
  rcases lt_trichotomy B A with hBA | hBA | hAB
  · have hzero := stullConstructionAuxiliaryOracle_prior_dimension_zero
      s O A A B hBA
    have hzeroReal :
        (staticPointDimensions realPresentation
          (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
          (stullConstructionReal s O B)).1 = 0 := by
      rw [stullConstructionReal_dimensions]
      exact hzero
    rw [stullSet_hausdorffDimension hs hsone O,
      hzeroReal, zero_add] at hdim
    exact (not_le_of_gt
      ((ENNReal.ofReal_lt_ofReal_iff hs).2 hεs)) hdim
  · subst B
    have hzero := stullConstructionAuxiliaryOracle_current_dimension_zero
      hs hsone O A A
    have hzeroReal :
        (staticPointDimensions realPresentation
          (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
          (stullConstructionReal s O A)).1 = 0 := by
      rw [stullConstructionReal_dimensions]
      exact hzero
    rw [stullSet_hausdorffDimension hs hsone O,
      hzeroReal, zero_add] at hdim
    exact (not_le_of_gt
      ((ENNReal.ofReal_lt_ofReal_iff hs).2 hεs)) hdim
  · have hfrequent := stullConstructionPoint_precisionLoss_later
      hs hsone O A B hAB (2 * ε) hεloss
    obtain ⟨cA, hAequiv⟩ :=
      precisionComplexityNat_real_euclideanOne_equiv A
    obtain ⟨cJoin, hJoinEquiv⟩ :=
      precisionComplexityNat_real_euclideanOne_equiv
        (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
    obtain ⟨N, hN⟩ := exists_nat_gt
      (((cA : ℝ) + (cJoin : ℝ)) / ε)
    have hEuclidean : ∀ᶠ r : ℕ in atTop,
        (precisionComplexityNat (euclideanPresentation 1) A
          (stullConstructionPoint s O B) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1)
          (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
          (stullConstructionPoint s O B) (dyadicRadius r) : ℝ) +
          2 * ε * (r : ℝ) := by
      filter_upwards [hretain, eventually_ge_atTop N] with r hr hNr
      have hNrReal : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hNr
      have hconst : (cA : ℝ) + (cJoin : ℝ) ≤ ε * (r : ℝ) := by
        have hεN : ((cA : ℝ) + (cJoin : ℝ)) / ε < (N : ℝ) := hN
        have hproduct : (cA : ℝ) + (cJoin : ℝ) < (N : ℝ) * ε :=
          (div_lt_iff₀ hε).mp hεN
        have hscale : ε * (N : ℝ) ≤ ε * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hNrReal hε.le
        calc
          (cA : ℝ) + (cJoin : ℝ) ≤ (N : ℝ) * ε :=
            hproduct.le
          _ = ε * (N : ℝ) := by ring
          _ ≤ ε * (r : ℝ) := hscale
      have hAcast :
          (precisionComplexityNat (euclideanPresentation 1) A
            (stullConstructionPoint s O B) (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat realPresentation A
            (stullConstructionReal s O B) (dyadicRadius r) : ℝ) +
            (cA : ℝ) := by
        exact_mod_cast (hAequiv (stullConstructionReal s O B) r).2
      have hJoinCast :
          (precisionComplexityNat realPresentation
            (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
            (stullConstructionReal s O B) (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (oracleJoin A (stullConstructionAuxiliaryOracle s O A))
            (stullConstructionPoint s O B) (dyadicRadius r) : ℝ) +
            (cJoin : ℝ) := by
        exact_mod_cast (hJoinEquiv (stullConstructionReal s O B) r).1
      nlinarith only [hr, hAcast, hJoinCast, hconst]
    obtain ⟨r, hloss, hupper⟩ :=
      (hfrequent.and_eventually hEuclidean).exists
    exact (not_lt_of_ge hupper) hloss

/-- Under CH, every slope strictly between zero and one is realized by a
nonempty bounded real set of that Hausdorff dimension having no optimal
Hausdorff oracle. Stull, Lemma 18. -/
theorem exists_stullSet_withoutOptimalOracle_of_CH
    (CH : Cardinal.mk ℝ = Cardinal.aleph 1)
    (s : ℝ) (hs : 0 < s) (hsone : s < 1) :
    ∃ E : Set ℝ, E.Nonempty ∧ E ⊆ Set.Icc (0 : ℝ) 1 ∧
      _root_.dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ, ¬ OptimalHausdorffOracle realPresentation E A := by
  obtain ⟨O⟩ := countablePredecessorOrder_sets_of_CH CH
  refine ⟨stullSet s O stullRelativeChoices,
    stullSet_nonempty s O stullRelativeChoices,
    stullSet_subset_Icc s O stullRelativeChoices,
    stullSet_hausdorffDimension hs hsone O, ?_⟩
  intro A
  exact stullSet_not_optimalHausdorffOracle hs hsone O A

end Kolmogorov.PointToSet
