/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.Oracle.Joins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conditional precision information and a joined point oracle

For the join of a base oracle with the Cauchy-name oracle of a
condition point, the oracle can compute one admissible rational
condition centre from the requested precision. The maximum over
condition centres in finite-condition complexity dominates the
minimum at this chosen centre.

References: Lutz–Lutz (2018), Theorem 3 and Section 4;
Lutz–Stull (2020), Lemmas 2.6 and 3.3.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

noncomputable section

/-- Simulation of a conditional prefix program when a stronger oracle
computes its finite condition from the supplied input.
Lutz–Lutz (2018), Theorem 3 and Appendix A. -/
private theorem oracle_prefix_conditional_simulation
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B)
    (f : BitString → BitString)
    (hf : ComputableIn {charOracle B} f) :
    ∃ c : ℕ, ∀ w t : BitString,
      oraclePrefixComplexityNat B w t ≤
        oraclePrefixComplexityNat A w (f t) + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pr => U (pr.1, f pr.2)
  have hUA := exists_optimalOraclePrefix_spec A
  have hUB := exists_optimalOraclePrefix_spec B
  have hUAinB : IsDecompressorIn (charOracle B) U := by
    unfold IsDecompressorIn
    apply RecursiveIn.subst hUA.1
    intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst hg
    exact hAB
  have hUrecB : PartrecIn {charOracle B} U :=
    (isDecompressorIn_iff_partrecIn (charOracle B) U).mp hUAinB
  have hfirst : ComputableIn {charOracle B}
      (fun pr : BitString × BitString => pr.1) :=
    ComputableIn.fst
  have hsecond : ComputableIn {charOracle B}
      (fun pr : BitString × BitString => pr.2) :=
    ComputableIn.snd
  have hargs : ComputableIn {charOracle B}
      (fun pr : BitString × BitString => (pr.1, f pr.2)) := by
    have h := hfirst.pair (hf.comp hsecond)
    exact h.of_eq (fun _ => rfl)
  have hDrec : PartrecIn {charOracle B} D :=
    hUrecB.comp hargs
  have hDdec : IsDecompressorIn (charOracle B) D :=
    (isDecompressorIn_iff_partrecIn (charOracle B) D).mpr hDrec
  have hDprefix : IsPrefixMachine D := by
    intro t p hp q hq hpre
    change (U (p, f t)).Dom at hp
    change (U (q, f t)).Dom at hq
    exact hUA.2.1 (f t) hp hq hpre
  obtain ⟨c, hc⟩ := hUB.2.2 D hDdec hDprefix
  refine ⟨c, ?_⟩
  intro w t
  have hKP :
      KP (optimalOraclePrefix B) w t ≤
        KP U w (f t) + (c : ENat) := by
    calc
      KP (optimalOraclePrefix B) w t ≤
          KP D w t + (c : ENat) := hc w t
      _ ≤ KP U w (f t) + (c : ENat) := by
        gcongr
        apply sInf_le_sInf
        rintro n ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
  have hNat :
      (oraclePrefixComplexityNat B w t : ENat) ≤
        (oraclePrefixComplexityNat A w (f t) : ENat) +
          (c : ENat) := by
    rw [oraclePrefixComplexity_coe B w t,
      oraclePrefixComplexity_coe A w (f t)]
    exact hKP
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hNat)

/-- The Cauchy-name index of a planar point is computable from the
join of any oracle with that point's name oracle.
Lutz–Lutz (2018), Section 4, point-oracle representation. -/
private theorem pointOracle_join_name_computable
    (A : Set ℕ) (x : PlanePoint) :
    ComputableIn {charOracle (oracleJoin A (pointOracle x))}
      (euclideanPointIndex x) := by
  have hright :
      charOracle (pointOracle x) ≤ᵀ
        charOracle (oracleJoin A (pointOracle x)) :=
    oracle_joins_right A (pointOracle x)
  exact RecursiveIn.subst (euclideanPointIndex_computableIn x)
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hright)

/-- Given a precision parameter and arbitrary finite advice, decode
the canonical rational centre named by the point oracle and pair its
code with the advice. Lutz–Lutz (2018), Section 4. -/
private def pointOracle_join_condition_code
    (x : PlanePoint) (t : BitString) : BitString :=
  pairCode
    (natBits (euclideanCanonicalIndex 2
      (euclideanPointIndex x (decodeBits (decodeFirst t)))))
    (decodeSecond t)

/-- The finite-condition code obtained from the point-oracle name
is computable uniformly in the precision and advice word.
Lutz–Lutz (2018), Section 4, effective Cauchy names. -/
private theorem pointOracle_join_condition_code_computable
    (A : Set ℕ) (x : PlanePoint) :
    ComputableIn {charOracle (oracleJoin A (pointOracle x))}
      (pointOracle_join_condition_code x) := by
  have hdecoded : Computable
      (fun t : BitString => decodeBits (decodeFirst t)) := by
    have h := decodeBits_computable.comp decodeFirst_computable
    exact h.of_eq (fun _ => rfl)
  have hname := (pointOracle_join_name_computable A x).comp
    hdecoded.computableIn
  have hcanonical := (euclideanCanonicalIndex_computable 2).computableIn.comp
    hname
  have hbits := natBits_computable.computableIn.comp hcanonical
  have hadvice : ComputableIn
      {charOracle (oracleJoin A (pointOracle x))}
      (fun t : BitString => decodeSecond t) :=
    decodeSecond_computable.computableIn
  have h := pairCode_computable.computableIn.comp (hbits.pair hadvice)
  exact h.of_eq (fun _ => rfl)

/-- A program conditional on the canonical name centre and finite
advice is simulated using the joined oracle and the self-delimited
precision-advice pair. The simulation constant is independent of
all precisions, outputs and advice strings.
Lutz–Lutz (2018), Section 4, conditional oracle simulation. -/
private theorem oracleJoin_pointOracle_condition_cost
    (A : Set ℕ) (x : PlanePoint) :
    ∃ c : ℕ, ∀ (r : ℕ) (σ w : BitString),
      oraclePrefixComplexityNat (oracleJoin A (pointOracle x))
          w (pairCode (natBits r) σ) ≤
        oraclePrefixComplexityNat A w
          (pairCode
            (natBits (euclideanCanonicalIndex 2 (euclideanPointIndex x r)))
            σ) + c := by
  obtain ⟨c, hc⟩ :=
    oracle_prefix_conditional_simulation A
      (oracleJoin A (pointOracle x))
      (oracle_joins A (pointOracle x))
      (pointOracle_join_condition_code x)
      (pointOracle_join_condition_code_computable A x)
  refine ⟨c, ?_⟩
  intro r σ w
  have hBefore :
      oraclePrefixComplexityNat (oracleJoin A (pointOracle x))
        w (pairCode (natBits r) σ) ≤
      oraclePrefixComplexityNat A w
        (pointOracle_join_condition_code x (pairCode (natBits r) σ)) + c :=
    hc w (pairCode (natBits r) σ)
  have hCondition :
      pointOracle_join_condition_code x (pairCode (natBits r) σ) =
        pairCode
          (natBits (euclideanCanonicalIndex 2 (euclideanPointIndex x r)))
          σ := by
    have hround : decodeBits (natBits r) = r := decodeBits_natBits r
    simp only [pointOracle_join_condition_code,
      decodeFirst_pairCode, decodeSecond_pairCode, hround]
  rw [hCondition] at hBefore
  exact hBefore

/-- Relative to the join with the point oracle, the precision
complexity of a direction is bounded by its advised finite-condition
complexity plus the information in the finite advice word and
logarithmic precision overhead. All constants precede advice,
direction precision and condition precision.
Lutz–Lutz (2018), Theorem 3, Section 4;
Lutz–Stull (2020), Lemma 3.3. -/
theorem advised_conditional_direction_ge_join_precision
    (A : Set ℕ) (x v : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (σ : BitString) (u r : ℕ), u ≤ r →
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A v x u r σ : ℝ) +
        (oracleComplexity (oracleJoin A (pointOracle x)) σ : ℝ) +
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
  let J : Set ℕ := oracleJoin A (pointOracle x)
  obtain ⟨cSim, hSim⟩ := oracleJoin_pointOracle_condition_cost A x
  obtain ⟨cMap, hMap⟩ :=
    oracle_condition_map_le J decodeSecond decodeSecond_computable
  obtain ⟨cRemove, hRemove⟩ :=
    oracle_conditional_remove_short_info J
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le J
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨cChain, hChain⟩ :=
    oracle_string_chain_quantitative J
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound J
  let D : ℝ :=
    2 + |cChain| + |cLog| +
      ((cSim + cMap + cRemove + cIgnore : ℕ) : ℝ)
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨D, hD, ?_⟩
  intro σ u r hur
  let j : ℕ := euclideanPointIndex x r
  have hj :
      dist ((euclideanPresentation 2).ι j) x < dyadicRadius r :=
    euclideanPointIndex_spec x r
  obtain ⟨i, hi, hCode⟩ :=
    advisedConditionalPrecisionComplexityNat_output_at_condition
      2 2 (by decide) (by decide) A v x u r σ j hj
  let w : BitString := natBits (euclideanCanonicalIndex 2 i)
  let q : BitString := natBits (euclideanCanonicalIndex 2 j)
  have hCodeAt :
      oraclePrefixComplexityNat A w (pairCode q σ) ≤
        advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A v x u r σ := by
    simpa only [w, q] using hCode
  have hSimAt :
      oraclePrefixComplexityNat J w (pairCode (natBits r) σ) ≤
        oraclePrefixComplexityNat A w (pairCode q σ) + cSim := by
    simpa only [J, j, q] using hSim r σ w
  have hMapAt :
      oraclePrefixComplexityNat J w
          (pairCode ([] : BitString) (pairCode (natBits r) σ)) ≤
        oraclePrefixComplexityNat J w
          (pairCode (natBits r) σ) + cMap := by
    simpa only [decodeSecond_pairCode] using
      hMap w (pairCode ([] : BitString) (pairCode (natBits r) σ))
  have hRemoveAt :=
    hRemove w ([] : BitString) (pairCode (natBits r) σ)
  have hCombinedNat :
      oracleComplexity J w ≤
        advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A v x u r σ +
        oracleComplexity J (pairCode (natBits r) σ) +
        (cSim + cMap + cRemove) := by
    dsimp only [oracleComplexity] at hRemoveAt ⊢
    omega
  have hCombinedReal :
      (oracleComplexity J w : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A v x u r σ : ℝ) +
        (oracleComplexity J (pairCode (natBits r) σ) : ℝ) +
        ((cSim + cMap + cRemove : ℕ) : ℝ) := by
    exact_mod_cast hCombinedNat
  have hChainAt :
      (oracleComplexity J (pairCode (natBits r) σ) : ℝ) ≤
        (oracleComplexity J (natBits r) : ℝ) +
        (oraclePrefixComplexityNat J σ (natBits r) : ℝ) + cChain :=
    (hChain (natBits r) σ).1
  have hIgnoreAt :
      oraclePrefixComplexityNat J σ (natBits r) ≤
        oracleComplexity J σ + cIgnore := by
    simpa only [oracleComplexity] using hIgnore σ (natBits r)
  have hIgnoreReal :
      (oraclePrefixComplexityNat J σ (natBits r) : ℝ) ≤
        (oracleComplexity J σ : ℝ) + (cIgnore : ℝ) := by
    exact_mod_cast hIgnoreAt
  have hLogAt :
      (oracleComplexity J (natBits r) : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 1) + cLog := by
    simpa only [oracleNatComplexity] using hLog r
  have hRaw :
      (oracleComplexity J w : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A v x u r σ : ℝ) +
        (oracleComplexity J σ : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 1) +
        ((cSim + cMap + cRemove + cIgnore : ℕ) : ℝ) +
        cChain + cLog := by
    have hCast :
        ((cSim + cMap + cRemove + cIgnore : ℕ) : ℝ) =
          ((cSim + cMap + cRemove : ℕ) : ℝ) + (cIgnore : ℝ) :=
      Nat.cast_add (cSim + cMap + cRemove) cIgnore
    rw [hCast]
    linarith only [hCombinedReal, hChainAt, hIgnoreReal, hLogAt]
  have hPrecision :
      precisionComplexityNat (euclideanPresentation 2) J v
          (dyadicRadius u) ≤ oracleComplexity J w := by
    simpa only [w, oracleNatComplexity, oracleComplexity] using
      euclideanPrecisionComplexity_le_canonical J 2 v u i hi
  have hPrecisionReal :
      (precisionComplexityNat (euclideanPresentation 2) J v
          (dyadicRadius u) : ℝ) ≤
        (oracleComplexity J w : ℝ) := by
    exact_mod_cast hPrecision
  have hLogMono :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith
  have hLogNonneg :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hCoeff : (2 : ℝ) ≤ D := by
    dsimp only [D]
    have hChainNonneg : (0 : ℝ) ≤ |cChain| := abs_nonneg cChain
    have hLogNonneg' : (0 : ℝ) ≤ |cLog| := abs_nonneg cLog
    have hCodesNonneg :
        (0 : ℝ) ≤
          ((cSim + cMap + cRemove + cIgnore : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hChainNonneg, hLogNonneg', hCodesNonneg]
  have hConst :
      ((cSim + cMap + cRemove + cIgnore : ℕ) : ℝ) +
        cChain + cLog ≤ D := by
    dsimp only [D]
    linarith [le_abs_self cChain, le_abs_self cLog]
  have hScaled :
      2 * Real.logb 2 ((r : ℝ) + 1) ≤
        D * Real.logb 2 ((r : ℝ) + 2) := by
    have hFirst := mul_le_mul_of_nonneg_left hLogMono
      (by norm_num : (0 : ℝ) ≤ 2)
    have hSecond := mul_le_mul_of_nonneg_right hCoeff hLogNonneg
    linarith only [hFirst, hSecond]
  dsimp only [J] at hPrecisionReal ⊢
  linarith only [hPrecisionReal, hRaw, hScaled, hConst]

/-- The precision complexity of a planar direction relative to the
join with the point oracle is at most its ordinary finite-condition
complexity given the point, plus logarithmic condition-precision
overhead. One coefficient is chosen before both precisions.
Lutz–Lutz (2018), Theorem 3, Section 4. -/
theorem conditional_direction_ge_join_precision
    (A : Set ℕ) (x v : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (u r : ℕ), u ≤ r →
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A v x u r : ℝ) +
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
  let J : Set ℕ := oracleJoin A (pointOracle x)
  obtain ⟨D, hD, hAdvised⟩ :=
    advised_conditional_direction_ge_join_precision A x v
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A
  let C : ℝ :=
    D + (oracleComplexity J ([] : BitString) : ℝ) + (cIgnore : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro u r hur
  have hAt := hAdvised ([] : BitString) u r hur
  have hIgnoreNat :=
    hIgnore ([] : BitString) v x u r
  have hIgnoreReal :
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide)
        A v x u r ([] : BitString) : ℝ) ≤
      (conditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A v x u r : ℝ) +
      (cIgnore : ℝ) := by
    exact_mod_cast hIgnoreNat
  have hLog :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hCoeff : D ≤ C := by
    dsimp only [C]
    have hEmptyNonneg :
        (0 : ℝ) ≤ (oracleComplexity J ([] : BitString) : ℝ) :=
      Nat.cast_nonneg _
    have hIgnoreNonneg : (0 : ℝ) ≤ (cIgnore : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hEmptyNonneg, hIgnoreNonneg]
  have hScale := mul_le_mul_of_nonneg_right hCoeff hLog
  dsimp only [C, J] at hScale ⊢
  linarith only [hAt, hIgnoreReal, hScale]

end

end Kolmogorov.PointToSet

