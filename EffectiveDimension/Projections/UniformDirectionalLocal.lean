/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformDirectionalRow
import EffectiveDimension.Projections.UniformLocalRow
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

open scoped Topology ENNReal Computability RealInnerProductSpace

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
theorem directionAdviceJoinUniform
    (A : Set ℕ) (x : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (v : PlanePoint) (σ : BitString) (u r : ℕ), u ≤ r →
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
  intro v σ u r hur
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
theorem directionFiniteConditionJoinUniform
    (A : Set ℕ) (x : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (v : PlanePoint) (u r : ℕ), u ≤ r →
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ) ≤
        (conditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A v x u r : ℝ) +
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
  let J : Set ℕ := oracleJoin A (pointOracle x)
  obtain ⟨D, hD, hAdvised⟩ :=
    directionAdviceJoinUniform A x
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A
  let C : ℝ :=
    D + (oracleComplexity J ([] : BitString) : ℝ) + (cIgnore : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro v u r hur
  have hAt := hAdvised v ([] : BitString) u r hur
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


/-- Joined-oracle randomness gives the finite-condition direction bound
with one constant preceding the direction and all scales.
Stull, Lemmas 14--15, direction-information step;
Lutz--Lutz (2018), Theorem 3. -/
theorem stullDirection_finite_condition_information
    (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r s : ℕ) (v : PlanePoint),
        s ≤ r → r - s ≤ t →
        StullDirectionRandom A x C t v →
        (((r - s : ℕ) : ℝ) -
          D * Real.logb 2 ((r : ℝ) + 2) - D) ≤
          (conditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A v x (r - s) r : ℝ) := by
  obtain ⟨D₀, hD₀, hCompare⟩ :=
    directionFiniteConditionJoinUniform A x
  refine ⟨D₀ + (C : ℝ), add_nonneg hD₀ (Nat.cast_nonneg C), ?_⟩
  intro t r s v _hsr hCut hRandom
  have hRandomAt := hRandom (r - s) hCut
  have hCompareAt :=
    hCompare v (r - s) r (Nat.sub_le r s)
  have hLogMono :
      Real.logb 2 (((r - s : ℕ) : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hCast : ((r - s : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.sub_le r s
    linarith only [hCast]
  have hScaled :=
    mul_le_mul_of_nonneg_left hLogMono
      (Nat.cast_nonneg C : (0 : ℝ) ≤ (C : ℝ))
  rw [add_mul]
  linarith only [hRandomAt, hCompareAt, hScaled]

/-- Arbitrary finite advice can contain direction information.
Charging the oracle complexity of that advice gives the uniform
finite-condition lower bound. Stull, Lemmas 14--15;
Lutz--Stull (2020), Lemma 3.3. -/
theorem stullDirection_advised_finite_condition_information
    (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r s : ℕ) (v : PlanePoint) (σ : BitString),
        s ≤ r → r - s ≤ t →
        StullDirectionRandom A x C t v →
        (((r - s : ℕ) : ℝ) -
          (oracleComplexity
            (oracleJoin A (pointOracle x)) σ : ℝ) -
          D * Real.logb 2 ((r : ℝ) + 2) - D) ≤
          (advisedConditionalPrecisionComplexityNat
            2 2 (by decide) (by decide)
            A v x (r - s) r σ : ℝ) := by
  obtain ⟨D₀, hD₀, hCompare⟩ := directionAdviceJoinUniform A x
  refine ⟨D₀ + (C : ℝ), add_nonneg hD₀ (Nat.cast_nonneg C), ?_⟩
  intro t r s v σ _hsr hCut hRandom
  have hRandomAt := hRandom (r - s) hCut
  have hCompareAt :=
    hCompare v σ (r - s) r (Nat.sub_le r s)
  have hLogMono :
      Real.logb 2 (((r - s : ℕ) : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hCast : ((r - s : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.sub_le r s
    linarith only [hCast]
  have hScaled :=
    mul_le_mul_of_nonneg_left hLogMono
      (Nat.cast_nonneg C : (0 : ℝ) ≤ (C : ℝ))
  rw [add_mul]
  linarith only [hRandomAt, hCompareAt, hScaled]

/-- The threshold cap, used as a condition rather than an oracle,
preserves the random-direction lower bound for every nonnegative
cap rate, without an effective-dimension gate. Constants precede
the unit direction, cap rate, and precision.
Stull, Lemmas 14--15; Lutz--Stull (2020), Lemma 3.3. -/
theorem stullDirection_cap_finite_condition_information
    (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r s : ℕ) (v : PlanePoint) (η : ℝ),
        0 ≤ η → s ≤ r → r - s ≤ t →
        StullDirectionRandom A x C t v →
        (((r - s : ℕ) : ℝ) -
          D * Real.logb 2 ((r : ℝ) + 2) - D) ≤
          (advisedConditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A v x (r - s) r
            (advisedCapAdvice 2 (by norm_num) A x η r) : ℝ) := by
  obtain ⟨D₀, hD₀, hRaw⟩ :=
    stullDirection_finite_condition_information A x C
  obtain ⟨D₁, hD₁, hPreserve⟩ :=
    advisedCap_condition_preservation_uniform
      2 2 (by decide) (by decide) A x
  refine ⟨D₀ + D₁, add_nonneg hD₀ hD₁, ?_⟩
  intro t r s v η hη hsr hCut hRandom
  have hRawAt := hRaw t r s v hsr hCut hRandom
  have hPreserveAt := hPreserve η hη v (r - s) r
  rw [add_mul]
  linarith only [hRawAt, hPreserveAt]

/-- The capped precision of an exact-fibre competitor in an interior
annulus dominates the capped profile at the annulus precision and
the remaining direction information, up to a uniform logarithmic
loss. Stull, Lemmas 14--15, normal-information step;
Lutz--Stull (2018), MFCS Lemma 9. -/
theorem stullDirection_annular_cap_lower
    (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t r s : ℕ) (v w : PlanePoint) (η : ℝ),
        0 ≤ η → ‖v‖ = 1 →
        StullDirectionRandom A x C t v →
        1 ≤ s → s + 3 ≤ r → r - s ≤ t →
        projectionScalar v w = projectionScalar v x →
        dyadicRadius s ≤ dist x w →
        dist x w < dyadicRadius (s - 1) →
        min (η * (r : ℝ))
            (pinnedDistancePrecisionProfile A x s) +
          ((r - s : ℕ) : ℝ) -
          D * Real.logb 2 ((r : ℝ) + 2) - D ≤
        (advisedPrecisionComplexityNat 2 A w r
          (advisedCapAdvice 2 (by norm_num) A x η r) : ℝ) := by
  obtain ⟨D₀, hD₀, hNormal⟩ :=
    stullDirection_normal_information_uniform A x
  obtain ⟨D₁, hD₁, hDirection⟩ :=
    stullDirection_cap_finite_condition_information A x C
  obtain ⟨D₂, hD₂, hCap⟩ :=
    advisedCapAdvice_profile_uniform 2 (by decide) A x
  refine ⟨D₀ + D₁ + D₂,
    by linarith only [hD₀, hD₁, hD₂], ?_⟩
  intro t r s v w η hη hv hRandom hs hsr hCut hproj hlow hhigh
  let σ := advisedCapAdvice 2 (by norm_num) A x η r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hsle : s ≤ r := by omega
  have hNormalAt :=
    hNormal C t v hv hRandom σ r s hs hsr w hproj hlow hhigh
  have hDirectionAt :=
    hDirection t r s v η hη hsle hCut hRandom
  have hCapAt :
      |(advisedPrecisionComplexityNat 2 A x s σ : ℝ) -
        min (η * (r : ℝ))
          (pinnedDistancePrecisionProfile A x s)| ≤
        D₂ * L + D₂ := by
    simpa only [σ, L, pinnedDistancePrecisionProfile]
      using (hCap η hη r).2 s hsle
  have hMinLower :
      min (η * (r : ℝ))
          (pinnedDistancePrecisionProfile A x s) ≤
        (advisedPrecisionComplexityNat 2 A x s σ : ℝ) +
          D₂ * L + D₂ := by
    have hAbs := (abs_le.mp hCapAt).1
    linarith only [hAbs]
  change min (η * (r : ℝ))
      (pinnedDistancePrecisionProfile A x s) +
      ((r - s : ℕ) : ℝ) -
      (D₀ + D₁ + D₂) * L - (D₀ + D₁ + D₂) ≤
      (advisedPrecisionComplexityNat 2 A w r σ : ℝ)
  rw [add_mul, add_mul]
  linarith only [hNormalAt, hDirectionAt, hMinLower]

/-- If the capped profile plus the remaining precision has three
theta-r of slack, a logarithmically bounded loss supplies the exact
minimum competitor lower bound.
Stull, Lemmas 14--15, local competitor arithmetic. -/
private theorem stullDirection_competitor_min_arithmetic
    (F : ℕ → ℝ) (η θ E : ℝ) (r s : ℕ)
    (hGrowth : η * (r : ℝ) + 3 * θ * (r : ℝ) ≤
      F s + ((r - s : ℕ) : ℝ))
    (hθr : 0 ≤ θ * (r : ℝ))
    (hE : E ≤ θ * (r : ℝ)) :
    η * (r : ℝ) +
      min (θ * (r : ℝ))
        (((r - s : ℕ) : ℝ) - θ * (r : ℝ)) ≤
      min (F s) (η * (r : ℝ)) +
        ((r - s : ℕ) : ℝ) - E := by
  by_cases hSat : F s ≤ η * (r : ℝ)
  · rw [min_eq_left hSat]
    have hMin := min_le_left
      (θ * (r : ℝ))
      (((r - s : ℕ) : ℝ) - θ * (r : ℝ))
    linarith only [hGrowth, hθr, hE, hMin]
  · have hSat' : η * (r : ℝ) ≤ F s :=
      le_of_lt (lt_of_not_ge hSat)
    rw [min_eq_right hSat']
    have hMin := min_le_right
      (θ * (r : ℝ))
      (((r - s : ℕ) : ℝ) - θ * (r : ℝ))
    linarith only [hE, hMin]

/-- Advised precision complexity is monotone as the required
dyadic approximation radius decreases. Lutz–Stull (2020),
Lemma 3.3, finite-advice precision complexity. -/
private theorem stullDirection_advised_precision_monotone
    (A : Set ℕ) (w : PlanePoint) (σ : BitString)
    (s r : ℕ) (hsr : s ≤ r) :
    advisedPrecisionComplexityNat 2 A w s σ ≤
      advisedPrecisionComplexityNat 2 A w r σ := by
  have hrad : dyadicRadius r ≤ dyadicRadius s :=
    dyadicRadius_antitone hsr
  have hRaw :
      advisedPrecisionComplexity 2 A w s σ ≤
        advisedPrecisionComplexity 2 A w r σ := by
    unfold advisedPrecisionComplexity
    refine le_iInf (fun i => le_iInf (fun hi => ?_))
    have hi' :
        dist ((euclideanPresentation 2).ι i) w <
          dyadicRadius s := lt_of_lt_of_le hi hrad
    exact iInf_le_of_le i (iInf_le_of_le hi' le_rfl)
  exact ENat.toNat_le_toNat hRaw
    (advisedPrecisionComplexity_finite 2 A w r σ)

/-- A profile-growth hypothesis supplies the exact competitor
condition on every annulus. Interior annuli use normal reconstruction;
the last three annuli use nearby coarse-point transfer. The cap rate
is nonnegative but need not lie below the effective dimension.
Stull, Lemmas 14--15, finite-condition competitor step. -/
theorem stullDirection_competitor_of_growth
    (A : Set ℕ) (x : PlanePoint) (C : ℕ)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ N : ℕ, 4 ≤ N ∧
      ∀ (t r a : ℕ) (v : PlanePoint) (η : ℚ),
        N ≤ r → 1 ≤ a → a ≤ r → r - a ≤ t →
        ‖v‖ = 1 → StullDirectionRandom A x C t v →
        0 ≤ η →
        (∀ s : ℕ, a ≤ s → s ≤ r →
          (η : ℝ) * (r : ℝ) +
            3 * (θ : ℝ) * (r : ℝ) ≤
          pinnedDistancePrecisionProfile A x s +
            ((r - s : ℕ) : ℝ)) →
        AdvisedFibreCompetitorCondition A x v η θ r a := by
  obtain ⟨D₀, hD₀, hInterior⟩ :=
    stullDirection_annular_cap_lower A x C
  obtain ⟨D₁, hD₁, hCap⟩ :=
    advisedCapAdvice_profile_uniform 2 (by decide) A x
  obtain ⟨D₂, hD₂, hNearby⟩ :=
    advisedPrecisionComplexity_nearby_coarse A x
  let D : ℝ := D₀ + D₁ + D₂ + 4
  have _hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hθReal : (0 : ℝ) < (θ : ℝ) := by
    exact_mod_cast hθ
  obtain ⟨N₀, hN₀, hSmall⟩ :=
    fibreFirstHit_annular_error_threshold D (θ : ℝ) hθReal
  obtain ⟨n, hn⟩ := exists_nat_gt (8 / (θ : ℝ))
  refine ⟨max N₀ n, hN₀.trans (Nat.le_max_left _ _), ?_⟩
  intro t r a v η hr ha har hWidth hv hRandom hη hGrowth
  have hηReal : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr₀ : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr₀]
  have hSmallAt : D * L + D <
      ((θ : ℝ) * (r : ℝ)) / 2 := by
    have hAt := hSmall r ((Nat.le_max_left N₀ n).trans hr)
    dsimp only [L]
    convert hAt using 1; ring
  have hBig : (8 : ℝ) ≤ (θ : ℝ) * (r : ℝ) := by
    have hnr : n ≤ r := (Nat.le_max_right N₀ n).trans hr
    have hCast : (n : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnr
    have hBound : 8 / (θ : ℝ) < (r : ℝ) :=
      lt_of_lt_of_le hn hCast
    have hProduct := (div_lt_iff₀ hθReal).mp hBound
    linarith only [hProduct]
  intro s has hsr w hnear hlow hhigh hproj
  have hspos : 1 ≤ s := by
    have hStrict :=
      stullProjection_competitor_annulus_strict x w a s hnear hlow
    omega
  have hCut : r - s ≤ t := by omega
  have hGrowthAt := hGrowth s has hsr
  let σ := advisedCapAdvice 2 (by norm_num) A x (η : ℝ) r
  by_cases hMain : s + 3 ≤ r
  · have hAnnulus :=
      hInterior t r s v w (η : ℝ) hηReal hv hRandom
        hspos hMain hCut hproj hlow hhigh
    have hCoeff : D₀ ≤ D := by
      dsimp only [D]
      linarith only [hD₁, hD₂]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    have hError :
        D₀ * L + D₀ ≤ (θ : ℝ) * (r : ℝ) := by
      linarith only [hCoeff, hScaled, hSmallAt, hBig]
    have hθr : 0 ≤ (θ : ℝ) * (r : ℝ) := by
      linarith only [hBig]
    have hArithmetic :=
      stullDirection_competitor_min_arithmetic
        (pinnedDistancePrecisionProfile A x)
        (η : ℝ) (θ : ℝ) (D₀ * L + D₀) r s
        hGrowthAt hθr hError
    change (η : ℝ) * (r : ℝ) +
        min ((θ : ℝ) * (r : ℝ))
          (((r - s : ℕ) : ℝ) - (θ : ℝ) * (r : ℝ)) ≤
        (advisedPrecisionComplexityNat 2 A w r σ : ℝ)
    change min ((η : ℝ) * (r : ℝ))
        (pinnedDistancePrecisionProfile A x s) +
      ((r - s : ℕ) : ℝ) - D₀ * L - D₀ ≤
        (advisedPrecisionComplexityNat 2 A w r σ : ℝ) at hAnnulus
    rw [min_comm] at hAnnulus
    linarith only [hArithmetic, hAnnulus]
  · have hNearEnd : r - s ≤ 2 := by omega
    have hRange : ((r - s : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast hNearEnd
    have hSaturated :
        (η : ℝ) * (r : ℝ) ≤
          pinnedDistancePrecisionProfile A x s := by
      linarith only [hGrowthAt, hRange, hBig]
    have hCapAt :
        |(advisedPrecisionComplexityNat 2 A x s σ : ℝ) -
          min ((η : ℝ) * (r : ℝ))
            (pinnedDistancePrecisionProfile A x s)| ≤
          D₁ * L + D₁ := by
      simpa only [σ, L, pinnedDistancePrecisionProfile] using
        (hCap (η : ℝ) hηReal r).2 s hsr
    have hMinEq :
        min ((η : ℝ) * (r : ℝ))
          (pinnedDistancePrecisionProfile A x s) =
          (η : ℝ) * (r : ℝ) :=
      min_eq_left hSaturated
    rw [hMinEq] at hCapAt
    have hCapLower :
        (η : ℝ) * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A x s σ : ℝ) +
            D₁ * L + D₁ := by
      have hAbs := (abs_le.mp hCapAt).1
      linarith only [hAbs]
    have hNearAt :
        (advisedPrecisionComplexityNat 2 A x s σ : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A w s σ : ℝ) +
            D₂ * L + D₂ := by
      simpa only [L] using hNearby σ r s w hsr hhigh
    have hMonoNat :=
      stullDirection_advised_precision_monotone A w σ s r hsr
    have hMono :
        (advisedPrecisionComplexityNat 2 A w s σ : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A w r σ : ℝ) := by
      exact_mod_cast hMonoNat
    have hCoeff : D₁ + D₂ ≤ D := by
      dsimp only [D]
      linarith only [hD₀]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    have hError :
        (D₁ + D₂) * L + (D₁ + D₂) +
          ((r - s : ℕ) : ℝ) ≤
          (θ : ℝ) * (r : ℝ) := by
      linarith only [hCoeff, hScaled, hSmallAt, hBig, hRange]
    have hCost :
        (η : ℝ) * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A w r σ : ℝ) +
            (D₁ + D₂) * L + (D₁ + D₂) := by
      rw [add_mul]
      linarith only [hCapLower, hNearAt, hMono]
    have hMinUpper :=
      min_le_right ((θ : ℝ) * (r : ℝ))
        (((r - s : ℕ) : ℝ) - (θ : ℝ) * (r : ℝ))
    change (η : ℝ) * (r : ℝ) +
        min ((θ : ℝ) * (r : ℝ))
          (((r - s : ℕ) : ℝ) - (θ : ℝ) * (r : ℝ)) ≤
        (advisedPrecisionComplexityNat 2 A w r σ : ℝ)
    linarith only [hCost, hError, hMinUpper]

/-- Yellow-interval growth and its cap target provide the
profile-growth premise for every annular competitor.
Stull, Lemma 14, yellow growth step. -/
theorem stullDirection_yellow_competitor_growth
    (A : Set ℕ) (x : PlanePoint) (θ η : ℚ) (a r : ℕ)
    (hYellow : PinnedDistanceYellowInterval
      (pinnedDistancePrecisionProfile A x) a r)
    (hTarget :
      (η : ℝ) * (r : ℝ) =
        pinnedDistancePrecisionProfile A x a +
          ((r - a : ℕ) : ℝ) -
          3 * (θ : ℝ) * (r : ℝ)) :
    ∀ s : ℕ, a ≤ s → s ≤ r →
      (η : ℝ) * (r : ℝ) +
        3 * (θ : ℝ) * (r : ℝ) ≤
        pinnedDistancePrecisionProfile A x s +
          ((r - s : ℕ) : ℝ) := by
  intro s has hsr
  have hProfile := hYellow.2 s has hsr
  have hSubA : ((r - a : ℕ) : ℝ) =
      (r : ℝ) - (a : ℝ) :=
    Nat.cast_sub hYellow.1
  have hSubS : ((r - s : ℕ) : ℝ) =
      (r : ℝ) - (s : ℝ) :=
    Nat.cast_sub hsr
  linarith only [hProfile, hTarget, hSubA, hSubS]

/-- Teal-interval growth and its cap target provide the
profile-growth premise for every annular competitor, including
green pieces. Stull, Lemma 15, teal growth step. -/
theorem stullDirection_teal_competitor_growth
    (A : Set ℕ) (x : PlanePoint) (θ η : ℚ) (a r : ℕ)
    (hTeal : PinnedDistanceTealInterval
      (pinnedDistancePrecisionProfile A x) a r)
    (hTarget :
      (η : ℝ) * (r : ℝ) =
        pinnedDistancePrecisionProfile A x r -
          3 * (θ : ℝ) * (r : ℝ)) :
    ∀ s : ℕ, a ≤ s → s ≤ r →
      (η : ℝ) * (r : ℝ) +
        3 * (θ : ℝ) * (r : ℝ) ≤
        pinnedDistancePrecisionProfile A x s +
          ((r - s : ℕ) : ℝ) := by
  intro s has hsr
  have hProfile := hTeal.2 s has hsr
  have hSubS : ((r - s : ℕ) : ℝ) =
      (r : ℝ) - (s : ℝ) :=
    Nat.cast_sub hsr
  linarith only [hProfile, hTarget, hSubS]

/-- Both the yellow cap target and the teal cap target imply the
exact competitor condition under partial direction randomness.
A green interval uses the teal alternative.
Stull, Lemmas 14--15, finite-condition competitor assertion. -/
theorem stullDirection_colored_competitor_condition
    (A : Set ℕ) (x : PlanePoint) (C : ℕ)
    (θ : ℚ) (hθ : 0 < θ) :
    ∃ N : ℕ, 4 ≤ N ∧
      ∀ (t r a : ℕ) (v : PlanePoint) (η : ℚ),
        N ≤ r → 1 ≤ a → a ≤ r → r - a ≤ t →
        ‖v‖ = 1 → StullDirectionRandom A x C t v →
        0 ≤ η →
        ((PinnedDistanceYellowInterval
            (pinnedDistancePrecisionProfile A x) a r ∧
          (η : ℝ) * (r : ℝ) =
            pinnedDistancePrecisionProfile A x a +
              ((r - a : ℕ) : ℝ) -
              3 * (θ : ℝ) * (r : ℝ)) ∨
         (PinnedDistanceTealInterval
            (pinnedDistancePrecisionProfile A x) a r ∧
          (η : ℝ) * (r : ℝ) =
            pinnedDistancePrecisionProfile A x r -
              3 * (θ : ℝ) * (r : ℝ))) →
        AdvisedFibreCompetitorCondition A x v η θ r a := by
  obtain ⟨N, hN, hCompetitor⟩ :=
    stullDirection_competitor_of_growth A x C θ hθ
  refine ⟨N, hN, ?_⟩
  intro t r a v η hr ha har hWidth hv hRandom hη hColor
  apply hCompetitor t r a v η hr ha har hWidth hv hRandom hη
  rcases hColor with ⟨hYellow, hTarget⟩ | ⟨hTeal, hTarget⟩
  · exact stullDirection_yellow_competitor_growth
      A x θ η a r hYellow hTarget
  · exact stullDirection_teal_competitor_growth
      A x θ η a r hTeal hTarget

end

end Kolmogorov.PointToSet
