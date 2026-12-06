/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Euclidean.PointChainTheorem
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lines, conditional point dimension, and two-scale precision information

The coordinate conventions are (slope, intercept) for a line,
(abscissa, ordinate) for a point on it, and (abscissa, slope,
intercept) for the corresponding triple.

The grid-code estimates retain separate output and condition precisions.
They supply both comparisons between conditional precision complexity and
conditional complexity of signed dyadic-grid codes. A direct prefix-code
chain argument also gives the lower self-information inequality with
constant rather than logarithmic error.

References: Lutz–Stull (2020), Lemma 2.6(ii); Lutz–Lutz (2018),
Section 4 and Theorem 3.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability BigOperators

/-- The slope/intercept parameter point agrees with the existing
intercept/slope construction after swapping its arguments.
See Lutz–Stull (2020), Lemma 2.6, and Lutz–Lutz (2018), Theorem 5. -/
theorem lineParameters_eq_kakeyaParameterPoint (a b : ℝ) :
    lineParameters a b = kakeyaParameterPoint b a := rfl

/-- The line point agrees with the plane-point representation.
See Lutz–Stull (2020), Lemma 2.6. -/
theorem linePoint_eq_kakeyaPlanePoint (a b x : ℝ) :
    linePoint a b x = kakeyaPlanePoint x (a * x + b) := rfl

/-- The (x,a,b) triple is the existing triple with its
slope and intercept arguments exchanged.
See Lutz–Stull (2020), Lemma 2.6, and Lutz–Lutz (2018), Theorem 5. -/
theorem lineTriplePoint_eq_kakeyaTriplePoint (a b x : ℝ) :
    lineTriplePoint a b x = kakeyaTriplePoint b a x := rfl

/-- The parameter oracle records slope before intercept, as opposed
to the intercept-first Kakeya notation.
See Lutz–Stull (2020), Section 2. -/
theorem lineParameterOracle_eq_kakeyaParameterOracle
    (A : Set ℕ) (a b : ℝ) :
    lineParameterOracle A a b = kakeyaParameterOracle A b a := rfl

/-- Shrinking the admissible condition ball can only decrease the
max-over-condition conditional precision complexity.
See Lutz–Stull (2020), Lemma 2.6(ii), definition of K_{r,s}. -/
theorem conditionalPrecisionComplexityNat_condition_antitone
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (r s t : ℕ) (hst : s ≤ t) :
    conditionalPrecisionComplexityNat n n hn hn A z z r t ≤
      conditionalPrecisionComplexityNat n n hn hn A z z r s := by
  unfold conditionalPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_
    (conditionalPrecisionComplexity_finite n n hn hn A z z r s)
  have hrad : dyadicRadius t ≤ dyadicRadius s :=
    dyadicRadius_antitone hst
  unfold conditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact le_iSup_of_le j
    (le_iSup_of_le (lt_of_lt_of_le hj hrad) le_rfl)

/-- A finer output precision cannot reduce conditional precision
complexity at a fixed condition precision.
See Lutz–Stull (2020), Lemma 2.6(ii), definition of K_{r,s}. -/
theorem conditionalPrecisionComplexityNat_output_monotone
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (r t s : ℕ) (hrt : r ≤ t) :
    conditionalPrecisionComplexityNat n n hn hn A z z r s ≤
      conditionalPrecisionComplexityNat n n hn hn A z z t s := by
  unfold conditionalPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_
    (conditionalPrecisionComplexity_finite n n hn hn A z z t s)
  have hrad : dyadicRadius t ≤ dyadicRadius r :=
    dyadicRadius_antitone hrt
  unfold conditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  apply le_iSup_of_le j
  apply le_iSup_of_le hj
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact iInf_le_of_le i
    (iInf_le_of_le (lt_of_lt_of_le hi hrad) le_rfl)

/-- For every rational condition approximation, a rational output
approximation attains at most the max-over-conditions value, even when
the two dyadic precisions differ.
See Lutz–Stull (2020), Lemma 2.6(ii), and Lutz–Lutz (2018),
Section 4, equation (4.2). -/
private theorem conditionalPrecisionComplexityNat_output_at_condition
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n))
    (r s j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) z < dyadicRadius s) :
    ∃ i : ℕ,
      dist ((euclideanPresentation n).ι i) z < dyadicRadius r ∧
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex n i)
          (euclideanCanonicalIndex n j) ≤
          conditionalPrecisionComplexityNat n n hn hn A z z r s := by
  classical
  let cost := conditionalPrecisionComplexityNat n n hn hn A z z r s
  by_contra hnone
  have hbound (i : ℕ)
      (hi : dist ((euclideanPresentation n).ι i) z < dyadicRadius r) :
      cost + 1 ≤ oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex n i)
        (euclideanCanonicalIndex n j) := by
    by_contra hbad
    have hle :
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex n i)
          (euclideanCanonicalIndex n j) ≤ cost := by omega
    exact hnone ⟨i, hi, hle⟩
  have hcontra :=
    conditionalPrecisionComplexityNat_ge_of_condition
      n n hn hn A z z r s (cost + 1) j hj hbound
  change cost + 1 ≤ cost at hcontra
  omega

/-- The two-scale conditional point complexity is bounded by
unconditional output precision complexity up to an oracle-dependent
constant, for any condition precision.
See Lutz–Stull (2020), Lemma 2.6(ii), and Lutz–Lutz (2018),
Section 4. -/
theorem conditionalPrecisionComplexityNat_le_precisionComplexity
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℕ),
      conditionalPrecisionComplexityNat n n hn hn A z z r s ≤
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius r) + c := by
  obtain ⟨cCanon, hCanon⟩ :=
    euclideanPrecisionComplexity_canonical_attained A n
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨cCanon + cIgnore, ?_⟩
  intro z r s
  obtain ⟨i, hi, hcost⟩ := hCanon z r
  apply conditionalPrecisionComplexityNat_le_of_approximants
    n n hn hn A z z r s
    (precisionComplexityNat (euclideanPresentation n) A z
      (dyadicRadius r) + (cCanon + cIgnore))
  intro j hj
  refine ⟨i, hi, ?_⟩
  have hweak :
      oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex n i)
        (euclideanCanonicalIndex n j) ≤
          oracleNatComplexity A (euclideanCanonicalIndex n i) +
            cIgnore := by
    simpa only [oracleConditionalIndexComplexity, oracleNatComplexity,
      oracleComplexity] using
      hIgnore (natBits (euclideanCanonicalIndex n i))
        (natBits (euclideanCanonicalIndex n j))
  omega

/-- An upper bound on precision complexity is obtained by coding
one rational output after a shortest coarse-precision condition.
The resulting lower self-information inequality has constant error.
See Lutz–Stull (2020), Lemma 2.6(ii), lower inequality. -/
theorem precisionComplexity_le_coarse_add_conditional
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℕ),
      (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius s) : ℝ) +
        (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) + c := by
  obtain ⟨cCanon, hCanon⟩ :=
    euclideanPrecisionComplexity_canonical_attained A n
  obtain ⟨cProject, hProject⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cChain, hChain⟩ :=
    oracle_string_chain_quantitative A
  refine ⟨(cCanon : ℝ) + (cProject : ℝ) + cChain, ?_⟩
  intro z r s
  obtain ⟨j, hj, hjcost⟩ := hCanon z s
  obtain ⟨i, hi, hicost⟩ :=
    conditionalPrecisionComplexityNat_output_at_condition n hn A z r s j hj
  let conditionCode : BitString := natBits (euclideanCanonicalIndex n j)
  let outputCode : BitString := natBits (euclideanCanonicalIndex n i)
  have hrNat :
      precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius r) ≤ oracleComplexity A outputCode := by
    simpa only [outputCode, oracleNatComplexity] using
      euclideanPrecisionComplexity_le_canonical A n z r i hi
  have hsNat :
      oracleComplexity A conditionCode ≤
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius s) + cCanon := by
    simpa only [conditionCode, oracleNatComplexity] using hjcost
  have hcondNat :
      oraclePrefixComplexityNat A outputCode conditionCode ≤
        conditionalPrecisionComplexityNat n n hn hn A z z r s := by
    simpa only [oracleConditionalIndexComplexity, outputCode,
      conditionCode] using hicost
  have hprojectNat :
      oracleComplexity A outputCode ≤
        oracleComplexity A (pairCode conditionCode outputCode) +
          cProject := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using
      hProject (pairCode conditionCode outputCode) []
  have hrReal :
      (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A outputCode : ℝ) := by
    exact_mod_cast hrNat
  have hsReal :
      (oracleComplexity A conditionCode : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius s) : ℝ) + (cCanon : ℝ) := by
    exact_mod_cast hsNat
  have hcondReal :
      (oraclePrefixComplexityNat A outputCode conditionCode : ℝ) ≤
        (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) := by
    exact_mod_cast hcondNat
  have hprojectReal :
      (oracleComplexity A outputCode : ℝ) ≤
        (oracleComplexity A (pairCode conditionCode outputCode) : ℝ) +
          (cProject : ℝ) := by
    exact_mod_cast hprojectNat
  have hchainReal := (hChain conditionCode outputCode).1
  linarith

/-- Increasing the scale index cannot decrease Euclidean precision
complexity. See Lutz–Stull (2020), Lemma 2.6(ii), dyadic precisions. -/
theorem euclideanPrecisionComplexityNat_scale_monotone
    (n : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin n))
    (s r : ℕ) (hsr : s ≤ r) :
    precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius s) ≤
      precisionComplexityNat (euclideanPresentation n) A z (dyadicRadius r) := by
  have hrad : dyadicRadius r ≤ dyadicRadius s :=
    dyadicRadius_antitone hsr
  have hle := staticPointDimensions_antitone
    (euclideanPresentation n) A z hrad
  unfold precisionComplexityNat
  exact ENat.toNat_le_toNat hle
    (by
      obtain ⟨i, hi, hmin⟩ :=
        staticPointDimensions_attained
          (euclideanPresentation n) A z (dyadicRadius r)
          (dyadicRadius_pos r)
      rw [hmin]
      exact ENat.natCast_ne_top _)

private theorem logb_two_add_mono (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have hh : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith

/-- The maximum-over-conditions two-scale precision complexity is
bounded by the conditional prefix complexity of its output and
condition dyadic-grid codes, with logarithmic overhead.
See Lutz–Stull (2020), Lemma 2.6(ii), and Lutz–Lutz (2018),
Theorem 3, grid comparison. -/
theorem conditionalPrecisionComplexityNat_le_gridCode_twoScales
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℕ), s ≤ r →
      (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n (realDyadicGrid z r))
          (rationalEuclideanVectorCode n (realDyadicGrid z s)) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + c := by
  classical
  obtain ⟨cRef, hRef⟩ := oracle_advice_cost_conditional A
    (rationalConditionalRefinementCode n)
    (rationalConditionalRefinementCode_computable n)
    (refinementAdviceBound n)
  obtain ⟨cNear, hNear⟩ := oracle_condition_advice_cost A
    (rationalConditionalNearbyCode n)
    (rationalConditionalNearbyCode_computable n)
    (nearbyAdviceBound n)
  refine ⟨|cRef| + |cNear| + 1, ?_⟩
  intro z r s hsr
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid z s)
  let t : ℝ :=
    8 * Real.logb 2 ((r : ℝ) + 2) + |cRef| + |cNear|
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hlogs := logb_two_add_mono s r hsr
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith [abs_nonneg cRef, abs_nonneg cNear]
  have hall (j : ℕ)
      (hj : dist ((euclideanPresentation n).ι j) z < dyadicRadius s) :
      ∃ i : ℕ,
        dist ((euclideanPresentation n).ι i) z < dyadicRadius r ∧
          oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex n i)
            (euclideanCanonicalIndex n j) ≤
            oraclePrefixComplexityNat A U V + ⌈t⌉₊ := by
    let q : Fin n → ℚ :=
      (@Encodable.decode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) j).getD 0
    have hq : rationalEuclideanPoint q ∈
        Metric.ball z (dyadicRadius s) := by
      apply Metric.mem_ball.mpr
      simpa only [q, euclideanPresentation_center_rationalVector] using hj
    obtain ⟨aNear, haNear, hbNear⟩ :=
      rationalConditionalNearbyCode_exists z q s hq
    obtain ⟨aRef, haRef, hbRef⟩ :=
      rationalConditionalRefinementCode_exists z r
    let i : ℕ := decodeBits
      (rationalEuclideanVectorCode n
        (realDyadicGrid z (r + dyadicGridShift n)))
    have hi :
        dist ((euclideanPresentation n).ι i) z < dyadicRadius r := by
      simpa only [i, euclideanPresentation_rationalVectorCode_center] using
        (Metric.mem_ball.mp (realDyadicGrid_mem_ball z r))
    refine ⟨i, hi, ?_⟩
    have hcodei :
        natBits (euclideanCanonicalIndex n i) =
          rationalEuclideanVectorCode n
            (realDyadicGrid z (r + dyadicGridShift n)) := by
      dsimp only [i]
      rw [euclideanCanonicalIndex_rationalVectorCode]
      simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    have hcodej :
        natBits (euclideanCanonicalIndex n j) =
          rationalEuclideanVectorCode n q := rfl
    have hcost :
        oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex n i)
            (euclideanCanonicalIndex n j) =
          oraclePrefixComplexityNat A
            (rationalEuclideanVectorCode n
              (realDyadicGrid z (r + dyadicGridShift n)))
            (rationalEuclideanVectorCode n q) := by
      simp only [oracleConditionalIndexComplexity, hcodei, hcodej]
    have href := hRef U (rationalEuclideanVectorCode n q)
      r aRef haRef
    rw [hbRef] at href
    have hnear := hNear U (rationalEuclideanVectorCode n q)
      s aNear haNear
    rw [hbNear] at hnear
    have hreal :
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n
            (realDyadicGrid z (r + dyadicGridShift n)))
          (rationalEuclideanVectorCode n q) : ℝ) ≤
        (oraclePrefixComplexityNat A U V : ℝ) + t := by
      dsimp only [t]
      linarith [le_abs_self cRef, le_abs_self cNear]
    have hcast :
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex n i)
          (euclideanCanonicalIndex n j) : ℝ) ≤
          (oraclePrefixComplexityNat A U V : ℝ) + (⌈t⌉₊ : ℝ) := by
      rw [hcost]
      linarith [hreal, Nat.le_ceil t]
    exact_mod_cast hcast
  have hupper :=
    conditionalPrecisionComplexityNat_le_of_approximants
      n n hn hn A z z r s
        (oraclePrefixComplexityNat A U V + ⌈t⌉₊) hall
  have hupperR :
      (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) ≤
        (oraclePrefixComplexityNat A U V : ℝ) + (⌈t⌉₊ : ℝ) := by
    exact_mod_cast hupper
  have hceil : (⌈t⌉₊ : ℝ) < t + 1 :=
    Nat.ceil_lt_add_one ht
  dsimp only [t] at hceil
  linarith

/-- The conditional prefix complexity of the two signed dyadic-grid
codes is bounded by two-scale conditional precision complexity,
with logarithmic overhead.
See Lutz–Stull (2020), Lemma 2.6(ii), and Lutz–Lutz (2018),
Theorem 3, grid comparison. -/
theorem gridCode_le_conditionalPrecisionComplexityNat_twoScales
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℕ), s ≤ r →
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode n (realDyadicGrid z r))
        (rationalEuclideanVectorCode n (realDyadicGrid z s)) : ℝ) ≤
          (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) +
            8 * Real.logb 2 ((r : ℝ) + 2) + c := by
  classical
  obtain ⟨cOut, hOut⟩ := oracle_advice_cost_conditional A
    (rationalConditionalNearbyCode n)
    (rationalConditionalNearbyCode_computable n)
    (nearbyAdviceBound n)
  obtain ⟨cCond, hCond⟩ := oracle_condition_advice_cost A
    (rationalConditionalRefinementCode n)
    (rationalConditionalRefinementCode_computable n)
    (refinementAdviceBound n)
  refine ⟨|cOut| + |cCond|, ?_⟩
  intro z r s hsr
  let U := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let V := rationalEuclideanVectorCode n (realDyadicGrid z s)
  have hlogs := logb_two_add_mono s r hsr
  let q : Fin n → ℚ :=
    realDyadicGrid z (s + dyadicGridShift n)
  let j : ℕ := decodeBits (rationalEuclideanVectorCode n q)
  have hj :
      dist ((euclideanPresentation n).ι j) z < dyadicRadius s := by
    simpa only [j, q, euclideanPresentation_rationalVectorCode_center] using
      (Metric.mem_ball.mp (realDyadicGrid_mem_ball z s))
  obtain ⟨i, hi, hcost⟩ :=
    conditionalPrecisionComplexityNat_output_at_condition
      n hn A z r s j hj
  let p : Fin n → ℚ :=
    (@Encodable.decode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hp :
      rationalEuclideanPoint p ∈ Metric.ball z (dyadicRadius r) := by
    apply Metric.mem_ball.mpr
    simpa only [p, euclideanPresentation_center_rationalVector] using hi
  obtain ⟨aOut, haOut, hbOut⟩ :=
    rationalConditionalNearbyCode_exists z p r hp
  obtain ⟨aCond, haCond, hbCond⟩ :=
    rationalConditionalRefinementCode_exists z s
  have hcodei :
      natBits (euclideanCanonicalIndex n i) =
        rationalEuclideanVectorCode n p := rfl
  have hcodej :
      natBits (euclideanCanonicalIndex n j) =
        rationalEuclideanVectorCode n q := by
    dsimp only [j]
    rw [euclideanCanonicalIndex_rationalVectorCode]
    simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
  have hcostNat :
      oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n p)
          (rationalEuclideanVectorCode n q) ≤
        conditionalPrecisionComplexityNat n n hn hn A z z r s := by
    simpa only [oracleConditionalIndexComplexity, hcodei, hcodej] using
      hcost
  have hcostR :
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode n p)
        (rationalEuclideanVectorCode n q) : ℝ) ≤
          (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) := by
    exact_mod_cast hcostNat
  have hout := hOut (rationalEuclideanVectorCode n p)
    (rationalEuclideanVectorCode n q) r aOut haOut
  rw [hbOut] at hout
  have hcondition := hCond U V s aCond haCond
  rw [hbCond] at hcondition
  linarith [le_abs_self cOut, le_abs_self cCond]

/-- Two-scale Euclidean conditional precision complexity and
conditional complexity of the signed dyadic-grid codes agree to
within a uniform logarithmic error for condition precision s ≤ r.
See Lutz–Stull (2020), Lemma 2.6(ii), grid reduction, and
Lutz–Lutz (2018), Theorem 3. -/
theorem conditionalPrecisionComplexityNat_gridCode_twoScales
    (n : ℕ) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℕ), s ≤ r →
      ((conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n (realDyadicGrid z r))
          (rationalEuclideanVectorCode n (realDyadicGrid z s)) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n (realDyadicGrid z r))
          (rationalEuclideanVectorCode n (realDyadicGrid z s)) : ℝ) ≤
        (conditionalPrecisionComplexityNat n n hn hn A z z r s : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨c₁, h₁⟩ :=
    conditionalPrecisionComplexityNat_le_gridCode_twoScales n hn A
  obtain ⟨c₂, h₂⟩ :=
    gridCode_le_conditionalPrecisionComplexityNat_twoScales n hn A
  refine ⟨max c₁ c₂, ?_⟩
  intro z r s hsr
  constructor
  · exact (h₁ z r s hsr).trans
      (by gcongr; exact le_max_left c₁ c₂)
  · exact (h₂ z r s hsr).trans
      (by gcongr; exact le_max_right c₁ c₂)

end Kolmogorov.PointToSet
