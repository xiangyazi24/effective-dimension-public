/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Euclidean.PointChainTheorem

/-!
# Transfer of a finite condition to an oracle, and the lower bound for Kakeya triples

For a condition point `y` near an enumerated center, the max-min conditional precision complexity
of `x` given `y` is attained at an output center for that condition
(`conditionalPrecisionComplexityNat_output_for_condition`). Giving the oracle the canonical point
oracle of `y` instead of the condition costs a logarithmic term
(`conditionalPrecisionComplexityNat_pointOracle_lower`): the precision complexity of `x` relative
to `A ⊕ pointOracle y` is at most the conditional precision complexity of `x` given `y`, up to
`C log₂ (r + 2) + c`.

For the Kakeya triple `(m, b, x)` with parameters in `[-1, 1]` this gives
`kakeyaTriple_precision_lower`: the precision complexity of `m`, the conditional precision
complexity of `b` given `m`, and the precision complexity of `x` relative to the parameter oracle
together are at most the precision complexity of the triple point in three-dimensional space,
up to a logarithmic term. It combines the chain rule for bounded conditions with the one-coordinate
presentation.

Reference: J. H. Lutz and N. Lutz (2018), proof of Theorem 5.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-! ## Relative coding with a stronger oracle -/

private theorem oraclePrefixComplexityNat_le_of_reducible
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ u v : BitString,
      oraclePrefixComplexityNat B u v ≤
        oraclePrefixComplexityNat A u v + c := by
  have hUA := exists_optimalOraclePrefix_spec A
  have hUB := exists_optimalOraclePrefix_spec B
  have hD :
      IsDecompressorIn (charOracle B) (optimalOraclePrefix A) := by
    unfold IsDecompressorIn
    apply RecursiveIn.subst hUA.1
    intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst hg
    exact hAB
  obtain ⟨c, hc⟩ :=
    hUB.2.2 (optimalOraclePrefix A) hD hUA.2.1
  refine ⟨c, ?_⟩
  intro u v
  have hcast :
      (oraclePrefixComplexityNat B u v : ENat) ≤
        (oraclePrefixComplexityNat A u v : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe B u v,
      oraclePrefixComplexity_coe A u v]
    exact hc u v
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hcast)

private theorem oracleComplexity_le_conditional_add
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℝ, ∀ u v : BitString,
      (oracleComplexity B u : ℝ) ≤
        (oraclePrefixComplexityNat A u v : ℝ) +
        (oracleComplexity B v : ℝ) + c := by
  obtain ⟨cm, hmono⟩ :=
    oraclePrefixComplexityNat_le_of_reducible A B hAB
  obtain ⟨cp, hprojection⟩ :=
    oracle_output_map_le B decodeSecond decodeSecond_computable
  obtain ⟨cs, hchain⟩ := oracle_string_chain_quantitative B
  refine ⟨(cm : ℝ) + (cp : ℝ) + cs, ?_⟩
  intro u v
  have hprojectionNat :
      oracleComplexity B u ≤
        oracleComplexity B (pairCode v u) + cp := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using
      hprojection (pairCode v u) []
  have hprojectionReal :
      (oracleComplexity B u : ℝ) ≤
        (oracleComplexity B (pairCode v u) : ℝ) + cp := by
    exact_mod_cast hprojectionNat
  have hmonoReal :
      (oraclePrefixComplexityNat B u v : ℝ) ≤
        (oraclePrefixComplexityNat A u v : ℝ) + cm := by
    exact_mod_cast hmono u v
  have hchainReal := (hchain v u).1
  linarith

/-- For each admissible condition center, an admissible output center
realizes conditional precision cost at most the maximum over condition
centers. See Lutz–Lutz (2018), Theorem 3 and Lemma 4. -/
theorem conditionalPrecisionComplexityNat_output_for_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r s j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤
        conditionalPrecisionComplexityNat m n hm hn A x y r s := by
  classical
  let B := conditionalPrecisionComplexityNat m n hm hn A x y r s
  by_contra hnone
  have hcost (i : ℕ)
      (hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius r) :
      B + 1 ≤
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) := by
    have hnot :
        ¬ oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) ≤ B := by
      intro hle
      exact hnone ⟨i, hi, hle⟩
    omega
  have hbad :=
    conditionalPrecisionComplexityNat_ge_of_condition
      m n hm hn A x y r s (B + 1) j hj hcost
  change B + 1 ≤ B at hbad
  omega

/-- Conditional precision complexity with a finite rational condition
dominates precision complexity relative to the joined oracle of the
actual condition point, up to a logarithmic precision overhead.
See Lutz–Lutz (2018), Lemma 4 and Theorem 3. -/
theorem conditionalPrecisionComplexityNat_pointOracle_lower
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ (x : EuclideanSpace ℝ (Fin m)) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation m)
          (oracleJoin A (pointOracle y)) x (dyadicRadius r) : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + c := by
  let B : Set ℕ := oracleJoin A (pointOracle y)
  obtain ⟨ct, htransfer⟩ :=
    oracleComplexity_le_conditional_add A B
      (oracle_joins A (pointOracle y))
  obtain ⟨cc, hcanonical⟩ :=
    oracle_euclideanCanonicalIndex_cost B n
  obtain ⟨cj, hjoin⟩ :=
    oracle_monotonicity (pointOracle y) B
      (oracle_joins_right A (pointOracle y))
  obtain ⟨cy, hpoint⟩ := euclideanPointIndex_complexity_log y
  let c₀ : ℝ := ct + (cc : ℝ) + (cj : ℝ) + cy
  refine ⟨2, max c₀ 0, by norm_num, le_max_right _ _, ?_⟩
  intro x r
  let j : ℕ := euclideanPointIndex y r
  have hj :
      dist ((euclideanPresentation n).ι j) y < dyadicRadius r :=
    euclideanPointIndex_spec y r
  obtain ⟨i, hi, hcondition⟩ :=
    conditionalPrecisionComplexityNat_output_for_condition
      m n hm hn A x y r r j hj
  let u : BitString := natBits (euclideanCanonicalIndex m i)
  let v : BitString := natBits (euclideanCanonicalIndex n j)
  have hconditionNat :
      oraclePrefixComplexityNat A u v ≤
        conditionalPrecisionComplexityNat m n hm hn A x y r r :=
    hcondition
  have hconditionReal :
      (oraclePrefixComplexityNat A u v : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) := by
    exact_mod_cast hconditionNat
  have houtputNat :
      precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius r) ≤ oracleComplexity B u :=
    euclideanPrecisionComplexity_le_canonical B m x r i hi
  have houtputReal :
      (precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius r) : ℝ) ≤ (oracleComplexity B u : ℝ) := by
    exact_mod_cast houtputNat
  have hcanonicalReal :
      (oracleComplexity B v : ℝ) ≤
        (oracleNatComplexity B j : ℝ) + (cc : ℝ) := by
    exact_mod_cast hcanonical j
  have hjoinNat :
      oracleNatComplexity B j ≤
        oracleNatComplexity (pointOracle y) j + cj := by
    simpa only [oracleNatComplexity] using hjoin (natBits j)
  have hjoinReal :
      (oracleNatComplexity B j : ℝ) ≤
        (oracleNatComplexity (pointOracle y) j : ℝ) + (cj : ℝ) := by
    exact_mod_cast hjoinNat
  have hpointReal :
      (oracleNatComplexity (pointOracle y) j : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 1) + cy :=
    hpoint r
  have hlog :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    simp only [Real.logb]
    apply div_le_div_of_nonneg_right
    · apply Real.log_le_log
      · positivity
      · linarith
    · exact Real.log_nonneg (by norm_num)
  have hconst :
      ct + (cc : ℝ) + (cj : ℝ) + cy ≤ max c₀ 0 := by
    dsimp [c₀]
    exact le_max_left _ _
  have hconditionalOutput := htransfer u v
  change
    (precisionComplexityNat (euclideanPresentation m) B x
      (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 2) + max c₀ 0
  linarith [hconditionalOutput, hconditionReal, houtputReal,
    hcanonicalReal, hjoinReal, hpointReal, hlog, hconst]

/-- The three-coordinate precision cost controls the slope cost,
the intercept cost conditioned on the slope, and the first-coordinate
cost relative to the oracle of both line parameters. The parameter
block is ordered (b,m), and the concatenated point is (x,b,m).
See Lutz–Lutz (2018), Theorem 3 and Lemma 4. -/
theorem kakeyaTriple_precision_lower
    (A : Set ℕ) (m b : ℝ)
    (hm : m ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ (x : ℝ) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation 1) A
            (euclideanOne m) (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
            A (euclideanOne b) (euclideanOne m) r r : ℝ) +
        (precisionComplexityNat (euclideanPresentation 1)
            (kakeyaParameterOracle A m b)
            (euclideanOne x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 3) A
            (kakeyaTriplePoint m b x) (dyadicRadius r) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + c := by
  have hpositive : 0 < (1 : ℕ) := by decide
  have htwo : 0 < (2 : ℕ) := by decide
  have hmOne (j : Fin 1) :
      (euclideanOne m) j ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa [euclideanOne] using hm
  have hbOne (j : Fin 1) :
      (euclideanOne b) j ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa [euclideanOne] using hb
  have hparameter :
      ∀ j : Fin 2, (kakeyaParameterPoint m b) j ∈
        Set.Icc (-1 : ℝ) 1 := by
    intro j
    have hleft (i : Fin 1) :
        (kakeyaParameterPoint m b) (Fin.castAdd 1 i) ∈
          Set.Icc (-1 : ℝ) 1 := by
      simpa only [kakeyaParameterPoint, euclideanAppend_castAdd]
        using hbOne i
    have hright (i : Fin 1) :
        (kakeyaParameterPoint m b) (Fin.natAdd 1 i) ∈
          Set.Icc (-1 : ℝ) 1 := by
      simpa only [kakeyaParameterPoint, euclideanAppend_natAdd]
        using hmOne i
    exact Fin.addCases
      (motive := fun j : Fin (1 + 1) =>
        (kakeyaParameterPoint m b) j ∈ Set.Icc (-1 : ℝ) 1)
      hleft hright j
  obtain ⟨c₁, hc₁⟩ :=
    euclideanPointChain_bounded_condition 1 1 hpositive hpositive A
  obtain ⟨c₂, hc₂⟩ :=
    euclideanPointChain_bounded_condition 1 2 hpositive htwo A
  obtain ⟨C₃, c₃, hC₃, hc₃, h₃⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_lower
      1 2 hpositive htwo A (kakeyaParameterPoint m b)
  refine ⟨36 + C₃, max (c₁ + c₂ + c₃) 0,
    by linarith, le_max_right _ _, ?_⟩
  intro x r
  have hfirst :
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne m) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 1 hpositive hpositive
        A (euclideanOne b) (euclideanOne m) r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A
        (kakeyaParameterPoint m b) (dyadicRadius r) : ℝ) +
        18 * Real.logb 2 ((r : ℝ) + 2) + c₁ := by
    simpa only [kakeyaParameterPoint] using
      (hc₁ (euclideanOne b) (euclideanOne m) hmOne r).2
  have hsecond :
      (precisionComplexityNat (euclideanPresentation 2) A
        (kakeyaParameterPoint m b) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 2 hpositive htwo
        A (euclideanOne x) (kakeyaParameterPoint m b) r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) A
        (kakeyaTriplePoint m b x) (dyadicRadius r) : ℝ) +
        18 * Real.logb 2 ((r : ℝ) + 2) + c₂ := by
    simpa only [kakeyaTriplePoint] using
      (hc₂ (euclideanOne x) (kakeyaParameterPoint m b) hparameter r).2
  have hthird :
      (precisionComplexityNat (euclideanPresentation 1)
        (kakeyaParameterOracle A m b)
        (euclideanOne x) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2 hpositive htwo A
        (euclideanOne x) (kakeyaParameterPoint m b) r r : ℝ) +
        C₃ * Real.logb 2 ((r : ℝ) + 2) + c₃ := by
    simpa only [kakeyaParameterOracle] using h₃ (euclideanOne x) r
  have hconst :
      c₁ + c₂ + c₃ ≤ max (c₁ + c₂ + c₃) 0 :=
    le_max_left _ _
  simp only [add_mul]
  linarith [hfirst, hsecond, hthird, hconst]

end Kolmogorov.PointToSet
