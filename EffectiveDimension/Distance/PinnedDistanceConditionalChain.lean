/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma12
import EffectiveDimension.Distance.PinnedIntervals
import EffectiveDimension.Line.AdvisedChain

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- The maximum-over-centres upper complexity is available at each individual
legal condition, with independent output and condition dimensions. -/
theorem conditionalPrecisionComplexityNat_output_at_approximation
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n))
    (r s j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) v < dyadicRadius s) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) z < dyadicRadius r ∧
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤
          conditionalPrecisionComplexityNat m n hm hn A z v r s := by
  classical
  let cost := conditionalPrecisionComplexityNat m n hm hn A z v r s
  by_contra hnone
  have hbound (i : ℕ)
      (hi : dist ((euclideanPresentation m).ι i) z < dyadicRadius r) :
      cost + 1 ≤ oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) := by
    by_contra hbad
    have hle : oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) ≤ cost := by omega
    exact hnone ⟨i, hi, hle⟩
  have hcontra :=
    conditionalPrecisionComplexityNat_ge_of_condition
      m n hm hn A z v r s (cost + 1) j hj hbound
  change cost + 1 ≤ cost at hcontra
  omega

/-- Paying for a condition centre and a conditional output centre bounds
unconditional precision complexity in the same oracle. The two points
need not coincide or have the same dimension. -/
theorem precisionComplexity_le_condition_add_conditional
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (z : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n))
        (r s : ℕ),
      (precisionComplexityNat (euclideanPresentation m) A z
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A v
          (dyadicRadius s) : ℝ) +
        (conditionalPrecisionComplexityNat m n hm hn A z v r s : ℝ) + c := by
  obtain ⟨cCanon, hCanon⟩ :=
    euclideanPrecisionComplexity_canonical_attained A n
  obtain ⟨cProject, hProject⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cChain, hChain⟩ :=
    oracle_string_chain_quantitative A
  refine ⟨(cCanon : ℝ) + (cProject : ℝ) + |cChain|, by positivity, ?_⟩
  intro z v r s
  obtain ⟨j, hj, hjcost⟩ := hCanon v s
  obtain ⟨i, hi, hicost⟩ :=
    conditionalPrecisionComplexityNat_output_at_approximation m n hm hn A z v r s j hj
  let cj : BitString := natBits (euclideanCanonicalIndex n j)
  let ci : BitString := natBits (euclideanCanonicalIndex m i)
  have hrNat :
      precisionComplexityNat (euclideanPresentation m) A z
          (dyadicRadius r) ≤ oracleComplexity A ci := by
    simpa only [ci, oracleNatComplexity] using
      euclideanPrecisionComplexity_le_canonical A m z r i hi
  have hsNat :
      oracleComplexity A cj ≤
        precisionComplexityNat (euclideanPresentation n) A v
          (dyadicRadius s) + cCanon := by
    simpa only [cj, oracleNatComplexity] using hjcost
  have hcNat :
      oraclePrefixComplexityNat A ci cj ≤
        conditionalPrecisionComplexityNat m n hm hn A z v r s := by
    simpa only [oracleConditionalIndexComplexity, ci, cj] using hicost
  have hpNat :
      oracleComplexity A ci ≤
        oracleComplexity A (pairCode cj ci) + cProject := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using
      hProject (pairCode cj ci) []
  have hrReal :
      (precisionComplexityNat (euclideanPresentation m) A z
          (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A ci : ℝ) := by exact_mod_cast hrNat
  have hsReal :
      (oracleComplexity A cj : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A v
          (dyadicRadius s) : ℝ) + (cCanon : ℝ) := by exact_mod_cast hsNat
  have hcReal :
      (oraclePrefixComplexityNat A ci cj : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A z v r s : ℝ) := by
    exact_mod_cast hcNat
  have hpReal :
      (oracleComplexity A ci : ℝ) ≤
        (oracleComplexity A (pairCode cj ci) : ℝ) + (cProject : ℝ) := by
    exact_mod_cast hpNat
  linarith only [hrReal, hsReal, hcReal, hpReal, (hChain cj ci).1, le_abs_self cChain]

/-- In a fixed condition, two successive rational output descriptions compose.
The inner context is the pair of the fixed condition and the first output. -/
theorem oraclePrefixComplexityNat_trans_condition (A : Set ℕ) :
    ∃ c : ℕ, ∀ (u v q : BitString),
      oraclePrefixComplexityNat A v q ≤
        oraclePrefixComplexityNat A u q +
          oraclePrefixComplexityNat A v (pairCode q u) + c := by
  obtain ⟨C, hC⟩ := oracle_string_chain_in_context A
  obtain ⟨k, hk⟩ := oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨i, hi⟩ := exists_nat_gt C
  refine ⟨i + k, ?_⟩
  intro u v q
  have hp : oraclePrefixComplexityNat A v q ≤
      oraclePrefixComplexityNat A (pairCode u v) q + k := by
    simpa only [decodeSecond_pairCode] using hk (pairCode u v) q
  have hp' : (oraclePrefixComplexityNat A v q : ℝ) ≤
      (oraclePrefixComplexityNat A (pairCode u v) q : ℝ) + (k : ℝ) := by exact_mod_cast hp
  have hb : (oraclePrefixComplexityNat A v q : ℝ) ≤
      (oraclePrefixComplexityNat A u q : ℝ) +
        (oraclePrefixComplexityNat A v (pairCode q u) : ℝ) +
          ((i + k : ℕ) : ℝ) := by
    push_cast
    linarith only [hp', (hC q u v).1, hi]
  exact_mod_cast hb

/-- Paying for the actual finite advice in the outer context removes the
advice from the condition. Its prefix cost is relative to the same oracle. -/
theorem oraclePrefixComplexityNat_remove_finAdvice (A : Set ℕ) :
    ∃ c : ℕ, ∀ (u q σ : BitString),
      oraclePrefixComplexityNat A u q ≤
        oraclePrefixComplexityNat A u (pairCode q σ) + oracleComplexity A σ + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_trans_condition A
  obtain ⟨k, hk⟩ := oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  refine ⟨c+k, ?_⟩
  intro u q σ
  have hpaid : oraclePrefixComplexityNat A σ q ≤ oracleComplexity A σ + k := by
    exact hk σ q
  have hh := hc σ u q
  omega

/-- The finite three-precision budget supplies a witness after either
independent legal condition centre has been fixed. -/
theorem stullThreePrecisionComplexity_output_at_approximations
    (B : Set ℕ) (y : PlanePoint) (d : ℝ) (b r a M : ℕ) (σ : BitString)
    (h : stullThreePrecisionComplexity B y d b r a σ ≤ (M : ENat))
    (j k : ℕ)
    (hj : dist ((euclideanPresentation 2).ι j) y < dyadicRadius a)
    (hk : dist ((euclideanPresentation 1).ι k) (stullScalarPoint d) < dyadicRadius r) :
    ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) y < dyadicRadius b ∧
      oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i))
        (pairCode (pairCode (natBits (euclideanCanonicalIndex 1 k))
          (natBits (euclideanCanonicalIndex 2 j))) σ) ≤ M := by
  classical
  by_contra hnone
  let q := pairCode (pairCode (natBits (euclideanCanonicalIndex 1 k))
    (natBits (euclideanCanonicalIndex 2 j))) σ
  have hlo :
      ((M + 1 : ℕ) : ENat) ≤
        (⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation 2).ι i) y < dyadicRadius b),
          (oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i)) q : ENat)) := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    apply ENat.natCast_le_natCast.mpr
    by_contra hbad
    apply hnone
    refine ⟨i, hi, ?_⟩
    change oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i)) q ≤ M
    omega
  have hle :
      ((M + 1 : ℕ) : ENat) ≤ stullThreePrecisionComplexity B y d b r a σ := by
    unfold stullThreePrecisionComplexity
    exact le_iSup_of_le j (le_iSup_of_le hj (le_iSup_of_le k (le_iSup_of_le hk hlo)))
  have hbad := ENat.natCast_le_natCast.mp (hle.trans h)
  omega

/-- The advised local reconstruction cost is charged to one conditional
refinement step while the scalar condition remains at the same fine
precision on both sides. Advice can vary with the piece; it is paid
for in the same oracle before continuing to the next piece. -/
theorem pinnedDistance_conditional_le_coarse_add_threePrecision
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (y : PlanePoint) (d : ℝ) (a b r M : ℕ) (σ : BitString),
      b ≤ r →
      stullThreePrecisionComplexity A y d b b a σ ≤ (M : ENat) →
      conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        A y (euclideanOne d) b r ≤
        conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          A y (euclideanOne d) a r + M + oracleComplexity A σ + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_trans_condition A
  obtain ⟨e, he⟩ := oraclePrefixComplexityNat_remove_finAdvice A
  refine ⟨c+e, ?_⟩
  intro y d a b r M σ hbr hM
  apply conditionalPrecisionComplexityNat_le_of_approximants
    2 1 (by decide) (by decide) A y (euclideanOne d) b r
  intro k hk
  obtain ⟨j,hj,hjK⟩ := conditionalPrecisionComplexityNat_output_at_approximation
    2 1 (by decide) (by decide) A y (euclideanOne d) a r k hk
  have hk' : dist ((euclideanPresentation 1).ι k) (stullScalarPoint d) < dyadicRadius b :=
    lt_of_lt_of_le hk (dyadicRadius_antitone hbr)
  obtain ⟨i,hi,hiK⟩ :=
    stullThreePrecisionComplexity_output_at_approximations A y d b b a M σ hM j k hj hk'
  refine ⟨i,hi,?_⟩
  let ci := natBits (euclideanCanonicalIndex 2 i)
  let cj := natBits (euclideanCanonicalIndex 2 j)
  let ck := natBits (euclideanCanonicalIndex 1 k)
  change oraclePrefixComplexityNat A ci ck ≤ _
  change oraclePrefixComplexityNat A cj ck ≤ _ at hjK
  change oraclePrefixComplexityNat A ci (pairCode (pairCode ck cj) σ) ≤ M at hiK
  have hpay := he ci (pairCode ck cj) σ
  have hstep := hc cj ci ck
  omega

/-- Eventual noninterference C4 is sufficient for the final half-distance
inference. This avoids deriving the strict all-positive-precision D2:
the estimate is needed only beyond an eventual common threshold.
The input is solely the conditional half-information estimate. -/
theorem PinnedDistanceTheorem22Conclusion.of_eventual_conditional_half
    (A : Set ℕ) (x y : PlanePoint)
    (hC4 : PinnedConditionC4 A x y)
    (hHalf : ∀ ζ : ℝ, 0 < ζ →
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ≤
          pinnedDistancePrecisionProfile A y r / 2 + ζ * (r : ℝ)) :
    PinnedDistanceTheorem22Conclusion A x y := by
  intro ε hε
  let B := oracleJoin A (pointOracle x)
  have he : (0 : ℝ) < (ε : ℝ) / 2 := by
    have h0 : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    positivity
  obtain ⟨Rhalf, hRhalf⟩ := hHalf ((ε : ℝ) / 2) he
  obtain ⟨C, hC, Rretain, hRetain⟩ := hC4
  obtain ⟨c, hc, hPay⟩ :=
    precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide) B
  obtain ⟨Rlog, hLog⟩ :=
    eventually_logarithmic_precision_bound (C+c) ((ε : ℝ) / 2) he
  refine ⟨max Rhalf (max Rretain Rlog), ?_⟩
  intro r hr
  have hhalf := hRhalf r (by omega)
  have hretain := hRetain r (by omega)
  have hlog := hLog r (by omega)
  have hpay := hPay y (euclideanOne (dist x y)) r r
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hextra : 0 ≤ c * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hc hl
  dsimp only [B] at hpay
  dsimp only [pinnedDistancePrecisionProfile] at hhalf
  linarith only [hhalf, hretain, hlog, hpay, hextra]


end

end Kolmogorov.PointToSet
