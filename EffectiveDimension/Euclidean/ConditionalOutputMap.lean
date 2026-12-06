/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Line.AdvisedChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conditional output transformations and precision complexity

The conditional analogue of the computable output-map inequality, including
a self-delimiting precision parameter, and its application to the
maximum-over-condition-centres/minimum-over-output-centres convention.
The coding principles are those of Lutz–Lutz (2018), Theorem 3 and
Appendix A, and Lutz–Stull (2020), Lemmas 2.6 and 3.3.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- A computable operation may transform the output of the optimal
oracle prefix machine using its condition without increasing conditional
prefix complexity by more than a constant. Lutz–Lutz (2018),
Theorem 3 and Appendix A, conditional program transformations. -/
theorem oracle_output_condition_map_le
    (A : Set ℕ) (f : BitString → BitString → BitString)
    (hf : Computable₂ f) :
    ∃ c : ℕ, ∀ x y : BitString,
      oraclePrefixComplexityNat A (f x y) y ≤
        oraclePrefixComplexityNat A x y + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pr => (U pr).map (fun w => f w pr.2)
  have hU := exists_optimalOraclePrefix_spec A
  have hUpart : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn (charOracle A) U).mp hU.1
  have hOuter :
      Computable (@Prod.fst (BitString × BitString) BitString) :=
    Computable.fst
  have hWord :
      Computable (@Prod.snd (BitString × BitString) BitString) :=
    Computable.snd
  have hCondition :
      Computable (fun pr : (BitString × BitString) × BitString =>
        pr.1.2) := by
    have hSecond : Computable (@Prod.snd BitString BitString) :=
      Computable.snd
    have h := hSecond.comp hOuter
    exact h.of_eq (fun _ => rfl)
  have hPostComputable := Computable₂.comp hf hWord hCondition
  have hPost : ComputableIn₂ {charOracle A}
      (fun (pr : BitString × BitString) (w : BitString) => f w pr.2) :=
    hPostComputable.computableIn.to₂
  have hDpart : PartrecIn {charOracle A} D := hUpart.map hPost
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn (charOracle A) D).mpr hDpart
  have hDprefix : IsPrefixMachine D := by
    intro y p hp q hq hpre
    change (U (p, y)).Dom at hp
    change (U (q, y)).Dom at hq
    exact hU.2.1 y hp hq hpre
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDprefix
  refine ⟨c, ?_⟩
  intro x y
  have hKP : KP U (f x y) y ≤ KP U x y + (c : ENat) := by
    calc
      KP U (f x y) y ≤ KP D (f x y) y + (c : ENat) :=
        hc (f x y) y
      _ ≤ KP U x y + (c : ENat) := by
        gcongr
        apply sInf_le_sInf
        rintro n ⟨p, ⟨hp, hx⟩, rfl⟩
        exact ⟨p, ⟨hp, congrArg (fun w => f w y) hx⟩, rfl⟩
  have hNat :
      (oraclePrefixComplexityNat A (f x y) y : ENat) ≤
        (oraclePrefixComplexityNat A x y : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe A (f x y) y,
      oraclePrefixComplexity_coe A x y]
    change KP U (f x y) y ≤ KP U x y + (c : ENat)
    exact hKP
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hNat)

private def outputParameterConditionCode
    (f : ℕ → BitString → BitString → BitString)
    (u v : BitString) : BitString :=
  f (decodeBits (decodeFirst u)) (decodeSecond u) v

private theorem outputParameterConditionCode_computable
    (f : ℕ → BitString → BitString → BitString)
    (hf : Computable (fun z : (ℕ × BitString) × BitString =>
      f z.1.1 z.1.2 z.2)) :
    Computable₂ (outputParameterConditionCode f) := by
  have hFirst : Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hSecond : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have hNumber := (decodeBits_computable.comp decodeFirst_computable).comp
    hFirst
  have hOutput := decodeSecond_computable.comp hFirst
  have hArgs := (hNumber.pair hOutput).pair hSecond
  have h := hf.comp hArgs
  exact h.of_eq (fun _ => rfl)

/-- A computable conditional output transformation with one explicit
natural parameter costs at most twice the binary logarithm of the
parameter, plus a constant independent of the parameter, output,
and condition. The parameter is self-delimited before the original
program. Lutz–Lutz (2018), Theorem 3 and Appendix A. -/
theorem oracle_output_parameter_condition_map_le
    (A : Set ℕ) (f : ℕ → BitString → BitString → BitString)
    (hf : Computable (fun z : (ℕ × BitString) × BitString =>
      f z.1.1 z.1.2 z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (x y : BitString),
        (oraclePrefixComplexityNat A (f n x y) y : ℝ) ≤
          (oraclePrefixComplexityNat A x y : ℝ) +
            2 * Real.logb 2 ((n : ℝ) + 2) + C := by
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_condition_map_le A
      (outputParameterConditionCode f)
      (outputParameterConditionCode_computable f hf)
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cDrop, hDrop⟩ :=
    oracle_condition_map_le A decodeFirst decodeFirst_computable
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound A
  let C : ℝ :=
    (cMap : ℝ) + (cDrop : ℝ) + (cIgnore : ℝ) +
      |cChain| + |cNat|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro n x y
  have hMapNat :
      oraclePrefixComplexityNat A (f n x y) y ≤
        oraclePrefixComplexityNat A (pairCode (natBits n) x) y +
          cMap := by
    have hRoundTrip : decodeBits (natBits n) = n := by
      simp [natBits]
    have hMapAt := hMap (pairCode (natBits n) x) y
    simp only [outputParameterConditionCode, decodeFirst_pairCode,
      decodeSecond_pairCode] at hMapAt
    rw [hRoundTrip] at hMapAt
    exact hMapAt
  have hMapReal :
      (oraclePrefixComplexityNat A (f n x y) y : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode (natBits n) x) y : ℝ) +
          (cMap : ℝ) := by
    exact_mod_cast hMapNat
  have hChainReal := (hChain y (natBits n) x).1
  have hDropNat :
      oraclePrefixComplexityNat A x (pairCode y (natBits n)) ≤
        oraclePrefixComplexityNat A x y + cDrop := by
    simpa only [decodeFirst_pairCode] using
      hDrop x (pairCode y (natBits n))
  have hDropReal :
      (oraclePrefixComplexityNat A x (pairCode y (natBits n)) : ℝ) ≤
        (oraclePrefixComplexityNat A x y : ℝ) + (cDrop : ℝ) := by
    exact_mod_cast hDropNat
  have hIgnoreNat :
      oraclePrefixComplexityNat A (natBits n) y ≤
        oracleNatComplexity A n + cIgnore := by
    simpa only [oracleNatComplexity, oracleComplexity] using
      hIgnore (natBits n) y
  have hIgnoreReal :
      (oraclePrefixComplexityNat A (natBits n) y : ℝ) ≤
        (oracleNatComplexity A n : ℝ) + (cIgnore : ℝ) := by
    exact_mod_cast hIgnoreNat
  have hLog :
      Real.logb 2 ((n : ℝ) + 1) ≤
        Real.logb 2 ((n : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [hn]
  have hLogScaled :
      2 * Real.logb 2 ((n : ℝ) + 1) ≤
        2 * Real.logb 2 ((n : ℝ) + 2) := by
    linarith only [hLog]
  have hNatReal := hNat n
  have hChainConst : cChain ≤ |cChain| := le_abs_self cChain
  have hNatConst : cNat ≤ |cNat| := le_abs_self cNat
  dsimp only [C]
  linarith only [hMapReal, hChainReal, hDropReal, hIgnoreReal,
    hNatReal, hLogScaled, hChainConst, hNatConst]

/-- A bound on every advised output-centre minimum yields a bound
on the maximum over all valid rational condition centres. The
precisions and the finite advice string are independent arguments.
Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
theorem advisedConditionalPrecisionComplexityNat_le_of_centers
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (e : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (b a : ℕ) (σ : BitString) (K : ℕ)
    (h : ∀ j : ℕ,
      dist ((euclideanPresentation n).ι j) z < dyadicRadius a →
        ∃ i : ℕ,
          dist ((euclideanPresentation m).ι i) e < dyadicRadius b ∧
          oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i))
            (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤ K) :
    advisedConditionalPrecisionComplexityNat m n hm hn A e z b a σ ≤ K := by
  have hBound :
      advisedConditionalPrecisionComplexity m n hm hn A e z b a σ ≤
        (K : ENat) := by
    unfold advisedConditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨i, hi, hcost⟩ := h j hj
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hcost)
  change
    (advisedConditionalPrecisionComplexity m n hm hn A e z b a σ).toNat ≤ K
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (advisedConditionalPrecisionComplexity_finite
      m n hm hn A e z b a σ)]
  exact hBound

private theorem advisedConditionalPrecisionComplexityNat_ge_at_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (e : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (b a : ℕ) (σ : BitString) (K j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) z < dyadicRadius a)
    (h : ∀ i : ℕ,
      dist ((euclideanPresentation m).ι i) e < dyadicRadius b →
        K ≤ oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ)) :
    K ≤ advisedConditionalPrecisionComplexityNat m n hm hn A e z b a σ := by
  have hInner :
      (K : ENat) ≤
        (⨅ i : ℕ,
          ⨅ (_hi :
            dist ((euclideanPresentation m).ι i) e < dyadicRadius b),
            (oraclePrefixComplexityNat A
              (natBits (euclideanCanonicalIndex m i))
              (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat)) := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact_mod_cast h i hi
  have hBound :
      (K : ENat) ≤
        advisedConditionalPrecisionComplexity m n hm hn A e z b a σ := by
    unfold advisedConditionalPrecisionComplexity
    exact le_iSup_of_le j (le_iSup_of_le hj hInner)
  change K ≤
    (advisedConditionalPrecisionComplexity m n hm hn A e z b a σ).toNat
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (advisedConditionalPrecisionComplexity_finite
      m n hm hn A e z b a σ)]
  exact hBound

/-- For every admissible rational condition centre, an advised
output centre of cost at most the global maximum-over-conditions
complexity exists. Thus the inner minimum can be used without
choosing one common output for all conditions.
Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
theorem advisedConditionalPrecisionComplexityNat_output_at_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (e : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (b a : ℕ) (σ : BitString) (j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) z < dyadicRadius a) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) e < dyadicRadius b ∧
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤
          advisedConditionalPrecisionComplexityNat m n hm hn A e z b a σ := by
  let K := advisedConditionalPrecisionComplexityNat
    m n hm hn A e z b a σ
  by_contra hnone
  have hEvery (i : ℕ)
      (hi : dist ((euclideanPresentation m).ι i) e < dyadicRadius b) :
      K + 1 ≤ oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) := by
    have hnot :
        ¬ oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤ K := by
      intro hle
      exact hnone ⟨i, hi, hle⟩
    omega
  have hBad :=
    advisedConditionalPrecisionComplexityNat_ge_at_condition
      m n hm hn A e z b a σ (K + 1) j hj hEvery
  change K + 1 ≤ K at hBad
  omega

private theorem euclideanCanonicalIndex_computable_for_output
    (d : ℕ) :
    Computable (euclideanCanonicalIndex d) :=
  euclideanCanonicalIndex_computable d

private def conditionalEuclideanOutputCode
    (d : ℕ)
    (g : ℕ → BitString → BitString → BitString)
    (r : ℕ) (p y : BitString) : BitString :=
  natBits (euclideanCanonicalIndex d
    (decodeBits (g r p (decodeFirst y))))

private theorem conditionalEuclideanOutputCode_computable
    (d : ℕ)
    (g : ℕ → BitString → BitString → BitString)
    (hg : Computable (fun z : (ℕ × BitString) × BitString =>
      g z.1.1 z.1.2 z.2)) :
    Computable (fun z : (ℕ × BitString) × BitString =>
      conditionalEuclideanOutputCode d g z.1.1 z.1.2 z.2) := by
  have hFirst :
      Computable (@Prod.fst (ℕ × BitString) BitString) :=
    Computable.fst
  have hSecond :
      Computable (@Prod.snd (ℕ × BitString) BitString) :=
    Computable.snd
  have hNumber : Computable (@Prod.fst ℕ BitString) :=
    Computable.fst
  have hWord : Computable (@Prod.snd ℕ BitString) :=
    Computable.snd
  have hn := hNumber.comp hFirst
  have hp := hWord.comp hFirst
  have hq := decodeFirst_computable.comp hSecond
  have hArgs := (hn.pair hp).pair hq
  have hG := hg.comp hArgs
  have hCanon :=
    natBits_computable.comp
      ((euclideanCanonicalIndex_computable_for_output d).comp
        decodeBits_computable)
  have h := hCanon.comp hG
  exact h.of_eq (fun _ => rfl)

/-- A computable rational-centre decoder may use the condition centre
and an explicitly coded output precision. If it sends every legal
r-centre of the source, paired with every legal a-centre of the
condition, to a legal b-centre of the target, the same algorithm
bounds the advised max-over-condition/min-over-output precision
complexity. The coding constant precedes advice, all precisions,
points, and rational centres.
Lutz–Lutz (2018), Theorem 3 and Appendix A;
Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
theorem advisedConditionalPrecisionComplexityNat_le_of_output_map
    (d m n : ℕ) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n)
    (B : Set ℕ)
    (g : ℕ → BitString → BitString → BitString)
    (hg : Computable (fun u : (ℕ × BitString) × BitString =>
      g u.1.1 u.1.2 u.2)) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (σ : BitString) (r b a : ℕ)
        (e : EuclideanSpace ℝ (Fin d))
        (w : EuclideanSpace ℝ (Fin m))
        (z : EuclideanSpace ℝ (Fin n)),
        (∀ i j : ℕ,
          dist ((euclideanPresentation m).ι i) w < dyadicRadius r →
          dist ((euclideanPresentation n).ι j) z < dyadicRadius a →
          dist ((euclideanPresentation d).ι
            (decodeBits
              (g r
                (natBits (euclideanCanonicalIndex m i))
                (natBits (euclideanCanonicalIndex n j))))) e <
              dyadicRadius b) →
        (advisedConditionalPrecisionComplexityNat
          d n hd hn B e z b a σ : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat
            m n hm hn B w z r a σ : ℝ) +
            D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨C, hC, hMap⟩ :=
    oracle_output_parameter_condition_map_le B
      (conditionalEuclideanOutputCode d g)
      (conditionalEuclideanOutputCode_computable d g hg)
  let D : ℝ := C + 3
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith only [hC]
  refine ⟨D, hD, ?_⟩
  intro σ r b a e w z hGeometry
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have harg : (1 : ℝ) ≤ (r : ℝ) + 2 := by
      linarith only [hr]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2) harg
  let L : ℝ := 2 * Real.logb 2 ((r : ℝ) + 2) + C
  have hL : 0 ≤ L := by
    dsimp [L]
    linarith only [hLog, hC]
  let k : ℕ := ⌈L⌉₊
  have hkLower : L ≤ (k : ℝ) := by
    dsimp only [k]
    exact Nat.le_ceil L
  have hkUpper : (k : ℝ) < L + 1 := by
    dsimp only [k]
    exact Nat.ceil_lt_add_one hL
  have hEach (j : ℕ)
      (hj : dist ((euclideanPresentation n).ι j) z < dyadicRadius a) :
      ∃ i : ℕ,
        dist ((euclideanPresentation d).ι i) e < dyadicRadius b ∧
        oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex d i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤
          advisedConditionalPrecisionComplexityNat m n hm hn
            B w z r a σ + k := by
    obtain ⟨p, hp, hcost⟩ :=
      advisedConditionalPrecisionComplexityNat_output_at_condition
        m n hm hn B w z r a σ j hj
    let i : ℕ := decodeBits
      (g r (natBits (euclideanCanonicalIndex m p))
        (natBits (euclideanCanonicalIndex n j)))
    have hi : dist ((euclideanPresentation d).ι i) e <
        dyadicRadius b := hGeometry p j hp hj
    have hMapAt := hMap r
      (natBits (euclideanCanonicalIndex m p))
      (pairCode (natBits (euclideanCanonicalIndex n j)) σ)
    have hMapped :
        (oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex d i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ℝ) ≤
        (oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex m p))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ℝ) +
            L := by
      simpa only [conditionalEuclideanOutputCode,
        decodeFirst_pairCode, i, L, add_assoc] using hMapAt
    have hSource :
        (oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex m p))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn B w z r a σ : ℝ) := by
      exact_mod_cast hcost
    have hCostReal :
        (oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex d i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ℝ) ≤
        ((advisedConditionalPrecisionComplexityNat
          m n hm hn B w z r a σ + k : ℕ) : ℝ) := by
      push_cast
      linarith only [hMapped, hSource, hkLower]
    have hCostNat :
        oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex d i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤
        advisedConditionalPrecisionComplexityNat
          m n hm hn B w z r a σ + k := by
      exact_mod_cast hCostReal
    exact ⟨i, hi, hCostNat⟩
  have hBound :=
    advisedConditionalPrecisionComplexityNat_le_of_centers
      d n hd hn B e z b a σ
      (advisedConditionalPrecisionComplexityNat m n hm hn B w z r a σ + k)
      hEach
  have hBoundReal :
      (advisedConditionalPrecisionComplexityNat
        d n hd hn B e z b a σ : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        m n hm hn B w z r a σ : ℝ) + (k : ℝ) := by
    exact_mod_cast hBound
  have hLinear :
      2 * Real.logb 2 ((r : ℝ) + 2) + C + 1 ≤
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
    have hMul : 0 ≤ (C + 1) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (by linarith only [hC]) hLog
    dsimp [D]
    nlinarith only [hMul]
  have hCeiling :
      (k : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) + C + 1 := by
    dsimp only [L] at hkUpper
    linarith only [hkUpper]
  linarith only [hBoundReal, hCeiling, hLinear]

end Kolmogorov.PointToSet
