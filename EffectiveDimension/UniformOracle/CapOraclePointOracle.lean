/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.Line.AdvisedChain
import EffectiveDimension.Projections.ConditionalOracleSimulation
import EffectiveDimension.Oracle.ShortestProgram
import EffectiveDimension.Euclidean.PointChainGrid

/-!
# Capping oracle, clause (ii-b), in the uniform model

Point-oracle preservation: `K^{A,x,D}_t(y) = K^{A,x}_t(y) + O(log r)` for the capping oracle
`D = capOracle n hn A x η r` (Lutz–Stull, arXiv:1711.02124v2; Fiedler–Stull, arXiv:2411.16001v2,
Lemma 7(2); Stull, arXiv:2207.12501v2, Lemma 11(ii)).

The library has no finite-advice version of this clause. The proof here: advice only helps
(upper bound); and the oracle `A ⊕ px` describes the cap advice `σ_r` with `O(log r)` bits,
because it computes the canonical `r`-centre of `x` from `r`, and `σ_r` is recoverable from any
`r`-centre of `x` with `O(log r)` bits relative to `A` (`advisedCapAdvice_recoverable_uniform`).
-/

namespace Kolmogorov.PointToSet

/-- The canonical index of the dyadic approximation of `y` at scale `s` costs, relative to
`A ⊕ py`, at most the complexity of `s` plus a constant. (A public copy of a private lemma of
`Line/ConditionalOracleScale.lean`.) -/
theorem capPointIndex_cost (A : Set ℕ) {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℕ, ∀ s : ℕ,
      oracleComplexity (oracleJoin A (pointOracle y))
          (natBits (euclideanCanonicalIndex n (euclideanPointIndex y s))) ≤
        oracleComplexity (oracleJoin A (pointOracle y)) (natBits s) + c := by
  let B : Set ℕ := oracleJoin A (pointOracle y)
  let G : BitString → BitString := fun w =>
    natBits (euclideanCanonicalIndex n (euclideanPointIndex y (decodeBits w)))
  have hGy : ComputableIn {charOracle (pointOracle y)} G :=
    natBits_computable.computableIn.comp
      ((euclideanCanonicalIndex_computable n).computableIn.comp
        ((euclideanPointIndex_computableIn y).comp
          decodeBits_computable.computableIn))
  have hGB : ComputableIn {charOracle B} G := by
    refine RecursiveIn.subst hGy fun g hg => ?_
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact oracle_joins_right A (pointOracle y)
  let F : BitString × BitString →. BitString := fun z => Part.some (G z.1)
  have hF : PartrecIn {charOracle B} F :=
    (hGB.comp (Computable.fst.computableIn)).partrecIn
  obtain ⟨c, hc⟩ := oracle_partial_map_le B F hF
  refine ⟨c, fun s => ?_⟩
  have hmem : natBits (euclideanCanonicalIndex n (euclideanPointIndex y s)) ∈
      F (natBits s, []) := by
    simp only [F, G, Part.mem_some_iff]
    rw [show decodeBits (natBits s) = s from decodeBits_natBits s]
  exact hc (natBits s) [] _ hmem

/-- The oracle `A ⊕ px` describes the cap advice at precision `r` with `O(log r)` bits, with a
constant chosen before `η` and `r`. -/
theorem capAdvice_pointOracle_cost (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η → ∀ r : ℕ,
      (oracleComplexity (oracleJoin A (pointOracle z)) (advisedCapAdvice n hn A z η r) : ℝ) ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  set B := oracleJoin A (pointOracle z) with hB
  obtain ⟨Cr, hCr0, hRec⟩ := advisedCapAdvice_recoverable_uniform n hn A z
  obtain ⟨cRec, hcRec⟩ := oracle_recover_advice B
  obtain ⟨cMap, hcMap⟩ := oracle_condition_map_le B decodeSecond decodeSecond_computable
  obtain ⟨cMono, hcMono⟩ :=
    oraclePrefixComplexityNat_mono_oracle_conditional A B (oracle_joins A (pointOracle z))
  obtain ⟨cIdx, hcIdx⟩ := capPointIndex_cost A z
  obtain ⟨cLog, hcLog⟩ := oracleNatComplexity_log_bound B
  refine ⟨Cr + 2 + cRec + cMap + cMono + cIdx + |cLog|, by positivity, fun η hη r => ?_⟩
  set σ := advisedCapAdvice n hn A z η r with hσ
  set j := euclideanPointIndex z r with hjdef
  set jc := natBits (euclideanCanonicalIndex n j) with hjc
  have hj : dist ((euclideanPresentation n).ι j) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  have h4 : (oraclePrefixComplexityNat A σ jc : ℝ) ≤
      Cr * Real.logb 2 ((r : ℝ) + 2) + Cr := hRec η hη r j hj
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL : 0 ≤ L := capLogScale_nonneg r
  have h1 := hcRec jc σ []
  have h2 := hcMap σ (pairCode [] jc)
  rw [decodeSecond_pairCode] at h2
  have h3 := hcMono σ jc
  have h5 := hcIdx r
  rw [← hB, ← hjdef, ← hjc] at h5
  have h6 : (oracleNatComplexity B r : ℝ) ≤ 2 * Real.logb 2 ((r : ℝ) + 1) + cLog := hcLog r
  have h7 : Real.logb 2 ((r : ℝ) + 1) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hnat : oracleComplexity B σ ≤
      oraclePrefixComplexityNat A σ jc + cMono + cMap + (oracleNatComplexity B r + cIdx) +
        cRec := by
    unfold oracleNatComplexity
    unfold oracleComplexity at h5 ⊢
    omega
  have hreal : (oracleComplexity B σ : ℝ) ≤
      (oraclePrefixComplexityNat A σ jc : ℝ) + cMono + cMap + ((oracleNatComplexity B r : ℝ) +
        cIdx) + cRec := by exact_mod_cast hnat
  have hcoef : (0 : ℝ) ≤ (cRec + cMap + cMono + cIdx + |cLog| : ℝ) * L := by positivity
  have hcl := le_abs_self cLog
  nlinarith

/-- **Capping oracle, clause (ii-b), uniform model.** There is a constant `C`, depending only on
`m`, `n`, `A` and `x`, such that for every `η ≥ 0`, every `y ∈ ℝ^m`, every `t` and every `r`,
`|K^{A,x,D}_t(y) − K^{A,x}_t(y)| ≤ C log₂(r+2) + C` with `D = capOracle n hn A x η r`. -/
theorem capOracle_pointOracle (m n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η →
      ∀ (y : EuclideanSpace ℝ (Fin m)) (t r : ℕ),
        |(uPrecisionComplexityNat m
              (oracleJoin (oracleJoin A (pointOracle x)) (capOracle n hn A x η r)) y t : ℝ) -
            (uPrecisionComplexityNat m (oracleJoin A (pointOracle x)) y t : ℝ)| ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  set B := oracleJoin A (pointOracle x) with hB
  obtain ⟨Ca, hCa0, hCost⟩ := capAdvice_pointOracle_cost n hn A x
  obtain ⟨cu, hcu⟩ := exists_uPrecisionComplexityNat_advised_comparison m B
  obtain ⟨cb, hcb⟩ := exists_uPrecisionComplexityNat_precisionComplexityNat_comparison m B
  obtain ⟨ci, hci⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat m B
  obtain ⟨cRec, hcRec⟩ := oracle_recover_advice B
  obtain ⟨cMap, hcMap⟩ := oracle_condition_map_le B decodeSecond decodeSecond_computable
  refine ⟨Ca + cu + cb + ci + cRec + cMap, by positivity, fun η hη y t r => ?_⟩
  set σ := advisedCapAdvice n hn A x η r with hσ
  have hD : capOracle n hn A x η r = finiteAdviceOracle σ := rfl
  rw [hD]
  have hK : (oracleComplexity B σ : ℝ) ≤ Ca * Real.logb 2 ((r : ℝ) + 2) + Ca := hCost η hη r
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hterm : ∀ v : BitString, oraclePrefixComplexityNat B v [] ≤
      oraclePrefixComplexityNat B v σ + (oracleComplexity B σ + cRec + cMap) := by
    intro v
    have h1 := hcRec σ v []
    have h2 := hcMap v (pairCode [] σ)
    rw [decodeSecond_pairCode] at h2
    unfold oracleComplexity
    omega
  have hadv : advisedPrecisionComplexityNat m B y t [] ≤
      advisedPrecisionComplexityNat m B y t σ + (oracleComplexity B σ + cRec + cMap) := by
    apply toNat_le_toNat_add_of_le_add_of_ne_top _ (advisedPrecisionComplexity_finite m B y t σ)
    exact iInf₂_le_iInf₂_add fun i _ => by exact_mod_cast hterm _
  have hnil := precisionComplexityNat_le_advisedPrecisionComplexityNat_nil m B y t
  have hu1 := (hcu σ y t).1
  have hu2 := (hcu σ y t).2
  have hb1 := (hcb y t).1
  have hb2 := (hcb y t).2
  have hi := hci σ y t
  have hup : uPrecisionComplexityNat m (oracleJoin B (finiteAdviceOracle σ)) y t ≤
      uPrecisionComplexityNat m B y t + (cu + ci + cb) := by omega
  have hdown : uPrecisionComplexityNat m B y t ≤
      uPrecisionComplexityNat m (oracleJoin B (finiteAdviceOracle σ)) y t +
        (oracleComplexity B σ + cRec + cMap + cb + cu) := by omega
  have hupR : (uPrecisionComplexityNat m (oracleJoin B (finiteAdviceOracle σ)) y t : ℝ) ≤
      uPrecisionComplexityNat m B y t + (cu + ci + cb) := by exact_mod_cast hup
  have hdownR : (uPrecisionComplexityNat m B y t : ℝ) ≤
      uPrecisionComplexityNat m (oracleJoin B (finiteAdviceOracle σ)) y t +
        ((oracleComplexity B σ : ℝ) + cRec + cMap + cb + cu) := by exact_mod_cast hdown
  have hcoef : (0 : ℝ) ≤ (cu + cb + ci + cRec + cMap : ℝ) * L := by positivity
  have hcoef' : (0 : ℝ) ≤ Ca * L := by positivity
  rw [abs_le]
  constructor <;> linarith

end Kolmogorov.PointToSet
