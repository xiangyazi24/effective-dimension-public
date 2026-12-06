/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FibreSearch
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Euclidean.OneDimensionalPresentation

/-! Short descriptions of the source budget and the actual first hit
with the finite query in the condition. Lutz–Stull, MFCS Lemma 8. -/

namespace Kolmogorov.PointToSet

open scoped Computability BigOperators

private theorem fibreBudget_search_partrecIn (B : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2)) :
    PartrecIn {charOracle B}
      (fun s : BitString × BitString =>
        budgetedSearchOutput B T hT (decodeFirst s.2) (decodeSecond s.2)
          (decodeBits s.1)) := by
  let E := budgetedSearchRecord B T
  let hE := budgetedSearchRecord_uniformlyREIn B T hT
  have hfst : Computable (@Prod.fst BitString BitString) := Computable.fst
  have hsnd : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hd₁ := decodeFirst_computable.comp hsnd
  have hd₂ := decodeSecond_computable.comp hsnd
  have hpair := pairCode_computable.comp (hd₁.pair hd₂)
  have hbits := natBits_computable.comp (decodeBits_computable.comp hfst)
  have hp := pairCode_computable.comp (hpair.pair hbits)
  have hargs := hp.pair (Computable.const (0 : ℕ))
  have hn := (enumRecord_partrecIn B E hE).comp hargs.computableIn
  have h₂ : Computable (@Prod.snd (BitString × BitString) BitString) := Computable.snd
  exact hn.map ((decodeSecond_computable.comp h₂).computableIn.to₂)

/-- A decoder can read the finite query as a condition rather than
paying to encode it in the program. The original advice is still passed
unchanged to the machine whose programs are being enumerated. -/
theorem fibreSearchOutput_description_of_budget (d : ℕ) (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) :
    ∃ C : ℕ, ∀ σ query budget word,
      word ∈ fibreSearchOutput d B c M σ query budget →
      oraclePrefixComplexityNat B word (pairCode σ query) ≤
        oraclePrefixComplexityNat B (natBits budget) (pairCode σ query) + C := by
  let F : BitString × BitString →. BitString := fun s =>
    fibreSearchOutput d B c M (decodeFirst s.2) (decodeSecond s.2) (decodeBits s.1)
  have hF : PartrecIn {charOracle B} F :=
    fibreBudget_search_partrecIn B _ (fibreSearchTest_computable d c M)
  obtain ⟨C, hC⟩ := oracle_partial_map_le B F hF
  refine ⟨C, ?_⟩
  intro σ query budget word hw
  apply hC _ _ _
  simpa only [F, decodeFirst_pairCode, decodeSecond_pairCode, natBits, decodeBits_natBits] using hw

/-- The source's advised precision budget has a logarithmic binary
description, uniformly in its finite advice and the extra query. The
factor (2) comes from self-delimiting natural coding. -/
theorem fibreSourceBudget_description (d : ℕ) (B : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, ∀ (σ query : BitString) (r : ℕ),
      (oraclePrefixComplexityNat B
        (natBits (advisedPrecisionComplexityNat d B z r σ)) (pairCode σ query) : ℝ) ≤
          2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ j : Fin d, |z j|)
  have hz (j : Fin d) : |z j| ≤ (R : ℝ) :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (z i)) (Finset.mem_univ j)).trans hR.le
  obtain ⟨M₀, hM₀, hShell⟩ := euclideanPrecisionComplexity_linear_shell B d R
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat d B
  obtain ⟨b, hb⟩ := oracle_condition_map_le B
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨c, hc⟩ := oracleNatComplexity_log_bound B
  let M : ℝ := M₀ + (a : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨2 * Real.logb 2 M + c + b, ?_⟩
  intro σ query r
  let k := advisedPrecisionComplexityNat d B z r σ
  have ha' : (k : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) + (a : ℝ) := by
    exact_mod_cast ha σ z r
  have hscale : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hm := mul_le_mul_of_nonneg_left hscale (show 0 ≤ (a : ℝ) + 1 by positivity)
  have hk : (k : ℝ) + 1 ≤ M * ((r : ℝ) + 2) := by
    dsimp [M]
    linarith only [ha', hShell z hz r, hm]
  have hlog : Real.logb 2 ((k : ℝ) + 1) ≤
      Real.logb 2 M + Real.logb 2 ((r : ℝ) + 2) := by
    rw [← Real.logb_mul hM.ne' (by positivity : (r : ℝ) + 2 ≠ 0)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hk
  have hb' : (oraclePrefixComplexityNat B (natBits k) (pairCode σ query) : ℝ) ≤
      (oracleNatComplexity B k : ℝ) + (b : ℝ) := by
    exact_mod_cast (show oraclePrefixComplexityNat B (natBits k) (pairCode σ query) ≤
      oracleNatComplexity B k + b from hb (natBits k) (pairCode σ query))
  change (oraclePrefixComplexityNat B (natBits k) (pairCode σ query) : ℝ) ≤ _
  linarith only [hb', hc k, hlog]

/-- An actual hit at the advised source budget has logarithmic
conditional description length. Both advice and query are conditions. -/
theorem fibreSearchOutput_log_description (d : ℕ) (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, ∀ (σ query word : BitString) (r : ℕ),
      word ∈ fibreSearchOutput d B c M σ query
        (advisedPrecisionComplexityNat d B z r σ) →
      (oraclePrefixComplexityNat B word (pairCode σ query) : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨a, ha⟩ := fibreSearchOutput_description_of_budget d B c M
  obtain ⟨b, hb⟩ := fibreSourceBudget_description d B z
  refine ⟨b + (a : ℝ), ?_⟩
  intro σ query word r hw
  have hh := ha σ query _ word hw
  have hh' : (oraclePrefixComplexityNat B word (pairCode σ query) : ℝ) ≤
      (oraclePrefixComplexityNat B
        (natBits (advisedPrecisionComplexityNat d B z r σ)) (pairCode σ query) : ℝ) + a := by
    exact_mod_cast hh
  linarith only [hh', hb σ query r]

private def fibreBudget_packQuery (w : BitString) : BitString :=
  let data := decodeFirst w
  let v := decodeSecond data
  pairCode (decodeFirst data) (pairCode (decodeFirst v)
    (pairCode (decodeSecond v) (decodeSecond w)))

private theorem fibreBudget_packQuery_computable : Computable fibreBudget_packQuery := by
  have hA := decodeFirst_computable.comp decodeFirst_computable
  have hB := decodeSecond_computable.comp decodeFirst_computable
  have hV := decodeFirst_computable.comp hB
  have hT := decodeSecond_computable.comp hB
  have hTR := pairCode_computable.comp (hT.pair decodeSecond_computable)
  have hVTR := pairCode_computable.comp (hV.pair hTR)
  have h := pairCode_computable.comp (hA.pair hVTR)
  exact h

/-- The normal and scalar can be received as separate finite data
in the condition. Only the missing precision and the length
budget are charged to the program. -/
theorem fibreSearchOutput_log_description_of_codes {d : ℕ} (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, ∀ (σ word : BitString) (v : Fin d → ℚ) (t : ℚ) (r : ℕ),
      word ∈ fibreSearchOutput d B c M σ (fibreSearchQuery v t r)
        (advisedPrecisionComplexityNat d B z r σ) →
      (oraclePrefixComplexityNat B word (pairCode σ
        (pairCode (rationalEuclideanVectorCode d v)
          (rationalEuclideanVectorCode 1 (fun _ => t)))) : ℝ) ≤
        4 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨a, ha⟩ := fibreSearchOutput_log_description d B c M z
  obtain ⟨b, hb⟩ := oracle_condition_map_le B fibreBudget_packQuery fibreBudget_packQuery_computable
  obtain ⟨c₁, hc⟩ := oracle_conditional_remove_short_info B
  obtain ⟨d₁, hd⟩ := oracleNatComplexity_log_bound B
  refine ⟨a + (b : ℝ) + (c₁ : ℝ) + d₁, ?_⟩
  intro σ word v t r hw
  let data := pairCode σ (pairCode (rationalEuclideanVectorCode d v)
    (rationalEuclideanVectorCode 1 (fun _ => t)))
  let query := fibreSearchQuery v t r
  have hmap : oraclePrefixComplexityNat B word (pairCode data (natBits r)) ≤
      oraclePrefixComplexityNat B word (pairCode σ query) + b := by
    simpa only [data, query, fibreBudget_packQuery, fibreSearchQuery,
      decodeFirst_pairCode, decodeSecond_pairCode] using hb word (pairCode data (natBits r))
  have hbound : (oraclePrefixComplexityNat B word data : ℝ) ≤
      (oraclePrefixComplexityNat B word (pairCode σ query) : ℝ) +
        (oracleNatComplexity B r : ℝ) + (b : ℝ) + (c₁ : ℝ) := by
    have hx := hc word data (natBits r)
    change _ ≤ _ + oracleNatComplexity B r + c₁ at hx
    exact_mod_cast (show oraclePrefixComplexityNat B word data ≤
      oraclePrefixComplexityNat B word (pairCode σ query) + oracleNatComplexity B r + b + c₁ by omega)
  have hlog : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  change (oraclePrefixComplexityNat B word data : ℝ) ≤ _
  linarith only [hbound, hd r, hlog, ha σ query word r hw]

end Kolmogorov.PointToSet
