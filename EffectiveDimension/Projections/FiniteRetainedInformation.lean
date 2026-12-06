/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Projections.ConditionalOracleSimulation

/-! Lutz–Stull, Section 4.1: the retained direction coordinates enter as a
finite grid word, so the side information computed from a direction code
stays a finite string throughout. -/

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem finiteInfo_pair_computable (f g : BitString → BitString)
    (hf : Computable f) (hg : Computable g) :
    Computable (fun x => pairCode (f x) (g x)) := by
  have h := pairCode_computable.comp (hf.pair hg)
  exact h

/-- Conditioning on a second finite word can reduce the
conditional complexity by at most the original direction/word mutual
information and an explicit chain error. The first condition is
`g X`, computably obtained from the same finite direction word. -/
theorem oracle_finite_retained_information (B : Set ℕ)
    (g : BitString → BitString) (hg : Computable g) :
    ∃ c : ℝ, ∀ X Z : BitString,
      (oraclePrefixComplexityNat B X (g X) : ℝ) ≤
        (oraclePrefixComplexityNat B X (pairCode (g X) Z) : ℝ) +
        ((oracleComplexity B X : ℝ) + (oracleComplexity B Z : ℝ) -
          (oracleComplexity B (pairCode X Z) : ℝ)) +
        2 * Real.logb 2 ((oracleComplexity B (g X) : ℝ) + 1) + c := by
  obtain ⟨cC, hC⟩ := oracle_string_chain_quantitative B
  obtain ⟨cG, hG⟩ := oracle_output_map_le B (fun x => pairCode (g x) x)
    (finiteInfo_pair_computable g id hg Computable.id)
  let f : BitString → BitString := fun p =>
    pairCode (decodeSecond p) (decodeSecond (decodeFirst p))
  have hf : Computable f := finiteInfo_pair_computable _ _
    decodeSecond_computable (decodeSecond_computable.comp decodeFirst_computable)
  obtain ⟨cF, hF⟩ := oracle_output_map_le B f hf
  obtain ⟨c0, h0⟩ := oracle_condition_map_le B
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨3*cC + cG + cF + c0, ?_⟩
  intro X Z
  have hG' : (oracleComplexity B (pairCode (g X) X) : ℝ) ≤
      (oracleComplexity B X : ℝ) + cG := by
    exact_mod_cast (show oracleComplexity B (pairCode (g X) X) ≤ oracleComplexity B X + cG from hG X [])
  have hF' : (oracleComplexity B (pairCode X Z) : ℝ) ≤
      (oracleComplexity B (pairCode (pairCode (g X) Z) X) : ℝ) + cF := by
    have h := hF (pairCode (pairCode (g X) Z) X) []
    simp only [f, decodeSecond_pairCode, decodeFirst_pairCode] at h
    exact_mod_cast h
  have h0' : (oraclePrefixComplexityNat B Z (g X) : ℝ) ≤
      (oracleComplexity B Z : ℝ) + c0 := by
    exact_mod_cast h0 Z (g X)
  linarith (config := { transparency := .reducible }) only [(hC (g X) X).2, (hC (g X) Z).1,
    (hC (pairCode (g X) Z) X).1, hG', hF', h0']

/-- The information budget can be paid by the drop in word complexity
between the base oracle and a stronger oracle that cheaply describes the
finite direction code. No exact retained-coordinate oracle enters. -/
theorem oracle_finite_word_information_le_oracle_saving
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O) :
    ∃ c : ℝ, ∀ X Z : BitString,
      (oracleComplexity B X : ℝ) + (oracleComplexity B Z : ℝ) -
          (oracleComplexity B (pairCode X Z) : ℝ) ≤
        (oracleComplexity B Z : ℝ) - (oracleComplexity O Z : ℝ) +
          (oracleComplexity O X : ℝ) +
          2 * Real.logb 2 ((oracleComplexity B X : ℝ) + 1) + c := by
  obtain ⟨cB, hB⟩ := oracle_string_chain_quantitative B
  obtain ⟨cO, hO⟩ := oracle_string_chain_quantitative O
  obtain ⟨cM, hM⟩ := oraclePrefixComplexityNat_mono_oracle_conditional B O hBO
  obtain ⟨cP, hP⟩ := oracle_output_map_le O decodeSecond decodeSecond_computable
  refine ⟨cB+cO+cM+cP, ?_⟩
  intro X Z
  have hM' : (oraclePrefixComplexityNat O Z X : ℝ) ≤
      (oraclePrefixComplexityNat B Z X : ℝ) + cM := by
    exact_mod_cast hM Z X
  have hP' : (oracleComplexity O Z : ℝ) ≤
      (oracleComplexity O (pairCode X Z) : ℝ) + cP := by
    have h := hP (pairCode X Z) []
    rw [decodeSecond_pairCode] at h
    exact_mod_cast h
  linarith (config := { transparency := .reducible }) only [(hB X Z).2, (hO X Z).1, hM', hP']

/-- Finite transfer for the condition-first paired direction code. In the
direction application, `G` is the retained grid block, `X` is the omitted
block at the very same scale, and `Z` is the word for the base point.
The slope parameter is not weakened by this transfer; the oracle saving
and finite-code/error terms are charged separately. -/
theorem oracle_finite_paired_retained_transfer
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O) :
    ∃ c : ℝ, ∀ (G X Z : BitString) (u : ℕ) (loss C : ℝ),
      (1-loss) * (u : ℝ) - C ≤ (oraclePrefixComplexityNat B X G : ℝ) →
      (1-loss) * (u : ℝ) - C ≤
        (oraclePrefixComplexityNat B X (pairCode G Z) : ℝ) +
        ((oracleComplexity B Z : ℝ) - (oracleComplexity O Z : ℝ)) +
        (oracleComplexity O (pairCode G X) : ℝ) +
        2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
        2 * Real.logb 2 ((oracleComplexity B (pairCode G X) : ℝ) + 1) + c := by
  obtain ⟨cR, hR⟩ := oracle_finite_retained_information B decodeFirst decodeFirst_computable
  obtain ⟨cI, hI⟩ := oracle_finite_word_information_le_oracle_saving B O hBO
  obtain ⟨cP, hP⟩ := oracle_output_map_le B decodeSecond decodeSecond_computable
  let f (x y : BitString) : BitString := pairCode (decodeFirst y) x
  have hf : Computable₂ f := by
    change Computable (fun z : BitString × BitString => pairCode (decodeFirst z.2) z.1)
    have hfst : Computable (@Prod.fst BitString BitString) := Computable.fst
    have hsnd : Computable (@Prod.snd BitString BitString) := Computable.snd
    have h := pairCode_computable.comp ((decodeFirst_computable.comp hsnd).pair hfst)
    exact h
  obtain ⟨cF, hF⟩ := oracle_output_condition_map_le B f hf
  refine ⟨cR+cI+cP+cF, ?_⟩
  intro G X Z u loss C hSlope
  have hP' : (oraclePrefixComplexityNat B X G : ℝ) ≤
      (oraclePrefixComplexityNat B (pairCode G X) G : ℝ) + cP := by
    have h := hP (pairCode G X) G
    rw [decodeSecond_pairCode] at h
    exact_mod_cast h
  have hF' : (oraclePrefixComplexityNat B (pairCode G X) (pairCode G Z) : ℝ) ≤
      (oraclePrefixComplexityNat B X (pairCode G Z) : ℝ) + cF := by
    have h := hF X (pairCode G Z)
    simp only [f, decodeFirst_pairCode] at h
    exact_mod_cast h
  have hR' := hR (pairCode G X) Z
  rw [decodeFirst_pairCode] at hR'
  linarith (config := { transparency := .reducible }) only [hSlope, hP', hF', hR', hI (pairCode G X) Z]

end Kolmogorov.PointToSet
