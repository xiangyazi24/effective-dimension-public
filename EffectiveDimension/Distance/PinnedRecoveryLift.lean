/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryCharge

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

private def stullLiftArgument (w : BitString × BitString) : BitString :=
  let k := decodeBits (decodeSecond w.2)
  stullLiftCode w.1 (k / 2^38) (k % 2^38)

private def stullLiftArgumentTuple (w : BitString × BitString) :
    (BitString × ℕ) × ℕ :=
  let k := decodeBits (decodeSecond w.2)
  ((w.1,k/2^38),k%2^38)

private theorem stullLiftArgumentTuple_computable : Computable stullLiftArgumentTuple := by
  have hf : Computable (fun w : BitString × BitString =>
      decodeBits (decodeSecond w.2)) :=
    decodeBits_computable.comp (decodeSecond_computable.comp Computable.snd)
  have hd : Computable (fun w : BitString × BitString =>
      decodeBits (decodeSecond w.2) / (2^38 : ℕ)) :=
    Primrec.nat_div.to_comp.comp hf (Computable.const (2^38 : ℕ))
  have hm : Computable (fun w : BitString × BitString =>
      decodeBits (decodeSecond w.2) % (2^38 : ℕ)) :=
    Primrec.nat_mod.to_comp.comp hf (Computable.const (2^38 : ℕ))
  exact (Computable.fst.pair hd).pair hm

private theorem stullLiftArgument_computable : Computable stullLiftArgument := by
  have h := @Computable.comp (BitString × BitString) ((BitString × ℕ) × ℕ) BitString
    _ _ _ (fun p => stullLiftCode p.1.1 p.1.2 p.2) stullLiftArgumentTuple
    stullLiftCode_computable stullLiftArgumentTuple_computable
  exact h.of_eq (fun _ => rfl)

private theorem stullLiftArgument_eq
    (s σ : BitString) (r u : ℕ) (hu : u < 2^38) :
    stullLiftArgument (s, pairCode σ (natBits (r*2^38+u))) = stullLiftCode s r u := by
  simp only [stullLiftArgument, decodeSecond_pairCode,natBits,decodeBits_natBits]
  have hd : (r*2^38+u)/(2^38 : ℕ) = r := by
    norm_num at hu ⊢
    omega
  have hm : (r*2^38+u)%(2^38 : ℕ) = u := by
    norm_num at hu ⊢
    omega
  rw [hd,hm]

/-- Refinement from any coarse rational center preserves the original
source-side finite condition and costs only a logarithmic term. -/
theorem stull_refine_short_center (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Plane) (r : ℕ) (σ : BitString) (q : StullRatPoint),
      dist (rationalPoint q) y < stullRadius r →
      ∃ p : StullRatPoint, dist (rationalPoint p) y < stullRadius (r+12) ∧
        (oraclePrefixComplexityNat A (stullVectorCode 2 p) σ : ℝ) ≤
          (oraclePrefixComplexityNat A (stullVectorCode 2 q) σ : ℝ) +
            2*Real.logb 2 ((r : ℝ)+2) + C := by
  obtain ⟨cM,hM⟩ := oracle_partial_map_le A
    (fun w => Part.some (stullLiftArgument w)) stullLiftArgument_computable.partrecIn
  obtain ⟨cI,hI⟩ := oracle_condition_map_le A decodeFirst decodeFirst_computable
  obtain ⟨cR,hR⟩ := oracle_conditional_remove_short_info A
  obtain ⟨cN,hN⟩ := oracleNatComplexity_log_bound A
  refine ⟨((cM+cI+cR : ℕ) : ℝ)+|cN|+76, by positivity, ?_⟩
  intro y r σ q hq
  obtain ⟨u,hu,p,hp,hclose⟩ := stullLiftCode_witness q y r hq
  let k := r*2^38+u
  let τ := natBits k
  let w := stullVectorCode 2 p
  let s := stullVectorCode 2 q
  have hw : w ∈ Part.some (stullLiftArgument (s,pairCode σ τ)) := by
    rw [stullLiftArgument_eq s σ r u hu, hp]
    exact Part.mem_some _
  have hmap := hM s (pairCode σ τ) w hw
  have hcond := hI s (pairCode σ τ)
  rw [decodeFirst_pairCode] at hcond
  have hrem := hR w σ τ
  have hnat : oraclePrefixComplexityNat A w σ ≤
      oraclePrefixComplexityNat A s σ + oracleComplexity A τ + (cM+cI+cR) := by omega
  have hcast : (oraclePrefixComplexityNat A w σ : ℝ) ≤
      (oraclePrefixComplexityNat A s σ : ℝ) + (oracleComplexity A τ : ℝ) +
        ((cM+cI+cR : ℕ) : ℝ) := by exact_mod_cast hnat
  have hklin : k+1 ≤ 2^38*(r+2) := by
    dsimp [k]
    omega
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (k : ℝ)+1)
    (show (k : ℝ)+1 ≤ (2:ℝ)^38*((r:ℝ)+2) by exact_mod_cast hklin)
  rw [Real.logb_mul (by positivity : (2:ℝ)^38 ≠ 0) (by positivity : (r:ℝ)+2 ≠ 0),
    Real.logb_pow] at hl
  simp at hl
  have hc := hN k
  change (oracleComplexity A τ : ℝ) ≤ _ at hc
  exact ⟨p,hclose,by linarith [le_abs_self cN]⟩

end Kolmogorov.PointToSet
