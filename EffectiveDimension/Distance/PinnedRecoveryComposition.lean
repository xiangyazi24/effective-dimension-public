/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryAdvisedComplexity
import EffectiveDimension.Line.AdvisedChain

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

def stullRationalCenter (d : ℕ) (i : ℕ) : Fin d → ℚ :=
  stullVectorDecode d (natBits i)

theorem stullRationalCenter_ι (d i : ℕ) :
    (euclideanPresentation d).ι i =
      WithLp.toLp 2 (fun j => (stullRationalCenter d i j : ℝ)) := by
  apply WithLp.ofLp_injective
  funext j
  unfold stullRationalCenter stullVectorDecode natBits
  rw [decodeBits_natBits]
  rfl

theorem stullRationalCenter_code (d i : ℕ) :
    natBits (euclideanCanonicalIndex d i) =
      stullVectorCode d (stullRationalCenter d i) := by
  unfold stullRationalCenter stullVectorDecode stullVectorCode natBits
  rw [decodeBits_natBits]
  rfl

theorem stullRationalCenter_explicit_ι (d : ℕ) (q : Fin d → ℚ) :
    (euclideanPresentation d).ι (decodeBits (stullVectorCode d q)) =
      WithLp.toLp 2 (fun j => (q j : ℝ)) := by
  rw [stullRationalCenter_ι]
  simp only [stullRationalCenter,stullVectorDecode,stullVectorCode,natBits,
    decodeBits_natBits,Encodable.encodek,Option.getD_some]

theorem stullRationalCenter_explicit_code (d : ℕ) (q : Fin d → ℚ) :
    natBits (euclideanCanonicalIndex d (decodeBits (stullVectorCode d q))) =
      stullVectorCode d q := by
  rw [stullRationalCenter_code]
  simp only [stullRationalCenter,stullVectorDecode,stullVectorCode,natBits,
    decodeBits_natBits,Encodable.encodek,Option.getD_some]

theorem stull_initialCenter_attained (A : Set ℕ) (y : Plane)
    (r : ℕ) (σ : BitString) :
    ∃ q : StullRatPoint, dist (rationalPoint q) y < stullRadius r ∧
      advisedPrecisionComplexityNat 2 A y r σ =
        oraclePrefixComplexityNat A (stullVectorCode 2 q) σ := by
  classical
  let S : Set ℕ := {k | ∃ i : ℕ,
    dist ((euclideanPresentation 2).ι i) y < dyadicRadius r ∧
    oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) σ = k}
  let i₀ := euclideanPointIndex y r
  have hS : S.Nonempty :=
    ⟨_,i₀,euclideanPointIndex_spec _ _,rfl⟩
  obtain ⟨i,hi,hmin⟩ := Nat.sInf_mem (s := S) hS
  have hval : advisedPrecisionComplexity 2 A y r σ =
      (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) σ : ENat) := by
    unfold advisedPrecisionComplexity
    refine le_antisymm (iInf_le_of_le i (iInf_le_of_le hi le_rfl)) ?_
    refine le_iInf (fun j => le_iInf (fun hj => ?_))
    apply ENat.natCast_le_natCast.mpr
    rw [hmin]
    exact Nat.sInf_le (show _ ∈ S from ⟨j,hj,rfl⟩)
  have hs : stullRadius r = dyadicRadius r := by simp [stullRadius,dyadicRadius,inv_pow]
  let q := stullRationalCenter 2 i
  refine ⟨q, ?_, ?_⟩
  · rw [hs]
    simpa only [stullRationalCenter_ι,rationalPoint,q] using hi
  · rw [advisedPrecisionComplexityNat,hval,ENat.toNat_natCast,stullRationalCenter_code]

private def stullComposeCondition (p : BitString) : BitString :=
  pairCode (pairCode (decodeSecond p) (decodeFirst (decodeFirst p)))
    (decodeSecond (decodeFirst p))

private theorem stullComposeCondition_computable : Computable stullComposeCondition := by
  have h1 := decodeFirst_computable.comp decodeFirst_computable
  have h2 := decodeSecond_computable.comp decodeFirst_computable
  exact (pairCode_computable.comp
    ((pairCode_computable.comp (decodeSecond_computable.pair h1)).pair h2)).of_eq
    (fun _ => rfl)

/-- Paying for an arbitrary short scalar-distance output suffices to
use the three-precision recovery. Advice stays in the condition. -/
theorem stull_prefix_conditional_chain (B : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w q v σ : BitString,
      (oraclePrefixComplexityNat B w (pairCode q σ) : ℝ) ≤
        (oraclePrefixComplexityNat B v (pairCode q σ) : ℝ) +
        (oraclePrefixComplexityNat B w (pairCode (pairCode v q) σ) : ℝ) + c := by
  obtain ⟨cMap,hMap⟩ := oracle_condition_map_le B stullComposeCondition
    stullComposeCondition_computable
  obtain ⟨cChain,hChain⟩ := oracle_string_chain_in_context B
  obtain ⟨cProj,hProj⟩ := oracle_output_map_le B decodeSecond decodeSecond_computable
  refine ⟨|cChain| + (cMap+cProj : ℕ),by positivity,?_⟩
  intro w q v σ
  let d := pairCode q σ
  have h₁ := hMap w (pairCode d v)
  simp only [d,stullComposeCondition,decodeFirst_pairCode,decodeSecond_pairCode] at h₁
  have h₂ := (hChain d v w).1
  have h₃ := hProj (pairCode v w) d
  rw [decodeSecond_pairCode] at h₃
  have h₁' :
      (oraclePrefixComplexityNat B w (pairCode d v) : ℝ) ≤
      (oraclePrefixComplexityNat B w (pairCode (pairCode v q) σ) : ℝ) + cMap := by
    exact_mod_cast h₁
  have h₃' :
      (oraclePrefixComplexityNat B w d : ℝ) ≤
        (oraclePrefixComplexityNat B (pairCode v w) d : ℝ) + cProj := by
    exact_mod_cast h₃
  change (oraclePrefixComplexityNat B w d : ℝ) ≤ _
  push_cast
  linarith [le_abs_self cChain]

end Kolmogorov.PointToSet
