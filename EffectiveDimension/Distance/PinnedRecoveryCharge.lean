/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryDecoder
import EffectiveDimension.Oracle.ShortestProgram

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane)

/-- Recursive encoding for all finite program parameters of recovery. -/
def stullRecoveryDataCode (a : StullRecoveryData) : BitString :=
  natBits (@Encodable.encode _ (@Primcodable.toEncodable _ _) a)

private def stullRecoveryDataDecode (b : BitString) : StullRecoveryData :=
  (@Encodable.decode _ (@Primcodable.toEncodable _ _) (decodeBits b)).getD
    ((0,0,0),(0,0),(0,0))

private theorem stullRecoveryDataDecode_code (a : StullRecoveryData) :
    stullRecoveryDataDecode (stullRecoveryDataCode a) = a := by
  simp only [stullRecoveryDataDecode, stullRecoveryDataCode, natBits, decodeBits_natBits,
    Encodable.encodek, Option.getD_some]

private theorem stullRecoveryDataDecode_computable :
    Computable stullRecoveryDataDecode :=
  Computable.option_getD (Computable.decode.comp decodeBits_computable)
    (Computable.const (((0,0,0),(0,0),(0,0)) : StullRecoveryData))

/-- Keep the project convention of pairing a rational condition with
its finite advice. Here the rational condition internally pairs the
scalar-radius code with the coarse location code. -/
def stullRecoveryConditionCode (a : StullRecoveryCondition) : BitString :=
  pairCode (pairCode a.2.1 a.1) a.2.2

private def stullRecoveryConditionDecode (q : BitString) : StullRecoveryCondition :=
  (decodeSecond (decodeFirst q),decodeFirst (decodeFirst q),decodeSecond q)

private theorem stullRecoveryConditionDecode_code (a : StullRecoveryCondition) :
    stullRecoveryConditionDecode (stullRecoveryConditionCode a) = a := by
  simp [stullRecoveryConditionDecode, stullRecoveryConditionCode,
    decodeFirst_pairCode, decodeSecond_pairCode]

private theorem stullRecoveryConditionDecode_computable :
    Computable stullRecoveryConditionDecode := by
  exact (decodeSecond_computable.comp decodeFirst_computable).pair
    ((decodeFirst_computable.comp decodeFirst_computable).pair decodeSecond_computable)

/-- Optimal prefix decompression charges the parameter code and a single
fixed simulation constant; it does not charge the original finite
advice or the successful short program. -/
theorem stull_recoveryDecoder_prefixCharge (A : Set ℕ) (x : Plane) :
    let B := oracleJoin A (pointOracle x)
    ∃ (F : StullProgramSearchInput →. BitString) (D : StullRecoveryInput →. BitString),
      (∀ a, D a = (F (stullRecoverySearch a)).map (fun p =>
        stullLocalGridCode p a.2.1.1 a.2.2.2.1 a.2.2.2.2)) ∧
      (∀ a p, p ∈ F a → stullProgramAccept A x a p) ∧
      (∀ a, (F a).Dom ↔ ∃ p, stullProgramAccept A x a p) ∧
      PartrecIn {charOracle B} D ∧
      (∀ a w, w ∈ D a → ∃ p, stullProgramAccept A x (stullRecoverySearch a) p ∧
        w = stullLocalGridCode p a.2.1.1 a.2.2.2.1 a.2.2.2.2) ∧
      (∀ a, (D a).Dom ↔ ∃ p, stullProgramAccept A x (stullRecoverySearch a) p) ∧
      ∃ c : ℕ, ∀ a w, w ∈ D a →
        oraclePrefixComplexityNat B w (stullRecoveryConditionCode a.1) ≤
          oracleComplexity B (stullRecoveryDataCode a.2) + c := by
  let B := oracleJoin A (pointOracle x)
  change ∃ (F : StullProgramSearchInput →. BitString) (D : StullRecoveryInput →. BitString), _
  obtain ⟨S,D,hSD,hS,hSdom,hD,hSound,hDom⟩ := stull_recoveryDecoder A x
  let F (s : BitString × BitString) := D
    (stullRecoveryConditionDecode s.2,stullRecoveryDataDecode s.1)
  have hF : PartrecIn {charOracle B} F :=
    hD.comp ((stullRecoveryConditionDecode_computable.comp Computable.snd).pair
      (stullRecoveryDataDecode_computable.comp Computable.fst)).computableIn
  obtain ⟨cM,hM⟩ := oracle_partial_map_le B F hF
  obtain ⟨cI,hI⟩ := oracle_condition_map_le B (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  refine ⟨S,D,hSD,hS,hSdom,hD,hSound,hDom,cM+cI,?_⟩
  intro a w hw
  let b := stullRecoveryDataCode a.2
  let q := stullRecoveryConditionCode a.1
  have hw' : w ∈ F (b,q) := by
    simpa only [b,q,F,stullRecoveryConditionDecode_code,stullRecoveryDataDecode_code] using hw
  have h₁ := hM b q w hw'
  have h₂ := hI b q
  change oraclePrefixComplexityNat B w q ≤ oraclePrefixComplexityNat B b [] + _
  omega

end Kolmogorov.PointToSet
