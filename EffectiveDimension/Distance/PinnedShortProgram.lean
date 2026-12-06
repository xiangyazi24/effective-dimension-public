/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRadialDecoder
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane)

abbrev StullProgramSearchInput := StullSearchInput × ℕ × BitString

private def stullCanonicalCode (w : BitString) : BitString :=
  stullVectorCode 2 (stullVectorDecode 2 w)

private def stullCanonicalTest (x : Plane) (aw : StullProgramSearchInput × BitString) : Prop :=
  aw.2 = stullCanonicalCode aw.2 ∧
    stullAccept x aw.1.1 (stullVectorDecode 2 aw.2)

/-- A qualifying center is the canonical output of the fixed optimal
source-oracle machine, with the supplied finite condition and cap. -/
def stullProgramAccept (A : Set ℕ) (x : Plane)
    (a : StullProgramSearchInput) (w : BitString) : Prop :=
  oraclePrefixComplexityNat A w a.2.2 ≤ a.2.1 ∧ stullCanonicalTest x (a,w)

theorem stullProgramAccept_iff (A : Set ℕ) (x : Plane)
    (a : StullProgramSearchInput) (w : BitString) :
    stullProgramAccept A x a w ↔
      oraclePrefixComplexityNat A w a.2.2 ≤ a.2.1 ∧
      w = stullVectorCode 2 (stullVectorDecode 2 w) ∧
      stullAccept x a.1 (stullVectorDecode 2 w) := Iff.rfl

private theorem stullCanonical_computable :
    Computable (fun w : BitString => decide (w = stullCanonicalCode w)) := by
  have hCanon : Computable stullCanonicalCode :=
    (stullVectorCode_computable 2).comp (stullVectorDecode_computable 2)
  have heq₂ : Computable (fun p : BitString × BitString => decide (p.1 = p.2)) :=
    (Primrec.eq : PrimrecRel ((· = ·) : BitString → BitString → Prop)).decide.to_comp
  have heqMap : Computable (fun w : BitString => (w, stullCanonicalCode w)) :=
    (Computable.id : Computable (fun w : BitString => w)).pair hCanon
  exact @Computable.comp BitString (BitString × BitString) Bool _ _ _
    (fun p => decide (p.1 = p.2)) (fun w => (w, stullCanonicalCode w)) heq₂ heqMap

private theorem stullInputComputable :
    Computable (fun aw : StullProgramSearchInput × BitString =>
      (aw.1.1,stullVectorDecode 2 aw.2)) :=
  (Computable.fst.comp Computable.fst).pair
    ((stullVectorDecode_computable 2).comp Computable.snd)

private theorem stullCanonicalAux_isREIn (B : Set ℕ) :
    IsREIn B (fun aw : StullProgramSearchInput × BitString =>
      aw.2 = stullCanonicalCode aw.2) := by
  have h : IsREIn B (fun w : BitString => w = stullCanonicalCode w) :=
    isREIn_of_computable_decide stullCanonical_computable
  exact h.comp ComputableIn.snd

private theorem stullRadialAux_isREIn (B : Set ℕ) (x : Plane)
    (hR : IsREIn B (fun ap : StullSearchInput × StullRatPoint =>
      stullAccept x ap.1 ap.2)) :
    IsREIn B (fun aw : StullProgramSearchInput × BitString =>
      stullAccept x aw.1.1 (stullVectorDecode 2 aw.2)) :=
  @IsREIn.comp (StullProgramSearchInput × BitString) (StullSearchInput × StullRatPoint)
    _ _ B (fun ap => stullAccept x ap.1 ap.2) hR
    (fun aw => (aw.1.1,stullVectorDecode 2 aw.2)) stullInputComputable.computableIn

private theorem stullCanonicalTest_isREIn (B : Set ℕ) (x : Plane)
    (hR : IsREIn B (fun ap : StullSearchInput × StullRatPoint =>
      stullAccept x ap.1 ap.2)) :
    IsREIn B (stullCanonicalTest x) :=
  (stullCanonicalAux_isREIn B).and (stullRadialAux_isREIn B x hR)

private theorem stullCost_iff (A : Set ℕ) (a : StullProgramSearchInput) (w : BitString) :
    (∃ p : BitString, p.length ≤ a.2.1 ∧
      produces (optimalOraclePrefix A) p a.2.2 w) ↔
      oraclePrefixComplexityNat A w a.2.2 ≤ a.2.1 := by
  constructor
  · rintro ⟨p, hp, hw⟩
    apply ENat.natCast_le_natCast.mp
    rw [oraclePrefixComplexity_coe]
    exact (KP_le_programLength_of_produces hw).trans
      (ENat.natCast_le_natCast.mpr hp)
  · intro hw
    obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top
      (exists_optimalOraclePrefix_finite A w a.2.2)
    refine ⟨p, ENat.natCast_le_natCast.mp ?_, hp⟩
    change (programLength p : ENat) ≤ (a.2.1 : ENat)
    rw [hlen]
    change oraclePrefixComplexity A w a.2.2 ≤ (a.2.1 : ENat)
    rw [← oraclePrefixComplexity_coe]
    exact ENat.natCast_le_natCast.mpr hw

/-- A single partial decoder, relative to the observer oracle, finds a short
source program's canonical output passing both radial tests. The cap and advice
are finite inputs and the successful program is not supplied. -/
theorem stull_firstHit_optimal (A B : Set ℕ) (x : Plane)
    (hAB : TuringReducible (charOracle A) (charOracle B))
    (hR : IsREIn B (fun ap : StullSearchInput × StullRatPoint =>
      stullAccept x ap.1 ap.2)) :
    ∃ F : StullProgramSearchInput →. BitString,
      PartrecIn {charOracle B} F ∧
      (∀ a w, w ∈ F a → stullProgramAccept A x a w) ∧
      (∀ a, (F a).Dom ↔ ∃ w, stullProgramAccept A x a w) := by
  have hU : PartrecIn {charOracle A} (optimalOraclePrefix A) :=
    (isDecompressorIn_iff_partrecIn _ _).mp (exists_optimalOraclePrefix_spec A).1
  have hcap : Computable (fun a : StullProgramSearchInput => a.2.1) :=
    Computable.fst.comp Computable.snd
  have hadv : Computable (fun a : StullProgramSearchInput => a.2.2) :=
    Computable.snd.comp Computable.snd
  obtain ⟨F, hF, hSound, hDom⟩ :=
    pinned_shortOutput_of_isREIn A B hAB (optimalOraclePrefix A) hU
      (fun a : StullProgramSearchInput => a.2.1) (fun a : StullProgramSearchInput => a.2.2)
      hcap hadv (stullCanonicalTest x) (stullCanonicalTest_isREIn B x hR)
  refine ⟨F, hF, ?_, ?_⟩
  · intro a w hw
    obtain ⟨p, hp, hu, ht⟩ := hSound a w hw
    exact ⟨(stullCost_iff A a w).1 ⟨p, hp, hu⟩, ht⟩
  · intro a
    rw [hDom]
    constructor
    · rintro ⟨w, p, hp, hu, ht⟩
      exact ⟨w, (stullCost_iff A a w).1 ⟨p, hp, hu⟩, ht⟩
    · rintro ⟨w, hc, ht⟩
      obtain ⟨p, hp, hu⟩ := (stullCost_iff A a w).2 hc
      exact ⟨w, p, hp, hu, ht⟩

end Kolmogorov.PointToSet
