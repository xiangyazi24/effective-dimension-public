/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OracleRankLength

/-!
# Short ranks conditioned on a long parameter

A uniformly enumerable relation whose parameter is a framed pair of a
short key `s` and a long condition `v` codes each member of the section by
its rank, conditionally on `v`: only the short key and the rank are paid
for, not the condition. This is the conditional version of
`exists_oracleComplexity_le_short_rank`.
-/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

/-- Partial computation from a self-delimiting description and the condition. -/
private theorem conditional_parameter_cost (A : Set ℕ)
    (F : BitString × BitString →. BitString)
    (hF : PartrecIn {charOracle A} F) :
    ∃ c : ℕ, ∀ s a w, w ∈ F (s, a) →
      oraclePrefixComplexityNat A w a ≤ oracleComplexity A s + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pa =>
    (U (pa.1, [])).bind (fun s => F (s, pa.2))
  have hU := exists_optimalOraclePrefix_spec A
  have hUpart : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn _ _).mp hU.1
  have hbaseArgs : Computable
      (fun pa : BitString × BitString => (pa.1, ([] : BitString))) :=
    (Computable.fst : Computable (@Prod.fst BitString BitString)).pair
      (Computable.const ([] : BitString))
  have htailArgs : Computable
      (fun z : (BitString × BitString) × BitString => (z.2, z.1.2)) := by
    have hleft : Computable (@Prod.snd (BitString × BitString) BitString) :=
      Computable.snd
    have hright :=
      (Computable.snd : Computable (@Prod.snd BitString BitString)).comp
        (Computable.fst : Computable (@Prod.fst (BitString × BitString) BitString))
    exact hleft.pair hright
  have hbase := hUpart.comp hbaseArgs.computableIn
  have htail := hF.comp htailArgs.computableIn
  have hDpart : PartrecIn {charOracle A} D := hbase.bind htail.to₂
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn _ _).mpr hDpart
  have hDprefix : IsPrefixMachine D := by
    intro a p hp q hq hpre
    have hp' : (U (p, [])).Dom := by
      change ((U (p, [])).bind (fun s => F (s, a))).Dom at hp
      exact hp.1
    have hq' : (U (q, [])).Dom := by
      change ((U (q, [])).bind (fun s => F (s, a))).Dom at hq
      exact hq.1
    exact hU.2.1 [] hp' hq' hpre
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDprefix
  refine ⟨c, ?_⟩
  intro s a w hw
  obtain ⟨p, hp, hlen⟩ :=
    exists_program_of_KP_ne_top (exists_optimalOraclePrefix_finite A s [])
  have hlenNat : programLength p = oracleComplexity A s :=
    ENat.natCast_inj.mp
      (hlen.trans (oraclePrefixComplexity_coe A s []).symm)
  have hprod : produces D p a w :=
    Part.mem_bind_iff.mpr ⟨s, hp, hw⟩
  have hbound :
      (oraclePrefixComplexityNat A w a : ENat) ≤
        ((oracleComplexity A s + c : ℕ) : ENat) := by
    calc
      (oraclePrefixComplexityNat A w a : ENat) = KP U w a :=
        oraclePrefixComplexity_coe A w a
      _ ≤ KP D w a + (c : ENat) := hc w a
      _ ≤ (programLength p : ENat) + (c : ENat) :=
        add_le_add (KP_le_programLength_of_produces hprod) le_rfl
      _ = ((oracleComplexity A s + c : ℕ) : ENat) := by
        simp only [hlenNat, Nat.cast_add]
  exact ENat.natCast_le_natCast.mp hbound

private def condRankIndex (s : BitString) : ℕ := decodeBits s - 1

private theorem condRankIndex_computable : Computable condRankIndex := by
  have h := (Computable.pred : Computable Nat.pred).comp decodeBits_computable
  exact h.of_eq (fun s => Nat.pred_eq_sub_one)

/-- A record of the section with parameter `pairCode s v` is described,
given `v`, by the framed pair of `s` and its binary rank. -/
theorem oraclePrefixComplexityNat_le_conditional_framed_enumRank
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    ∃ c : ℕ, ∀ s v w, P (pairCode s v) w →
      oraclePrefixComplexityNat A w v ≤
        oracleComplexity A
          (pairCode s (natBits (enumRank A P hP (pairCode s v) w))) + c := by
  let F : BitString × BitString →. BitString := fun sz =>
    enumRecord A P hP (pairCode (decodeFirst sz.1) sz.2)
      (condRankIndex (decodeSecond sz.1))
  have hargs : Computable
      (fun sz : BitString × BitString =>
        (pairCode (decodeFirst sz.1) sz.2, condRankIndex (decodeSecond sz.1))) := by
    have hs : Computable (@Prod.fst BitString BitString) := Computable.fst
    have hv : Computable (@Prod.snd BitString BitString) := Computable.snd
    have hleft : Computable (fun sz : BitString × BitString =>
        pairCode (decodeFirst sz.1) sz.2) :=
      Computable.comp (f := fun z : BitString × BitString => pairCode z.1 z.2)
        (g := fun sz : BitString × BitString => (decodeFirst sz.1, sz.2))
        pairCode_computable ((decodeFirst_computable.comp hs).pair hv)
    have hright : Computable (fun sz : BitString × BitString =>
        condRankIndex (decodeSecond sz.1)) :=
      condRankIndex_computable.comp (decodeSecond_computable.comp hs)
    exact hleft.pair hright
  have hF : PartrecIn {charOracle A} F := by
    have h := (enumRecord_partrecIn A P hP).comp hargs.computableIn
    exact h
  obtain ⟨c, hc⟩ := conditional_parameter_cost A F hF
  refine ⟨c, ?_⟩
  intro s v w hw
  have hmem : w ∈ F (pairCode s (natBits (enumRank A P hP (pairCode s v) w)), v) := by
    have h := Part.eq_some_iff.mp (enumRecord_enumRank A P hP (pairCode s v) w hw)
    have hF' : F (pairCode s (natBits (enumRank A P hP (pairCode s v) w)), v) =
        enumRecord A P hP (pairCode s v) (enumRank A P hP (pairCode s v) w - 1) := by
      change enumRecord A P hP (pairCode (decodeFirst (pairCode s _)) v)
        (condRankIndex (decodeSecond (pairCode s _))) = _
      have hd : decodeBits (natBits (enumRank A P hP (pairCode s v) w)) =
          enumRank A P hP (pairCode s v) w := decodeBits_natBits _
      rw [decodeFirst_pairCode, decodeSecond_pairCode, condRankIndex, hd]
    rw [hF']
    exact h
  exact hc _ v w hmem

/-- Conditional short rank: if the section with parameter `pairCode s v`
embeds in a finite set of size below `2^J`, each member costs at most `J`
plus twice the short key, given the long condition `v`. -/
theorem exists_oraclePrefixComplexityNat_le_conditional_short_rank
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s v w : BitString) (_hw : P (pairCode s v) w) (J : ℕ)
      (S : BitString → Finset BitString), (∀ a' z, P a' z → z ∈ S a') →
      (S (pairCode s v)).card < 2^J →
      (oraclePrefixComplexityNat A w v : ℝ) ≤
        (J : ℝ) + 2*(s.length : ℝ) + 1 +
        2*Real.logb 2 ((J : ℝ) + 2*(s.length : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_le_conditional_framed_enumRank A P hP
  obtain ⟨d, hd⟩ := oracleComplexity_le_length_add_log A
  refine ⟨max 0 (d+c), le_max_left _ _, ?_⟩
  intro s v w hw J S hS hj
  let rank := enumRank A P hP (pairCode s v) w
  have hr : rank ≤ (S (pairCode s v)).card :=
    enumRank_le_card A P hP id S hS (fun _ _ _ _ _ he => he) _ w hw
  have hlen : (natBits rank).length ≤ J := length_natBits_lt_pow (hr.trans_lt hj)
  let t := pairCode s (natBits rank)
  have ht : t.length ≤ J+2*s.length+1 := by
    dsimp [t]
    rw [length_pairCode]
    omega
  have ht' : (t.length : ℝ) ≤ (J : ℝ)+2*s.length+1 := by exact_mod_cast ht
  have hl : Real.logb 2 ((t.length : ℝ)+1) ≤
      Real.logb 2 ((J : ℝ)+2*s.length+2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hm : (oraclePrefixComplexityNat A w v : ℝ) ≤ (oracleComplexity A t : ℝ) + c := by
    exact_mod_cast hc s v w hw
  linarith [hd t, le_max_right 0 (d+(c : ℝ))]

end Kolmogorov.PointToSet
