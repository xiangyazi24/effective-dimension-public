/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.BudgetedSearch
import EffectiveDimension.Projections.DyadicGreedyStabilization
import EffectiveDimension.SelfSimilar.ComputableSearch
import KolmogorovMathlib.Complexity.Incompressibility

/-!
# The unrelativized pool of short program outputs

Lutz–Stull, *Bounding the dimension of points on a line*, arXiv:1612.00143v3,
Lemma 6. The source pool contains one position per halting program. The
algorithm reads only finite prefixes, although the list stabilizes and
contains every bounded program occurrence.
-/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

private def lineBudgetProgramParameter (k : ℕ) : BitString :=
  pairCode (pairCode [] []) (natBits k)

private def lineBudgetProgramRecord : BitString → BitString → Prop :=
  budgetedSearchRecord ∅ (fun _ _ => true)

private theorem lineBudgetProgramRecord_re : UniformlyREIn ∅ lineBudgetProgramRecord :=
  budgetedSearchRecord_uniformlyREIn ∅ _ (Computable.const true)

private theorem lineBudgetProgramRecord_spec (k : ℕ) (w : BitString) :
    lineBudgetProgramRecord (lineBudgetProgramParameter k) w ↔
      oracleOutputRecord ∅ [] w ∧ (decodeFirst w).length ≤ k := by
  have hbits : decodeBits (natBits k) = k := decodeBits_natBits k
  simp only [lineBudgetProgramRecord, budgetedSearchRecord, lineBudgetProgramParameter,
    decodeFirst_pairCode, decodeSecond_pairCode, hbits, and_true, oracleOutputRecord]
  tauto

private noncomputable def lineBudgetProgramStage (k : ℕ) : ℕ → Option BitString :=
  enumSection ∅ lineBudgetProgramRecord lineBudgetProgramRecord_re (lineBudgetProgramParameter k)

/-- Each finite stage retains one position per emitted program, preserving
multiplicity when two different programs return the same word. -/
noncomputable def lineBudgetProgramPrefix (z : ℕ × ℕ) : List BitString :=
  (enumerationPrefix (lineBudgetProgramStage z.1) z.2).map decodeSecond

/-- Finite prefixes of the unrelativized program pool are computable. -/
theorem lineBudgetProgramPrefix_computable : Computable lineBudgetProgramPrefix := by
  have hparam : Computable lineBudgetProgramParameter :=
    pairCode_computable.comp ((Computable.const (pairCode [] [])).pair natBits_computable)
  have harg := (hparam.comp (Computable.fst : Computable (@Prod.fst ℕ ℕ))).pair
    (Computable.snd : Computable (@Prod.snd ℕ ℕ))
  have hp := enumerationPrefix_computableIn ∅
    (enumSection ∅ lineBudgetProgramRecord lineBudgetProgramRecord_re)
      (enumSection_computableIn ∅ lineBudgetProgramRecord lineBudgetProgramRecord_re)
  have habs := computable_of_computableIn_empty (hp.comp harg.computableIn)
  exact (Computable.list_map habs (decodeSecond_computable.comp Computable.snd).to₂).of_eq fun _ => rfl

private theorem lineBudgetProgramPrefixRecord_mem (k t : ℕ) {w : BitString}
    (hw : w ∈ enumerationPrefix (lineBudgetProgramStage k) t) :
    lineBudgetProgramRecord (lineBudgetProgramParameter k) w := by
  obtain ⟨i, _, hi⟩ := (enumerationPrefix_mem _ t w).mp hw
  exact (enumSection_range ∅ _ lineBudgetProgramRecord_re (lineBudgetProgramParameter k) w).mpr ⟨i, hi⟩

/-- Every listed output has an unrelativized description within the budget. -/
theorem lineBudgetProgramPrefix_complexity_le (k t : ℕ) {w : BitString}
    (hw : w ∈ lineBudgetProgramPrefix (k, t)) : oracleComplexity ∅ w ≤ k := by
  obtain ⟨record, hrecord, houtput⟩ := List.mem_map.mp hw
  obtain ⟨hprod, hlen⟩ := (lineBudgetProgramRecord_spec k record).mp
    (lineBudgetProgramPrefixRecord_mem k t hrecord)
  rw [← houtput]
  change oraclePrefixComplexityNat ∅ (decodeSecond record) [] ≤ k
  apply ENat.natCast_le_natCast.mp
  rw [oraclePrefixComplexity_coe]
  exact (KP_le_programLength_of_produces hprod.2).trans (ENat.natCast_le_natCast.mpr hlen)

private theorem lineBudgetProgramPrefixRecord_finite (k : ℕ) :
    {w | lineBudgetProgramRecord (lineBudgetProgramParameter k) w}.Finite := by
  have hfin : {p : BitString | p ∈ programsLe k}.Finite := by
    exact (programsLe k).toFinset.finite_toSet.subset (fun _ h => List.mem_toFinset.mpr h)
  refine hfin.of_injOn (f := decodeFirst) ?_ ?_
  · intro w hw
    exact mem_programsLe k (decodeFirst w) ((lineBudgetProgramRecord_spec k w).mp hw).2
  · intro u hu v hv he
    exact oracleOutputRecord_program_injective ∅ [] u v
      ((lineBudgetProgramRecord_spec k u).mp hu).1 ((lineBudgetProgramRecord_spec k v).mp hv).1 he

/-- At every finite stage, there are fewer positions than `2^(k+1)`. -/
theorem lineBudgetProgramPrefix_length_lt (k t : ℕ) : (lineBudgetProgramPrefix (k, t)).length < 2 ^ (k + 1) := by
  classical
  let L := enumerationPrefix (lineBudgetProgramStage k) t
  have hnd : L.Nodup := enumerationPrefix_nodup _ (enumSection_injective ∅ _ lineBudgetProgramRecord_re _) t
  have hL (w : BitString) (hw : w ∈ L.toFinset) : lineBudgetProgramRecord (lineBudgetProgramParameter k) w :=
    lineBudgetProgramPrefixRecord_mem k t (List.mem_toFinset.mp hw)
  have hcard : L.toFinset.card ≤ (programsLe k).toFinset.card := by
    apply Finset.card_le_card_of_injOn decodeFirst
    · intro w hw
      exact List.mem_toFinset.mpr (mem_programsLe k (decodeFirst w) ((lineBudgetProgramRecord_spec k w).mp (hL w hw)).2)
    · intro u hu v hv he
      exact oracleOutputRecord_program_injective ∅ [] u v
        ((lineBudgetProgramRecord_spec k u).mp (hL u hu)).1
        ((lineBudgetProgramRecord_spec k v).mp (hL v hv)).1 he
  have hsmall : (programsLe k).toFinset.card < 2 ^ (k + 1) := by
    rw [← length_programsLe_add_one]
    exact (List.toFinset_card_le _).trans_lt (Nat.lt_succ_self _)
  change (L.map decodeSecond).length < _
  rw [List.length_map, ← List.toFinset_card_of_nodup hnd]
  exact hcard.trans_lt hsmall

/-- Earlier source prefixes are prefixes of every later source prefix. -/
theorem lineBudgetProgramPrefix_prefix (k : ℕ) {s t : ℕ} (hst : s ≤ t) :
    lineBudgetProgramPrefix (k, s) <+: lineBudgetProgramPrefix (k, t) := by
  obtain ⟨tail, htail⟩ := exists_enumerationPrefix_append (lineBudgetProgramStage k) hst
  exact ⟨tail.map decodeSecond, by simp only [lineBudgetProgramPrefix, htail, List.map_append]⟩

/-- All bounded program occurrences fit in one stabilized prefix, and all
finite stages are initial segments of it. No computable cutoff is asserted. -/
theorem lineBudgetProgramPrefix_stabilizes (k : ℕ) :
    ∃ t : ℕ, (∀ s, lineBudgetProgramPrefix (k, s) <+: lineBudgetProgramPrefix (k, t)) ∧
      ∀ p w : BitString, p.length ≤ k → produces (optimalOraclePrefix ∅) p [] w →
        w ∈ lineBudgetProgramPrefix (k, t) := by
  classical
  let finite := lineBudgetProgramPrefixRecord_finite k
  have hU (w : BitString) : w ∈ finite.toFinset ↔ ∃ j, lineBudgetProgramStage k j = some w := by
    rw [finite.mem_toFinset]
    exact enumSection_range ∅ _ lineBudgetProgramRecord_re (lineBudgetProgramParameter k) w
  obtain ⟨t, htable, hstable⟩ := exists_enumerationPrefix_stabilizes
    (lineBudgetProgramStage k) finite.toFinset hU (enumSection_injective ∅ _ lineBudgetProgramRecord_re _)
  refine ⟨t, fun s => ?_, fun p w hp hw => ?_⟩
  · by_cases hs : s ≤ t
    · exact lineBudgetProgramPrefix_prefix k hs
    · have heq := congrArg (List.map decodeSecond) (hstable s (le_of_not_ge hs))
      exact ⟨[], by simpa only [List.append_nil, lineBudgetProgramPrefix] using heq⟩
  · let record := pairCode p w
    have hrecord : lineBudgetProgramRecord (lineBudgetProgramParameter k) record := by
      apply (lineBudgetProgramRecord_spec k record).2
      exact ⟨(oracleOutputRecord_pair ∅ [] p w).2 hw, by simpa only [record, decodeFirst_pairCode] using hp⟩
    have hmem : record ∈ (enumerationPrefix (lineBudgetProgramStage k) t).toFinset := by
      rw [htable]
      exact finite.mem_toFinset.mpr hrecord
    exact List.mem_map.mpr ⟨record, List.mem_toFinset.mp hmem, decodeSecond_pairCode p w⟩

end Kolmogorov.PointToSet
