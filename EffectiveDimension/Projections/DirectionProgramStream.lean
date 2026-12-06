/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionOracleCells
import EffectiveDimension.Oracle.ShortestProgram
import KolmogorovMathlib.AlgorithmicRandomness.ComputableMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Probabilistic evaluation of oracle prefix programs
Lutz--Stull, Projection Theorems Using Effective Dimension, Theorem 4.4.

A fixed numerical evaluator is run on the prefixes of a fair bit stream.
The first successful test determines the output, even when the evaluator
does not describe a prefix machine. For an index that describes the
optimal machine, every extension of a shortest program has the required
output. No uniform choice of an optimal machine is required.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Set
open scoped ENNReal

/-- A numerical test specifies a finite evaluation stage and the number
of program bits read, by unpairing its test number. -/
noncomputable def directionProgramTest (n j : ℕ)
    (e : EuclideanSpace ℝ (Fin n)) (b : CantorSeq) (k : ℕ) :
    Option ℕ :=
  oracleStage (pointOracle e) (Nat.unpair k).1 j
    (Encodable.encode (cantorPrefix b (Nat.unpair k).2, ([] : BitString)))

/-- The first successful numerical test emits the encoded word. -/
def directionProgramEvent (n j : ℕ) (w : BitString) :
    Set (EuclideanSpace ℝ (Fin n) × CantorSeq) :=
  {q | ∃ k, directionProgramTest n j q.1 q.2 k = some (Encodable.encode w) ∧
    ∀ l < k, directionProgramTest n j q.1 q.2 l = none}

/-- A single numerical test is Borel in the direction and program stream. -/
theorem directionProgramTest_measurable (n j k v : ℕ) :
    MeasurableSet {q : EuclideanSpace ℝ (Fin n) × CantorSeq |
      directionProgramTest n j q.1 q.2 k = some v} := by
  let l := (Nat.unpair k).2
  let S (p : BitString) : Set (EuclideanSpace ℝ (Fin n)) :=
    {e | oracleStage (pointOracle e) (Nat.unpair k).1 j
      (Encodable.encode (p, ([] : BitString))) = some v}
  have heq :
      {q : EuclideanSpace ℝ (Fin n) × CantorSeq |
        directionProgramTest n j q.1 q.2 k = some v} =
      ⋃ p : BitString, ⋃ (_ : p.length = l), S p ×ˢ cantorCylinder p := by
    ext q
    constructor
    · intro h
      apply mem_iUnion.mpr
      refine ⟨cantorPrefix q.2 l, mem_iUnion.mpr ⟨by simp, ?_⟩⟩
      refine ⟨h, ?_⟩
      change IsCantorPrefix (cantorPrefix q.2 l) q.2
      rw [isCantorPrefix_iff_cantorPrefix_eq, cantorPrefix_length]
    · intro h
      obtain ⟨p, hp⟩ := mem_iUnion.mp h
      obtain ⟨hlen, hs, hb⟩ := mem_iUnion.mp hp
      have hpref : cantorPrefix q.2 l = p := by
        rw [← hlen]
        exact (isCantorPrefix_iff_cantorPrefix_eq p q.2).mp hb
      change oracleStage (pointOracle q.1) (Nat.unpair k).1 j
        (Encodable.encode (cantorPrefix q.2 l, ([] : BitString))) = some v
      rw [hpref]
      exact hs
  rw [heq]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    (directionOracleStage_output_measurable n (Nat.unpair k).1 j
      (Encodable.encode (p, ([] : BitString))) v).prod
      (measurableSet_cantorCylinder p)

/-- A failed bounded test is also Borel. -/
theorem directionProgramTest_none_measurable (n j k : ℕ) :
    MeasurableSet {q : EuclideanSpace ℝ (Fin n) × CantorSeq |
      directionProgramTest n j q.1 q.2 k = none} := by
  have heq :
      {q : EuclideanSpace ℝ (Fin n) × CantorSeq |
        directionProgramTest n j q.1 q.2 k = none} =
      (⋃ v : ℕ, {q : EuclideanSpace ℝ (Fin n) × CantorSeq |
        directionProgramTest n j q.1 q.2 k = some v})ᶜ := by
    ext q
    constructor
    · intro h hm
      obtain ⟨v, hv⟩ := mem_iUnion.mp hm
      change directionProgramTest n j q.1 q.2 k = none at h
      change directionProgramTest n j q.1 q.2 k = some v at hv
      rw [h] at hv
      cases hv
    · intro h
      change directionProgramTest n j q.1 q.2 k = none
      cases ht : directionProgramTest n j q.1 q.2 k with
      | none => rfl
      | some v => exact (h (mem_iUnion.mpr ⟨v, ht⟩)).elim
  rw [heq]
  exact (MeasurableSet.iUnion
    (directionProgramTest_measurable n j k)).compl

/-- First-success output events are Borel, including the unsuccessful
tests preceding the first success. -/
theorem directionProgramEvent_measurable (n j : ℕ) (w : BitString) :
    MeasurableSet (directionProgramEvent n j w) := by
  have heq : directionProgramEvent n j w =
      ⋃ k : ℕ,
        {q : EuclideanSpace ℝ (Fin n) × CantorSeq |
          directionProgramTest n j q.1 q.2 k = some (Encodable.encode w)} ∩
        ⋂ l : Fin k,
          {q : EuclideanSpace ℝ (Fin n) × CantorSeq |
            directionProgramTest n j q.1 q.2 l.val = none} := by
    ext q
    simp only [directionProgramEvent, mem_ofPred_eq, mem_iUnion,
      mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨k, hk, hl⟩
      exact ⟨k, hk, fun l => hl l.val l.isLt⟩
    · rintro ⟨k, hk, hl⟩
      exact ⟨k, hk, fun l h => hl ⟨l, h⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k =>
    (directionProgramTest_measurable n j k (Encodable.encode w)).inter
      (MeasurableSet.iInter fun l =>
        directionProgramTest_none_measurable n j l.val)

/-- First-success output events are disjoint for distinct words,
whether or not the index describes a prefix machine. -/
theorem directionProgramEvent_pairwiseDisjoint (n j : ℕ) :
    Pairwise (fun u v : BitString =>
      Disjoint (directionProgramEvent n j u) (directionProgramEvent n j v)) := by
  intro u v huv
  apply Set.disjoint_left.mpr
  intro q hu hv
  obtain ⟨k, hk, hmin⟩ := hu
  obtain ⟨l, hl, hmin'⟩ := hv
  rcases lt_trichotomy k l with h | h | h
  · have he := hmin' k h
    rw [hk] at he
    cases he
  · subst l
    exact huv (Encodable.encode_injective (Option.some.inj (hk.symm.trans hl)))
  · have he := hmin l h
    rw [hl] at he
    cases he

/-- An evaluator index represents the selected prefix machine at a
specified direction. This is a pointwise assertion. -/
def directionProgramIndex (n j : ℕ) (e : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i v, v ∈ mapToNatFun (optimalOraclePrefix (pointOracle e)) i ↔
    ∃ t, oracleStage (pointOracle e) t j i = some v

/-- Every direction has a numerical index for its selected optimal
machine, by the oracle evaluator enumeration. -/
theorem exists_directionProgramIndex (n : ℕ) (e : EuclideanSpace ℝ (Fin n)) :
    ∃ j, directionProgramIndex n j e := by
  exact oracleStage_universal (pointOracle e)
    (mapToNatFun (optimalOraclePrefix (pointOracle e)))
    (exists_optimalOraclePrefix_spec (pointOracle e)).1

/-- At an index representing the optimal prefix machine, a stream
extending any producing program has the prescribed first output. -/
theorem directionProgramEvent_of_produces (n j : ℕ)
    (e : EuclideanSpace ℝ (Fin n)) (hidx : directionProgramIndex n j e)
    (p w : BitString) (b : CantorSeq)
    (hp : produces (optimalOraclePrefix (pointOracle e)) p [] w)
    (hb : b ∈ cantorCylinder p) :
    (e, b) ∈ directionProgramEvent n j w := by
  classical
  let U := optimalOraclePrefix (pointOracle e)
  have hU : IsPrefixMachine U :=
    (exists_optimalOraclePrefix_spec (pointOracle e)).2.1
  have hpref : cantorPrefix b p.length = p :=
    (isCantorPrefix_iff_cantorPrefix_eq p b).mp hb
  have henc (q : BitString) :
      mapToNatFun U (Encodable.encode (q, ([] : BitString))) =
        (U (q, [])).map Encodable.encode := by
    simp only [mapToNatFun, Encodable.encodek, Part.ofOption, Part.bind_some]
  have hmem : Encodable.encode w ∈
      mapToNatFun U (Encodable.encode (p, ([] : BitString))) := by
    rw [henc]
    exact Part.mem_map Encodable.encode hp
  obtain ⟨t, ht⟩ := (hidx _ _).mp hmem
  have hhit : directionProgramTest n j e b (Nat.pair t p.length) =
      some (Encodable.encode w) := by
    unfold directionProgramTest
    rw [Nat.unpair_pair, hpref]
    exact ht
  have hcorrect (k v : ℕ) (hk : directionProgramTest n j e b k = some v) :
      v = Encodable.encode w := by
    let q := cantorPrefix b (Nat.unpair k).2
    have hv : v ∈ mapToNatFun U (Encodable.encode (q, ([] : BitString))) :=
      (hidx _ _).mpr ⟨(Nat.unpair k).1, hk⟩
    rw [henc] at hv
    obtain ⟨x, hx, hval⟩ := (Part.mem_map_iff _).mp hv
    have hqx : produces U q [] x := hx
    have heq : p = q := by
      by_cases h : p.length ≤ (Nat.unpair k).2
      · have hh : p <+: q := by
          rw [← hpref]
          exact cantorPrefix_mono b h
        exact hU.eq_of_prefix hp hqx hh
      · have hh : q <+: p := by
          rw [← hpref]
          exact cantorPrefix_mono b (by omega)
        exact (hU.eq_of_prefix hqx hp hh).symm
    rw [← heq] at hqx
    have hsame : x = w := Part.mem_unique hqx hp
    exact hval.symm.trans (congrArg Encodable.encode hsame)
  have hex : ∃ k, directionProgramTest n j e b k ≠ none :=
    ⟨Nat.pair t p.length, by rw [hhit]; exact Option.some_ne_none _⟩
  let k := Nat.find hex
  have hk : directionProgramTest n j e b k ≠ none := Nat.find_spec hex
  cases hval : directionProgramTest n j e b k with
  | none => exact (hk hval).elim
  | some v =>
      refine ⟨k, ?_, ?_⟩
      · rw [hval, hcorrect k v hval]
      · intro l hl
        exact not_not.mp (Nat.find_min hex hl)

/-- The fair-program section probability at a specified direction. -/
noncomputable def directionProgramSection (n j : ℕ) (w : BitString)
    (e : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  uniformMeasure (Prod.mk e ⁻¹' directionProgramEvent n j w)

/-- The probability of the output when direction and program are
sampled independently. -/
noncomputable def directionProgramMass (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (j : ℕ)
    (w : BitString) : ℝ≥0∞ :=
  (μ.prod uniformMeasure) (directionProgramEvent n j w)

/-- Section probabilities are measurable in the direction. -/
theorem directionProgramSection_measurable (n j : ℕ) (w : BitString) :
    Measurable (directionProgramSection n j w) :=
  measurable_measure_prodMk_left (directionProgramEvent_measurable n j w)

/-- Tonelli's theorem identifies the sampled mass with the section integral. -/
theorem directionProgramMass_eq_integral (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (j : ℕ) (w : BitString) :
    directionProgramMass n μ j w =
      ∫⁻ e, directionProgramSection n j w e ∂μ :=
  Measure.prod_apply (directionProgramEvent_measurable n j w)

/-- For every evaluator index, including indices that describe no
prefix machine, the sampled output masses form a subprobability. -/
theorem directionProgramMass_sum_le (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ univ ≤ 1) (j : ℕ) :
    (∑' w : BitString, directionProgramMass n μ j w) ≤ 1 := by
  calc
    _ = (μ.prod uniformMeasure) (⋃ w : BitString,
          directionProgramEvent n j w) :=
      (measure_iUnion (directionProgramEvent_pairwiseDisjoint n j)
        (directionProgramEvent_measurable n j)).symm
    _ ≤ (μ.prod uniformMeasure) univ := measure_mono (subset_univ _)
    _ = μ univ := by
      rw [← univ_prod_univ, Measure.prod_prod,
        measure_univ (μ := (uniformMeasure : Measure CantorSeq)), mul_one]
    _ ≤ 1 := hμ

/-- The section probability dominates the Kraft weight of an actual
shortest program, when the index represents the optimal machine. -/
theorem directionProgramSection_ge_weight (n j : ℕ)
    (e : EuclideanSpace ℝ (Fin n)) (hidx : directionProgramIndex n j e)
    (w : BitString) :
    (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity (pointOracle e) w ≤
      directionProgramSection n j w e := by
  let p := shortestConditionalProgram (pointOracle e) [] w
  have hp : produces (optimalOraclePrefix (pointOracle e)) p [] w :=
    shortestConditionalProgram_produces (pointOracle e) [] w
  have hlen : p.length = oracleComplexity (pointOracle e) w :=
    shortestConditionalProgram_length (pointOracle e) [] w
  have hs : cantorCylinder p ⊆ Prod.mk e ⁻¹' directionProgramEvent n j w :=
    fun b hb => directionProgramEvent_of_produces n j e hidx p w b hp hb
  rw [← hlen, ← cantorMass_uniformMeasure]
  exact measure_mono hs

end Kolmogorov.PointToSet
