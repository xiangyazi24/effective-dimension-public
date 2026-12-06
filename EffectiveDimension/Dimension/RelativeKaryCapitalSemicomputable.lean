/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.RelativeKaryComplexityGale
import KolmogorovMathlib.Oracle.PrefixComplexity.MonotonicityThreshold
import KolmogorovMathlib.Oracle.Universal.Enumeration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Computability.Primrec.List

/-!
# Program representation of relative k-ary prefix mass

A prefix-machine program has at most one output. Consequently,
the a priori mass of all outputs extending a given k-ary word
can be expressed as a sum over programs without duplicate weights.
The program/output relation is enumerable relative to its oracle.

Mayordomo (2002), complexity characterization of constructive
dimension; Lutz and Mayordomo (2008), Section 3.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal

noncomputable section

/-- A program whose output is the fixed-width binary encoding of a
k-ary word extending the given prefix.
Mayordomo (2002); Lutz and Mayordomo (2008), Section 3. -/
def kAryOracleProgramExtends
    (k : ℕ) (A : Set ℕ) (w : List (Fin k))
    (p : BitString) : Prop :=
  ∃ v : List (Fin k),
    w <+: v ∧
      produces (optimalOraclePrefix A) p [] (wordBits (Fin k) v)

open Classical in
/-- The prefix mass can be summed over programs instead of outputs.
No program contributes more than once, since a partial machine has a
unique output and fixed-width word encoding is injective.
Mayordomo (2002), prefix-machine probability construction. -/
theorem kAryOraclePrefixMass_eq_program_tsum
    (k : ℕ) (A : Set ℕ) (w : List (Fin k)) :
    kAryOraclePrefixMass k A w =
      ∑' p : BitString,
        if kAryOracleProgramExtends k A w p then progWeight p else 0 := by
  classical
  have hunique (p : BitString) {u v : List (Fin k)}
      (hu : produces (optimalOraclePrefix A) p [] (wordBits (Fin k) u))
      (hv : produces (optimalOraclePrefix A) p [] (wordBits (Fin k) v)) :
      u = v :=
    (kAryWordBits_injective k) (Part.mem_unique hu hv)
  calc
    kAryOraclePrefixMass k A w =
        ∑' v : List (Fin k), ∑' p : BitString,
          if w <+: v ∧
              produces (optimalOraclePrefix A) p [] (wordBits (Fin k) v)
          then progWeight p else 0 := by
            unfold kAryOraclePrefixMass kAryOracleWordMass aprioriMeasure
            apply tsum_congr
            intro v
            by_cases hv : w <+: v
            · simp only [hv, true_and, ite_true]
            · simp only [hv, false_and, ite_false, tsum_zero]
    _ = ∑' p : BitString, ∑' v : List (Fin k),
          if w <+: v ∧
              produces (optimalOraclePrefix A) p [] (wordBits (Fin k) v)
          then progWeight p else 0 := ENNReal.tsum_comm
    _ = ∑' p : BitString,
          if kAryOracleProgramExtends k A w p then progWeight p else 0 := by
            apply tsum_congr
            intro p
            by_cases hp : kAryOracleProgramExtends k A w p
            · obtain ⟨v, hv, hprod⟩ := hp
              have hzero (u : List (Fin k)) (hu : u ≠ v) :
                  (if w <+: u ∧
                      produces (optimalOraclePrefix A) p [] (wordBits (Fin k) u)
                    then progWeight p else 0) = 0 := by
                have hnot : ¬ (w <+: u ∧
                    produces (optimalOraclePrefix A) p [] (wordBits (Fin k) u)) := by
                  intro h
                  exact hu (hunique p h.2 hprod)
                exact ite_eq_right hnot
              rw [tsum_eq_single v hzero]
              have hmem : kAryOracleProgramExtends k A w p :=
                ⟨v, hv, hprod⟩
              have hpair : w <+: v ∧
                  produces (optimalOraclePrefix A) p [] (wordBits (Fin k) v) :=
                ⟨hv, hprod⟩
              simp only [ite_eq_left hpair, ite_eq_left hmem]
            · have hnone (v : List (Fin k)) :
                  ¬ (w <+: v ∧
                    produces (optimalOraclePrefix A) p [] (wordBits (Fin k) v)) := by
                intro h
                exact hp ⟨v, h.1, h.2⟩
              simp only [ite_eq_right hp]
              calc
                (∑' v : List (Fin k),
                    if w <+: v ∧
                        produces (optimalOraclePrefix A) p []
                          (wordBits (Fin k) v)
                    then progWeight p else 0) =
                    ∑' _ : List (Fin k), (0 : ℝ≥0∞) := by
                      apply tsum_congr
                      intro v
                      exact ite_eq_right (hnone v)
                _ = 0 := by simp only [tsum_zero]

open Classical in
/-- The k-ary complexity capital is the length scale times the
mass of the programs producing extensions of the current word.
Mayordomo (2002), complexity-based supergale. -/
theorem kAryOracleComplexityCapital_eq_program_tsum
    (k : ℕ) (A : Set ℕ) (s : ℚ) (w : List (Fin k)) :
    kAryOracleComplexityCapital k A s w =
      (kAryGaleFactor k s) ^ w.length *
        (∑' p : BitString,
          if kAryOracleProgramExtends k A w p then progWeight p else 0) := by
  rw [kAryOracleComplexityCapital,
    kAryOraclePrefixMass_eq_program_tsum]

/-- The fixed-width binary encoding of finite k-ary words is computable.
Lutz and Mayordomo (2008), Section 3, finite-alphabet coding. -/
private theorem kAryWordBits_computable (k : ℕ) :
    Computable (wordBits (Fin k)) := by
  let table : List BitString :=
    List.ofFn (fun a : Fin k => alphabetCode (Fin k) a)
  have hlookup : Primrec
      (fun a : Fin k => table.getD a.val ([] : BitString)) :=
    (Primrec.list_getD ([] : BitString)).comp
      (Primrec.const table) Primrec.fin_val
  have hletter : Primrec (alphabetCode (Fin k)) := by
    apply hlookup.of_eq
    intro a
    have ha : a.val < table.length := by
      simpa only [table, List.length_ofFn] using a.isLt
    rw [List.getD_eq_getElem table ([] : BitString) ha]
    simp [table]
  have hmap : Primrec
      (fun w : List (Fin k) => w.map (alphabetCode (Fin k))) :=
    Primrec.list_map Primrec.id (hletter.comp Primrec.snd).to₂
  have hflatten : Primrec
      (fun w : List (Fin k) =>
        (w.map (alphabetCode (Fin k))).flatten) :=
    Primrec.list_flatten.comp hmap
  exact hflatten.to_comp.of_eq (fun _ => rfl)

/-- The finite-word prefix relation is decidable by a computable
Boolean test. Lutz and Mayordomo (2008), Section 3. -/
private theorem kAryPrefixTest_computable (k : ℕ) :
    Computable (fun p : List (Fin k) × List (Fin k) =>
      decide (p.1 <+: p.2)) := by
  have htake : Primrec
      (fun p : List (Fin k) × List (Fin k) =>
        p.2.take p.1.length) :=
    Primrec.list_take.comp
      (Primrec.list_length.comp Primrec.fst) Primrec.snd
  have htest : Primrec
      (fun p : List (Fin k) × List (Fin k) =>
        decide (p.1 = p.2.take p.1.length)) :=
    (PrimrecRel.comp Primrec.eq Primrec.fst htake).decide
  apply htest.to_comp.of_eq
  intro p
  simp only [List.prefix_iff_eq_take]

/-- The prefix test on a word, program, and proposed output word.
Mayordomo (2002), oracle-relative prefix mass. -/
private def kAryOraclePrefixRelation
    (k : ℕ)
    (t : (List (Fin k) × BitString) × List (Fin k)) : Prop :=
  t.1.1 <+: t.2

/-- The output condition for a program and proposed k-ary word.
Lutz and Mayordomo (2008), Section 3, oracle machine outputs. -/
private def kAryOracleOutputRelation
    (k : ℕ) (A : Set ℕ)
    (t : (List (Fin k) × BitString) × List (Fin k)) : Prop :=
  produces (optimalOraclePrefix A) t.1.2 []
    (wordBits (Fin k) t.2)

/-- Conjunction of the prefix and oracle-output conditions on
a proposed word. Mayordomo (2002), prefix-machine probability. -/
private def kAryOracleConjunction
    (k : ℕ) (A : Set ℕ)
    (t : (List (Fin k) × BitString) × List (Fin k)) : Prop :=
  kAryOraclePrefixRelation k t ∧ kAryOracleOutputRelation k A t

/-- Existential projection over the proposed output word.
Mayordomo (2002), oracle-relative enumerable prefix mass. -/
private def kAryOracleProjection
    (k : ℕ) (A : Set ℕ)
    (wp : List (Fin k) × BitString) : Prop :=
  ∃ v : List (Fin k), kAryOracleConjunction k A (wp, v)

/-- The prefix relation is decidable by a total computation and
hence enumerable relative to every oracle.
Lutz and Mayordomo (2008), Section 3. -/
private theorem kAryOraclePrefixRelation_isREIn
    (k : ℕ) (A : Set ℕ) :
    IsREIn A (kAryOraclePrefixRelation k) := by
  have hargs : Computable
      (fun t : (List (Fin k) × BitString) × List (Fin k) =>
        (t.1.1, t.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hprefix : Computable
      (fun t : (List (Fin k) × BitString) × List (Fin k) =>
        decide (t.1.1 <+: t.2)) :=
    ((kAryPrefixTest_computable k).comp hargs).of_eq (fun _ => rfl)
  change IsREIn A
    (fun t : (List (Fin k) × BitString) × List (Fin k) =>
      t.1.1 <+: t.2)
  exact isREIn_of_computable_decide hprefix

/-- The oracle-output condition is enumerable by dovetailing
the optimal oracle prefix machine.
Mayordomo (2002), relative prefix-machine probability. -/
private theorem kAryOracleOutputRelation_isREIn
    (k : ℕ) (A : Set ℕ) :
    IsREIn A (kAryOracleOutputRelation k A) := by
  have hcodes : Computable
      (fun t : (List (Fin k) × BitString) × List (Fin k) =>
        (t.1.2, wordBits (Fin k) t.2)) :=
    (Computable.snd.comp Computable.fst).pair
      ((kAryWordBits_computable k).comp Computable.snd)
  have hproduces : IsREIn A
      (fun px : BitString × BitString =>
        produces (optimalOraclePrefix A) px.1 [] px.2) :=
    isREIn_produces_optimalOraclePrefix A
  have hcomposed : IsREIn A
      (fun t : (List (Fin k) × BitString) × List (Fin k) =>
        produces (optimalOraclePrefix A) t.1.2 []
          (wordBits (Fin k) t.2)) :=
    hproduces.comp hcodes.computableIn
  change IsREIn A
    (fun t : (List (Fin k) × BitString) × List (Fin k) =>
      produces (optimalOraclePrefix A) t.1.2 []
        (wordBits (Fin k) t.2))
  exact hcomposed

/-- The conjunction of the prefix test and oracle-output
condition remains relatively enumerable.
Mayordomo (2002), oracle-relative prefix probability. -/
private theorem kAryOracleConjunction_isREIn
    (k : ℕ) (A : Set ℕ) :
    IsREIn A (kAryOracleConjunction k A) := by
  have hprefix :
      IsREIn A (kAryOraclePrefixRelation k) :=
    kAryOraclePrefixRelation_isREIn k A
  have houtput :
      IsREIn A (kAryOracleOutputRelation k A) :=
    kAryOracleOutputRelation_isREIn k A
  have hconj : IsREIn A
      (fun t : (List (Fin k) × BitString) × List (Fin k) =>
        kAryOraclePrefixRelation k t ∧
        kAryOracleOutputRelation k A t) :=
    hprefix.and houtput
  change IsREIn A
    (fun t : (List (Fin k) × BitString) × List (Fin k) =>
      kAryOraclePrefixRelation k t ∧
      kAryOracleOutputRelation k A t)
  exact hconj

/-- Projecting an enumerable relation along the finite-word
coordinate gives an enumerable predicate on word/program pairs.
Mayordomo (2002), relative constructive probability. -/
private theorem kAryOracleProjection_isREIn
    (k : ℕ) (A : Set ℕ) :
    IsREIn A (kAryOracleProjection k A) := by
  have hconj :
      IsREIn A (kAryOracleConjunction k A) :=
    kAryOracleConjunction_isREIn k A
  have hprojection : IsREIn A
      (fun wp : List (Fin k) × BitString =>
        ∃ v : List (Fin k),
          kAryOracleConjunction k A (wp, v)) :=
    IsREIn.exists (F := kAryOracleConjunction k A) hconj
  change IsREIn A
    (fun wp : List (Fin k) × BitString =>
      ∃ v : List (Fin k),
        kAryOracleConjunction k A (wp, v))
  exact hprojection

/-- The projected program/output relation characterizes programs
whose outputs extend the given k-ary word.
Mayordomo (2002), relative prefix semimeasure. -/
private theorem kAryOracleProgramExtends_iff_projection
    (k : ℕ) (A : Set ℕ)
    (wp : List (Fin k) × BitString) :
    kAryOracleProgramExtends k A wp.1 wp.2 ↔
      kAryOracleProjection k A wp := by
  rfl

/-- Oracle-enumerability of program/prefix pairs for which the
program outputs an encoded k-ary extension of that prefix.
Mayordomo (2002), relative constructive probability. -/
theorem isREIn_kAryOracleProgramExtends
    (k : ℕ) (A : Set ℕ) :
    IsREIn A
      (fun wp : List (Fin k) × BitString =>
        kAryOracleProgramExtends k A wp.1 wp.2) := by
  have hprojection : IsREIn A (kAryOracleProjection k A) :=
    kAryOracleProjection_isREIn k A
  have heq :
      (fun wp : List (Fin k) × BitString =>
        kAryOracleProgramExtends k A wp.1 wp.2) =
      kAryOracleProjection k A := by
    funext wp
    exact propext (kAryOracleProgramExtends_iff_projection k A wp)
  rw [heq]
  exact hprojection

/-- The optimal oracle prefix machine has an A-computable
enumeration of its program/output pairs in which each program
appears at most once.
Mayordomo (2002), a priori program mass. -/
theorem optimalOraclePrefix_programOutput_enumeration (A : Set ℕ) :
    ∃ e : ℕ → Option (BitString × BitString),
      ComputableIn {charOracle A} e ∧
      (∀ p x : BitString,
        produces (optimalOraclePrefix A) p [] x ↔
          ∃ t, e t = some (p, x)) ∧
      (∀ t u : ℕ, ∀ p x y : BitString,
        e t = some (p, x) → e u = some (p, y) →
          t = u ∧ x = y) := by
  obtain ⟨e, he, hinj⟩ :=
    relative_enumeration_injective A
      (fun px : BitString × BitString =>
        produces (optimalOraclePrefix A) px.1 [] px.2)
      (isREIn_produces_optimalOraclePrefix A)
  refine ⟨e, he.1, (fun p x => he.2 (p, x)), ?_⟩
  intro t u p x y ht hu
  have hx : produces (optimalOraclePrefix A) p [] x :=
    (he.2 (p, x)).2 ⟨t, ht⟩
  have hy : produces (optimalOraclePrefix A) p [] y :=
    (he.2 (p, y)).2 ⟨u, hu⟩
  have hxy : x = y := Part.mem_unique hx hy
  subst y
  exact ⟨hinj t u (p, x) ht hu, rfl⟩

end

end Kolmogorov.PointToSet
