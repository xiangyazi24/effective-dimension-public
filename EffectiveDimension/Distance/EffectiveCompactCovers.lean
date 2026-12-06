/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.Oracle.Universal.Enumeration
import Mathlib.Logic.Encodable.Pi
import Mathlib.Topology.Instances.Rat

/-!
# Effective compactness by finite rational-ball covers

For Stull, "Pinned distance sets using effective dimension",
Proposition 7 and Theorem 5, a compact set is effectively compact
relative to an oracle precisely when the positive predicate that a
finite family of rational open balls covers the set is enumerable
relative to that oracle.

The code uses a fixed Primcodable numbering of finite lists.
Only lists with strictly positive rational radii are valid.
The cover predicate is semidecidable, not required decidable.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

/-- A rational center and rational radius in Euclidean dimension n,
as in the effective-cover definition preceding Stull, Theorem 5. -/
abbrev pinnedRatBall (n : ℕ) := (Fin n → ℚ) × ℚ

/-- A rational open Euclidean ball; valid cover codes require its
radius to be strictly positive, as in Stull, Proposition 7. -/
def pinnedBall (n : ℕ) (b : pinnedRatBall n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball
    ((EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun i : Fin n => (b.1 i : ℝ)))
    (b.2 : ℝ)

/-- The union of a finite list of rational open balls, including the
empty list, as in Stull's effective-compactness definition. -/
def pinnedUnion (n : ℕ) (C : List (pinnedRatBall n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ b ∈ C, z ∈ pinnedBall n b}

/-- A stable natural-number code for a finite list of rational balls,
using the Primcodable representation underlying Stull's effective
cover predicate. -/
def pinnedCoverEncode (n : ℕ) (C : List (pinnedRatBall n)) : ℕ :=
  @Encodable.encode (List (pinnedRatBall n))
    (@Primcodable.toEncodable _ _) C

/-- The partial decoding of finite rational ball lists, with the
same coding convention as `pinnedCoverEncode`; Stull, Theorem 5. -/
def pinnedCoverDecode (n : ℕ) (k : ℕ) :
    Option (List (pinnedRatBall n)) :=
  @Encodable.decode (List (pinnedRatBall n))
    (@Primcodable.toEncodable _ _) k

/-- Encoding followed by decoding recovers the same finite list,
as required for Stull's rational-cover certificates. -/
@[simp] theorem pinnedCoverDecode_encode
    (n : ℕ) (C : List (pinnedRatBall n)) :
    pinnedCoverDecode n (pinnedCoverEncode n C) = some C := by
  simp [pinnedCoverDecode, pinnedCoverEncode]

/-- The rational-ball list code is injective, so it specifies one
unique list as required by Stull's effective-cover predicate. -/
theorem pinnedCoverEncode_injective (n : ℕ) :
    Function.Injective (pinnedCoverEncode n) := by
  intro C D h
  have hdec := congrArg (pinnedCoverDecode n) h
  rw [pinnedCoverDecode_encode, pinnedCoverDecode_encode] at hdec
  exact Option.some.inj hdec

/-- A valid code decodes to a finite list whose rational radii
are all strictly positive, as in Stull's effective compactness
hypothesis in Theorem 5. -/
def pinnedValidCoverCode (n : ℕ) (k : ℕ) : Prop :=
  match pinnedCoverDecode n k with
  | none => False
  | some C => ∀ b ∈ C, (0 : ℚ) < b.2

/-- The open union determined by a code. Invalid decodings are
interpreted as the empty union, but excluded by validity in the
cover predicate of Stull, Theorem 5. -/
def pinnedDecodedUnion (n : ℕ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  match pinnedCoverDecode n k with
  | none => ∅
  | some C => pinnedUnion n C

/-- An input natural number is a positive rational-ball cover code
for E exactly when it decodes successfully, has positive radii,
and its finite open union contains E; Stull, Theorem 5. -/
def pinnedCoverCode (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  pinnedValidCoverCode n k ∧ E ⊆ pinnedDecodedUnion n k

/-- Validity of an encoded rational-ball list is equivalent to
positivity of all its radii; Stull, Theorem 5. -/
theorem pinnedValidCoverCode_encode_iff
    (n : ℕ) (C : List (pinnedRatBall n)) :
    pinnedValidCoverCode n (pinnedCoverEncode n C) ↔
      ∀ b ∈ C, (0 : ℚ) < b.2 := by
  simp [pinnedValidCoverCode, pinnedCoverDecode_encode]

/-- An encoded finite list covers E exactly when its radii are
positive and its union contains E; Stull, Theorem 5. -/
theorem pinnedCoverCode_encode_iff
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))
    (C : List (pinnedRatBall n)) :
    pinnedCoverCode n E (pinnedCoverEncode n C) ↔
      (∀ b ∈ C, (0 : ℚ) < b.2) ∧ E ⊆ pinnedUnion n C := by
  simp [pinnedCoverCode, pinnedValidCoverCode,
    pinnedDecodedUnion, pinnedCoverDecode_encode]

/-- Cover codes are antitone in the covered set. This is the
inclusion property of Stull's finite rational cover predicate. -/
theorem pinnedCoverCode_antitone (n : ℕ)
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    (hEF : E ⊆ F) (k : ℕ) :
    pinnedCoverCode n F k → pinnedCoverCode n E k := by
  rintro ⟨hvalid, hcover⟩
  exact ⟨hvalid, hEF.trans hcover⟩

/-- The same finite rational-ball code covers a union precisely
when it covers each summand; Stull, Theorem 5. -/
theorem pinnedCoverCode_union (n : ℕ)
    (E F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    pinnedCoverCode n (E ∪ F) k ↔
      pinnedCoverCode n E k ∧ pinnedCoverCode n F k := by
  constructor
  · rintro ⟨hvalid, hcover⟩
    obtain ⟨hE, hF⟩ := Set.union_subset_iff.mp hcover
    exact ⟨⟨hvalid, hE⟩, ⟨hvalid, hF⟩⟩
  · rintro ⟨⟨hvalid, hE⟩, ⟨_, hF⟩⟩
    exact ⟨hvalid, Set.union_subset_iff.mpr ⟨hE, hF⟩⟩

/-- A code covers the empty set precisely when the code is a
valid positive rational-ball list; Stull, Theorem 5. -/
theorem pinnedCoverCode_empty_iff (n : ℕ) (k : ℕ) :
    pinnedCoverCode n (∅ : Set (EuclideanSpace ℝ (Fin n))) k ↔
      pinnedValidCoverCode n k := by
  simp [pinnedCoverCode]

/-- Effective compactness relative to a prescribed oracle A:
ordinary compactness together with relative enumerability of the
positive finite rational-cover predicate, Stull, Theorem 5. -/
def pinnedEffCompact (n : ℕ) (A : Set ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact E ∧ IsREIn A (pinnedCoverCode n E)

/-- The semidecision interpretation of effective compactness:
there is a partial A-oracle computation halting on precisely the
valid covering codes, not a procedure deciding noncovers;
Stull, Theorem 5. -/
theorem pinnedEffCompact_semidecision (n : ℕ) (A : Set ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    pinnedEffCompact n A E ↔
      IsCompact E ∧
      ∃ g : ℕ →. ℕ, PartrecIn {charOracle A} g ∧
        ∀ k : ℕ, pinnedCoverCode n E k ↔ (g k).Dom := by
  rfl

/-- Effective compactness is upward closed under Turing
reducibility of the cover oracle, Stull, Theorem 5. -/
theorem pinnedEffCompact_mono (n : ℕ) (A B : Set ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hAB : charOracle A ≤ᵀ charOracle B)
    (hE : pinnedEffCompact n A E) :
    pinnedEffCompact n B E :=
  ⟨hE.1, hE.2.mono_oracle hAB⟩

/-- Finite unions of sets effectively compact relative to one
oracle remain effectively compact relative to it; Stull,
Theorem 5. -/
theorem pinnedEffCompact_union (n : ℕ) (A : Set ℕ)
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    (hE : pinnedEffCompact n A E)
    (hF : pinnedEffCompact n A F) :
    pinnedEffCompact n A (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  have hre : IsREIn A
      (fun k : ℕ => pinnedCoverCode n E k ∧ pinnedCoverCode n F k) :=
    hE.2.and hF.2
  have hpred :
      pinnedCoverCode n (E ∪ F) =
        (fun k : ℕ => pinnedCoverCode n E k ∧ pinnedCoverCode n F k) := by
    funext k
    exact propext (pinnedCoverCode_union n E F k)
  rw [hpred]
  exact hre

/-- Viewing a set through its canonical subtype inclusion leaves
its effective compactness unchanged, Stull's compact-set
representation in Theorem 5. -/
theorem pinnedEffCompact_inclusion_image (n : ℕ) (A : Set ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE : pinnedEffCompact n A E) :
    pinnedEffCompact n A
      ((Subtype.val : E → EuclideanSpace ℝ (Fin n)) '' (Set.univ : Set E)) := by
  have hImage :
      (Subtype.val : E → EuclideanSpace ℝ (Fin n)) '' (Set.univ : Set E) = E := by
    ext z
    constructor
    · rintro ⟨w, _, rfl⟩
      exact w.property
    · intro hz
      exact ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩
  simpa only [hImage] using hE

/-- The empty compact set is effectively compact whenever the
syntactically valid cover codes have an A-relative enumerator;
this makes the only remaining decoding obligation explicit.
Stull, Theorem 5. -/
theorem pinnedEffCompact_empty_of_valid_codes (n : ℕ) (A : Set ℕ)
    (hvalid : IsREIn A (pinnedValidCoverCode n)) :
    pinnedEffCompact n A (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨isCompact_empty, ?_⟩
  have hpred :
      pinnedCoverCode n (∅ : Set (EuclideanSpace ℝ (Fin n))) =
        pinnedValidCoverCode n := by
    funext k
    exact propext (pinnedCoverCode_empty_iff n k)
  rw [hpred]
  exact hvalid

end

end Kolmogorov.PointToSet
