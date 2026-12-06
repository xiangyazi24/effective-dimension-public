/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EffectiveCompactImage
import EffectiveDimension.Distance.CompactPointToSet
import EffectiveDimension.Distance.PinnedPointToSet
import KolmogorovMathlib.Oracle.Joins
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Encodable.Pi

/-!
# Rational cover codes for pinned distance images

Finite-list cover predicates and their relative enumerability, for
D. M. Stull, "Pinned distance sets using effective dimension",
Theorem 5 and Proposition 7.

The uniform construction of finite rational preimage-cover codes
from a pin's Cauchy name remains a separate computable-analysis
argument. No such construction is assumed in the coding results below.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology Computability

noncomputable section

/-- Positive rational balls in a finite list, covering the designated
Euclidean set. Stull, Theorem 5 and Proposition 7. -/
private def pinnedRationalCoverFamily (n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (C : List (CompactRationalBall n)) : Prop :=
  (∀ b ∈ C, (0 : ℚ) < b.2) ∧
    F ⊆ pinnedUnion n C

/-- A canonical rational-cover encoding represents precisely a finite
positive-radius cover. Stull, Theorem 5. -/
private theorem compactRationalCoverCodes_encode_iff_family
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (C : List (CompactRationalBall n)) :
    Encodable.encode C ∈ compactRationalCoverCodes n F ↔
      pinnedRationalCoverFamily n F C := by
  constructor
  · rintro ⟨D, hcode, hpositive, hcover⟩
    have hDC : D = C := Encodable.encode_injective hcode
    subst D
    exact ⟨hpositive, by
      simpa only [compactRationalBallUnion_eq_pinnedUnion]
        using hcover⟩
  · rintro ⟨hpositive, hcover⟩
    exact ⟨C, rfl, hpositive, by
      simpa only [compactRationalBallUnion_eq_pinnedUnion]
        using hcover⟩

/-- A finite rational cover code is exactly an encoding of one
positive-radius covering list. Stull, Theorem 5. -/
private theorem compactRationalCoverCodes_iff_family
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) :
    k ∈ compactRationalCoverCodes n F ↔
      ∃ C : List (CompactRationalBall n),
        Encodable.encode C = k ∧
          pinnedRationalCoverFamily n F C := by
  constructor
  · rintro ⟨C, hcode, hpositive, hcover⟩
    exact ⟨C, hcode, hpositive, by
      simpa only [compactRationalBallUnion_eq_pinnedUnion]
        using hcover⟩
  · rintro ⟨C, hcode, ⟨hpositive, hcover⟩⟩
    exact ⟨C, hcode, hpositive, by
      simpa only [compactRationalBallUnion_eq_pinnedUnion]
        using hcover⟩

/-- A pinned cover code, including a noncanonical natural code, is
characterized by its actual decoded list. Stull, Proposition 7. -/
private theorem pinnedCoverCode_iff_decoded_family
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) :
    pinnedCoverCode n F k ↔
      ∃ C : List (CompactRationalBall n),
        pinnedCoverDecode n k = some C ∧
          pinnedRationalCoverFamily n F C := by
  constructor
  · rintro ⟨hvalid, hcover⟩
    cases h : pinnedCoverDecode n k with
    | none =>
        simp [pinnedValidCoverCode, h] at hvalid
    | some C =>
        refine ⟨C, rfl, ?_⟩
        have hpositive : ∀ b ∈ C, (0 : ℚ) < b.2 := by
          simpa [pinnedValidCoverCode, h] using hvalid
        have hsubset : F ⊆ pinnedUnion n C := by
          simpa [pinnedDecodedUnion, h] using hcover
        exact ⟨hpositive, hsubset⟩
  · rintro ⟨C, h, ⟨hpositive, hsubset⟩⟩
    exact ⟨by simpa [pinnedValidCoverCode, h] using hpositive,
      by simpa [pinnedDecodedUnion, h] using hsubset⟩

/-- A pinned list encoded canonically satisfies the cover predicate
precisely when it is a positive-radius covering list.
Stull, Proposition 7. -/
private theorem pinnedCoverCode_encode_iff_family
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (C : List (CompactRationalBall n)) :
    pinnedCoverCode n F (pinnedCoverEncode n C) ↔
      pinnedRationalCoverFamily n F C :=
  pinnedCoverCode_encode_iff n F C

/-- A finite encoded list and the list of its element codes have
identical ordinary Encodable codes. Stull, Theorem 5, coding. -/
private theorem pinnedList_encode_eq_encode_map
    {α : Type*} [Encodable α] (L : List α) :
    Encodable.encode L =
      Encodable.encode (L.map Encodable.encode) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      change _ =
        Nat.succ
          (Nat.pair (Encodable.encode a)
            (Encodable.encode (L.map Encodable.encode)))
      rw [← ih]
      rfl

/-- Encoding a finite homogeneous rational vector through the
finite-arrow representation is list encoding.
Stull, Theorem 5, coding. -/
private theorem pinnedFinArrow_encode
    {β : Type*} [Encodable β] (n : ℕ) (f : Fin n → β) :
    @Encodable.encode (Fin n → β) Encodable.finArrow f =
      Encodable.encode (List.ofFn f) := by
  have h :=
    @Encodable.encode_ofEquiv _ _ _
      (Equiv.vectorEquivFin β n).symm f
  refine h.trans ?_
  change
    Encodable.encode
        ((Equiv.vectorEquivFin β n).symm f).val =
      _
  exact congrArg _ (List.Vector.toList_ofFn f)

/-- Encoding a finite dependent rational vector is equivalent to
encoding its coordinate-index pairs. Stull, Theorem 5, coding. -/
private theorem pinnedFinPi_encode
    {β : Type*} [Encodable β] (n : ℕ) (f : Fin n → β) :
    @Encodable.encode (Fin n → β)
        (Encodable.finPi n (fun _ => β)) f =
      Encodable.encode
        (List.ofFn fun i => (⟨i, f i⟩ : Σ _ : Fin n, β)) := by
  have h :=
    @Encodable.encode_ofEquiv _ _
      (@Subtype.encodable _ _ Encodable.finArrow _)
      (Equiv.piEquivSubtypeSigma (Fin n) (fun _ => β)) f
  refine h.trans ?_
  refine
    (@Encodable.Subtype.encode_eq _ _
      Encodable.finArrow _ _).trans ?_
  exact pinnedFinArrow_encode _ _

/-- The inferred rational-vector encoding is a coded finite list of
coordinate-value pairs. Stull, Theorem 5, coding. -/
private theorem pinnedRationalVector_encode
    (n : ℕ) (v : Fin n → ℚ) :
    Encodable.encode v =
      Encodable.encode
        (List.ofFn fun i : Fin n =>
          Nat.pair (i : ℕ) (Encodable.encode (v i))) := by
  rw [pinnedFinPi_encode n v,
    pinnedList_encode_eq_encode_map, List.map_ofFn]
  rfl

/-- The ordinary Encodable code of a rational vector is computable
from the project's Primcodable vector name.
Stull, Theorem 5, coding. -/
private theorem pinnedRationalVectorEncode_computable
    (n : ℕ) :
    Computable (fun v : Fin n → ℚ => Encodable.encode v) := by
  have hrat :
      Computable (fun q : ℚ => Encodable.encode q) :=
    ComputableReals.primrec_ratCode.to_comp
  have hentries :
      Computable
        (fun v : Fin n → ℚ =>
          List.ofFn fun i : Fin n =>
            Nat.pair (i : ℕ) (Encodable.encode (v i))) := by
    apply Computable.list_ofFn
    intro i
    have h := Primrec₂.natPair.to_comp.comp
      (Computable.const (i : ℕ))
      (hrat.comp
        (Computable.fin_app.comp Computable.id
          (Computable.const i)))
    exact h
  have h := Computable.encode.comp hentries
  exact h.of_eq (fun v => (pinnedRationalVector_encode n v).symm)

/-- The ordinary Encodable code of a rational ball is computable
from its Primcodable representation. Stull, Theorem 5, coding. -/
private theorem pinnedRationalBallEncode_computable
    (n : ℕ) :
    Computable
      (fun b : CompactRationalBall n => Encodable.encode b) := by
  have hrat :
      Computable (fun q : ℚ => Encodable.encode q) :=
    ComputableReals.primrec_ratCode.to_comp
  change
    Computable
      (fun b : CompactRationalBall n =>
        Nat.pair (Encodable.encode b.1)
          (Encodable.encode b.2))
  have hf : Computable
      (fun b : CompactRationalBall n => b.1) := Computable.fst
  have hs : Computable
      (fun b : CompactRationalBall n => b.2) := Computable.snd
  have h := Primrec₂.natPair.to_comp.comp
    ((pinnedRationalVectorEncode_computable n).comp hf)
    (hrat.comp hs)
  exact h

/-- Encoding a list of rational balls using the ordinary inferred
Encodable instance is computable. Stull, Theorem 5, coding. -/
private theorem pinnedRationalListEncode_computable
    (n : ℕ) :
    Computable
      (fun C : List (CompactRationalBall n) => Encodable.encode C) := by
  have hball := pinnedRationalBallEncode_computable n
  have hs : Computable
      (fun p : List (CompactRationalBall n) × CompactRationalBall n =>
        p.2) := Computable.snd
  have hentries :
      Computable
        (fun C : List (CompactRationalBall n) =>
          C.map fun b => Encodable.encode b) := by
    have h := Computable.list_map Computable.id
      (hball.comp hs).to₂
    exact h
  have h := Computable.encode.comp hentries
  exact h.of_eq (fun C =>
    (pinnedList_encode_eq_encode_map C).symm)

/-- The canonical pinned-list code is computable.
Stull, Proposition 7, code representation. -/
private theorem pinnedCoverEncode_computable (n : ℕ) :
    Computable (pinnedCoverEncode n) := by
  exact Computable.encode

/-- Decoding a pinned-list code is computable, including the failure
of nondecoding natural numbers. Stull, Proposition 7, code representation. -/
private theorem pinnedCoverDecode_computable (n : ℕ) :
    Computable (pinnedCoverDecode n) := by
  exact Computable.decode

/-- The predicate that a rational ball has a positive radius is
primitive recursive. Stull, Proposition 7, valid codes. -/
private theorem pinnedRatBallRadius_primrec (n : ℕ) :
    PrimrecPred
      (fun b : pinnedRatBall n => (0 : ℚ) < b.2) := by
  have hs : Primrec (fun b : pinnedRatBall n => b.2) := Primrec.snd
  exact ComputableReals.primrec_ratLt.comp
    (Primrec.const (0 : ℚ)) hs

open Classical in
/-- The Boolean validity test of a pinned rational-ball code is
computable. Stull, Proposition 7, finite positive-radius covers. -/
private theorem pinnedValidCoverCode_decide_computable (n : ℕ) :
    Computable (fun k : ℕ => decide (pinnedValidCoverCode n k)) := by
  classical
  have hpositive :
      PrimrecPred
        (fun C : List (pinnedRatBall n) =>
          ∀ b ∈ C, (0 : ℚ) < b.2) :=
    (pinnedRatBallRadius_primrec n).forall_mem_list
  have hlist :
      Computable
        (fun C : List (pinnedRatBall n) =>
          decide (∀ b ∈ C, (0 : ℚ) < b.2)) :=
    hpositive.decide.to_comp
  have hs : Computable
      (fun p : ℕ × List (pinnedRatBall n) => p.2) :=
    Computable.snd
  have hbranch : Computable₂
      (fun (_ : ℕ) (C : List (pinnedRatBall n)) =>
        decide (∀ b ∈ C, (0 : ℚ) < b.2)) := by
    have h := hlist.comp hs
    exact h.to₂
  have h := Computable.option_casesOn
    (pinnedCoverDecode_computable n)
    (Computable.const false) hbranch
  apply h.of_eq
  intro k
  unfold pinnedValidCoverCode
  cases pinnedCoverDecode n k <;> simp

/-- Syntactic validity of finite positive-radius rational-ball covers
is recursively enumerable relative to every oracle.
Stull, Proposition 7. -/
theorem pinnedValidCoverCode_isREIn (n : ℕ) (A : Set ℕ) :
    IsREIn A (pinnedValidCoverCode n) := by
  classical
  exact isREIn_of_computable_decide
    (A := A) (P := pinnedValidCoverCode n)
    (pinnedValidCoverCode_decide_computable n)

/-- The relation that a natural number decodes to a particular
rational-ball list has a computable Boolean test.
Stull, Proposition 7, including noncanonical codes. -/
private theorem pinnedCoverDecode_eq_computable (n : ℕ) :
    Computable
      (fun p : ℕ × List (pinnedRatBall n) =>
        decide (pinnedCoverDecode n p.1 = some p.2)) := by
  classical
  let : DecidableEq (Option (List (pinnedRatBall n))) :=
    Encodable.decidableEqOfEncodable _
  have hf : Computable
      (fun p : ℕ × List (pinnedRatBall n) => p.1) :=
    Computable.fst
  have hs : Computable
      (fun p : ℕ × List (pinnedRatBall n) => p.2) :=
    Computable.snd
  have hleft := (pinnedCoverDecode_computable n).comp hf
  have hright := Computable.option_some.comp hs
  have hpair := hleft.pair hright
  have h := Computable₂.comp primrec_decideEq.to_comp hleft hright
  exact h.of_eq (fun _ => by congr 1)

/-- Every valid decoded cover is accounted for in the enumerated
relation over natural codes and finite lists, even if its original
natural code is noncanonical. Stull, Proposition 7. -/
private theorem pinnedCoverDecode_eq_isREIn
    (n : ℕ) (A : Set ℕ) :
    IsREIn A
      (fun p : ℕ × List (pinnedRatBall n) =>
        pinnedCoverDecode n p.1 = some p.2) :=
  isREIn_of_computable_decide
    (A := A) (pinnedCoverDecode_eq_computable n)

/-- Enumerability of positive rational-ball covering lists is
equivalent to enumerability of the ordinary Encodable cover-code
predicate. Stull, Theorem 5. -/
private theorem pinnedRationalCoverFamily_isREIn_iff_compact
    (n : ℕ) (A : Set ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    IsREIn A (pinnedRationalCoverFamily n F) ↔
      IsREIn A
        (fun k : ℕ => k ∈ compactRationalCoverCodes n F) := by
  constructor
  · intro hfamily
    have himage := hfamily.image
      (pinnedRationalListEncode_computable n)
    have hpred :
        (fun k : ℕ =>
          ∃ C : List (CompactRationalBall n),
            pinnedRationalCoverFamily n F C ∧
              Encodable.encode C = k) =
        (fun k : ℕ => k ∈ compactRationalCoverCodes n F) := by
      funext k
      apply propext
      constructor
      · rintro ⟨C, hC, hcode⟩
        exact (compactRationalCoverCodes_iff_family n F k).2
          ⟨C, hcode, hC⟩
      · intro hk
        obtain ⟨C, hcode, hC⟩ :=
          (compactRationalCoverCodes_iff_family n F k).1 hk
        exact ⟨C, hC, hcode⟩
    rw [hpred] at himage
    exact himage
  · intro hcodes
    have h := hcodes.comp
      (pinnedRationalListEncode_computable n).computableIn
    have hpred :
        (fun C : List (CompactRationalBall n) =>
          Encodable.encode C ∈ compactRationalCoverCodes n F) =
          pinnedRationalCoverFamily n F := by
      funext C
      exact propext (compactRationalCoverCodes_encode_iff_family n F C)
    rw [hpred] at h
    exact h

/-- Enumerability of positive rational-ball covering lists is
equivalent to enumerability of pinned decoded cover codes, with
all noncanonical natural inputs retained.
Stull, Proposition 7. -/
private theorem pinnedRationalCoverFamily_isREIn_iff_pinned
    (n : ℕ) (A : Set ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    IsREIn A (pinnedRationalCoverFamily n F) ↔
      IsREIn A (pinnedCoverCode n F) := by
  constructor
  · intro hfamily
    have hs : Computable
        (fun p : ℕ × List (CompactRationalBall n) => p.2) :=
      Computable.snd
    have hfamilyPair := hfamily.comp hs.computableIn
    have hdecoded := pinnedCoverDecode_eq_isREIn n A
    have hpair := hdecoded.and hfamilyPair
    have hExists := hpair.exists
    have hpred :
        (fun k : ℕ =>
          ∃ C : List (CompactRationalBall n),
            pinnedCoverDecode n k = some C ∧
              pinnedRationalCoverFamily n F C) =
          pinnedCoverCode n F := by
      funext k
      exact propext
        (pinnedCoverCode_iff_decoded_family n F k).symm
    rw [hpred] at hExists
    exact hExists
  · intro hcodes
    have h := hcodes.comp
      (pinnedCoverEncode_computable n).computableIn
    have hpred :
        (fun C : List (CompactRationalBall n) =>
          pinnedCoverCode n F (pinnedCoverEncode n C)) =
          pinnedRationalCoverFamily n F := by
      funext C
      exact propext (pinnedCoverCode_encode_iff_family n F C)
    rw [hpred] at h
    exact h

/-- The finite-cover predicate used by Theorem 5 and the decoded
finite-cover predicate used by Proposition 7 define precisely the
same oracle-relative effective compactness, in every Euclidean
dimension, in particular dimensions one and two.
Stull, Theorem 5 and Proposition 7. -/
theorem effectivelyCompactIn_iff_pinnedEffCompact
    (n : ℕ) (A : Set ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    EffectivelyCompactIn n A F ↔ pinnedEffCompact n A F := by
  constructor
  · rintro ⟨hcompact, hcodes⟩
    have hfamily :=
      (pinnedRationalCoverFamily_isREIn_iff_compact n A F).2 hcodes
    exact ⟨hcompact,
      (pinnedRationalCoverFamily_isREIn_iff_pinned n A F).1 hfamily⟩
  · rintro ⟨hcompact, hcodes⟩
    have hfamily :=
      (pinnedRationalCoverFamily_isREIn_iff_pinned n A F).2 hcodes
    exact ⟨hcompact,
      (pinnedRationalCoverFamily_isREIn_iff_compact n A F).1 hfamily⟩

/-- The natural code of the empty finite rational-ball list is
valid and describes the empty open set.
Stull, Proposition 7, preimage-cover enumeration. -/
theorem pinnedEmptyCoverCode_valid (n : ℕ) :
    pinnedValidCoverCode n
      (pinnedCoverEncode n ([] : List (pinnedRatBall n))) := by
  exact (pinnedValidCoverCode_encode_iff n []).2
    (by simp)

/-- A finite union of rational open balls is open in Euclidean
space. Stull, Proposition 7, preimages of rational covers. -/
theorem pinnedUnion_isOpen
    (n : ℕ) (C : List (pinnedRatBall n)) :
    IsOpen (pinnedUnion n C) := by
  have hset : pinnedUnion n C =
      ⋃ b ∈ C, pinnedBall n b := by
    ext z
    simp only [pinnedUnion, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
  rw [hset]
  exact isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))

/-- The inverse image of a decoded rational open-ball union under
the pinned norm map is open. Stull, Proposition 7, local finite
cover extraction. -/
theorem pinnedNormMap_preimage_isOpen
    (x : PlanePoint) (k : ℕ) :
    IsOpen (pinnedNormMap x ⁻¹' pinnedDecodedUnion 1 k) := by
  have hout : IsOpen (pinnedDecodedUnion 1 k) := by
    cases hc : pinnedCoverDecode 1 k with
    | none =>
        simp [pinnedDecodedUnion, hc]
    | some C =>
        simpa [pinnedDecodedUnion, hc] using
          (pinnedUnion_isOpen 1 C)
  exact hout.preimage (pinnedNormMap_continuous x)

/-- Assuming a uniform computable family of certified preimage covers,
Proposition 7 transfers the Theorem 5 effective-compactness predicate
to the pinned image in the exact oracle join.
Stull, Theorem 5 and Proposition 7. -/
theorem EffectivelyCompactIn.pinnedNormImage_of_preimageCodes
    {A : Set ℕ} {E : Set PlanePoint}
    (hE : EffectivelyCompactIn 2 A E)
    (x : PlanePoint)
    (hpre : pinnedPreimageCoverCodes
      (oracleJoin A (pointOracle x)) x) :
    EffectivelyCompactIn 1
      (oracleJoin A (pointOracle x))
      (pinnedNormImage x E) := by
  have hsource : pinnedEffCompact 2 A E :=
    (effectivelyCompactIn_iff_pinnedEffCompact 2 A E).mp hE
  have hbase :
      charOracle A ≤ᵀ charOracle (oracleJoin A (pointOracle x)) :=
    oracle_joins A (pointOracle x)
  have hsourceJoin :
      pinnedEffCompact 2 (oracleJoin A (pointOracle x)) E :=
    pinnedEffCompact_mono 2 A
      (oracleJoin A (pointOracle x)) E hbase hsource
  have himage :=
    pinnedNormImage_effCompact_of_preimage_codes
      (oracleJoin A (pointOracle x)) x E
      hsourceJoin
      (pinnedValidCoverCode_isREIn 1
        (oracleJoin A (pointOracle x)))
      hpre
  exact (effectivelyCompactIn_iff_pinnedEffCompact 1
    (oracleJoin A (pointOracle x)) (pinnedNormImage x E)).mpr himage

end

end Kolmogorov.PointToSet
