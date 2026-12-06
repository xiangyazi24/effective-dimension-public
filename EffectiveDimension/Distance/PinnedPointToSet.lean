/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CompactCoverRequests
import EffectiveDimension.Distance.EffectiveCompactImage
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import KolmogorovMathlib.Oracle.Joins
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Rational covers and point-to-set formulas for pinned distances

The finite rational-cover representations, the one-dimensional isometry,
and the prescribed-oracle point-to-set formula associated with
D. M. Stull, "Pinned distance sets using effective dimension",
Theorem 5 and Proposition 7.

The actual construction of a uniformly computable preimage-cover family
from the pin's oracle is not established by the imported image theorem:
that theorem takes such a family as a hypothesis.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

noncomputable section

/-- The two rational-ball representations have identical open sets.
Stull, Theorem 5 and Proposition 7. -/
theorem compactRationalOpenBall_eq_pinnedBall
    (n : ℕ) (b : CompactRationalBall n) :
    compactRationalOpenBall n b = pinnedBall n b := by
  rfl

/-- A finite list of rational balls has the same geometric union in
both cover representations. Stull, Theorem 5 and Proposition 7. -/
theorem compactRationalBallUnion_eq_pinnedUnion
    (n : ℕ) (C : List (CompactRationalBall n)) :
    compactRationalBallUnion n C = pinnedUnion n C := by
  ext z
  simp only [compactRationalBallUnion, pinnedUnion,
    compactRationalOpenBall_eq_pinnedBall, Set.mem_iUnion,
    exists_prop]
  rfl

/-- For a canonical encoding of a finite rational-ball list, membership
in the cover-code set is equivalent to positivity of the radii and
coverage by that list. Stull, Theorem 5. -/
theorem compactRationalCoverCodes_encode_iff
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))
    (C : List (CompactRationalBall n)) :
    Encodable.encode C ∈ compactRationalCoverCodes n E ↔
      (∀ b ∈ C, (0 : ℚ) < b.2) ∧
        E ⊆ compactRationalBallUnion n C := by
  constructor
  · rintro ⟨D, hcode, hpositive, hcover⟩
    have hD : D = C := Encodable.encode_injective hcode
    subst D
    exact ⟨hpositive, hcover⟩
  · rintro ⟨hpositive, hcover⟩
    exact ⟨C, rfl, hpositive, hcover⟩

/-- For the corresponding encodings of the same finite list, the
two cover predicates agree. The encoding functions are kept explicit,
because their numerical code values must not be assumed equal.
Stull, Theorem 5 and Proposition 7. -/
theorem pinnedCoverCode_encoded_iff
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))
    (C : List (CompactRationalBall n)) :
    pinnedCoverCode n E (pinnedCoverEncode n C) ↔
      Encodable.encode C ∈ compactRationalCoverCodes n E := by
  rw [pinnedCoverCode_encode_iff,
    compactRationalCoverCodes_encode_iff,
    compactRationalBallUnion_eq_pinnedUnion]

/-- Every valid decoded cover in the pinned representation corresponds
to a canonical encoded cover in the rational-cover representation.
This also applies to decoded codes that are not assumed to be
canonical encodings. Stull, Theorem 5 and Proposition 7. -/
theorem pinnedCoverCode_iff_decoded_compact
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) :
    pinnedCoverCode n E k ↔
      ∃ C : List (CompactRationalBall n),
        pinnedCoverDecode n k = some C ∧
          Encodable.encode C ∈ compactRationalCoverCodes n E := by
  constructor
  · rintro ⟨hvalid, hcover⟩
    cases hc : pinnedCoverDecode n k with
    | none =>
        simp [pinnedValidCoverCode, hc] at hvalid
    | some C =>
        refine ⟨C, rfl, ?_⟩
        apply (compactRationalCoverCodes_encode_iff n E C).2
        have hpositive : ∀ b ∈ C, (0 : ℚ) < b.2 := by
          simpa [pinnedValidCoverCode, hc] using hvalid
        have hsubset : E ⊆ pinnedUnion n C := by
          simpa [pinnedDecodedUnion, hc] using hcover
        exact ⟨hpositive, by
          simpa only [compactRationalBallUnion_eq_pinnedUnion]
            using hsubset⟩
  · rintro ⟨C, hc, hcode⟩
    obtain ⟨hpositive, hcover⟩ :=
      (compactRationalCoverCodes_encode_iff n E C).1 hcode
    exact ⟨by simpa [pinnedValidCoverCode, hc] using hpositive,
      by simpa [pinnedDecodedUnion, hc,
        compactRationalBallUnion_eq_pinnedUnion] using hcover⟩

/-- Every compact Euclidean set is effectively compact relative to
an oracle coding the positive finite rational-cover predicate.
Stull, Theorem 5, oracle existence. -/
theorem isCompact_exists_effectivelyCompactIn
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsCompact E) :
    ∃ A : Set ℕ, EffectivelyCompactIn n A E := by
  refine ⟨Encodable.encode '' compactRationalCoverCodes n E,
    hE, ?_⟩
  exact isREIn_encode_image (compactRationalCoverCodes n E)

/-- A countable family of compact planar pieces admits a preselected
oracle for each piece, without dependence on any subsequently chosen
pin. Stull, Theorems 1, 5 and 8. -/
theorem compactPieces_exists_effectiveOracles
    (K : ℕ → Set PlanePoint)
    (hK : ∀ n : ℕ, IsCompact (K n)) :
    ∃ A : ℕ → Set ℕ,
      ∀ n : ℕ, EffectivelyCompactIn 2 (A n) (K n) := by
  let A : ℕ → Set ℕ :=
    fun n => Encodable.encode '' compactRationalCoverCodes 2 (K n)
  refine ⟨A, ?_⟩
  intro n
  exact ⟨hK n,
    isREIn_encode_image (compactRationalCoverCodes 2 (K n))⟩

/-- The pinned norm image is exactly the one-coordinate embedding
of the real pinned distance set. Stull, Proposition 7. -/
theorem pinnedNormImage_eq_euclideanOne_image
    (x : PlanePoint) (E : Set PlanePoint) :
    pinnedNormImage x E =
      euclideanOne '' pinnedDistanceSet x E := by
  simp only [pinnedNormImage, pinnedDistanceSet, Set.image_image]
  rfl

/-- The real pinned distance set and its one-coordinate Euclidean
image have equal Hausdorff dimensions, because the embedding is an
isometry. Stull, Proposition 7 and Theorem 5. -/
theorem pinnedNormImage_dimH
    (x : PlanePoint) (E : Set PlanePoint) :
    dimH (pinnedNormImage x E) =
      dimH (pinnedDistanceSet x E) := by
  rw [pinnedNormImage_eq_euclideanOne_image]
  have hisometry : Isometry (euclideanOne : ℝ → RealPoint) :=
    Isometry.of_dist_eq fun a b => pinnedEuclideanOne_dist a b
  exact hisometry.dimH_image (pinnedDistanceSet x E)

/-- A compact planar source has a compact one-dimensional pinned
distance image; this is the topological part of Proposition 7.
Stull, Proposition 7. -/
theorem EffectivelyCompactIn.pinnedNormImage_isCompact
    {A : Set ℕ} {E : Set PlanePoint}
    (hE : EffectivelyCompactIn 2 A E) (x : PlanePoint) :
    IsCompact (pinnedNormImage x E) :=
  _root_.Kolmogorov.PointToSet.pinnedNormImage_isCompact x hE.isCompact

/-- Once the pinned image is effectively compact in the joined
oracle, Theorem 5 gives exactly the fixed-oracle equality over the
original compact piece. Stull, Theorem 5 and Proposition 7. -/
theorem pinnedDistanceSet_pointToSet_of_effectiveImage
    (A : Set ℕ) (x : PlanePoint) (E : Set PlanePoint)
    (himage : EffectivelyCompactIn 1
      (oracleJoin A (pointOracle x)) (pinnedNormImage x E)) :
    dimH (pinnedDistanceSet x E) =
      ⨆ y ∈ E,
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y))).1 := by
  calc
    dimH (pinnedDistanceSet x E) =
        dimH (pinnedNormImage x E) :=
      (pinnedNormImage_dimH x E).symm
    _ = ⨆ z ∈ pinnedNormImage x E,
          (staticPointDimensions (euclideanPresentation 1)
            (oracleJoin A (pointOracle x)) z).1 :=
      himage.pointToSet
    _ = ⨆ y ∈ E,
          (staticPointDimensions (euclideanPresentation 1)
            (oracleJoin A (pointOracle x))
            (euclideanOne (dist x y))).1 := by
      unfold pinnedNormImage pinnedNormMap
      apply le_antisymm
      · refine iSup_le fun z => iSup_le fun hz => ?_
        obtain ⟨y, hy, rfl⟩ := hz
        exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
      · refine iSup_le fun y => iSup_le fun hy => ?_
        exact le_iSup_of_le (euclideanOne (dist x y))
          (le_iSup_of_le ⟨y, hy, rfl⟩ le_rfl)

/-- The preimage-cover certificate of Proposition 7 transfers the
older effective-cover predicate using precisely the join of the base
oracle and the pin's point oracle. Stull, Proposition 7. -/
theorem pinnedNormImage_pinnedEffCompact_of_preimageCodes
    (A : Set ℕ) (x : PlanePoint) (E : Set PlanePoint)
    (hE : pinnedEffCompact 2 A E)
    (hvalid : IsREIn (oracleJoin A (pointOracle x))
      (pinnedValidCoverCode 1))
    (hpre : pinnedPreimageCoverCodes
      (oracleJoin A (pointOracle x)) x) :
    pinnedEffCompact 1 (oracleJoin A (pointOracle x))
      (pinnedNormImage x E) := by
  have hjoin :
      charOracle A ≤ᵀ charOracle (oracleJoin A (pointOracle x)) :=
    oracle_joins A (pointOracle x)
  exact pinnedNormImage_effCompact_of_preimage_codes
    (oracleJoin A (pointOracle x)) x E
    (pinnedEffCompact_mono 2 A
      (oracleJoin A (pointOracle x)) E hjoin hE)
    hvalid hpre

end

end Kolmogorov.PointToSet
