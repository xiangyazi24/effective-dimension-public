/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EffectiveCompactCovers
import EffectiveDimension.Distance.PinnedGeometry
import EffectiveDimension.Products.RelativePointOracle
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith

/-!
# Effective compactness of pinned distance images

Stull, "Pinned distance sets using effective dimension",
Proposition 7: a computable continuous map sends an effectively
compact set to an effectively compact image.

The pinned distance map is one-Lipschitz. A uniform family of
certified rational preimage covers is the effective ingredient
needed to transfer positive cover semidecision. The construction
of such a family from the pin's Cauchy name is a separate
computable-analysis proof obligation.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology Computability

noncomputable section

/-- A point x is computable relative to A when its canonical
dyadic Cauchy name is A-computable, as required by Stull,
Proposition 7. -/
def pinnedPointComputableIn (A : Set ℕ) (x : PlanePoint) : Prop :=
  ComputableIn {charOracle A} (euclideanPointIndex x)

/-- A point has an oracle-computable Cauchy name relative to its
own canonical point oracle; the point-representation premise of
Stull, Proposition 7. -/
theorem pinnedPointComputable_self (x : PlanePoint) :
    pinnedPointComputableIn (pointOracle x) x :=
  euclideanPointIndex_computableIn x

/-- The pinned norm map, viewed as a point of one-dimensional
Euclidean space, from Stull, Proposition 7. -/
def pinnedNormMap (x : PlanePoint) (y : PlanePoint) : RealPoint :=
  euclideanOne (dist x y)

/-- The one-dimensional Euclidean representation of the pinned
distance image in Stull, Proposition 7. -/
def pinnedNormImage (x : PlanePoint) (E : Set PlanePoint) :
    Set RealPoint :=
  pinnedNormMap x '' E

/-- The usual real distance agrees with the one-coordinate
Euclidean distance; the coordinate identification used in
Stull, Proposition 7. -/
theorem pinnedEuclideanOne_dist (a b : ℝ) :
    dist (euclideanOne a) (euclideanOne b) = dist a b := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- The one-coordinate Euclidean embedding is continuous,
as used in Stull, Proposition 7. -/
theorem pinnedEuclideanOne_continuous :
    Continuous (euclideanOne : ℝ → RealPoint) := by
  have hc : Continuous (fun t : ℝ => (fun _ : Fin 1 => t)) :=
    continuous_pi (fun _ => continuous_id)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp hc

/-- The pinned norm map is continuous, by the one-Lipschitz
geometry of Stull, Proposition 7. -/
theorem pinnedNormMap_continuous (x : PlanePoint) :
    Continuous (pinnedNormMap x) := by
  exact pinnedEuclideanOne_continuous.comp (pinnedDistance_continuous x)

/-- The pinned distance map has an explicit one-Lipschitz modulus:
an input perturbation below epsilon yields an output perturbation
below epsilon; Stull, Proposition 7. -/
theorem pinnedNormMap_modulus (x y z : PlanePoint) (ε : ℝ)
    (hyz : dist y z < ε) :
    dist (pinnedNormMap x y) (pinnedNormMap x z) < ε := by
  have heq :
      dist (pinnedNormMap x y) (pinnedNormMap x z) =
        |dist x y - dist x z| := by
    simp [pinnedNormMap, pinnedEuclideanOne_dist, Real.dist_eq]
  rw [heq]
  exact (pinnedDistance_reverse_triangle x y z).trans_lt hyz

/-- Uniform stability of the pinned norm when both the pin and
input point are approximated: rational approximations with errors
less than epsilon/2 each give an output error below epsilon,
as in Stull, Proposition 7. -/
theorem pinnedNormNorm_input_modulus
    (x x' y y' : PlanePoint) (ε : ℝ)
    (hx : dist x x' < ε / 2)
    (hy : dist y y' < ε / 2) :
    |dist x y - dist x' y'| < ε := by
  exact (pinnedDistance_stability x x' y y').trans_lt (by linarith)

/-- The one-dimensional pinned distance image of a compact set
is compact; this consumes the existing pinned-distance
compactness theorem, Stull, Proposition 7. -/
theorem pinnedNormImage_isCompact (x : PlanePoint)
    {E : Set PlanePoint} (hE : IsCompact E) :
    IsCompact (pinnedNormImage x E) := by
  have hreal : IsCompact (pinnedDistanceSet x E) :=
    pinnedDistanceSet_isCompact x hE
  have himage : pinnedNormImage x E =
      euclideanOne '' pinnedDistanceSet x E := by
    simp only [pinnedNormImage, pinnedNormMap,
      pinnedDistanceSet, Set.image_image]
    rfl
  rw [himage]
  exact hreal.image pinnedEuclideanOne_continuous

/-- A uniform family of A-computable finite rational source-cover
codes for preimages of one-dimensional rational-ball unions.
Soundness and compact-subcover completeness are the two geometric
properties used in Stull, Proposition 7. -/
structure pinnedPreimageCoverCodes (A : Set ℕ) (x : PlanePoint) where
  code : ℕ × ℕ → ℕ
  computable : ComputableIn {charOracle A} code
  valid : ∀ k t, pinnedValidCoverCode 1 k →
    pinnedValidCoverCode 2 (code (k, t))
  sound : ∀ k t, pinnedValidCoverCode 1 k →
    pinnedDecodedUnion 2 (code (k, t)) ⊆
      pinnedNormMap x ⁻¹' pinnedDecodedUnion 1 k
  complete : ∀ k, pinnedValidCoverCode 1 k →
    ∀ E : Set PlanePoint, IsCompact E →
      E ⊆ pinnedNormMap x ⁻¹' pinnedDecodedUnion 1 k →
      ∃ t, E ⊆ pinnedDecodedUnion 2 (code (k, t))

/-- The enumerated rational-preimage cover family transfers
effective compactness from a planar set to its one-dimensional
pinned distance image, uniformly in a prescribed oracle.
This is the semidecision mechanism of Stull, Proposition 7. -/
theorem pinnedNormImage_effCompact_of_preimage_codes
    (A : Set ℕ) (x : PlanePoint) (E : Set PlanePoint)
    (hE : pinnedEffCompact 2 A E)
    (hvalid : IsREIn A (pinnedValidCoverCode 1))
    (hpre : pinnedPreimageCoverCodes A x) :
    pinnedEffCompact 1 A (pinnedNormImage x E) := by
  refine ⟨pinnedNormImage_isCompact x hE.1, ?_⟩
  have hvalidPair :
      IsREIn A (fun p : ℕ × ℕ => pinnedValidCoverCode 1 p.1) :=
    hvalid.comp Computable.fst.computableIn
  have hsourcePair :
      IsREIn A (fun p : ℕ × ℕ =>
        pinnedCoverCode 2 E (hpre.code p)) :=
    hE.2.comp hpre.computable
  have hsem :
      IsREIn A (fun k : ℕ =>
        ∃ t : ℕ, pinnedValidCoverCode 1 k ∧
          pinnedCoverCode 2 E (hpre.code (k, t))) :=
    (hvalidPair.and hsourcePair).exists
  have hiff (k : ℕ) :
      pinnedCoverCode 1 (pinnedNormImage x E) k ↔
        ∃ t : ℕ, pinnedValidCoverCode 1 k ∧
          pinnedCoverCode 2 E (hpre.code (k, t)) := by
    constructor
    · rintro ⟨hk, hcover⟩
      have hinv : E ⊆ pinnedNormMap x ⁻¹'
          pinnedDecodedUnion 1 k := by
        intro y hy
        exact hcover ⟨y, hy, rfl⟩
      obtain ⟨t, ht⟩ := hpre.complete k hk E hE.1 hinv
      exact ⟨t, hk, hpre.valid k t hk, ht⟩
    · rintro ⟨t, hk, ⟨_, hcover⟩⟩
      refine ⟨hk, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      exact (hpre.sound k t hk) (hcover hy)
  have hpred :
      pinnedCoverCode 1 (pinnedNormImage x E) =
        (fun k : ℕ =>
          ∃ t : ℕ, pinnedValidCoverCode 1 k ∧
            pinnedCoverCode 2 E (hpre.code (k, t))) := by
    funext k
    exact propext (hiff k)
  rw [hpred]
  exact hsem

end

end Kolmogorov.PointToSet
