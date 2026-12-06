/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ClosedDomainIFS
import EffectiveDimension.Distance.CompactPointToSet
import KolmogorovMathlib.PointToSet.Dynamics.BowenBalls
import KolmogorovMathlib.Oracle.Universal.Enumeration
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Computability.Primrec.List
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Euclidean sets and effective compact covers

A real-valued Euclidean function is computable when its values on the fixed
rational ideal sequence have uniform rational approximations. A closed set
is computable when its distance function is, and computably closed when
positive lower bounds on the distance from ideal points are recursively
enumerable; the first implies the second and the converse fails. A
computable presentation of a closed domain carries a computable name of the
chosen base point. Effective finite-cover search data for a compact set
gives effective compactness in the sense of the compact point-to-set
principle.

J. H. Lutz and E. Mayordomo, *Dimensions of Points in Self-Similar
Fractals*, Section 2, Observations 2.1 and 2.2, and Section 5.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped Topology BigOperators NNReal Computability

noncomputable section

/-- Computability of a real-valued Euclidean function on the fixed rational
ideal sequence. This is `IsComputableRealFamilyIn` with the empty oracle.
It is the project-native numerical part of Cauchy-name computability; a full
represented-map relation additionally packages how arbitrary names are
transformed. Lutz--Mayordomo, Section 2, computable real functions. -/
def ComputableEuclideanFunction (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsComputableRealFamilyIn (∅ : Set ℕ)
    (fun a : ℕ => f ((euclideanPresentation n).ι a))

/-- A Euclidean closed set is distance-computable when its distance function
has uniform rational approximations on the fixed ideal sequence. Closedness
is retained as a separate mathematical hypothesis. This formalization is the
closest existing project notion to the paper's Cauchy-name definition; it is
weaker only by not rebuilding the general arbitrary-name evaluator inside
this file. Lutz--Mayordomo, Observation 2.1. -/
def ComputableEuclideanClosedSet (n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClosed F ∧
    ComputableEuclideanFunction n (fun x => Metric.infDist x F)

/-- The negative-information form of a Euclidean closed set: strict positive
lower bounds on the distance from ideal points are recursively enumerable.
This is the project's formulation of computable closedness.
Lutz--Mayordomo, Observation 2.2. -/
def ComputablyClosedEuclideanSet (n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsREIn (∅ : Set ℕ) (fun aq : ℕ × ℚ =>
    (aq.2 : ℝ) < Metric.infDist ((euclideanPresentation n).ι aq.1) F)

/-- A distance-computable closed set is computably closed. The converse is
not asserted. Lutz--Mayordomo, Observation 2.2. -/
theorem computableEuclideanClosedSet_computablyClosed
    {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : ComputableEuclideanClosedSet n F) :
    ComputablyClosedEuclideanSet n F := by
  exact birkhoff_computableIn_gt (∅ : Set ℕ)
    (fun a : ℕ => Metric.infDist ((euclideanPresentation n).ι a) F) hF.2

/-- The ambient Euclidean point determined by a rational coordinate vector. -/
def euclideanRationalPoint (n : ℕ) (q : Fin n → ℚ) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun i : Fin n => (q i : ℝ))

/-- The finite Euclidean set represented by a list of rational coordinate
vectors. These are the finite-level approximants used in Theorem 6.1. -/
def rationalFiniteSet (n : ℕ) (points : List (Fin n → ℚ)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ q ∈ points, x = euclideanRationalPoint n q}

/-- A computable presentation of the closed domain together with a computable
Cauchy name of the chosen base point. Represented generators are stated
relative to this presentation, so they are evaluated only on the domain and
need no global extension. Lutz--Mayordomo, Section 5. -/
structure ClosedDomainComputablePresentation {n k : ℕ}
    (S : ClosedDomainIFS n k) where
  /-- The fixed presentation of the domain subtype. -/
  presentation : Presentation S.domain
  /-- The domain metric table is computable. -/
  presentation_computable :
    ComputablePresentationIn presentation (∅ : Set ℕ)
  /-- A Cauchy name of the chosen base point. -/
  baseName : ℕ → ℕ
  /-- The base-point name is computable. -/
  baseName_computable : Computable baseName
  /-- The name approximates the selected domain point. -/
  baseName_spec : IsCauchyName presentation S.basePoint baseName

/-- Effective finite-cover data for a compact Euclidean set. The stage
relation is the semidecision performed by a finite rational approximation;
its specification says that the search succeeds exactly for genuine finite
rational-ball covers. This keeps cover enumeration distinct from distance
computability. -/
structure ComputableCompactCoverData (n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The stage-indexed cover search relation. -/
  stage : ℕ × ℕ → Prop
  /-- The stage relation is recursively enumerable. -/
  stage_re : IsREIn (∅ : Set ℕ) stage
  /-- Search succeeds exactly for the finite rational-ball cover codes. -/
  stage_spec : ∀ code,
    code ∈ compactRationalCoverCodes n F ↔
      ∃ s : ℕ, stage (code, s)

/-- A compact set with effective finite-cover search is effectively compact
in the sense used by the compact point-to-set principle. -/
theorem effectivelyCompactIn_of_coverData
    {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hcompact : IsCompact F) (hdata : ComputableCompactCoverData n F) :
    EffectivelyCompactIn n (∅ : Set ℕ) F := by
  refine ⟨hcompact, ?_⟩
  have hre : IsREIn (∅ : Set ℕ)
      (fun code : ℕ => ∃ s : ℕ, hdata.stage (code, s)) :=
    IsREIn.exists hdata.stage_re
  rcases hre with ⟨f, hf, hdom⟩
  refine ⟨f, hf, ?_⟩
  intro code
  exact (hdata.stage_spec code).trans (hdom code)

end

end Kolmogorov.PointToSet
