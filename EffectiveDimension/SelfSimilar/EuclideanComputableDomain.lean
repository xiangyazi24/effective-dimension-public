/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ComputableSets
import EffectiveDimension.Euclidean.Presentation

/-!
# Computable closed-domain systems in the Euclidean subspace representation

A computable presentation of a closed domain carries a represented inclusion
into ambient Euclidean space; otherwise an arbitrary noncomputable isometry
can be hidden in the enumeration of the domain, and the attractor of a system
whose internal presentation is computable can have a noncomputable distance
function. The structures below state the hypotheses of the computable-IFS
theorem with this inclusion, a chosen computable domain point, represented
generators and computable ratios, and record no finite-level data.

J. H. Lutz and E. Mayordomo, *Dimensions of Points in Self-Similar
Fractals*, Theorem 6.1 and Corollary 6.2.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric Set
open scoped Computability Topology

noncomputable section

/-- A Euclidean-compatible presentation of a nonempty closed domain carries
an internally computable presentation, a chosen computable domain point, and
a represented inclusion into ambient Euclidean space. Under the paper's
subspace representation this package is derived from computability and
nonemptiness of the domain.
Lutz--Mayordomo, Theorem 6.1, computable domain. -/
structure EuclideanNamedDomain {n k : ℕ}
    (S : ClosedDomainIFS n k) where
  /-- A presentation of the domain subtype. -/
  presentation : Presentation S.domain
  /-- Its internal metric table is computable. -/
  presentation_computable :
    ComputablePresentationIn presentation (∅ : Set ℕ)
  /-- A selected point used for finite-level approximation. -/
  point : S.domain
  /-- A name of the selected point. -/
  pointName : ℕ → ℕ
  /-- The selected point's name is computable. -/
  pointName_computable : Computable pointName
  /-- The name converges to the selected point. -/
  pointName_spec : IsCauchyName presentation point pointName
  /-- The domain inclusion is represented in ambient Euclidean coordinates. -/
  inclusion_represented :
    IsRepresentedMapIn presentation (euclideanPresentation n)
      (∅ : Set ℕ) (fun x : S.domain => (x : VariableRatioSpace n))

/-- The four paper-form fields with a Euclidean-compatible domain
presentation. The finite-level approximants, geometric tail, distance
algorithm and finite-cover search are conclusions, not fields.
Lutz--Mayordomo, Theorem 6.1. -/
structure EuclideanComputableClosedDomainIFS {n k : ℕ}
    (S : ClosedDomainIFS n k) where
  /-- The domain has computable ambient distance function. -/
  domain_computable : ComputableEuclideanClosedSet n S.domain
  /-- A Euclidean-compatible presentation and a computable domain point. -/
  domainPresentation : EuclideanNamedDomain S
  /-- Every generator is represented on that domain presentation. -/
  generators_represented : ∀ i : Fin k,
    IsRepresentedMapIn domainPresentation.presentation
      domainPresentation.presentation (∅ : Set ℕ) (S.step i)
  /-- The finite contraction-ratio family is computable. -/
  ratios_computable :
    IsComputableRealFamilyIn (∅ : Set ℕ) S.ratios.ratio

end

end Kolmogorov.PointToSet
