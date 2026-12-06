/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ClosedDomainPointDimension
import EffectiveDimension.SelfSimilar.ComputableSearch

/-!
# Lutz–Mayordomo, Lemma 6.4: computable rational hub functions

Lutz and Mayordomo, *Dimensions of points in self-similar fractals*.  A hub
function for an IFS `S` satisfying the open set condition with witness `G` is a
function `h : Σ* → ℝⁿ` with `h(w) ∈ S_G(w) = S_w(G)` for every word `w`.

**Lemma 6.4.**  If `S` is a computable IFS satisfying the open set condition
with witness `G`, then there is an exactly computable, rational-valued hub
function `h : Σ* → ℚⁿ` for `S` and `G`.

## Proof

Pick a domain ideal point `q` and a dyadic scale `l` with `B(q, 2^{-l}) ⊆ G`
(`G` is open and nonempty, the presentation is dense).  The ratios are
computable (from two separated presentation points), so a rational stopping
table exists.  Approximating `S_w(q)` to precision `(2^{-l}/2) · r_w`, where
`r_w` is the contraction ratio of `S_w`, is computable in `w`.  The resulting
rational point lies in `S_w(B(q, 2^{-l})) ⊆ S_w(G)`, because `S_w` is a
similarity with ratio `r_w`.

The relative form (any oracle `O` representing `S`) and the unrelativized
form for the paper-form computable closed-domain IFS are both stated.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

/-- **Lutz–Mayordomo, Lemma 6.4**, relative to an oracle `O`: a closed-domain
IFS represented in `O` and satisfying the open set condition with witness `G`
has an `O`-computable rational-valued hub function. -/
theorem lutzMayordomo_lemma6_4_relative {n k : ℕ} {O : Set ℕ}
    {S : ClosedDomainIFS n k} (hS : ClosedDomainRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)} (hOSC : ClosedDomainOSC S G) :
    ∃ hub : List (Fin k) → Fin n → ℚ,
      ComputableIn {charOracle O} hub ∧
        ∀ w, rationalEuclideanPoint (hub w) ∈ closedDomainCylinder S G w := by
  obtain ⟨a, b, hab⟩ := hOSC.exists_separated_presentation_points hS.presentation
  have hRatios := hS.ratios_computableIn_of_separated a b hab
  obtain ⟨A, -⟩ := exists_variableRatioApproximation_of_computable_ratios O S.ratios hRatios
  obtain ⟨j, l, hball, -⟩ := hOSC.exists_presentation_inner_scale hS.presentation
  obtain ⟨hub, hcomp, hAcc⟩ := hS.exists_computable_hub A j l
  refine ⟨hub, hcomp, fun w => hOSC.hub_mem_cylinder (hS.presentation.ι j) l hball hub
    (fun v => by simpa only [dyadicRadius] using hAcc v) w⟩

/-- **Lutz–Mayordomo, Lemma 6.4.**  A computable closed-domain IFS satisfying
the open set condition with witness `G` has an exactly computable
rational-valued hub function `h : Σ* → ℚⁿ`, i.e. `h(w) ∈ S_w(G)` for all `w`. -/
theorem lutzMayordomo_lemma6_4 {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S)
    {G : Set (VariableRatioSpace n)} (hOSC : ClosedDomainOSC S G) :
    ∃ hub : List (Fin k) → Fin n → ℚ,
      Computable hub ∧
        ∀ w, rationalEuclideanPoint (hub w) ∈ closedDomainCylinder S G w := by
  obtain ⟨hub, hcomp, hmem⟩ := lutzMayordomo_lemma6_4_relative hS.closedDomainRepresentation hOSC
  exact ⟨hub, computable_of_computableIn_empty hcomp, hmem⟩

end Kolmogorov.PointToSet
