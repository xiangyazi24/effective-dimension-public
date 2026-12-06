/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDefinitions

namespace Kolmogorov.PointToSet.Cholak

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Lemma 1 (§3) of Cholak–Csörnyei–N. Lutz–P. Lutz–Mayordomo–Stull,
arXiv:2509.05211v2, as printed: no nonemptiness hypotheses, density
`0 < α < 1/2`. -/
def Lemma1Printed : Prop :=
  ∀ (X V : Type) (points : Finset X) (vertices : Finset V) (N : V → Finset X)
    (near : X → V → V → Prop) (α : ℝ),
    0 < α → α < 1 / 2 → (∀ v ∈ vertices, N v ⊆ points) →
    (∀ v ∈ vertices, α * (points.card : ℝ) ≤ ((N v).card : ℝ)) →
    (∀ v ∈ vertices, ∀ d ∈ N v,
      ((vertices.filter fun u => near d u v).card : ℝ) ≤ α ^ 2 / 4 * (vertices.card : ℝ)) →
    ∃ u ∈ vertices, ∃ v ∈ vertices,
      α ^ 2 / 2 * (points.card : ℝ) <
        ((points.filter fun d => d ∈ N u ∧ d ∈ N v ∧ ¬ near d u v).card : ℝ)

/-- Lemma 1 (§3) of Cholak et al., arXiv:2509.05211v2, is false as
printed: with one point, no vertices and density one quarter, all
vertex-indexed hypotheses hold but no pair of vertices exists. -/
theorem lemma1_printed_false : ¬ Lemma1Printed := by
  intro h
  unfold Lemma1Printed at h
  obtain ⟨u, hu, _⟩ :=
    h Unit Unit ({()} : Finset Unit) (∅ : Finset Unit)
      (fun _ => ∅) (fun _ _ _ => False) (1 / 4)
      (by norm_num) (by norm_num) (by simp) (by simp) (by simp)
  simp at hu

end

end Kolmogorov.PointToSet.Cholak
