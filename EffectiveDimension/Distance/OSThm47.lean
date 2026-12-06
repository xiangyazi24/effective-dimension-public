/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSBranchCounterExclusion
import EffectiveDimension.Distance.OSProp434BranchConfiguration
import EffectiveDimension.Distance.OSProp417

/-!
# Orponen–Shmerkin 2301.10199, dyadic cell forms of Proposition 4.15 and Theorem 4.7

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Proposition 4.15, the proof of Theorem 4.7
(text l. 1146–1262) and §4.4 (choice of the ABC exponents).

The predicates here are the fixed-width dyadic cell predicates `OSProjection ω s σ t`,
not the literal continuous measure/direction formulation in the paper.
At depth `n` the slopes are `k · 2^{-n}` for integer indices
`0 ≤ k < 2^n`; the high-multiplicity mass is measured in the unit cell.

`os_prop_415` is a local uniform strengthening of the dyadic cell analogue of
Proposition 4.15. The printed range (4.16) has strict upper endpoint `σ < t/2`,
whereas here the reference exponent satisfies `(t-s)/2 < σ₀ ≤ t/2`.
There is one step `τ > 0` such that projection at every width for `σ` implies
projection at every width for `σ - τ`, for every `σ ∈ [σ₀, σ₀ + τ]`.
In particular this interval is allowed to extend above `t/2`.
The separated ABC exponents `α = t - σ₀ + ρ`, `β = σ₀ - ρ`,
`γ = s - ρ` are fixed from the reference parameters before choosing the step,
so the ABC theorem is applied once, even at `σ₀ = t/2`. The positive loss
`ρ` gives strict separation of the exponents at that endpoint.
The step combines `os_prop_434` at width `max ω 1` using projection at width
`2 * max ω 1 + 1`, with `os_branch_counter_false` using projection at width `9`.
Only the decrement is required to be uniform in width: the positive error
exponent and the large-scale cutoff in each projection predicate may depend on width.

`os_thm_47` is the dyadic cell-form analogue of Theorem 4.7: under
`0 < s < min(t, 2-t)`, it gives `OSProjection ω s σ t` for every width
`ω` and every `σ > (t-s)/2`. The base case is Proposition 4.17
(`os_prop_417`, with an exponent improvement uniform in width), and the
infimum of admissible exponents is lowered by `os_prop_415`.
The conclusion is about the nonnegative dyadic slope grid and unit-cell mass,
not a direct assertion for continuous measures and directions.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- Proposition 4.34 and the exclusion of its branch configuration imply
the projection improvement at a fixed width, once the ABC exponents and
strict gaps have been chosen as in §4.4 of Orponen–Shmerkin. -/
private theorem projection_decrease_of_branch_exclusion
    {s t σ ρ τ α β χ δ₀ ω : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hρ : 0 < ρ) (hρs : ρ ≤ s)
    (hτ : 0 < τ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hβ : β ≤ σ) (hχ : 0 < χ) (hδ₀ : 0 < δ₀)
    (hα : t - σ + 2 * (6 * τ / ρ) < α) (hξ : 8 * (6 * τ / ρ) < χ)
    (hABC : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {A B C : Finset ℤ},
      (A.card : ℝ) ≤ δ ^ (-α) → IsDeltaSetZ δ β (δ ^ (-χ)) B →
      IsDeltaSetZ δ (s - ρ) (δ ^ (-χ)) C →
      (∀ k ∈ B, |(k : ℝ) * δ| ≤ 2) → (∀ k ∈ C, |(k : ℝ) * δ| ≤ 2) →
      ∃ c ∈ C, ∀ G ⊆ A ×ˢ B, δ ^ χ * (A.card * B.card) ≤ G.card →
        δ ^ (-χ) * A.card ≤ deltaCount δ (abcProj δ c G))
    (hP : ∀ ω, OSProjection ω s σ t) :
    OSProjection ω s (σ - τ) t := by
  classical
  refine OSProjection.mono_width (ω' := max ω 1) ?_ (le_max_left _ _)
  let ω₁ := max ω 1
  have hω₁ : 1 ≤ ω₁ := le_max_right _ _
  have hω₃ : 0 ≤ ω₁ + 3 := by linarith only [hω₁]
  obtain ⟨κ, hκ, h₀, hbcf⟩ := os_branch_counter_false (ω' := ω₁ + 3) (ωL := 8) (ζ := ρ)
    (σ := σ) (ξ₀ := 6 * τ / ρ) (α := α) (β := β) (γ := s - ρ) hs0.le hs1
    (hP (8 + 1)) le_rfl hω₃ hσ0 hσ1 hβ le_rfl hχ hδ₀ hABC hα hξ
  obtain ⟨ε, hε, m₀, h434⟩ := os_prop_434 (ω := ω₁) (σ := σ) (t := t) (ζ := ρ) (ζ₀ := τ) (κ := κ)
    hω₁ hs0 hs1 hρ hρs hτ.le hκ (hP _)
  refine ⟨ε, hε, max m₀ ⌈12 * h₀ / ρ⌉₊, fun n hn P w E hF hR hE hEδ => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨h, hh, -, P', w', E', hbc⟩ := h434 n (le_of_max_le_left hn) P w E hF hR hE hEδ hc
  refine hbcf h ?_ P' w' E' hbc
  have h1 : (12 * h₀ / ρ : ℝ) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  rw [div_le_iff₀ hρ] at h1
  have h2 : (h₀ : ℝ) ≤ h := by linarith only [h1, hh]
  exact_mod_cast h2

/-- **Orponen–Shmerkin, Proposition 4.15: dyadic cell-form local uniform strengthening.**
Under `0 < s < min(t, 2-t)` and `(t-s)/2 < σ₀ ≤ t/2`, a single positive
step `τ` works for every `σ ∈ [σ₀, σ₀ + τ]`: if `OSProjection ω s σ t`
holds at every width, then `OSProjection ω s (σ - τ) t` holds at every width.
Unlike the strict upper endpoint in the printed (4.16), the reference exponent
may equal `t/2` and the interval may extend above it. The fixed separated
ABC exponents chosen using `σ₀` permit this extension. The decrement is uniform
in width; the error exponent and scale cutoff of the fixed-width projection
predicates need not be uniform in width. -/
theorem os_prop_415 {s t σ₀ : ℝ} (hs0 : 0 < s) (hst : s < t) (hs2 : s < 2 - t)
    (hσ₀ : (t - s) / 2 < σ₀) (hσ₀t : σ₀ ≤ t / 2) :
    ∃ τ > (0 : ℝ), ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ σ₀ + τ → (∀ ω, OSProjection ω s σ t) →
      ∀ ω, OSProjection ω s (σ - τ) t := by
  classical
  have hs1 : s ≤ 1 := by linarith only [hst, hs2]
  have hσ₀0 : 0 < σ₀ := by linarith only [hst, hσ₀]
  have hα1 : 0 < 1 - (t - σ₀) := by linarith only [hs2, hσ₀]
  have hgap : 0 < 2 * σ₀ - (t - s) := by linarith only [hσ₀]
  set ρ := min (min (σ₀ / 2) ((1 - (t - σ₀)) / 2)) (min ((2 * σ₀ - (t - s)) / 4) (s / 2)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hρ1 : ρ ≤ σ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ (1 - (t - σ₀)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ (2 * σ₀ - (t - s)) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ s / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨χ, hχ, δ₀, hδ₀, hABC⟩ := os_thm_17 (α := t - σ₀ + ρ) (β := σ₀ - ρ) (γ := s - ρ)
    (by linarith only [hσ₀0, hρ1]) (by linarith only [hσ₀t, hρ0])
    (by linarith only [hα1, hρ2]) (by linarith only [hgap, hρ3])
    (by linarith only [hs1, hρ0])
  set g := min (ρ / 2) (χ / 8) with hg
  have hg0 : 0 < g := lt_min (by positivity) (by positivity)
  have hg1 : g ≤ ρ / 2 := min_le_left _ _
  have hg2 : g ≤ χ / 8 := min_le_right _ _
  set τ := min (ρ * g / 24) ((1 - σ₀) / 2) with hτ
  have hσ₀lt : σ₀ < 1 := by linarith only [hσ₀t, hs2, hs0]
  have hτ0 : 0 < τ := lt_min (by positivity) (by linarith only [hσ₀lt])
  have hτ1 : τ ≤ ρ * g / 24 := min_le_left _ _
  have hτ2 : τ ≤ (1 - σ₀) / 2 := min_le_right _ _
  have hξ : 6 * τ / ρ ≤ g / 4 := by
    rw [div_le_iff₀ hρ0]
    linarith only [hτ1]
  refine ⟨τ, hτ0, fun σ hσ1 hσ2 hP ω => ?_⟩
  exact projection_decrease_of_branch_exclusion (ω := ω) (α := t - σ₀ + ρ)
    (β := σ₀ - ρ) hs0 hs1 hρ0 (by linarith only [hρ4, hs0]) hτ0
    (by linarith only [hσ₀0, hσ1]) (by linarith only [hσ2, hτ2, hσ₀lt])
    (by linarith only [hσ1, hρ0]) hχ hδ₀
    (by linarith only [hσ1, hξ, hg1, hρ0])
    (by linarith only [hξ, hg2, hχ]) hABC hP

/-- **Orponen–Shmerkin, Theorem 4.7: dyadic cell-form analogue.**
For `0 < s < min(t, 2-t)` and `σ > (t-s)/2`, the fixed-width predicate
`OSProjection ω s σ t` holds for every real width `ω`. Thus for each width
there exist a positive error exponent `ε` and a scale cutoff `m₀` such that
at every depth `n ≥ m₀`, every admissible regular/Frostman cell configuration
and nonnegative dyadic slope set contains a slope `k · 2^{-n}` with
`0 ≤ k < 2^n` whose unit-cell high-multiplicity mass (threshold `2^{σ n}`)
is at most `2^{-ε n}`. The choices of `ε` and `m₀` may depend on width.
This is not the literal continuous measure/direction statement of Theorem 4.7. -/
theorem os_thm_47 {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (hs2 : s < 2 - t) {σ : ℝ}
    (hσ : (t - s) / 2 < σ) (ω : ℝ) : OSProjection ω s σ t := by
  classical
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨η, hη, hbase⟩ := os_prop_417 (t := t) hs0 hs1 (by linarith) (by linarith)
  by_contra hc
  rcases le_or_gt (t / 2 - η) σ with h | h
  · exact hc ((hbase ω).mono h)
  set S := {x : ℝ | σ ≤ x ∧ ∀ ω', OSProjection ω' s x t} with hS
  have hSne : S.Nonempty := ⟨t / 2 - η, h.le, hbase⟩
  have hSbdd : BddBelow S := ⟨σ, fun x hx => hx.1⟩
  set σ₀ := sInf S with hσ₀
  have hσσ₀ : σ ≤ σ₀ := le_csInf hSne fun x hx => hx.1
  have hσ₀t : σ₀ ≤ t / 2 := (csInf_le hSbdd ⟨h.le, hbase⟩).trans (by linarith)
  obtain ⟨τ, hτ, hstep⟩ := os_prop_415 hs0 hst hs2 (hσ.trans_le hσσ₀) hσ₀t
  obtain ⟨x, hxS, hx⟩ := exists_lt_of_csInf_lt hSne (show σ₀ < σ₀ + τ by linarith)
  have hσ₀x : σ₀ ≤ x := csInf_le hSbdd hxS
  have hP := hstep x hσ₀x hx.le hxS.2
  rcases le_or_gt σ (x - τ) with h' | h'
  · have : σ₀ ≤ x - τ := csInf_le hSbdd ⟨h', hP⟩
    linarith
  · exact hc ((hP ω).mono h'.le)

end

end Kolmogorov.PointToSet
