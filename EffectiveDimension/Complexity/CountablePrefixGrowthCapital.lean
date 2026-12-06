/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Complexity.PrefixHorizonCapital
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Countable subcritical prefix-growth covers give one exact capital

A countable family of sets `A i` of paths, each with its own growth rate `p i < q`, coefficient
`C i` and starting length `N i` for the number of length-`n` prefixes, has one exact capital at
multiplier `q` with root at most `1` that strongly succeeds on `⋃ i, A i`. This composes the
single-set construction of `PrefixHorizonCapital` with the countable capital mixture of
`CountableCapitalMixture`. The construction is classical; no effectiveness is asserted.
-/

namespace EffectiveDimension.CountablePrefixGrowth

noncomputable section

open Kolmogorov Filter
open scoped ENNReal Topology

/-- Each piece can have its own growth rate, coefficient, and starting length.
No uniform gap below q, no uniform root bound, and no positive-root assumption
are needed. The hypotheses imply 1 < q. -/
theorem countable_prefix_growth_to_exact_capital
    (A : ℕ → Set CantorSeq) (p C : ℕ → ℝ) (N : ℕ → ℕ) (q : ℝ)
    (hp : ∀ i, 1 ≤ p i) (hpq : ∀ i, p i < q) (hC : ∀ i, 0 ≤ C i)
    (hcount : ∀ i n, N i ≤ n →
      (((fun x => cantorPrefix x n) '' A i).ncard : ℝ) ≤ C i * p i ^ n) :
    ∃ D : BitString → ℝ≥0∞,
      D [] ≤ 1 ∧
      (∀ w, D w ≠ ⊤) ∧
      (∀ w, D (w ++ [false]) + D (w ++ [true]) = ENNReal.ofReal q * D w) ∧
      (∀ x ∈ ⋃ i, A i,
        Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) := by
  classical
  have hcomponent : ∀ i, ∃ d : BitString → ℝ≥0∞,
      (∀ w, d w ≠ ⊤) ∧
      (∀ w, d (w ++ [false]) + d (w ++ [true]) = ENNReal.ofReal q * d w) ∧
      (∀ x ∈ A i,
        Tendsto (fun n => (d (cantorPrefix x n)).toReal) atTop atTop) := by
    intro i
    obtain ⟨d, _hroot, hfinite, hchildren, _hdiag, hlim⟩ :=
      PrefixHorizon.prefix_growth_to_exact_capital (A i)
        (p i) ((p i + q) / 2) q (C i) (N i) (hp i)
        (by linarith [hpq i]) (by linarith [hpq i]) (hC i) (hcount i)
    exact ⟨d, hfinite, hchildren, hlim⟩
  choose d hfinite hchildren hlim using hcomponent
  have hroot : ∀ i, d i [] ≠ ⊤ := fun i => hfinite i []
  obtain ⟨hrootBound, hfiniteMix, hchildrenMix, hstrongMix⟩ :=
    ClassicalMixture.countable_exact_capital_mixture
      ENNReal.ofReal_ne_top hroot hchildren
  refine ⟨ClassicalMixture.capital d, hrootBound, hfiniteMix, hchildrenMix, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact hstrongMix i (fun n => cantorPrefix x n) (hlim i x hi)

/-- A covering formulation, with growth witnesses chosen separately per piece.
Its hypotheses are only prefix-image cardinality bounds and a set cover; no
capital or strong-success witness is assumed. -/
theorem prefix_growth_cover_to_exact_capital
    (E : Set CantorSeq) (A : ℕ → Set CantorSeq) (q : ℝ)
    (hcover : E ⊆ ⋃ i, A i)
    (hgrowth : ∀ i, ∃ (p C : ℝ) (N : ℕ),
      1 ≤ p ∧ p < q ∧ 0 ≤ C ∧
      ∀ n, N ≤ n →
        (((fun x => cantorPrefix x n) '' A i).ncard : ℝ) ≤ C * p ^ n) :
    ∃ D : BitString → ℝ≥0∞,
      D [] ≤ 1 ∧
      (∀ w, D w ≠ ⊤) ∧
      (∀ w, D (w ++ [false]) + D (w ++ [true]) = ENNReal.ofReal q * D w) ∧
      (∀ x ∈ E,
        Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) := by
  classical
  choose p C N hp hpq hC hcount using hgrowth
  obtain ⟨D, hroot, hfinite, hchildren, hlim⟩ :=
    countable_prefix_growth_to_exact_capital A p C N q hp hpq hC hcount
  exact ⟨D, hroot, hfinite, hchildren, fun x hx => hlim x (hcover hx)⟩

end

end EffectiveDimension.CountablePrefixGrowth
