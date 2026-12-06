/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable mixtures of exact binary capitals

For a family `d k` of nonnegative capitals on binary words with finite roots, the mixture
`capital d = ∑' k, weight d k * d k` with weights `2⁻¹ ^ (k + 1) / (1 + d k [])` has root at most
`1`, is finite everywhere, satisfies the same exact child equation as the components when they
share one finite multiplier `q`, and strongly diverges along every path on which some component
does. The statements are about plain functions on `List Bool`, with no gale predicate and no
computability hypotheses.
-/

@[expose] public section

namespace EffectiveDimension.ClassicalMixture

open Filter
open scoped ENNReal Topology

noncomputable def weight (d : ℕ → List Bool → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (k + 1) / (1 + d k [])

noncomputable def capital (d : ℕ → List Bool → ℝ≥0∞) (w : List Bool) : ℝ≥0∞ :=
  ∑' k, weight d k * d k w

theorem weight_pos {d : ℕ → List Bool → ℝ≥0∞} (hroot : ∀ k, d k [] ≠ ⊤)
    (k : ℕ) : 0 < weight d k := by
  apply ENNReal.div_pos
  · simp
  · exact ENNReal.add_ne_top.mpr ⟨by simp, hroot k⟩

theorem weight_ne_top (d : ℕ → List Bool → ℝ≥0∞) (k : ℕ) : weight d k ≠ ⊤ := by
  apply ENNReal.div_ne_top
  · simp
  · simp

theorem weight_mul_root_le {d : ℕ → List Bool → ℝ≥0∞}
    (hroot : ∀ k, d k [] ≠ ⊤) (k : ℕ) :
    weight d k * d k [] ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
  unfold weight
  calc
    _ ≤ ((2⁻¹ : ℝ≥0∞) ^ (k + 1) / (1 + d k [])) * (1 + d k []) :=
      mul_le_mul_right le_add_self _
    _ = _ := ENNReal.div_mul_cancel (by simp)
      (ENNReal.add_ne_top.mpr ⟨by simp, hroot k⟩)

theorem capital_root_le_one {d : ℕ → List Bool → ℝ≥0∞}
    (hroot : ∀ k, d k [] ≠ ⊤) : capital d [] ≤ 1 := by
  unfold capital
  calc
    _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
      ENNReal.tsum_le_tsum (weight_mul_root_le hroot)
    _ = 1 := by
      rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem capital_children {q : ℝ≥0∞} {d : ℕ → List Bool → ℝ≥0∞}
    (hchildren : ∀ k w, d k (w ++ [false]) + d k (w ++ [true]) = q * d k w)
    (w : List Bool) : capital d (w ++ [false]) + capital d (w ++ [true]) = q * capital d w := by
  unfold capital
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← mul_add, hchildren]
  ac_rfl

/-- Finite root and finite multiplier force finite capital at every word. -/
theorem ne_top_of_root_children {q : ℝ≥0∞} {D : List Bool → ℝ≥0∞}
    (hq : q ≠ ⊤) (hroot : D [] ≠ ⊤)
    (hchildren : ∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w)
    (w : List Bool) : D w ≠ ⊤ := by
  induction w using List.reverseRecOn with
  | nil => exact hroot
  | append_singleton w b ih =>
    have hchild : D (w ++ [b]) ≤ q * D w := by
      cases b
      · exact le_trans le_self_add (hchildren w).le
      · exact le_trans le_add_self (hchildren w).le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hq ih) hchild

theorem capital_ne_top {q : ℝ≥0∞} {d : ℕ → List Bool → ℝ≥0∞}
    (hq : q ≠ ⊤) (hroot : ∀ k, d k [] ≠ ⊤)
    (hchildren : ∀ k w, d k (w ++ [false]) + d k (w ++ [true]) = q * d k w)
    (w : List Bool) : capital d w ≠ ⊤ :=
  ne_top_of_root_children hq
    (ne_top_of_le_ne_top (by simp) (capital_root_le_one hroot))
    (capital_children hchildren) w

theorem dominates (d : ℕ → List Bool → ℝ≥0∞) (k : ℕ) (w : List Bool) :
    weight d k * d k w ≤ capital d w :=
  ENNReal.le_tsum (f := fun k => weight d k * d k w) k

/-- Positive multiplicative domination preserves convergence along every prefix. -/
theorem strongLimit_of_mul_le {D d : List Bool → ℝ≥0∞} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hD : ∀ w, D w ≠ ⊤)
    (hdom : ∀ w, c * d w ≤ D w) (p : ℕ → List Bool)
    (hlim : Tendsto (fun n => (d (p n)).toReal) atTop atTop) :
    Tendsto (fun n => (D (p n)).toReal) atTop atTop := by
  apply tendsto_atTop_mono _ (hlim.const_mul_atTop (ENNReal.toReal_pos hc0 hctop))
  intro n
  simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono (hD (p n)) (hdom (p n))

theorem capital_strongLimit {q : ℝ≥0∞} {d : ℕ → List Bool → ℝ≥0∞}
    (hq : q ≠ ⊤) (hroot : ∀ k, d k [] ≠ ⊤)
    (hchildren : ∀ k w, d k (w ++ [false]) + d k (w ++ [true]) = q * d k w)
    (k : ℕ) (p : ℕ → List Bool)
    (hlim : Tendsto (fun n => (d k (p n)).toReal) atTop atTop) :
    Tendsto (fun n => (capital d (p n)).toReal) atTop atTop :=
  strongLimit_of_mul_le (weight_pos hroot k).ne' (weight_ne_top d k)
    (capital_ne_top hq hroot hchildren) (dominates d k) p hlim

/-- A countable family of actual finite-root exact binary capital processes has
one finite-root exact mixture that preserves every component's strong limits. -/
theorem countable_exact_capital_mixture {q : ℝ≥0∞} {d : ℕ → List Bool → ℝ≥0∞}
    (hq : q ≠ ⊤) (hroot : ∀ k, d k [] ≠ ⊤)
    (hchildren : ∀ k w, d k (w ++ [false]) + d k (w ++ [true]) = q * d k w) :
    capital d [] ≤ 1 ∧ (∀ w, capital d w ≠ ⊤) ∧
    (∀ w, capital d (w ++ [false]) + capital d (w ++ [true]) = q * capital d w) ∧
    (∀ k (p : ℕ → List Bool),
      Tendsto (fun n => (d k (p n)).toReal) atTop atTop →
      Tendsto (fun n => (capital d (p n)).toReal) atTop atTop) :=
  ⟨capital_root_le_one hroot, capital_ne_top hq hroot hchildren,
    capital_children hchildren, capital_strongLimit hq hroot hchildren⟩

/-- One mixture strongly diverges on the union of countably many covered
trajectory sets. Empty members and zero-root components require no exception. -/
theorem capital_strongLimit_iUnion {q : ℝ≥0∞} {d : ℕ → List Bool → ℝ≥0∞}
    (hq : q ≠ ⊤) (hroot : ∀ k, d k [] ≠ ⊤)
    (hchildren : ∀ k w, d k (w ++ [false]) + d k (w ++ [true]) = q * d k w)
    (X : ℕ → Set (ℕ → List Bool))
    (hX : ∀ k p, p ∈ X k → Tendsto (fun n => (d k (p n)).toReal) atTop atTop) :
    ∀ p ∈ ⋃ k, X k, Tendsto (fun n => (capital d (p n)).toReal) atTop atTop := by
  intro p hp
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
  exact capital_strongLimit hq hroot hchildren k p (hX k p hk)

@[simp] theorem capital_zero (w : List Bool) : capital (fun _ _ => 0) w = 0 := by
  simp [capital]

end EffectiveDimension.ClassicalMixture
