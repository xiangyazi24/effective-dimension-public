/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm17

/-!
# Orponen–Shmerkin, Lemma 3.14: the stated expansion exponent

The strong ABC theorem rules out the small-sum hypothesis for nonempty
`A` at a sufficiently small exponent. This establishes the printed
implication even when the exponent in the original proof is capped.
-/

namespace Kolmogorov.PointToSet

open Set
open scoped Pointwise

/-- **Orponen–Shmerkin, Lemma 3.14 (printed exponent).**
For sufficiently small positive `χ, δ` depending only on `α, β, γ`,
the small-sum hypotheses imply the full printed lower bound
`δ^{-(β+γ−α)/4}|A|`, which is at least `δ^{-χ}|A|`.
The result permits arbitrary real meshes, unrestricted finite lattice
sets `A`, supports of `B, C` in `[-2,2]`, relative rather than absolute
nonconcentration for `C`, and non-strict small-sum inequalities.
On dyadic meshes `deltaCount` is the paper's half-open dyadic cell count.
For nonempty `A` the small-sum hypothesis contradicts Theorem 1.7. -/
theorem os_lemma_314_printed {α β γ : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) (hγ : α - β < γ) (hγ1 : γ ≤ 1) :
    ∃ χ₀ > (0 : ℝ), χ₀ ≤ 1 / 2 ∧ χ₀ ≤ (β + γ - α) / 4 ∧
      ∃ δ₀ > (0 : ℝ), δ₀ ≤ 1 / 2 ∧
        ∀ {χ δ : ℝ}, 0 < χ → χ ≤ χ₀ → 0 < δ → δ ≤ δ₀ → ∀ {A B C : Finset ℤ},
          (A.card : ℝ) ≤ δ ^ (-α) →
          IsDeltaSetZ δ β (δ ^ (-χ)) B → IsDeltaSetZ δ γ (δ ^ (-χ)) C →
          (∀ k ∈ B, |(k : ℝ) * δ| ≤ 2) → (∀ k ∈ C, |(k : ℝ) * δ| ≤ 2) →
          (∀ c ∈ C, (deltaCount δ (scZ δ A + ((c : ℝ) * δ) • scZ δ B) : ℝ) ≤
            δ ^ (-χ) * A.card) →
          ∃ E ⊆ B ×ˢ B, (E.card : ℝ) ≤ δ ^ χ * B.card ^ 2 ∧
            ∀ b ∈ B ×ˢ B, b ∉ E → ∀ A' ⊆ A, ∀ C' ⊆ C,
              δ ^ χ * (A.card * C.card) ≤ A'.card * C'.card →
              δ ^ (-(β + γ - α) / 4) * A.card ≤
                deltaCount δ (scZ δ A' + ((b.1 : ℝ) * δ - b.2 * δ) • scZ δ C') ∧
              δ ^ (-χ) * A.card ≤ δ ^ (-(β + γ - α) / 4) * A.card := by
  obtain ⟨τ, hτ, d, hd, hABC⟩ := os_thm_17 hβ hβα hα1 hγ hγ1
  let g : ℝ := (β + γ - α) / 4
  have hg : 0 < g := by dsimp [g]; linarith
  let χ₀ := min (τ / 2) (min (1 / 2) g)
  have hχ₀ : 0 < χ₀ := lt_min (by linarith) (lt_min (by norm_num) hg)
  have hχ₀half : χ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hχ₀g : χ₀ ≤ g := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨χ₀, hχ₀, hχ₀half, hχ₀g, min d (1 / 2), lt_min hd (by norm_num),
    min_le_right _ _, ?_⟩
  intro χ δ _ hχ₀' hδ hδ₀ A B C hA hB hC hBb hCb hsmall
  classical
  have hδlt : δ < 1 := (hδ₀.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hχτ : χ < τ :=
    (hχ₀'.trans (min_le_left _ _)).trans_lt (by linarith)
  by_cases hAz : A.card = 0
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · intro b _ _ A' _ C' _ _
      simp only [hAz, Nat.cast_zero, mul_zero, le_refl, and_true]
      positivity
  have hApos : (0 : ℝ) < A.card := by
    exact_mod_cast Nat.pos_of_ne_zero hAz
  have hpow : δ ^ (-χ) ≤ δ ^ (-τ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδlt.le (by linarith)
  obtain ⟨c, hc, hcG⟩ := hABC hδ (hδ₀.trans (min_le_left _ _)) hA
    (hB.mono_const hδ hpow) (hC.mono_const hδ hpow) hBb hCb
  have hτone : δ ^ τ ≤ 1 := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_ge hδ hδlt.le hτ.le)
  have hdense : δ ^ τ * (A.card * B.card : ℝ) ≤ (A ×ˢ B).card := by
    rw [Finset.card_product, Nat.cast_mul]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hτone (show 0 ≤ (A.card * B.card : ℝ) by positivity))
  have hproj : abcProj δ c (A ×ˢ B) ⊆ scZ δ A + ((c : ℝ) * δ) • scZ δ B := by
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    exact Set.add_mem_add (show (p.1 : ℝ) * δ ∈ scZ δ A from ⟨p.1, ha, rfl⟩)
      (show ((c : ℝ) * δ) * ((p.2 : ℝ) * δ) ∈ ((c : ℝ) * δ) • scZ δ B from
        Set.smul_mem_smul_set ⟨p.2, hb, rfl⟩)
  have hcount := deltaCount_mono hδ hproj
    ((isBounded_scZ δ A).add ((isBounded_scZ δ B).smul₀ _))
  have hlarge : δ ^ (-τ) * A.card ≤ δ ^ (-χ) * A.card :=
    (hcG _ le_rfl hdense).trans ((by exact_mod_cast hcount :
      (deltaCount δ (abcProj δ c (A ×ˢ B)) : ℝ) ≤
        deltaCount δ (scZ δ A + ((c : ℝ) * δ) • scZ δ B)).trans (hsmall c hc))
  have hstrict : δ ^ (-χ) < δ ^ (-τ) :=
    Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by linarith)
  exact False.elim ((not_lt_of_ge hlarge) (mul_lt_mul_of_pos_right hstrict hApos))

end Kolmogorov.PointToSet
