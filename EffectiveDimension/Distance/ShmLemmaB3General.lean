/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmB1PlateFamilies
import EffectiveDimension.Distance.ShmPlateGeometry

/-! # Shmerkin, Lemma B.3 in general dimension

Shmerkin, arXiv:2003.01636v2, Appendix B, Lemma B.3, in `ℝ^d` with `k`-plates, `1 ≤ k ≤ d - 1`.

Let `ν` be a probability measure on the closed unit ball with `ν(W) ≤ C_ν δ^κ` for all `(k-1)`-plates `W`
of width `δ`, and `η > 0`. Then at most `2 δ^{-η}` `k`-plates `T_j` cover, in the sense of containment,
every `k`-plate of width `δ` and mass at least `δ^η`, and the width of `T_j` is
`3δ + 16 D C_ν δ^{κ-2η} ≤ (3 + 16 D C_ν) δ^{κ-2η}` when `κ - 2η ≤ 1`, with `D` depending only on `d`.
This is the corrected width (the printed width `δ^{κ-2η}` carries no constant and fails, see
`shm_lemma_B3_printed_counterexample`).

The proof is the printed one in two steps: a maximal family of heavy plates with pairwise overlaps at
most `a²/4` has at most `2/a` members (`shm_maximal_heavy_family`); a heavy plate overlaps a member in
mass `> a²/4`, so by the covering estimate for plates with separated directions
(`exists_shmPlate_cover_constant`) the direction gap is at most `t = 4 D M / a²`, and nearly parallel
intersecting plates lie in a common enlarged plate (`shmPlate_transfer`). -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- **Shmerkin, Lemma B.3, general dimension, mass form.** -/
theorem shm_lemma_B3_general (d : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k : ℕ, 0 < k → ∀ ν : Measure (ShmPoint d), IsProbabilityMeasure ν →
      ν (closedBall (0 : ShmPoint d) 1)ᶜ = 0 →
      ∀ {M δ a : ℝ}, 0 < M → 0 < δ → δ ≤ 1 → 0 < a → a ≤ 1 →
      (∀ (p : ShmPoint d) (K : Submodule ℝ (ShmPoint d)), Module.finrank ℝ K = k - 1 →
        ν (shmPlate p K δ) ≤ ENNReal.ofReal M) →
      ∃ F : Finset (ShmPoint d × Submodule ℝ (ShmPoint d)),
        (F.card : ℝ) * a ≤ 2 ∧ (∀ τ ∈ F, Module.finrank ℝ τ.2 = k) ∧
        ∀ (q : ShmPoint d) (V : Submodule ℝ (ShmPoint d)), Module.finrank ℝ V = k →
          ENNReal.ofReal a ≤ ν (shmPlate q V δ) →
          ∃ τ ∈ F, shmPlate q V δ ⊆ shmPlate τ.1 τ.2 (3 * δ + 16 * D * M / a ^ 2) := by
  obtain ⟨D, hD1, hinter, -⟩ := exists_shmPlate_cover_constant d
  refine ⟨D, hD1, ?_⟩
  intro k hk ν hν hsupp M δ a hM hδ hδ1 ha ha1 hbound
  have := hν
  obtain ⟨F, hcard, hFheavy, hmax⟩ := shm_maximal_heavy_family (ν := ν)
    (I := ShmPoint d × Submodule ℝ (ShmPoint d)) (fun τ => shmPlate τ.1 τ.2 δ)
    (fun τ => measurableSet_shmPlate _ _ _) (fun τ => Module.finrank ℝ τ.2 = k) ha ha1
  refine ⟨F, hcard, fun τ hτ => (hFheavy τ hτ).1, ?_⟩
  intro q V hV hheavy
  obtain ⟨τ, hτ, hbig⟩ := hmax (q, V) hV hheavy
  refine ⟨τ, hτ, ?_⟩
  have hbound' : ∀ (p : ShmPoint d) (K : Submodule ℝ (ShmPoint d)),
      Module.finrank ℝ K = k - 1 → ν (shmPlaneTube p K δ) ≤ ENNReal.ofReal M := by
    intro p K hK
    have hsub : shmPlaneTube p K δ ⊆ shmPlate p K δ ∪ (closedBall (0 : ShmPoint d) 1)ᶜ := by
      intro z hz
      by_cases hzb : z ∈ closedBall (0 : ShmPoint d) 1
      · exact Or.inl ⟨hz, hzb⟩
      · exact Or.inr hzb
    calc ν (shmPlaneTube p K δ) ≤ ν (shmPlate p K δ ∪ (closedBall (0 : ShmPoint d) 1)ᶜ) :=
          measure_mono hsub
      _ ≤ ν (shmPlate p K δ) + ν (closedBall (0 : ShmPoint d) 1)ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal M := by
          rw [hsupp, add_zero]
          exact hbound p K hK
  have hD0 : 0 < D := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 4 * D * M / a ^ 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have hgap : shmGapLE V τ.2 t := by
    by_cases ht1 : 1 ≤ t
    · intro v _ hv
      exact ⟨0, τ.2.zero_mem, by simpa using hv.trans ht1⟩
    · have ht1' : t < 1 := not_le.mp ht1
      by_contra hng
      have hle := hinter k ν M δ t hk hM.le hδ ht0 ht1'.le hbound' q τ.1 V τ.2 hV hng
      have e : D / t * M = a ^ 2 / 4 := by
        rw [ht]
        field_simp
      rw [e] at hle
      exact absurd hbig (not_lt.2 hle)
  have hne : (shmPlate q V δ ∩ shmPlate τ.1 τ.2 δ).Nonempty :=
    nonempty_of_measure_ne_zero (μ := ν) (lt_of_le_of_lt bot_le hbig).ne'
  have htr := shmPlate_transfer hδ hδ1 ht0.le hgap hne
  have e : 3 * δ + 4 * t = 3 * δ + 16 * D * M / a ^ 2 := by
    rw [ht]
    ring
  rw [e] at htr
  exact htr

/-- **Shmerkin, Lemma B.3, general dimension.** For `a = δ^η` the plates have width
`(3 + 16 D C_ν) δ^{κ-2η}` (for `κ - 2η ≤ 1`), `D = D(d)`, and there are at most `2 δ^{-η}` of them. -/
theorem shm_lemma_B3_general_exponent (d : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k : ℕ, 0 < k → ∀ ν : Measure (ShmPoint d), IsProbabilityMeasure ν →
      ν (closedBall (0 : ShmPoint d) 1)ᶜ = 0 →
      ∀ {κ η Cν δ : ℝ}, 0 < Cν → 0 < η → κ - 2 * η ≤ 1 → 0 < δ → δ ≤ 1 →
      (∀ (p : ShmPoint d) (K : Submodule ℝ (ShmPoint d)), Module.finrank ℝ K = k - 1 →
        ν (shmPlate p K δ) ≤ ENNReal.ofReal (Cν * δ ^ κ)) →
      ∃ F : Finset (ShmPoint d × Submodule ℝ (ShmPoint d)),
        (F.card : ℝ) * δ ^ η ≤ 2 ∧ (∀ τ ∈ F, Module.finrank ℝ τ.2 = k) ∧
        ∀ (q : ShmPoint d) (V : Submodule ℝ (ShmPoint d)), Module.finrank ℝ V = k →
          ENNReal.ofReal (δ ^ η) ≤ ν (shmPlate q V δ) →
          ∃ τ ∈ F, shmPlate q V δ ⊆
            shmPlate τ.1 τ.2 ((3 + 16 * D * Cν) * δ ^ (κ - 2 * η)) := by
  obtain ⟨D, hD1, hmain⟩ := shm_lemma_B3_general d
  refine ⟨D, hD1, ?_⟩
  intro k hk ν hν hsupp κ η Cν δ hCν hη hκ hδ hδ1 hbound
  have ha : 0 < δ ^ η := Real.rpow_pos_of_pos hδ η
  have ha1 : δ ^ η ≤ 1 := Real.rpow_le_one hδ.le hδ1 hη.le
  have hM : 0 < Cν * δ ^ κ := mul_pos hCν (Real.rpow_pos_of_pos hδ κ)
  obtain ⟨F, hcard, hdim, hcov⟩ := hmain k hk ν hν hsupp hM hδ hδ1 ha ha1 hbound
  refine ⟨F, hcard, hdim, fun q V hV hheavy => ?_⟩
  obtain ⟨τ, hτ, hsub⟩ := hcov q V hV hheavy
  refine ⟨τ, hτ, hsub.trans (shmPlate_mono _ _ ?_)⟩
  have hexp : δ ^ κ / (δ ^ η) ^ 2 = δ ^ (κ - 2 * η) := by
    rw [Real.rpow_sub hδ, show 2 * η = η * 2 by ring, Real.rpow_mul hδ.le, Real.rpow_two]
  have h3 : δ ≤ δ ^ (κ - 2 * η) := by
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ (κ - 2 * η) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hκ
  have e : 16 * D * (Cν * δ ^ κ) / (δ ^ η) ^ 2 = 16 * D * Cν * δ ^ (κ - 2 * η) := by
    rw [← hexp]
    ring
  rw [e]
  linarith

end Kolmogorov.PointToSet
