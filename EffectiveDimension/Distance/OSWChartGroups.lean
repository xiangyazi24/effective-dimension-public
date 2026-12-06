/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWChartTubes
import EffectiveDimension.Geometry.OSIncidenceCount

/-! # Chart tubes through two points, grouped by ancestor

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, proof of Lemma 2.8 (the concentrated case). The level-`n` chart
tubes `U(τ)` (`Distance/OSWChartTubes`) through two points `y, z` at distance `d` all have slopes in one window of
width `64/d` (in units of `2⁻ⁿ`), so once `2^{n-m} ≥ 64/d` they fall into a bounded number of level-`m`
groups `(chart, ancestor of (slope, intercept))`:

* (F6) `card_oswTube_pair_groups_le`: at most `12` groups, for `y ∈ [0,1)²`, `32·2⁻ⁿ ≤ d ≤ ‖z − y‖`,
  `64/d ≤ 2^{n-m}` and `8 ≤ 2^{n-m}`.

With (F5) `oswTube_ancestor_subset`, every group lies, on `[0,1)²`, in one pin tube of width `12·2⁻ᵐ`
through `y`. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set

open Classical in
/-- (F6) The level-`n` chart tubes through `y ∈ [0,1)²` and `z` with `‖z − y‖ ≥ d ≥ 32·2⁻ⁿ` fall into at most
`12` groups `(chart, level-m ancestor)` once `2^{n-m} ≥ max(64/d, 8)`. -/
theorem card_oswTube_pair_groups_le {m n : ℕ} {y z : PlanePoint} (hy : y ∈ oswUnitSq) {d : ℝ}
    (hd : 32 * FrostmanDyadic.side n ≤ d) (hdist : d ≤ ‖z - y‖)
    (hK : 64 / d ≤ (2 : ℝ) ^ (n - m)) (hK8 : 8 ≤ (2 : ℝ) ^ (n - m)) :
    (((oswTubeIdx n).filter fun τ => y ∈ oswTube n τ ∧ z ∈ oswTube n τ).image
      (fun τ => (τ.1, dyadicAncestor m n τ.2))).card ≤ 12 := by
  classical
  set δ := FrostmanDyadic.side n with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hδN : δ * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have hd0 : 0 < d := by linarith
  have h64 : 64 / d = 2 * (32 / d) := by ring
  set K : ℤ := 2 ^ (n - m) with hKdef
  have hK0 : 0 < K := by positivity
  have hKR : ((K : ℤ) : ℝ) = (2 : ℝ) ^ (n - m) := by rw [hKdef]; push_cast; rfl
  let u : Bool → ℝ := fun c =>
    (oswCh1 c z - oswCh1 c y) / (δ * (oswCh0 c z - oswCh0 c y))
  let w : Bool → ℝ := fun c => oswCh1 c y / δ - u c * oswCh0 c y
  let c₁ : Bool → ℤ := fun c => ⌈u c - 32 / d⌉
  let c₂ : Bool → ℤ := fun c => ⌈w c - 4 - 32 / d⌉
  let Q : Finset (Bool × (ℤ × ℤ)) := (Finset.univ : Finset Bool).biUnion fun c =>
    ((Finset.Icc (c₁ c / K) (c₁ c / K + (1 : ℕ))) ×ˢ (Finset.Icc (c₂ c / K) (c₂ c / K + (2 : ℕ)))).image
      fun A => (c, A)
  have hsub : (((oswTubeIdx n).filter fun τ => y ∈ oswTube n τ ∧ z ∈ oswTube n τ).image
      (fun τ => (τ.1, dyadicAncestor m n τ.2))) ⊆ Q := by
    intro g hg
    obtain ⟨⟨c, a, b⟩, hτ, rfl⟩ := Finset.mem_image.1 hg
    simp only [Finset.mem_filter, oswTubeIdx, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico,
      true_and] at hτ
    obtain ⟨⟨⟨ha1, ha2⟩, _⟩, h₁, h₂⟩ := hτ
    have hα : |(a : ℝ) * δ| ≤ 1 := by
      have h1 : ((-(2 : ℤ) ^ n : ℤ) : ℝ) ≤ a := by exact_mod_cast ha1
      have h2 : (a : ℝ) < ((2 ^ n : ℤ) : ℝ) := by exact_mod_cast ha2
      push_cast at h1 h2
      rw [abs_le]; constructor <;> nlinarith
    have hdist2 : d ^ 2 ≤ (oswCh0 c z - oswCh0 c y) ^ 2 + (oswCh1 c z - oswCh1 c y) ^ 2 := by
      rw [← oswCh0_sub, ← oswCh1_sub, ← oswCh_norm_sq]
      exact pow_le_pow_left₀ hd0.le hdist 2
    have hy1 : |oswCh1 c y - a * δ * oswCh0 c y - b * δ| < 4 * δ := h₁.out
    obtain ⟨_, hwin⟩ := pair_slope_window hδ0 hd hα hy1 h₂.out hdist2
    rw [mul_div_cancel_right₀ _ hδ0.ne'] at hwin
    have hwin' : |(a : ℝ) - u c| < 32 / d := hwin
    obtain ⟨hY0, hY1, -, -⟩ := mem_oswUnitSq_ch hy c
    -- the intercept window
    have hb : |(b : ℝ) - w c| < 4 + 32 / d := by
      have e : (b : ℝ) - w c = -(oswCh1 c y - a * δ * oswCh0 c y - b * δ) / δ +
          ((u c) - a) * oswCh0 c y := by
        simp only [w]; field_simp; ring
      rw [e]
      have t1 : |-(oswCh1 c y - a * δ * oswCh0 c y - b * δ) / δ| < 4 := by
        rw [abs_div, abs_neg, abs_of_pos hδ0, div_lt_iff₀ hδ0]; exact hy1
      have t2 : |(u c - a) * oswCh0 c y| ≤ |(a : ℝ) - u c| := by
        rw [abs_mul, abs_of_nonneg hY0, abs_sub_comm]
        exact mul_le_of_le_one_right (abs_nonneg _) hY1.le
      exact (abs_add_le _ _).trans_lt (by linarith)
    rw [abs_lt] at hwin' hb
    have hca1 : c₁ c ≤ a := Int.ceil_le.2 (by linarith)
    have hca2 : (a : ℝ) < (c₁ c : ℝ) + ((1 : ℕ) : ℤ) * K := by
      have : u c - 32 / d ≤ (c₁ c : ℝ) := Int.le_ceil _
      push_cast; rw [hKR]; linarith
    have hcb1 : c₂ c ≤ b := Int.ceil_le.2 (by linarith)
    have hcb2 : (b : ℝ) < (c₂ c : ℝ) + ((2 : ℕ) : ℤ) * K := by
      have : w c - 4 - 32 / d ≤ (c₂ c : ℝ) := Int.le_ceil _
      push_cast; rw [hKR]; linarith
    have hA := ediv_mem_Icc hK0 hca1 (by exact_mod_cast hca2)
    have hB := ediv_mem_Icc hK0 hcb1 (by exact_mod_cast hcb2)
    simp only [Q, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
    refine ⟨c, (a / K, b / K), ⟨hA, hB⟩, ?_⟩
    simp only [os_dyadicAncestor_eq, hKdef]
  calc _ ≤ Q.card := Finset.card_le_card hsub
    _ ≤ ∑ c : Bool, ((Finset.Icc (c₁ c / K) (c₁ c / K + (1 : ℕ))) ×ˢ
          (Finset.Icc (c₂ c / K) (c₂ c / K + (2 : ℕ)))).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => Finset.card_image_le)
    _ = 12 := by
        simp only [Finset.card_product, Int.card_Icc, Fintype.univ_bool]
        simp only [add_assoc, add_sub_cancel_left]
        norm_num
end Kolmogorov.PointToSet
