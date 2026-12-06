/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWAxisPairBound

/-! # Riesz bound for the close-axis pair sum at distinct pins -/

namespace Kolmogorov.PointToSet

open Classical
open scoped ENNReal BigOperators

private theorem axisRadius_power (K ρ d a σ : ℝ)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hd : 0 < d) :
    (K*(ρ/d))^a * ρ^σ = K^a * (ρ^(σ+a)*d^(-a)) := by
  rw [Real.mul_rpow hK (div_nonneg hρ.le hd.le),
    Real.div_rpow hρ.le hd.le, Real.rpow_neg hd.le,
    Real.rpow_add hρ, div_eq_mul_inv]
  ring

/-- For distinct pins (witnessed by (d>0)), the weighted pair sum is
bounded by a directional Frostman constant times the Riesz envelope.
The first slope bound is only needed for radii at least the mesh.
Taking (d) to be the maximum coordinate separation gives the exact
sup-distance power. No pin integration or diagonal estimate is used. -/
theorem weightedCloseAxisPairSum_le_riesz {ι κ : Type*}
    (I : Finset ι) (J : Finset κ)
    (s : ι → ℝ) (t : κ → ℝ) (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞)
    {u₁ v₁ u₂ v₂ M L D ρ d mesh a σ : ℝ} {A B : ℝ≥0∞}
    (hρ : 0 < ρ) (hd : 0 < d) (hdD : d ≤ D) (hmesh : mesh ≤ ρ)
    (hL₀ : 0 ≤ L) (hu₂ : |u₂| ≤ M) (ha : 0 ≤ a)
    (hL : ∀ i ∈ I, |s i| ≤ L)
    (hsep : d ≤ max |u₁-u₂| |v₁-v₂|)
    (htotal : ∑ i ∈ I, w i ≤ A)
    (hfirst : ∀ c r : ℝ, mesh ≤ r →
      ∑ i ∈ I.filter (fun i => |s i-c| ≤ r), w i ≤ A * ENNReal.ofReal (r^a))
    (hsecond : ∀ c : ℝ,
      ∑ j ∈ J.filter (fun j => |t j-c| ≤ ρ), z j ≤ B * ENNReal.ofReal (ρ^σ)) :
    let K := max D (2*(L+1)*(M+1))
    (∑ i ∈ I, ∑ j ∈ J.filter (fun j => axisPairClose u₁ v₁ u₂ v₂ ρ (s i) (t j)),
      w i * z j) ≤ (A*B*ENNReal.ofReal (K^a)) *
        ENNReal.ofReal (ρ^(σ+a)*d^(-a)) := by
  let K := max D (2*(L+1)*(M+1))
  let r := K*(ρ/d)
  let c := -(v₁-v₂)/(u₁-u₂)
  let A' := A * ENNReal.ofReal (r^a)
  let B' := B * ENNReal.ofReal (ρ^σ)
  have hM : 0 ≤ M := (abs_nonneg _).trans hu₂
  have hdK : d ≤ K := hdD.trans (le_max_left _ _)
  have hK : 0 ≤ K := hd.le.trans hdK
  have hmesh' : mesh ≤ r := by
    apply hmesh.trans
    dsimp [r]
    rw [← mul_div_assoc, le_div_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hdK) hρ.le]
  have hwin : 2*(L+1)*(M+1)*ρ/d ≤ r := by
    dsimp [r]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hρ.le hd.le)
  have hfar : ∑ i ∈ I.filter (fun i => |s i-c| ≤ 2*(L+1)*(M+1)*ρ/d), w i ≤ A' := by
    refine (Finset.sum_le_sum_of_subset ?_).trans (hfirst c r hmesh')
    intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans hwin⟩
  have hnear (hg : d ≤ 2*(M+1)*ρ) : A ≤ A' := by
    have hκ : 2*(M+1) ≤ K := by
      apply le_trans _ (le_max_right _ _)
      nlinarith [mul_nonneg hL₀ (show 0 ≤ M+1 by positivity)]
    have hr : 1 ≤ r := by
      dsimp [r]
      rw [← mul_div_assoc, le_div_iff₀ hd, one_mul]
      exact hg.trans (mul_le_mul_of_nonneg_right hκ hρ.le)
    calc
      A = A*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_rfl (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hr ha))
  calc
    _ ≤ (if d ≤ 2*(M+1)*ρ then A else A') * B' :=
      weightedCloseAxisPairSum_le I J s t w z hρ.le hd hu₂ hL hsep htotal hfar hsecond
    _ ≤ A' * B' := by
      apply mul_le_mul' _ le_rfl
      split
      · exact hnear ‹_›
      · exact le_rfl
    _ = (A*B) * (ENNReal.ofReal (r^a) * ENNReal.ofReal (ρ^σ)) := by
      change (A * ENNReal.ofReal (r^a)) * (B * ENNReal.ofReal (ρ^σ)) = _
      ac_rfl
    _ = _ := by
      have hr0 : 0 ≤ r := mul_nonneg hK (div_nonneg hρ.le hd.le)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0 _)]
      change _ = (A*B*ENNReal.ofReal (K^a)) * ENNReal.ofReal (ρ^(σ+a)*d^(-a))
      rw [show r^a * ρ^σ = _ from axisRadius_power K ρ d a σ hK hρ hd,
        ENNReal.ofReal_mul (Real.rpow_nonneg hK _), mul_assoc]
      ac_rfl

/-- Taking the exact product-metric distance gives the Riesz bound in
metric notation on the ordinary coordinate pair. -/
theorem weightedCloseAxisPairSum_le_dist_riesz {ι κ : Type*}
    (I : Finset ι) (J : Finset κ)
    (s : ι → ℝ) (t : κ → ℝ) (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞)
    {x y : ℝ × ℝ} {M L D ρ mesh a σ : ℝ} {A B : ℝ≥0∞}
    (hρ : 0 < ρ) (hxy : x ≠ y) (hdD : dist x y ≤ D) (hmesh : mesh ≤ ρ)
    (hL₀ : 0 ≤ L) (hu₂ : |y.1| ≤ M) (ha : 0 ≤ a)
    (hL : ∀ i ∈ I, |s i| ≤ L)
    (htotal : ∑ i ∈ I, w i ≤ A)
    (hfirst : ∀ c r : ℝ, mesh ≤ r →
      ∑ i ∈ I.filter (fun i => |s i-c| ≤ r), w i ≤ A * ENNReal.ofReal (r^a))
    (hsecond : ∀ c : ℝ,
      ∑ j ∈ J.filter (fun j => |t j-c| ≤ ρ), z j ≤ B * ENNReal.ofReal (ρ^σ)) :
    let K := max D (2*(L+1)*(M+1))
    (∑ i ∈ I, ∑ j ∈ J.filter (fun j => axisPairClose x.1 x.2 y.1 y.2 ρ (s i) (t j)),
      w i * z j) ≤ (A*B*ENNReal.ofReal (K^a)) *
        ENNReal.ofReal (ρ^(σ+a)*(dist x y)^(-a)) := by
  have hsep : dist x y ≤ max |x.1-y.1| |x.2-y.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact weightedCloseAxisPairSum_le_riesz I J s t w z hρ (dist_pos.mpr hxy) hdD
    hmesh hL₀ hu₂ ha hL hsep htotal hfirst hsecond

end Kolmogorov.PointToSet
