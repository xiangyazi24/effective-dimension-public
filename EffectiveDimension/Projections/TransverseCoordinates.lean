/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Two transverse coordinates for a spherical normal

Lutz–Stull, *Projection Theorems Using Effective Dimension*, expanded
Lemma 3.3 and Appendix A.1. The pair chosen for the recovery of a
normal has a transverse determinant with a positive margin depending
only on the direction and the ambient dimension, not the displacement.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators

private theorem transverse_abs_sub_ge_left {a b : ℝ} (h : a * b < 0) :
    |a| ≤ |a - b| := by
  rcases mul_neg_iff.mp h with h₁ | h₂
  · rw [abs_of_pos h₁.1, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    linarith [h₁.2]
  · rw [abs_of_neg h₂.1, abs_of_nonpos (by linarith : a - b ≤ 0)]
    linarith [h₂.2]

private theorem exists_opposite_coordinate {n : ℕ} (e v : Fin n → ℝ)
    (horth : ∑ k, v k * e k = 0) (i : Fin n) (hi : v i * e i ≠ 0) :
    ∃ j : Fin n, (v i * e i) * (v j * e j) < 0 := by
  by_contra! h
  have hn : ∀ k : Fin n, 0 ≤ (v i * e i) * (v k * e k) := h
  have hp : 0 < (v i * e i) * (v i * e i) := by
    nlinarith only [sq_pos_of_ne_zero hi]
  have hsum : 0 < ∑ k, (v i * e i) * (v k * e k) :=
    (Finset.sum_pos_iff_of_nonneg (fun k _ => hn k)).2 ⟨i, Finset.mem_univ _, hp⟩
  rw [← Finset.mul_sum, horth, mul_zero] at hsum
  exact (lt_irrefl 0) hsum

/-- A unit displacement perpendicular to a direction with nonzero coordinates
admits an oppositely signed coordinate pair. Its determinant is bounded below
uniformly over the displacement. Lutz–Stull, expanded Appendix A.1. -/
theorem transverseCoordinates_margin {n : ℕ} (hn : 0 < n)
    (e : Fin n → ℝ) (he : ∀ k, e k ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ (∀ k, m ≤ |e k|) ∧
      ∀ v : Fin n → ℝ, (∑ k, (v k)^2) = 1 →
        (∑ k, v k * e k) = 0 →
        ∃ i j : Fin n, i ≠ j ∧ (∀ k, |v k| ≤ |v i|) ∧
          (v i * e i) * (v j * e j) < 0 ∧
          1 / Real.sqrt (n : ℝ) ≤ |v i| ∧
          m / Real.sqrt (n : ℝ) ≤ |v i * e j - v j * e i| := by
  let k₀ : Fin n := ⟨0, hn⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ _⟩
  obtain ⟨kmin, _, hm⟩ := Finset.exists_min_image Finset.univ (fun k => |e k|) hne
  refine ⟨|e kmin|, abs_pos.mpr (he kmin), fun k => hm k (Finset.mem_univ k), ?_⟩
  intro v hunit horth
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|) hne
  have hmax (k : Fin n) : |v k| ≤ |v i| := hi k (Finset.mem_univ k)
  have hsum : (1 : ℝ) ≤ (n : ℝ) * |v i|^2 := by
    rw [← hunit]
    calc
      (∑ k, (v k)^2) ≤ ∑ _ : Fin n, |v i|^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sq_abs (v k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmax k) 2
      _ = (n : ℝ) * |v i|^2 := by simp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hroot_sq := Real.sq_sqrt hnR.le
  have hprod : 1 ≤ |v i| * Real.sqrt (n : ℝ) := by
    by_contra! h
    have hprod0 : 0 ≤ |v i| * Real.sqrt (n : ℝ) :=
      mul_nonneg (abs_nonneg _) hroot.le
    have hsq : (|v i| * Real.sqrt (n : ℝ))^2 < 1 :=
      (sq_lt_sq₀ hprod0 zero_le_one).2 h |>.trans_le (by norm_num)
    rw [mul_pow, hroot_sq, mul_comm] at hsq
    exact (not_lt_of_ge hsum) hsq
  have hisize : 1 / Real.sqrt (n : ℝ) ≤ |v i| :=
    (div_le_iff₀ hroot).2 hprod
  have hiv : v i ≠ 0 := abs_pos.mp ((by positivity : 0 < 1 / Real.sqrt (n : ℝ)).trans_le hisize)
  obtain ⟨j, hj⟩ := exists_opposite_coordinate e v horth i (mul_ne_zero hiv (he i))
  have hij : i ≠ j := by
    rintro rfl
    nlinarith only [sq_nonneg (v i * e i), hj]
  have hcross : (v i * e j) * (v j * e i) < 0 := by
    calc
      (v i * e j) * (v j * e i) = (v i * e i) * (v j * e j) := by ring
      _ < 0 := hj
  refine ⟨i, j, hij, hmax, hj, hisize, ?_⟩
  calc
    |e kmin| / Real.sqrt (n : ℝ) =
        (1 / Real.sqrt (n : ℝ)) * |e kmin| := by ring
    _ ≤ |v i| * |e j| :=
      mul_le_mul hisize (hm j (Finset.mem_univ j)) (abs_nonneg _) (abs_nonneg _)
    _ = |v i * e j| := (abs_mul _ _).symm
    _ ≤ |v i * e j - v j * e i| := transverse_abs_sub_ge_left hcross

/-- General transverse margin, with no hypothesis on the coordinates of the
direction: if `i` maximizes `|v i|`, then
`∑ⱼ (v i * e j - v j * e i)^2 = (v i)^2 + (e i)^2 ≥ 1/n`, so some `j`
has determinant at least `1/n`. The margin depends only on `n`. -/
theorem transverseCoordinates_margin_general {n : ℕ} (hn : 0 < n)
    (e v : Fin n → ℝ) (heu : ∑ k, (e k)^2 = 1) (hunit : ∑ k, (v k)^2 = 1)
    (horth : ∑ k, v k * e k = 0) :
    ∃ i j : Fin n, i ≠ j ∧ 1 / Real.sqrt (n : ℝ) ≤ |v i| ∧
      1 / (n : ℝ) ≤ |v i * e j - v j * e i| := by
  let k₀ : Fin n := ⟨0, hn⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|) hne
  have hmax (k : Fin n) : |v k| ≤ |v i| := hi k (Finset.mem_univ k)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsum : (1 : ℝ) ≤ (n : ℝ) * (v i)^2 := by
    rw [← hunit]
    calc
      (∑ k, (v k)^2) ≤ ∑ _ : Fin n, (v i)^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sq_abs (v k), ← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmax k) 2
      _ = (n : ℝ) * (v i)^2 := by simp
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hroot_sq := Real.sq_sqrt hnR.le
  have hisize : 1 / Real.sqrt (n : ℝ) ≤ |v i| := by
    rw [div_le_iff₀ hroot]
    by_contra! h
    have h0 : 0 ≤ |v i| * Real.sqrt (n : ℝ) := mul_nonneg (abs_nonneg _) hroot.le
    have hsq : (|v i| * Real.sqrt (n : ℝ))^2 < 1 :=
      (sq_lt_sq₀ h0 zero_le_one).2 h |>.trans_le (by norm_num)
    rw [mul_pow, hroot_sq, sq_abs, mul_comm] at hsq
    linarith
  have hident : (∑ j, (v i * e j - v j * e i)^2) = (v i)^2 + (e i)^2 := by
    have h1 : (∑ j, (v i * e j - v j * e i)^2) =
        (v i)^2 * (∑ j, (e j)^2) - 2 * (v i * e i) * (∑ j, v j * e j) +
          (e i)^2 * (∑ j, (v j)^2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, heu, hunit, horth]
    ring
  have hbig : 1 / (n : ℝ) ≤ ∑ j, (v i * e j - v j * e i)^2 := by
    rw [hident, div_le_iff₀ hnR]
    nlinarith [sq_nonneg (e i)]
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => (v i * e j - v j * e i)^2) hne
  have hjle : (∑ j', (v i * e j' - v j' * e i)^2) ≤
      (n : ℝ) * (v i * e j - v j * e i)^2 := by
    calc
      (∑ j', (v i * e j' - v j' * e i)^2) ≤ ∑ _ : Fin n, (v i * e j - v j * e i)^2 :=
        Finset.sum_le_sum (fun k _ => hj k (Finset.mem_univ k))
      _ = (n : ℝ) * (v i * e j - v j * e i)^2 := by simp
  have hjsq : (1 / (n : ℝ))^2 ≤ (v i * e j - v j * e i)^2 := by
    have h2 : 1 / (n : ℝ) ≤ (n : ℝ) * (v i * e j - v j * e i)^2 := hbig.trans hjle
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hnR] at h2
    nlinarith
  have hjabs : 1 / (n : ℝ) ≤ |v i * e j - v j * e i| := by
    rw [← sq_abs (v i * e j - v j * e i)] at hjsq
    exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by norm_num)).1 hjsq
  have hij : i ≠ j := by
    rintro rfl
    have : |v i * e i - v i * e i| = 0 := by simp
    rw [this] at hjabs
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  exact ⟨i, j, hij, hisize, hjabs⟩

/-- Write an orthogonal, nonzero Euclidean displacement using its normalized
coordinates. Lutz–Stull, expanded Appendix A.1, relative scaling of the
displacement between two points with the same projection. -/
theorem transverseDisplacement_unit {n : ℕ} (e d : EuclideanSpace ℝ (Fin n))
    (hd : d ≠ 0) (horth : inner ℝ d e = 0) :
    (∑ k, (d k / ‖d‖)^2) = 1 ∧ (∑ k, (d k / ‖d‖) * e k) = 0 := by
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hn : ‖d‖^2 = ∑ k, (d k)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hO : (∑ k, d k * e k) = 0 := by
    simpa only [PiLp.inner_apply, Real.inner_apply, mul_comm] using horth
  constructor
  · simp_rw [div_pow]
    rw [← Finset.sum_div, ← hn, div_self (pow_ne_zero 2 hdpos.ne')]
  · simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hO, zero_div]

/-- A transverse line–circle intersection has discriminant at least
the square of its determinant margin. Lutz–Stull, expanded Appendix A.1. -/
theorem lineCircle_discriminant_margin {a b c q x y m : ℝ}
    (hline : a*x + b*y = c) (hsphere : x^2 + y^2 = q)
    (hm : 0 ≤ m) (htrans : m ≤ |a*y-b*x|) :
    m^2 ≤ q*(a^2+b^2)-c^2 := by
  have hΔ : q*(a^2+b^2)-c^2 = (a*y-b*x)^2 := by
    rw [← hline, ← hsphere]
    ring
  rw [hΔ, ← sq_abs (a*y-b*x)]
  exact pow_le_pow_left₀ hm htrans 2

/-- Exact inversion of a line intersecting a circle. The sign encodes the choice
of branch of the square root of the discriminant. Lutz–Stull, expanded
Appendix A.1, written without privileging a nonzero individual coefficient. -/
theorem lineCircle_coordinates {a b c q x y : ℝ}
    (hpos : 0 < a^2 + b^2) (hline : a*x + b*y = c) (hsphere : x^2 + y^2 = q) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      x = (c*a - σ * Real.sqrt (q*(a^2+b^2)-c^2)*b) / (a^2+b^2) ∧
      y = (c*b + σ * Real.sqrt (q*(a^2+b^2)-c^2)*a) / (a^2+b^2) := by
  have hΔ : q*(a^2+b^2)-c^2 = (a*y-b*x)^2 := by
    rw [← hline, ← hsphere]
    ring
  have hsqrt : Real.sqrt (q*(a^2+b^2)-c^2) = |a*y-b*x| := by
    rw [hΔ, Real.sqrt_sq_eq_abs]
  have hsigned : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ * Real.sqrt (q*(a^2+b^2)-c^2) = a*y-b*x := by
    rcases le_or_gt 0 (a*y-b*x) with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hsqrt, abs_of_nonneg h, one_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hsqrt, abs_of_neg h]
      ring
  obtain ⟨σ, hσ, hsgn⟩ := hsigned
  refine ⟨σ, hσ, (eq_div_iff hpos.ne').2 ?_, (eq_div_iff hpos.ne').2 ?_⟩
  · rw [hsgn, ← hline]
    ring
  · rw [hsgn, ← hline]
    ring

end Kolmogorov.PointToSet
