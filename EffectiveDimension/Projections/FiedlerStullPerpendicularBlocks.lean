/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Line.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Delayed perpendicular blocks

Fiedler–Stull, *Universal Sets for Projections* (arXiv:2411.16001v2),
Proposition 20. Aligned blocks of a binary real begin at precision
`400 * a n` and end at precision `10000 * a n`. Their slopes depend
only on the angle prefix at precision `a n`.
-/

namespace Kolmogorov.PointToSet

open Filter Finset
open scoped BigOperators Topology

noncomputable section

/-- The lower endpoint of the real's scale-`r) dyadic cell. -/
def fiedlerStullBlockFloor (x : ℝ) (r : ℕ) : ℝ :=
  (realDyadicFloor x r : ℝ)

/-- The portion of `x` carried by the delayed block at scale `n`. -/
def fiedlerStullBlockMass (a : ℕ → ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  fiedlerStullBlockFloor x (10000 * a n) - fiedlerStullBlockFloor x (400 * a n)

/-- Each block is placed perpendicular to the direction at its angle prefix. -/
def fiedlerStullBlockSlope (a : ℕ → ℕ) (φ : ℝ) (n : ℕ) : ℝ :=
  let θ := fiedlerStullBlockFloor φ (a n)
  Real.cos θ / Real.sin θ

/-- A planar point with prescribed first coordinate and delayed perpendicular blocks. -/
def fiedlerStullBlockPoint (a : ℕ → ℕ) (φ x : ℝ) : PlanePoint :=
  lineParameters x (-(∑' n, fiedlerStullBlockSlope a φ n * fiedlerStullBlockMass a x n))

/-- The first coordinate is the original real. -/
@[simp] theorem fiedlerStullBlockPoint_zero (a : ℕ → ℕ) (φ x : ℝ) :
    fiedlerStullBlockPoint a φ x 0 = x :=
  lineParameters_zero _ _

/-- The second coordinate is the sum of the signed perpendicular contributions. -/
@[simp] theorem fiedlerStullBlockPoint_one (a : ℕ → ℕ) (φ x : ℝ) :
    fiedlerStullBlockPoint a φ x 1 =
      -(∑' n, fiedlerStullBlockSlope a φ n * fiedlerStullBlockMass a x n) :=
  lineParameters_one _ _

private theorem blockFloor_eq (x : ℝ) (r : ℕ) :
    fiedlerStullBlockFloor x r = (⌊x * (2 : ℝ)^r⌋ : ℝ) / (2 : ℝ)^r := by
  simp only [fiedlerStullBlockFloor, realDyadicFloor, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat]

/-- A dyadic floor differs from its argument by less than the corresponding side. -/
theorem fiedlerStullBlockFloor_error (x : ℝ) (r : ℕ) :
    0 ≤ x - fiedlerStullBlockFloor x r ∧ x - fiedlerStullBlockFloor x r < dyadicRadius r :=
  realDyadicFloor_error x r

/-- Successively finer dyadic floors increase to the argument. -/
theorem fiedlerStullBlockFloor_mono (x : ℝ) : Monotone (fiedlerStullBlockFloor x) := by
  intro r s hrs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  obtain ⟨d, hd, _, he⟩ := realDyadicFloor_precision_refinement x r k
  have hEq : fiedlerStullBlockFloor x (r + k) =
      fiedlerStullBlockFloor x r + (d : ℝ) / (2 : ℝ)^(r + k) := by
    simp only [blockFloor_eq, he]
    push_cast
    rw [pow_add]
    field_simp
  rw [hEq]
  exact le_add_of_nonneg_right (div_nonneg (by exact_mod_cast hd) (by positivity))

private theorem blockFloor_eq_of_cell {x y : ℝ} {r : ℕ}
    (hy₀ : fiedlerStullBlockFloor x r ≤ y)
    (hy₁ : y < fiedlerStullBlockFloor x r + dyadicRadius r) :
    fiedlerStullBlockFloor y r = fiedlerStullBlockFloor x r := by
  have hr : (0 : ℝ) < 2 ^ r := by positivity
  rw [blockFloor_eq] at hy₀ hy₁
  rw [dyadicRadius, inv_pow, ← one_div, ← add_div] at hy₁
  have he : ⌊y * (2 : ℝ)^r⌋ = ⌊x * (2 : ℝ)^r⌋ :=
    Int.floor_eq_iff.mpr ⟨(div_le_iff₀ hr).mp hy₀, (lt_div_iff₀ hr).mp hy₁⟩
  simp only [blockFloor_eq, he]

/-- Refining a dyadic grid point leaves it fixed, and coarsening
recovers exactly the coarser floor of the original point. -/
theorem fiedlerStullBlockFloor_floor (x : ℝ) (r s : ℕ) :
    fiedlerStullBlockFloor (fiedlerStullBlockFloor x r) s =
      fiedlerStullBlockFloor x (min r s) := by
  rcases le_total r s with hrs | hsr
  · rw [min_eq_left hrs]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
    have he : fiedlerStullBlockFloor x r * (2 : ℝ)^(r + k) =
        ((⌊x * (2 : ℝ)^r⌋ * (2 : ℤ)^k : ℤ) : ℝ) := by
      rw [blockFloor_eq, pow_add]
      push_cast
      field_simp
    rw [blockFloor_eq (fiedlerStullBlockFloor x r), he, Int.floor_intCast, blockFloor_eq x]
    push_cast
    rw [pow_add]
    field_simp
  · rw [min_eq_right hsr]
    apply blockFloor_eq_of_cell (fiedlerStullBlockFloor_mono x hsr)
    have h₁ := (fiedlerStullBlockFloor_error x s).2
    have h₂ := (fiedlerStullBlockFloor_error x r).1
    linarith

/-- Angle floors of precision at least two stay on the given arc. -/
theorem fiedlerStullBlockFloor_mem_arc {φ : ℝ} (hφ : φ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4))
    {r : ℕ} (hr : 2 ≤ r) :
    fiedlerStullBlockFloor φ r ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
  have h₂ : (1 / 2 : ℝ) ≤ fiedlerStullBlockFloor φ 2 := by
    rw [blockFloor_eq]
    have h : (2 : ℤ) ≤ ⌊φ * (2 : ℝ)^(2 : ℕ)⌋ :=
      Int.le_floor.mpr (by norm_num; linarith [hφ.1])
    have hh : (2 : ℝ) ≤ (⌊φ * (2 : ℝ)^(2 : ℕ)⌋ : ℝ) := by exact_mod_cast h
    norm_num at hh ⊢
    linarith
  exact ⟨h₂.trans (fiedlerStullBlockFloor_mono φ hr),
    (sub_nonneg.mp (fiedlerStullBlockFloor_error φ r).1).trans hφ.2⟩

/-- The cotangents used to align the blocks have one bound on the angle arc. -/
theorem exists_fiedlerStullBlockSlope_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ θ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
      |Real.cos θ / Real.sin θ| ≤ M := by
  have hne : (Set.Icc (1 / 2 : ℝ) (3 / 4)).Nonempty :=
    Set.nonempty_Icc.mpr (by norm_num)
  obtain ⟨θ, hθ, hmin⟩ := isCompact_Icc.exists_isMinOn hne Real.continuous_sin.continuousOn
  have hsin (z : ℝ) (hz : z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4)) : 0 < Real.sin z :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hz.1]) (by linarith [hz.2, Real.pi_gt_three])
  refine ⟨1 / Real.sin θ, by positivity [hsin θ hθ], fun z hz => ?_⟩
  rw [abs_div, abs_of_pos (hsin z hz)]
  exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one z) (hsin z hz).le).trans
    (div_le_div_of_nonneg_left zero_le_one (hsin θ hθ) (hmin hz))

private theorem dyadicRadius_le_of_le {r s : ℕ} (hrs : r ≤ s) :
    dyadicRadius s ≤ dyadicRadius r := by
  unfold dyadicRadius
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hrs

private theorem sum_block_floor_differences (x : ℝ) (m b : ℕ → ℕ)
    (hsep : ∀ n, b n ≤ m (n + 1)) (N : ℕ) :
    (∑ n ∈ range N, (fiedlerStullBlockFloor x (b n) - fiedlerStullBlockFloor x (m n))) ≤
      fiedlerStullBlockFloor x (m N) - fiedlerStullBlockFloor x (m 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ]
      linarith [fiedlerStullBlockFloor_mono x (hsep N)]

/-- Disjoint dyadic blocks have a summable mass bounded by the tail
after their first active bit. -/
theorem fiedlerStullBlockMass_summable (x : ℝ) (m b : ℕ → ℕ)
    (hm : ∀ n, n ≤ m n) (hb : ∀ n, m n ≤ b n) (hsep : ∀ n, b n ≤ m (n + 1)) :
    let mass n := fiedlerStullBlockFloor x (b n) - fiedlerStullBlockFloor x (m n)
    Summable mass ∧ (∑' n, mass n) ≤ x - fiedlerStullBlockFloor x (m 0) := by
  let mass n := fiedlerStullBlockFloor x (b n) - fiedlerStullBlockFloor x (m n)
  have hgeom : Summable dyadicRadius := by
    unfold dyadicRadius
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable mass := by
    apply Summable.of_nonneg_of_le
      (fun n => sub_nonneg.mpr (fiedlerStullBlockFloor_mono x (hb n))) _ hgeom
    intro n
    have he := fiedlerStullBlockFloor_error x (m n)
    have hle := (fiedlerStullBlockFloor_error x (b n)).1
    have hr := dyadicRadius_le_of_le (hm n)
    change fiedlerStullBlockFloor x (b n) - fiedlerStullBlockFloor x (m n) ≤ dyadicRadius n
    linarith
  refine ⟨hsum, le_of_tendsto' hsum.hasSum.tendsto_sum_nat fun N => ?_⟩
  have hd := sum_block_floor_differences x m b hsep N
  have he := (fiedlerStullBlockFloor_error x (m N)).1
  change (∑ n ∈ range N, (fiedlerStullBlockFloor x (b n) - fiedlerStullBlockFloor x (m n))) ≤ _
  linarith

private theorem summable_weighted_blocks {c d : ℕ → ℝ} {M : ℝ}
    (hd : Summable d) (hd₀ : ∀ n, 0 ≤ d n) (hc : ∀ n, |c n| ≤ M) :
    Summable (fun n => c n * d n) ∧
      |∑' n, c n * d n| ≤ M * ∑' n, d n := by
  have habs (n : ℕ) : |c n * d n| ≤ M * d n := by
    rw [abs_mul, abs_of_nonneg (hd₀ n)]
    exact mul_le_mul_of_nonneg_right (hc n) (hd₀ n)
  have hs : Summable (fun n => c n * d n) := by
    apply Summable.of_norm_bounded_eventually_nat (hd.mul_left M)
    exact Eventually.of_forall fun n => by simpa only [Real.norm_eq_abs] using habs n
  have h₀ := (hd.mul_left (-M)).tsum_le_tsum
    (fun n => by simpa only [neg_mul] using (abs_le.mp (habs n)).1) hs
  have h₁ := hs.tsum_le_tsum (fun n => (abs_le.mp (habs n)).2) (hd.mul_left M)
  rw [tsum_mul_left, neg_mul] at h₀
  rw [tsum_mul_left] at h₁
  exact ⟨hs, abs_le.mpr ⟨h₀, h₁⟩⟩

private theorem block_floor_complement (x : ℝ) (r s : ℕ) :
    fiedlerStullBlockFloor x s - fiedlerStullBlockFloor x (min r s) =
      fiedlerStullBlockFloor x (max r s) - fiedlerStullBlockFloor x r := by
  rcases le_total r s with h | h
  · rw [min_eq_left h, max_eq_right h]
  · simp only [min_eq_right h, max_eq_left h, sub_self]

private theorem plane_norm_le_sum_coordinates (z : PlanePoint) :
    ‖z‖ ≤ |z 0| + |z 1| := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [sq_abs (z 0), sq_abs (z 1), mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]

/-- Truncating the first coordinate loses at most its dyadic tail times
one plus the slope bound, uniformly in the angle and scale. -/
theorem fiedlerStullBlockPoint_floor_dist {a : ℕ → ℕ} (ha : StrictMono a)
    (hsep : ∀ n, 10000 * a n ≤ 400 * a (n + 1)) {φ M : ℝ} (hM : 0 ≤ M)
    (hcoef : ∀ n, |fiedlerStullBlockSlope a φ n| ≤ M) (x : ℝ) (r : ℕ) :
    dist (fiedlerStullBlockPoint a φ x)
      (fiedlerStullBlockPoint a φ (fiedlerStullBlockFloor x r)) ≤
        (1 + M) * dyadicRadius r := by
  let m n := 400 * a n
  let b n := 10000 * a n
  let coeff := fiedlerStullBlockSlope a φ
  let y := fiedlerStullBlockFloor x r
  let residual n := fiedlerStullBlockFloor x (max r (b n)) -
    fiedlerStullBlockFloor x (max r (m n))
  have hm (n : ℕ) : n ≤ m n :=
    (ha.id_le n).trans (by change a n ≤ 400 * a n; omega)
  have hb (n : ℕ) : m n ≤ b n := by dsimp [m, b]; omega
  have hp (u : ℝ) (n : ℕ) : 0 ≤ fiedlerStullBlockMass a u n :=
    sub_nonneg.mpr (fiedlerStullBlockFloor_mono u (hb n))
  have hres (n : ℕ) : 0 ≤ residual n :=
    sub_nonneg.mpr (fiedlerStullBlockFloor_mono x (max_le_max_left _ (hb n)))
  have hsum (u : ℝ) : Summable (fiedlerStullBlockMass a u) :=
    (fiedlerStullBlockMass_summable u m b hm hb hsep).1
  have hr := fiedlerStullBlockMass_summable x (fun n => max r (m n)) (fun n => max r (b n))
    (fun n => (hm n).trans (le_max_right _ _))
    (fun n => max_le_max_left _ (hb n)) (fun n => max_le_max_left _ (hsep n))
  have htail : (∑' n, residual n) ≤ dyadicRadius r := by
    refine hr.2.trans ?_
    have h := fiedlerStullBlockFloor_mono x (le_max_left r (m 0))
    have hx := (fiedlerStullBlockFloor_error x r).2
    linarith
  have hdiff (n : ℕ) :
      fiedlerStullBlockMass a x n - fiedlerStullBlockMass a y n = residual n := by
    change (fiedlerStullBlockFloor x (b n) - fiedlerStullBlockFloor x (m n)) -
        (fiedlerStullBlockFloor (fiedlerStullBlockFloor x r) (b n) -
          fiedlerStullBlockFloor (fiedlerStullBlockFloor x r) (m n)) = _
    rw [fiedlerStullBlockFloor_floor, fiedlerStullBlockFloor_floor]
    calc
      _ = (fiedlerStullBlockFloor x (b n) - fiedlerStullBlockFloor x (min r (b n))) -
          (fiedlerStullBlockFloor x (m n) - fiedlerStullBlockFloor x (min r (m n))) := by ring
      _ = residual n := by rw [block_floor_complement, block_floor_complement]; ring
  obtain ⟨hxw, _⟩ := summable_weighted_blocks (hsum x) (hp x) hcoef
  obtain ⟨hyw, _⟩ := summable_weighted_blocks (hsum y) (hp y) hcoef
  obtain ⟨_, hrw⟩ := summable_weighted_blocks hr.1 hres hcoef
  have hsumeq : (∑' n, coeff n * residual n) =
      (∑' n, coeff n * fiedlerStullBlockMass a x n) -
        (∑' n, coeff n * fiedlerStullBlockMass a y n) := by
    rw [← (hxw.hasSum.sub hyw.hasSum).tsum_eq]
    exact tsum_congr fun n => by rw [← hdiff n, mul_sub]
  have hcoord₁ : |fiedlerStullBlockPoint a φ x 1 - fiedlerStullBlockPoint a φ y 1| ≤
      M * dyadicRadius r := by
    rw [fiedlerStullBlockPoint_one, fiedlerStullBlockPoint_one, neg_sub_neg, abs_sub_comm]
    change |(∑' n, coeff n * fiedlerStullBlockMass a x n) -
      (∑' n, coeff n * fiedlerStullBlockMass a y n)| ≤ _
    rw [← hsumeq]
    exact hrw.trans (mul_le_mul_of_nonneg_left htail hM)
  have hx := fiedlerStullBlockFloor_error x r
  calc
    _ = ‖fiedlerStullBlockPoint a φ x - fiedlerStullBlockPoint a φ y‖ := dist_eq_norm _ _
    _ ≤ |x - y| + |fiedlerStullBlockPoint a φ x 1 - fiedlerStullBlockPoint a φ y 1| := by
      simpa only [PiLp.sub_apply, fiedlerStullBlockPoint_zero] using
        plane_norm_le_sum_coordinates (fiedlerStullBlockPoint a φ x - fiedlerStullBlockPoint a φ y)
    _ ≤ (1 + M) * dyadicRadius r := by
      rw [abs_of_nonneg hx.1]
      linarith [hx.2]

/-- At first-coordinate precision `r`, the angle prefix of length `r/400`
determines every active slope. -/
theorem fiedlerStullBlockPoint_floor_angle (a : ℕ → ℕ) (φ x : ℝ) (r : ℕ) :
    fiedlerStullBlockPoint a (fiedlerStullBlockFloor φ (r / 400))
      (fiedlerStullBlockFloor x r) =
    fiedlerStullBlockPoint a φ (fiedlerStullBlockFloor x r) := by
  have heq (n : ℕ) :
      fiedlerStullBlockSlope a (fiedlerStullBlockFloor φ (r / 400)) n *
        fiedlerStullBlockMass a (fiedlerStullBlockFloor x r) n =
      fiedlerStullBlockSlope a φ n * fiedlerStullBlockMass a (fiedlerStullBlockFloor x r) n := by
    by_cases h : a n ≤ r / 400
    · unfold fiedlerStullBlockSlope
      simp only [fiedlerStullBlockFloor_floor, min_eq_right h]
    · have hm : r ≤ 400 * a n := by omega
      have hb : r ≤ 10000 * a n := by omega
      have hz : fiedlerStullBlockMass a (fiedlerStullBlockFloor x r) n = 0 := by
        rw [fiedlerStullBlockMass, fiedlerStullBlockFloor_floor, fiedlerStullBlockFloor_floor,
          min_eq_left hm, min_eq_left hb, sub_self]
      rw [hz, mul_zero, mul_zero]
  unfold fiedlerStullBlockPoint
  rw [tsum_congr heq]

/-- The point family along one fixed angle. -/
def fiedlerStullBlockSlice (a : ℕ → ℕ) (φ : ℝ) : Set PlanePoint :=
  fiedlerStullBlockPoint a φ '' Set.Ico 0 1

/-- The point family over the compact arc of angles. -/
def fiedlerStullBlockSet (a : ℕ → ℕ) : Set PlanePoint :=
  ⋃ φ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), fiedlerStullBlockSlice a φ

/-- The dyadic floor of a unit-interval point is one of `2^r` possible grid values. -/
theorem fiedlerStullBlockFloor_grid (x : ℝ) (hx : x ∈ Set.Ico 0 1) (r : ℕ) :
    ∃ i : Fin (2^r), fiedlerStullBlockFloor x r = (i.val : ℝ) / (2 : ℝ)^r := by
  let j : ℤ := ⌊x * (2 : ℝ)^r⌋
  have hj₀ : 0 ≤ j := Int.floor_nonneg.mpr (mul_nonneg hx.1 (by positivity))
  have hj₁ : j < (2 : ℤ)^r := by
    apply Int.floor_lt.mpr
    push_cast
    simpa only [one_mul] using mul_lt_mul_of_pos_right hx.2
      (show (0 : ℝ) < (2 : ℝ)^r by positivity)
  have hjn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj₀
  have hjlt : j.toNat < 2^r := by exact_mod_cast (show (j.toNat : ℤ) < (2 : ℤ)^r by rwa [hjn])
  refine ⟨⟨j.toNat, hjlt⟩, ?_⟩
  rw [blockFloor_eq]
  have hcast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hjn
  rw [hcast]

/-- Between the two endpoints of a delayed block, only that block
contributes to the change in height. -/
theorem fiedlerStullBlockPoint_endpoint_sub {a : ℕ → ℕ} (ha : StrictMono a)
    (hsep : ∀ n, 10000 * a n ≤ 400 * a (n + 1)) {φ M : ℝ}
    (hcoef : ∀ n, |fiedlerStullBlockSlope a φ n| ≤ M) (x : ℝ) (n : ℕ) :
    let v :=
      fiedlerStullBlockPoint a φ (fiedlerStullBlockFloor x (10000 * a n)) -
        fiedlerStullBlockPoint a φ (fiedlerStullBlockFloor x (400 * a n))
    v 0 = fiedlerStullBlockMass a x n ∧
      v 1 = -fiedlerStullBlockSlope a φ n * fiedlerStullBlockMass a x n := by
  let m j := 400 * a j
  let b j := 10000 * a j
  let c := fiedlerStullBlockSlope a φ
  let wm j := c j * fiedlerStullBlockMass a (fiedlerStullBlockFloor x (m n)) j
  let wb j := c j * fiedlerStullBlockMass a (fiedlerStullBlockFloor x (b n)) j
  have hm (j : ℕ) : j ≤ m j :=
    (ha.id_le j).trans (by change a j ≤ 400 * a j; omega)
  have hb (j : ℕ) : m j ≤ b j := by dsimp [m, b]; omega
  have hs (u : ℝ) : Summable (fun j => c j * fiedlerStullBlockMass a u j) :=
    (summable_weighted_blocks (fiedlerStullBlockMass_summable u m b hm hb hsep).1
      (fun j => sub_nonneg.mpr (fiedlerStullBlockFloor_mono u (hb j))) hcoef).1
  have hbefore (j : ℕ) (hj : j < n) : b j ≤ m n :=
    (hsep j).trans (Nat.mul_le_mul_left _ (ha.monotone (by omega)))
  have hafter (j : ℕ) (hj : n < j) : b n ≤ m j :=
    (hsep n).trans (Nat.mul_le_mul_left _ (ha.monotone (by omega)))
  have hzero (j : ℕ) (hj : j ≠ n) : wb j - wm j = 0 := by
    rcases lt_or_gt_of_ne hj with hj | hj
    · have h₁ := hbefore j hj
      have h₂ := (hb j).trans h₁
      have h₃ := h₁.trans (hb n)
      have h₄ := h₂.trans (hb n)
      change c j * (fiedlerStullBlockFloor (fiedlerStullBlockFloor x (b n)) (b j) -
        fiedlerStullBlockFloor (fiedlerStullBlockFloor x (b n)) (m j)) -
          c j * (fiedlerStullBlockFloor (fiedlerStullBlockFloor x (m n)) (b j) -
            fiedlerStullBlockFloor (fiedlerStullBlockFloor x (m n)) (m j)) = 0
      simp only [fiedlerStullBlockFloor_floor, min_eq_right h₁, min_eq_right h₂,
        min_eq_right h₃, min_eq_right h₄, sub_self]
    · have h₁ := hafter j hj
      have h₂ := h₁.trans (hb j)
      have h₃ := (hb n).trans h₁
      have h₄ := (hb n).trans h₂
      change c j * (fiedlerStullBlockFloor (fiedlerStullBlockFloor x (b n)) (b j) -
        fiedlerStullBlockFloor (fiedlerStullBlockFloor x (b n)) (m j)) -
          c j * (fiedlerStullBlockFloor (fiedlerStullBlockFloor x (m n)) (b j) -
            fiedlerStullBlockFloor (fiedlerStullBlockFloor x (m n)) (m j)) = 0
      simp only [fiedlerStullBlockFloor_floor, min_eq_left h₁, min_eq_left h₂,
        min_eq_left h₃, min_eq_left h₄, sub_self]
  have hone : wb n - wm n = c n * fiedlerStullBlockMass a x n := by
    change c n * (fiedlerStullBlockFloor (fiedlerStullBlockFloor x (b n)) (b n) -
        fiedlerStullBlockFloor (fiedlerStullBlockFloor x (b n)) (m n)) -
      c n * (fiedlerStullBlockFloor (fiedlerStullBlockFloor x (m n)) (b n) -
        fiedlerStullBlockFloor (fiedlerStullBlockFloor x (m n)) (m n)) =
          c n * (fiedlerStullBlockFloor x (b n) - fiedlerStullBlockFloor x (m n))
    simp only [fiedlerStullBlockFloor_floor, min_self, min_eq_left (hb n),
      min_eq_right (hb n), sub_self, mul_zero, sub_zero]
  have hsum : (∑' j, wb j) - (∑' j, wm j) = c n * fiedlerStullBlockMass a x n := by
    have hh := ((hs (fiedlerStullBlockFloor x (b n))).hasSum.sub
      (hs (fiedlerStullBlockFloor x (m n))).hasSum).tsum_eq
    change (∑' j, (wb j - wm j)) = (∑' j, wb j) - (∑' j, wm j) at hh
    rw [← hh, tsum_eq_single n hzero, hone]
  constructor
  · simp only [PiLp.sub_apply, fiedlerStullBlockPoint_zero, fiedlerStullBlockMass]
  · simp only [PiLp.sub_apply, fiedlerStullBlockPoint_one, neg_sub_neg]
    change (∑' j, wm j) - (∑' j, wb j) = -c n * fiedlerStullBlockMass a x n
    rw [neg_mul]
    linarith

end

end Kolmogorov.PointToSet
