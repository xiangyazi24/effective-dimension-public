/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Half-open dyadic cubes in Euclidean space -/

namespace Kolmogorov.PointToSet

/-- The integer vector selecting the half-open dyadic cube of precision r
that contains x. Coordinates on a lower face belong to that cube. -/
noncomputable def dyadicCubeAddress {n : ℕ} (r : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i => ⌊(2 : ℝ) ^ r * x i⌋

/-- The half-open dyadic cube with integer address m at precision r. -/
def dyadicCube {n : ℕ} (r : ℕ) (m : Fin n → ℤ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | dyadicCubeAddress r x = m}

/-- Cube membership is the coordinatewise half-open interval condition. -/
theorem mem_dyadicCube_iff {n r : ℕ} {m : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ dyadicCube r m ↔ ∀ i, (m i : ℝ) ≤ (2 : ℝ)^r * x i ∧
      (2 : ℝ)^r * x i < (m i : ℝ) + 1 := by
  change (dyadicCubeAddress r x = m) ↔ _
  rw [funext_iff]
  exact forall_congr' fun i => Int.floor_eq_iff

/-- Every point belongs to the cube indexed by its address. -/
theorem mem_dyadicCube_address {n : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ dyadicCube r (dyadicCubeAddress r x) :=
  rfl

/-- The center of a half-open dyadic cube in Euclidean coordinates. -/
noncomputable def dyadicCubeCenter {n : ℕ} (r : ℕ) (m : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => ((m i : ℝ) + 1 / 2) / (2 : ℝ)^r)

private theorem cubeGeom_abs_coord_sub_le_dist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : |x i - y i| ≤ dist x y := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm]
    using PiLp.norm_apply_le (x - y) i

/-- The open ball about the cube center with radius half the side length is
contained in the half-open dyadic cube. -/
theorem ball_dyadicCubeCenter_subset {n : ℕ} (r : ℕ) (m : Fin n → ℤ) :
    Metric.ball (dyadicCubeCenter r m) (1 / (2 * (2 : ℝ)^r)) ⊆ dyadicCube r m := by
  intro x hx
  rw [Metric.mem_ball] at hx
  rw [mem_dyadicCube_iff]
  have hp : 0 < (2 : ℝ)^r := by positivity
  intro i
  have h := (cubeGeom_abs_coord_sub_le_dist x (dyadicCubeCenter r m) i).trans_lt hx
  change |x i - ((m i : ℝ) + 1 / 2) / (2 : ℝ)^r| < 1 / (2 * (2 : ℝ)^r) at h
  have hk : |(2 : ℝ)^r * (x i - ((m i : ℝ) + 1 / 2) / (2 : ℝ)^r)| <
      (2 : ℝ)^r * (1 / (2 * (2 : ℝ)^r)) := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_lt_mul_of_pos_left h hp
  rw [mul_sub, mul_div_cancel₀ _ hp.ne'] at hk
  have hv : (2 : ℝ)^r * (1 / (2 * (2 : ℝ)^r)) = 1 / 2 := by
    field_simp
  rw [hv] at hk
  have hh := abs_lt.mp hk
  exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

/-- Two points in one dyadic cube have coordinate differences smaller than
its side length. -/
theorem abs_coord_sub_lt_of_mem_dyadicCube {n r : ℕ} {m : Fin n → ℤ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ dyadicCube r m) (hy : y ∈ dyadicCube r m)
    (i : Fin n) : |x i - y i| < 1 / (2 : ℝ)^r := by
  have hxi := mem_dyadicCube_iff.mp hx i
  have hyi := mem_dyadicCube_iff.mp hy i
  have hp : 0 < (2 : ℝ)^r := by positivity
  rw [lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, sub_mul, abs_lt]
  constructor <;> linarith only [hxi.1,hxi.2,hyi.1,hyi.2]

/-- Two points in one dyadic cube have Euclidean distance at most its side
length times the number of coordinates. -/
theorem dist_le_of_mem_dyadicCube {n r : ℕ} {m : Fin n → ℤ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ dyadicCube r m) (hy : y ∈ dyadicCube r m) :
    dist x y ≤ (n : ℝ) * (1 / (2 : ℝ)^r) := by
  let a : ℝ := 1 / (2 : ℝ)^r
  have ha : 0 ≤ a := by dsimp [a]; positivity
  change dist x y ≤ (n : ℝ) * a
  have hs : ∀ i : Fin n, ‖(x - y) i‖ ^ 2 ≤ a ^ 2 := by
    intro i
    have h : ‖(x - y) i‖ ≤ a := by
      simpa only [a, PiLp.sub_apply, Real.norm_eq_abs]
        using (abs_coord_sub_lt_of_mem_dyadicCube hx hy i).le
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsum : ‖x - y‖ ^ 2 ≤ (n : ℝ) * a ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  have hn : (n : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast (show n ≤ n^2 by cases n <;> simp [pow_two])
  have hb : (n : ℝ) * a^2 ≤ ((n : ℝ) * a)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hn (sq_nonneg a)
  rw [dist_eq_norm]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hsum.trans hb)

/-- A cube with sufficiently small side length is contained in the open
ball of the coarser dyadic radius about any of its points. -/
theorem dyadicCube_address_subset_ball {n : ℕ} (r k : ℕ)
    (hk : (n : ℝ) < (2 : ℝ)^k) (x : EuclideanSpace ℝ (Fin n)) :
    dyadicCube (r + k) (dyadicCubeAddress (r + k) x) ⊆ Metric.ball x (1 / (2 : ℝ)^r) := by
  intro y hy
  rw [Metric.mem_ball]
  refine (dist_le_of_mem_dyadicCube hy (mem_dyadicCube_address (r + k) x)).trans_lt ?_
  rw [← div_eq_mul_one_div, div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^(r + k)), pow_add]
  convert hk using 1
  field_simp

/-- The cube addresses of points in a ball lie in a finite coordinate
neighborhood of the center's address. The integer K bounds the radius
times the reciprocal side length. -/
theorem abs_dyadicCubeAddress_sub_le_of_mem_ball {n : ℕ} (r : ℕ) {K : ℤ} {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball x R)
    (hK : (2 : ℝ)^r * R ≤ (K : ℝ)) (i : Fin n) :
    |dyadicCubeAddress r y i - dyadicCubeAddress r x i| ≤ K := by
  have hp : 0 < (2 : ℝ)^r := by positivity
  have hd := (cubeGeom_abs_coord_sub_le_dist y x i).trans_lt (Metric.mem_ball.mp hy)
  have h := (mul_lt_mul_of_pos_left hd hp).trans_le hK
  rw [← abs_of_pos hp, ← abs_mul, mul_sub, abs_lt] at h
  have hlo : (2 : ℝ)^r * x i ≤ (2 : ℝ)^r * y i + (K : ℝ) := by linarith only [h.1]
  have hhi : (2 : ℝ)^r * y i ≤ (2 : ℝ)^r * x i + (K : ℝ) := by linarith only [h.2]
  have ha := Int.floor_mono hlo
  have hb := Int.floor_mono hhi
  rw [Int.floor_add_intCast] at ha hb
  rw [abs_le]
  change -K ≤ ⌊(2 : ℝ)^r * y i⌋ - ⌊(2 : ℝ)^r * x i⌋ ∧
    ⌊(2 : ℝ)^r * y i⌋ - ⌊(2 : ℝ)^r * x i⌋ ≤ K
  exact ⟨by omega, by omega⟩

/-- A cube of precision r+k meeting a ball of radius 2⁻ʳ has address within
2ᵏ in every coordinate of the address of the center at precision r+k. -/
theorem abs_sub_dyadicCubeAddress_le_of_inter_ball {n : ℕ} (r k : ℕ)
    {m : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)}
    (h : (dyadicCube (r + k) m ∩ Metric.ball x (1 / (2 : ℝ)^r)).Nonempty)
    (i : Fin n) : |m i - dyadicCubeAddress (r + k) x i| ≤ (2 : ℤ)^k := by
  obtain ⟨y, hym, hy⟩ := h
  have he : dyadicCubeAddress (r + k) y = m := hym
  rw [← he]
  refine abs_dyadicCubeAddress_sub_le_of_mem_ball (r + k) hy ?_ i
  rw [Int.cast_pow, Int.cast_ofNat, pow_add]
  field_simp
  exact le_rfl

/-- The integer addresses within K coordinate steps of the cube containing x. -/
noncomputable def dyadicCubeNearbyAddresses {n : ℕ} (r : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (K : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i =>
    Finset.Icc (dyadicCubeAddress r x i - (K : ℤ)) (dyadicCubeAddress r x i + (K : ℤ))

/-- Membership in the finite family of nearby addresses is equivalent to
the coordinatewise bound on displacement. -/
theorem mem_dyadicCubeNearbyAddresses_iff {n : ℕ} (r : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (K : ℕ) (m : Fin n → ℤ) :
    m ∈ dyadicCubeNearbyAddresses r x K ↔
      ∀ i, |m i - dyadicCubeAddress r x i| ≤ (K : ℤ) := by
  rw [dyadicCubeNearbyAddresses, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, abs_le]
  omega

/-- The number of addresses in the coordinate neighborhood depends only on
its width and the Euclidean dimension. -/
theorem card_dyadicCubeNearbyAddresses {n : ℕ} (r : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    (dyadicCubeNearbyAddresses r x K).card = (2 * K + 1)^n := by
  have hk (i : Fin n) :
      (Finset.Icc (dyadicCubeAddress r x i - (K : ℤ))
        (dyadicCubeAddress r x i + (K : ℤ))).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [dyadicCubeNearbyAddresses, Fintype.card_piFinset, hk, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Every cube of precision r+k meeting the radius-2⁻ʳ ball has an address
in the coordinate neighborhood of size (2⋅2ᵏ+1)ⁿ. -/
theorem mem_dyadicCubeNearbyAddresses_of_inter_ball {n : ℕ} (r k : ℕ)
    {m : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)}
    (h : (dyadicCube (r + k) m ∩ Metric.ball x (1 / (2 : ℝ)^r)).Nonempty) :
    m ∈ dyadicCubeNearbyAddresses (r + k) x (2^k) := by
  rw [mem_dyadicCubeNearbyAddresses_iff]
  intro i
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    abs_sub_dyadicCubeAddress_le_of_inter_ball r k h i

/-- The nearby cubes at precision r+k cover the open ball of precision r. -/
theorem ball_subset_iUnion_dyadicCubeNearbyAddresses {n : ℕ} (r k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.ball x (1 / (2 : ℝ)^r) ⊆
      ⋃ m ∈ dyadicCubeNearbyAddresses (r + k) x (2^k), dyadicCube (r + k) m := by
  intro y hy
  have had := mem_dyadicCube_address (r + k) y
  exact Set.mem_iUnion.mpr ⟨dyadicCubeAddress (r + k) y, Set.mem_iUnion.mpr
    ⟨mem_dyadicCubeNearbyAddresses_of_inter_ball r k ⟨y, had, hy⟩, had⟩⟩

/-- A scale offset depending only on the dimension makes the corresponding
fine cube about any center fit in the ball at the original precision. -/
theorem exists_dyadicCube_address_subset_ball_offset (n : ℕ) :
    ∃ k : ℕ, ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      dyadicCube (r + k) (dyadicCubeAddress (r + k) x) ⊆ Metric.ball x (1 / (2 : ℝ)^r) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (n : ℝ) (show 1 < (2 : ℝ) by norm_num)
  exact ⟨k, fun r x => dyadicCube_address_subset_ball r k hk x⟩

/-- The ball of precision r+1 centered in a cube of precision r fits inside
that cube. -/
theorem ball_dyadicCubeCenter_succ_subset {n : ℕ} (r : ℕ) (m : Fin n → ℤ) :
    Metric.ball (dyadicCubeCenter r m) (1 / (2 : ℝ)^(r + 1)) ⊆ dyadicCube r m := by
  simpa only [pow_succ, mul_comm ((2 : ℝ)^r) 2] using ball_dyadicCubeCenter_subset r m

end Kolmogorov.PointToSet
