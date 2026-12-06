/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Oracle.RankCoding
import EffectiveDimension.Oracle.LiteralLength
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic coding of the Euclidean unit sphere

For ambient dimension `d + 1`, this file gives a computable family of
integer dyadic boxes containing every scale-`r` box that meets the unit
sphere.  Its cardinality is bounded by a dimension-dependent constant
times `2 ^ (d * r)`.  Enumeration rank therefore gives a description of
a sphere box using `d * r + O_d(log r)` bits.  Combining this with the
existing Euclidean fine-grid comparison yields
`K_r(e) <= d * r + O_d(log r)` for `e` on the unit sphere.

The sphere dimension is written `d`, so the ambient Euclidean space is
`EuclideanSpace R (Fin (d + 1))`.  Thus the linear coefficient `d`
is exactly the printed coefficient `n - 1` when the ambient dimension
is `n >= 2`.

Reference: N. Lutz and D. M. Stull, Projection Theorems Using Effective
Dimension, Theorem 4.4; the sphere-entropy estimate is the coding
ingredient needed for the second independence inequality.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- Integer coordinates of a scale-dependent dyadic box in `m`
Euclidean coordinates.  The lower corner at scale `r` is
`Q i / 2^r`.  Lutz--Stull, Theorem 4.4, sphere coding. -/
abbrev SphereGridCell (m : ℕ) := Fin m → ℤ

/-- The integer distance from zero to the closed unit interval
`[z,z+1]`.  Lutz--Stull, Theorem 4.4, sphere coding. -/
def sphereGridNearAbs (z : ℤ) : ℕ :=
  min z.natAbs (z + 1).natAbs

/-- For nonnegative lower endpoints the nearest distance from the
closed unit interval to zero is the lower endpoint.
Lutz–Stull, Theorem 4.4, dyadic sphere boxes. -/
theorem sphereGridNearAbs_of_nonneg (z : ℤ) (hz : 0 ≤ z) :
    sphereGridNearAbs z = z.toNat := by
  have hz1 : 0 ≤ z + 1 := by omega
  simp only [sphereGridNearAbs]
  omega

/-- For negative lower endpoints the nearest distance from the
closed unit interval to zero is the negative upper endpoint.
Lutz–Stull, Theorem 4.4, dyadic sphere boxes. -/
theorem sphereGridNearAbs_of_neg (z : ℤ) (hz : z < 0) :
    sphereGridNearAbs z = (-z - 1).toNat := by
  have hzaInt : (z.natAbs : ℤ) = -z := by omega
  have hza : z.natAbs = (-z).toNat := by
    exact_mod_cast hzaInt.trans
      (Int.toNat_of_nonneg (show 0 ≤ -z by omega)).symm
  have hzbInt : ((z + 1).natAbs : ℤ) = -(z + 1) := by omega
  have hzb : (z + 1).natAbs = (-(z + 1)).toNat := by
    exact_mod_cast hzbInt.trans
      (Int.toNat_of_nonneg (show 0 ≤ -(z + 1) by omega)).symm
  simp only [sphereGridNearAbs, hza, hzb]
  omega

/-- The sign of the lower endpoint of a dyadic box coordinate.
Lutz--Stull, Theorem 4.4, sphere coding. -/
def sphereGridNonnegative (z : ℤ) : Bool :=
  decide (0 ≤ z)

/-- Recover an integer lower endpoint from its sign and distance of
the corresponding closed unit interval from zero.
Lutz--Stull, Theorem 4.4, sphere coding. -/
def sphereGridSignedOfNear (b : Bool) (a : ℕ) : ℤ :=
  if b then (a : ℤ) else -(a : ℤ) - 1

/-- The sign and near-distance determine an integer lower endpoint.
Lutz--Stull, Theorem 4.4, sphere coding. -/
theorem sphereGridSignedOfNear_eq (z : ℤ) :
    sphereGridSignedOfNear (sphereGridNonnegative z)
      (sphereGridNearAbs z) = z := by
  by_cases hz : 0 ≤ z
  · have hnear := sphereGridNearAbs_of_nonneg z hz
    have hcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
    simp only [sphereGridSignedOfNear, sphereGridNonnegative,
      decide_eq_true_eq, hz, ite_true, hnear, hcast]
  · have hneg : z < 0 := lt_of_not_ge hz
    have hnear := sphereGridNearAbs_of_neg z hneg
    have hcast : (((-z - 1).toNat : ℕ) : ℤ) = -z - 1 :=
      Int.toNat_of_nonneg (by omega)
    calc
      sphereGridSignedOfNear (sphereGridNonnegative z)
          (sphereGridNearAbs z) =
        -(((-z - 1).toNat : ℕ) : ℤ) - 1 := by
          simp [sphereGridSignedOfNear, sphereGridNonnegative, hz, hnear]
      _ = z := by
        rw [hcast]
        ring

/-- The scale numerator `2^r` used by the integer box test.
Lutz--Stull, Theorem 4.4, sphere coding. -/
def sphereGridScale (r : ℕ) : ℕ := 2 ^ r

/-- The least possible squared numerator norm in the closed box.
Lutz--Stull, Theorem 4.4, sphere coding. -/
def sphereGridMinSquare {m : ℕ} (Q : SphereGridCell m) : ℕ :=
  ∑ i : Fin m, sphereGridNearAbs (Q i) ^ 2

/-- The greatest squared numerator norm in the closed box.
Lutz--Stull, Theorem 4.4, sphere coding. -/
def sphereGridMaxSquare {m : ℕ} (Q : SphereGridCell m) : ℕ :=
  ∑ i : Fin m, (sphereGridNearAbs (Q i) + 1) ^ 2

/-- Rational shell test for a closed scale-`r` dyadic box.  Every
box meeting the unit sphere satisfies this test.
Lutz--Stull, Theorem 4.4, sphere coding. -/
def SphereGridAdmissible {m : ℕ} (r : ℕ) (Q : SphereGridCell m) : Prop :=
  sphereGridMinSquare Q ≤ sphereGridScale r ^ 2 ∧
    sphereGridScale r ^ 2 ≤ sphereGridMaxSquare Q

/-- The integer shell inequalities support a decidable test.
Lutz–Stull, Theorem 4.4, effective dyadic sphere enumeration. -/
instance sphereGridAdmissibleDecidable {m : ℕ}
    (r : ℕ) (Q : SphereGridCell m) :
    Decidable (SphereGridAdmissible r Q) := by
  unfold SphereGridAdmissible
  infer_instance

/-- Admissibility bounds every coordinate's near-distance by `2^r`.
Lutz--Stull, Theorem 4.4, sphere packing estimate. -/
theorem sphereGridNearAbs_le_scale {m r : ℕ} {Q : SphereGridCell m}
    (hQ : SphereGridAdmissible r Q) (i : Fin m) :
    sphereGridNearAbs (Q i) ≤ sphereGridScale r := by
  have hterm :
      sphereGridNearAbs (Q i) ^ 2 ≤ sphereGridMinSquare Q := by
    unfold sphereGridMinSquare
    exact Finset.single_le_sum
      (fun j _ => Nat.zero_le (sphereGridNearAbs (Q j) ^ 2))
      (Finset.mem_univ i)
  have hsquare :
      sphereGridNearAbs (Q i) ^ 2 ≤ sphereGridScale r ^ 2 :=
    hterm.trans hQ.1
  nlinarith [Nat.zero_le (sphereGridNearAbs (Q i)),
    Nat.zero_le (sphereGridScale r)]

/-- Integer box endpoints of an admissible sphere box lie in the
finite interval from `-2^r-1` through `2^r`.
Lutz--Stull, Theorem 4.4, sphere packing estimate. -/
theorem sphereGridCoordinate_mem_interval {m r : ℕ}
    {Q : SphereGridCell m} (hQ : SphereGridAdmissible r Q)
    (i : Fin m) :
    Q i ∈ Finset.Icc (-((sphereGridScale r : ℕ) : ℤ) - 1)
      ((sphereGridScale r : ℕ) : ℤ) := by
  have hnear := sphereGridNearAbs_le_scale hQ i
  have hcast :
      ((sphereGridNearAbs (Q i) : ℕ) : ℤ) ≤
        (sphereGridScale r : ℤ) := by exact_mod_cast hnear
  have hrec := sphereGridSignedOfNear_eq (Q i)
  rw [Finset.mem_Icc, ← hrec]
  cases hsign : sphereGridNonnegative (Q i) with
  | false =>
      simp only [sphereGridSignedOfNear]
      constructor <;> omega
  | true =>
      simp only [sphereGridSignedOfNear, ite_true]
      constructor <;> omega

/-- Finite coordinate interval used for the sphere box family.
Lutz--Stull, Theorem 4.4, sphere packing estimate. -/
def sphereGridCoordinateRange (r : ℕ) : Finset ℤ :=
  Finset.Icc (-((sphereGridScale r : ℕ) : ℤ) - 1)
    ((sphereGridScale r : ℕ) : ℤ)

/-- Finite family of all integer boxes passing the closed-box shell
test at scale `r`.
Lutz--Stull, Theorem 4.4, sphere packing estimate. -/
noncomputable def sphereGridCells (m r : ℕ) : Finset (SphereGridCell m) := by
  classical
  exact (Fintype.piFinset
    (fun _ : Fin m => sphereGridCoordinateRange r)).filter
      (SphereGridAdmissible r)

/-- Membership in the finite family is exactly the shell test.
Lutz--Stull, Theorem 4.4, sphere packing estimate. -/
theorem mem_sphereGridCells {m r : ℕ} {Q : SphereGridCell m} :
    Q ∈ sphereGridCells m r ↔ SphereGridAdmissible r Q := by
  classical
  rw [sphereGridCells, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hQ
    refine ⟨?_, hQ⟩
    intro i
    exact sphereGridCoordinate_mem_interval hQ i

/-- At fine scales an admissible box has a coordinate whose distance
from zero is a fixed dimension-dependent fraction of `2^r`.
Lutz--Stull, Theorem 4.4, coordinate-chart packing estimate. -/
theorem sphereGrid_exists_large_coordinate (d r : ℕ)
    (hd : 0 < d)
    (hfine : 16 * (d + 1) ≤ sphereGridScale r)
    {Q : SphereGridCell (d + 1)}
    (hQ : SphereGridAdmissible r Q) :
    ∃ j : Fin (d + 1),
      sphereGridScale r ≤
        16 * (d + 1) * sphereGridNearAbs (Q j) := by
  by_contra hnone
  push Not at hnone
  let P : ℝ := sphereGridScale r
  let m : ℝ := d + 1
  have hP : 0 < P := by
    dsimp [P, sphereGridScale]
    positivity
  have hm : 1 ≤ m := by
    dsimp [m]
    have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [hd']
  have hden : 0 < 8 * m := by positivity
  have hbound (j : Fin (d + 1)) :
      ((sphereGridNearAbs (Q j) + 1 : ℕ) : ℝ) ≤ P / (8 * m) := by
    have hj := hnone j
    have hcast :
        16 * m * (sphereGridNearAbs (Q j) : ℝ) < P := by
      dsimp only [m, P]
      exact_mod_cast hj
    have hfcast : 16 * m ≤ P := by
      dsimp only [m, P]
      exact_mod_cast hfine
    apply (le_div_iff₀ hden).2
    push_cast
    nlinarith only [hcast, hfcast]
  have hsum : (sphereGridMaxSquare Q : ℝ) ≤
      m * (P / (8 * m)) ^ 2 := by
    simp only [sphereGridMaxSquare, Nat.cast_sum, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]
    calc
      ∑ j : Fin (d + 1), ((sphereGridNearAbs (Q j) : ℝ) + 1) ^ 2 ≤
          ∑ _j : Fin (d + 1), (P / (8 * m)) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hj : ((sphereGridNearAbs (Q j) : ℝ) + 1) ≤
            P / (8 * m) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hbound j
        have hprod : 0 ≤
            (P / (8 * m) - ((sphereGridNearAbs (Q j) : ℝ) + 1)) *
              (P / (8 * m) + ((sphereGridNearAbs (Q j) : ℝ) + 1)) :=
          mul_nonneg (sub_nonneg.mpr hj) (by positivity)
        nlinarith only [hprod]
      _ = m * (P / (8 * m)) ^ 2 := by
        simp [m]
  have hmax : P ^ 2 ≤ (sphereGridMaxSquare Q : ℝ) := by
    dsimp only [P]
    exact_mod_cast hQ.2
  have hvalue : m * (P / (8 * m)) ^ 2 = P ^ 2 / (64 * m) := by
    have hnonzero : 8 * m ≠ 0 := ne_of_gt hden
    have hmnonzero : m ≠ 0 := by positivity
    field_simp
    ring
  have hsmall : P ^ 2 / (64 * m) < P ^ 2 := by
    have hfactor : (1 : ℝ) < 64 * m := by linarith only [hm]
    have hprod := mul_lt_mul_of_pos_left hfactor (sq_pos_of_pos hP)
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 64 * m)).2
    nlinarith only [hprod]
  have hcontra : P ^ 2 ≤ P ^ 2 / (64 * m) := by
    calc
      _ ≤ (sphereGridMaxSquare Q : ℝ) := hmax
      _ ≤ m * (P / (8 * m)) ^ 2 := hsum
      _ = _ := hvalue
  exact (not_le_of_gt hsmall) hcontra

/-- The other `d` coordinates of a charted box determine the
near-distance of the chart coordinate up to a bounded number of
possibilities.  The constant depends only on `d`.
Lutz--Stull, Theorem 4.4, coordinate-chart packing estimate. -/
private theorem sphereGrid_annular_difference
    (m P a b : ℝ)
    (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hlarge : P ≤ 16 * m * b)
    (hdiff : b ^ 2 - (a + 1) ^ 2 ≤
      (m - 1) * (2 * P + 1)) :
    b - a ≤ 64 * m ^ 2 + 4 := by
  by_contra h
  have hg : 64 * m ^ 2 + 4 < b - a := lt_of_not_ge h
  have hdpos : 0 ≤ m - 1 := sub_nonneg.mpr hm
  have hmul := mul_le_mul_of_nonneg_left hlarge
    (show (0 : ℝ) ≤ 2 * (m - 1) by positivity)
  have hupper :
      (m - 1) * (2 * P + 1) ≤
        32 * m * (m - 1) * b + (m - 1) := by
    nlinarith only [hmul]
  have hfactor : 0 ≤ (b - a - 1) * (a + 1) := by
    apply mul_nonneg
    · have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
      linarith only [hg, hm2]
    · linarith only [ha]
  have hsquare :
      (b - a - 1) * b ≤ b ^ 2 - (a + 1) ^ 2 := by
    nlinarith only [hfactor]
  have hmb : m ≤ m * b := by
    have hh := mul_le_mul_of_nonneg_left hb
      (show (0 : ℝ) ≤ m by linarith only [hm])
    nlinarith only [hh]
  have hmmb : m * b ≤ m ^ 2 * b := by
    have h := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ m * b)
    nlinarith only [h]
  have hrest : m - 1 ≤ m ^ 2 * b := by
    linarith only [hmb, hmmb]
  have hmain :
      32 * m * (m - 1) * b ≤ 32 * m ^ 2 * b := by
    have h := mul_le_mul_of_nonneg_left (show m - 1 ≤ m by linarith)
      (show 0 ≤ 32 * m * b by positivity)
    nlinarith only [h]
  have htotal :
      (m - 1) * (2 * P + 1) ≤ 33 * m ^ 2 * b := by
    linarith only [hupper, hmain, hrest]
  have hcoeff : 33 * m ^ 2 ≤ 64 * m ^ 2 + 3 := by
    nlinarith only [sq_nonneg m]
  have hcoeffB := mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ b by linarith only [hb])
  have hgapB := mul_lt_mul_of_pos_right hg
    (show 0 < b by linarith only [hb])
  have hstrict : 33 * m ^ 2 * b < (b - a - 1) * b := by
    nlinarith only [hcoeffB, hgapB, hb]
  linarith only [hstrict, hsquare, hdiff, htotal]

/-- At a sufficiently large chart coordinate, fixing the remaining
integer coordinates leaves bounded freedom in the near-distance.
Lutz–Stull, Theorem 4.4, coordinate chart packing. -/
theorem sphereGrid_chart_fiber_width (d r : ℕ)
    {Q T : SphereGridCell (d + 1)} (j : Fin (d + 1))
    (hQ : SphereGridAdmissible r Q)
    (hT : SphereGridAdmissible r T)
    (hjQ : sphereGridScale r ≤
      16 * (d + 1) * sphereGridNearAbs (Q j))
    (hjT : sphereGridScale r ≤
      16 * (d + 1) * sphereGridNearAbs (T j))
    (hother : ∀ k : Fin d, Q (j.succAbove k) = T (j.succAbove k)) :
    Int.natAbs
      ((sphereGridNearAbs (Q j) : ℤ) -
        (sphereGridNearAbs (T j) : ℤ)) ≤
      64 * (d + 1) ^ 2 + 4 := by
  let P := sphereGridScale r
  let a := sphereGridNearAbs (Q j)
  let b := sphereGridNearAbs (T j)
  let SQ : ℕ := ∑ k : Fin d, sphereGridNearAbs (Q (j.succAbove k)) ^ 2
  let UQ : ℕ := ∑ k : Fin d, (sphereGridNearAbs (Q (j.succAbove k)) + 1) ^ 2
  have hSQ : SQ =
      ∑ k : Fin d, sphereGridNearAbs (T (j.succAbove k)) ^ 2 := by
    dsimp only [SQ]
    apply Finset.sum_congr rfl
    intro k _
    rw [hother k]
  have hUQ : UQ =
      ∑ k : Fin d, (sphereGridNearAbs (T (j.succAbove k)) + 1) ^ 2 := by
    dsimp only [UQ]
    apply Finset.sum_congr rfl
    intro k _
    rw [hother k]
  have hminQ : a ^ 2 + SQ = sphereGridMinSquare Q := by
    simpa only [a, SQ, sphereGridMinSquare] using
      (Fin.sum_univ_succAbove
        (fun i : Fin (d + 1) => sphereGridNearAbs (Q i) ^ 2) j).symm
  have hmaxQ : (a + 1) ^ 2 + UQ = sphereGridMaxSquare Q := by
    simpa only [a, UQ, sphereGridMaxSquare] using
      (Fin.sum_univ_succAbove
        (fun i : Fin (d + 1) => (sphereGridNearAbs (Q i) + 1) ^ 2) j).symm
  have hminT : b ^ 2 + SQ = sphereGridMinSquare T := by
    rw [hSQ]
    simpa only [b, sphereGridMinSquare] using
      (Fin.sum_univ_succAbove
        (fun i : Fin (d + 1) => sphereGridNearAbs (T i) ^ 2) j).symm
  have hmaxT : (b + 1) ^ 2 + UQ = sphereGridMaxSquare T := by
    rw [hUQ]
    simpa only [b, sphereGridMaxSquare] using
      (Fin.sum_univ_succAbove
        (fun i : Fin (d + 1) => (sphereGridNearAbs (T i) + 1) ^ 2) j).symm
  have hcoordQ (i : Fin (d + 1)) :
      sphereGridNearAbs (Q i) ≤ P :=
    sphereGridNearAbs_le_scale hQ i
  have hgap :
      (UQ : ℝ) - (SQ : ℝ) ≤
        (d : ℝ) * (2 * (P : ℝ) + 1) := by
    dsimp only [UQ, SQ]
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc
      (∑ k : Fin d, ((sphereGridNearAbs (Q (j.succAbove k)) : ℝ) + 1) ^ 2) -
          ∑ k : Fin d, (sphereGridNearAbs (Q (j.succAbove k)) : ℝ) ^ 2 =
        ∑ k : Fin d, (2 * (sphereGridNearAbs (Q (j.succAbove k)) : ℝ) + 1) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ ∑ _k : Fin d, (2 * (P : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro k _
        have hk := hcoordQ (j.succAbove k)
        exact_mod_cast (show
          2 * sphereGridNearAbs (Q (j.succAbove k)) + 1 ≤
          2 * P + 1 by omega)
      _ = (d : ℝ) * (2 * (P : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hQa : (a : ℝ) ^ 2 + (SQ : ℝ) ≤ (P : ℝ) ^ 2 := by
    exact_mod_cast hminQ.le.trans hQ.1
  have hQb : (P : ℝ) ^ 2 ≤ ((a : ℝ) + 1) ^ 2 + (UQ : ℝ) := by
    exact_mod_cast hQ.2.trans_eq hmaxQ.symm
  have hTa : (b : ℝ) ^ 2 + (SQ : ℝ) ≤ (P : ℝ) ^ 2 := by
    exact_mod_cast hminT.le.trans hT.1
  have hTb : (P : ℝ) ^ 2 ≤ ((b : ℝ) + 1) ^ 2 + (UQ : ℝ) := by
    exact_mod_cast hT.2.trans_eq hmaxT.symm
  have hm : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have hdc : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [hdc]
  have hPpos : (0 : ℝ) < P := by
    dsimp [P, sphereGridScale]
    positivity
  have hlargeA : (P : ℝ) ≤
      16 * ((d : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hjQ
  have hlargeB : (P : ℝ) ≤
      16 * ((d : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hjT
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
    have han : 0 < a := by
      by_contra hn
      have hz : a = 0 := Nat.eq_zero_of_not_pos hn
      rw [hz] at hlargeA
      simp only [Nat.cast_zero, mul_zero] at hlargeA
      exact (not_le_of_gt hPpos) hlargeA
    exact_mod_cast han
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
    have hbn : 0 < b := by
      by_contra hn
      have hz : b = 0 := Nat.eq_zero_of_not_pos hn
      rw [hz] at hlargeB
      simp only [Nat.cast_zero, mul_zero] at hlargeB
      exact (not_le_of_gt hPpos) hlargeB
    exact_mod_cast hbn
  have hQdiff :
      (a : ℝ) ^ 2 - ((b : ℝ) + 1) ^ 2 ≤
        (d : ℝ) * (2 * (P : ℝ) + 1) := by
    linarith only [hQa, hTb, hgap]
  have hTdiff :
      (b : ℝ) ^ 2 - ((a : ℝ) + 1) ^ 2 ≤
        (d : ℝ) * (2 * (P : ℝ) + 1) := by
    linarith only [hTa, hQb, hgap]
  let W := 64 * (d + 1) ^ 2 + 4
  by_cases hle : a ≤ b
  · have hreal : (b : ℝ) - (a : ℝ) ≤ (W : ℝ) := by
      have h := sphereGrid_annular_difference
        ((d : ℝ) + 1) (P : ℝ) (a : ℝ) (b : ℝ)
        hm (by positivity) hb1 hlargeB
        (by convert hTdiff using 1; ring)
      simpa only [W, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_one, Nat.cast_ofNat] using h
    have hnat : b - a ≤ W := by
      have hc : ((b - a : ℕ) : ℝ) ≤ (W : ℝ) := by
        simpa only [Nat.cast_sub hle] using hreal
      exact_mod_cast hc
    change Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ W
    rw [Int.natAbs_natCast_sub_natCast_of_le hle]
    exact hnat
  · have hba : b ≤ a := Nat.le_of_not_ge hle
    have hreal : (a : ℝ) - (b : ℝ) ≤ (W : ℝ) := by
      have h := sphereGrid_annular_difference
        ((d : ℝ) + 1) (P : ℝ) (b : ℝ) (a : ℝ)
        hm (by positivity) ha1 hlargeA
        (by convert hQdiff using 1; ring)
      simpa only [W, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_one, Nat.cast_ofNat] using h
    have hnat : a - b ≤ W := by
      have hc : ((a - b : ℕ) : ℝ) ≤ (W : ℝ) := by
        simpa only [Nat.cast_sub hba] using hreal
      exact_mod_cast hc
    change Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ W
    rw [Int.natAbs_natCast_sub_natCast_of_ge hba]
    exact hnat

/-- Dimension-dependent width used in the chart encoding.
Lutz--Stull, Theorem 4.4, sphere packing estimate. -/
def sphereGridFiberWidth (d : ℕ) : ℕ :=
  2 * (64 * (d + 1) ^ 2 + 4) + 1

private abbrev sphereGridChartKey (d r : ℕ) :=
  Fin (d + 1) × Bool ×
    (Fin d → (Bool × Fin (sphereGridScale r + 1))) ×
      Fin (sphereGridFiberWidth d)

private noncomputable def sphereGridChartIndex
    (d r : ℕ) (hd : 0 < d)
    (hfine : 16 * (d + 1) ≤ sphereGridScale r)
    (Q : SphereGridCell (d + 1)) :
    Fin (d + 1) := by
  classical
  exact if hQ : SphereGridAdmissible r Q then
    Classical.choose (sphereGrid_exists_large_coordinate d r hd hfine hQ)
  else 0

private noncomputable def sphereGridChartKeyOf
    (d r : ℕ) (hd : 0 < d)
    (hfine : 16 * (d + 1) ≤ sphereGridScale r)
    (Q : SphereGridCell (d + 1)) :
    sphereGridChartKey d r := by
  let j := sphereGridChartIndex d r hd hfine Q
  let other : Fin d → (Bool × Fin (sphereGridScale r + 1)) :=
    fun k =>
      (sphereGridNonnegative (Q (j.succAbove k)),
        Fin.ofNat (sphereGridScale r + 1)
          (sphereGridNearAbs (Q (j.succAbove k))))
  exact
    (j, sphereGridNonnegative (Q j), other,
      ⟨sphereGridNearAbs (Q j) % sphereGridFiberWidth d,
        Nat.mod_lt _ (by unfold sphereGridFiberWidth; omega)⟩)

/-- The chart coordinate, other signed coordinates, and a residue of
the remaining near-distance determine an admissible sphere cell.
Lutz–Stull, Theorem 4.4, finite chart encoding. -/
private theorem sphereGridChartKeyOf_injective
    (d r : ℕ) (hd : 0 < d)
    (hfine : 16 * (d + 1) ≤ sphereGridScale r) :
    Set.InjOn (sphereGridChartKeyOf d r hd hfine)
      (sphereGridCells (d + 1) r) := by
  classical
  intro Q hQ T hT hkey
  have hQa := mem_sphereGridCells.mp hQ
  have hTa := mem_sphereGridCells.mp hT
  let j := sphereGridChartIndex d r hd hfine Q
  have hj : j = sphereGridChartIndex d r hd hfine T := by
    have hh := congrArg (fun z : sphereGridChartKey d r => z.1) hkey
    simpa only [sphereGridChartKeyOf, j] using hh
  have hjQ : sphereGridScale r ≤
      16 * (d + 1) * sphereGridNearAbs (Q j) := by
    dsimp only [j, sphereGridChartIndex]
    rw [dite_eq_left hQa]
    exact Classical.choose_spec
      (sphereGrid_exists_large_coordinate d r hd hfine hQa)
  have hjT : sphereGridScale r ≤
      16 * (d + 1) * sphereGridNearAbs (T j) := by
    have hh : sphereGridScale r ≤
        16 * (d + 1) *
          sphereGridNearAbs (T (sphereGridChartIndex d r hd hfine T)) := by
      dsimp only [sphereGridChartIndex]
      rw [dite_eq_left hTa]
      exact Classical.choose_spec
        (sphereGrid_exists_large_coordinate d r hd hfine hTa)
    rw [← hj] at hh
    exact hh
  have hsign :
      sphereGridNonnegative (Q j) = sphereGridNonnegative (T j) := by
    have hh := congrArg (fun z : sphereGridChartKey d r => z.2.1) hkey
    simpa only [sphereGridChartKeyOf, j, ← hj] using hh
  have hother :
      ∀ k : Fin d, Q (j.succAbove k) = T (j.succAbove k) := by
    intro k
    have hk := congrArg (fun z : sphereGridChartKey d r => z.2.2.1 k) hkey
    have hs :
        sphereGridNonnegative (Q (j.succAbove k)) =
          sphereGridNonnegative (T (j.succAbove k)) := by
      have hh := congrArg Prod.fst hk
      simpa only [sphereGridChartKeyOf, j, ← hj] using hh
    have hv :
        sphereGridNearAbs (Q (j.succAbove k)) =
          sphereGridNearAbs (T (j.succAbove k)) := by
      have hh := congrArg (fun z : Bool × Fin (sphereGridScale r + 1) =>
        z.2.val) hk
      have hQlt := sphereGridNearAbs_le_scale hQa (j.succAbove k)
      have hTlt := sphereGridNearAbs_le_scale hTa (j.succAbove k)
      have hQl : sphereGridNearAbs (Q (j.succAbove k)) <
          sphereGridScale r + 1 := by omega
      have hTl : sphereGridNearAbs (T (j.succAbove k)) <
          sphereGridScale r + 1 := by omega
      simpa only [sphereGridChartKeyOf, j, ← hj, Fin.val_ofNat,
        Nat.mod_eq_of_lt hQl, Nat.mod_eq_of_lt hTl] using hh
    calc
      Q (j.succAbove k) =
          sphereGridSignedOfNear
            (sphereGridNonnegative (Q (j.succAbove k)))
            (sphereGridNearAbs (Q (j.succAbove k))) :=
        (sphereGridSignedOfNear_eq _).symm
      _ = sphereGridSignedOfNear
            (sphereGridNonnegative (T (j.succAbove k)))
            (sphereGridNearAbs (T (j.succAbove k))) := by rw [hs, hv]
      _ = T (j.succAbove k) := sphereGridSignedOfNear_eq _
  have hwidth := sphereGrid_chart_fiber_width d r j
    hQa hTa hjQ hjT hother
  have hnear :
      sphereGridNearAbs (Q j) = sphereGridNearAbs (T j) := by
    let a := sphereGridNearAbs (Q j)
    let b := sphereGridNearAbs (T j)
    let B := 64 * (d + 1) ^ 2 + 4
    let W := sphereGridFiberWidth d
    have hW : W = 2 * B + 1 := by rfl
    have hdiam : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ B := hwidth
    have hmod : Nat.ModEq W a b := by
      change a % W = b % W
      have hh := congrArg (fun z : sphereGridChartKey d r => z.2.2.2.val) hkey
      simpa only [sphereGridChartKeyOf, a, b, W, j, ← hj] using hh
    have hab : a < b + W := by
      rw [hW]
      omega
    have hba : b < a + W := by
      rw [hW]
      omega
    exact (Nat.ModEq.le_of_lt_add hmod hab).antisymm
      (Nat.ModEq.le_of_lt_add hmod.symm hba)
  apply funext
  intro i
  by_cases hi : i = j
  · subst i
    calc
      Q j = sphereGridSignedOfNear (sphereGridNonnegative (Q j))
          (sphereGridNearAbs (Q j)) := (sphereGridSignedOfNear_eq _).symm
      _ = sphereGridSignedOfNear (sphereGridNonnegative (T j))
          (sphereGridNearAbs (T j)) := by rw [hsign, hnear]
      _ = T j := sphereGridSignedOfNear_eq _
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi
    rw [← hk]
    exact hother k

/-- Explicit dimension-dependent cardinality constant for the closed-box
sphere family.  Lutz--Stull, Theorem 4.4, sphere packing estimate. -/
def sphereGridCountingConstant (d : ℕ) : ℕ :=
  16 * (d + 1) * 4 ^ (d + 1) +
    (d + 1) * 2 * sphereGridFiberWidth d * 4 ^ d + 1

/-- The number of scale-`r` closed dyadic boxes passing the sphere
shell test in ambient dimension `d+1` is at most
`C_d * 2^(d*r)`.  This is the codimension-one counting estimate
used for Lutz--Stull, Theorem 4.4. -/
theorem sphereGridCells_card_le (d r : ℕ) (hd : 0 < d) :
    (sphereGridCells (d + 1) r).card ≤
      sphereGridCountingConstant d * 2 ^ (d * r) := by
  classical
  let P := sphereGridScale r
  have hPpos : 1 ≤ P := by
    dsimp only [P, sphereGridScale]
    have hpow : 0 < (2 : ℕ) ^ r := pow_pos (by decide) r
    omega
  by_cases hfine : 16 * (d + 1) ≤ P
  · have hinj := sphereGridChartKeyOf_injective d r hd hfine
    have hcard :
        (sphereGridCells (d + 1) r).card ≤
          Fintype.card (sphereGridChartKey d r) :=
      Finset.card_le_card_of_injOn
        (sphereGridChartKeyOf d r hd hfine)
        (fun _ _ => Finset.mem_univ _) hinj
    have hkey :
        Fintype.card (sphereGridChartKey d r) =
          (d + 1) * 2 * (2 * (P + 1)) ^ d *
            sphereGridFiberWidth d := by
      simp only [sphereGridChartKey, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      dsimp only [P]
      ring
    have hcoord : 2 * (P + 1) ≤ 4 * P := by omega
    have hcoef :
        (d + 1) * 2 * sphereGridFiberWidth d * 4 ^ d ≤
          sphereGridCountingConstant d := by
      unfold sphereGridCountingConstant
      omega
    have hpower : (P : ℕ) ^ d = 2 ^ (d * r) := by
      dsimp only [P, sphereGridScale]
      calc
        (2 ^ r) ^ d = 2 ^ (r * d) := by rw [pow_mul]
        _ = 2 ^ (d * r) := by rw [Nat.mul_comm r d]
    calc
      (sphereGridCells (d + 1) r).card ≤
          Fintype.card (sphereGridChartKey d r) := hcard
      _ = (d + 1) * 2 * (2 * (P + 1)) ^ d *
          sphereGridFiberWidth d := hkey
      _ ≤ (d + 1) * 2 * (4 * P) ^ d *
          sphereGridFiberWidth d := by gcongr
      _ = ((d + 1) * 2 * sphereGridFiberWidth d * 4 ^ d) *
          P ^ d := by rw [mul_pow]; ring
      _ = ((d + 1) * 2 * sphereGridFiberWidth d * 4 ^ d) *
          2 ^ (d * r) := by rw [hpower]
      _ ≤ sphereGridCountingConstant d * 2 ^ (d * r) :=
        Nat.mul_le_mul_right _ hcoef
  · have hbox :
        (sphereGridCells (d + 1) r).card ≤
          (2 * P + 2) ^ (d + 1) := by
      have hsub :
          sphereGridCells (d + 1) r ⊆
            Fintype.piFinset
              (fun _ : Fin (d + 1) => sphereGridCoordinateRange r) := by
        intro Q hQ
        change Q ∈ (Fintype.piFinset
          (fun _ : Fin (d + 1) => sphereGridCoordinateRange r)).filter
            (SphereGridAdmissible r) at hQ
        exact (Finset.mem_filter.mp hQ).1
      calc
        (sphereGridCells (d + 1) r).card ≤
            (Fintype.piFinset
              (fun _ : Fin (d + 1) => sphereGridCoordinateRange r)).card :=
          Finset.card_le_card hsub
        _ = (2 * P + 2) ^ (d + 1) := by
          simp [sphereGridCoordinateRange, P, Int.card_Icc]; omega
    have hsmall : P < 16 * (d + 1) := Nat.lt_of_not_ge hfine
    have hfour : 2 * P + 2 ≤ 4 * P := by omega
    have hcoef :
        16 * (d + 1) * 4 ^ (d + 1) ≤
          sphereGridCountingConstant d := by
      unfold sphereGridCountingConstant
      omega
    have hpower : P ^ d = 2 ^ (d * r) := by
      dsimp only [P, sphereGridScale]
      calc
        (2 ^ r) ^ d = 2 ^ (r * d) := by rw [pow_mul]
        _ = 2 ^ (d * r) := by rw [Nat.mul_comm r d]
    calc
      (sphereGridCells (d + 1) r).card ≤
          (2 * P + 2) ^ (d + 1) := hbox
      _ ≤ (4 * P) ^ (d + 1) := Nat.pow_le_pow_left hfour _
      _ = 4 ^ (d + 1) * P ^ d * P := by
        rw [mul_pow, pow_succ]
        ring
      _ ≤ (16 * (d + 1) * 4 ^ (d + 1)) * P ^ d := by
        calc
          4 ^ (d + 1) * P ^ d * P =
              (4 ^ (d + 1) * P ^ d) * P := by ring
          _ ≤ (4 ^ (d + 1) * P ^ d) * (16 * (d + 1)) :=
            Nat.mul_le_mul_left _ hsmall.le
          _ = (16 * (d + 1) * 4 ^ (d + 1)) * P ^ d := by ring
      _ = (16 * (d + 1) * 4 ^ (d + 1)) * 2 ^ (d * r) := by rw [hpower]
      _ ≤ sphereGridCountingConstant d * 2 ^ (d * r) :=
        Nat.mul_le_mul_right _ hcoef

end Kolmogorov.PointToSet
