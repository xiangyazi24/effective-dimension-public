/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmTubeGeom
import EffectiveDimension.OuterMeasure.CutlerAtomicProbability
import EffectiveDimension.Projections.RadialLineCharts
import EffectiveDimension.Projections.RadialProjectionCells

/-!
# Separated columns on the global dyadic grid

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. Two distant columns
of points satisfy the dyadic ball bounds and the thin rectangle bound
for exponent one, with uniform atoms. Their radial images lie in one
ball of radius below the dyadic scale. This concerns the global grid
interpretation of Section 2.1.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The number of representatives lying in a given set. -/
def dyadicRepresentativeCount (P : Finset PlanePoint) (A : Set PlanePoint) : ℕ := by
  classical
  exact (P.filter fun y => y ∈ A).card

/-- The number of atoms in a closed strip of half-width `r` through the
pin, when `e` is a unit direction vector. -/
def radialStripCount (Y : Finset PlanePoint) (x e : PlanePoint) (r : ℝ) : ℕ :=
  dyadicRepresentativeCount Y {y | |planeCross (y - x) e| ≤ r}

/-- The uniform atomic law on a finite family of cell representatives. -/
def dyadicRepresentativeMeasure (P : Finset PlanePoint) : Measure PlanePoint :=
  weightedDiracProbability (fun j : P => (j : PlanePoint)) (fun _ => 1)

private theorem representativeWeight_total (P : Finset PlanePoint) :
    (∑' _ : P, (1 : ℝ≥0∞)) = P.card := by
  calc
    _ = ∑ _j ∈ P, (1 : ℝ≥0∞) := Finset.tsum_subtype' P (fun _ => (1 : ℝ≥0∞))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The mass of a measurable set is its fraction of the representatives. -/
theorem dyadicRepresentativeMeasure_apply (P : Finset PlanePoint) {A : Set PlanePoint}
    (hA : MeasurableSet A) :
    dyadicRepresentativeMeasure P A =
      (dyadicRepresentativeCount P A : ℝ≥0∞) / (P.card : ℝ≥0∞) := by
  classical
  have hcount :
      (∑' j : P, ((fun k : P => (k : PlanePoint)) ⁻¹' A).indicator
        (fun _ => (1 : ℝ≥0∞)) j) = dyadicRepresentativeCount P A := by
    change (∑' j : P, if (j : PlanePoint) ∈ A then (1 : ℝ≥0∞) else 0) = _
    calc
      _ = ∑ y ∈ P, if y ∈ A then (1 : ℝ≥0∞) else 0 :=
        Finset.tsum_subtype' P (fun y => if y ∈ A then (1 : ℝ≥0∞) else 0)
      _ = _ := Finset.sum_boole (R := ℝ≥0∞) (fun y : PlanePoint => y ∈ A) P
  unfold dyadicRepresentativeMeasure
  rw [weightedDiracProbability_apply _ _ hA, representativeWeight_total P, hcount]
  rw [div_eq_mul_inv, mul_comm]

/-- A nonempty set of representatives gives a probability measure. -/
theorem dyadicRepresentativeMeasure_isProbability {P : Finset PlanePoint} (hP : P.Nonempty) :
    IsProbabilityMeasure (dyadicRepresentativeMeasure P) := by
  unfold dyadicRepresentativeMeasure
  apply weightedDiracProbability_isProbability
  · rw [representativeWeight_total]
    exact_mod_cast hP.card_pos.ne'
  · rw [representativeWeight_total]
    exact ENNReal.natCast_ne_top P.card

private theorem dyadicRepresentativeMeasure_carrier {P : Finset PlanePoint} (hP : P.Nonempty) :
    dyadicRepresentativeMeasure P (P : Set PlanePoint) = 1 := by
  have hzero : (∑' _ : P, (1 : ℝ≥0∞)) ≠ 0 := by
    rw [representativeWeight_total]
    exact_mod_cast hP.card_pos.ne'
  have htop : (∑' _ : P, (1 : ℝ≥0∞)) ≠ ⊤ := by
    rw [representativeWeight_total]
    exact ENNReal.natCast_ne_top P.card
  exact weightedDiracProbability_apply_eq_one_of_mem (fun j : P => (j : PlanePoint))
    (fun _ => 1) hzero htop P.finite_toSet.measurableSet (fun j => j.property)

private def columnPoint (a : ℝ) (i : ℕ) : PlanePoint :=
  lineParameters a (8 * (i : ℝ))

private def column (N : ℕ) (a : ℝ) : Finset PlanePoint :=
  (Finset.range N).image (columnPoint a)

private theorem columnPoint_mem {N i : ℕ} {a : ℝ} (hi : i < N) :
    columnPoint a i ∈ column N a :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

private theorem columnPoint_membership {N : ℕ} {a : ℝ} {x : PlanePoint} (hx : x ∈ column N a) :
    ∃ i < N, columnPoint a i = x := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hx
  exact ⟨i, Finset.mem_range.mp hi, he⟩

private theorem columnPoint_gap {i j : ℕ} (hij : i ≠ j) :
    (8 : ℝ) ≤ |8 * (i : ℝ) - 8 * (j : ℝ)| := by
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    rw [abs_of_nonpos (by linarith only [hh])]
    linarith only [hh]
  · have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hji
    rw [abs_of_nonneg (by linarith only [hh])]
    linarith only [hh]

private theorem columnPoint_gap_upper {N i j : ℕ} (hi : i < N) (hj : j < N) :
    |8 * (j : ℝ) - 8 * (i : ℝ)| ≤ 8 * (N : ℝ) := by
  have hi' : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.le
  have hj' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.le
  rw [abs_le]
  constructor
  · linarith only [hi', Nat.cast_nonneg (α := ℝ) j]
  · linarith only [hj', Nat.cast_nonneg (α := ℝ) i]

private theorem columnPoint_inj (a : ℝ) : Function.Injective (columnPoint a) := by
  intro i j he
  have hh : 8 * (i : ℝ) = 8 * (j : ℝ) := by
    simpa only [columnPoint, lineParameters_one] using congrArg (fun z : PlanePoint => z 1) he
  have hij : (i : ℝ) = (j : ℝ) := by linarith only [hh]
  exact_mod_cast hij

private theorem column_card (N : ℕ) (a : ℝ) : (column N a).card = N := by
  rw [column, Finset.card_image_of_injective _ (columnPoint_inj a), Finset.card_range]

private theorem separation_side_le_one (n : ℕ) : FrostmanDyadic.side n ≤ 1 := by
  unfold FrostmanDyadic.side
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem separation_side_mul (n : ℕ) :
    FrostmanDyadic.side n * (((2 : ℕ) ^ n : ℕ) : ℝ) = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, FrostmanDyadic.side, ← mul_pow]
  norm_num

private theorem columnLabel_inj (n : ℕ) (a : ℝ) :
    Function.Injective (fun i : ℕ => dyadicPointLabel n (columnPoint a i)) := by
  intro i j h
  have he : FrostmanDyadic.coord n (columnPoint a i) 1 =
      FrostmanDyadic.coord n (columnPoint a j) 1 := congrArg Prod.snd h
  obtain ⟨hil, hiu⟩ := FrostmanDyadic.coord_interval n (columnPoint a i) 1
  obtain ⟨hjl, hju⟩ := FrostmanDyadic.coord_interval n (columnPoint a j) 1
  rw [← he] at hjl hju
  simp only [columnPoint, lineParameters_one, add_mul, one_mul] at hil hiu hjl hju
  by_cases hij : i = j
  · exact hij
  · have hgap := columnPoint_gap hij
    have hclose : |8 * (i : ℝ) - 8 * (j : ℝ)| ≤ FrostmanDyadic.side n := by
      rw [abs_le]
      constructor <;> linarith only [hil, hiu, hjl, hju]
    linarith only [hgap, hclose, separation_side_le_one n]

private theorem column_cell_card (n N : ℕ) (a : ℝ) :
    dyadicPointCount n (column N a) = N := by
  unfold dyadicPointCount dyadicPointCells column
  rw [Finset.image_image]
  exact (Finset.card_image_of_injective (Finset.range N) (columnLabel_inj n a)).trans
    (Finset.card_range N)

private theorem column_ball_count_le_one (n N : ℕ) (a : ℝ) (v : PlanePoint)
    {r : ℝ} (hr : r ≤ 1) : dyadicBallPointCount n (column N a) v r ≤ 1 := by
  classical
  unfold dyadicBallPointCount
  refine (dyadicPointCount_le_card _ _).trans (Finset.card_le_one.mpr ?_)
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := columnPoint_membership (Finset.mem_filter.mp hx).1
  obtain ⟨j, _, rfl⟩ := columnPoint_membership (Finset.mem_filter.mp hy).1
  by_cases hij : i = j
  · rw [hij]
  · exfalso
    have hxi := Metric.mem_ball.mp (Finset.mem_filter.mp hx).2
    have hyj := Metric.mem_ball.mp (Finset.mem_filter.mp hy).2
    have hd : dist (columnPoint a i) (columnPoint a j) < r + r := by
      exact (dist_triangle _ v _).trans_lt (add_lt_add hxi (by rwa [dist_comm]))
    have hcoord : |8 * (i : ℝ) - 8 * (j : ℝ)| ≤
        dist (columnPoint a i) (columnPoint a j) := by
      simpa only [columnPoint, lineParameters_one] using
        (FrostmanDyadic.coord_distance_le (columnPoint a i) (columnPoint a j) 1)
    linarith only [columnPoint_gap hij, hcoord, hd, hr]

private theorem separation_scale_factor_ge_one (n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    1 ≤ FrostmanDyadic.side n ^ (-η) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (FrostmanDyadic.side_pos n)
    (separation_side_le_one n) (neg_nonpos.mpr hη)

private theorem separation_scale_bound (n : ℕ) {η r : ℝ} (hη : 0 ≤ η)
    (hr : FrostmanDyadic.side n ≤ r) :
    1 ≤ FrostmanDyadic.side n ^ (-η) * r * (((2 : ℕ) ^ n : ℕ) : ℝ) := by
  have h : 1 ≤ r * (((2 : ℕ) ^ n : ℕ) : ℝ) := by
    rw [← separation_side_mul n]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  rw [mul_assoc]
  exact h.trans (le_mul_of_one_le_left (zero_le_one.trans h) (separation_scale_factor_ge_one n hη))

private theorem column_ball_bound (n : ℕ) (a : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    IsDyadicBallNonconcentrated n 1 (FrostmanDyadic.side n ^ (-η)) (column (2 ^ n) a) := by
  refine ⟨⟨columnPoint a 0, columnPoint_mem (Nat.pow_pos (by norm_num))⟩, ?_⟩
  intro v r hδ hr
  rw [Real.rpow_one, column_cell_card]
  have h : (dyadicBallPointCount n (column (2 ^ n) a) v r : ℝ) ≤ 1 := by
    exact_mod_cast column_ball_count_le_one n (2 ^ n) a v hr
  exact h.trans (separation_scale_bound n hη hδ)

private def columnDistance (N : ℕ) : ℝ := 32 * (N : ℝ) ^ 2

private theorem columnDistance_pos {N : ℕ} (hN : 0 < N) : 0 < columnDistance N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold columnDistance
  positivity

private theorem columnDistance_half_large {N : ℕ} (hN : 0 < N) :
    1 + 8 * (N : ℝ) < columnDistance N / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNN : (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN1 (Nat.cast_nonneg N)
  unfold columnDistance
  nlinarith only [hN1, hNN]

private theorem column_strip_unique {N i j k : ℕ} (hi : i < N) (hj : j < N)
    (e : PlanePoint) (he : ‖e‖ = 1) {r : ℝ} (hr : r ≤ 1)
    (hij : |planeCross (columnPoint (columnDistance N) j - columnPoint 0 i) e| ≤ r)
    (hik : |planeCross (columnPoint (columnDistance N) k - columnPoint 0 i) e| ≤ r) :
    j = k := by
  by_cases hjk : j = k
  · exact hjk
  · exfalso
    let D := columnDistance N
    let u : ℝ := 8 * (j : ℝ) - 8 * (i : ℝ)
    let v : ℝ := 8 * (k : ℝ) - 8 * (i : ℝ)
    have hu : |D * e 1 - u * e 0| ≤ r := by
      simpa only [planeCross, PiLp.sub_apply, columnPoint, lineParameters_zero,
        lineParameters_one, sub_zero] using hij
    have hv : |D * e 1 - v * e 0| ≤ r := by
      simpa only [planeCross, PiLp.sub_apply, columnPoint, lineParameters_zero,
        lineParameters_one, sub_zero] using hik
    have hdiff : |(8 * (j : ℝ) - 8 * (k : ℝ)) * e 0| ≤ 2 := by
      have hh :
          (8 * (j : ℝ) - 8 * (k : ℝ)) * e 0 =
            (D * e 1 - v * e 0) - (D * e 1 - u * e 0) := by
        dsimp only [u, v]
        ring
      rw [hh]
      exact (abs_sub _ _).trans (by linarith only [hu, hv, hr])
    rw [abs_mul] at hdiff
    have he0 : |e 0| ≤ 1 / 4 := by
      have h := (mul_le_mul_of_nonneg_right (columnPoint_gap hjk) (abs_nonneg (e 0))).trans hdiff
      linarith only [h]
    have he1 : 1 / 2 ≤ |e 1| := by
      have hs : (e 0) ^ 2 + (e 1) ^ 2 = 1 := unit_coord_sq he
      have hs0 := pow_le_pow_left₀ (abs_nonneg (e 0)) he0 2
      rw [sq_abs] at hs0
      apply (sq_le_sq₀ (by norm_num) (abs_nonneg (e 1))).mp
      rw [sq_abs]
      nlinarith only [hs, hs0]
    have hu' : |u| ≤ 8 * (N : ℝ) := columnPoint_gap_upper hi hj
    have hN : 0 < N := (Nat.zero_le i).trans_lt hi
    have hD : 0 < D := columnDistance_pos hN
    have hbig : D / 2 ≤ 1 + 8 * (N : ℝ) := by
      calc
        D / 2 ≤ D * |e 1| := by
          rw [← mul_one_div]
          exact mul_le_mul_of_nonneg_left he1 hD.le
        _ = |D * e 1| := by rw [abs_mul, abs_of_pos hD]
        _ = |(D * e 1 - u * e 0) + u * e 0| := by rw [sub_add_cancel]
        _ ≤ |D * e 1 - u * e 0| + |u * e 0| := abs_add_le _ _
        _ ≤ 1 + 8 * (N : ℝ) := by
          apply add_le_add (hu.trans hr)
          rw [abs_mul]
          have he0' : |e 0| ≤ 1 := he0.trans (by norm_num)
          calc
            |u| * |e 0| ≤ |u| * 1 := mul_le_mul_of_nonneg_left he0' (abs_nonneg _)
            _ = |u| := mul_one _
            _ ≤ 8 * (N : ℝ) := hu'
    exact (not_le_of_gt (columnDistance_half_large hN)) hbig

private theorem column_strip_bound (n : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (x : PlanePoint) (hx : x ∈ column (2 ^ n) 0) (e : PlanePoint) (he : ‖e‖ = 1)
    (r : ℝ) (hδ : FrostmanDyadic.side n ≤ r) :
    (radialStripCount (column (2 ^ n) (columnDistance (2 ^ n))) x e r : ℝ) ≤
      FrostmanDyadic.side n ^ (-η) * r * (((2 : ℕ) ^ n : ℕ) : ℝ) := by
  classical
  by_cases hr : r ≤ 1
  · have hcount : radialStripCount (column (2 ^ n) (columnDistance (2 ^ n))) x e r ≤ 1 := by
      unfold radialStripCount dyadicRepresentativeCount
      refine Finset.card_le_one.mpr ?_
      obtain ⟨i, hi, rfl⟩ := columnPoint_membership hx
      intro y hy z hz
      obtain ⟨j, hj, rfl⟩ := columnPoint_membership (Finset.mem_filter.mp hy).1
      obtain ⟨k, _, rfl⟩ := columnPoint_membership (Finset.mem_filter.mp hz).1
      rw [column_strip_unique hi hj e he hr (Finset.mem_filter.mp hy).2
        (Finset.mem_filter.mp hz).2]
    exact (show (_ : ℝ) ≤ 1 by exact_mod_cast hcount).trans (separation_scale_bound n hη hδ)
  · have hc : radialStripCount (column (2 ^ n) (columnDistance (2 ^ n))) x e r ≤ 2 ^ n := by
      unfold radialStripCount dyadicRepresentativeCount
      exact (Finset.card_filter_le _ _).trans (column_card _ _).le
    have hC := separation_scale_factor_ge_one n hη
    have h1r : (1 : ℝ) ≤ r := le_of_lt (lt_of_not_ge hr)
    have h1 : 1 ≤ FrostmanDyadic.side n ^ (-η) * r := one_le_mul_of_one_le_of_one_le hC h1r
    exact (show (_ : ℝ) ≤ (((2 : ℕ) ^ n : ℕ) : ℝ) by exact_mod_cast hc).trans
      (le_mul_of_one_le_left (by positivity) h1)

private theorem column_direction_mem_ball (n : ℕ) {i j : ℕ}
    (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    pinnedRadialDirection (columnPoint 0 i) (columnPoint (columnDistance (2 ^ n)) j) ∈
      Metric.ball (radialSlopeDirection 0) (FrostmanDyadic.side n) := by
  let N : ℕ := 2 ^ n
  let D := columnDistance N
  let u : ℝ := 8 * (j : ℝ) - 8 * (i : ℝ)
  let w := columnPoint D j - columnPoint 0 i
  have hN : 0 < N := Nat.pow_pos (by norm_num)
  have hD := columnDistance_pos hN
  have hw0 : w 0 = D := by simp [w, columnPoint, PiLp.sub_apply]
  have hw1 : w 1 = u := by simp [w, u, columnPoint, PiLp.sub_apply]
  have hw : 0 < w 0 := hw0.symm ▸ hD
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hδN : FrostmanDyadic.side n * (N : ℝ) = 1 := separation_side_mul n
  have hδD : FrostmanDyadic.side n * D = 32 * (N : ℝ) := by
    calc
      FrostmanDyadic.side n * D =
          32 * (FrostmanDyadic.side n * (N : ℝ)) * (N : ℝ) := by
        dsimp only [D, columnDistance]
        ring
      _ = 32 * (N : ℝ) := by rw [hδN, mul_one]
  have hu : |u| ≤ 8 * (N : ℝ) := columnPoint_gap_upper hi hj
  change dist (‖w‖⁻¹ • w) (radialSlopeDirection 0) < FrostmanDyadic.side n
  rw [radialSlopeDirection_normalize_pos w hw, hw0, hw1]
  refine (radialSlopeDirection_lipschitz.dist_le_mul (u / D) 0).trans_lt ?_
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hD]
  change 2 * (|u| / D) < FrostmanDyadic.side n
  rw [← mul_div_assoc, div_lt_iff₀ hD, hδD]
  linarith only [hu, hNpos]

private theorem column_direction_no_subset (n : ℕ) (hn : 0 < n)
    {ε τ : ℝ} (hετ : ε < τ)
    (x : PlanePoint) (hx : x ∈ column (2 ^ n) 0)
    (S : Finset PlanePoint)
    (hS : S ⊆ (column (2 ^ n) (columnDistance (2 ^ n))).image (pinnedRadialDirection x)) :
    ¬ IsDyadicBallNonconcentrated n τ (FrostmanDyadic.side n ^ (-ε)) S := by
  classical
  rintro ⟨hne, hbound⟩
  have hball : ∀ v ∈ S, v ∈ Metric.ball (radialSlopeDirection 0) (FrostmanDyadic.side n) := by
    obtain ⟨i, hi, rfl⟩ := columnPoint_membership hx
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hS hv)
    obtain ⟨j, hj, rfl⟩ := columnPoint_membership hy
    exact column_direction_mem_ball n hi hj
  have h := hbound (radialSlopeDirection 0) (FrostmanDyadic.side n) le_rfl
    (separation_side_le_one n)
  unfold dyadicBallPointCount at h
  rw [Finset.filter_eq_self.mpr hball, ← Real.rpow_add (FrostmanDyadic.side_pos n)] at h
  have hd1 : FrostmanDyadic.side n < 1 := by
    unfold FrostmanDyadic.side
    exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hcoef : FrostmanDyadic.side n ^ (-ε + τ) < 1 :=
    Real.rpow_lt_one (FrostmanDyadic.side_pos n).le hd1 (by linarith only [hετ])
  have hc : (0 : ℝ) < dyadicPointCount n S := by
    exact_mod_cast dyadicPointCount_pos n S hne
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_left hc hcoef)

/-- On the global dyadic grid, two disjoint finite point sets with one
atom per occupied cell satisfy the exponent-one hypotheses from
Csörnyei–Stull, Theorem 5.3. Use the relation `X × Y` for the atomic
probability measures, so its mass is one. Even the full strip of
half-width `r` through a pin satisfies the rectangle bound. Every
nonempty subset of a radial image fails the conclusion at `τ > ε`. -/
theorem exists_dyadic_radial_separation_counterexample (n : ℕ) (hn : 0 < n)
    {η ε τ : ℝ} (hη : 0 ≤ η) (hετ : ε < τ) :
    ∃ X Y : Finset PlanePoint,
      Disjoint X Y ∧
      IsDyadicBallNonconcentrated n 1 (FrostmanDyadic.side n ^ (-η)) X ∧
      IsDyadicBallNonconcentrated n 1 (FrostmanDyadic.side n ^ (-η)) Y ∧
      dyadicPointCount n X = X.card ∧ dyadicPointCount n Y = Y.card ∧
      (∀ x ∈ X, ∀ (e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, FrostmanDyadic.side n ≤ r →
        (radialStripCount Y x e r : ℝ) ≤ FrostmanDyadic.side n ^ (-η) * r * (Y.card : ℝ)) ∧
      (∀ x ∈ X, ∀ S : Finset PlanePoint, S ⊆ Y.image (pinnedRadialDirection x) →
        ¬ IsDyadicBallNonconcentrated n τ (FrostmanDyadic.side n ^ (-ε)) S) := by
  let N : ℕ := 2 ^ n
  let D := columnDistance N
  refine ⟨column N 0, column N D, ?_, column_ball_bound n 0 hη, column_ball_bound n D hη,
    (column_cell_card n N 0).trans (column_card N 0).symm,
    (column_cell_card n N D).trans (column_card N D).symm, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, _, hi⟩ := columnPoint_membership hx
    obtain ⟨j, _, hj⟩ := columnPoint_membership hy
    have hh : (0 : ℝ) = D := by
      simpa only [columnPoint, lineParameters_zero] using
        congrArg (fun z : PlanePoint => z 0) (hi.trans hj.symm)
    exact (columnDistance_pos (Nat.pow_pos (by norm_num) : 0 < 2 ^ n)).ne' hh.symm
  · intro x hx e he r hδ
    rw [column_card]
    exact column_strip_bound n hη x hx e he r hδ
  · exact fun x hx S hS => column_direction_no_subset n hn hετ x hx S hS

private theorem measurableSet_radialStrip (x e : PlanePoint) (r : ℝ) :
    MeasurableSet {y : PlanePoint | |planeCross (y - x) e| ≤ r} := by
  have hcoord (j : Fin 2) : Continuous (fun y : PlanePoint => y j) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j
  have hc : Continuous (fun y : PlanePoint => planeCross (y - x) e) := by
    simp only [planeCross, PiLp.sub_apply]
    exact (((hcoord 0).sub continuous_const).mul_const _).sub
      (((hcoord 1).sub continuous_const).mul_const _)
  exact (isClosed_le (continuous_abs.comp hc) continuous_const).measurableSet

/-- The global-grid counterexample with the Borel relation `X × Y` and
uniform probability measures. Each rectangle of width `r` containing the
pin lies in the displayed strip when `e` points along its long side. All
subsets of any radial image are finite and fail the required bound. -/
theorem exists_dyadic_radial_separation_probability_counterexample
    (n : ℕ) (hn : 0 < n) {η ε τ : ℝ} (hη : 0 ≤ η) (hετ : ε < τ) :
    ∃ X Y : Finset PlanePoint,
      Disjoint X Y ∧
      IsDyadicBallNonconcentrated n 1 (FrostmanDyadic.side n ^ (-η)) X ∧
      IsDyadicBallNonconcentrated n 1 (FrostmanDyadic.side n ^ (-η)) Y ∧
      dyadicPointCount n X = X.card ∧ dyadicPointCount n Y = Y.card ∧
      IsProbabilityMeasure (dyadicRepresentativeMeasure X) ∧
      IsProbabilityMeasure (dyadicRepresentativeMeasure Y) ∧
      MeasurableSet ((X : Set PlanePoint) ×ˢ (Y : Set PlanePoint)) ∧
      ((dyadicRepresentativeMeasure X).prod (dyadicRepresentativeMeasure Y))
        ((X : Set PlanePoint) ×ˢ (Y : Set PlanePoint)) = 1 ∧
      (∀ (x e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, FrostmanDyadic.side n ≤ r →
        dyadicRepresentativeMeasure Y
          {y | (x, y) ∈ (X : Set PlanePoint) ×ˢ (Y : Set PlanePoint) ∧
            |planeCross (y - x) e| ≤ r} ≤ ENNReal.ofReal (FrostmanDyadic.side n ^ (-η) * r)) ∧
      (∀ x ∈ X, ∀ W : Set PlanePoint, W ⊆ pinnedRadialDirection x '' (Y : Set PlanePoint) →
        ∃ S : Finset PlanePoint, (S : Set PlanePoint) = W ∧
          ¬ IsDyadicBallNonconcentrated n τ (FrostmanDyadic.side n ^ (-ε)) S) := by
  classical
  obtain ⟨X, Y, hd, hX, hY, hXcard, hYcard, hStrip, hfail⟩ :=
    exists_dyadic_radial_separation_counterexample n hn hη hετ
  let hμ := dyadicRepresentativeMeasure_isProbability hX.1
  let hν := dyadicRepresentativeMeasure_isProbability hY.1
  refine ⟨X, Y, hd, hX, hY, hXcard, hYcard, hμ, hν,
    X.finite_toSet.measurableSet.prod Y.finite_toSet.measurableSet, ?_, ?_, ?_⟩
  · rw [Measure.prod_prod, dyadicRepresentativeMeasure_carrier hX.1,
      dyadicRepresentativeMeasure_carrier hY.1, one_mul]
  · intro x e he r hr
    by_cases hx : x ∈ X
    · have hsub :
          {y | (x, y) ∈ (X : Set PlanePoint) ×ˢ (Y : Set PlanePoint) ∧
            |planeCross (y - x) e| ≤ r} ⊆ {y | |planeCross (y - x) e| ≤ r} :=
        fun _ hy => hy.2
      refine (measure_mono (μ := dyadicRepresentativeMeasure Y) hsub).trans ?_
      rw [dyadicRepresentativeMeasure_apply Y (measurableSet_radialStrip x e r)]
      have hcard : (0 : ℝ) < Y.card := by exact_mod_cast hY.1.card_pos
      have hthin := (div_le_iff₀ hcard).mpr (hStrip x hx e he r hr)
      have hmeasure := ENNReal.ofReal_le_ofReal hthin
      rw [ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast] at hmeasure
      exact hmeasure
    · have hempty :
        {y | (x, y) ∈ (X : Set PlanePoint) ×ˢ (Y : Set PlanePoint) ∧
          |planeCross (y - x) e| ≤ r} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hx hy.1.1
      rw [hempty, measure_empty]
      exact bot_le
  · intro x hx W hW
    have hfin : W.Finite := (Y.finite_toSet.image (pinnedRadialDirection x)).subset hW
    refine ⟨hfin.toFinset, hfin.coe_toFinset, hfail x hx _ ?_⟩
    intro p hp
    obtain ⟨y, hy, hpy⟩ := hW (hfin.mem_toFinset.mp hp)
    exact Finset.mem_image.mpr ⟨y, hy, hpy⟩

end

end Kolmogorov.PointToSet
