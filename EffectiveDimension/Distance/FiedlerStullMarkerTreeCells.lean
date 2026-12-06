/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeNear

/-!
# The mass of a dyadic cell against the complexity of its code

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

For a probability measure `μ` bounded on open sets by the weights of the tree nodes whose balls
meet them, the `μ`-mass of the dyadic cell of a code `w` at precision `r` is at most
`2^(-(K(w) - pad r))`, where `pad r = s(r) + 3 nOf(r) + C` is `O(log r)`: the weight of a good node
of depth `nOf r` is at most `8^(nOf r)` times its candidate weight, and the candidate cell weights
are bounded by the coding theorem. Hence the measure has almost-everywhere retention.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Kolmogorov
open scoped ENNReal Classical

noncomputable section

namespace MarkerTree

/-- The mass of a cell ball is at most `8^(nOf r)` times its cell weight. -/
theorem ball_mass_le (A : Set ℕ) {μ : Measure PlanePoint}
    (hμ : ∀ d, ∀ G : Set PlanePoint, IsOpen G →
      μ G ≤ ∑ u ∈ ((tree A).V d).filter (fun u => ((tree A).ball u ∩ G).Nonempty), (tree A).wt u)
    (r : ℕ) (a : Fin 2 → ℤ) :
    μ (cellBall r a) ≤ 8 ^ nOf r * ENNReal.ofReal (cellWeight (r, a)) := by
  classical
  refine (hμ (nOf r) (cellBall r a) Metric.isOpen_ball).trans ?_
  have hsub : ((tree A).V (nOf r)).filter (fun u => ((tree A).ball u ∩ cellBall r a).Nonempty) ⊆
      candNodes (nOf r) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact mem_candNodes_of_near (near_of_ball_meets hu.1 hu.2)
  calc ∑ u ∈ ((tree A).V (nOf r)).filter (fun u => ((tree A).ball u ∩ cellBall r a).Nonempty),
        (tree A).wt u
      ≤ ∑ u ∈ ((tree A).V (nOf r)).filter (fun u => ((tree A).ball u ∩ cellBall r a).Nonempty),
        8 ^ nOf r * ENNReal.ofReal (candWeight u) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_filter] at hu
        exact (listWeight_le A _ u hu.1).2
    _ = 8 ^ nOf r * ENNReal.ofReal (∑ u ∈ ((tree A).V (nOf r)).filter
          (fun u => ((tree A).ball u ∩ cellBall r a).Nonempty), candWeight u) := by
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun u _ => candWeight_nonneg u]
    _ ≤ 8 ^ nOf r * ENNReal.ofReal (cellWeight (r, a)) := by
        gcongr
        rw [cellWeight_eq_sum]
        calc ∑ u ∈ ((tree A).V (nOf r)).filter
              (fun u => ((tree A).ball u ∩ cellBall r a).Nonempty), candWeight u
            = ∑ u ∈ ((tree A).V (nOf r)).filter
              (fun u => ((tree A).ball u ∩ cellBall r a).Nonempty), (candF (u, (r, a)) : ℝ) := by
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [Finset.mem_filter] at hu
              exact (candF_of_near (near_of_ball_meets hu.1 hu.2)).symm
          _ ≤ ∑ u ∈ candNodes (nOf r), (candF (u, (r, a)) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => by
                exact_mod_cast candF_nonneg (u, (r, a))

/-- The dyadic cell of a point lies in the cell ball of its corner. -/
theorem cell_subset_cellBall (y : PlanePoint) (r : ℕ) :
    {z : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid z r) =
      rationalEuclideanVectorCode 2 (realDyadicGrid y r)} ⊆ cellBall r (stullFloorVec y r) := by
  intro z hz
  have hEq : realDyadicGrid z r = realDyadicGrid y r := by
    simpa only [rationalEuclideanVectorDecode_code] using
      congrArg (rationalEuclideanVectorDecode 2) hz
  unfold cellBall
  rw [← realDyadicGrid_eq_cornerVec, Metric.mem_ball, ← hEq, dist_comm]
  exact (realDyadicGrid_dist_le z r).trans_lt (mul_lt_mul_of_pos_right
    ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)) (dyadicRadius_pos r))

/-- The mass of the dyadic cell of a code against the complexity of the code. -/
theorem cell_mass_le (A : Set ℕ) {μ : Measure PlanePoint} [IsProbabilityMeasure μ]
    (hμ : ∀ d, ∀ G : Set PlanePoint, IsOpen G →
      μ G ≤ ∑ u ∈ ((tree A).V d).filter (fun u => ((tree A).ball u ∩ G).Nonempty), (tree A).wt u) :
    ∃ C : ℕ, ∀ (r : ℕ) (w : BitString),
      μ {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} ≤
        (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - (pinnedMeasureScale r + 3 * nOf r + C)) := by
  classical
  obtain ⟨C₀, hC₀⟩ := cellWeight_le_complexity A
  obtain ⟨D, hD⟩ := oracle_output_map_le A (stullCornerOfCode 2) (stullCornerOfCode_computable 2)
  refine ⟨C₀ + D, fun r w => ?_⟩
  set S : Set PlanePoint := {y | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} with hS
  by_cases hzero : μ S = 0
  · rw [hzero]; exact bot_le
  by_cases hsmall : oracleComplexity A w ≤ pinnedMeasureScale r + 3 * nOf r + (C₀ + D)
  · rw [Nat.sub_eq_zero_of_le hsmall, pow_zero]
    exact prob_le_one
  have hne : S.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    exact hzero (by rw [he, measure_empty])
  obtain ⟨y, hy⟩ := hne
  have hy' : rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w := hy
  let q : CellIndex := (r, stullFloorVec y r)
  have hw : stullCornerCode 2 q = w := by
    simpa only [q, stullCornerCode, realDyadicGrid_eq_cornerVec] using hy'
  have hSsub : S ⊆ cellBall r (stullFloorVec y r) := by
    intro z hz
    apply cell_subset_cellBall y r
    exact hz.trans hy'.symm
  have h1 : μ S ≤ 8 ^ nOf r * ENNReal.ofReal (cellWeight q) :=
    (measure_mono hSsub).trans (ball_mass_le A hμ r (stullFloorVec y r))
  obtain ⟨Kq, hKq⟩ : ∃ Kq, Kq =
      oracleComplexity A (natBits (@Encodable.encode _ Primcodable.toEncodable q)) := ⟨_, rfl⟩
  have hmap : oracleComplexity A w ≤ Kq + D := by
    have := hD (natBits (@Encodable.encode _ Primcodable.toEncodable q)) []
    simpa only [hKq, oracleComplexity, stullCornerOfCode_natBits, hw] using this
  have h2 := hC₀ q
  rw [← hKq] at h2
  -- the real inequality
  obtain ⟨m, hm⟩ : ∃ m, oracleComplexity A w =
      (pinnedMeasureScale r + 3 * nOf r + (C₀ + D)) + m := by
    refine ⟨oracleComplexity A w - (pinnedMeasureScale r + 3 * nOf r + (C₀ + D)), ?_⟩
    omega
  have hm' : oracleComplexity A w - (pinnedMeasureScale r + 3 * nOf r + (C₀ + D)) = m := by omega
  rw [hm']
  have hKq' : pinnedMeasureScale r + 3 * nOf r + C₀ + m ≤ Kq := by omega
  have hreal : (8 : ℝ) ^ nOf r * ((2 : ℝ) ^ (pinnedMeasureScale r + C₀) * (1 / 2 : ℝ) ^ Kq) ≤
      (1 / 2 : ℝ) ^ m := by
    have hle : (1 / 2 : ℝ) ^ Kq ≤ (1 / 2 : ℝ) ^ (pinnedMeasureScale r + 3 * nOf r + C₀ + m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hKq'
    have e8 : (8 : ℝ) ^ nOf r = 2 ^ (3 * nOf r) := by
      rw [pow_mul]; norm_num
    have e1 : ∀ k : ℕ, (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := fun k => by
      rw [← mul_pow]; norm_num
    calc (8 : ℝ) ^ nOf r * ((2 : ℝ) ^ (pinnedMeasureScale r + C₀) * (1 / 2 : ℝ) ^ Kq)
        ≤ (8 : ℝ) ^ nOf r * ((2 : ℝ) ^ (pinnedMeasureScale r + C₀) *
          (1 / 2 : ℝ) ^ (pinnedMeasureScale r + 3 * nOf r + C₀ + m)) := by gcongr
      _ = (1 / 2 : ℝ) ^ m := by
          have hx : (1 / 2 : ℝ) ^ (pinnedMeasureScale r + 3 * nOf r + C₀ + m) =
              (1 / 2 : ℝ) ^ (pinnedMeasureScale r + C₀) * (1 / 2 : ℝ) ^ (3 * nOf r) *
                (1 / 2 : ℝ) ^ m := by
            rw [← pow_add, ← pow_add]; congr 1; ring
          rw [e8, hx]
          calc (2 : ℝ) ^ (3 * nOf r) * ((2 : ℝ) ^ (pinnedMeasureScale r + C₀) *
              ((1 / 2 : ℝ) ^ (pinnedMeasureScale r + C₀) * (1 / 2 : ℝ) ^ (3 * nOf r) *
                (1 / 2 : ℝ) ^ m))
              = ((2 : ℝ) ^ (pinnedMeasureScale r + C₀) * (1 / 2 : ℝ) ^ (pinnedMeasureScale r + C₀)) *
                ((2 : ℝ) ^ (3 * nOf r) * (1 / 2 : ℝ) ^ (3 * nOf r)) * (1 / 2 : ℝ) ^ m := by ring
            _ = _ := by rw [e1, e1]; ring
  calc μ S ≤ 8 ^ nOf r * ENNReal.ofReal (cellWeight q) := h1
    _ ≤ 8 ^ nOf r * ENNReal.ofReal ((2 : ℝ) ^ (pinnedMeasureScale r + C₀) * (1 / 2 : ℝ) ^ Kq) := by
        gcongr
    _ = ENNReal.ofReal ((8 : ℝ) ^ nOf r *
          ((2 : ℝ) ^ (pinnedMeasureScale r + C₀) * (1 / 2 : ℝ) ^ Kq)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal hreal
    _ = (2 : ℝ≥0∞)⁻¹ ^ m := by
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]

end MarkerTree

end

end Kolmogorov.PointToSet
