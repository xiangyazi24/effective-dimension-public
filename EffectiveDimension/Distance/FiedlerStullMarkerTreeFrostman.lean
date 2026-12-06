/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeRetention
import EffectiveDimension.Distance.FiedlerStullMarkerTreeLower
import EffectiveDimension.Distance.EuclideanFrostmanDyadic
import EffectiveDimension.Distance.Frostman

/-!
# The Frostman estimate for the marker tree measure

Fiedler–Stull (2309.11701), Lemma 28 and Lemma 39.

On the limit set the precision profile satisfies `K_r(y) ≥ 1.41 r` from a threshold independent of
the point (`exists_uniform_lower`). Combined with the cell mass bound
`μ(cell_r(w)) ≤ 2^(-(K(w) - pad r))`, `pad r = O(log r)`, every dyadic cell of precision `r` has
mass at most a constant times `2^(-7r/5)`. A ball of radius `ρ` meets at most nine dyadic cells of
side at most `ρ`, which gives the Frostman bound with exponent `7/5`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Kolmogorov
open scoped ENNReal NNReal Classical Topology

noncomputable section

namespace MarkerTree

theorem exists_log_bound (c : ℝ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 9 * Real.logb 2 ((r : ℝ) + 2) + c ≤ (r : ℝ) / 100 := by
  have hlog := Real.isLittleO_log_id_atTop.def (show 0 < Real.log 2 / 2000 by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hlog
  refine ⟨⌈max X 1⌉₊ + ⌈200 * |c|⌉₊ + 1, fun r hr => ?_⟩
  have h1 : max X 1 ≤ (⌈max X 1⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : 200 * |c| ≤ (⌈200 * |c|⌉₊ : ℝ) := Nat.le_ceil _
  have hr' : ((⌈max X 1⌉₊ + ⌈200 * |c|⌉₊ + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  push_cast at hr'
  have hXr : X ≤ (r : ℝ) + 2 := by
    have := le_max_left X 1
    have := abs_nonneg c
    linarith
  have h1r : 1 ≤ (r : ℝ) + 2 := by
    have := le_max_right X 1
    have := abs_nonneg c
    linarith
  have hx := hX ((r : ℝ) + 2) hXr
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [id_eq] at hx
  rw [Real.norm_of_nonneg (Real.log_nonneg h1r), Real.norm_of_nonneg (by linarith)] at hx
  have hb : Real.logb 2 ((r : ℝ) + 2) ≤ ((r : ℝ) + 2) / 2000 := by
    rw [Real.logb, div_le_iff₀ hl2]
    nlinarith
  have h3 : (1 : ℝ) ≤ (⌈max X 1⌉₊ : ℝ) := le_trans (le_max_right X 1) h1
  linarith [le_abs_self c, abs_nonneg c]

theorem floorVec_eq_label (y : PlanePoint) (r : ℕ) :
    stullFloorVec y r = EuclideanFrostmanDyadic.label r y := by
  funext j
  simp [stullFloorVec, EuclideanFrostmanDyadic.label, EuclideanFrostmanDyadic.coord,
    EuclideanFrostmanDyadic.side, div_eq_mul_inv, inv_pow]

theorem cell_subset_codeCell (r : ℕ) (b : Fin 2 → ℤ) :
    EuclideanFrostmanDyadic.cell r b ⊆
      {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) =
        stullCornerCode 2 (r, b)} := by
  intro y hy
  have h : stullFloorVec y r = b := by rw [floorVec_eq_label]; exact hy
  show rationalEuclideanVectorCode 2 (realDyadicGrid y r) = stullCornerCode 2 (r, b)
  rw [realDyadicGrid_eq_cornerVec, h]
  rfl

theorem pad_le_log (r C : ℕ) :
    ((pinnedMeasureScale r + 3 * nOf r + C : ℕ) : ℝ) ≤
      5 * Real.logb 2 ((r : ℝ) + 2) + 8 + C := by
  have hs := pinnedMeasureScale_log r
  have hn : (nOf r : ℝ) ≤ (Nat.clog 2 (r + 2) : ℝ) + 1 := by exact_mod_cast nOf_le r
  have hsc : (pinnedMeasureScale r : ℝ) = 2 * (Nat.clog 2 (r + 2) : ℝ) := by
    unfold pinnedMeasureScale; push_cast; ring
  push_cast
  linarith

/-- Every dyadic cell has mass at most a constant times `2^(-7r/5)`. -/
theorem cell_mass_exp (A : Set ℕ) {μ : Measure PlanePoint} [IsProbabilityMeasure μ]
    (hμ : ∀ d, ∀ G : Set PlanePoint, IsOpen G →
      μ G ≤ ∑ u ∈ ((tree A).V d).filter (fun u => ((tree A).ball u ∩ G).Nonempty), (tree A).wt u)
    (hsupp : μ ((tree A).limitSet)ᶜ = 0) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ (r : ℕ) (w : BitString),
      μ {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} ≤
        ENNReal.ofReal (κ * (1 / 2 : ℝ) ^ ((7 * (r : ℝ)) / 5)) := by
  obtain ⟨C, hC⟩ := cell_mass_le A hμ
  obtain ⟨U₀, hU⟩ := exists_uniform_lower A
  obtain ⟨c₁, hc₁⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨R₁, hR₁⟩ := exists_log_bound (c₁ + 8 + C)
  set M : ℕ := U₀ + R₁ + 1 with hM
  refine ⟨(2 : ℝ) ^ ((7 * (M : ℝ)) / 5), ?_, fun r w => ?_⟩
  · exact Real.one_le_rpow (by norm_num) (by positivity)
  have hhalf : (1 / 2 : ℝ) ^ ((7 * (r : ℝ)) / 5) * (2 : ℝ) ^ ((7 * (r : ℝ)) / 5) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  by_cases hr : M ≤ r
  · by_cases hS : ({y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} ∩
        (tree A).limitSet).Nonempty
    · obtain ⟨y, hyS, hyY⟩ := hS
      have hw : rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w := hyS
      have hprof := hU y hyY r (by omega)
      have hK := (hc₁ y r).1
      rw [hw] at hK
      have hprof' : (141 / 100 : ℝ) * r ≤ (limitProfile A y r : ℝ) := by
        have : (141 : ℝ) * r ≤ 100 * (limitProfile A y r : ℝ) := by exact_mod_cast hprof
        linarith
      have hK' : (limitProfile A y r : ℝ) ≤ (oracleComplexity A w : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c₁ := hK
      have hpad := pad_le_log r C
      have hlg := hR₁ r (by omega)
      have hexp : (7 * (r : ℝ)) / 5 ≤
          ((oracleComplexity A w - (pinnedMeasureScale r + 3 * nOf r + C) : ℕ) : ℝ) := by
        have hr1 : (1 : ℝ) ≤ r := by
          have : 1 ≤ r := by omega
          exact_mod_cast this
        have hge : ((pinnedMeasureScale r + 3 * nOf r + C : ℕ) : ℝ) ≤ (oracleComplexity A w : ℝ) := by
          nlinarith [hprof', hK', hpad, hlg, hr1]
        rw [Nat.cast_sub (by exact_mod_cast hge)]
        nlinarith [hprof', hK', hpad, hlg, hr1]
      have h1 := hC r w
      have h2 : (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - (pinnedMeasureScale r + 3 * nOf r + C)) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ ((7 * (r : ℝ)) / 5)) := by
        rw [show (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - (pinnedMeasureScale r + 3 * nOf r + C)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (oracleComplexity A w -
            (pinnedMeasureScale r + 3 * nOf r + C))) by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
      refine h1.trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((7 * (M : ℝ)) / 5) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hp : 0 ≤ (1 / 2 : ℝ) ^ ((7 * (r : ℝ)) / 5) := by positivity
      nlinarith
    · have hempty : μ {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} = 0 := by
        apply measure_mono_null (t := ((tree A).limitSet)ᶜ) _ hsupp
        intro y hy hyY
        exact hS ⟨y, hy, hyY⟩
      rw [hempty]; exact bot_le
  · have hlt : r < M := by omega
    calc μ {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w}
        ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((7 * (M : ℝ)) / 5) * (1 / 2 : ℝ) ^ ((7 * (r : ℝ)) / 5)) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have hrM : (r : ℝ) ≤ M := by exact_mod_cast hlt.le
          have h3 : (2 : ℝ) ^ ((7 * (r : ℝ)) / 5) ≤ (2 : ℝ) ^ ((7 * (M : ℝ)) / 5) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          nlinarith [hhalf, h3, show 0 ≤ (1 / 2 : ℝ) ^ ((7 * (r : ℝ)) / 5) by positivity]

end MarkerTree

end

end Kolmogorov.PointToSet
