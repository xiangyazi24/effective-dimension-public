/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionTheorem13
import EffectiveDimension.Geometry.OSSmallSubset

/-!
# Orponen–Shmerkin, Appendix A.7: Frostman bounds for applying `robust_projection`

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, proof of Proposition A.7 (text l. 2873–2947). There the
refined tube family and the parameter set `Y` are fed to the discretised projection theorem as a set and a
measure with Frostman bounds. Here `robust_projection` is stated for cell sets with a ball Frostman bound and
for probability measures on `ℝ` with a ball Frostman bound; this file converts dyadic nonconcentration into
both.

* `cell_ball_frostman`: a `(δ, β, C)`-set `E` (level `n`) drawn as closed cells of side `ρ` has
  `|∪E ∩ B(x, r)| ≤ 144 C (r/(ρ 2ⁿ))^β |∪E|` for `r ≥ ρ`.
* `gridMeasure δ Y`: normalised Lebesgue measure on the intervals `[yδ, yδ + δ)`, `y ∈ Y`; it is a
  probability measure (`gridMeasure_isProb`), gives full mass to any set containing the intervals
  (`gridMeasure_eq_one`), lives in `[0, 1)` when `0 ≤ y < 2ⁿ` (`gridMeasure_compl`), and is
  `(κ, 12C)`-Frostman when `Y` is a `(δ, κ, C)`-set (`gridMeasure_frostman`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

/-- Integers in a real window of length `≤ K` fall into two consecutive blocks of length `K`. -/
theorem int_window {c L : ℝ} {K : ℤ} (hK : 0 < K) (hL : L ≤ K) {u : ℤ} (h1 : c < u)
    (h2 : (u : ℝ) < c + L) : u / K = (⌊c⌋ + 1) / K ∨ u / K = (⌊c⌋ + 1) / K + 1 := by
  have hlo : ⌊c⌋ + 1 ≤ u := by
    have := Int.floor_lt.mpr h1; omega
  have hup : u < ⌊c⌋ + 1 + K := by
    have hf := Int.lt_floor_add_one c
    have : (u : ℝ) < ((⌊c⌋ + 1 + K : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have a1 : (⌊c⌋ + 1) / K ≤ u / K := Int.ediv_le_ediv hK hlo
  have a2 : u / K ≤ (⌊c⌋ + 1 + 1 * K) / K := Int.ediv_le_ediv hK (by omega)
  rw [Int.add_mul_ediv_right _ _ hK.ne'] at a2
  omega

/-- The minimal dyadic exponent above `3r/ρ`, when `ρ ≤ r`: `3r/ρ ≤ 2^j < 6r/ρ`. -/
theorem exists_two_pow_window {u : ℝ} (hu : 1 < u) : ∃ j : ℕ, u ≤ 2 ^ j ∧ (2 : ℝ) ^ j < 2 * u := by
  have hex : ∃ j : ℕ, u ≤ 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt u (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro h; have := Nat.find_spec hex; rw [h, pow_zero] at this; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
  push Not at hmin
  rw [hk, pow_succ]; linarith

/-- A closed cell `[kρ, (k+1)ρ]` meeting `(x₁ - r, x₁ + r)` has `k` in a window of length `2r/ρ + 1`. -/
theorem coord_window {ρ r x₁ w : ℝ} (hρ : 0 < ρ) {k : ℤ} (h1 : (k : ℝ) * ρ ≤ w)
    (h2 : w ≤ (k + 1) * ρ) (hw : |w - x₁| < r) :
    (x₁ - r) / ρ - 1 < k ∧ (k : ℝ) < (x₁ - r) / ρ - 1 + (2 * r / ρ + 1) := by
  rw [abs_lt] at hw
  have e : (x₁ - r) / ρ - 1 + (2 * r / ρ + 1) = (x₁ + r) / ρ := by field_simp; ring
  rw [e]
  constructor
  · have : (x₁ - r) / ρ < k + 1 := by rw [div_lt_iff₀ hρ]; linarith
    linarith
  · rw [lt_div_iff₀ hρ]; linarith

theorem osAnc_eq_div {m n : ℕ} {j : ℕ} (hj : n - m = j) (a : ℤ × ℤ) :
    osAnc m n a = (a.1 / (2 : ℤ) ^ j, a.2 / (2 : ℤ) ^ j) := by
  rw [osAnc_eq, hj]

/-- **Ball Frostman bound for cell sets** from dyadic nonconcentration. -/
theorem cell_ball_frostman {n : ℕ} {β C : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hC : 1 ≤ C)
    {E : Finset (ℤ × ℤ)} (hE : IsDyadicNonconcentrated n β C E) {ρ : ℝ} (hρ : 0 < ρ)
    (x : ℝ × ℝ) {r : ℝ} (hr : ρ ≤ r) :
    volume (cellUnion2 ρ E ∩ Metric.ball x r) ≤
      ENNReal.ofReal (144 * C * (r / (ρ * 2 ^ n)) ^ β) * volume (cellUnion2 ρ E) := by
  classical
  set F := E.filter (fun a => (cell2 ρ a ∩ Metric.ball x r).Nonempty) with hF
  have hsub : cellUnion2 ρ E ∩ Metric.ball x r ⊆ cellUnion2 ρ F := by
    rintro z ⟨hz, hzb⟩
    obtain ⟨a, ha, hza⟩ := mem_cellUnion2.mp hz
    exact mem_cellUnion2.mpr ⟨a, mem_filter.mpr ⟨ha, z, hza, hzb⟩, hza⟩
  have hvol : volume (cellUnion2 ρ E ∩ Metric.ball x r) ≤ ENNReal.ofReal (ρ ^ 2 * F.card) :=
    (measure_mono hsub).trans (volume_cellUnion2 hρ F).le
  have hrρ : 1 ≤ r / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hw0 : 0 ≤ r / (ρ * 2 ^ n) := div_nonneg (by linarith) (by positivity)
  -- the key count
  have hkey : (F.card : ℝ) ≤ 144 * C * (r / (ρ * 2 ^ n)) ^ β * E.card := by
    obtain ⟨j, hj1, hj2⟩ := exists_two_pow_window (u := 3 * r / ρ) (by
      rw [lt_div_iff₀ hρ]; linarith)
    have hL : 2 * r / ρ + 1 ≤ (((2 : ℤ) ^ j : ℤ) : ℝ) := by
      push_cast
      have : 2 * r / ρ + 1 ≤ 3 * r / ρ := by
        have e : 3 * r / ρ = 2 * r / ρ + r / ρ := by ring
        rw [e]; linarith
      linarith
    have hK : (0 : ℤ) < 2 ^ j := by positivity
    by_cases hjn : j ≤ n
    · set m := n - j with hm
      have hmn : m ≤ n := Nat.sub_le n j
      have hnm : n - m = j := by omega
      set c1 := (x.1 - r) / ρ - 1
      set c2 := (x.2 - r) / ρ - 1
      set K : ℤ := 2 ^ j
      set S4 : Finset (ℤ × ℤ) := ({(⌊c1⌋ + 1) / K, (⌊c1⌋ + 1) / K + 1} : Finset ℤ) ×ˢ
        ({(⌊c2⌋ + 1) / K, (⌊c2⌋ + 1) / K + 1} : Finset ℤ)
      have hFsub : F ⊆ S4.biUnion (fun Q => dyadicDescendants m n E Q) := by
        intro a ha
        obtain ⟨haE, z, hza, hzb⟩ := mem_filter.mp ha
        simp only [cell2, cellIcc, Set.mem_prod, Set.mem_Icc] at hza
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hzb
        obtain ⟨w1, w2⟩ := coord_window hρ hza.1.1 hza.1.2 hzb.1
        obtain ⟨v1, v2⟩ := coord_window hρ hza.2.1 hza.2.2 hzb.2
        have i1 := int_window hK hL w1 w2
        have i2 := int_window hK hL v1 v2
        rw [mem_biUnion]
        refine ⟨osAnc m n a, ?_, mem_filter.mpr ⟨haE, rfl⟩⟩
        rw [osAnc_eq_div hnm, mem_product]
        simp only [mem_insert, mem_singleton]
        exact ⟨i1, i2⟩
      have hS4 : S4.card ≤ 4 := by
        rw [card_product]
        have := card_le_two (a := (⌊c1⌋ + 1) / K) (b := (⌊c1⌋ + 1) / K + 1)
        have := card_le_two (a := (⌊c2⌋ + 1) / K) (b := (⌊c2⌋ + 1) / K + 1)
        nlinarith
      have hcount : (F.card : ℝ) ≤ S4.card * (C * FrostmanDyadic.side m ^ β * E.card) := by
        have h1 : F.card ≤ ∑ Q ∈ S4, (dyadicDescendants m n E Q).card :=
          (card_le_card hFsub).trans card_biUnion_le
        have h1' : (F.card : ℝ) ≤ ∑ Q ∈ S4, ((dyadicDescendants m n E Q).card : ℝ) := by
          exact_mod_cast h1
        refine h1'.trans ?_
        calc ∑ Q ∈ S4, ((dyadicDescendants m n E Q).card : ℝ)
            ≤ ∑ _Q ∈ S4, C * FrostmanDyadic.side m ^ β * E.card :=
              sum_le_sum fun Q _ => hE.2.2.2 m hmn Q
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      -- `side_m < 6 r / (ρ 2ⁿ)`
      have hside : FrostmanDyadic.side m ≤ 6 * (r / (ρ * 2 ^ n)) := by
        rw [side_eq_side_div hmn, hnm]
        have h2n : (0 : ℝ) < 2 ^ n := by positivity
        have e : FrostmanDyadic.side n = 1 / 2 ^ n := by
          have := side_mul_two_pow n; field_simp; linarith
        rw [e]
        have : (2 : ℝ) ^ j ≤ 6 * (r / ρ) := by
          have : 2 * (3 * r / ρ) = 6 * (r / ρ) := by ring
          linarith
        calc 1 / 2 ^ n * (2 : ℝ) ^ j ≤ 1 / 2 ^ n * (6 * (r / ρ)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 6 * (r / (ρ * 2 ^ n)) := by field_simp
      have hsp : FrostmanDyadic.side m ^ β ≤ 36 * (r / (ρ * 2 ^ n)) ^ β := by
        calc FrostmanDyadic.side m ^ β ≤ (6 * (r / (ρ * 2 ^ n))) ^ β :=
              Real.rpow_le_rpow (FrostmanDyadic.side_pos m).le hside hβ0
          _ = 6 ^ β * (r / (ρ * 2 ^ n)) ^ β := Real.mul_rpow (by norm_num) hw0
          _ ≤ 36 * (r / (ρ * 2 ^ n)) ^ β := by
              have h6 : (6 : ℝ) ^ β ≤ 6 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ2
              have : (6 : ℝ) ^ (2 : ℝ) = 36 := by norm_num
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hw0 β)
      have hS4' : (S4.card : ℝ) ≤ 4 := by exact_mod_cast hS4
      have hE0 : (0 : ℝ) ≤ E.card := by positivity
      have hC0 : (0 : ℝ) ≤ C := by linarith
      have hsm0 : 0 ≤ FrostmanDyadic.side m ^ β := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le β
      calc (F.card : ℝ) ≤ S4.card * (C * FrostmanDyadic.side m ^ β * E.card) := hcount
        _ ≤ 4 * (C * FrostmanDyadic.side m ^ β * E.card) :=
            mul_le_mul_of_nonneg_right hS4' (by positivity)
        _ ≤ 4 * (C * (36 * (r / (ρ * 2 ^ n)) ^ β) * E.card) := by gcongr
        _ = 144 * C * (r / (ρ * 2 ^ n)) ^ β * E.card := by ring
    · push Not at hjn
      have h2 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hjn
      have hw : 1 / 3 ≤ r / (ρ * 2 ^ n) := by
        rw [pow_succ] at h2
        rw [le_div_iff₀ (by positivity)]
        have : (2 : ℝ) ^ n * 2 < 2 * (3 * r / ρ) := lt_of_le_of_lt h2 hj2
        have : (2 : ℝ) ^ n < 3 * r / ρ := by linarith
        rw [lt_div_iff₀ hρ] at this; linarith
      have hwβ : 1 / 9 ≤ (r / (ρ * 2 ^ n)) ^ β := by
        calc (1 : ℝ) / 9 = (1 / 3) ^ (2 : ℝ) := by norm_num
          _ ≤ (1 / 3) ^ β := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ2
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hw hβ0
      have hFE : (F.card : ℝ) ≤ E.card := by exact_mod_cast card_le_card (filter_subset _ _)
      have hE0 : (0 : ℝ) ≤ E.card := by positivity
      have h1 : 1 ≤ 144 * C * (r / (ρ * 2 ^ n)) ^ β := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hE0]
  rw [volume_cellUnion2 hρ E, ← ENNReal.ofReal_mul (by
    have : (0 : ℝ) ≤ (r / (ρ * 2 ^ n)) ^ β := Real.rpow_nonneg hw0 β
    nlinarith)]
  refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
  have hρ2 : 0 ≤ ρ ^ 2 := by positivity
  calc ρ ^ 2 * (F.card : ℝ) ≤ ρ ^ 2 * (144 * C * (r / (ρ * 2 ^ n)) ^ β * E.card) :=
        mul_le_mul_of_nonneg_left hkey hρ2
    _ = 144 * C * (r / (ρ * 2 ^ n)) ^ β * (ρ ^ 2 * E.card) := by ring

/-- The union of the intervals `[yδ, yδ + δ)`, `y ∈ Y`. -/
def gridIntervals (δ : ℝ) (Y : Finset ℤ) : Set ℝ := ⋃ y ∈ Y, Set.Ico ((y : ℝ) * δ) (y * δ + δ)

/-- Normalised Lebesgue measure on `gridIntervals δ Y`. -/
def gridMeasure (δ : ℝ) (Y : Finset ℤ) : Measure ℝ :=
  ENNReal.ofReal (1 / (δ * Y.card)) • volume.restrict (gridIntervals δ Y)

theorem measurableSet_gridIntervals (δ : ℝ) (Y : Finset ℤ) : MeasurableSet (gridIntervals δ Y) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

theorem gridMeasure_apply (δ : ℝ) (Y : Finset ℤ) (S : Set ℝ) :
    gridMeasure δ Y S = ENNReal.ofReal (1 / (δ * Y.card)) * volume (S ∩ gridIntervals δ Y) := by
  rw [gridMeasure, Measure.smul_apply, Measure.restrict_apply' (measurableSet_gridIntervals δ Y),
    smul_eq_mul]

theorem volume_gridIntervals {δ : ℝ} (hδ : 0 < δ) (Y : Finset ℤ) :
    volume (gridIntervals δ Y) = ENNReal.ofReal (δ * Y.card) := by
  have hdisj : (Y : Set ℤ).PairwiseDisjoint (fun y : ℤ => Set.Ico ((y : ℝ) * δ) (y * δ + δ)) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2
    have e : ∀ k : ℤ, Set.Ico ((k : ℝ) * δ) (k * δ + δ) = cellIco δ k := by
      intro k; rw [cellIco]; congr 1; ring
    rw [e, mem_cellIco_iff hδ] at h1 h2
    exact hab (h1.symm.trans h2)
  rw [gridIntervals, measure_biUnion_finset hdisj fun _ _ => measurableSet_Ico]
  simp only [Real.volume_Ico, add_sub_cancel_left, sum_const, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]

theorem gridMeasure_univ {δ : ℝ} (hδ : 0 < δ) {Y : Finset ℤ} (hY : Y.Nonempty) :
    gridMeasure δ Y Set.univ = 1 := by
  rw [gridMeasure_apply, Set.univ_inter, volume_gridIntervals hδ,
    ← ENNReal.ofReal_mul (by positivity)]
  have : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  rw [one_div_mul_cancel (by positivity), ENNReal.ofReal_one]

theorem gridMeasure_isProb {δ : ℝ} (hδ : 0 < δ) {Y : Finset ℤ} (hY : Y.Nonempty) :
    IsProbabilityMeasure (gridMeasure δ Y) :=
  ⟨gridMeasure_univ hδ hY⟩

theorem gridMeasure_eq_one {δ : ℝ} {Y : Finset ℤ} {S : Set ℝ} (hδ : 0 < δ) (hY : Y.Nonempty)
    (hS : gridIntervals δ Y ⊆ S) : gridMeasure δ Y S = 1 := by
  rw [← gridMeasure_univ hδ hY, gridMeasure_apply, gridMeasure_apply, Set.univ_inter,
    Set.inter_eq_right.mpr hS]

theorem gridMeasure_compl {n : ℕ} {Y : Finset ℤ} (hY : ∀ y ∈ Y, 0 ≤ y ∧ y < 2 ^ n) :
    gridMeasure (FrostmanDyadic.side n) Y (Set.Icc (-1) 1)ᶜ = 0 := by
  rw [gridMeasure_apply]
  have : (Set.Icc (-1 : ℝ) 1)ᶜ ∩ gridIntervals (FrostmanDyadic.side n) Y = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, gridIntervals, Set.mem_iUnion,
      Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hz y hy h1 h2
    obtain ⟨hy0, hyn⟩ := hY y hy
    have hδ := FrostmanDyadic.side_pos n
    have e := side_mul_two_pow n
    have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
    have hyn' : (y : ℝ) + 1 ≤ 2 ^ n := by
      have : y + 1 ≤ 2 ^ n := hyn
      exact_mod_cast this
    exact hz (by nlinarith) (by nlinarith)
  rw [this, measure_empty, mul_zero]

/-- **Frostman bound for the grid measure** of a `(δ, κ, C)`-set of parameters. -/
theorem gridMeasure_frostman {n : ℕ} {κ C : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hC : 1 ≤ C)
    {Y : Finset ℤ} (hY : IsDyadicNonconcentrated n κ C (Y.image fun y => (y, (0 : ℤ))))
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    gridMeasure (FrostmanDyadic.side n) Y (Metric.ball x r) ≤ ENNReal.ofReal (12 * C * r ^ κ) := by
  classical
  set δ := FrostmanDyadic.side n with hδdef
  have hδ : 0 < δ := FrostmanDyadic.side_pos n
  have hinj : Function.Injective (fun y : ℤ => (y, (0 : ℤ))) := fun a b h => (Prod.mk.inj h).1
  have hYne : Y.Nonempty := (Finset.image_nonempty).mp hY.1
  have hcardY : (Y.image fun y => (y, (0 : ℤ))).card = Y.card := card_image_of_injective _ hinj
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  have hC0 : 0 < C := by linarith
  -- `1 ≤ C δ^κ |Y|`
  have hlow : 1 ≤ C * δ ^ κ * Y.card := by
    obtain ⟨y₀, hy₀⟩ := hYne
    have h := hY.2.2.2 n le_rfl (y₀, 0)
    rw [hcardY] at h
    have : 1 ≤ (dyadicDescendants n n (Y.image fun y => (y, (0 : ℤ))) (y₀, 0)).card :=
      card_pos.mpr ⟨(y₀, 0), mem_filter.mpr ⟨mem_image_of_mem _ hy₀, osAnc_self n _⟩⟩
    have : (1 : ℝ) ≤ (dyadicDescendants n n (Y.image fun y => (y, (0 : ℤ))) (y₀, 0)).card := by
      exact_mod_cast this
    linarith
  have hrκ : 0 ≤ r ^ κ := Real.rpow_nonneg hr.le κ
  rw [gridMeasure_apply]
  by_cases hrδ : r < δ
  · -- small balls
    have hv : volume (Metric.ball x r ∩ gridIntervals δ Y) ≤ ENNReal.ofReal (2 * r) := by
      refine (measure_mono Set.inter_subset_left).trans ?_
      rw [Real.volume_ball]
    refine (mul_le_mul_of_nonneg_left hv bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : r ≤ r ^ κ * δ ^ (1 - κ) := by
      calc r = r ^ κ * r ^ (1 - κ) := by
            rw [← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
        _ ≤ r ^ κ * δ ^ (1 - κ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrδ.le (by linarith)) hrκ
    have h2 : δ = δ ^ κ * δ ^ (1 - κ) := by
      rw [← Real.rpow_add hδ, add_sub_cancel, Real.rpow_one]
    have hδ1 : 0 ≤ δ ^ (1 - κ) := Real.rpow_nonneg hδ.le _
    have h3 : r ^ κ * δ ^ (1 - κ) ≤ C * r ^ κ * (δ * Y.card) := by
      have : C * r ^ κ * (δ * Y.card) = (C * δ ^ κ * Y.card) * (r ^ κ * δ ^ (1 - κ)) := by
        rw [show δ * (Y.card : ℝ) = δ ^ κ * δ ^ (1 - κ) * Y.card by rw [← h2]]; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_right hlow (mul_nonneg hrκ hδ1)]
    have hA : 0 < δ * Y.card := mul_pos hδ hYc
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hA]
    nlinarith
  · push Not at hrδ
    obtain ⟨j, hj1, hj2⟩ := exists_two_pow_window (u := 3 * r / δ) (by
      rw [lt_div_iff₀ hδ]; linarith)
    by_cases hjn : j ≤ n
    · set m := n - j with hm
      have hmn : m ≤ n := Nat.sub_le n j
      have hnm : n - m = j := by omega
      set Y' := Y.filter (fun y : ℤ => (Set.Ico ((y : ℝ) * δ) (y * δ + δ) ∩ Metric.ball x r).Nonempty)
      have hsub : Metric.ball x r ∩ gridIntervals δ Y ⊆ gridIntervals δ Y' := by
        rintro z ⟨hzb, hz⟩
        simp only [gridIntervals, Set.mem_iUnion] at hz ⊢
        obtain ⟨y, hy, hzy⟩ := hz
        exact ⟨y, mem_filter.mpr ⟨hy, z, hzy, hzb⟩, hzy⟩
      have hv : volume (Metric.ball x r ∩ gridIntervals δ Y) ≤ ENNReal.ofReal (δ * Y'.card) :=
        (measure_mono hsub).trans (volume_gridIntervals hδ Y').le
      set K : ℤ := 2 ^ j
      have hK : (0 : ℤ) < K := by positivity
      have hL : 2 * r / δ + 1 ≤ ((K : ℤ) : ℝ) := by
        simp only [K]; push_cast
        have : 2 * r / δ + 1 ≤ 3 * r / δ := by
          have e : 3 * r / δ = 2 * r / δ + r / δ := by ring
          have : 1 ≤ r / δ := by rw [le_div_iff₀ hδ]; linarith
          rw [e]; linarith
        linarith
      set c := (x - r) / δ - 1
      set S2 : Finset (ℤ × ℤ) := {((⌊c⌋ + 1) / K, 0), ((⌊c⌋ + 1) / K + 1, 0)}
      have hY'sub : Y'.image (fun y => (y, (0 : ℤ))) ⊆
          S2.biUnion (fun Q => dyadicDescendants m n (Y.image fun y => (y, (0 : ℤ))) Q) := by
        intro a ha
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
        obtain ⟨hyY, z, hzy, hzb⟩ := mem_filter.mp hy
        rw [Metric.mem_ball, Real.dist_eq] at hzb
        obtain ⟨w1, w2⟩ := coord_window hδ hzy.1 (by linarith [hzy.2]) hzb
        have i1 := int_window hK hL w1 w2
        rw [mem_biUnion]
        refine ⟨osAnc m n (y, 0), ?_, mem_filter.mpr ⟨mem_image_of_mem _ hyY, rfl⟩⟩
        rw [osAnc_eq_div hnm]
        simp only [Int.zero_ediv, S2, mem_insert, mem_singleton, Prod.mk.injEq, and_true]
        exact i1
      have hcount : (Y'.card : ℝ) ≤ 2 * (C * FrostmanDyadic.side m ^ κ * Y.card) := by
        have h1 : Y'.card ≤ ∑ Q ∈ S2,
            (dyadicDescendants m n (Y.image fun y => (y, (0 : ℤ))) Q).card := by
          rw [← card_image_of_injective Y' hinj]
          exact (card_le_card hY'sub).trans card_biUnion_le
        have h1' : (Y'.card : ℝ) ≤ ∑ Q ∈ S2,
            ((dyadicDescendants m n (Y.image fun y => (y, (0 : ℤ))) Q).card : ℝ) := by
          exact_mod_cast h1
        refine h1'.trans ?_
        have hS2 : (S2.card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
        calc ∑ Q ∈ S2, ((dyadicDescendants m n (Y.image fun y => (y, (0 : ℤ))) Q).card : ℝ)
            ≤ ∑ _Q ∈ S2, C * FrostmanDyadic.side m ^ κ * Y.card := sum_le_sum fun Q _ => by
              have := hY.2.2.2 m hmn Q; rwa [hcardY] at this
          _ = S2.card * (C * FrostmanDyadic.side m ^ κ * Y.card) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 2 * (C * FrostmanDyadic.side m ^ κ * Y.card) :=
              mul_le_mul_of_nonneg_right hS2 (by
                have := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le κ; positivity)
      have hside : FrostmanDyadic.side m ≤ 6 * r := by
        rw [side_eq_side_div hmn, hnm]
        have : (2 : ℝ) ^ j ≤ 6 * r / δ := by
          have : 2 * (3 * r / δ) = 6 * r / δ := by ring
          linarith
        rw [← hδdef]
        calc δ * (2 : ℝ) ^ j ≤ δ * (6 * r / δ) := mul_le_mul_of_nonneg_left this hδ.le
          _ = 6 * r := by field_simp
      have hsp : FrostmanDyadic.side m ^ κ ≤ 6 * r ^ κ := by
        calc FrostmanDyadic.side m ^ κ ≤ (6 * r) ^ κ :=
              Real.rpow_le_rpow (FrostmanDyadic.side_pos m).le hside hκ0
          _ = 6 ^ κ * r ^ κ := Real.mul_rpow (by norm_num) hr.le
          _ ≤ 6 * r ^ κ := by
              have h6 : (6 : ℝ) ^ κ ≤ 6 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
              rw [Real.rpow_one] at h6
              exact mul_le_mul_of_nonneg_right h6 hrκ
      refine (mul_le_mul_of_nonneg_left hv bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hA : 0 < δ * Y.card := mul_pos hδ hYc
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hA]
      have hY'0 : (0 : ℝ) ≤ Y'.card := by positivity
      have hCY : (0 : ℝ) ≤ 2 * C * Y.card := by positivity
      have : (Y'.card : ℝ) ≤ 12 * C * r ^ κ * Y.card := by
        nlinarith [mul_le_mul_of_nonneg_left hsp hCY]
      nlinarith [mul_le_mul_of_nonneg_left this hδ.le]
    · push Not at hjn
      have h2 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hjn
      have hr3 : 1 / 3 ≤ r := by
        rw [pow_succ] at h2
        have : (2 : ℝ) ^ n < 3 * r / δ := by linarith
        rw [lt_div_iff₀ hδ] at this
        have e := side_mul_two_pow n
        rw [← hδdef] at e
        linarith
      have hrκ' : 1 / 3 ≤ r ^ κ := by
        calc (1 : ℝ) / 3 = (1 / 3) ^ (1 : ℝ) := by norm_num
          _ ≤ (1 / 3) ^ κ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hκ1
          _ ≤ r ^ κ := Real.rpow_le_rpow (by norm_num) hr3 hκ0
      rw [← gridMeasure_apply]
      calc gridMeasure δ Y (Metric.ball x r) ≤ gridMeasure δ Y Set.univ :=
            measure_mono (Set.subset_univ _)
        _ = 1 := gridMeasure_univ hδ hYne
        _ ≤ ENNReal.ofReal (12 * C * r ^ κ) := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)

end

end Kolmogorov.PointToSet
