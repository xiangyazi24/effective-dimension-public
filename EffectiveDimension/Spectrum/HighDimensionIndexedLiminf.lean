/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionIndexedScaleSchedule
import EffectiveDimension.Spectrum.LowDimensionSpectrum
import EffectiveDimension.Dimension.Mayordomo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Liminf of indexed planar point precision complexities

The intervals between strictly increasing stages exhaust all
sufficiently large dyadic precisions. Eventual lower estimates
and cofinal upper witnesses determine the lower point dimension.

Reference: Stull (2022), Section 5, liminf principle.
-/

namespace Kolmogorov.PointToSet

open Filter Topology
open scoped ENNReal
open Kolmogorov.Gale (natRate liminf_natRate_le_of_frequently_linear_slack
  frequently_real_lt_of_liminf_natRate_lt)

/-- Strictly increasing stage endpoints dominate their indices.
Stull (2022), Section 5, sparse stage construction. -/
private theorem indexedLiminf_stage_index_lower
    (h : ℕ → ℕ) (hmono : StrictMono h) :
    ∀ j : ℕ, j ≤ h j := by
  intro j
  induction j with
  | zero =>
      exact Nat.zero_le _
  | succ j ih =>
      have hs : h j < h (j + 1) :=
        hmono (Nat.lt_succ_self j)
      omega

/-- The first endpoint above a precision locates a unique
stage interval beyond any given earlier stage.
Stull (2022), Section 5, stage coverage. -/
private theorem indexedLiminf_stage_cover
    (h : ℕ → ℕ) (hmono : StrictMono h)
    (J r : ℕ) (hJ : h J < r) :
    ∃ j : ℕ, J < j ∧ h (j - 1) < r ∧ r ≤ h j := by
  classical
  have hlarge : ∀ k : ℕ, k ≤ h k :=
    indexedLiminf_stage_index_lower h hmono
  have hex : ∃ j : ℕ, r ≤ h j :=
    ⟨r, hlarge r⟩
  let j : ℕ := Nat.find hex
  have hj : r ≤ h j := Nat.find_spec hex
  have hjJ : J < j := by
    by_contra hnot
    have hle : j ≤ J := Nat.le_of_not_gt hnot
    have hstage : h j ≤ h J := hmono.monotone hle
    omega
  have hprev : h (j - 1) < r := by
    have hlt : j - 1 < j := by omega
    have hminimal : ¬ r ≤ h (j - 1) := by
      exact Nat.find_min hex hlt
    omega
  exact ⟨j, hjJ, hprev, hj⟩

/-- The lower dimension of a point equals the liminf of
natural length-normalized dyadic precision complexity.
Lutz–Stull (2020), Section 3; Stull (2022), Section 5. -/
private theorem indexedLiminf_dimension_eq_natRate
    (z : PlanePoint) :
    (staticPointDimensions (euclideanPresentation 2) ∅ z).1 =
      liminf (natRate (fun r : ℕ =>
        precisionComplexityNat (euclideanPresentation 2) ∅ z
          (dyadicRadius r))) atTop := by
  rw [staticPointDimension_dyadic_succ_liminf]
  calc
    liminf (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation 2) ∅ z
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞)) atTop =
      liminf (fun r : ℕ =>
        natRate (fun k : ℕ =>
          precisionComplexityNat (euclideanPresentation 2) ∅ z
            (dyadicRadius k)) (r + 1)) atTop := rfl
    _ = liminf (natRate (fun k : ℕ =>
        precisionComplexityNat (euclideanPresentation 2) ∅ z
          (dyadicRadius k))) atTop :=
      liminf_nat_add _ 1

/-- Eventual linear lower estimates at every positive
slack imply the lower static dimension bound.
Stull (2022), Section 5, natural-rate comparison. -/
private theorem indexedLiminf_dimension_ge_of_rate
    (z : PlanePoint) (t : ℝ)
    (hlow : ∀ γ : ℝ, 0 < γ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (t - γ) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ z
          (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal t ≤
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1 := by
  by_contra hnot
  have hlt :
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1 <
        ENNReal.ofReal t := lt_of_not_ge hnot
  obtain ⟨u, hu0, hbelow, habove⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hut : u < t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0).mp habove
  let γ : ℝ := (t - u) / 2
  have hγ : 0 < γ := by
    dsimp only [γ]
    linarith only [hut]
  have hutγ : u < t - γ := by
    dsimp only [γ]
    linarith only [hut]
  let f : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 2) ∅ z
      (dyadicRadius r)
  have hlim :
      liminf (natRate f) atTop < ENNReal.ofReal u := by
    rw [← indexedLiminf_dimension_eq_natRate z]
    exact hbelow
  have hf :
      ∃ᶠ r : ℕ in atTop, (f r : ℝ) < u * (r : ℝ) :=
    frequently_real_lt_of_liminf_natRate_lt f u hlim
  obtain ⟨R, hR⟩ := hlow γ hγ
  have hevent :
      ∀ᶠ r : ℕ in atTop,
        (t - γ) * (r : ℝ) ≤ (f r : ℝ) := by
    filter_upwards [eventually_ge_atTop R] with r hr
    exact hR r hr
  obtain ⟨r, ⟨hrlow, hrhigh, hrpos⟩⟩ :=
    (hf.and_eventually
      (hevent.and (eventually_ge_atTop (1 : ℕ)))).exists
  have hr : 0 < (r : ℝ) := by
    have hnat : 0 < r := by omega
    exact_mod_cast hnat
  have hmul : u * (r : ℝ) < (t - γ) * (r : ℝ) :=
    mul_lt_mul_of_pos_right hutγ hr
  linarith only [hrlow, hrhigh, hmul]

/-- Vanishing stage errors and unbounded upper witnesses yield
exact lower dimension one plus the limiting copying fraction.
Stull (2022), Theorem 14, liminf principle. -/
theorem highDimension_indexed_liminf
    (a b s : ℝ) (rate : ℕ → ℚ)
    (h : ℕ → ℕ) (x : ℝ) (e : ℕ → ℝ)
    (hRate : Tendsto (fun j => (rate j : ℝ)) atTop (nhds s))
    (hErr : Tendsto e atTop (nhds 0))
    (hmono : StrictMono h)
    (hLower : ∃ J, ∀ j, J ≤ j → ∀ r,
      h (j - 1) < r → r ≤ h j →
      (1 + (rate j : ℝ) - e j) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r) : ℝ))
    (hWitness : ∀ j, 0 < j →
      ∃ r, h (j - 1) < r ∧ r ≤ h j ∧
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r) : ℝ) ≤
            (1 + (rate j : ℝ) + e j) * (r : ℝ)) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b x)).1 = ENNReal.ofReal (1 + s) := by
  let f : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x) (dyadicRadius r)
  have hMinus :
      Tendsto (fun j : ℕ => (rate j : ℝ) - e j)
        atTop (nhds s) := by
    simpa only [sub_zero] using hRate.sub hErr
  have hPlus :
      Tendsto (fun j : ℕ => 1 + (rate j : ℝ) + e j)
        atTop (nhds (1 + s)) := by
    have hh := (hRate.const_add 1).add hErr
    simpa only [add_zero] using hh
  have hEvery :
      ∀ γ : ℝ, 0 < γ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        ((1 + s) - γ) * (r : ℝ) ≤ (f r : ℝ) := by
    intro γ hγ
    have hlt : s - γ < s := by linarith only [hγ]
    have he :
        ∀ᶠ j : ℕ in atTop,
          s - γ < (rate j : ℝ) - e j :=
      hMinus.eventually (lt_mem_nhds hlt)
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    obtain ⟨J, hStages⟩ := hLower
    let M : ℕ := max J N
    refine ⟨h M + 1, ?_⟩
    intro r hr
    have hafter : h M < r := by omega
    obtain ⟨j, hjM, hstart, hend⟩ :=
      indexedLiminf_stage_cover h hmono M r hafter
    have hjJ : J ≤ j := by
      have hh : J ≤ M := le_max_left _ _
      omega
    have hjN : N ≤ j := by
      have hh : N ≤ M := le_max_right _ _
      omega
    have hcoeff :
        (1 + s) - γ ≤ 1 + (rate j : ℝ) - e j := by
      have hh := hN j hjN
      linarith only [hh]
    have hrnonneg : (0 : ℝ) ≤ (r : ℝ) :=
      Nat.cast_nonneg r
    have hscaled :=
      mul_le_mul_of_nonneg_right hcoeff hrnonneg
    have hlower := hStages j hjJ r hstart hend
    dsimp only [f]
    exact hscaled.trans hlower
  have hLowerDimension :
      ENNReal.ofReal (1 + s) ≤
        (staticPointDimensions (euclideanPresentation 2) ∅
          (linePoint a b x)).1 :=
    indexedLiminf_dimension_ge_of_rate
      (linePoint a b x) (1 + s) (by
        intro γ hγ
        simpa only [f] using hEvery γ hγ)
  have hFrequent (u : ℝ) (hu : 1 + s < u) :
      ∃ᶠ r : ℕ in atTop, (f r : ℝ) ≤ u * (r : ℝ) := by
    have he :
        ∀ᶠ j : ℕ in atTop,
          1 + (rate j : ℝ) + e j < u :=
      hPlus.eventually (gt_mem_nhds hu)
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    refine frequently_atTop.2 ?_
    intro R
    let j : ℕ := max (N + 1) (R + 2)
    have hjpos : 0 < j := by
      dsimp only [j]
      omega
    have hjN : N ≤ j := by
      dsimp only [j]
      omega
    have hjR : R ≤ j - 1 := by
      dsimp only [j]
      omega
    obtain ⟨r, hstart, hend, hcost⟩ := hWitness j hjpos
    have hpre : j - 1 ≤ h (j - 1) :=
      indexedLiminf_stage_index_lower h hmono (j - 1)
    have hR : R ≤ r := by omega
    have hcoeff :
        1 + (rate j : ℝ) + e j ≤ u :=
      (hN j hjN).le
    have hrnonneg : (0 : ℝ) ≤ (r : ℝ) :=
      Nat.cast_nonneg r
    have hscaled :=
      mul_le_mul_of_nonneg_right hcoeff hrnonneg
    refine ⟨r, hR, ?_⟩
    dsimp only [f]
    exact hcost.trans hscaled
  have hUpperRate :
      liminf (natRate f) atTop ≤ ENNReal.ofReal (1 + s) := by
    apply liminf_natRate_le_of_frequently_linear_slack f (1 + s) 0
    intro u hu
    simpa only [add_zero] using hFrequent u hu
  have hUpperDimension :
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 ≤ ENNReal.ofReal (1 + s) := by
    rw [indexedLiminf_dimension_eq_natRate]
    exact hUpperRate
  exact le_antisymm hUpperDimension hLowerDimension

end Kolmogorov.PointToSet
