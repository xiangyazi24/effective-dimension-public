/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite normalized-precision minima and discrete crossing

The normalized Euclidean precision cost is minimized on a finite,
nonempty interval of positive integer precisions. Adjacent information
bounds control its minimum, and a discrete crossing supplies a common
index for all-precision lower bounds and one upper witness.

Stull (2022), Section 5, Lemma 15 and Lemma 20(2).
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- The minimum normalized dyadic information cost of one point
over a nonempty positive-precision interval.
Stull (2022), Lemma 15, finite minimum. -/
noncomputable def finitePrecisionMinimum
    (P : ℕ → PlanePoint) (n S H : ℕ) : ℝ :=
  sInf {q : ℝ | ∃ r : ℕ,
    S ≤ r ∧ r ≤ H ∧
    q = (precisionComplexityNat
      (euclideanPresentation 2) ∅ (P n)
      (dyadicRadius r) : ℝ) / (r : ℝ)}

/-- The finite minimum of normalized costs is attained at some
positive integer precision, and is below every other
precision's normalized cost.
Stull (2022), Lemma 15, full proof. -/
theorem finitePrecisionMinimum_attained
    (P : ℕ → PlanePoint) (n S H : ℕ)
    (hSH : S ≤ H) :
    ∃ r : ℕ, S ≤ r ∧ r ≤ H ∧
      finitePrecisionMinimum P n S H =
        (precisionComplexityNat
          (euclideanPresentation 2) ∅ (P n)
          (dyadicRadius r) : ℝ) / (r : ℝ) ∧
      ∀ t : ℕ, S ≤ t → t ≤ H →
        finitePrecisionMinimum P n S H ≤
          (precisionComplexityNat
            (euclideanPresentation 2) ∅ (P n)
            (dyadicRadius t) : ℝ) / (t : ℝ) := by
  classical
  let I : Finset ℕ := Finset.Icc S H
  let f : ℕ → ℝ := fun r =>
    (precisionComplexityNat
      (euclideanPresentation 2) ∅ (P n)
      (dyadicRadius r) : ℝ) / (r : ℝ)
  have hI : I.Nonempty := by
    refine ⟨S, ?_⟩
    change S ∈ Finset.Icc S H
    exact Finset.mem_Icc.mpr ⟨le_rfl, hSH⟩
  obtain ⟨r, hrI, hLeast⟩ := I.exists_min_image f hI
  have hrRange : S ≤ r ∧ r ≤ H := by
    exact Finset.mem_Icc.mp hrI
  let values : Set ℝ :=
    {q : ℝ | ∃ t : ℕ, S ≤ t ∧ t ≤ H ∧ q = f t}
  have hrMem : f r ∈ values := by
    change ∃ t : ℕ, S ≤ t ∧ t ≤ H ∧ f r = f t
    exact ⟨r, hrRange.1, hrRange.2, rfl⟩
  have hBelow : ∀ q ∈ values, f r ≤ q := by
    intro q hq
    change ∃ t : ℕ, S ≤ t ∧ t ≤ H ∧ q = f t at hq
    obtain ⟨t, htS, htH, hq⟩ := hq
    rw [hq]
    apply hLeast t
    change t ∈ Finset.Icc S H
    exact Finset.mem_Icc.mpr ⟨htS, htH⟩
  have hBdd : BddBelow values := ⟨f r, hBelow⟩
  have hNonempty : values.Nonempty := ⟨f r, hrMem⟩
  have hEq : finitePrecisionMinimum P n S H = f r := by
    change sInf values = f r
    exact le_antisymm (csInf_le hBdd hrMem)
      (le_csInf hNonempty hBelow)
  refine ⟨r, hrRange.1, hrRange.2, ?_, ?_⟩
  · exact hEq
  · intro t htS htH
    change finitePrecisionMinimum P n S H ≤ f t
    rw [hEq]
    apply hLeast t
    change t ∈ Finset.Icc S H
    exact Finset.mem_Icc.mpr ⟨htS, htH⟩

/-- A uniform difference bound for two adjacent point costs
passes to their finite normalized minima.
Stull (2022), Lemmas 15 and 20(2). -/
theorem finitePrecisionMinimum_step
    (P : ℕ → PlanePoint) (n S H : ℕ)
    (hS : 0 < S) (hSH : S ≤ H)
    (E : ℝ) (hE : 0 ≤ E)
    (hcost : ∀ r : ℕ, S ≤ r → r ≤ H →
      |(precisionComplexityNat (euclideanPresentation 2) ∅
          (P (n + 1)) (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P n) (dyadicRadius r) : ℝ)| ≤ E) :
    |finitePrecisionMinimum P (n + 1) S H -
      finitePrecisionMinimum P n S H| ≤ E / (S : ℝ) := by
  let f : ℕ → ℕ → ℝ := fun k r =>
    (precisionComplexityNat (euclideanPresentation 2) ∅
      (P k) (dyadicRadius r) : ℝ) / (r : ℝ)
  have hSpos : (0 : ℝ) < (S : ℝ) := by
    exact_mod_cast hS
  have hRatio (r : ℕ) (hrS : S ≤ r) (hrH : r ≤ H) :
      |f (n + 1) r - f n r| ≤ E / (S : ℝ) := by
    have hSr : (S : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hrS
    have hrPos : (0 : ℝ) < (r : ℝ) :=
      lt_of_lt_of_le hSpos hSr
    have hCostDiv :
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            (P (n + 1)) (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (P n) (dyadicRadius r) : ℝ)| / (r : ℝ) ≤
          E / (r : ℝ) :=
      div_le_div_of_nonneg_right (hcost r hrS hrH) hrPos.le
    have hDenominator : E / (r : ℝ) ≤ E / (S : ℝ) := by
      apply (div_le_div_iff₀ hrPos hSpos).mpr
      exact mul_le_mul_of_nonneg_left hSr hE
    calc
      |f (n + 1) r - f n r| =
          |(precisionComplexityNat (euclideanPresentation 2) ∅
              (P (n + 1)) (dyadicRadius r) : ℝ) -
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (P n) (dyadicRadius r) : ℝ)| / (r : ℝ) := by
                dsimp only [f]
                rw [← sub_div, abs_div, abs_of_pos hrPos]
      _ ≤ E / (r : ℝ) := hCostDiv
      _ ≤ E / (S : ℝ) := hDenominator
  obtain ⟨r0, hr0S, hr0H, heq0, hAll0⟩ :=
    finitePrecisionMinimum_attained P n S H hSH
  obtain ⟨r1, hr1S, hr1H, heq1, hAll1⟩ :=
    finitePrecisionMinimum_attained P (n + 1) S H hSH
  have hUpper :
      finitePrecisionMinimum P (n + 1) S H -
        finitePrecisionMinimum P n S H ≤ E / (S : ℝ) := by
    have hAt := hAll1 r0 hr0S hr0H
    have hDiff := (abs_le.mp (hRatio r0 hr0S hr0H)).2
    dsimp only [f] at hDiff
    linarith only [hAt, hDiff, heq0]
  have hLower :
      -(E / (S : ℝ)) ≤
        finitePrecisionMinimum P (n + 1) S H -
          finitePrecisionMinimum P n S H := by
    have hAt := hAll0 r1 hr1S hr1H
    have hDiff := (abs_le.mp (hRatio r1 hr1S hr1H)).1
    dsimp only [f] at hDiff
    linarith only [hAt, hDiff, heq1]
  exact abs_le.mpr ⟨hLower, hUpper⟩

/-- A finite sequence with bounded adjacent increments
crossing a closed interval must have one term in it.
Stull (2022), Lemma 15, discrete intermediate value. -/
theorem finitePrecisionMinimum_crosses
    (m : ℕ) (F : ℕ → ℝ) (target δ : ℝ)
    (hδ : 0 < δ)
    (hStart : F 0 ≤ target + δ)
    (hEnd : target - δ ≤ F m)
    (hAdjacent : ∀ n : ℕ, n < m →
      |F (n + 1) - F n| < δ) :
    ∃ n : ℕ, n ≤ m ∧
      target - δ ≤ F n ∧ F n ≤ target + δ := by
  revert hEnd hAdjacent
  induction m with
  | zero =>
      intro hEnd _
      exact ⟨0, le_rfl, hEnd, hStart⟩
  | succ m ih =>
      intro hEnd hAdjacent
      by_cases hMid : target - δ ≤ F m
      · obtain ⟨n, hn, hlower, hupper⟩ :=
          ih hMid (by
            intro k hk
            exact hAdjacent k (by omega))
        exact ⟨n, by omega, hlower, hupper⟩
      · have hBelow : F m < target - δ := lt_of_not_ge hMid
        have hStep : F (m + 1) - F m < δ :=
          (abs_lt.mp (hAdjacent m (Nat.lt_succ_self m))).2
        refine ⟨m + 1, le_rfl, hEnd, ?_⟩
        linarith only [hBelow, hStep, hδ]

/-- The selected reciprocal continuation has a uniform
lower cost at every scale in the block and an upper
witness at some scale in that same block.
Stull (2022), Lemma 15, strengthened full-version form. -/
theorem finitePrecisionMinimum_selects_block
    (P : ℕ → PlanePoint) (m S H : ℕ)
    (hS : 0 < S) (hSH : S ≤ H)
    (target δ : ℝ) (hδ : 0 < δ)
    (hStart : finitePrecisionMinimum P 0 S H ≤ target + δ)
    (hEnd : target - δ ≤ finitePrecisionMinimum P m S H)
    (hAdjacent : ∀ n : ℕ, n < m →
      |finitePrecisionMinimum P (n + 1) S H -
        finitePrecisionMinimum P n S H| < δ) :
    ∃ n : ℕ, n ≤ m ∧
      (∀ r : ℕ, S ≤ r → r ≤ H →
        (target - δ) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (P n) (dyadicRadius r) : ℝ)) ∧
      ∃ r : ℕ, S ≤ r ∧ r ≤ H ∧
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P n) (dyadicRadius r) : ℝ) ≤
          (target + δ) * (r : ℝ) := by
  obtain ⟨n, hn, hMinLower, hMinUpper⟩ :=
    finitePrecisionMinimum_crosses m
      (fun k => finitePrecisionMinimum P k S H)
      target δ hδ hStart hEnd hAdjacent
  obtain ⟨r, hrS, hrH, hEq, hAll⟩ :=
    finitePrecisionMinimum_attained P n S H hSH
  refine ⟨n, hn, ?_, r, hrS, hrH, ?_⟩
  · intro t htS htH
    have htPositive : (0 : ℝ) < (t : ℝ) := by
      have ht : 0 < t := lt_of_lt_of_le hS htS
      exact_mod_cast ht
    have hRate :
        target - δ ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (P n) (dyadicRadius t) : ℝ) / (t : ℝ) :=
      hMinLower.trans (hAll t htS htH)
    exact (le_div_iff₀ htPositive).mp hRate
  · have hrPositive : (0 : ℝ) < (r : ℝ) := by
      have hr : 0 < r := lt_of_lt_of_le hS hrS
      exact_mod_cast hr
    have hRate :
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (P n) (dyadicRadius r) : ℝ) / (r : ℝ) ≤
          target + δ := by
      rw [← hEq]
      exact hMinUpper
    exact (div_le_iff₀ hrPositive).mp hRate

end Kolmogorov.PointToSet
