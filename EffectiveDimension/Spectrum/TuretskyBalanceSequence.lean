/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.PointsOnLines
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Dimension.Mayordomo

/-!
# Alternating precision choices for the dimension-one level set

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Theorem 1, citing Turetsky. Starting at a point of a closed set, alternate
local information gains and first crossings below the target rate one.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal
open Kolmogorov.Gale (natRate frequently_real_lt_of_liminf_natRate_lt)

/-- Unrelativized ball precision complexity in the dimension-one argument. -/
noncomputable abbrev turetskyPrecision {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ℕ :=
  precisionComplexityNat (euclideanPresentation n) ∅ z (dyadicRadius r)

/-- The lower effective dimension associated with `turetskyPrecision`. -/
noncomputable abbrev turetskyDimension {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (staticPointDimensions (euclideanPresentation n) ∅ z).1

/-- The logarithmic coding allowance at precision `r`. -/
noncomputable def turetskyLog (r : ℕ) : ℝ := Real.logb 2 ((r : ℝ) + 2) + 1

theorem turetskyLog_one_le (r : ℕ) : 1 ≤ turetskyLog r := by
  have h := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show (1 : ℝ) ≤ (r : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) r])
  unfold turetskyLog
  linarith

theorem turetskyLog_mono : Monotone turetskyLog := by
  intro r s hrs
  unfold turetskyLog
  exact add_le_add (Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hrs 2)) le_rfl

theorem turetskyDimension_eq_liminf {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    turetskyDimension z = liminf (natRate (turetskyPrecision z)) atTop := by
  unfold turetskyDimension
  rw [staticPointDimension_dyadic_succ_liminf]
  exact liminf_nat_add (natRate (turetskyPrecision z)) 1

private theorem exists_precision_below_rate_one {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : turetskyDimension z < 1) (r : ℕ) : ∃ s > r, turetskyPrecision z s ≤ s := by
  have hl : liminf (natRate (turetskyPrecision z)) atTop < ENNReal.ofReal 1 := by
    rw [← turetskyDimension_eq_liminf, ENNReal.ofReal_one]
    exact hz
  have hf := frequently_real_lt_of_liminf_natRate_lt (turetskyPrecision z) 1 hl
  obtain ⟨s, hs, hrs⟩ := (hf.and_eventually (eventually_gt_atTop r)).exists
  use s, hrs
  have hs' : (turetskyPrecision z s : ℝ) ≤ (s : ℝ) := by simpa only [one_mul] using hs.le
  exact_mod_cast hs'

/-- One step either gains information at a prescribed nearby scale or moves
onto the first scale where the next point falls below rate one. -/
structure TuretskyBalanceStep {n : ℕ} (M Cg Cs : ℝ) (i r s : ℕ)
    (p q : EuclideanSpace ℝ (Fin n)) : Prop where
  increasing : r < s
  nearby : dist q p ≤ M * dyadicRadius r
  rise : turetskyPrecision p r ≤ r → s = r + (i + 1) ∧
    (turetskyPrecision p r : ℝ) + (i + 1 : ℕ) ≤
      (turetskyPrecision q s : ℝ) + Cg * turetskyLog s
  crossing : r < turetskyPrecision p r → turetskyPrecision q s ≤ s ∧
    (s : ℝ) ≤ (turetskyPrecision q s : ℝ) + 1 + Cs * turetskyLog s ∧
    ∀ j, r < j → j < s → j < turetskyPrecision q j

/-- A local gain estimate in a fixed neighborhood of the initial point. -/
def TuretskyLocalGain {n : ℕ} (Z : Set (EuclideanSpace ℝ (Fin n)))
    (p₀ : EuclideanSpace ℝ (Fin n)) (l₀ : ℕ) (M Cg : ℝ) : Prop :=
  ∀ p ∈ Z, dist p p₀ ≤ 2 * M * dyadicRadius l₀ → ∀ l ≥ l₀, ∀ (k : ℕ), 1 ≤ k →
    ∃ q ∈ Z, dist q p ≤ M * dyadicRadius l ∧
      (turetskyPrecision p l : ℝ) + (k : ℝ) ≤
        (turetskyPrecision q (l + k) : ℝ) + Cg * turetskyLog (l + k)

/-- The complexity comparison used for changes of location at fixed precision. -/
def TuretskyPrecisionStability (n : ℕ) (M Cs : ℝ) : Prop :=
  ∀ (p q : EuclideanSpace ℝ (Fin n)) (r : ℕ),
    dist p q ≤ 2 * M * dyadicRadius r →
      |(turetskyPrecision p r : ℝ) - (turetskyPrecision q r : ℝ)| ≤ Cs * turetskyLog r

/-- Local density of points of lower effective dimension at most one. -/
def TuretskyLowDimensionDense {n : ℕ} (Z : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ Z, ∀ ε : ℝ, 0 < ε → ∃ q ∈ Z, dist q p < ε ∧ turetskyDimension q ≤ 1

private theorem exists_turetskyBalanceStep {n : ℕ} {Z : Set (EuclideanSpace ℝ (Fin n))}
    {p₀ p : EuclideanSpace ℝ (Fin n)} {l₀ r i : ℕ} {M Cg Cs : ℝ}
    (hM : 0 < M) (hCs : 0 ≤ Cs) (hgain : TuretskyLocalGain Z p₀ l₀ M Cg)
    (hstable : TuretskyPrecisionStability n M Cs) (hdense : TuretskyLowDimensionDense Z)
    (hnone : ∀ z ∈ Z, turetskyDimension z ≠ 1)
    (hp : p ∈ Z) (hnear : dist p p₀ ≤ 2 * M * dyadicRadius l₀) (hr : l₀ ≤ r) :
    ∃ (q : EuclideanSpace ℝ (Fin n)) (s : ℕ), q ∈ Z ∧
      TuretskyBalanceStep M Cg Cs i r s p q := by
  by_cases hthreshold : turetskyPrecision p r ≤ r
  · obtain ⟨q, hq, hdist, hK⟩ := hgain p hp hnear r hr (i + 1) (by omega)
    refine ⟨q, r + (i + 1), hq, ⟨by omega, hdist, fun _ => ⟨rfl, hK⟩, ?_⟩⟩
    exact fun h => (Nat.not_lt_of_ge hthreshold h).elim
  · obtain ⟨q, hq, hdist, hdim⟩ := hdense p hp (M * dyadicRadius r)
      (mul_pos hM (dyadicRadius_pos r))
    have hex := exists_precision_below_rate_one q (lt_of_le_of_ne hdim (hnone q hq)) r
    let s := Nat.find hex
    obtain ⟨hrs, hs⟩ := Nat.find_spec hex
    have hinterior (j : ℕ) (hrj : r < j) (hjs : j < s) : j < turetskyPrecision q j := by
      exact lt_of_not_ge fun hj => Nat.find_min hex hjs ⟨hrj, hj⟩
    refine ⟨q, s, hq, ⟨hrs, hdist.le, ?_, fun _ => ⟨hs, ?_, hinterior⟩⟩⟩
    · exact fun h => (hthreshold h).elim
    · by_cases hsucc : s = r + 1
      · have hdist' : dist q p ≤ 2 * M * dyadicRadius r :=
          hdist.le.trans (by nlinarith [mul_pos hM (dyadicRadius_pos r)])
        have hstab := (abs_le.mp (hstable q p r hdist')).1
        have hmono : (turetskyPrecision q r : ℝ) ≤ (turetskyPrecision q s : ℝ) := by
          exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone n ∅ q r s hrs.le
        have hstrict : (r : ℝ) < (turetskyPrecision p r : ℝ) := by exact_mod_cast lt_of_not_ge hthreshold
        have hsreal : (s : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hsucc
        have hlog := mul_le_mul_of_nonneg_left (turetskyLog_mono hrs.le) hCs
        linarith only [hstab, hmono, hstrict, hsreal, hlog]
      · have hprev := hinterior (s - 1) (by omega) (by omega)
        have hmono : turetskyPrecision q (s - 1) ≤ turetskyPrecision q s :=
          euclideanPrecisionComplexityNat_scale_monotone n ∅ q (s - 1) s (by omega)
        have hNat : s ≤ turetskyPrecision q s + 1 := by omega
        have hReal : (s : ℝ) ≤ (turetskyPrecision q s : ℝ) + 1 := by exact_mod_cast hNat
        exact hReal.trans (le_add_of_nonneg_right (mul_nonneg hCs
          ((by norm_num : (0 : ℝ) ≤ 1).trans (turetskyLog_one_le s))))

theorem turetskyRadius_succ (r : ℕ) : dyadicRadius (r + 1) = dyadicRadius r / 2 := by
  unfold dyadicRadius
  rw [pow_succ]
  ring

/-- An alternating choice sequence. Its data are a point and a precision
for each stage, and its step fields record where information was gained. -/
structure TuretskyBalanceSequence {n : ℕ} (Z : Set (EuclideanSpace ℝ (Fin n))) (M Cg Cs : ℝ) where
  point : ℕ → EuclideanSpace ℝ (Fin n)
  precision : ℕ → ℕ
  mem : ∀ i, point i ∈ Z
  step : ∀ i, TuretskyBalanceStep M Cg Cs i (precision i) (precision (i + 1))
    (point i) (point (i + 1))

/-- Dependent choice of the alternating sequence inside the neighborhood
where the local gain estimate is uniform. -/
theorem exists_turetskyBalanceSequence {n : ℕ} {Z : Set (EuclideanSpace ℝ (Fin n))}
    {p₀ : EuclideanSpace ℝ (Fin n)} {l₀ : ℕ} {M Cg Cs : ℝ} (hp₀ : p₀ ∈ Z)
    (hM : 0 < M) (hCs : 0 ≤ Cs) (hgain : TuretskyLocalGain Z p₀ l₀ M Cg)
    (hstable : TuretskyPrecisionStability n M Cs) (hdense : TuretskyLowDimensionDense Z)
    (hnone : ∀ z ∈ Z, turetskyDimension z ≠ 1) :
    ∃ t : TuretskyBalanceSequence Z M Cg Cs, t.precision 0 = l₀ := by
  classical
  let State := {w : EuclideanSpace ℝ (Fin n) × ℕ // w.1 ∈ Z ∧ l₀ ≤ w.2 ∧
    dist w.1 p₀ ≤ 2 * M * (dyadicRadius l₀ - dyadicRadius w.2)}
  have hex (i : ℕ) (w : State) : ∃ v : State,
      TuretskyBalanceStep M Cg Cs i w.val.2 v.val.2 w.val.1 v.val.1 := by
    have hnear : dist w.val.1 p₀ ≤ 2 * M * dyadicRadius l₀ :=
      w.property.2.2.trans (by nlinarith [mul_nonneg hM.le (dyadicRadius_pos w.val.2).le])
    obtain ⟨q, s, hq, hstep⟩ := exists_turetskyBalanceStep (i := i) hM hCs hgain hstable hdense
      hnone w.property.1 hnear w.property.2.1
    have hhalf : dyadicRadius s ≤ dyadicRadius w.val.2 / 2 := by
      rw [← turetskyRadius_succ]
      exact dyadicRadius_antitone hstep.increasing
    have hbound : dist q p₀ ≤ 2 * M * (dyadicRadius l₀ - dyadicRadius s) := by
      have htri := dist_triangle q w.val.1 p₀
      have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * M by positivity)
      linarith only [htri, hstep.nearby, w.property.2.2, hmul]
    exact ⟨⟨(q, s), hq, w.property.2.1.trans hstep.increasing.le, hbound⟩, hstep⟩
  let init : State := ⟨(p₀, l₀), hp₀, le_rfl, by simp⟩
  let seq : ℕ → State := Nat.rec init (fun i w => Classical.choose (hex i w))
  refine ⟨⟨fun i => (seq i).val.1, fun i => (seq i).val.2, fun i => (seq i).property.1,
    fun i => ?_⟩, rfl⟩
  exact Classical.choose_spec (hex i (seq i))

end Kolmogorov.PointToSet
