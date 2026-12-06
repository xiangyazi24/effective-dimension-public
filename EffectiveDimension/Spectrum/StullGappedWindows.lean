/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullGappedParameters

/-!
# The printed first-hitting scales on a tower-gapped line

Stull, arXiv:2102.00134v3, Section 5.2. The printed scales are
`h_0 = 2` and `h_{j+1} = min {h >= 2 h_j : K_h(a,b) <= (d + 2^-(j+1)) h}`.
For line parameters with complexity twice the kept count, every such scale
lies within a few percent of a gap end `9 T_k`, hence the scales grow faster
than `2^(h_j)` from some index on.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem gappedPrecision_cofinal
    (a b d : ℝ) (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
        (dyadicRadius n) : ℝ) ≤ (d + ε) * (n : ℝ) := by
  let f : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
      (dyadicRadius (k + 1)) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)
  have hlim : liminf f atTop = ENNReal.ofReal d := by
    simpa only [f] using
      (staticPointDimension_dyadic_succ_liminf 2 ∅ (lineParameters a b)).symm.trans hDim
  have hmarginENN : ENNReal.ofReal d < ENNReal.ofReal (d + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).2 (by linarith only [hε])
  have hfreq : ∃ᶠ k : ℕ in atTop, f k < ENNReal.ofReal (d + ε) := by
    apply frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [hlim]
    exact hmarginENN
  obtain ⟨k, hk, hkN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have heq : f k = ENNReal.ofReal
      ((precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
        (dyadicRadius (k + 1)) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    dsimp only [f]
    rw [ENNReal.ofReal_div_of_pos hpos]
    simp only [ENNReal.ofReal_natCast]
  rw [heq] at hk
  have hquotNonneg : 0 ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
      (lineParameters a b) (dyadicRadius (k + 1)) : ℝ) / ((k + 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hpos.le
  have hcostRatio := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hquotNonneg).1 hk
  exact ⟨k + 1, by omega, (div_le_iff₀ hpos).1 hcostRatio.le⟩

/-- Stull, arXiv:2102.00134v3, Section 5.2: the printed scale schedule. Each
scale is the least precision at least twice the previous one at which the
parameter complexity is within `2^-j` of the dimension. -/
def IsStullPrintedSchedule (a b d : ℝ) (h : ℕ → ℕ) : Prop :=
  h 0 = 2 ∧ ∀ j,
    IsLeast {r : ℕ | 2 * h j ≤ r ∧
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius r) : ℝ) ≤
      (d + ((2 : ℝ) ^ (j + 1))⁻¹) * (r : ℝ)} (h (j + 1))

/-- The printed scales exist at the actual lower dimension. -/
theorem exists_stull2102_printed_schedule (a b d : ℝ) (hd : 1 < d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d) :
    ∃ h, IsStullPrintedSchedule a b d h := by
  classical
  let hex (j p : ℕ) := gappedPrecision_cofinal a b d (by linarith) hDim
    ((2 : ℝ) ^ (j + 1))⁻¹ (by positivity) (2 * p)
  let h : ℕ → ℕ := Nat.rec 2 (fun j p => Nat.find (hex j p))
  refine ⟨h, rfl, ?_⟩
  intro j
  exact ⟨Nat.find_spec (hex j (h j)), fun _ hr => Nat.find_min' (hex j (h j)) hr⟩

theorem IsStullPrintedSchedule.pow_le {a b d : ℝ} {h : ℕ → ℕ}
    (hh : IsStullPrintedSchedule a b d h) (j : ℕ) : 2 ^ (j + 1) ≤ h j := by
  induction j with
  | zero => simp [hh.1]
  | succ j ih =>
      have := (hh.2 j).1.1
      rw [pow_succ]
      omega

/-- Every scale at which the parameter complexity is within `1/1000` of `16/9`
per bit lies within a few percent of a gap end `9 T_k`. -/
theorem stull2102_gapped_hit_window (a b d C : ℝ) (hd : d ≤ 16 / 9)
    (hlow : ∀ r : ℕ, 2 * ((r : ℝ) - maskOffCount gapMask r) -
        C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
        (dyadicRadius r) : ℝ)) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ ε : ℝ, ε ≤ 1 / 1000 →
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
        (dyadicRadius r) : ℝ) ≤ (d + ε) * (r : ℝ) →
      ∃ k, 1 ≤ k ∧ 89 * gapTower k ≤ 10 * r ∧ 10 * r ≤ 93 * gapTower k := by
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound C (1 / 10000) (by norm_num)
  refine ⟨max R (8 * gapTower 1 + 1), ?_⟩
  intro r hr ε hε hK
  have hrR : R ≤ r := (le_max_left _ _).trans hr
  have hr1 : 8 * gapTower 1 + 1 ≤ r := (le_max_right _ _).trans hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlr := hlow r
  have hRr := hR r hrR
  have hmul : (d + ε) * (r : ℝ) ≤ (16 / 9 + 1 / 1000) * r :=
    mul_le_mul_of_nonneg_right (add_le_add hd hε) hr0
  have hE : (11 * r : ℝ) ≤ 100 * (maskOffCount gapMask r : ℝ) := by
    linarith only [hlr, hRr, hK, hmul]
  have hE' : 11 * r ≤ 100 * maskOffCount gapMask r := by exact_mod_cast hE
  classical
  have hex : ∃ k, r ≤ 8 * gapTower (k + 1) :=
    ⟨r, by have := gapTower_ge (r + 1); omega⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k, r ≤ 8 * gapTower (k + 1) ∧
      ∀ m, m < k → ¬ r ≤ 8 * gapTower (m + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hle := gapOff_count_le k r hk
  have hk1 : 1 ≤ k := by
    by_contra hcon
    have h0 : k = 0 := by omega
    subst h0
    simp only [zero_add] at hk
    omega
  have hprev : 8 * gapTower k < r := by
    have := hmin (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk1] at this
    omega
  have hs := gapTower_earlier_sum_small k hk1
  exact ⟨k, hk1, by omega, by omega⟩

/-- On the printed schedule of a tower-gapped line, from some index on, each
scale lies in a gap-end window and exceeds `2^` of the previous scale. -/
theorem stull2102_printed_schedule_sparse (a b d C : ℝ) (hd : d ≤ 16 / 9)
    (hlow : ∀ r : ℕ, 2 * ((r : ℝ) - maskOffCount gapMask r) -
        C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
        (dyadicRadius r) : ℝ))
    (h : ℕ → ℕ) (hh : IsStullPrintedSchedule a b d h) :
    ∃ J : ℕ, ∀ m ≥ J, 2 ^ h m ≤ h (m + 1) ∧
      ∃ k, 1 ≤ k ∧ 89 * gapTower k ≤ 10 * h m ∧ 10 * h m ≤ 93 * gapTower k := by
  obtain ⟨N, hN⟩ := stull2102_gapped_hit_window a b d C hd hlow
  have hwin : ∀ m ≥ max N 10, ∃ k, 1 ≤ k ∧ 89 * gapTower k ≤ 10 * h (m + 1) ∧
      10 * h (m + 1) ≤ 93 * gapTower k := by
    intro m hm
    have hNle : N ≤ h (m + 1) := by
      have := hh.pow_le (m + 1)
      have h2 : m + 1 + 1 < 2 ^ (m + 1 + 1) := Nat.lt_two_pow_self
      have := (le_max_left N 10).trans hm
      omega
    have hε : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ 1 / 1000 := by
      have h10 : (10 : ℕ) ≤ m := (le_max_right N 10).trans hm
      rw [← one_div, one_div_le_one_div (by positivity) (by norm_num)]
      have h1 : (2 : ℝ) ^ 10 ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1024 : (2 : ℝ) ^ 10 = 1024 := by norm_num
      linarith
    exact hN (h (m + 1)) hNle _ hε (hh.2 m).1.2
  refine ⟨max N 10 + 1, ?_⟩
  intro m hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm' : max N 10 ≤ m' := by omega
  obtain ⟨k, hk1, hk₁, hk₂⟩ := hwin m' hm'
  have hm'' : max N 10 ≤ m' + 1 := by omega
  obtain ⟨k', hk'1, hk'₁, hk'₂⟩ := hwin (m' + 1) hm''
  have hgrow := (hh.2 (m' + 1)).1.1
  have hTk := gapTower_pos k
  have hlt : k < k' := by
    by_contra hcon
    have := gapTower_strictMono.monotone (not_lt.mp hcon)
    omega
  have hT : gapTower (k + 1) ≤ gapTower k' := gapTower_strictMono.monotone hlt
  refine ⟨?_, k, hk1, hk₁, hk₂⟩
  have hpow : 2 ^ h (m' + 1) ≤ 2 ^ (32 * gapTower k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have : gapTower (k + 1) = 2 ^ (32 * gapTower k) := rfl
  omega

end Kolmogorov.PointToSet
