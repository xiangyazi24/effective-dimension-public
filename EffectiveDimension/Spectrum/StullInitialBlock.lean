/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionSelectedScales
import EffectiveDimension.Spectrum.StullReferenceMachine

/-!
# First scales and zero continuations for Stull's construction

Stull, *The dimension spectrum conjecture for planar lines*, arXiv:2102.00134v3,
Section 5.2 and Proposition 16. The first-hitting precision schedule uses
one reference machine throughout. A bounded-deficiency filler can start
with zeros, which the initial stage preserves.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Kolmogorov
open scoped Topology ENNReal Computability

/-- The first-hitting rule from Section 5.2 at lower parameter dimension two. -/
def IsStullFirstHittingSchedule (a b : ℝ) (h : ℕ → ℕ) : Prop :=
  h 0 = 2 ∧ ∀ j,
    IsLeast {r : ℕ | 2 ^ h j ≤ r ∧
      (stullReferencePrecisionNat 2 ∅ (lineParameters a b) r : ℝ) ≤
        (2 + ((2 : ℝ) ^ (j + 1))⁻¹) * (r : ℝ)} (h (j + 1))

private theorem stull_firstHitting_cofinal
    (a b : ℝ)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 = 2)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      (stullReferencePrecisionNat 2 ∅ (lineParameters a b) n : ℝ) ≤ (2 + ε) * (n : ℝ) := by
  obtain ⟨c, hc⟩ := exists_stullReferencePrecisionNat_comparison 2 ∅
  obtain ⟨M, hM⟩ := exists_nat_gt ((c : ℝ) / (ε / 2))
  let p := lineParameters a b
  let f : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  have hlim : liminf f atTop = 2 := by
    simpa only [f, p] using
      (staticPointDimension_dyadic_succ_liminf 2 ∅ (lineParameters a b)).symm.trans hDim
  have hmargin : (2 : ℝ≥0∞) < ENNReal.ofReal (2 + ε / 2) := by
    rw [← ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2 (by linarith)
  have hfreq : ∃ᶠ k : ℕ in atTop, f k < ENNReal.ofReal (2 + ε / 2) := by
    apply frequently_lt_of_liminf_lt (by isBoundedDefault)
    exact hlim ▸ hmargin
  obtain ⟨k, hk, hkN⟩ := (hfreq.and_eventually (eventually_ge_atTop (max N M))).exists
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have heq : f k = ENNReal.ofReal
      ((precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius (k + 1)) : ℝ) /
        ((k + 1 : ℕ) : ℝ)) := by
    dsimp only [f]
    rw [ENNReal.ofReal_div_of_pos hpos]
    simp only [ENNReal.ofReal_natCast]
  rw [heq] at hk
  have hbase := (div_lt_iff₀ hpos).mp
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hk)
  have hc' : (stullReferencePrecisionNat 2 ∅ p (k + 1) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius (k + 1)) : ℝ) + c :=
    by exact_mod_cast (hc p (k + 1)).1
  have hMk : (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (le_max_right N M).trans (hkN.trans (Nat.le_succ k))
  have hcM := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hM
  have hcost := mul_le_mul_of_nonneg_right hMk (by positivity : 0 ≤ ε / 2)
  exact ⟨k + 1, (le_max_left N M).trans (hkN.trans (Nat.le_succ k)), by
    linarith only [hbase, hc', hcM, hcost]⟩

/-- The least admissible precisions exist, and the three-bit parameter
approximation forces the first positive stage to end at precision four. -/
theorem stull2102_exists_firstHittingSchedule
    (a b : ℝ)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 = 2)
    (hNear : dist (rationalEuclideanPoint ![(16 : ℚ), 10]) (lineParameters a b) < dyadicRadius 4) :
    ∃ h : ℕ → ℕ, IsStullFirstHittingSchedule a b h ∧ h 1 = 4 := by
  classical
  let hex (j p : ℕ) := stull_firstHitting_cofinal a b hDim
    (((2 : ℝ) ^ (j + 1))⁻¹) (by positivity) (2 ^ p)
  let h : ℕ → ℕ := fun j => Nat.rec 2 (fun k p => Nat.find (hex k p)) j
  have hzero : h 0 = 2 := rfl
  have hspec (j : ℕ) : IsLeast {r : ℕ | 2 ^ h j ≤ r ∧
      (stullReferencePrecisionNat 2 ∅ (lineParameters a b) r : ℝ) ≤
        (2 + ((2 : ℝ) ^ (j + 1))⁻¹) * (r : ℝ)} (h (j + 1)) :=
    ⟨Nat.find_spec (hex j (h j)), fun _ hr => Nat.find_min' (hex j (h j)) hr⟩
  have hupper : stullReferencePrecisionNat 2 ∅ (lineParameters a b) 4 ≤ 3 :=
    stullReferencePrecisionNat_le_three_line ∅ (lineParameters a b) 4 hNear
  have hcost : (stullReferencePrecisionNat 2 ∅ (lineParameters a b) 4 : ℝ) ≤ 3 :=
    by exact_mod_cast hupper
  have hfirst := hspec 0
  have hfour : 4 ∈ {r : ℕ | 2 ^ h 0 ≤ r ∧
      (stullReferencePrecisionNat 2 ∅ (lineParameters a b) r : ℝ) ≤
        (2 + ((2 : ℝ) ^ (0 + 1))⁻¹) * (r : ℝ)} := by
    refine ⟨by norm_num [hzero], ?_⟩
    exact hcost.trans (by norm_num)
  exact ⟨h, ⟨hzero, hspec⟩, le_antisymm (hfirst.2 hfour) (by simpa [hzero] using hfirst.1.1)⟩

private theorem stull_initial_dyadic_ball_volume (a : ℝ) (n : ℕ) :
    (volume : Measure ℝ) (Metric.ball a (dyadicRadius (n + 6))) =
      (2 : ℝ≥0∞)⁻¹ ^ (n + 5) := by
  rw [Real.volume_ball]
  have hrad : 2 * dyadicRadius (n + 6) = dyadicRadius (n + 5) := by
    change (2 : ℝ) * ((2 : ℝ)⁻¹ ^ (n + 6)) = (2 : ℝ)⁻¹ ^ (n + 5)
    rw [show n + 6 = (n + 5) + 1 by omega, pow_succ]
    ring
  rw [hrad]
  change ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 5)) = (2 : ℝ≥0∞)⁻¹ ^ (n + 5)
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem stull_exists_precision_random_near_zero (B : Set ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x < dyadicRadius 4 ∧ ∀ r : ℕ,
      r ≤ precisionComplexityNat realPresentation B x (dyadicRadius r) + 6 := by
  let U : ℕ → Set ℝ := fun i => Metric.ball (realPresentation.ι i)
    (dyadicRadius (oracleNatComplexity B i + 6))
  have hmeasure : (volume : Measure ℝ) (⋃ i, U i) ≤ (2 : ℝ≥0∞)⁻¹ ^ 5 := by
    calc
      _ ≤ ∑' i : ℕ, volume (U i) := measure_iUnion_le _
      _ = ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ 5 * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity B i := by
        apply tsum_congr
        intro i
        simp only [U]
        rw [stull_initial_dyadic_ball_volume, pow_add, mul_comm]
      _ = (2 : ℝ≥0∞)⁻¹ ^ 5 * (∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity B i) :=
        ENNReal.tsum_mul_left
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 5 * 1 := by
        gcongr
        exact oracle_kraft B
      _ = (2 : ℝ≥0∞)⁻¹ ^ 5 := mul_one _
  have hproper : ¬ Set.Ico (0 : ℝ) (dyadicRadius 4) ⊆ ⋃ i, U i := by
    intro hsub
    have hle := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans hmeasure
    rw [Real.volume_Ico, sub_zero] at hle
    norm_num [dyadicRadius] at hle
    have h2 : (2 : ℝ≥0∞)⁻¹ ^ 5 = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ 5) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    norm_num at hle
  obtain ⟨x, hx, havoid⟩ := Set.not_subset.mp hproper
  refine ⟨x, hx.1, hx.2, ?_⟩
  intro r
  obtain ⟨i, hi, hcost⟩ := staticPointDimensions_attained realPresentation B x
    (dyadicRadius r) (dyadicRadius_pos r)
  have hnat : precisionComplexityNat realPresentation B x (dyadicRadius r) = oracleNatComplexity B i := by
    simp [precisionComplexityNat, hcost]
  rw [hnat]
  by_contra hn
  have hr : oracleNatComplexity B i + 6 ≤ r := by omega
  apply havoid (Set.mem_iUnion.mpr ⟨i, ?_⟩)
  show x ∈ Metric.ball (realPresentation.ι i) (dyadicRadius (oracleNatComplexity B i + 6))
  rw [Metric.mem_ball, dist_comm]
  exact hi.trans_le (dyadicRadius_antitone hr)

private theorem stull_rational_point_one (q : ℚ) :
    rationalEuclideanPoint (fun _ : Fin 1 => q) = euclideanOne (q : ℝ) := by
  apply PiLp.ext
  intro j
  rw [rationalEuclideanPoint_apply]
  rfl

/-- The reference machine has a relatively random filler satisfying (12)
whose first four fractional digits are zero. -/
theorem stull2102_exists_zero_prefix_filler (B : Set ℕ) :
    ∃ (x : ℝ) (D : ℕ), 0 ≤ x ∧ x < dyadicRadius 4 ∧
      (∀ i < 4, signedBinaryBit x i = false) ∧
      IsRelativePrefixRandom B (euclideanOne x) ∧
      ∀ r : ℕ, r ≤ (KP (stullReferenceMachine B)
        (binaryPrefix (signedBinaryBit x) r) []).toNat + D := by
  obtain ⟨x, hx₀, hx₄, hRandom⟩ := stull_exists_precision_random_near_zero B
  obtain ⟨cOne, hOne⟩ := precisionComplexityNat_real_euclideanOne_equiv B
  obtain ⟨cGrid, hGrid⟩ := oracle_output_map_le B binaryPrefixToGridCode
    binaryPrefixToGridCode_computable
  obtain ⟨cRef, hRef⟩ := exists_stullReferenceKP_comparison B
  have hrad : dyadicRadius 4 = (1 / 16 : ℝ) := by norm_num [dyadicRadius]
  have hx₁ : x < 1 := by linarith only [hx₄, hrad]
  have hfloor (k : ℕ) (hk : k ≤ 4) : ⌊(2 : ℝ) ^ k * x⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hk
    norm_num at hpow
    have hprod := mul_le_mul_of_nonneg_right hpow hx₀
    simp only [Int.cast_zero, zero_add]
    exact ⟨by positivity, by linarith only [hprod, hx₄, hrad]⟩
  have hzero (i : ℕ) (hi : i < 4) : signedBinaryBit x i = false := by
    simp [signedBinaryBit, hfloor i hi.le, hfloor (i + 1) (by omega)]
  have hLower (r : ℕ) : r ≤
      precisionComplexityNat (euclideanPresentation 1) B (euclideanOne x) (dyadicRadius r) +
        (cOne + 6) := by
    have hh := (hOne x r).1
    have hr := hRandom r
    omega
  refine ⟨x, cOne + 6 + cGrid + cRef, hx₀, hx₄, hzero, ?_, ?_⟩
  · refine ⟨hx₀, hx₁, (cOne : ℝ) + 6, by positivity, ?_⟩
    intro r
    have h' : (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) B (euclideanOne x) (dyadicRadius r) : ℝ) +
          ((cOne + 6 : ℕ) : ℝ) := by exact_mod_cast hLower r
    have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
    have hp := mul_nonneg (by positivity : 0 ≤ (cOne : ℝ) + 6) hl
    push_cast at h'
    linarith only [h', hp]
  · intro r
    let w := binaryPrefix (signedBinaryBit x) r
    let q := bitsValue w
    have hq : realDyadicFloor x r = q := by
      simpa only [q, w, binaryReal_signedBinaryBit x hx₀ hx₁] using
        binaryReal_realDyadicFloor (signedBinaryBit x) (signedBinaryBit_canonical x) r
    obtain ⟨h₀, h₁⟩ := realDyadicFloor_error x r
    rw [hq] at h₀ h₁
    have hnear : dist (rationalEuclideanPoint (fun _ : Fin 1 => q)) (euclideanOne x) <
        dyadicRadius r := by
      rw [stull_rational_point_one, euclideanOne_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg h₀]
      exact h₁
    have hCost := euclideanPrecisionComplexity_le_rationalVectorCode B 1 (euclideanOne x) r
      (fun _ => q) hnear
    have hMap := hGrid w []
    have hSim := (hRef w []).2
    have hCode : rationalEuclideanVectorCode 1 (fun _ => q) = binaryPrefixToGridCode w := rfl
    rw [hCode] at hCost
    change oracleComplexity B (binaryPrefixToGridCode w) ≤ oracleComplexity B w + cGrid at hMap
    change oracleComplexity B w ≤ (KP (stullReferenceMachine B) w []).toNat + cRef at hSim
    have hLow := hLower r
    change r ≤ (KP (stullReferenceMachine B) w []).toNat + (cOne + 6 + cGrid + cRef)
    omega

/-- The growth condition in a first-hitting schedule. -/
theorem IsStullFirstHittingSchedule.growth {a b : ℝ} {h : ℕ → ℕ}
    (hh : IsStullFirstHittingSchedule a b h) (j : ℕ) : 2 ^ h j ≤ h (j + 1) :=
  (hh.2 j).1.1

private theorem stull_nat_lt_pow_two (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ n := by positivity
      omega

/-- The stage endpoints increase strictly. -/
theorem IsStullFirstHittingSchedule.strictMono {a b : ℝ} {h : ℕ → ℕ}
    (hh : IsStullFirstHittingSchedule a b h) : StrictMono h :=
  strictMono_nat_of_lt_succ fun j => (stull_nat_lt_pow_two (h j)).trans_le (hh.growth j)

/-- A half-rate cut is the integer half of the stage endpoint. -/
theorem stull_half_cut (h : ℕ → ℕ) (j : ℕ) :
    highDimensionIndexedCut (fun _ => (1 / 2 : ℚ)) h j = h j / 2 := by
  unfold highDimensionIndexedCut
  have heq : ((1 / 2 : ℚ) : ℝ) * (h j : ℝ) = (h j : ℝ) / (2 : ℕ) := by
    push_cast
    ring
  rw [heq, Nat.floor_eq_iff (by positivity)]
  have h1 := Nat.div_add_mod (h j) 2
  have h2 := Nat.mod_lt (h j) (by norm_num : 0 < 2)
  have h1' : (h j : ℝ) = 2 * ((h j / 2 : ℕ) : ℝ) + ((h j % 2 : ℕ) : ℝ) := by
    exact_mod_cast h1.symm
  have h2' : ((h j % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ ((h j % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  constructor <;> linarith

private theorem stull_twice_succ_le_pow (n : ℕ) (hn : 4 ≤ n) : 2 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [pow_succ]
      omega

/-- Shifting past the first positive stage gives the strict separation and
square-cut conditions used for fresh-information estimates. -/
theorem IsStullFirstHittingSchedule.shifted_cuts {a b : ℝ} {h : ℕ → ℕ}
    (hh : IsStullFirstHittingSchedule a b h) (hfirst : h 1 = 4) :
    let g := fun j => h (j + 1)
    let q := highDimensionIndexedCut (fun _ => (1 / 2 : ℚ)) g
    (∀ j, 0 < q j ∧ q j < g j ∧ g j < q (j + 1)) ∧
    (∀ j, g j ≤ (q j) ^ 2) := by
  dsimp only
  have hmin (j : ℕ) : 4 ≤ h (j + 1) := by
    rw [← hfirst]
    exact hh.strictMono.monotone (by omega)
  have h16 : 16 ≤ h 2 := by
    have ht := hh.growth 1
    rw [hfirst] at ht
    exact ht
  constructor
  · intro j
    rw [stull_half_cut, stull_half_cut]
    have ht := (stull_twice_succ_le_pow _ (hmin j)).trans (hh.growth (j + 1))
    have hj := hmin j
    omega
  · intro j
    rw [stull_half_cut]
    cases j with
    | zero => norm_num [hfirst]
    | succ j =>
        have hlarge : 16 ≤ h (j + 1 + 1) := h16.trans (hh.strictMono.monotone (by omega))
        have hd : 3 ≤ h (j + 1 + 1) / 2 := by omega
        have hsq := Nat.mul_le_mul_right (h (j + 1 + 1) / 2) hd
        rw [pow_two]
        omega

/-- Copy fresh filler digits and use zero continuations. With its first four
filler digits zero, the first stage lies in the zero dyadic cell. -/
theorem stull2102_exists_zero_continuation_stream
    (a b x : ℝ) (h : ℕ → ℕ) (hh : IsStullFirstHittingSchedule a b h)
    (hfirst : h 1 = 4) (hβ : 0 < a⁻¹ ∧ a⁻¹ < 1 / 8)
    (hzero : ∀ i < 4, signedBinaryBit x i = false) :
    ∃ w : ℕ → Bool,
      IsIndexedReciprocalBlockStream a⁻¹ (fun _ => (1 / 2 : ℚ)) h (fun _ => 0)
        (signedBinaryBit x) w ∧
      IsIndexedReciprocalBlockStream a⁻¹ (fun _ => (1 / 2 : ℚ)) (fun j => h (j + 1))
        (fun _ => 0) (signedBinaryBit x) w ∧
      HasCanonicalBinaryExpansion w ∧
      0 ≤ binaryReal w ∧ binaryReal w < dyadicRadius 4 := by
  let rate : ℕ → ℚ := fun _ => 1 / 2
  let g : ℕ → ℕ := fun j => h (j + 1)
  let q := highDimensionIndexedCut rate g
  have hg : StrictMono g := fun i j hij => hh.strictMono (Nat.add_lt_add_right hij 1)
  obtain ⟨hsep, _⟩ := hh.shifted_cuts hfirst
  have hsep' : ∀ j, 0 < j → g (j - 1) < q j ∧ q j < g j := by
    intro j hj
    have heq : j - 1 + 1 = j := by omega
    have hleft := (hsep (j - 1)).2.2
    rw [heq] at hleft
    exact ⟨hleft, (hsep j).2.1⟩
  obtain ⟨w, hw, _⟩ := exists_indexedReciprocalBlockStream a⁻¹ rate g (fun _ => 0)
    (signedBinaryBit x) hg hsep' (fun _ _ => Nat.zero_le _)
  have hw4 (i : ℕ) (hi : i < 4) : w i = false :=
    (hw.1 i (by simpa only [g, zero_add, hfirst] using hi)).trans (hzero i hi)
  have hmain : IsIndexedReciprocalBlockStream a⁻¹ rate h (fun _ => 0)
      (signedBinaryBit x) w := by
    constructor
    · intro i hi
      rw [hh.1] at hi
      exact (hw4 i (by omega)).trans (hzero i (by omega)).symm
    · intro j hj
      refine ⟨Nat.zero_le _, ?_, ?_⟩
      · intro i hprev hcut
        by_cases h₁ : j = 1
        · subst j
          rw [stull_half_cut, hfirst] at hcut
          norm_num at hcut
          norm_num [hh.1] at hprev
          omega
        · have hj' : 0 < j - 1 := by omega
          have heq : j - 1 + 1 = j := by omega
          have heq' : j - 1 - 1 + 1 = j - 1 := by omega
          exact (hw.2 (j - 1) hj').2.1 i (by
            simpa only [g, heq'] using hprev) (by
            simpa only [g, heq, highDimensionIndexedCut, rate] using hcut)
      · intro i hcut hi
        by_cases h₁ : j = 1
        · subst j
          rw [hfirst] at hi
          rw [hw4 i hi, reciprocalContinuationWord_zero]
          simp
        · have hj' : 0 < j - 1 := by omega
          have heq : j - 1 + 1 = j := by omega
          have hcopy := (hw.2 (j - 1) hj').2.2 i
            (by simpa only [g, heq, highDimensionIndexedCut, rate] using hcut)
            (by simpa only [g, heq] using hi)
          simpa only [g, heq, highDimensionIndexedCut, rate] using hcopy
  have hcan := indexedReciprocalBlockStream_canonical a⁻¹ rate g (fun _ => 0)
    (signedBinaryBit x) w hβ hg (fun j _ => ⟨(hsep j).1, (hsep j).2.1⟩) hw
  have hpre : binaryPrefix w 4 = List.replicate 4 false := by
    apply List.ext_getElem
    · simp only [binaryPrefix_length, List.length_replicate]
    · intro i hi _
      have hi' : i < 4 := by simpa only [binaryPrefix_length] using hi
      simp only [binaryPrefix, List.getElem_map, List.getElem_range,
        List.getElem_replicate, hw4 i hi']
  have hval : bitsValue (binaryPrefix w 4) = 0 := by
    rw [hpre]
    norm_num [bitsValue, bitsNum]
  have hupper := binaryReal_prefix_strict_upper w hcan 4
  rw [hval, Rat.cast_zero, zero_add] at hupper
  have hnonneg : 0 ≤ binaryReal w := by
    unfold binaryReal
    exact tsum_nonneg (by intro i; split_ifs <;> positivity)
  exact ⟨w, hmain, hw, hcan, hnonneg, by
    simpa only [dyadicRadius, inv_pow, one_div] using hupper⟩
