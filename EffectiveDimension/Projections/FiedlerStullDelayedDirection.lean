/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullWeakExistence
import EffectiveDimension.Euclidean.RelativeRandomReal
import EffectiveDimension.Projections.LutzStullTheorem9UniformCounterexample

/-!
# Exact erased-block direction at reciprocal rate

Fiedler–Stull, arXiv:2411.16001v2, equation (14) and Proposition 20.
The erased mask contains every printed block, including the initial
overlapping blocks. The direction profile charges the exact current
erased length and a logarithmic bound for the earlier erasures.
-/

namespace Kolmogorov.PointToSet

open Classical MeasureTheory
open scoped ENNReal Computability BigOperators

noncomputable section

/-- The zero-based positions erased for rate `1 / 10000`. -/
def fiedlerStullDelayedMask : Set ℕ := fiedlerStullBlockMask 10000 0

/-- The printed masked angle obtained from the actual digits of the input. -/
def fiedlerStullDelayedAngle (θ : ℝ) : ℝ :=
  binaryReal (fun i => if i ∈ fiedlerStullDelayedMask then false else signedBinaryBit θ i)

/-- The two printed finite direction rates at `s = 1 / 10000`,
with a stabilized logarithm. -/
def FiedlerStullDelayedDirectionProfile (A : Set ℕ) (e : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (∀ r : ℕ, r ≤ fiedlerStullSparsePrecision n →
      (r : ℝ) - C * finiteFibreAllowance (fiedlerStullSparsePrecision n) ≤
        finiteFibrePointCost A e r) ∧
    (∀ r : ℕ, 10000 * fiedlerStullSparsePrecision n ≤ r →
      r ≤ fiedlerStullSparsePrecision (n + 1) →
      (r : ℝ) - 9999 * (fiedlerStullSparsePrecision n : ℝ) - C * finiteFibreAllowance r ≤
        finiteFibrePointCost A e r)

private theorem delayedErased_before_log (n r : ℕ) (hr : r ≤ fiedlerStullSparsePrecision n) :
    (fiedlerStullErasedCount fiedlerStullDelayedMask r : ℝ) ≤
      10000 * finiteFibreAllowance (fiedlerStullSparsePrecision n) := by
  cases n with
  | zero =>
    have hnone : (Finset.range r).filter (fun i => i ∈ fiedlerStullDelayedMask) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hir, k, -, hk, -⟩ := (Finset.mem_filter.mp hi)
      have hbase := fiedlerStullSparsePrecision_strictMono.monotone (Nat.zero_le k)
      exact (not_lt_of_ge (hbase.trans hk)) ((Finset.mem_range.mp hir).trans_le hr)
    simp only [fiedlerStullErasedCount, hnone, Finset.card_empty, Nat.cast_zero]
    linarith [fsAllowance_one (fiedlerStullSparsePrecision 0)]
  | succ n =>
    have hcount := fswErased_before_next 10000 0 n r hr
    change fiedlerStullErasedCount fiedlerStullDelayedMask r ≤ _ at hcount
    have hcount' : (fiedlerStullErasedCount fiedlerStullDelayedMask r : ℝ) ≤
        10000 * (fiedlerStullSparsePrecision n : ℝ) := by exact_mod_cast hcount
    have hlog : Real.logb 2 (fiedlerStullSparsePrecision (n + 1) : ℝ) =
        (2 : ℝ) ^ fiedlerStullSparsePrecision n := by
      change Real.logb 2 ((2 ^ (2 ^ fiedlerStullSparsePrecision n) : ℕ) : ℝ) = _
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      norm_num
    have hbase : (fiedlerStullSparsePrecision n : ℝ) ≤ (2 : ℝ) ^ fiedlerStullSparsePrecision n :=
      by exact_mod_cast (Nat.lt_two_pow_self (n := fiedlerStullSparsePrecision n)).le
    have hmon : Real.logb 2 (fiedlerStullSparsePrecision (n + 1) : ℝ) ≤
        finiteConditionedLog (fiedlerStullSparsePrecision (n + 1)) := by
      apply Real.logb_le_logb_of_le (by norm_num)
      · have h := fsPrecision_ge (n + 1)
        exact_mod_cast (show 0 < fiedlerStullSparsePrecision (n + 1) by omega)
      · linarith
    rw [hlog] at hmon
    change _ ≤ 10000 * (finiteConditionedLog (fiedlerStullSparsePrecision (n+1)) + 1)
    linarith

private theorem delayedErased_after (n r : ℕ) (hr : r ≤ fiedlerStullSparsePrecision (n + 1)) :
    fiedlerStullErasedCount fiedlerStullDelayedMask r ≤
      fiedlerStullErasedCount fiedlerStullDelayedMask (fiedlerStullSparsePrecision n) +
      9999 * fiedlerStullSparsePrecision n := by
  let a := fiedlerStullSparsePrecision n
  have hsub : (Finset.range r).filter (fun i => i ∈ fiedlerStullDelayedMask) ⊆
      (Finset.range a).filter (fun i => i ∈ fiedlerStullDelayedMask) ∪ Finset.Ico a (10000 * a) := by
    intro i hi
    obtain ⟨hir, hmask⟩ := Finset.mem_filter.mp hi
    by_cases hia : i < a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hia, hmask⟩)
    · obtain ⟨k, -, hk, hk'⟩ := hmask
      have hkn : k ≤ n := by
        by_contra! h
        have hle := fiedlerStullSparsePrecision_strictMono.monotone (show n + 1 ≤ k by omega)
        exact (not_lt_of_ge (hle.trans hk)) ((Finset.mem_range.mp hir).trans_le hr)
      have hi' := hk'.trans_le
        (Nat.mul_le_mul_left 10000 (fiedlerStullSparsePrecision_strictMono.monotone hkn))
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt hia, hi'⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico, show 10000 * a - a = 9999 * a by omega] at hcard
  exact hcard

/-- The retained-digit estimate implies the sharp two-window profile. -/
theorem fiedlerStull_delayedDirection_profile (A : Set ℕ) (e : PlanePoint)
    (h : ∀ r : ℕ, fiedlerStullRetainedCount fiedlerStullDelayedMask r ≤
      precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + 10) :
    FiedlerStullDelayedDirectionProfile A e := by
  have hrate (r : ℕ) : (r : ℝ) - (fiedlerStullErasedCount fiedlerStullDelayedMask r : ℝ) - 10 ≤
      finiteFibrePointCost A e r := by
    have hc : (fiedlerStullRetainedCount fiedlerStullDelayedMask r : ℝ) ≤
        finiteFibrePointCost A e r + 10 := by exact_mod_cast h r
    unfold fiedlerStullRetainedCount at hc
    rw [Nat.cast_sub (fsErasedCount_le _ _)] at hc
    linarith
  refine ⟨10010, by norm_num, fun n => ⟨?_, ?_⟩⟩
  · intro r hr
    linarith [hrate r, delayedErased_before_log n r hr, fsAllowance_one (fiedlerStullSparsePrecision n)]
  · intro r hlow hhigh
    have hc : (fiedlerStullErasedCount fiedlerStullDelayedMask r : ℝ) ≤
        (fiedlerStullErasedCount fiedlerStullDelayedMask (fiedlerStullSparsePrecision n) : ℝ) +
          9999 * (fiedlerStullSparsePrecision n : ℝ) := by
      exact_mod_cast delayedErased_after n r hhigh
    have hm : (fiedlerStullSparsePrecision n : ℝ) ≤ r := by
      exact_mod_cast (show fiedlerStullSparsePrecision n ≤ r by omega)
    have hlog : finiteFibreAllowance (fiedlerStullSparsePrecision n) ≤ finiteFibreAllowance r := by
      apply add_le_add_left
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      linarith
    linarith [hrate r, delayedErased_before_log n _ le_rfl, fsAllowance_one r]

private def delayedAngleBits (θ : ℝ) (i : ℕ) : Bool :=
  if i ∈ fiedlerStullDelayedMask then false else signedBinaryBit θ i

private theorem delayedAngleBits_canonical (θ : ℝ) :
    HasCanonicalBinaryExpansion (delayedAngleBits θ) := by
  intro N
  refine ⟨fiedlerStullSparsePrecision N, by have := fsPrecision_ge N; omega, ?_⟩
  have hm : fiedlerStullSparsePrecision N ∈ fiedlerStullDelayedMask :=
    ⟨N, Nat.zero_le N, le_rfl, by have := fsPrecision_ge N; omega⟩
  simp [delayedAngleBits, hm]

/-- The angle has a zero tail on each of the printed erased intervals. -/
theorem fiedlerStull_delayedAngle_tail (θ : ℝ) (n : ℕ) :
    |fiedlerStullDelayedAngle θ -
      (realDyadicFloor (fiedlerStullDelayedAngle θ) (fiedlerStullSparsePrecision n) : ℝ)| ≤
      dyadicRadius (10000 * fiedlerStullSparsePrecision n) := by
  let a := fiedlerStullSparsePrecision n
  let b := 10000 * a
  let w := delayedAngleBits θ
  have hw := delayedAngleBits_canonical θ
  have hφ : fiedlerStullDelayedAngle θ = binaryReal w := rfl
  have hab : a ≤ b := by dsimp [b]; omega
  have hfloor : realDyadicFloor (binaryReal w) b = realDyadicFloor (binaryReal w) a := by
    rw [binaryReal_realDyadicFloor_sum w hw b, binaryReal_realDyadicFloor_sum w hw a]
    symm
    apply Finset.sum_subset (Finset.range_mono hab)
    intro i hib hia
    have hi₁ : a ≤ i := Nat.le_of_not_gt (fun h => hia (Finset.mem_range.mpr h))
    have hi₂ : i < 10000 * a := Finset.mem_range.mp hib
    have hi : i ∈ fiedlerStullDelayedMask := ⟨n, Nat.zero_le n, hi₁, hi₂⟩
    simp [w, delayedAngleBits, hi]
  have he := realDyadicFloor_error (binaryReal w) b
  rw [hfloor] at he
  rw [hφ, abs_of_nonneg he.1]
  exact he.2.le

/-- Masking preserves the first two digits on the chosen angle interval. -/
theorem fiedlerStull_delayedAngle_mem {θ : ℝ} (hθ : θ ∈ Set.Ico (1/2 : ℝ) (3/4)) :
    fiedlerStullDelayedAngle θ ∈ Set.Icc (1/2 : ℝ) (3/4) := by
  have hθ₀ : 0 ≤ θ := by linarith [hθ.1]
  have hθ₁ : θ < 1 := by linarith [hθ.2]
  have hfloorθ : realDyadicFloor θ 2 = 1 / 2 := by
    unfold realDyadicFloor
    have hf : ⌊θ * (2 : ℝ) ^ 2⌋ = 2 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [hf]
    norm_num
  let w := delayedAngleBits θ
  have hw := delayedAngleBits_canonical θ
  have hφ : fiedlerStullDelayedAngle θ = binaryReal w := rfl
  have hfloor : realDyadicFloor (fiedlerStullDelayedAngle θ) 2 = realDyadicFloor θ 2 := by
    rw [hφ, ← binaryReal_signedBinaryBit θ hθ₀ hθ₁,
      binaryReal_realDyadicFloor_sum w hw,
      binaryReal_realDyadicFloor_sum _ (signedBinaryBit_canonical θ)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hm : i ∉ fiedlerStullDelayedMask := by
      rintro ⟨k, -, hk, -⟩
      have h := fsPrecision_ge k
      omega
    simp [w, delayedAngleBits, hm]
  have h := realDyadicFloor_error (fiedlerStullDelayedAngle θ) 2
  rw [hfloor, hfloorθ] at h
  norm_num [dyadicRadius] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem delayedBinarySummable (w : ℕ → Bool) :
    Summable (fun i : ℕ => (if w i then (1 : ℝ) else 0) / 2 ^ (i + 1)) := by
  let d : ℕ → Fin 2 := fun i => if w i then 1 else 0
  have h : (fun i : ℕ => (if w i then (1 : ℝ) else 0) / 2 ^ (i + 1)) =
      Real.ofDigitsTerm d := by
    funext i
    cases hw : w i <;> simp [d, Real.ofDigitsTerm, hw, div_eq_mul_inv]
  rw [h]
  exact Real.summable_ofDigitsTerm

private theorem delayedAngle_split {θ : ℝ} (hθ : θ ∈ Set.Ico (1/2 : ℝ) (3/4)) :
    fiedlerStullDelayedAngle θ ∈ binaryImage fiedlerStullDelayedMaskᶜ ∧
      ∃ v ∈ binaryImage fiedlerStullDelayedMask, θ = fiedlerStullDelayedAngle θ + v := by
  let u := signedBinaryBit θ
  let w := delayedAngleBits θ
  let v : ℕ → Bool := fun i => if i ∈ fiedlerStullDelayedMask then u i else false
  refine ⟨⟨u, ?_⟩, binaryReal v, ⟨u, rfl⟩, ?_⟩
  · apply congrArg binaryReal
    funext i
    by_cases hi : i ∈ fiedlerStullDelayedMask <;> simp [u, hi]
  have hθ₀ : 0 ≤ θ := by linarith [hθ.1]
  have hθ₁ : θ < 1 := by linarith [hθ.2]
  calc
    θ = binaryReal u := (binaryReal_signedBinaryBit θ hθ₀ hθ₁).symm
    _ = binaryReal w + binaryReal v := by
      unfold binaryReal
      rw [← (delayedBinarySummable w).tsum_add (delayedBinarySummable v)]
      apply tsum_congr
      intro i
      by_cases hi : i ∈ fiedlerStullDelayedMask <;> simp [w, delayedAngleBits, v, u, hi]
    _ = _ := rfl

private theorem delayedKraft_ball {A : Set ℕ} (F : ℕ → Set ℝ) (C : ℝ≥0∞)
    (hF : ∀ i, (volume : Measure ℝ) (F i) ≤ C * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i) :
    (volume : Measure ℝ) (⋃ i, F i) ≤ C := by
  calc
    _ ≤ ∑' i, (volume : Measure ℝ) (F i) := measure_iUnion_le _
    _ ≤ ∑' i, C * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := ENNReal.tsum_le_tsum hF
    _ = C * ∑' i, (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := ENNReal.tsum_mul_left
    _ ≤ C * 1 := by gcongr; exact oracle_kraft A
    _ = C := mul_one _

/-- The printed reciprocal-rate mask of one high-complexity angle realizes
the specified direction profile and the exact long zero intervals. The
same choice works for every scale with one deficiency bound. -/
theorem exists_fiedlerStull_delayedDirection (A : Set ℕ) :
    ∃ θ φ : ℝ, θ ∈ Set.Ico (1/2 : ℝ) (3/4) ∧
      (∀ r : ℕ, r ≤ precisionComplexityNat realPresentation ∅ θ (dyadicRadius r) + 10) ∧
      φ = fiedlerStullDelayedAngle θ ∧
      φ ∈ Set.Icc (1/2 : ℝ) (3/4) ∧
      FiedlerStullDelayedDirectionProfile A (stullProjectionAngle φ) ∧
      (∀ n : ℕ, |φ - (realDyadicFloor φ (fiedlerStullSparsePrecision n) : ℝ)| ≤
        dyadicRadius (10000 * fiedlerStullSparsePrecision n)) := by
  let P := euclideanPresentation 2
  let M := fiedlerStullDelayedMask
  let k (i : ℕ) := oracleNatComplexity A i
  let U (i : ℕ) : Set ℝ :=
    if h : ∃ r : ℕ, k i + 10 ≤ fiedlerStullRetainedCount M r then
      fiedlerStullSplitBall M (P.ι i) (Nat.find h)
    else ∅
  let V (i : ℕ) : Set ℝ :=
    Metric.ball (realPresentation.ι i) (dyadicRadius (oracleNatComplexity ∅ i + 10))
  let ρ : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ 10
  have hU (i : ℕ) :
      (volume : Measure ℝ) (U i) ≤ 17 * ρ * (2 : ℝ≥0∞)⁻¹ ^ k i := by
    dsimp only [U]
    split_ifs with hi
    · have hp : (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M (Nat.find hi) ≤
          (2 : ℝ≥0∞)⁻¹ ^ (k i + 10) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.find_spec hi)
      calc
        _ ≤ 17 * (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M (Nat.find hi) :=
          fiedlerStull_splitBall_volume_le M _ _
        _ ≤ 17 * (2 : ℝ≥0∞)⁻¹ ^ (k i + 10) := by gcongr
        _ = 17 * ρ * (2 : ℝ≥0∞)⁻¹ ^ k i := by
          dsimp only [ρ]
          rw [pow_add]
          ac_rfl
    · simp
  have hV (i : ℕ) : (volume : Measure ℝ) (V i) ≤
      2 * ρ * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity ∅ i := by
    dsimp only [V]
    rw [Real.volume_ball]
    unfold dyadicRadius
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    dsimp only [ρ]
    rw [pow_add]
    exact le_of_eq ((mul_left_comm (2 : ℝ≥0∞) _ _).trans (mul_comm _ _))
  have hcover : (volume : Measure ℝ) ((⋃ i, U i) ∪ (⋃ i, V i)) ≤ 17 * ρ + 2 * ρ :=
    (measure_union_le _ _).trans (add_le_add (delayedKraft_ball U _ hU) (delayedKraft_ball V _ hV))
  have hsmall : 17 * ρ + 2 * ρ < (1 / 4 : ℝ≥0∞) := by
    have hρ : ρ = (1024 : ℝ≥0∞)⁻¹ := by
      dsimp only [ρ]
      rw [← ENNReal.inv_pow]
      norm_num
    rw [← add_mul, hρ]
    rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have hq : (1 / 4 : ℝ≥0∞) * 1024 = 256 := by
      rw [show (1024 : ℝ≥0∞) = 4 * 256 by norm_num, ← mul_assoc,
        ENNReal.div_mul_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)]
      norm_num
    rw [hq]
    norm_num
  have hproper : ¬ Set.Ico (1/2 : ℝ) (3/4) ⊆ (⋃ i, U i) ∪ (⋃ i, V i) := by
    intro hsub
    have hvol : (volume : Measure ℝ) (Set.Ico (1/2 : ℝ) (3/4)) = 1 / 4 := by
      rw [Real.volume_Ico,
        show (3 / 4 : ℝ) - 1 / 2 = (4 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
        ENNReal.ofReal_ofNat, one_div]
    have h := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans hcover
    rw [hvol] at h
    exact (not_lt_of_ge h) hsmall
  obtain ⟨θ, hθ, havoid⟩ := Set.not_subset.mp hproper
  let φ := fiedlerStullDelayedAngle θ
  obtain ⟨hφ, v, hv, hsplit⟩ := delayedAngle_split hθ
  have hT (r : ℕ) : fiedlerStullRetainedCount M r ≤
      precisionComplexityNat P A (stullProjectionAngle φ) (dyadicRadius r) + 10 := by
    obtain ⟨i, hi, hki⟩ := staticPointDimensions_attained P A (stullProjectionAngle φ)
      (dyadicRadius r) (dyadicRadius_pos r)
    have hcost : precisionComplexityNat P A (stullProjectionAngle φ) (dyadicRadius r) = k i := by
      unfold precisionComplexityNat
      rw [hki, ENat.toNat_natCast]
    rw [hcost]
    by_contra! hbad
    have hcond : k i + 10 ≤ fiedlerStullRetainedCount M r := hbad.le
    have hex : ∃ s : ℕ, k i + 10 ≤ fiedlerStullRetainedCount M s := ⟨r, hcond⟩
    have hmin : Nat.find hex ≤ r := Nat.find_le hcond
    have hmem : θ ∈ U i := by
      dsimp only [U]
      rw [dite_eq_left hex]
      exact ⟨φ, hφ, v, hv, hsplit, by
        rw [dist_comm]
        exact hi.trans_le (dyadicRadius_antitone hmin)⟩
    exact havoid (Or.inl (Set.mem_iUnion.mpr ⟨i, hmem⟩))
  have hR (r : ℕ) : r ≤ precisionComplexityNat realPresentation ∅ θ (dyadicRadius r) + 10 := by
    obtain ⟨i, hi, hki⟩ := staticPointDimensions_attained realPresentation ∅ θ
      (dyadicRadius r) (dyadicRadius_pos r)
    have hcost : precisionComplexityNat realPresentation ∅ θ (dyadicRadius r) = oracleNatComplexity ∅ i := by
      unfold precisionComplexityNat
      rw [hki, ENat.toNat_natCast]
    rw [hcost]
    by_contra! hbad
    have hmem : θ ∈ V i := by
      apply Metric.mem_ball.mpr
      rw [dist_comm]
      exact hi.trans_le (dyadicRadius_antitone hbad.le)
    exact havoid (Or.inr (Set.mem_iUnion.mpr ⟨i, hmem⟩))
  exact ⟨θ, φ, hθ, hR, rfl, fiedlerStull_delayedAngle_mem hθ,
    fiedlerStull_delayedDirection_profile A _ hT, fiedlerStull_delayedAngle_tail θ⟩

/-- Membership in the direction set of equation (14) and its two
oracle-rate inequalities at reciprocal rate `1 / 10000`. -/
def FiedlerStullPrintedDelayedDirection (A : Set ℕ) (e : PlanePoint) : Prop :=
  (∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℕ, 0 < r →
      (r : ℝ) - c * Real.logb 2 (r : ℝ) ≤
        (precisionComplexityNat realPresentation ∅ θ (dyadicRadius r) : ℝ)) ∧
    e = stullProjectionAngle (fiedlerStullDelayedAngle θ)) ∧
  ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ,
    (∀ r : ℕ, r ≤ fiedlerStullSparsePrecision n →
      (r : ℝ) - c * Real.logb 2 (fiedlerStullSparsePrecision n : ℝ) ≤
        finiteFibrePointCost A e r) ∧
    (∀ r : ℕ, 10000 * fiedlerStullSparsePrecision n ≤ r →
      r ≤ fiedlerStullSparsePrecision (n + 1) →
      (r : ℝ) - 9999 * (fiedlerStullSparsePrecision n : ℝ) - c * Real.logb 2 (r : ℝ) ≤
        finiteFibrePointCost A e r)

private theorem delayedLog_two_le (r : ℕ) (hr : 2 ≤ r) : 1 ≤ Real.logb 2 (r : ℝ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := zero_lt_two.trans_le hr'
  rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
  simpa using hr'

private theorem delayedAllowance_le (r : ℕ) (hr : 2 ≤ r) :
    finiteFibreAllowance r ≤ 3 * Real.logb 2 (r : ℝ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog := delayedLog_two_le r hr
  have hle : Real.logb 2 ((r : ℝ) + 2) ≤ Real.logb 2 (2 * (r : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hpos : (0 : ℝ) < r := zero_lt_two.trans_le hr'
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne',
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hle
  unfold finiteFibreAllowance finiteConditionedLog
  linarith

/-- The high-complexity angle and its exact digit mask produce a
direction satisfying the printed rates. -/
theorem fiedlerStull_printedDelayedDirection_of_profile (A : Set ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Ico (1/2 : ℝ) (3/4))
    (hθK : ∀ r : ℕ, r ≤ precisionComplexityNat realPresentation ∅ θ (dyadicRadius r) + 10)
    (hprofile : FiedlerStullDelayedDirectionProfile A
      (stullProjectionAngle (fiedlerStullDelayedAngle θ))) :
    FiedlerStullPrintedDelayedDirection A (stullProjectionAngle (fiedlerStullDelayedAngle θ)) := by
  refine ⟨⟨θ, by linarith [hθ.1], by linarith [hθ.2, Real.pi_gt_three], ?_, rfl⟩, ?_⟩
  · refine ⟨10, by norm_num, fun r hr => ?_⟩
    by_cases hr₂ : 2 ≤ r
    · have hk : (r : ℝ) ≤ (precisionComplexityNat realPresentation ∅ θ (dyadicRadius r) : ℝ) + 10 :=
        by exact_mod_cast hθK r
      linarith [delayedLog_two_le r hr₂]
    · have hr₁ : r = 1 := by omega
      subst r
      obtain ⟨i, -, hi⟩ := staticPointDimensions_attained realPresentation ∅ θ
        (dyadicRadius 1) (dyadicRadius_pos 1)
      have hk : precisionComplexityNat realPresentation ∅ θ (dyadicRadius 1) =
          oracleNatComplexity ∅ i := by
        unfold precisionComplexityNat
        rw [hi, ENat.toNat_natCast]
      rw [hk]
      norm_num
      exact_mod_cast lsT9_complexity_pos ∅ i
  · obtain ⟨c, hc, h⟩ := hprofile
    refine ⟨3 * c, by positivity, fun n => ⟨?_, ?_⟩⟩
    · intro r hr
      have ha : 2 ≤ fiedlerStullSparsePrecision n := by have := fsPrecision_ge n; omega
      have he := mul_le_mul_of_nonneg_left (delayedAllowance_le _ ha) hc
      linarith [(h n).1 r hr]
    · intro r hlow hhigh
      have hr : 2 ≤ r := by have := fsPrecision_ge n; omega
      have he := mul_le_mul_of_nonneg_left (delayedAllowance_le r hr) hc
      linarith [(h n).2 r hlow hhigh]

/-- There is a direction in the printed family with the required
long zero intervals. -/
theorem exists_fiedlerStull_printedDelayedDirection (A : Set ℕ) :
    ∃ φ ∈ Set.Icc (1/2 : ℝ) (3/4),
      FiedlerStullPrintedDelayedDirection A (stullProjectionAngle φ) ∧
      (∀ n : ℕ, |φ - (realDyadicFloor φ (fiedlerStullSparsePrecision n) : ℝ)| ≤
        dyadicRadius (10000 * fiedlerStullSparsePrecision n)) := by
  obtain ⟨θ, φ, hθ, hθK, rfl, hφ, hprofile, htail⟩ := exists_fiedlerStull_delayedDirection A
  exact ⟨_, hφ, fiedlerStull_printedDelayedDirection_of_profile A θ hθ hθK hprofile, htail⟩

end

end Kolmogorov.PointToSet
