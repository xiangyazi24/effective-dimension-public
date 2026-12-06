/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullTheoremTenCounterexample
import EffectiveDimension.Projections.OptimalOracleProjectionAngle
import EffectiveDimension.Optimal.EpochMaskCount
import EffectiveDimension.Projections.OptimalHausdorffProductRates
import EffectiveDimension.Projections.ProjectionScaleConsequences
import EffectiveDimension.Projections.LutzStullSingleScaleChain
import EffectiveDimension.Projections.LutzStullSingleScale

/-!
# Lutz–Stull, Theorem 9: the printed uniform constant is false

Lutz–Stull, *Projection theorems using effective dimension* (arXiv 1711.02124v2,
Theorem 9; journal Theorem 4.1) bounds `K^{A,e}_r(e·z)` from below by
`η'r − ε'r − (2nε'/(1−η'))r − K(2ε') − K(η') − O_z(log r)`, with a constant that
depends on `z` but not on the rational `η'`.  The proof applies Lemma 8, whose
constant depends on `η`.

This file proves that the uniform reading is false already for `n = 2`,
`A = ∅` (`not_lutzStullTheorem9PlanarPrinted`).  The witness:

* `e` is a direction with `K_s(e) ≥ s − log s` at every precision
  (`lsT9_direction`, a measure argument on the half circle);
* `z` is a plane point whose complexity profile is `2·M(r) ± O(log r)`, where
  `M` counts a mask that is on at multiples of four except at `4k²`
  (`lsT9_maskPlanePoint`), so `dim z = 1/2` but `2M(r) ≤ r/2 − √r` at
  `r = 16^{i+1}`;
* at `r = 16^{i+1}` take `η' = 1/2 − 1/(2·4^{i+1})` and
  `ε' = D(4i+6)/16^{i+1}`.  The printed lower bound is `r/2 − √r/2 − O(i)`,
  while `K_r(e·z) ≤ K_r(z) + O(log r) ≤ r/2 − √r + O(i)`.

-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal Computability
open Filter

/-- Chord length on the unit circle. -/
theorem lsT9_angle_dist (θ φ : ℝ) :
    dist (stullProjectionAngle θ) (stullProjectionAngle φ) = 2 * |Real.sin ((θ - φ) / 2)| := by
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ i, dist (stullProjectionAngle θ i) (stullProjectionAngle φ i) ^ 2) =
      (2 * |Real.sin ((θ - φ) / 2)|) ^ 2 := by
    simp only [Fin.sum_univ_two, stullProjectionAngle, Real.dist_eq, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : Real.cos (θ - φ) = 1 - 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
      set v := (θ - φ) / 2 with hv
      have e : θ - φ = 2 * v := by rw [hv]; ring
      rw [e, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq v
      nlinarith
    have h2 := Real.cos_sub θ φ
    have h3 := Real.sin_sq_add_cos_sq θ
    have h4 := Real.sin_sq_add_cos_sq φ
    rw [mul_pow, sq_abs]
    nlinarith
  rw [hsum, Real.sqrt_sq (by positivity)]

/-- On a half circle, the angle difference is controlled by the chord. -/
theorem lsT9_angle_le_dist {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (hφ : φ ∈ Set.Icc 0 Real.pi) :
    |θ - φ| ≤ Real.pi / 2 * dist (stullProjectionAngle θ) (stullProjectionAngle φ) := by
  rw [lsT9_angle_dist]
  set u := (θ - φ) / 2
  have hu : |u| ≤ Real.pi / 2 := by
    rw [abs_le]; constructor <;> simp only [u] <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
  have hj : 2 / Real.pi * |u| ≤ |Real.sin u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      have := Real.mul_le_sin h (by rw [abs_of_nonneg h] at hu; exact hu)
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h]
      have hu' : -u ≤ Real.pi / 2 := by rw [abs_of_nonpos h] at hu; exact hu
      have := Real.mul_le_sin (by linarith) hu'
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have hθφ : |θ - φ| = 2 * |u| := by
    simp only [u, abs_div, abs_two]; ring
  rw [hθφ]
  have hpi := Real.pi_pos
  have : 2 * |u| = Real.pi / 2 * (2 * (2 / Real.pi * |u|)) := by field_simp
  rw [this]
  gcongr


/-- The set of half-circle angles whose direction lies near a point is an arc of length
at most `2πρ`. -/
theorem lsT9_arc_volume (q : PlanePoint) (ρ : ℝ) :
    volume {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ dist q (stullProjectionAngle θ) < ρ} ≤
      ENNReal.ofReal (2 * Real.pi * ρ) := by
  set S := {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ dist q (stullProjectionAngle θ) < ρ}
  rcases Set.eq_empty_or_nonempty S with he | ⟨θ₀, hθ₀I, hθ₀q⟩
  · rw [he, measure_empty]; exact bot_le
  have hsub : S ⊆ Set.Ioo (θ₀ - Real.pi * ρ) (θ₀ + Real.pi * ρ) := by
    rintro θ ⟨hθI, hθq⟩
    have h1 := lsT9_angle_le_dist hθI hθ₀I
    have h2 : dist (stullProjectionAngle θ) (stullProjectionAngle θ₀) < 2 * ρ := by
      have := dist_triangle (stullProjectionAngle θ) q (stullProjectionAngle θ₀)
      rw [dist_comm (stullProjectionAngle θ) q] at this
      linarith
    have hpi := Real.pi_pos
    have h3 : |θ - θ₀| < Real.pi * ρ := by
      calc |θ - θ₀| ≤ Real.pi / 2 * dist (stullProjectionAngle θ) (stullProjectionAngle θ₀) := h1
        _ < Real.pi / 2 * (2 * ρ) := by gcongr
        _ = Real.pi * ρ := by ring
    rw [abs_lt] at h3
    exact ⟨by linarith, by linarith⟩
  calc volume S ≤ volume (Set.Ioo (θ₀ - Real.pi * ρ) (θ₀ + Real.pi * ρ)) := measure_mono hsub
    _ = ENNReal.ofReal (2 * Real.pi * ρ) := by rw [Real.volume_Ioo]; congr 1; ring

/-- Every natural number has positive prefix complexity, by the Kraft inequality. -/
theorem lsT9_complexity_pos (A : Set ℕ) (i : ℕ) : 1 ≤ oracleNatComplexity A i := by
  by_contra h
  have h0 : oracleNatComplexity A i = 0 := by omega
  have hne : i ≠ i + 1 := by omega
  have hsum := ENNReal.sum_le_tsum (f := fun j => (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A j)
    ({i, i + 1} : Finset ℕ)
  rw [Finset.sum_pair hne, h0, pow_zero] at hsum
  have hk := (hsum.trans (oracle_kraft A))
  have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (i + 1) :=
    ENNReal.pow_pos (by norm_num) _
  have hlt : (1 : ℝ≥0∞) < 1 + (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (i + 1) :=
    ENNReal.lt_add_right (by norm_num) hpos.ne'
  exact absurd hk (not_le.mpr hlt)

/-- A complexity below `s - log₂ s` forces the scale to carry a factor-three gain. -/
theorem lsT9_pow_bound (k s : ℕ) (hk : 1 ≤ k) (h : (k : ℝ) < s - Real.logb 2 s) :
    3 * dyadicRadius s ≤ (2 : ℝ)⁻¹ ^ k := by
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; simp at h; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    · exact h0
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hlog0 : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) hsR
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2 : (2 : ℝ) ≤ s := by
    have : (1 : ℝ) < s := by linarith
    have : 1 < s := by exact_mod_cast this
    exact_mod_cast this
  have hlog1 : 1 ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hs2
  have hs3 : (3 : ℝ) ≤ s := by
    have : (2 : ℝ) < s := by linarith
    have : 2 < s := by exact_mod_cast this
    exact_mod_cast this
  have hspos : (0 : ℝ) < s := by linarith
  -- 2^k * s < 2^s
  have hexp : (2 : ℝ) ^ (k : ℝ) < (2 : ℝ) ^ ((s : ℝ) - Real.logb 2 s) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hspos,
    Real.rpow_natCast, Real.rpow_natCast] at hexp
  have hkey : (2 : ℝ) ^ k * s < 2 ^ s := by
    rwa [lt_div_iff₀ hspos] at hexp
  unfold dyadicRadius
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2s]
  rw [inv_mul_eq_div, le_div_iff₀ h2k]
  nlinarith


/-- There is a unit direction whose precision complexity is at least `s - log₂ s` at every
dyadic scale `s`, with no additive constant. -/
theorem lsT9_direction : ∃ θ : ℝ, ∀ s : ℕ,
    (s : ℝ) - Real.logb 2 s ≤
      precisionComplexityNat (euclideanPresentation 2) ∅ (stullProjectionAngle θ)
        (dyadicRadius s) := by
  classical
  let P := euclideanPresentation 2
  let k (i : ℕ) := oracleNatComplexity (∅ : Set ℕ) i
  let U (i : ℕ) : Set ℝ :=
    if h : ∃ s : ℕ, (k i : ℝ) < s - Real.logb 2 s then
      {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧
        dist (P.ι i) (stullProjectionAngle θ) < dyadicRadius (Nat.find h)}
    else ∅
  let H : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi / 3)
  have hU (i : ℕ) : volume (U i) ≤ H * (2 : ℝ≥0∞)⁻¹ ^ k i := by
    dsimp only [U]
    split_ifs with hi
    · have hb := lsT9_pow_bound (k i) (Nat.find hi) (lsT9_complexity_pos _ i)
        (Nat.find_spec hi)
      calc _ ≤ ENNReal.ofReal (2 * Real.pi * dyadicRadius (Nat.find hi)) := lsT9_arc_volume _ _
        _ ≤ ENNReal.ofReal (2 * Real.pi / 3 * (2 : ℝ)⁻¹ ^ k i) := by
          apply ENNReal.ofReal_le_ofReal
          have hpi := Real.pi_pos
          nlinarith
        _ = H * (2 : ℝ≥0∞)⁻¹ ^ k i := by
          dsimp only [H]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
    · simp
  have hmeasure : volume (⋃ i, U i) ≤ H := by
    calc
      _ ≤ ∑' i, volume (U i) := measure_iUnion_le _
      _ ≤ ∑' i, H * (2 : ℝ≥0∞)⁻¹ ^ k i := ENNReal.tsum_le_tsum hU
      _ = H * ∑' i, (2 : ℝ≥0∞)⁻¹ ^ k i := ENNReal.tsum_mul_left
      _ ≤ H * 1 := by gcongr; exact oracle_kraft _
      _ = H := mul_one _
  have hproper : ¬ Set.Icc (0 : ℝ) Real.pi ⊆ ⋃ i, U i := by
    intro hsub
    have hmono := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans hmeasure
    rw [Real.volume_Icc, sub_zero] at hmono
    have hpi := Real.pi_pos
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmono
    linarith
  obtain ⟨θ, hθ, hθU⟩ := Set.not_subset.mp hproper
  refine ⟨θ, fun s => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hcost⟩ := staticPointDimensions_attained P (∅ : Set ℕ)
    (stullProjectionAngle θ) (dyadicRadius s) (dyadicRadius_pos s)
  have hnat : precisionComplexityNat P (∅ : Set ℕ) (stullProjectionAngle θ) (dyadicRadius s) =
      k i := by
    unfold precisionComplexityNat; rw [hcost]; rfl
  have hbad : ∃ s : ℕ, (k i : ℝ) < s - Real.logb 2 s := ⟨s, by rw [← hnat]; exact hlt⟩
  apply hθU
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  dsimp only [U]
  rw [dite_eq_left_of_eq_true (eq_true hbad)]
  refine ⟨hθ, lt_of_lt_of_le hi ?_⟩
  unfold dyadicRadius
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.find_min' hbad
    (by rw [← hnat]; exact hlt))


/-! ### A point with a square-root deficiency -/

/-- Keep positions `4k` with `k` not a perfect square. -/
def lsT9Mask (n : ℕ) : Bool :=
  decide (n % 4 = 0) && !decide (Nat.sqrt (n / 4) * Nat.sqrt (n / 4) = n / 4)

theorem lsT9Mask_primrec : Primrec lsT9Mask := by
  have h1 : Primrec (fun n : ℕ => decide (n % 4 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 4))
      (Primrec.const 0)).decide
  have hq : Primrec (fun n : ℕ => n / 4) := Primrec.nat_div.comp Primrec.id (Primrec.const 4)
  have hs : Primrec (fun n : ℕ => Nat.sqrt (n / 4)) := Primrec.nat_sqrt.comp hq
  have h2 : Primrec (fun n : ℕ => decide (Nat.sqrt (n / 4) * Nat.sqrt (n / 4) = n / 4)) :=
    (Primrec.eq.comp (Primrec.nat_mul.comp hs hs) hq).decide
  exact ((Primrec.dom_bool₂ (fun a b : Bool => a && !b)).comp h1 h2).of_eq fun n => rfl

/-- The number of perfect squares `a²` with `4a² < r`. -/
def lsT9SqCount (r : ℕ) : ℕ := if r = 0 then 0 else Nat.sqrt ((r - 1) / 4) + 1

theorem lsT9_sqrt_succ (k : ℕ) :
    Nat.sqrt (k + 1) =
      Nat.sqrt k + (if Nat.sqrt (k + 1) * Nat.sqrt (k + 1) = k + 1 then 1 else 0) := by
  have h1 : Nat.sqrt k ≤ Nat.sqrt (k + 1) := Nat.sqrt_le_sqrt (Nat.le_succ k)
  have h2 : Nat.sqrt (k + 1) ≤ Nat.sqrt k + 1 := Nat.sqrt_succ_le_succ_sqrt k
  have ha : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have ha' : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  have hb : Nat.sqrt (k + 1) * Nat.sqrt (k + 1) ≤ k + 1 := Nat.sqrt_le (k + 1)
  split_ifs with h
  · by_contra hne
    have heq : Nat.sqrt (k + 1) = Nat.sqrt k := by omega
    rw [heq] at h
    omega
  · by_contra hne
    have heq : Nat.sqrt (k + 1) = Nat.sqrt k + 1 := by omega
    apply h
    rw [heq] at hb ⊢
    nlinarith

theorem lsT9_count (r : ℕ) : maskOnCount lsT9Mask r + lsT9SqCount r = (r + 3) / 4 := by
  induction r with
  | zero => simp [maskOnCount, lsT9SqCount]
  | succ r ih =>
    rw [maskOnCount_succ]
    have hS1 : lsT9SqCount (r + 1) = Nat.sqrt (r / 4) + 1 := by simp [lsT9SqCount]
    rw [hS1]
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0; simp [lsT9Mask, maskOnCount]
    have hS0 : lsT9SqCount r = Nat.sqrt ((r - 1) / 4) + 1 := by
      simp [lsT9SqCount, Nat.pos_iff_ne_zero.mp hpos]
    rw [hS0] at ih
    by_cases hm : r % 4 = 0
    · obtain ⟨p, hp⟩ : ∃ p, r / 4 = p + 1 := ⟨r / 4 - 1, by omega⟩
      have hp' : (r - 1) / 4 = p := by omega
      rw [hp'] at ih
      have hsq := lsT9_sqrt_succ p
      have hmask : lsT9Mask r = !decide (Nat.sqrt (p + 1) * Nat.sqrt (p + 1) = p + 1) := by
        simp [lsT9Mask, hm, hp]
      rw [hmask, hp]
      have h4 : (r + 1 + 3) / 4 = (r + 3) / 4 + 1 := by omega
      rw [h4]
      split_ifs at hsq ⊢ with hc <;> simp_all <;> omega
    · have hp' : (r - 1) / 4 = r / 4 := by omega
      rw [hp'] at ih
      have hmask : lsT9Mask r = false := by simp [lsT9Mask, hm]
      rw [hmask]
      have h4 : (r + 1 + 3) / 4 = (r + 3) / 4 := by omega
      simp only [h4, Bool.false_eq_true, ite_false, add_zero]
      omega

/-- At the scales `16^(i+1)` the mask has lost `4^(i+1)/2` positions. -/
theorem lsT9_count_at (i : ℕ) :
    2 * maskOnCount lsT9Mask (16 ^ (i + 1)) + 4 * 4 ^ i ≤ 8 * 16 ^ i := by
  have hc := lsT9_count (16 ^ (i + 1))
  have h16 : (16 : ℕ) ^ (i + 1) = 16 * 16 ^ i := by ring
  have hsq : (16 : ℕ) ^ i = 4 ^ i * 4 ^ i := by
    rw [← mul_pow]; norm_num
  have ha : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  have hne : 16 ^ (i + 1) ≠ 0 := by positivity
  have hS : lsT9SqCount (16 ^ (i + 1)) = Nat.sqrt ((16 ^ (i + 1) - 1) / 4) + 1 := by
    simp [lsT9SqCount]
  have hq : (16 ^ (i + 1) - 1) / 4 = 4 * 16 ^ i - 1 := by omega
  have hroot : 2 * 4 ^ i - 1 ≤ Nat.sqrt (4 * 16 ^ i - 1) := by
    rw [Nat.le_sqrt]
    rw [hsq]
    have : (2 * 4 ^ i - 1) * (2 * 4 ^ i - 1) + 1 ≤ 4 * (4 ^ i * 4 ^ i) := by
      set a := 4 ^ i
      have : 2 * a - 1 + 1 = 2 * a := by omega
      nlinarith
    omega
  have h3 : (16 ^ (i + 1) + 3) / 4 = 4 * 16 ^ i := by omega
  rw [hS, hq, h3] at hc
  omega

/-- Away from the special scales, the mask loses at most `√r + 1` positions. -/
theorem lsT9_count_lower (r : ℕ) :
    (r : ℝ) - 4 * Nat.sqrt r - 4 ≤ 4 * (maskOnCount lsT9Mask r : ℝ) := by
  have hc := lsT9_count r
  have hS : lsT9SqCount r ≤ Nat.sqrt r + 1 := by
    unfold lsT9SqCount
    split_ifs
    · omega
    · have := Nat.sqrt_le_sqrt (show (r - 1) / 4 ≤ r by omega)
      omega
  have h4 : r ≤ 4 * ((r + 3) / 4) := by omega
  have : r ≤ 4 * maskOnCount lsT9Mask r + 4 * Nat.sqrt r + 4 := by omega
  have h' : ((r : ℕ) : ℝ) ≤ ((4 * maskOnCount lsT9Mask r + 4 * Nat.sqrt r + 4 : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at h'
  linarith

theorem lsT9_maskPointSupply : MaskPointSupply (maskOnCount lsT9Mask) := by
  intro B
  obtain ⟨y, hy0, hy1, Cy, hCy0, hCy⟩ := exists_relative_prefix_random B
  have hmk : Primrec (fun z : ℕ × ℕ => (fun (_ : ℕ) (n : ℕ) => lsT9Mask n) z.1 z.2) :=
    lsT9Mask_primrec.comp Primrec.snd
  obtain ⟨Cu, hCu0, hCu⟩ := masked_precision_upper (∅ : Set ℕ)
    (fun (_ : ℕ) (n : ℕ) => lsT9Mask n) hmk
  obtain ⟨Cl, hCl0, hCl⟩ := masked_precision_lower B (fun (_ : ℕ) (n : ℕ) => lsT9Mask n) hmk
  have hw := signedBinaryBit_canonical (y 0)
  have hwr := binaryReal_signedBinaryBit (y 0) hy0 hy1
  have hmw : HasCanonicalBinaryExpansion (maskedBits lsT9Mask (signedBinaryBit (y 0))) :=
    maskedBits_canonical _ _ hw
  have hyone : euclideanOne (y 0) = y := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [euclideanOne]
  refine ⟨binaryReal (maskedBits lsT9Mask (signedBinaryBit (y 0))),
    binaryReal_nonneg_of _, binaryReal_lt_one_of _ hmw,
    2 * Cu + Cy + 2 * Cl, by positivity, fun r => ?_⟩
  have hmask : ∀ n, n < r → (fun (_ : ℕ) (n : ℕ) => lsT9Mask n) 0 n = lsT9Mask n :=
    fun n _ => rfl
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
  have hl2 : Real.logb 2 (((0 : ℕ) : ℝ) + 2) = 1 := by simp
  have hu := hCu lsT9Mask (signedBinaryBit (y 0)) 0 r hw hmask
  have hl := hCl lsT9Mask (signedBinaryBit (y 0)) 0 r hw hmask
  rw [hl2] at hu hl
  rw [hwr, hyone] at hl
  have hr := hCy r
  have hcnt := maskOnCount_add_maskOffCount lsT9Mask r
  have hcntR : (maskOnCount lsT9Mask r : ℝ) + (maskOffCount lsT9Mask r : ℝ) = (r : ℝ) := by
    exact_mod_cast hcnt
  have p1 := mul_nonneg hCu0 hL
  have p2 := mul_nonneg hCl0 hL
  have p3 := mul_nonneg hCy0 hL
  unfold eucPrecision
  constructor
  · linarith only [hu, p1, p2, p3, hCu0, hCl0, hCy0]
  · linarith only [hl, hr, hcntR, p1, p2, p3, hCu0, hCl0, hCy0]

private theorem lsT9_logb_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ Real.logb 2 (r + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith)

private theorem lsT9_euclideanOne_norm_sq (x : ℝ) : ‖euclideanOne x‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclideanOne, Real.norm_eq_abs, sq_abs]

theorem lsT9_maskPlanePoint (M : ℕ → ℕ) (hS : MaskPointSupply M) (B : Set ℕ) :
    ∃ x : PlanePoint, ‖x‖ ≤ 2 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius r) : ℝ) ≤
          2 * (M r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C ∧
      2 * (M r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius r) := by
  obtain ⟨a, ha0, ha1, Ca, hCa, hA⟩ := hS B
  obtain ⟨b, hb0, hb1, Cb, hCb, hBb⟩ := hS (oracleJoin B (pointOracle (euclideanOne a)))
  obtain ⟨c1, hc1⟩ := euclideanPointChain 1 1 (by decide) (by decide) B
    (euclideanOne b) (euclideanOne a)
  obtain ⟨c0, hc0⟩ := euclideanPointChain 1 1 (by decide) (by decide) ∅
    (euclideanOne b) (euclideanOne a)
  obtain ⟨C2, c2, hC2, hc2, h2⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_lower 1 1 (by decide) (by decide) B
      (euclideanOne a)
  obtain ⟨cU, hU⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat 1 1
    (by decide) (by decide) ∅
  refine ⟨euclideanAppend (euclideanOne b) (euclideanOne a), ?_,
    Ca + Cb + C2 + c2 + |c1| + |c0| + cU + 18, by positivity, fun r => ?_⟩
  · have hn := euclideanAppend_norm_sq (euclideanOne b) (euclideanOne a)
    rw [lsT9_euclideanOne_norm_sq, lsT9_euclideanOne_norm_sq] at hn
    have hn0 := norm_nonneg (euclideanAppend (euclideanOne b) (euclideanOne a))
    nlinarith
  have hL := lsT9_logb_nonneg (r : ℝ) (Nat.cast_nonneg r)
  set x : PlanePoint := euclideanAppend (euclideanOne b) (euclideanOne a)
  have hAr := hA r
  have hBr := hBb r
  unfold eucPrecision at hAr hBr
  have hlow : (precisionComplexityNat (euclideanPresentation 1) B (euclideanOne a)
        (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) B
        (euclideanOne b) (euclideanOne a) r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius r) : ℝ) +
        18 * Real.logb 2 ((r : ℝ) + 2) + c1 := (hc1 r).2
  have hup : (precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) ∅ (euclideanOne a) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) ∅
        (euclideanOne b) (euclideanOne a) r r : ℝ) + 18 * Real.logb 2 ((r : ℝ) + 2) + c0 :=
    (hc0 r).1
  have hpo := h2 (euclideanOne b) r
  have hu : (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) ∅
      (euclideanOne b) (euclideanOne a) r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) ∅ (euclideanOne b) (dyadicRadius r) : ℝ)
        + cU := by exact_mod_cast hU _ _ r
  have hcU := Nat.cast_nonneg (α := ℝ) cU
  set L := Real.logb 2 ((r : ℝ) + 2)
  have n1 := mul_nonneg hC2 hL
  have n2 := mul_nonneg hc2 hL
  have n3 := mul_nonneg (abs_nonneg c1) hL
  have n4 := mul_nonneg (abs_nonneg c0) hL
  have n5 := mul_nonneg hcU hL
  have n6 := mul_nonneg hCa hL
  have n7 := mul_nonneg hCb hL
  have hring : (Ca + Cb + C2 + c2 + |c1| + |c0| + (cU : ℝ) + 18) * L =
      Ca * L + Cb * L + C2 * L + c2 * L + |c1| * L + |c0| * L + (cU : ℝ) * L + 18 * L := by ring
  constructor
  · linarith only [hAr.1, hBr.1, hup, hu, hring, n1, n2, n3, n4, n5, hC2, hc2, le_abs_self c0, hcU,
      abs_nonneg c1, hL]
  · linarith only [hAr.2, hBr.2, hlow, hpo, hring, n1, n3, n4, n5, n2, hc2, hC2, le_abs_self c1, neg_abs_le c1,
      abs_nonneg c0, hcU, hL]


/-- Projection onto a direction given as an oracle costs at most the point. -/
theorem lsT9_projection_upper (e : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : PlanePoint) (r : ℕ), 3 ≤ r → ‖z‖ ≤ 2 → ‖e‖ ≤ 1 →
      (precisionComplexityNat realPresentation (oracleJoin ∅ (pointOracle e)) (inner ℝ e z)
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c0, hc0⟩ := precisionComplexityNat_real_euclideanOne_equiv
    (oracleJoin ∅ (pointOracle e))
  obtain ⟨C2, c2, hC2, hc2, hPO⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_lower 1 2 (by decide) (by decide) ∅ e
  obtain ⟨C4, hC4, hOS4⟩ := conditionalPrecisionComplexityNat_output_sensitivity 1 4
    (by decide) (by decide) ∅
  obtain ⟨Cc, hCc, hChain⟩ := conditionalPrecisionComplexityNat_append_chain ∅ 1 2 2
    (by decide) (by decide) (by decide)
  obtain ⟨cU, hU⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat 2 2
    (by decide) (by decide) ∅
  obtain ⟨Cr, hCr, hRec⟩ := projectionScalar_conditional_reconstruction ∅
  refine ⟨C2 + c2 + C4 + Cc + Cr + cU + c0 + 3, by positivity, ?_⟩
  intro z r hr hz he
  set L := Real.logb 2 ((r : ℝ) + 2)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hL0 : 0 ≤ L := lsT9_logb_nonneg _ hr0
  have hLr3 : Real.logb 2 (((r - 3 : ℕ) : ℝ) + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast [Nat.cast_sub hr]; linarith)
  have hLr3' : Real.logb 2 (((r - 3 : ℕ) : ℝ) + 3 + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast [Nat.cast_sub hr]; linarith)
  have hL3 : 0 ≤ Real.logb 2 (((r - 3 : ℕ) : ℝ) + 2) := lsT9_logb_nonneg _ (Nat.cast_nonneg _)
  have hL3' : 0 ≤ Real.logb 2 (((r - 3 : ℕ) : ℝ) + 3 + 2) := lsT9_logb_nonneg _ (by positivity)
  set p := euclideanOne (projectionScalar e z)
  have h0 := (hc0 (inner ℝ e z) r).1
  have h1 := hPO p r
  have h3 := hChain p e z r
  have h4 : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) ∅ z e r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) + cU := by
    exact_mod_cast hU z e r
  have h5 := hOS4 p (euclideanAppend z e) (r - 3) r 3
  have hr3 : r - 3 + 3 = r := by omega
  rw [hr3] at h5
  have h6 := hRec z e (r - 3) hz he
  rw [hr3] at h6
  push_cast at h5 ⊢
  rw [one_mul] at h5
  change (conditionalPrecisionComplexityNat 1 (2 + 2) _ _ ∅ p (euclideanAppend z e) r r : ℝ) ≤ _
    at h5
  have hS4 := mul_le_mul_of_nonneg_left hLr3' hC4
  have hSr := mul_le_mul_of_nonneg_left hLr3 hCr
  have t1 : (conditionalPrecisionComplexityNat 1 (2 + 2) (by decide) (by decide) ∅
      p (euclideanAppend z e) r r : ℝ) ≤ 3 + C4 * L + C4 + Cr * L + Cr := by
    linarith only [h5, h6, hS4, hSr]
  have hpe : projectionScalar e z = inner ℝ e z := rfl
  have h0' : (precisionComplexityNat realPresentation (oracleJoin ∅ (pointOracle e))
      (inner ℝ e z) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) (oracleJoin ∅ (pointOracle e)) p
        (dyadicRadius r) : ℝ) + c0 := by
    simp only [p, hpe]; exact_mod_cast h0
  have hring : (C2 + c2 + C4 + Cc + Cr + (cU : ℝ) + (c0 : ℝ) + 3) * L =
      C2 * L + c2 * L + C4 * L + Cc * L + Cr * L + (cU : ℝ) * L + (c0 : ℝ) * L + 3 * L := by ring
  have n1 := mul_nonneg hc2 hL0
  have n2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) cU) hL0
  have n3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) c0) hL0
  have n4 := mul_nonneg hC2 hL0
  linarith only [h0', h1, h3, h4, t1, hring, n1, n2, n3, n4, hL0, hC2, hc2, hC4, hCc, hCr,
    Nat.cast_nonneg (α := ℝ) cU, Nat.cast_nonneg (α := ℝ) c0]


private theorem lsT9_map_le
    (A : Set ℕ) (f : ℕ → ℕ) (hf : Computable f) :
    ∃ c : ℕ, ∀ i : ℕ,
      oracleNatComplexity A (f i) ≤ oracleNatComplexity A i + c := by
  have hbits :
      Computable (fun w : BitString => natBits (f (decodeBits w))) :=
    natBits_computable.comp (hf.comp decodeBits_computable)
  obtain ⟨c, hc⟩ := oracle_output_map_le A
    (fun w : BitString => natBits (f (decodeBits w))) hbits
  refine ⟨c, fun i => ?_⟩
  simpa [oracleNatComplexity, oracleComplexity, natBits, decodeBits_natBits] using
    hc (natBits i) []

/-- The prefix complexity `K(q)` of a rational, read as the complexity of
its reduced description `(q.num, q.den)`. -/
noncomputable def ratComplexity (q : ℚ) : ℕ := oracleNatComplexity ∅ (Encodable.encode (q.num, q.den))

/-- A primitive-recursive family of rationals has logarithmic complexity. -/
theorem lsT9_rat_complexity (N D : ℕ → ℕ) (hN : Primrec N) (hD : Primrec D)
    (hDpos : ∀ i, 0 < D i) :
    ∃ c : ℝ, ∀ i : ℕ,
      (ratComplexity ((N i : ℚ) / (D i : ℚ)) : ℝ) ≤
        2 * Real.logb 2 ((i : ℝ) + 1) + c := by
  have hq : Computable (fun i => (N i : ℚ) / (D i : ℚ)) := by
    refine computable_of_num_den (N := fun i => ((N i : ℕ) : ℤ)) (D := D)
      (ComputableReals.primrec_natCastInt.to_comp.comp hN.to_comp) hD.to_comp hDpos ?_
    intro i; push_cast; rfl
  obtain ⟨c1, hc1⟩ := lsT9_map_le ∅ _ (Computable.encode.comp
    (Computable.pair (computable_ratNum.comp hq) (computable_ratDen.comp hq)))
  obtain ⟨c2, hc2⟩ := oracleNatComplexity_log_bound (∅ : Set ℕ)
  refine ⟨c1 + c2, fun i => ?_⟩
  have h1 : (ratComplexity ((N i : ℚ) / (D i : ℚ)) : ℝ) ≤
      oracleNatComplexity ∅ i + c1 := by unfold ratComplexity; exact_mod_cast hc1 i
  linarith [hc2 i]

private theorem lsT9_empty_turing (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  have h : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
    funext n
    simp [charOracle]
  rw [h]
  exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn

/-- The mask plane point has dimension at least one half. -/
theorem lsT9_dim_ge (B : Set ℕ) (z : PlanePoint) (Cz : ℝ)
    (hz : ∀ r : ℕ, 2 * (maskOnCount lsT9Mask r : ℝ) - Cz * Real.logb 2 ((r : ℝ) + 2) - Cz ≤
      precisionComplexityNat (euclideanPresentation 2) B z (dyadicRadius r))
    (b : ℝ) (hb : b < 1 / 2) :
    ENNReal.ofReal b ≤ (staticPointDimensions (euclideanPresentation 2) ∅ z).1 := by
  rcases le_or_gt b 0 with hb0 | hb0
  · rw [ENNReal.ofReal_of_nonpos hb0]; exact zero_le
  set δ := 1 / 2 - b with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨cT, hcT⟩ := precisionComplexityNat_le_of_turing (d := 2) ∅ B (lsT9_empty_turing B)
  apply lowerDimension_of_precisionDyadic_eventually_ge
  filter_upwards [projectionScale_log_error_eventually Cz (Cz + cT + 2 + 2 / δ)
    (half_pos hδ0)] with r hr
  have h1 : (precisionComplexityNat (euclideanPresentation 2) B z (dyadicRadius r) : ℝ) ≤
      precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) + cT := by
    exact_mod_cast hcT z r
  have h2 := hz r
  have h3 := lsT9_count_lower r
  set s : ℝ := (Nat.sqrt r : ℝ)
  have hs2 : s ^ 2 ≤ r := by
    have := Nat.sqrt_le' r
    simp only [s]; exact_mod_cast this
  have hsq : 2 * s ≤ δ / 2 * s ^ 2 + 2 / δ := by
    have h := div_nonneg (sq_nonneg (δ * s - 2)) (le_of_lt (by positivity : (0:ℝ) < 2 * δ))
    have e : (δ * s - 2) ^ 2 / (2 * δ) = δ / 2 * s ^ 2 - 2 * s + 2 / δ := by
      field_simp; ring
    linarith
  have h4 : δ / 2 * s ^ 2 ≤ δ / 2 * r := mul_le_mul_of_nonneg_left hs2 (by positivity)
  nlinarith

theorem lsT9_logb_le_of_le {m : ℝ} (hm : 0 < m) (k : ℕ) (h : m ≤ (2 : ℝ) ^ k) :
    Real.logb 2 m ≤ k := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hm, Real.rpow_natCast]; exact h

/-- The final inequality of the Lutz–Stull Theorem 9 counterexample. -/
theorem lsT9_arith (A I D c cε cη Cz Cp L Kη Kε T P Kz M2 : ℝ)
    (hI : 0 ≤ I) (hD : 0 ≤ D) (hCz : 0 ≤ Cz) (hCp : 0 ≤ Cp) (hL0 : 0 ≤ L) (hL : L ≤ 4 * I + 5)
    (hKη : Kη ≤ 2 * I + cη) (hKε : Kε ≤ 2 * I + cε)
    (hkey : (A ^ 2 / 2 - A / 2) - D * (4 * I + 6) - T - Kε - Kη - (c * L + c) ≤ P)
    (hT : T ≤ 8 * D * (4 * I + 6)) (hP : P ≤ Kz + Cp * L + Cp)
    (hKz : Kz ≤ M2 + Cz * L + Cz) (hM : M2 ≤ A ^ 2 / 2 - A) :
    A / 2 ≤ (I + 1) * (54 * D + 4 + |cε| + |cη| + 6 * (|c| + Cz + Cp)) := by
  have hc1 : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0
  have hc2 : |c| * L ≤ |c| * (4 * I + 5) := mul_le_mul_of_nonneg_left hL (abs_nonneg c)
  have hz : Cz * L ≤ Cz * (4 * I + 5) := mul_le_mul_of_nonneg_left hL hCz
  have hp : Cp * L ≤ Cp * (4 * I + 5) := mul_le_mul_of_nonneg_left hL hCp
  have a1 := mul_nonneg hD hI
  have a2 := mul_nonneg (abs_nonneg c) hI
  have a3 := mul_nonneg (abs_nonneg cε) hI
  have a4 := mul_nonneg (abs_nonneg cη) hI
  have a5 := mul_nonneg hCz hI
  have a6 := mul_nonneg hCp hI
  have b1 := le_abs_self cε
  have b2 := le_abs_self cη
  have b3 := le_abs_self c
  linarith

/-- **Printed planar form of Lutz–Stull, Theorem 9** (arXiv 1711.02124v2;
journal Theorem 4.1), with `n = 2`.  The printed constant `O_z(log r)`
depends only on `z` (and on `A`, `e`), not on the rational `η'`. -/
def LutzStullTheorem9PlanarPrinted : Prop :=
  ∀ (A : Set ℕ) (e z : PlanePoint), ‖e‖ = 1 → ∃ c : ℝ, ∀ (η ε : ℚ) (r : ℕ),
    0 < η → η < 1 →
    ENNReal.ofReal η < (staticPointDimensions (euclideanPresentation 2) ∅ z).1 →
    0 < ε →
    (∀ s : ℕ, s ≤ r → (s : ℝ) - Real.logb 2 s ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ e (dyadicRadius s) : ℝ)) →
    (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) - ε * r ≤
      (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle e)) z
        (dyadicRadius r) : ℝ) →
    (η : ℝ) * r - ε * r - (2 * 2 * (ε : ℝ) / (1 - (η : ℝ))) * r
        - ratComplexity (2 * ε) - ratComplexity η
        - (c * Real.logb 2 ((r : ℝ) + 2) + c) ≤
      (precisionComplexityNat realPresentation (oracleJoin A (pointOracle e)) (inner ℝ e z)
        (dyadicRadius r) : ℝ)

/-- The printed uniform constant in Lutz–Stull Theorem 9 is false: the
error term must be allowed to depend on `η'`. -/
theorem not_lutzStullTheorem9PlanarPrinted : ¬ LutzStullTheorem9PlanarPrinted := by
  intro H
  obtain ⟨θ, hθ⟩ := lsT9_direction
  set e := stullProjectionAngle θ with he_def
  have he : ‖e‖ = 1 := ss_stullAngle_norm θ
  obtain ⟨z, hz2, Cz, hCz, hz⟩ :=
    lsT9_maskPlanePoint _ lsT9_maskPointSupply (oracleJoin ∅ (pointOracle e))
  obtain ⟨c, hc⟩ := H ∅ e z he
  obtain ⟨Cp, hCp, hP⟩ := lsT9_projection_upper e
  set D : ℕ := ⌈2 * Cz⌉₊ + 1 with hD
  have hDge : 2 * Cz ≤ (D : ℝ) := by
    rw [hD]; push_cast; linarith [Nat.le_ceil (2 * Cz)]
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * Cz⌉₊]
  obtain ⟨cη, hcη⟩ := lsT9_rat_complexity (fun i => 4 ^ (i + 1) - 1) (fun i => 2 * 4 ^ (i + 1))
    (Primrec.nat_sub.comp (nat_pow_primrec₂.comp (Primrec.const 4) Primrec.succ)
      (Primrec.const 1))
    (Primrec.nat_mul.comp (Primrec.const 2)
      (nat_pow_primrec₂.comp (Primrec.const 4) Primrec.succ))
    (fun i => by positivity)
  obtain ⟨cε, hcε⟩ := lsT9_rat_complexity (fun i => 2 * D * (4 * i + 6)) (fun i => 16 ^ (i + 1))
    (Primrec.nat_mul.comp (Primrec.const (2 * D))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
        (Primrec.const 6)))
    (nat_pow_primrec₂.comp (Primrec.const 16) Primrec.succ)
    (fun i => by positivity)
  set Λ : ℝ := 54 * D + 4 + |cε| + |cη| + 6 * (|c| + Cz + Cp) + 1 with hΛ
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt Λ (by norm_num : (1 : ℝ) < 2)
  set i := N
  set r : ℕ := 16 ^ (i + 1) with hr_def
  set ηq : ℚ := ((4 ^ (i + 1) - 1 : ℕ) : ℚ) / ((2 * 4 ^ (i + 1) : ℕ) : ℚ) with hηq
  set εq : ℚ := ((D * (4 * i + 6) : ℕ) : ℚ) / ((16 ^ (i + 1) : ℕ) : ℚ) with hεq
  have h2ε : 2 * εq = ((2 * D * (4 * i + 6) : ℕ) : ℚ) / ((16 ^ (i + 1) : ℕ) : ℚ) := by
    rw [hεq]; push_cast; ring
  have ha4 : 4 ≤ 4 ^ (i + 1) := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- real forms
  set A : ℝ := (4 : ℝ) ^ (i + 1) with hA
  have hA4 : (4 : ℝ) ≤ A := by rw [hA]; exact_mod_cast ha4
  have hR : (r : ℝ) = A ^ 2 := by
    rw [hr_def, hA]; push_cast; rw [← pow_mul]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hηr : (ηq : ℝ) = (A - 1) / (2 * A) := by
    rw [hηq]; push_cast [Nat.cast_sub (by omega : 1 ≤ 4 ^ (i + 1))]; rfl
  have hεr : (εq : ℝ) = D * (4 * i + 6) / A ^ 2 := by
    rw [hεq, ← hR, hr_def]; push_cast; rfl
  have hApos : 0 < A := by linarith only [hA4]
  have hεrr : (εq : ℝ) * r = D * (4 * i + 6) := by
    rw [hεr, hR]; field_simp
  have hηrr : (ηq : ℝ) * r = A ^ 2 / 2 - A / 2 := by
    rw [hηr, hR]; field_simp
  have hη1r : 0 < 1 - (ηq : ℝ) := by
    rw [hηr, sub_pos, div_lt_one (by positivity)]; linarith only [hA4]
  have hT : (2 * 2 * (εq : ℝ) / (1 - (ηq : ℝ))) * r ≤ 8 * D * (4 * i + 6) := by
    have e1 : 1 - (ηq : ℝ) = (A + 1) / (2 * A) := by rw [hηr]; field_simp; ring
    rw [e1, hεr, hR]
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hpos : 0 ≤ (D : ℝ) * (4 * i + 6) := by positivity
    have e2 : 2 * 2 * ((D : ℝ) * (4 * i + 6) / A ^ 2) / ((A + 1) / (2 * A)) * A ^ 2 =
        8 * (D * (4 * i + 6)) * (A / (A + 1)) := by field_simp; ring
    rw [e2]
    have h1 : A / (A + 1) ≤ 1 := by rw [div_le_one (by linarith only [hA4])]; linarith only
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 8 * (D * (4 * i + 6)))
    linarith only [h2]
  -- logarithm bounds
  have hL : Real.logb 2 ((r : ℝ) + 2) ≤ 4 * i + 5 := by
    have h := lsT9_logb_le_of_le (m := (r : ℝ) + 2) (by positivity) (4 * i + 5) (by
      rw [hr_def]; push_cast
      have : (16 : ℝ) ^ (i + 1) = 2 ^ (4 * i + 4) := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf
      rw [this, show (2 : ℝ) ^ (4 * i + 5) = 2 ^ (4 * i + 4) * 2 by rw [← pow_succ]]
      have : (2 : ℝ) ≤ 2 ^ (4 * i + 4) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (4 * i + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith)
    exact_mod_cast h
  have hL0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hli : Real.logb 2 ((i : ℝ) + 1) ≤ i := by
    apply lsT9_logb_le_of_le (by positivity)
    have := Nat.lt_two_pow_self (n := i)
    have : i + 1 ≤ 2 ^ i := this
    exact_mod_cast this
  -- the hypotheses of the printed statement
  have hη0 : 0 < ηq := by
    rw [hηq]; apply div_pos <;> exact_mod_cast (by omega)
  have hη1 : ηq < 1 := by
    rw [hηq, div_lt_one (by exact_mod_cast (by positivity : 0 < 2 * 4 ^ (i + 1)))]
    exact_mod_cast (by omega)
  have hε0 : 0 < εq := by
    rw [hεq]; apply div_pos
    · exact_mod_cast (by positivity : 0 < D * (4 * i + 6))
    · exact_mod_cast (by positivity : 0 < 16 ^ (i + 1))
  have hηdim : ENNReal.ofReal ηq <
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1 := by
    have hηhalf : (ηq : ℝ) < 1 / 2 := by
      rw [hηr, div_lt_iff₀ (by positivity)]; linarith only [hA4]
    have hηpos : (0 : ℝ) < ηq := by exact_mod_cast hη0
    set b : ℝ := ((ηq : ℝ) + 1 / 2) / 2
    have hb : b < 1 / 2 := by simp only [b]; linarith only [hηhalf]
    have hlt : ENNReal.ofReal ηq < ENNReal.ofReal b :=
      (ENNReal.ofReal_lt_ofReal_iff (by simp only [b]; linarith only [hηpos, hηhalf])).2
        (by simp only [b]; linarith only [hηpos, hηhalf])
    exact lt_of_lt_of_le hlt (lsT9_dim_ge _ z Cz (fun r => (hz r).2) b hb)
  have hzhyp : (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) -
      εq * r ≤ (precisionComplexityNat (euclideanPresentation 2) (oracleJoin ∅ (pointOracle e)) z
        (dyadicRadius r) : ℝ) := by
    obtain ⟨h1, h2⟩ := hz r
    rw [hεrr]
    have h3 := mul_le_mul_of_nonneg_left hL hCz
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h4 := mul_le_mul_of_nonneg_right hDge (by positivity : (0:ℝ) ≤ 4 * i + 6)
    linarith only [h1, h2, h3, h4]
  have key := hc ηq εq r hη0 hη1 hηdim hε0 (fun s _ => hθ s) hzhyp
  rw [h2ε] at key
  have hKη := hcη i
  have hKε := hcε i
  have hr3 : 3 ≤ r := le_trans (by norm_num : 3 ≤ 16) (Nat.le_self_pow (Nat.succ_ne_zero i) 16)
  have hproj := hP z r hr3 hz2 he.le
  obtain ⟨hzup, _⟩ := hz r
  have hcount : (2 * (maskOnCount lsT9Mask r : ℝ)) ≤ A ^ 2 / 2 - A := by
    have h := lsT9_count_at i
    have h' : (2 * (maskOnCount lsT9Mask (16 ^ (i + 1)) : ℝ)) + 4 * 4 ^ i ≤ 8 * 16 ^ i := by
      exact_mod_cast h
    have e1 : A = 4 * 4 ^ i := by rw [hA, pow_succ]; ring
    have e2 : A ^ 2 / 2 = 8 * 16 ^ i := by
      rw [e1, mul_pow, ← pow_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]; ring_nf
    rw [e2, e1]; linarith only [h']
  -- assemble
  have hmain : A / 2 ≤ ((i : ℝ) + 1) * (Λ - 1) := by
    rw [hΛ, add_sub_cancel_right]
    rw [hηrr, hεrr] at key
    exact lsT9_arith A i D c cε cη Cz Cp _ _ _ _ _ _ _ (Nat.cast_nonneg i) (by positivity)
      hCz hCp hL0 hL (by linarith [hcη i]) (by linarith [hcε i]) key hT hproj hzup hcount
  -- contradiction with the growth of A
  have hΛpos : 0 < Λ := by rw [hΛ]; positivity
  have hA2 : A / 2 = 2 * ((2 : ℝ) ^ i) ^ 2 := by
    rw [hA, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hi1 : ((i : ℝ) + 1) < 2 * 2 ^ i := by
    have := Nat.lt_two_pow_self (n := i + 1)
    have : ((i + 1 : ℕ) : ℝ) < ((2 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; rw [pow_succ] at this; linarith only [this]
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have : ((i : ℝ) + 1) * (Λ - 1) < 2 * ((2 : ℝ) ^ i) ^ 2 := by
    have h1 : ((i : ℝ) + 1) * (Λ - 1) ≤ ((i : ℝ) + 1) * Λ :=
      mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    have h2 : ((i : ℝ) + 1) * Λ < ((i : ℝ) + 1) * 2 ^ i :=
      mul_lt_mul_of_pos_left hN (by positivity)
    have h3 : ((i : ℝ) + 1) * 2 ^ i < 2 * 2 ^ i * 2 ^ i := mul_lt_mul_of_pos_right hi1 hp
    rw [sq]; linarith only [h1, h2, h3]
  linarith only [hmain, hA2, this]

end Kolmogorov.PointToSet
