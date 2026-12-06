/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeRandomness
import KolmogorovMathlib.AlgorithmicRandomness.NatLogPrimrec
import KolmogorovMathlib.Foundation.PrimrecExtras
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Algebra.Order.Floor.Semifield
import EffectiveDimension.Spectrum.BinaryCoding
import EffectiveDimension.Euclidean.RelativeRandomReal
import EffectiveDimension.Euclidean.PointChainGrid
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic-block dilution of binary real expansions

Stage k contains the positions from 2^k-1 through 2^(k+1)-2.
The integer numerator floor(s*2^k) determines the copy pattern in
that stage. Copy positions receive successive source digits, and
other positions receive zeros.

Reference: D. M. Stull (2022), Theorem 9, using the point-dimension
coding conventions of N. Lutz and D. M. Stull (2020).
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- The dyadic stage containing bit position n.
See Stull (2022), Theorem 9. -/
def dilutionStage (n : ℕ) : ℕ := Nat.log2 (n + 1)

/-- The first bit position in stage k.
See Stull (2022), Theorem 9. -/
def dilutionStageStart (k : ℕ) : ℕ := 2 ^ k - 1

/-- Position n measured from the beginning of its stage.
See Stull (2022), Theorem 9. -/
def dilutionLocalPosition (n : ℕ) : ℕ :=
  n - dilutionStageStart (dilutionStage n)

/-- Integer numerator of the downward k-bit rate approximation.
See Stull (2022), Theorem 9. -/
noncomputable def dilutionBlockNumerator (s : ℝ) (k : ℕ) : ℕ :=
  ⌊s * (2 : ℝ) ^ k⌋₊

/-- Rational dyadic approximation to the target copying rate.
See Stull (2022), Theorem 9. -/
noncomputable def dilutionBlockRate (s : ℝ) (k : ℕ) : ℝ :=
  (dilutionBlockNumerator s k : ℝ) / (2 : ℝ) ^ k

/-- The scaled dyadic numerator is bounded between the scaled
rate minus one and the scaled rate.
See Stull (2022), Theorem 9. -/
theorem dilutionBlockNumerator_error (s : ℝ) (k : ℕ) (hs : 0 ≤ s) :
    (dilutionBlockNumerator s k : ℝ) ≤ s * (2 : ℝ) ^ k ∧
      s * (2 : ℝ) ^ k < (dilutionBlockNumerator s k : ℝ) + 1 := by
  have hp : 0 ≤ s * (2 : ℝ) ^ k :=
    mul_nonneg hs (by positivity)
  constructor
  · change ((⌊s * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) ≤ s * (2 : ℝ) ^ k
    exact Nat.floor_le hp
  · change s * (2 : ℝ) ^ k <
      ((⌊s * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) + 1
    exact Nat.lt_floor_add_one _

/-- The k-bit approximation is below s and has an error less
than 2^(-k). See Stull (2022), Theorem 9. -/
theorem dilutionBlockRate_error (s : ℝ) (k : ℕ) (hs : 0 ≤ s) :
    s - (2 : ℝ)⁻¹ ^ k < dilutionBlockRate s k ∧
      dilutionBlockRate s k ≤ s := by
  obtain ⟨hlow, hhigh⟩ := dilutionBlockNumerator_error s k hs
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlow' : dilutionBlockRate s k ≤ s := by
    change (dilutionBlockNumerator s k : ℝ) / (2 : ℝ) ^ k ≤ s
    exact (div_le_iff₀ hp).2 hlow
  have hhigh' :
      s < ((dilutionBlockNumerator s k : ℝ) + 1) / (2 : ℝ) ^ k :=
    (lt_div_iff₀ hp).2 hhigh
  have hsplit :
      ((dilutionBlockNumerator s k : ℝ) + 1) / (2 : ℝ) ^ k =
        dilutionBlockRate s k + (2 : ℝ)⁻¹ ^ k := by
    simp only [dilutionBlockRate, inv_pow]
    ring
  rw [hsplit] at hhigh'
  exact ⟨by linarith only [hhigh'], hlow'⟩

/-- Below rate one, the numerator of the local dyadic rate
is smaller than its stage length.
See Stull (2022), Theorem 9. -/
theorem dilutionBlockNumerator_lt_length (s : ℝ) (k : ℕ)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    dilutionBlockNumerator s k < 2 ^ k := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfloor := (dilutionBlockNumerator_error s k hs0).1
  have hstrict : s * (2 : ℝ) ^ k < (2 : ℝ) ^ k := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hs1 hp
  have hcast :
      (dilutionBlockNumerator s k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hfloor.trans_lt hstrict
  exact_mod_cast hcast

/-- A local position copies exactly when the floor of the
scaled rational count increases.
See Stull (2022), Theorem 9. -/
def dilutionBlockCopy (a k i : ℕ) : Bool :=
  decide (a * (i + 1) / (2 ^ k) > a * i / (2 ^ k))

/-- The global copy predicate for the stage-local dyadic rate.
See Stull (2022), Theorem 9. -/
noncomputable def dilutionCopyPosition (s : ℝ) (n : ℕ) : Bool :=
  dilutionBlockCopy (dilutionBlockNumerator s (dilutionStage n))
    (dilutionStage n) (dilutionLocalPosition n)

/-- Number of copied positions below a given precision.
See Stull (2022), Theorem 9. -/
noncomputable def dilutionCount (s : ℝ) (r : ℕ) : ℕ :=
  ((List.range r).filter (dilutionCopyPosition s)).length

/-- The digits of a source real, copied sparsely into a stream
whose other positions are zero.
See Stull (2022), Theorem 9. -/
noncomputable def dilutedBits (s t : ℝ) (n : ℕ) : Bool :=
  if dilutionCopyPosition s n then
    signedBinaryBit t (dilutionCount s n)
  else false

/-- The real number represented by the diluted binary stream.
See Stull (2022), Theorem 9. -/
noncomputable def dilutedReal (s t : ℝ) : ℝ :=
  binaryReal (dilutedBits s t)

/-- The beginning of stage k is assigned stage index k.
See Stull (2022), Theorem 9. -/
theorem dilutionStage_at_start (k : ℕ) :
    dilutionStage (2 ^ k - 1) = k := by
  have hp : 0 < 2 ^ k := by positivity
  have hsub : (2 ^ k - 1) + 1 = 2 ^ k := by omega
  unfold dilutionStage
  rw [hsub, Nat.log2_eq_log_two, Nat.log_pow
    (by norm_num : 1 < (2 : ℕ))]

/-- The local position of the beginning of a stage is zero.
See Stull (2022), Theorem 9. -/
theorem dilutionLocalPosition_at_start (k : ℕ) :
    dilutionLocalPosition (2 ^ k - 1) = 0 := by
  simp [dilutionLocalPosition, dilutionStage_at_start,
    dilutionStageStart]

/-- If the numerator is smaller than the stage length, the
first bit of the stage is not copied.
See Stull (2022), Theorem 9. -/
theorem dilutionBlockCopy_zero (a k : ℕ) (ha : a < 2 ^ k) :
    dilutionBlockCopy a k 0 = false := by
  simp [dilutionBlockCopy, Nat.div_eq_of_lt ha]

/-- Under 0 ≤ s < 1, each stage begins with a non-copy
position. See Stull (2022), Theorem 9. -/
theorem dilutionCopyPosition_at_start (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    dilutionCopyPosition s (2 ^ k - 1) = false := by
  unfold dilutionCopyPosition
  rw [dilutionStage_at_start, dilutionLocalPosition_at_start]
  exact dilutionBlockCopy_zero (dilutionBlockNumerator s k) k
    (dilutionBlockNumerator_lt_length s k hs0 hs1)

/-- The copy count increases by one precisely at copied
positions. See Stull (2022), Theorem 9. -/
theorem dilutionCount_succ (s : ℝ) (r : ℕ) :
    dilutionCount s (r + 1) =
      dilutionCount s r + (if dilutionCopyPosition s r then 1 else 0) := by
  simp only [dilutionCount, List.range_succ,
    List.filter_append, List.length_append]
  cases h : dilutionCopyPosition s r <;> simp [h]

/-- The copy count cannot exceed the number of positions.
See Stull (2022), Theorem 9. -/
theorem dilutionCount_le (s : ℝ) (r : ℕ) :
    dilutionCount s r ≤ r := by
  induction r with
  | zero => simp [dilutionCount]
  | succ r ih =>
      rw [dilutionCount_succ]
      cases h : dilutionCopyPosition s r <;> simp <;> omega

/-- The copy position carries the source bit whose index is
the count of earlier copy positions.
See Stull (2022), Theorem 9. -/
theorem dilutedBits_copy (s t : ℝ) (n : ℕ)
    (hn : dilutionCopyPosition s n = true) :
    dilutedBits s t n = signedBinaryBit t (dilutionCount s n) := by
  simp [dilutedBits, hn]

/-- Every non-copy position carries a zero bit.
See Stull (2022), Theorem 9. -/
theorem dilutedBits_zero (s t : ℝ) (n : ℕ)
    (hn : dilutionCopyPosition s n = false) :
    dilutedBits s t n = false := by
  simp [dilutedBits, hn]

/-- Every natural number is bounded by the corresponding
power of two. See Stull (2022), Theorem 9. -/
private theorem dilution_nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

/-- Below rate one, the diluted binary expansion has
arbitrarily late zero bits and is canonical.
See Stull (2022), Theorem 9. -/
theorem dilutedBits_canonical_of_lt_one (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasCanonicalBinaryExpansion (dilutedBits s t) := by
  intro N
  have hp : 0 < 2 ^ (N + 1) := by positivity
  have hle : N + 1 ≤ 2 ^ (N + 1) :=
    dilution_nat_le_two_pow (N + 1)
  refine ⟨2 ^ (N + 1) - 1, by omega, ?_⟩
  exact dilutedBits_zero s t _
    (dilutionCopyPosition_at_start s hs0 hs1 (N + 1))

/-- The real represented by a diluted binary expansion lies
between zero and one. See Stull (2022), Theorem 9. -/
theorem dilutedReal_mem_Icc (s t : ℝ) :
    0 ≤ dilutedReal s t ∧ dilutedReal s t ≤ 1 := by
  have h := Kolmogorov.cantorReal_mem_Icc (dilutedBits s t)
  simpa only [dilutedReal, binaryReal_eq_cantorReal,
    Set.mem_Icc] using h

/-- At rate zero, the real zero satisfies both requested
precision inequalities with a common constant.
See Stull (2022), Theorem 9, boundary case. -/
theorem exists_diluted_real_zero (B : Set ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (0 : ℝ) * (r : ℝ) -
          C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne x) (dyadicRadius r) : ℝ) ∧
      (precisionComplexityNat (euclideanPresentation 1) ∅
          (euclideanOne x) (dyadicRadius r) : ℝ) ≤
        (0 : ℝ) * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let q : Fin 1 → ℚ := fun _ => 0
  have hpoint : rationalEuclideanPoint q = euclideanOne 0 := by
    apply PiLp.ext
    intro j
    simp [q, euclideanOne]
  let C : ℝ :=
    (oracleComplexity ∅ (rationalEuclideanVectorCode 1 q) : ℝ) + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨0, by norm_num, by norm_num, C, hC, ?_⟩
  intro r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by
        have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith only [hr])
  have hmul : 0 ≤ C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_nonneg hC hlog
  have hnear :
      dist (rationalEuclideanPoint q) (euclideanOne 0) <
        dyadicRadius r := by
    rw [hpoint, dist_self]
    exact dyadicRadius_pos r
  have hupNat :=
    euclideanPrecisionComplexity_le_rationalVectorCode ∅ 1
      (euclideanOne 0) r q hnear
  have hup :
      (precisionComplexityNat (euclideanPresentation 1) ∅
        (euclideanOne 0) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity ∅ (rationalEuclideanVectorCode 1 q) : ℝ) := by
    exact_mod_cast hupNat
  have hCbound :
      (oracleComplexity ∅ (rationalEuclideanVectorCode 1 q) : ℝ) ≤ C := by
    dsimp [C]
    linarith
  have hnonneg :
      (0 : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne 0) (dyadicRadius r) : ℝ) :=
    Nat.cast_nonneg _
  constructor
  · simp only [zero_mul]
    linarith only [hmul, hC, hnonneg]
  · simp only [zero_mul]
    linarith only [hup, hCbound, hmul]


/-- The stage index is monotone in the bit position.
See Stull (2022), Theorem 9. -/
theorem dilutionStage_monotone : Monotone dilutionStage := by
  intro n m hnm
  change Nat.log2 (n + 1) ≤ Nat.log2 (m + 1)
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right (Nat.add_le_add_right hnm 1)

/-- The numerator at a later dyadic stage determines the numerator
at every earlier stage by integer division.
See Stull (2022), Theorem 9, finite advice for the rate. -/
theorem dilutionBlockNumerator_downscale
    (s : ℝ) (i k : ℕ) (hik : i ≤ k) :
    dilutionBlockNumerator s i =
      dilutionBlockNumerator s k / 2 ^ (k - i) := by
  have hk : k = i + (k - i) := by omega
  have hp : (2 : ℝ) ^ (k - i) ≠ 0 := by positivity
  have hden : (((2 ^ (k - i) : ℕ) : ℝ)) =
      (2 : ℝ) ^ (k - i) := by norm_cast
  have hscale :
      s * (2 : ℝ) ^ i =
        (s * (2 : ℝ) ^ k) / ((2 ^ (k - i) : ℕ) : ℝ) := by
    have heq : (2 : ℝ) ^ k =
        (2 : ℝ) ^ i * (2 : ℝ) ^ (k - i) := by
      conv_lhs => rw [hk]
      rw [pow_add]
    rw [heq, hden]
    field_simp [hp]
  change ⌊s * (2 : ℝ) ^ i⌋₊ =
    ⌊s * (2 : ℝ) ^ k⌋₊ / 2 ^ (k - i)
  rw [hscale]
  exact Nat.floor_div_natCast _ _

/-- A finite natural-number numerator determines the copy decision
at a position of an earlier stage, without referring to the real
rate s. See Stull (2022), Theorem 9. -/
def dilutionCopyFromNumerator (r a n : ℕ) : Bool :=
  dilutionBlockCopy
    (a / 2 ^ (dilutionStage r - dilutionStage n))
    (dilutionStage n) (dilutionLocalPosition n)

/-- All copy decisions up to precision r can be reconstructed from
the single numerator at the stage containing r.
See Stull (2022), Theorem 9. -/
theorem dilutionCopyFromNumerator_eq (s : ℝ) (n r : ℕ)
    (hnr : n ≤ r) :
    dilutionCopyFromNumerator r
        (dilutionBlockNumerator s (dilutionStage r)) n =
      dilutionCopyPosition s n := by
  have hst := dilutionStage_monotone hnr
  have hnum := dilutionBlockNumerator_downscale
    s (dilutionStage n) (dilutionStage r) hst
  unfold dilutionCopyFromNumerator dilutionCopyPosition
  rw [← hnum]

/-- When the numerator does not exceed the stage length, each
increment of the integer local count is either zero or one.
See Stull (2022), Theorem 9. -/
theorem dilutionBlockCopy_quotient_step
    (a k i : ℕ) (ha : a ≤ 2 ^ k) :
    a * (i + 1) / (2 ^ k) =
      a * i / (2 ^ k) +
        (if dilutionBlockCopy a k i then 1 else 0) := by
  have hlow :
      a * i / (2 ^ k) ≤ a * (i + 1) / (2 ^ k) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.le_succ i))
  have hmul : a * (i + 1) ≤ a * i + 2 ^ k := by
    calc
      a * (i + 1) = a * i + a := by ring
      _ ≤ a * i + 2 ^ k := Nat.add_le_add_left ha _
  have hp : 0 < 2 ^ k := by positivity
  have hupp : a * (i + 1) / (2 ^ k) ≤
      a * i / (2 ^ k) + 1 := by
    calc
      a * (i + 1) / (2 ^ k) ≤
          (a * i + 2 ^ k) / (2 ^ k) :=
        Nat.div_le_div_right hmul
      _ = a * i / (2 ^ k) + 1 := Nat.add_div_right _ hp
  by_cases hcopy : a * (i + 1) / (2 ^ k) > a * i / (2 ^ k)
  · have hb : dilutionBlockCopy a k i = true := by
      simp only [dilutionBlockCopy, decide_eq_true_eq]
      exact hcopy
    rw [hb]
    simp only [ite_true]
    omega
  · have hb : dilutionBlockCopy a k i = false := by
      simp only [dilutionBlockCopy, decide_eq_false_iff_not]
      exact hcopy
    rw [hb]
    simp only [Bool.false_eq_true, ite_false]
    omega

/-- The number of positions selected among the first i positions
of one stage is the corresponding quotient of the stage numerator.
See Stull (2022), Theorem 9. -/
theorem dilutionBlockCopy_count (a k i : ℕ) (ha : a ≤ 2 ^ k) :
    ((List.range i).filter (dilutionBlockCopy a k)).length =
      a * i / (2 ^ k) := by
  induction i with
  | zero =>
      simp
  | succ i ih =>
      have hsucc :
          ((List.range (i + 1)).filter (dilutionBlockCopy a k)).length =
            ((List.range i).filter (dilutionBlockCopy a k)).length +
              (if dilutionBlockCopy a k i then 1 else 0) := by
        rw [List.range_succ, List.filter_append, List.length_append]
        cases hb : dilutionBlockCopy a k i <;> simp [hb]
      rw [hsucc, ih]
      exact (dilutionBlockCopy_quotient_step a k i ha).symm

/-- A full dyadic stage copies precisely its integer numerator
when that numerator is no larger than the stage length.
See Stull (2022), Theorem 9. -/
theorem dilutionBlockCopy_count_full (a k : ℕ) (ha : a ≤ 2 ^ k) :
    ((List.range (2 ^ k)).filter (dilutionBlockCopy a k)).length = a := by
  rw [dilutionBlockCopy_count a k (2 ^ k) ha]
  have hp : 0 < 2 ^ k := by positivity
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel_left a hp

/-- At rate one the numerator of every dyadic stage is its length.
See Stull (2022), Theorem 9. -/
theorem dilutionBlockNumerator_one (k : ℕ) :
    dilutionBlockNumerator 1 k = 2 ^ k := by
  unfold dilutionBlockNumerator
  rw [one_mul]
  have hcast : ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) := by norm_cast
  rw [hcast]
  exact Nat.floor_natCast _

/-- At rate one every position is a copy position.
See Stull (2022), Theorem 9. -/
theorem dilutionBlockCopy_full (k i : ℕ) :
    dilutionBlockCopy (2 ^ k) k i = true := by
  have hp : 0 < 2 ^ k := by positivity
  have hdiv (j : ℕ) : 2 ^ k * j / (2 ^ k) = j := by
    exact Nat.mul_div_cancel_left j hp
  simp [dilutionBlockCopy, hdiv]

/-- Every position is copied under the rate-one schedule.
See Stull (2022), Theorem 9. -/
theorem dilutionCopyPosition_one (n : ℕ) :
    dilutionCopyPosition 1 n = true := by
  unfold dilutionCopyPosition
  rw [dilutionBlockNumerator_one]
  exact dilutionBlockCopy_full _ _

/-- Rate one copies every one of the first r positions.
See Stull (2022), Theorem 9. -/
theorem dilutionCount_one (r : ℕ) : dilutionCount 1 r = r := by
  induction r with
  | zero => simp [dilutionCount]
  | succ r ih =>
      rw [dilutionCount_succ, dilutionCopyPosition_one, ih]
      rfl

/-- The rate-one diluted stream equals the signed dyadic expansion
of its source. See Stull (2022), Theorem 9. -/
theorem dilutedBits_one (t : ℝ) :
    dilutedBits 1 t = signedBinaryBit t := by
  funext n
  simp [dilutedBits, dilutionCopyPosition_one, dilutionCount_one]

/-- The rate-one diluted real equals its source in the half-open
unit interval. See Stull (2022), Theorem 9. -/
theorem dilutedReal_one (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    dilutedReal 1 t = t := by
  rw [dilutedReal, dilutedBits_one]
  exact binaryReal_signedBinaryBit t h0 h1

/-- The positive-precision logarithm is nonnegative.
See Stull (2022), Theorem 9, cost normalization. -/
private theorem dilutedRate_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- A fixed precision offset changes the binary logarithm by
at most a constant. See Stull (2022), Theorem 9, coding estimates. -/
private theorem dilutedRate_log_add_le (r c : ℕ) :
    Real.logb 2 ((r : ℝ) + (c : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) +
        Real.logb 2 ((c : ℝ) + 2) := by
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hle :
      (r : ℝ) + (c : ℝ) + 1 ≤
        ((r : ℝ) + 2) * ((c : ℝ) + 2) := by
    nlinarith [mul_nonneg hr hc]
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  rw [Real.logb_mul
    (show (r : ℝ) + 2 ≠ 0 by positivity)
    (show (c : ℝ) + 2 ≠ 0 by positivity)] at hlog
  exact hlog

/-- For every oracle there exists a real of effective lower and upper
precision rate one with uniform logarithmic bounds.
See Stull (2022), Theorem 9, rate-one case. -/
theorem exists_diluted_real_one (B : Set ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (1 : ℝ) * (r : ℝ) -
          C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne x) (dyadicRadius r) : ℝ) ∧
      (precisionComplexityNat (euclideanPresentation 1) ∅
          (euclideanOne x) (dyadicRadius r) : ℝ) ≤
        (1 : ℝ) * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨y, hy⟩ := exists_isRelativePrefixRandom B
  rcases hy with ⟨hy0, hy1, Crel, hCrel, hRel⟩
  have hyOne : euclideanOne (y 0) = y := by
    apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst j
    rfl
  obtain ⟨cLit, hLit⟩ := oracleComplexity_le_length_add_log ∅
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_map_le ∅ binaryPrefixToGridCode
      binaryPrefixToGridCode_computable
  let c : ℕ := dyadicGridShift 1
  have hWord (r : ℕ) :
      binaryPrefixToGridCode
          (binaryPrefix (signedBinaryBit (y 0)) (r + c)) =
        rationalEuclideanVectorCode 1
          (realDyadicGrid y (r + c)) := by
    have h := binaryPrefixToGridCode_eq_grid
      (signedBinaryBit (y 0)) (signedBinaryBit_canonical (y 0))
      (r + c)
    rw [binaryReal_signedBinaryBit (y 0) hy0 hy1] at h
    rw [hyOne] at h
    exact h
  have hUpperRaw (r : ℕ) :
      (precisionComplexityNat (euclideanPresentation 1) ∅ y
        (dyadicRadius r) : ℝ) ≤
      (r : ℝ) + (c : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + (c : ℝ) + 1) +
          cLit + (cMap : ℝ) := by
    have hprecNat :=
      euclideanPrecisionComplexity_le_fineGridCode ∅ y r
    have hprec :
        (precisionComplexityNat (euclideanPresentation 1) ∅ y
          (dyadicRadius r) : ℝ) ≤
        (oracleComplexity ∅
          (rationalEuclideanVectorCode 1
            (realDyadicGrid y (r + c))) : ℝ) := by
      simpa only [c] using (by exact_mod_cast hprecNat)
    have hmapNat :
        oracleComplexity ∅
            (rationalEuclideanVectorCode 1
              (realDyadicGrid y (r + c))) ≤
          oracleComplexity ∅
              (binaryPrefix (signedBinaryBit (y 0)) (r + c)) +
                cMap := by
      have h := hMap
        (binaryPrefix (signedBinaryBit (y 0)) (r + c)) []
      rw [hWord r] at h
      simpa only [oracleComplexity] using h
    have hmap :
        (oracleComplexity ∅
            (rationalEuclideanVectorCode 1
              (realDyadicGrid y (r + c))) : ℝ) ≤
          (oracleComplexity ∅
              (binaryPrefix (signedBinaryBit (y 0)) (r + c)) : ℝ) +
                (cMap : ℝ) := by
      exact_mod_cast hmapNat
    have hlength :=
      binaryPrefix_length (signedBinaryBit (y 0)) (r + c)
    have hlit :=
      hLit (binaryPrefix (signedBinaryBit (y 0)) (r + c))
    rw [hlength] at hlit
    simp only [Nat.cast_add] at hlit
    linarith only [hprec, hmap, hlit]
  have hcLog : 0 ≤ Real.logb 2 ((c : ℝ) + 2) :=
    dilutedRate_log_nonneg c
  let C : ℝ :=
    max Crel 0 + |cLit| + (cMap : ℝ) +
      (c : ℝ) + 2 * Real.logb 2 ((c : ℝ) + 2) + 5
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hClower : Crel ≤ C := by
    dsimp [C]
    have hcmax := le_max_left Crel 0
    have hmap : (0 : ℝ) ≤ (cMap : ℝ) := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
    linarith only [hcmax, abs_nonneg cLit, hmap, hc0, hcLog]
  have hCtwo : (2 : ℝ) ≤ C := by
    dsimp [C]
    have hcmax : 0 ≤ max Crel 0 := le_max_right _ _
    have hmap : (0 : ℝ) ≤ (cMap : ℝ) := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
    linarith only [hcmax, abs_nonneg cLit, hmap, hc0, hcLog]
  have hCconst :
      (c : ℝ) + 2 * Real.logb 2 ((c : ℝ) + 2) +
        cLit + (cMap : ℝ) ≤ C := by
    dsimp [C]
    have hcmax : 0 ≤ max Crel 0 := le_max_right _ _
    linarith only [hcmax, le_abs_self cLit]
  refine ⟨y 0, hy0, hy1.le, C, hC, ?_⟩
  intro r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    dilutedRate_log_nonneg r
  have hClog :
      Crel * Real.logb 2 ((r : ℝ) + 2) ≤
        C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hClower hlog
  have hUpperLog :
      2 * Real.logb 2 ((r : ℝ) + 2) ≤
        C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hCtwo hlog
  have hlow :
      (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne (y 0)) (dyadicRadius r) : ℝ) := by
    have hh := hRel r
    rw [← hyOne] at hh
    linarith only [hh, hClog, hClower]
  have hupp :
      (precisionComplexityNat (euclideanPresentation 1) ∅
          (euclideanOne (y 0)) (dyadicRadius r) : ℝ) ≤
        (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
    have hraw := hUpperRaw r
    rw [← hyOne] at hraw
    have hshift := dilutedRate_log_add_le r c
    have hscaled :
        2 * Real.logb 2 ((r : ℝ) + (c : ℝ) + 1) ≤
          2 * Real.logb 2 ((r : ℝ) + 2) +
            2 * Real.logb 2 ((c : ℝ) + 2) := by
      linarith only [hshift]
    linarith only [hraw, hscaled, hUpperLog, hCconst]
  constructor
  · simpa only [one_mul] using hlow
  · simpa only [one_mul] using hupp

/-- If the copied-bit count has its expected logarithmic rate
and finite-word reconstruction and insertion satisfy uniform
coding bounds, both precision inequalities follow with one
constant. See Stull (2022), Theorem 9, rate assembly. -/
theorem dilutedReal_rate_of_precision_bounds
    (B : Set ℕ) (s t : ℝ)
    (Ccount Crandom Cextract Cinsert : ℝ)
    (hcountC : 0 ≤ Ccount) (hrandomC : 0 ≤ Crandom)
    (hextractC : 0 ≤ Cextract) (hinsertC : 0 ≤ Cinsert)
    (hcount : ∀ r : ℕ,
      s * (r : ℝ) -
          Ccount * Real.logb 2 ((r : ℝ) + 2) - Ccount ≤
        (dilutionCount s r : ℝ) ∧
      (dilutionCount s r : ℝ) ≤ s * (r : ℝ))
    (hrandom : ∀ m : ℕ,
      (m : ℝ) -
          Crandom * Real.logb 2 ((m : ℝ) + 2) - Crandom ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne t) (dyadicRadius m) : ℝ))
    (hextract : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne t) (dyadicRadius (dilutionCount s r)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne (dilutedReal s t)) (dyadicRadius r) : ℝ) +
          Cextract * Real.logb 2 ((r : ℝ) + 2) + Cextract)
    (hinsert : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) ∅
          (euclideanOne (dilutedReal s t)) (dyadicRadius r) : ℝ) ≤
        (dilutionCount s r : ℝ) +
          Cinsert * Real.logb 2 ((r : ℝ) + 2) + Cinsert) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      s * (r : ℝ) -
          C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne (dilutedReal s t)) (dyadicRadius r) : ℝ) ∧
      (precisionComplexityNat (euclideanPresentation 1) ∅
          (euclideanOne (dilutedReal s t)) (dyadicRadius r) : ℝ) ≤
        s * (r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let C : ℝ := Ccount + Crandom + Cextract + Cinsert + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hClo : Ccount + Crandom + Cextract ≤ C := by
    dsimp [C]
    linarith only [hinsertC]
  have hChi : Cinsert ≤ C := by
    dsimp [C]
    linarith only [hcountC, hrandomC, hextractC]
  refine ⟨C, hC, ?_⟩
  intro r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    dilutedRate_log_nonneg r
  have hrmono : dilutionCount s r ≤ r := dilutionCount_le s r
  have hlogN :
      Real.logb 2 ((dilutionCount s r : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    have hh : (dilutionCount s r : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hrmono
    linarith only [hh]
  have hrandLog :
      Crandom * Real.logb 2 ((dilutionCount s r : ℝ) + 2) ≤
        Crandom * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hlogN hrandomC
  have hCloLog :
      (Ccount + Crandom + Cextract) *
          Real.logb 2 ((r : ℝ) + 2) ≤
        C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hClo hlog
  have hChiLog :
      Cinsert * Real.logb 2 ((r : ℝ) + 2) ≤
        C * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hChi hlog
  obtain ⟨hNlow, hNupp⟩ := hcount r
  have hY := hrandom (dilutionCount s r)
  have hX := hextract r
  have hUp := hinsert r
  constructor
  · linarith only [hNlow, hY, hX, hrandLog, hCloLog, hClo]
  · linarith only [hNupp, hUp, hChiLog, hChi]


/-- Every position in the length-2^k interval starting at
2^k−1 belongs to stage k. Stull (2022), Theorem 9. -/
theorem dilutionStage_at_offset (k i : ℕ) (hi : i < 2 ^ k) :
    dilutionStage (dilutionStageStart k + i) = k := by
  have hp : 0 < 2 ^ k := by positivity
  have hshift :
      dilutionStageStart k + i + 1 = 2 ^ k + i := by
    dsimp only [dilutionStageStart]
    omega
  have hlo : 2 ^ k ≤ 2 ^ k + i := Nat.le_add_right _ _
  have hhi : 2 ^ k + i < 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  change Nat.log2 (dilutionStageStart k + i + 1) = k
  rw [hshift, Nat.log2_eq_log_two]
  exact Nat.log_eq_of_pow_le_of_lt_pow hlo hhi

/-- The local position within stage k is exactly the offset
from its dyadic start. Stull (2022), Theorem 9. -/
theorem dilutionLocalPosition_at_offset (k i : ℕ)
    (hi : i < 2 ^ k) :
    dilutionLocalPosition (dilutionStageStart k + i) = i := by
  simp only [dilutionLocalPosition, dilutionStage_at_offset k i hi]
  omega

/-- The global decision on a dyadic stage is its local rational
copy predicate. Stull (2022), Theorem 9. -/
theorem dilutionCopyPosition_at_offset
    (s : ℝ) (k i : ℕ) (hi : i < 2 ^ k) :
    dilutionCopyPosition s (dilutionStageStart k + i) =
      dilutionBlockCopy (dilutionBlockNumerator s k) k i := by
  unfold dilutionCopyPosition
  rw [dilutionStage_at_offset k i hi,
    dilutionLocalPosition_at_offset k i hi]

/-- The copy count on any initial portion of one dyadic stage
is the corresponding quotient of its numerator.
Stull (2022), Theorem 9, stagewise counting. -/
theorem dilutionCount_stage_offset
    (s : ℝ) (k i : ℕ)
    (ha : dilutionBlockNumerator s k ≤ 2 ^ k)
    (hi : i ≤ 2 ^ k) :
    dilutionCount s (dilutionStageStart k + i) =
      dilutionCount s (dilutionStageStart k) +
        dilutionBlockNumerator s k * i / 2 ^ k := by
  induction i with
  | zero =>
      simp
  | succ i ih =>
      have hip : i < 2 ^ k := by omega
      have hprev : i ≤ 2 ^ k := by omega
      have hcopy := dilutionCopyPosition_at_offset s k i hip
      have hquot :=
        dilutionBlockCopy_quotient_step
          (dilutionBlockNumerator s k) k i ha
      calc
        dilutionCount s (dilutionStageStart k + (i + 1)) =
            dilutionCount s (dilutionStageStart k + i) +
              (if dilutionBlockCopy (dilutionBlockNumerator s k)
                  k i then 1 else 0) := by
            rw [show dilutionStageStart k + (i + 1) =
                (dilutionStageStart k + i) + 1 by omega]
            rw [dilutionCount_succ, hcopy]
        _ = dilutionCount s (dilutionStageStart k) +
              (dilutionBlockNumerator s k * i / 2 ^ k +
                (if dilutionBlockCopy
                    (dilutionBlockNumerator s k) k i then 1 else 0)) := by
            rw [ih hprev]
            omega
        _ = dilutionCount s (dilutionStageStart k) +
              dilutionBlockNumerator s k * (i + 1) / 2 ^ k := by
            rw [hquot]

/-- The start of the succeeding stage is the end of the
preceding dyadic block. Stull (2022), Theorem 9. -/
theorem dilutionStageStart_succ (k : ℕ) :
    dilutionStageStart (k + 1) =
      dilutionStageStart k + 2 ^ k := by
  dsimp only [dilutionStageStart]
  rw [pow_succ]
  have hp : 0 < 2 ^ k := by positivity
  omega

/-- The number copied by the beginning of stage k is the sum
of the integer numerators of all preceding stages.
Stull (2022), Theorem 9, dyadic stage count. -/
theorem dilutionCount_stage_start
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    dilutionCount s (dilutionStageStart k) =
      ∑ i ∈ Finset.range k, dilutionBlockNumerator s i := by
  induction k with
  | zero =>
      simp [dilutionStageStart, dilutionCount]
  | succ k ih =>
      have hk : dilutionBlockNumerator s k ≤ 2 ^ k := by
        have hnum := (dilutionBlockNumerator_error s k hs0).1
        have hupper : s * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hs1
              (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
        have hcast :
            (dilutionBlockNumerator s k : ℝ) ≤
              ((2 ^ k : ℕ) : ℝ) := by
          have hh :
              (dilutionBlockNumerator s k : ℝ) ≤ (2 : ℝ) ^ k :=
            hnum.trans hupper
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
        exact_mod_cast hcast
      rw [dilutionStageStart_succ,
        dilutionCount_stage_offset s k (2 ^ k) hk le_rfl]
      have hp : 0 < 2 ^ k := by positivity
      have hfull :
          dilutionBlockNumerator s k * 2 ^ k / 2 ^ k =
            dilutionBlockNumerator s k := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_cancel_left _ hp
      rw [hfull, ih, Finset.sum_range_succ]

/-- The binary stage of a precision r starts before r and
the part of that stage ending at r has length at most 2^k.
Stull (2022), Theorem 9. -/
theorem dilutionStage_precision_bounds (r : ℕ) :
    dilutionStageStart (dilutionStage r) ≤ r ∧
      r - dilutionStageStart (dilutionStage r) ≤
        2 ^ dilutionStage r := by
  let k := dilutionStage r
  have hlo : 2 ^ k ≤ r + 1 := by
    simpa only [k, dilutionStage, Nat.log2_eq_log_two] using
      Nat.pow_log_le_self 2 (Nat.add_one_ne_zero r)
  have hhi : r + 1 < 2 ^ (k + 1) := by
    simpa only [k, dilutionStage, Nat.log2_eq_log_two] using
      (Nat.lt_pow_succ_log_self
        (by norm_num : 1 < (2 : ℕ)) (r + 1))
  have hpow : 0 < 2 ^ k := by positivity
  have hfirst : dilutionStageStart k ≤ r := by
    dsimp only [dilutionStageStart]
    omega
  have hlast : r - dilutionStageStart k ≤ 2 ^ k := by
    rw [pow_succ] at hhi
    dsimp only [dilutionStageStart]
    omega
  exact ⟨hfirst, hlast⟩

/-- The total copy count has an exact formula consisting of
all completed stages and the partial current stage.
Stull (2022), Theorem 9, dyadic counting identity. -/
theorem dilutionCount_stage_formula
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (r : ℕ) :
    let k := dilutionStage r
    let i := r - dilutionStageStart k
    dilutionCount s r =
      (∑ j ∈ Finset.range k, dilutionBlockNumerator s j) +
        dilutionBlockNumerator s k * i / 2 ^ k := by
  dsimp only
  let k := dilutionStage r
  let i := r - dilutionStageStart k
  obtain ⟨hstart, hi⟩ := dilutionStage_precision_bounds r
  have hBound : dilutionBlockNumerator s k ≤ 2 ^ k := by
    have hl := (dilutionBlockNumerator_error s k hs0).1
    have hu : s * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hs1
          (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
    have hcast : (dilutionBlockNumerator s k : ℝ) ≤
        ((2 ^ k : ℕ) : ℝ) := by
      have hh :
          (dilutionBlockNumerator s k : ℝ) ≤ (2 : ℝ) ^ k :=
        hl.trans hu
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
    exact_mod_cast hcast
  have hst : dilutionStageStart k ≤ r := hstart
  have hri : dilutionStageStart k + i = r := Nat.add_sub_of_le hst
  have hcount := dilutionCount_stage_offset s k i hBound hi
  rw [dilutionCount_stage_start s hs0 hs1 k] at hcount
  simpa only [hri] using hcount

/-- Over k complete stages, the sum of stage numerators
differs from the corresponding real-valued ideal by at most k.
Stull (2022), Theorem 9, integer floor discrepancy. -/
theorem dilutionCompletedStages_bounds
    (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    let total : ℝ :=
      ∑ j ∈ Finset.range k, (dilutionBlockNumerator s j : ℝ)
    s * ((2 : ℝ) ^ k - 1) - (k : ℝ) ≤ total ∧
      total ≤ s * ((2 : ℝ) ^ k - 1) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      dsimp only at ih ⊢
      rw [Finset.sum_range_succ]
      obtain ⟨hl, hu⟩ := ih
      obtain ⟨ha, hb⟩ := dilutionBlockNumerator_error s k hs
      have hsplit :
          s * ((2 : ℝ) ^ (k + 1) - 1) =
            s * ((2 : ℝ) ^ k - 1) + s * (2 : ℝ) ^ k := by
        rw [pow_succ]
        ring
      constructor
      · rw [hsplit]
        push_cast
        linarith only [hl, hb.le]
      · rw [hsplit]
        linarith only [hu, ha]

/-- The partial-stage quotient differs from its target rate by
at most two positions: one floor for the rate, one division floor.
Stull (2022), Theorem 9, local discrepancy. -/
theorem dilutionPartialStage_bounds
    (s : ℝ) (k i : ℕ) (hs : 0 ≤ s) (hi : i ≤ 2 ^ k) :
    let a := dilutionBlockNumerator s k
    let n := a * i / 2 ^ k
    s * (i : ℝ) - 2 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ s * (i : ℝ) := by
  dsimp only
  let a : ℕ := dilutionBlockNumerator s k
  let d : ℕ := 2 ^ k
  let n : ℕ := a * i / d
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdReal : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast hd
  have hiReal : (i : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hi
  have ha := dilutionBlockNumerator_error s k hs
  have haLow : (a : ℝ) ≤ s * (d : ℝ) := by
    simpa only [a, d, Nat.cast_pow, Nat.cast_ofNat] using ha.1
  have haHigh : s * (d : ℝ) < (a : ℝ) + 1 := by
    simpa only [a, d, Nat.cast_pow, Nat.cast_ofNat] using ha.2
  have hmulLow :
      (a : ℝ) * (i : ℝ) ≤ (s * (d : ℝ)) * (i : ℝ) :=
    mul_le_mul_of_nonneg_right haLow (Nat.cast_nonneg _)
  have hmulHigh :
      (s * (d : ℝ)) * (i : ℝ) ≤ ((a : ℝ) + 1) * (i : ℝ) :=
    mul_le_mul_of_nonneg_right haHigh.le (Nat.cast_nonneg _)
  have hnDiv : n * d ≤ a * i := by
    dsimp only [n]
    exact Nat.div_mul_le_self _ _
  have hnDivReal :
      (n : ℝ) * (d : ℝ) ≤ (a : ℝ) * (i : ℝ) := by
    exact_mod_cast hnDiv
  have hnUpper : a * i < d * (n + 1) := by
    dsimp only [n]
    exact Nat.lt_mul_div_succ _ hd
  have hnUpperReal :
      (a : ℝ) * (i : ℝ) <
        (d : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast hnUpper
  have hUpper :
      (n : ℝ) ≤ s * (i : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hdReal).mp
    nlinarith only [hnDivReal, hmulLow]
  have hLower :
      s * (i : ℝ) - 2 ≤ (n : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hdReal).mp
    nlinarith only [hmulHigh, hnUpperReal, hiReal]
  exact ⟨hLower, hUpper⟩

/-- The number of copied digits below precision r differs from
s·r by at most a logarithmic term, with no hidden stage-dependent
constant. Stull (2022), Theorem 9, global density estimate. -/
theorem dilutionCount_rate_bounds
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      s * (r : ℝ) -
          C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (dilutionCount s r : ℝ) ∧
      (dilutionCount s r : ℝ) ≤ s * (r : ℝ) := by
  refine ⟨4, by norm_num, ?_⟩
  intro r
  let k := dilutionStage r
  let i := r - dilutionStageStart k
  let S : ℝ :=
    ∑ j ∈ Finset.range k, (dilutionBlockNumerator s j : ℝ)
  let N : ℕ := dilutionBlockNumerator s k * i / 2 ^ k
  have hformula :
      dilutionCount s r =
        (∑ j ∈ Finset.range k, dilutionBlockNumerator s j) +
          dilutionBlockNumerator s k * i / 2 ^ k := by
    simpa only [k, i] using
      (dilutionCount_stage_formula s hs0 hs1 r)
  have hCount :
      (dilutionCount s r : ℝ) = S + (N : ℝ) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) hformula
    push_cast at hh
    simpa only [S, N] using hh
  obtain ⟨hstart, hi⟩ := dilutionStage_precision_bounds r
  have hPartial :=
    dilutionPartialStage_bounds s k i hs0 hi
  dsimp only [N] at hPartial
  have hCompleted := dilutionCompletedStages_bounds s hs0 k
  dsimp only [S] at hCompleted
  have hstartReal :
      (dilutionStageStart k : ℝ) =
        (2 : ℝ) ^ k - 1 := by
    have hkPos : 1 ≤ 2 ^ k := by
      have hp : 0 < 2 ^ k := by positivity
      omega
    dsimp only [dilutionStageStart]
    rw [Nat.cast_sub hkPos]
    push_cast
    ring
  have hst : dilutionStageStart k ≤ r := hstart
  have hri : r = dilutionStageStart k + i := by
    dsimp only [i]
    exact (Nat.add_sub_of_le hst).symm
  have hrReal :
      (r : ℝ) = ((2 : ℝ) ^ k - 1) + (i : ℝ) := by
    rw [hri, Nat.cast_add, hstartReal]
  have hlogBound :
      (k : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    have hPow : 2 ^ k ≤ r + 1 := by
      simpa only [k, dilutionStage, Nat.log2_eq_log_two] using
        (Nat.pow_log_le_self 2 (Nat.add_one_ne_zero r))
    have hPowReal :
        (2 : ℝ) ^ k ≤ (r : ℝ) + 2 := by
      have hh : ((2 ^ k : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by
        exact_mod_cast hPow
      norm_cast at hh ⊢
      linarith only [hh]
    calc
      (k : ℝ) =
          Real.logb 2 ((2 : ℝ) ^ k) := by
            rw [Real.logb_pow,
              Real.logb_self_eq_one
                (by norm_num : (1 : ℝ) < 2)]
            ring
      _ ≤ Real.logb 2 ((r : ℝ) + 2) :=
          Real.logb_le_logb_of_le
            (by norm_num : (1 : ℝ) < 2)
            (by positivity) hPowReal
  have hlogOne :
      (1 : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    have htwo :
        Real.logb 2 (2 : ℝ) = 1 :=
      Real.logb_self_eq_one
        (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hle :
        Real.logb 2 (2 : ℝ) ≤
          Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by norm_num) (by linarith only [hr])
    linarith only [hle, htwo]
  constructor
  · have hbase :
        s * (r : ℝ) - ((k : ℝ) + 2) ≤
          (dilutionCount s r : ℝ) := by
      rw [hrReal]
      linarith only [hCount, hCompleted.1, hPartial.1]
    linarith only [hbase, hlogBound, hlogOne]
  · rw [hrReal]
    linarith only [hCount, hCompleted.2, hPartial.2]



/-- The integer parameter at precision r determines the finite
set of copy positions below any n≤r.
Stull (2022), Theorem 9, finite copy enumeration. -/
def dilutionFiniteCopyPositions (r a n : ℕ) : List ℕ :=
  (List.range n).filter (dilutionCopyFromNumerator r a)

/-- The finite count is computed from the integer parameter,
without querying the real rate.
Stull (2022), Theorem 9, finite copy enumeration. -/
def dilutionFiniteCount (r a n : ℕ) : ℕ :=
  (dilutionFiniteCopyPositions r a n).length

/-- A finite rational-rate copy predicate is primitive recursive
in the stage parameter, its numerator and the queried position.
Stull (2022), Theorem 9, finite decoding. -/
theorem dilutionCopyFromNumerator_primrec :
    Primrec (fun z : (ℕ × ℕ) × ℕ =>
      dilutionCopyFromNumerator z.1.1 z.1.2 z.2) := by
  let T := (ℕ × ℕ) × ℕ
  have hr : Primrec (fun z : T => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun z : T => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hn : Primrec (fun z : T => z.2) := Primrec.snd
  have hpow : Primrec (fun n : ℕ => 2 ^ n) := by
    have hh := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
      (Primrec.const 2) Primrec.id
    exact hh
  have hstage : Primrec dilutionStage := by
    have hh :=
      Kolmogorov.NatLog.nat_log2_primrec.comp Primrec.succ
    exact hh
  have hstageR : Primrec (fun z : T => dilutionStage z.1.1) :=
    hstage.comp hr
  have hstageN : Primrec (fun z : T => dilutionStage z.2) :=
    hstage.comp hn
  have hgap : Primrec (fun z : T =>
      dilutionStage z.1.1 - dilutionStage z.2) :=
    Primrec.nat_sub.comp hstageR hstageN
  have hden : Primrec (fun z : T =>
      2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) :=
    hpow.comp hgap
  have haLocal : Primrec (fun z : T =>
      z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) :=
    Primrec.nat_div.comp ha hden
  have hstart : Primrec (fun z : T =>
      dilutionStageStart (dilutionStage z.2)) :=
    (Primrec.nat_sub.comp (hpow.comp hstageN)
      (Primrec.const 1)).of_eq (fun _ => rfl)
  have hlocal : Primrec (fun z : T =>
      dilutionLocalPosition z.2) :=
    Primrec.nat_sub.comp hn hstart
  have hnext : Primrec (fun z : T =>
      dilutionLocalPosition z.2 + 1) :=
    Primrec.succ.comp hlocal
  have hnumFirst : Primrec (fun z : T =>
      (z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) *
        (dilutionLocalPosition z.2 + 1)) :=
    Primrec.nat_mul.comp haLocal hnext
  have hnumPrev : Primrec (fun z : T =>
      (z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) *
        dilutionLocalPosition z.2) :=
    Primrec.nat_mul.comp haLocal hlocal
  have hlength : Primrec (fun z : T => 2 ^ dilutionStage z.2) :=
    hpow.comp hstageN
  have hfirst : Primrec (fun z : T =>
      (z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) *
        (dilutionLocalPosition z.2 + 1) / 2 ^ dilutionStage z.2) :=
    Primrec.nat_div.comp hnumFirst hlength
  have hprev : Primrec (fun z : T =>
      (z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) *
        dilutionLocalPosition z.2 / 2 ^ dilutionStage z.2) :=
    Primrec.nat_div.comp hnumPrev hlength
  have hcopy : Primrec (fun z : T =>
      decide
        ((z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) *
            dilutionLocalPosition z.2 / 2 ^ dilutionStage z.2 <
          (z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) *
            (dilutionLocalPosition z.2 + 1) /
              2 ^ dilutionStage z.2)) := by
    have hp := Primrec.nat_lt.comp hprev hfirst
    have hh := PrimrecPred.decide hp
    exact hh
  change Primrec (fun z : T =>
    decide
      ((z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) *
          dilutionLocalPosition z.2 / 2 ^ dilutionStage z.2 <
        (z.1.2 / 2 ^ (dilutionStage z.1.1 - dilutionStage z.2)) *
          (dilutionLocalPosition z.2 + 1) /
            2 ^ dilutionStage z.2))
  exact hcopy

/-- Filtering a finite range by the rational numerator copy
predicate is primitive recursive. Stull (2022), Theorem 9. -/
private theorem dilutionFiniteCopyPositions_primrec :
    Primrec (fun z : (ℕ × ℕ) × ℕ =>
      dilutionFiniteCopyPositions z.1.1 z.1.2 z.2) := by
  let T := (ℕ × ℕ) × ℕ
  have hpositions : Primrec (fun z : T => List.range z.2) :=
    Primrec.list_range.comp Primrec.snd
  have hp : Primrec₂
      (fun z : T => fun n : ℕ =>
        dilutionCopyFromNumerator z.1.1 z.1.2 n) := by
    have hfst : Primrec (fun z : T × ℕ => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hsnd : Primrec (fun z : T × ℕ => z.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hn : Primrec (fun z : T × ℕ => z.2) := Primrec.snd
    have hargs : Primrec (fun z : T × ℕ =>
        ((z.1.1.1, z.1.1.2), z.2)) :=
      (hfst.pair hsnd).pair hn
    have hh := dilutionCopyFromNumerator_primrec.comp hargs
    exact hh.to₂
  exact (Primrec.list_filter hpositions hp).of_eq (fun _ => rfl)

/-- The finite copy count is primitive recursive from one
numerator and two integers. Stull (2022), Theorem 9. -/
theorem dilutionFiniteCount_primrec :
    Primrec (fun z : (ℕ × ℕ) × ℕ =>
      dilutionFiniteCount z.1.1 z.1.2 z.2) := by
  exact (Primrec.list_length.comp
    dilutionFiniteCopyPositions_primrec).of_eq (fun _ => rfl)

/-- At every n≤r the finite numerator gives exactly the
same list of copy positions as the original real schedule.
Stull (2022), Theorem 9, finite copy correctness. -/
theorem dilutionFiniteCopyPositions_eq
    (s : ℝ) (r n : ℕ) (hn : n ≤ r) :
    dilutionFiniteCopyPositions r
        (dilutionBlockNumerator s (dilutionStage r)) n =
      (List.range n).filter (dilutionCopyPosition s) := by
  induction n with
  | zero =>
      simp [dilutionFiniteCopyPositions]
  | succ n ih =>
      have hnle : n ≤ r := by omega
      have hflag := dilutionCopyFromNumerator_eq s n r hnle
      unfold dilutionFiniteCopyPositions at ih ⊢
      simp only [List.range_succ, List.filter_append]
      rw [ih hnle]
      have hsingle :
          List.filter
              (dilutionCopyFromNumerator r
                (dilutionBlockNumerator s (dilutionStage r))) [n] =
            List.filter (dilutionCopyPosition s) [n] := by
        cases hb : dilutionCopyPosition s n <;> simp [hflag, hb]
      rw [hsingle]

/-- The finite numerator count coincides with the total number
of copies before n whenever n≤r.
Stull (2022), Theorem 9, copy indexing. -/
theorem dilutionFiniteCount_eq
    (s : ℝ) (r n : ℕ) (hn : n ≤ r) :
    dilutionFiniteCount r
        (dilutionBlockNumerator s (dilutionStage r)) n =
      dilutionCount s n := by
  exact congrArg List.length
    (dilutionFiniteCopyPositions_eq s r n hn)

/-- A finite binary prefix can be read at every index below
its length, independently of the rest of the infinite stream.
Stull (2022), Theorem 9, finite word semantics. -/
private theorem dilutionBinaryPrefix_getD
    (w : ℕ → Bool) (r n : ℕ) (hn : n < r) :
    (binaryPrefix w r).getD n false = w n := by
  simp [binaryPrefix, List.getD, hn]

/-- The count of copied positions is monotone in the prefix
length. Stull (2022), Theorem 9, copy enumeration. -/
theorem dilutionCount_monotone (s : ℝ) :
    Monotone (dilutionCount s) := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      rw [dilutionCount_succ]
      cases hcopy : dilutionCopyPosition s m <;>
        simp only [Bool.false_eq_true, ite_false,
          ite_true, add_zero] <;> omega

/-- Filtering the actual diluted digits at the copy positions
returns exactly the source prefix of length equal to the copy
count. Stull (2022), Theorem 9, extraction identity. -/
theorem dilutionFilteredBits_eq_source
    (s t : ℝ) (r : ℕ) :
    ((List.range r).filter (dilutionCopyPosition s)).map
        (dilutedBits s t) =
      binaryPrefix (signedBinaryBit t) (dilutionCount s r) := by
  induction r with
  | zero => simp [binaryPrefix, dilutionCount]
  | succ r ih =>
      rw [List.range_succ, List.filter_append,
        List.map_append, dilutionCount_succ]
      cases hcopy : dilutionCopyPosition s r with
      | false =>
          simp only [List.filter_singleton, hcopy,
            Bool.false_eq_true, ite_false, add_zero, Bool.cond_false,
            List.map_nil, List.append_nil]
          exact ih
      | true =>
          have hbit := dilutedBits_copy s t r hcopy
          simp only [List.filter_singleton, hcopy, ite_true, Bool.cond_true,
            List.map_cons, List.map_nil]
          rw [ih, hbit]
          simp only [binaryPrefix, List.range_succ,
            List.map_append, List.map_singleton]

/-- Select the bits of a finite input word at precisely the
copy positions determined by one numerator.
Stull (2022), Theorem 9, extraction algorithm. -/
def dilutionExtractWord (r a : ℕ) (w : BitString) : BitString :=
  (dilutionFiniteCopyPositions r a r).map
    (fun n => w.getD n false)

/-- The finite extraction algorithm is computable in the one
numerator, the precision and the bit string.
Stull (2022), Theorem 9, effective extraction. -/
theorem dilutionExtractWord_computable :
    Computable (fun z : (ℕ × ℕ) × BitString =>
      dilutionExtractWord z.1.1 z.1.2 z.2) := by
  let T := (ℕ × ℕ) × BitString
  have hfirst : Computable (fun z : T => z.1) :=
    (Computable.fst : Computable (@Prod.fst (ℕ × ℕ) BitString))
  have hword : Computable (fun z : T => z.2) :=
    (Computable.snd : Computable (@Prod.snd (ℕ × ℕ) BitString))
  have hnum : Computable (fun z : T => z.1.1) := by
    have hf : Computable (@Prod.fst ℕ ℕ) := Computable.fst
    have hh := hf.comp hfirst
    exact hh
  have hparam : Computable (fun z : T => z.1.2) := by
    have hf : Computable (@Prod.snd ℕ ℕ) := Computable.snd
    have hh := hf.comp hfirst
    exact hh
  have hargs : Computable (fun z : T =>
      ((z.1.1, z.1.2), z.1.1)) := by
    have hh := (hnum.pair hparam).pair hnum
    exact hh
  have hpositions : Computable (fun z : T =>
      dilutionFiniteCopyPositions z.1.1 z.1.2 z.1.1) := by
    have hh := dilutionFiniteCopyPositions_primrec.to_comp.comp hargs
    exact hh
  have hreadFirst : Computable (fun z : T × ℕ => z.1.2) := by
    have hf : Computable (@Prod.fst T ℕ) := Computable.fst
    have hh := hword.comp hf
    exact hh
  have hreadIndex : Computable (fun z : T × ℕ => z.2) :=
    (Computable.snd : Computable (@Prod.snd T ℕ))
  have hread : Computable₂
      (fun z : T => fun n : ℕ => z.2.getD n false) := by
    have hh : Computable (fun z : T × ℕ =>
        z.1.2.getD z.2 false) := by
      have h := (Primrec.list_getD false).to_comp.comp
        hreadFirst hreadIndex
      exact h
    exact hh.to₂
  have hmap : Computable (fun z : T =>
      (dilutionFiniteCopyPositions z.1.1 z.1.2 z.1.1).map
        (fun n => z.2.getD n false)) := by
    have hh := Computable.list_map hpositions hread
    exact hh
  change Computable (fun z : T =>
    (dilutionFiniteCopyPositions z.1.1 z.1.2 z.1.1).map
      (fun n => z.2.getD n false))
  exact hmap

/-- Extracting copied positions from an r-bit diluted prefix
recovers exactly the first dilutionCount(s,r) source digits.
Stull (2022), Theorem 9, finite-word inverse. -/
theorem dilutionExtractWord_eq_source
    (s t : ℝ) (r : ℕ) :
    dilutionExtractWord r
        (dilutionBlockNumerator s (dilutionStage r))
        (binaryPrefix (dilutedBits s t) r) =
      binaryPrefix (signedBinaryBit t) (dilutionCount s r) := by
  rw [dilutionExtractWord, dilutionFiniteCopyPositions_eq s r r le_rfl]
  have hmap :
      (((List.range r).filter (dilutionCopyPosition s)).map
        (fun n => (binaryPrefix (dilutedBits s t) r).getD n false)) =
      ((List.range r).filter (dilutionCopyPosition s)).map
        (dilutedBits s t) := by
    apply List.map_congr_left
    intro n hn
    have hnRange : n < r :=
      List.mem_range.mp (List.mem_of_mem_filter hn)
    exact dilutionBinaryPrefix_getD (dilutedBits s t) r n hnRange
  rw [hmap]
  exact dilutionFilteredBits_eq_source s t r

/-- Insert a finite source prefix at the copy positions,
putting zero at the remaining positions.
Stull (2022), Theorem 9, finite insertion algorithm. -/
def dilutionInsertWord (r a : ℕ) (w : BitString) : BitString :=
  (List.range r).map (fun n =>
    if dilutionCopyFromNumerator r a n then
      w.getD (dilutionFiniteCount r a n) false
    else false)

/-- Finite insertion is computable uniformly from the numerator,
precision and the source word.
Stull (2022), Theorem 9, effective insertion. -/
theorem dilutionInsertWord_computable :
    Computable (fun z : (ℕ × ℕ) × BitString =>
      dilutionInsertWord z.1.1 z.1.2 z.2) := by
  let T := (ℕ × ℕ) × BitString
  have hfirst : Primrec (fun z : T => z.1) := Primrec.fst
  have hnum : Primrec (fun z : T => z.1.1) :=
    Primrec.fst.comp hfirst
  have hparam : Primrec (fun z : T => z.1.2) :=
    Primrec.snd.comp hfirst
  have hword : Primrec (fun z : T => z.2) := Primrec.snd
  have hpositions : Computable (fun z : T => List.range z.1.1) :=
    (Primrec.list_range.comp hnum).to_comp
  have hargs : Primrec (fun z : T × ℕ =>
      ((z.1.1.1, z.1.1.2), z.2)) :=
    ((hnum.comp Primrec.fst).pair
      (hparam.comp Primrec.fst)).pair Primrec.snd
  have hcopy : Primrec (fun z : T × ℕ =>
      dilutionCopyFromNumerator z.1.1.1 z.1.1.2 z.2) :=
    dilutionCopyFromNumerator_primrec.comp hargs
  have hcount : Primrec (fun z : T × ℕ =>
      dilutionFiniteCount z.1.1.1 z.1.1.2 z.2) :=
    dilutionFiniteCount_primrec.comp hargs
  have hread : Primrec (fun z : T × ℕ =>
      z.1.2.getD
        (dilutionFiniteCount z.1.1.1 z.1.1.2 z.2) false) :=
    (Primrec.list_getD false).comp
      (hword.comp Primrec.fst) hcount
  have hbody : Computable₂
      (fun z : T => fun n : ℕ =>
        if dilutionCopyFromNumerator z.1.1 z.1.2 n then
          z.2.getD (dilutionFiniteCount z.1.1 z.1.2 n) false
        else false) := by
    have hh : Primrec (fun z : T × ℕ =>
      bif dilutionCopyFromNumerator z.1.1.1 z.1.1.2 z.2 then
        z.1.2.getD
          (dilutionFiniteCount z.1.1.1 z.1.1.2 z.2) false
      else false) :=
      Primrec.cond hcopy hread (Primrec.const false)
    have hh' : Primrec (fun z : T × ℕ =>
      if dilutionCopyFromNumerator z.1.1.1 z.1.1.2 z.2 then
        z.1.2.getD
          (dilutionFiniteCount z.1.1.1 z.1.1.2 z.2) false
      else false) := by
      apply hh.of_eq
      intro z
      cases hflag : dilutionCopyFromNumerator
          z.1.1.1 z.1.1.2 z.2 <;> simp
    exact hh'.to_comp.to₂
  exact (Computable.list_map hpositions hbody).of_eq (fun _ => rfl)

/-- The inserted prefix formed from the first copied source digits
is exactly the true diluted binary prefix.
Stull (2022), Theorem 9, finite-word insertion identity. -/
theorem dilutionInsertWord_eq_prefix
    (s t : ℝ) (r : ℕ) :
    dilutionInsertWord r
        (dilutionBlockNumerator s (dilutionStage r))
        (binaryPrefix (signedBinaryBit t) (dilutionCount s r)) =
      binaryPrefix (dilutedBits s t) r := by
  unfold dilutionInsertWord binaryPrefix
  apply List.map_congr_left
  intro n hn
  have hnr : n < r := List.mem_range.mp hn
  have hflag :=
    dilutionCopyFromNumerator_eq s n r hnr.le
  have hcount :=
    dilutionFiniteCount_eq s r n hnr.le
  by_cases hcopy : dilutionCopyPosition s n = true
  · have hstep :
        dilutionCount s (n + 1) = dilutionCount s n + 1 := by
      simpa only [hcopy, ite_true] using dilutionCount_succ s n
    have hmono :
        dilutionCount s (n + 1) ≤ dilutionCount s r :=
      dilutionCount_monotone s (Nat.succ_le_of_lt hnr)
    have hcost : dilutionCount s n < dilutionCount s r := by
      omega
    rw [hflag, hcopy]
    simp only [ite_true]
    rw [hcount]
    have hlookup :
        (List.map (signedBinaryBit t)
          (List.range (dilutionCount s r))).getD
            (dilutionCount s n) false =
          signedBinaryBit t (dilutionCount s n) := by
      simpa only [binaryPrefix] using
        dilutionBinaryPrefix_getD (signedBinaryBit t)
          (dilutionCount s r) (dilutionCount s n) hcost
    rw [hlookup]
    exact (dilutedBits_copy s t n hcopy).symm
  · have hncopy : dilutionCopyPosition s n = false := by
      cases hb : dilutionCopyPosition s n
      · rfl
      · exact (hcopy hb).elim
    rw [hflag, hncopy]
    simp only [Bool.false_eq_true, ite_false]
    exact (dilutedBits_zero s t n hncopy).symm



/-- The one-dimensional Euclidean distance agrees with the
ordinary real distance. Lutz–Lutz (2018), Section 4. -/
private theorem dilutionOneDimensional_dist (u v : ℝ) :
    dist (euclideanOne u) (euclideanOne v) = dist u v := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- The signed length-m source prefix is a legal rational
approximant to its source real at precision m.
Stull (2022), Theorem 9, signed binary approximants. -/
theorem dilutionSourcePrefix_near
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    dist
        (rationalEuclideanPoint
          (fun _ : Fin 1 =>
            Kolmogorov.bitsValue
              (binaryPrefix (signedBinaryBit t) m)))
        (euclideanOne t) < dyadicRadius m := by
  have hfloor :=
    binaryReal_realDyadicFloor
      (signedBinaryBit t) (signedBinaryBit_canonical t) m
  rw [binaryReal_signedBinaryBit t ht0 ht1] at hfloor
  have heq :
      rationalEuclideanPoint
        (fun _ : Fin 1 =>
          Kolmogorov.bitsValue
            (binaryPrefix (signedBinaryBit t) m)) =
      euclideanOne
        (Kolmogorov.bitsValue
          (binaryPrefix (signedBinaryBit t) m) : ℝ) := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp [rationalEuclideanPoint_apply, euclideanOne]
  rw [heq, dilutionOneDimensional_dist, Real.dist_eq]
  have hh := realDyadicFloor_error t m
  rw [← hfloor, abs_sub_comm, abs_of_nonneg hh.1]
  exact hh.2

/-- A rational approximation to the diluted real determines
its exact length-r canonical binary prefix after one bounded
coarse-grid choice. Stull (2022), Theorem 9;
Lutz–Lutz (2018), Theorem 3. -/
theorem dilutionNearbyPrefix_recovery
    (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (r i : ℕ)
    (hi : dist ((euclideanPresentation 1).ι i)
      (euclideanOne (dilutedReal s t)) < dyadicRadius r) :
    ∃ e : ℕ, e < nearbyAdviceBound 1 ∧
      binaryGridCodeToPrefix
        (rationalConditionalNearbyCode 1
          (natBits (euclideanCanonicalIndex 1 i)) r e, r) =
        binaryPrefix (dilutedBits s t) r := by
  let p : Fin 1 → ℚ :=
    (@Encodable.decode (Fin 1 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hp : rationalEuclideanPoint p ∈
      Metric.ball (euclideanOne (dilutedReal s t)) (dyadicRadius r) := by
    apply Metric.mem_ball.mpr
    simpa only [p, euclideanPresentation_center_rationalVector] using hi
  obtain ⟨e, he, hgrid⟩ :=
    rationalConditionalNearbyCode_exists
      (euclideanOne (dilutedReal s t)) p r hp
  refine ⟨e, he, ?_⟩
  have hcode :
      natBits (euclideanCanonicalIndex 1 i) =
        rationalEuclideanVectorCode 1 p := rfl
  rw [hcode, hgrid]
  simpa only [dilutedReal] using
    binaryGridCodeToPrefix_eq_prefix
      (dilutedBits s t) (dilutedBits_canonical_of_lt_one s t hs0 hs1) r

/-- Recover a rational source-grid code from a rational diluted
point, a literal rate numerator, one precision, and one bounded
nearby-grid index. Stull (2022), Theorem 9, extraction coding. -/
private noncomputable def dilutionExtractionReconstruction
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  let sourceWord : BitString :=
    binaryGridCodeToPrefix
      (rationalConditionalNearbyCode 1 z.1.1.1 z.1.2 z.2, z.1.2)
  binaryPrefixToGridCode
    (dilutionExtractWord z.1.2 (decodeBits z.1.1.2) sourceWord)

/-- Extraction from rational conditions and one numerator
is a computable finite-word transformation.
Stull (2022), Theorem 9; Lutz–Lutz (2018), Theorem 3. -/
private theorem dilutionExtractionReconstruction_computable :
    Computable dilutionExtractionReconstruction := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have hfirst :
      Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hlast : Computable (@Prod.snd ((BitString × BitString) × ℕ) ℕ) :=
    Computable.snd
  have hpair : Computable (fun z : T => z.1.1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp hfirst
    exact hh
  have hp : Computable (fun z : T => z.1.1.1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hpair
    exact hh
  have hword : Computable (fun z : T => z.1.1.2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hpair
    exact hh
  have hr : Computable (fun z : T => z.1.2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp hfirst
    exact hh
  have ha : Computable (fun z : T => decodeBits z.1.1.2) := by
    have hh := decodeBits_computable.comp hword
    exact hh
  have hnear :
      Computable (fun z : T =>
        rationalConditionalNearbyCode 1 z.1.1.1 z.1.2 z.2) := by
    have hh := (rationalConditionalNearbyCode_computable 1).comp
      ((hp.pair hr).pair hlast)
    exact hh
  have hbits :
      Computable (fun z : T =>
        binaryGridCodeToPrefix
          (rationalConditionalNearbyCode 1 z.1.1.1 z.1.2 z.2, z.1.2)) := by
    have hh := binaryGridCodeToPrefix_computable.comp
      (hnear.pair hr)
    exact hh
  have hextract :
      Computable (fun z : T =>
        dilutionExtractWord z.1.2 (decodeBits z.1.1.2)
          (binaryGridCodeToPrefix
            (rationalConditionalNearbyCode 1 z.1.1.1 z.1.2 z.2,
              z.1.2))) := by
    have hh := dilutionExtractWord_computable.comp
      ((hr.pair ha).pair hbits)
    exact hh
  have hh := binaryPrefixToGridCode_computable.comp hextract
  exact hh.of_eq (fun _ => rfl)

/-- Insert a literal source prefix according to the two packed
integer parameters r and floor(s·2^stage), producing a
rational grid code for the diluted real.
Stull (2022), Theorem 9, insertion coding. -/
private def dilutionInsertionReconstruction
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  let ra := Nat.unpair z.1.2
  binaryPrefixToGridCode
    (dilutionInsertWord ra.1 ra.2 z.1.1.2)

/-- Rational insertion uses only computable operations and a
finite integer parameter; the real copying rate is never
supplied to the machine. Stull (2022), Theorem 9. -/
private theorem dilutionInsertionReconstruction_computable :
    Computable dilutionInsertionReconstruction := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have hfirst :
      Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hpair : Computable (fun z : T => z.1.1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp hfirst
    exact hh
  have hword : Computable (fun z : T => z.1.1.2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hpair
    exact hh
  have hscale : Computable (fun z : T => z.1.2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp hfirst
    exact hh
  have hunpair : Computable (fun z : T => Nat.unpair z.1.2) := by
    have hh := Primrec.unpair.to_comp.comp hscale
    exact hh
  have hr : Computable (fun z : T => (Nat.unpair z.1.2).1) := by
    have hh := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hunpair
    exact hh
  have ha : Computable (fun z : T => (Nat.unpair z.1.2).2) := by
    have hh := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hunpair
    exact hh
  have hinsertion :
      Computable (fun z : T =>
        dilutionInsertWord (Nat.unpair z.1.2).1
          (Nat.unpair z.1.2).2 z.1.1.2) := by
    have hh := dilutionInsertWord_computable.comp
      ((hr.pair ha).pair hword)
    exact hh
  have hh := binaryPrefixToGridCode_computable.comp hinsertion
  exact hh.of_eq (fun _ => rfl)

/-- The dyadic stage index grows no faster than its positional
binary logarithm. Stull (2022), Theorem 9. -/
theorem dilutionStage_logarithmic (r : ℕ) :
    (dilutionStage r : ℝ) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  have hpow : 2 ^ dilutionStage r ≤ r + 1 := by
    simpa only [dilutionStage, Nat.log2_eq_log_two] using
      (Nat.pow_log_le_self 2 (Nat.add_one_ne_zero r))
  have hpowR : (2 : ℝ) ^ dilutionStage r ≤ (r : ℝ) + 2 := by
    have hh : ((2 ^ dilutionStage r : ℕ) : ℝ) ≤
        (r : ℝ) + 1 := by
      exact_mod_cast hpow
    have hpowCast :
        ((2 ^ dilutionStage r : ℕ) : ℝ) =
          (2 : ℝ) ^ dilutionStage r := by
      norm_cast
    rw [hpowCast] at hh
    linarith only [hh]
  calc
    (dilutionStage r : ℝ) =
        Real.logb 2 ((2 : ℝ) ^ dilutionStage r) := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring
    _ ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity) hpowR

/-- The numerator of a rate smaller than one needs at most
stage(r) ordinary binary digits, and that stage is no larger
than the precision r. Stull (2022), Theorem 9, metadata bound. -/
theorem dilutionNumerator_bits_length
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (r : ℕ) :
    (natBits (dilutionBlockNumerator s (dilutionStage r))).length ≤
      dilutionStage r ∧ dilutionStage r ≤ r := by
  let k := dilutionStage r
  have hnum := dilutionBlockNumerator_lt_length s k hs0 hs1
  have hlen :
      (natBits (dilutionBlockNumerator s k)).length ≤ k := by
    change (Nat.bits (dilutionBlockNumerator s k)).length ≤ k
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hnum
  have hpow : 2 ^ k ≤ r + 1 := by
    simpa only [k, dilutionStage, Nat.log2_eq_log_two] using
      (Nat.pow_log_le_self 2 (Nat.add_one_ne_zero r))
  have hklt : k < 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ]
        have hp : 0 < 2 ^ k := by positivity
        omega
  constructor
  · simpa only [k] using hlen
  · change k ≤ r
    omega

/-- Copy counts grow by at most the number of newly available
positions. Stull (2022), Theorem 9, density bound. -/
theorem dilutionCount_add_le (s : ℝ) (r c : ℕ) :
    dilutionCount s (r + c) ≤ dilutionCount s r + c := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Nat.add_succ, dilutionCount_succ]
      cases hcopy : dilutionCopyPosition s (r + c) with
      | false =>
          simp only [Bool.false_eq_true, ite_false, add_zero]
          omega
      | true =>
          simp only [ite_true]
          omega

/-- The self-delimiting encoding of a precision and a numerator
bounded by precision plus one takes at most twice the
logarithm of that precision plus a constant.
Stull (2022), Theorem 9, paired integer metadata. -/
theorem dilutionPair_logarithmic
    (r a : ℕ) (ha : a ≤ r + 1) :
    Real.logb 2 ((Nat.pair r a : ℝ) + 2) ≤
      2 * Real.logb 2 ((r : ℝ) + 3) := by
  have hpair := Nat.pair_lt_max_add_one_sq r a
  have hmax : max r a + 1 ≤ r + 2 := by omega
  have hsquare : (max r a + 1) ^ 2 ≤ (r + 2) ^ 2 :=
    Nat.pow_le_pow_left hmax 2
  have hstrict : (r + 2) ^ 2 + 1 ≤ (r + 3) ^ 2 := by
    nlinarith only [Nat.zero_le r]
  have hnat : Nat.pair r a + 2 ≤ (r + 3) ^ 2 := by
    omega
  have hcast :
      (Nat.pair r a : ℝ) + 2 ≤ ((r : ℝ) + 3) ^ 2 := by
    exact_mod_cast hnat
  calc
    Real.logb 2 ((Nat.pair r a : ℝ) + 2) ≤
        Real.logb 2 (((r : ℝ) + 3) ^ 2) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity) hcast
    _ = 2 * Real.logb 2 ((r : ℝ) + 3) := by
      rw [Real.logb_pow]
      ring

/-- Canonical diluted prefixes and their rational dyadic
grid codes have equivalent oracle-prefix information up to
a logarithmic overhead.
Stull (2022), Theorem 9; Lutz–Lutz (2018), Theorem 3. -/
theorem dilutedBits_gridCode_complexity
    (B : Set ℕ) (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℕ, 1 ≤ r →
        |(oracleComplexity B (binaryPrefix (dilutedBits s t) r) : ℝ) -
          (oracleComplexity B
            (rationalEuclideanVectorCode 1
              (realDyadicGrid (euclideanOne (dilutedReal s t)) r)) : ℝ)| ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hcomparison⟩ :=
    binaryReal_gridCode_equiv B
  refine ⟨C, hC, ?_⟩
  intro r hr
  have hh := (hcomparison (dilutedBits s t)
    (dilutedBits_canonical_of_lt_one s t hs0 hs1) r hr).2
  simpa only [dilutedReal] using hh



/-- A rational approximation to the diluted real, augmented
by one numerator of logarithmic bit length and a bounded
nearby-grid index, reconstructs the original source at the
number of copied bits. Stull (2022), Theorem 9,
lower precision-complexity estimate. -/
theorem dilutedReal_extraction_precision
    (B : Set ℕ) (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne t)
        (dyadicRadius (dilutionCount s r)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (dilutedReal s t))
        (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cRec, hcRec, hRec⟩ :=
    precisionComplexityNat_le_of_reconstruction
      B 1 1 dilutionExtractionReconstruction
        dilutionExtractionReconstruction_computable
        (nearbyAdviceBound 1)
  let C : ℝ := 3 * cRec + 3
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r
  let a : ℕ := dilutionBlockNumerator s (dilutionStage r)
  let w : BitString := natBits a
  let m : ℕ := dilutionCount s r
  let X : EuclideanSpace ℝ (Fin 1) :=
    euclideanOne (dilutedReal s t)
  let Y : EuclideanSpace ℝ (Fin 1) := euclideanOne t
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lw : ℝ := Real.logb 2 ((w.length : ℝ) + 2)
  have hReconstruct (i : ℕ)
      (hi : dist ((euclideanPresentation 1).ι i) X < dyadicRadius r) :
      ∃ e < nearbyAdviceBound 1, ∃ q : Fin 1 → ℚ,
        dilutionExtractionReconstruction
            (((natBits (euclideanCanonicalIndex 1 i), w), r), e) =
          rationalEuclideanVectorCode 1 q ∧
        dist (rationalEuclideanPoint q) Y < dyadicRadius m := by
    obtain ⟨e, he, hpref⟩ :=
      dilutionNearbyPrefix_recovery
        s t hs0 hs1 r i (by simpa only [X] using hi)
    let q : Fin 1 → ℚ := fun _ =>
      Kolmogorov.bitsValue
        (binaryPrefix (signedBinaryBit t) m)
    refine ⟨e, he, q, ?_, ?_⟩
    · have hword :
          dilutionExtractionReconstruction
              (((natBits (euclideanCanonicalIndex 1 i), w), r), e) =
            binaryPrefixToGridCode
              (binaryPrefix (signedBinaryBit t) m) := by
        change binaryPrefixToGridCode
          (dilutionExtractWord r (decodeBits w)
            (binaryGridCodeToPrefix
              (rationalConditionalNearbyCode 1
                (natBits (euclideanCanonicalIndex 1 i)) r e, r))) =
          binaryPrefixToGridCode
            (binaryPrefix (signedBinaryBit t) m)
        rw [show decodeBits w = a by
          change decodeBits (Nat.bits a) = a
          exact decodeBits_natBits a]
        rw [hpref]
        simpa only [a, m] using
          congrArg binaryPrefixToGridCode
            (dilutionExtractWord_eq_source s t r)
      simpa only [q, binaryPrefixToGridCode] using hword
    · simpa only [q, Y, m] using
        dilutionSourcePrefix_near t ht0 ht1 m
  have hRaw :
      (precisionComplexityNat (euclideanPresentation 1) B Y
        (dyadicRadius m) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B X
        (dyadicRadius r) : ℝ) +
        (w.length : ℝ) + cRec * Lw + cRec * L + cRec := by
    simpa only [Lw, L] using
      hRec X Y w r r m hReconstruct
  obtain ⟨hLen, hStageR⟩ :=
    dilutionNumerator_bits_length s hs0 hs1 r
  have hWLen : (w.length : ℝ) ≤ L := by
    have hh : (w.length : ℝ) ≤ (dilutionStage r : ℝ) := by
      exact_mod_cast (by simpa only [w, a] using hLen)
    exact hh.trans (dilutionStage_logarithmic r)
  have hLogW : Lw ≤ L := by
    dsimp only [Lw, L]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hh : (w.length : ℝ) ≤ (r : ℝ) := by
      have hn : w.length ≤ r := by
        simpa only [w, a] using hLen.trans hStageR
      exact_mod_cast hn
    linarith only [hh]
  have hL : 0 ≤ L := dilutedRate_log_nonneg r
  have hLogScaled :=
    mul_le_mul_of_nonneg_left hLogW hcRec
  have hCoeff : 1 + 2 * cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hConst : cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (precisionComplexityNat (euclideanPresentation 1) B Y
      (dyadicRadius m) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 1) B X
      (dyadicRadius r) : ℝ) + C * L + C
  linarith only [hRaw, hWLen, hLogScaled, hScaled, hConst]

/-- A computable insertion of the first copied source bits,
with a short integer rate numerator, produces a rational
approximation to the diluted real using at most the copy
count plus logarithmic coding overhead.
Stull (2022), Theorem 9, upper precision bound. -/
theorem dilutedReal_insertion_precision
    (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) ∅
        (euclideanOne (dilutedReal s t)) (dyadicRadius r) : ℝ) ≤
      (dilutionCount s r : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cRec, hcRec, hRec⟩ :=
    precisionComplexityNat_le_of_reconstruction
      ∅ 1 1 dilutionInsertionReconstruction
        dilutionInsertionReconstruction_computable 1
  let c : ℕ := dyadicGridShift 1
  let q0 : Fin 1 → ℚ := fun _ => 0
  let K0 : ℝ :=
    (oracleComplexity ∅ (rationalEuclideanVectorCode 1 q0) : ℝ)
  have hK0 : 0 ≤ K0 := by dsimp only [K0]; positivity
  let M : ℝ :=
    Real.logb 2 ((c : ℝ) + 3) +
      2 * Real.logb 2 ((c : ℝ) + 4)
  have hM : 0 ≤ M := by
    have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have h1 : 0 ≤ Real.logb 2 ((c : ℝ) + 3) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      linarith only [hc]
    have h2 : 0 ≤ Real.logb 2 ((c : ℝ) + 4) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      linarith only [hc]
    dsimp only [M]
    linarith only [h1, h2]
  let C : ℝ := K0 + (c : ℝ) + 10 + (M + 4) * cRec
  have hC : 0 ≤ C := by
    have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hMfour : 0 ≤ M + 4 := by linarith only [hM]
    have hterm : 0 ≤ (M + 4) * cRec :=
      mul_nonneg hMfour hcRec
    dsimp only [C]
    linarith only [hK0, hc, hterm]
  refine ⟨C, hC, ?_⟩
  intro r
  let R : ℕ := r + c
  let a : ℕ := dilutionBlockNumerator s (dilutionStage R)
  let m : ℕ := dilutionCount s R
  let w : BitString := binaryPrefix (signedBinaryBit t) m
  let n : ℕ := Nat.pair R a
  let X : EuclideanSpace ℝ (Fin 1) :=
    euclideanOne (dilutedReal s t)
  let P : EuclideanSpace ℝ (Fin 1) := euclideanOne 0
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lm : ℝ := Real.logb 2 ((m : ℝ) + 2)
  let Ln : ℝ := Real.logb 2 ((n : ℝ) + 2)
  have hcan :=
    dilutedBits_canonical_of_lt_one s t hs0 hs1
  have hGridCode :
      binaryPrefixToGridCode
          (binaryPrefix (dilutedBits s t) R) =
        rationalEuclideanVectorCode 1 (realDyadicGrid X R) := by
    have hh := binaryPrefixToGridCode_eq_grid
      (dilutedBits s t) hcan R
    simpa only [X, dilutedReal] using hh
  have hReconstruct (i : ℕ)
      (_hi : dist ((euclideanPresentation 1).ι i) P <
        dyadicRadius 0) :
      ∃ e < 1, ∃ q : Fin 1 → ℚ,
        dilutionInsertionReconstruction
          (((natBits (euclideanCanonicalIndex 1 i), w), n), e) =
          rationalEuclideanVectorCode 1 q ∧
        dist (rationalEuclideanPoint q) X < dyadicRadius r := by
    let q : Fin 1 → ℚ := realDyadicGrid X R
    refine ⟨0, by norm_num, q, ?_, ?_⟩
    · have hword :
          dilutionInsertionReconstruction
              (((natBits (euclideanCanonicalIndex 1 i), w), n), 0) =
            binaryPrefixToGridCode
              (binaryPrefix (dilutedBits s t) R) := by
        change binaryPrefixToGridCode
          (dilutionInsertWord (Nat.unpair n).1
            (Nat.unpair n).2 w) =
          binaryPrefixToGridCode
            (binaryPrefix (dilutedBits s t) R)
        rw [show Nat.unpair n = (R, a) by
          simp only [n, Nat.unpair_pair]]
        simpa only [w, m, a] using
          congrArg binaryPrefixToGridCode
            (dilutionInsertWord_eq_prefix s t R)
      exact hword.trans hGridCode
    · have hnear := realDyadicGrid_mem_ball X r
      simpa only [R, c, q] using (Metric.mem_ball.mp hnear)
  have hRaw :
      (precisionComplexityNat (euclideanPresentation 1) ∅ X
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) ∅ P
        (dyadicRadius 0) : ℝ) +
        (w.length : ℝ) + cRec * Lm + cRec * Ln + cRec := by
    have hh := hRec P X w n 0 r hReconstruct
    simpa only [w, binaryPrefix_length, Lm, Ln] using hh
  have hP0 : rationalEuclideanPoint q0 = P := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp [q0, P, rationalEuclideanPoint_apply, euclideanOne]
  have hPcost :
      (precisionComplexityNat (euclideanPresentation 1) ∅ P
        (dyadicRadius 0) : ℝ) ≤ K0 := by
    have hnear :
        dist (rationalEuclideanPoint q0) P <
          dyadicRadius 0 := by
      rw [hP0, dist_self]
      exact dyadicRadius_pos 0
    have hh :=
      euclideanPrecisionComplexity_le_rationalVectorCode
        ∅ 1 P 0 q0 hnear
    change
      (precisionComplexityNat (euclideanPresentation 1) ∅ P
        (dyadicRadius 0) : ℝ) ≤
        (oracleComplexity ∅ (rationalEuclideanVectorCode 1 q0) : ℝ)
    exact_mod_cast hh
  have hcountBound : m ≤ dilutionCount s r + c := by
    simpa only [R, m] using dilutionCount_add_le s r c
  have hmReal :
      (m : ℝ) ≤ (dilutionCount s r : ℝ) + (c : ℝ) := by
    exact_mod_cast hcountBound
  have hwordLength : w.length = m := binaryPrefix_length _ _
  have hwordLengthReal : (w.length : ℝ) = (m : ℝ) := by
    exact_mod_cast hwordLength
  have hNumBound : a ≤ R + 1 := by
    have hnum := dilutionBlockNumerator_lt_length
      s (dilutionStage R) hs0 hs1
    have hstage : 2 ^ dilutionStage R ≤ R + 1 := by
      simpa only [dilutionStage, Nat.log2_eq_log_two] using
        (Nat.pow_log_le_self 2 (Nat.add_one_ne_zero R))
    dsimp only [a]
    omega
  have hPair : Ln ≤ 2 * Real.logb 2 ((R : ℝ) + 3) := by
    simpa only [Ln, n] using
      dilutionPair_logarithmic R a hNumBound
  have hOffsetM :
      Real.logb 2 ((r : ℝ) + (c : ℝ) + 2) ≤
        L + Real.logb 2 ((c : ℝ) + 3) := by
    have hh := dilutedRate_log_add_le r (c + 1)
    have hleft :
        (r : ℝ) + ((c + 1 : ℕ) : ℝ) + 1 =
          (r : ℝ) + (c : ℝ) + 2 := by
      push_cast
      ring
    have hright :
        ((c + 1 : ℕ) : ℝ) + 2 = (c : ℝ) + 3 := by
      push_cast
      ring
    rw [hleft, hright] at hh
    simpa only [L] using hh
  have hOffsetN :
      Real.logb 2 ((R : ℝ) + 3) ≤
        L + Real.logb 2 ((c : ℝ) + 4) := by
    have hh := dilutedRate_log_add_le r (c + 2)
    have hleft :
        (r : ℝ) + ((c + 2 : ℕ) : ℝ) + 1 =
          (r : ℝ) + (c : ℝ) + 3 := by
      push_cast
      ring
    have hright :
        ((c + 2 : ℕ) : ℝ) + 2 = (c : ℝ) + 4 := by
      push_cast
      ring
    rw [hleft, hright] at hh
    simpa only [R, Nat.cast_add, L] using hh
  have hLogM : Lm ≤ L + Real.logb 2 ((c : ℝ) + 3) := by
    have hmono :
        Lm ≤ Real.logb 2 ((r : ℝ) + (c : ℝ) + 2) := by
      dsimp only [Lm]
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity)
      have hh : (m : ℝ) ≤ (r : ℝ) + (c : ℝ) := by
        have hn : m ≤ r + c := (dilutionCount_le s R).trans_eq
          (by simp only [R])
        exact_mod_cast hn
      linarith only [hh]
    exact hmono.trans hOffsetM
  have hLogN : Ln ≤
      2 * L + 2 * Real.logb 2 ((c : ℝ) + 4) := by
    linarith only [hPair, hOffsetN]
  have hL : 0 ≤ L := dilutedRate_log_nonneg r
  have hScaledM := mul_le_mul_of_nonneg_left hLogM hcRec
  have hScaledN := mul_le_mul_of_nonneg_left hLogN hcRec
  have hCoeff : 3 * cRec ≤ C := by
    have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hMone : 0 ≤ M + 1 := by linarith only [hM]
    have hterm : 0 ≤ (M + 1) * cRec :=
      mul_nonneg hMone hcRec
    dsimp only [C]
    nlinarith only [hK0, hc, hterm]
  have hConstant :
      K0 + (c : ℝ) + cRec * M + cRec ≤ C := by
    dsimp only [C]
    nlinarith only [hcRec]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  have hLogCost :
      cRec * Lm + cRec * Ln ≤ 3 * cRec * L + cRec * M := by
    dsimp only [M]
    nlinarith only [hScaledM, hScaledN]
  change
    (precisionComplexityNat (euclideanPresentation 1) ∅ X
      (dyadicRadius r) : ℝ) ≤
    (dilutionCount s r : ℝ) + C * L + C
  nlinarith only [hRaw, hPcost, hmReal, hwordLengthReal,
    hLogCost, hScaled, hConstant]



/-- Every oracle and every prescribed rate between zero and
one there exists a binary real whose oracle-relative precision
complexity is at least the prescribed linear rate and whose
ordinary precision complexity is at most that rate, both up
to uniform logarithmic overhead.
Stull (2022), Theorem 9, dyadic-block dilution. -/
theorem exists_diluted_real
    (B : Set ℕ) (s : ℝ)
    (hs : 0 ≤ s ∧ s ≤ 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℕ,
        s * (r : ℝ) -
          C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B
            (euclideanOne x) (dyadicRadius r) : ℝ) ∧
        (precisionComplexityNat (euclideanPresentation 1) ∅
            (euclideanOne x) (dyadicRadius r) : ℝ) ≤
          s * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  by_cases hsZero : s = 0
  · subst s
    exact exists_diluted_real_zero B
  by_cases hsOne : s = 1
  · subst s
    exact exists_diluted_real_one B
  have hsPositive : 0 < s := by
    rcases lt_or_eq_of_le hs0 with h | h
    · exact h
    · exact (hsZero h.symm).elim
  have hsStrict : s < 1 := by
    rcases lt_or_eq_of_le hs1 with h | h
    · exact h
    · exact (hsOne h).elim
  obtain ⟨y, hy0, hy1, Crandom, hrandomC, hRandom⟩ :=
    exists_relative_prefix_random B
  have hY : euclideanOne (y 0) = y := by
    apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst j
    rfl
  have hRandomSource (m : ℕ) :
      (m : ℝ) -
          Crandom * Real.logb 2 ((m : ℝ) + 2) - Crandom ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne (y 0)) (dyadicRadius m) : ℝ) := by
    simpa only [hY] using hRandom m
  obtain ⟨Ccount, hcountC, hcount⟩ :=
    dilutionCount_rate_bounds s hs0 hs1
  obtain ⟨Cextract, hextractC, hextract⟩ :=
    dilutedReal_extraction_precision
      B s (y 0) hs0 hsStrict hy0 hy1
  obtain ⟨Cinsert, hinsertionC, hinsertion⟩ :=
    dilutedReal_insertion_precision
      s (y 0) hs0 hsStrict
  obtain ⟨C, hC, hBounds⟩ :=
    dilutedReal_rate_of_precision_bounds
      B s (y 0) Ccount Crandom Cextract Cinsert
      hcountC hrandomC hextractC hinsertionC
      hcount hRandomSource hextract hinsertion
  obtain ⟨hx0, hx1⟩ := dilutedReal_mem_Icc s (y 0)
  exact ⟨dilutedReal s (y 0), hx0, hx1, C, hC, hBounds⟩


end Kolmogorov.PointToSet
