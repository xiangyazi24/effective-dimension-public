/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Euclidean.PointChainComparison
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The projection selector of Stull's Theorem 25 (repaired Observation 26)

Stull's construction for Theorem 25 replaces, on the block `[aₙ, bₙ)` of the
second coordinate, the digits of a random real by the digits of a point whose
projection in a prescribed direction has low complexity at precision `bₙ`.

This file gives a uniform version of that selector.

* `daviesSelect` chooses, inside the dyadic cell of the current prefix of the
  second coordinate, a cell at precision `b` whose points project, in a
  direction `(c, s)` with `|c| ≤ 1` and `1/2 ≤ s ≤ 1`, to within `2·2⁻ᵇ` of a
  dyadic rational with `a + 3` binary digits.
* `daviesSelectedStream` performs these choices block by block on a donor
  stream, leaving all digits outside the blocks unchanged.
* `daviesSelectedStream_projection_upper` is the repaired Observation 26:
  with one constant `C`, for every schedule, every family of directions, and
  every pair of streams, the projection at block `n` has precision-`bₙ`
  complexity at most `aₙ + C log₂(bₙ + 2) + C`.

The printed Observation 26 is stated for `θ ∈ (π/8, 3π/8)` with an `o(r)`
term whose uniformity is not stated, and is then used for `θ ∈ (π/4, 3π/4)`.
The version here needs only `|cos θ| ≤ 1` and `sin θ ≥ 1/2`, and the error
term is uniform in the direction, the points, and the schedule.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Theorem 25 and Observation 26.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-! ### Binary prefixes as natural numbers -/

/-- The first `L` digits of a binary stream read as a natural number,
most significant digit first. -/
def daviesPrefixNat (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | L + 1 => 2 * daviesPrefixNat w L + (if w L then 1 else 0)

theorem daviesPrefixNat_lt (w : ℕ → Bool) (L : ℕ) :
    daviesPrefixNat w L < 2 ^ L := by
  induction L with
  | zero => simp [daviesPrefixNat]
  | succ L ih =>
    rw [daviesPrefixNat, pow_succ]
    split <;> omega

theorem daviesPrefixNat_congr {w v : ℕ → Bool} {L : ℕ}
    (h : ∀ k, k < L → w k = v k) :
    daviesPrefixNat w L = daviesPrefixNat v L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [daviesPrefixNat, daviesPrefixNat,
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h L (Nat.lt_succ_self L)]

/-- The binary prefix sum equals the prefix integer over `2^L`. -/
theorem daviesPrefixNat_sum (w : ℕ → Bool) (L : ℕ) :
    ∑ n ∈ Finset.range L, (if w n then (1 : ℝ) else 0) / 2 ^ (n + 1) =
      (daviesPrefixNat w L : ℝ) / 2 ^ L := by
  induction L with
  | zero => simp [daviesPrefixNat]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, daviesPrefixNat]
    have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
    cases w L <;> simp <;> field_simp <;> ring

private theorem davies_binaryTerm_nonneg (w : ℕ → Bool) (n : ℕ) :
    0 ≤ (if w n then (1 : ℝ) else 0) / 2 ^ (n + 1) := by
  positivity

private theorem davies_binaryTerm_le (w : ℕ → Bool) (n : ℕ) :
    (if w n then (1 : ℝ) else 0) / 2 ^ (n + 1) ≤ ((1 : ℝ) / 2) ^ (n + 1) := by
  rw [div_pow, one_pow]
  have h : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  apply div_le_div_of_nonneg_right _ h.le
  split <;> norm_num

private theorem davies_binary_summable (w : ℕ → Bool) :
    Summable (fun n : ℕ => (if w n then (1 : ℝ) else 0) / 2 ^ (n + 1)) := by
  have hg : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  exact Summable.of_nonneg_of_le (davies_binaryTerm_nonneg w)
    (davies_binaryTerm_le w) hg

/-- A binary stream lies in the closed dyadic cell of each of its prefixes. -/
theorem binaryReal_mem_daviesPrefix (w : ℕ → Bool) (L : ℕ) :
    (daviesPrefixNat w L : ℝ) / 2 ^ L ≤ binaryReal w ∧
      binaryReal w ≤ ((daviesPrefixNat w L : ℝ) + 1) / 2 ^ L := by
  have hs := davies_binary_summable w
  have hsplit := hs.sum_add_tsum_nat_add L
  rw [daviesPrefixNat_sum] at hsplit
  have htail_nonneg :
      0 ≤ ∑' i, (if w (i + L) then (1 : ℝ) else 0) / 2 ^ (i + L + 1) :=
    tsum_nonneg fun i => davies_binaryTerm_nonneg w (i + L)
  have hgeom : Summable (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + L + 1)) := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (((1 : ℝ) / 2) ^ (L + 1))).congr fun i => ?_
    rw [← pow_add]
    ring_nf
  have htail_le :
      ∑' i, (if w (i + L) then (1 : ℝ) else 0) / 2 ^ (i + L + 1) ≤
        ∑' i : ℕ, ((1 : ℝ) / 2) ^ (i + L + 1) :=
    Summable.tsum_le_tsum (fun i => davies_binaryTerm_le w (i + L))
      (hs.comp_injective (add_left_injective L)) hgeom
  have hgeom_val : ∑' i : ℕ, ((1 : ℝ) / 2) ^ (i + L + 1) = 1 / 2 ^ L := by
    have hrw : (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + L + 1)) =
        fun i : ℕ => ((1 : ℝ) / 2) ^ (L + 1) * ((1 : ℝ) / 2) ^ i := by
      funext i
      rw [← pow_add]
      ring_nf
    rw [hrw, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    rw [div_pow, one_pow, pow_succ]
    field_simp
    norm_num
  have hval : binaryReal w =
      (daviesPrefixNat w L : ℝ) / 2 ^ L +
        ∑' i, (if w (i + L) then (1 : ℝ) else 0) / 2 ^ (i + L + 1) := by
    rw [binaryReal, ← hsplit]
  rw [hval]
  constructor
  · linarith
  · rw [add_div]
    linarith

/-! ### Fixed-width binary words -/

/-- The `L`-digit big-endian binary word of `N mod 2^L`. -/
def daviesFixedBits : ℕ → ℕ → BitString
  | 0, _ => []
  | L + 1, N => daviesFixedBits L (N / 2) ++ [decide (N % 2 = 1)]

theorem daviesFixedBits_length (L N : ℕ) :
    (daviesFixedBits L N).length = L := by
  induction L generalizing N with
  | zero => rfl
  | succ L ih => simp [daviesFixedBits, ih]

theorem bitsNum_daviesFixedBits (L N : ℕ) :
    Kolmogorov.bitsNum (daviesFixedBits L N) = N % 2 ^ L := by
  induction L generalizing N with
  | zero => simp [daviesFixedBits, Kolmogorov.bitsNum, Nat.mod_one]
  | succ L ih =>
    rw [daviesFixedBits, Kolmogorov.bitsNum_append_singleton, ih, pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]; omega

theorem bitsValue_daviesFixedBits {L N : ℕ} (hN : N < 2 ^ L) :
    Kolmogorov.bitsValue (daviesFixedBits L N) = (N : ℚ) / 2 ^ L := by
  rw [Kolmogorov.bitsValue, bitsNum_daviesFixedBits, daviesFixedBits_length,
    Nat.mod_eq_of_lt hN]

/-! ### Few-digit dyadic approximations have low complexity -/

private theorem davies_euclideanOne_dist (x y : ℝ) :
    dist (euclideanOne x) (euclideanOne y) = dist x y := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- The decoder used for few-digit dyadic rationals: a literal word `w`
is read as the rational `4·0.w − 1`. -/
private def daviesDyadicDecoder
    (v : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode 1
    (fun _ : Fin 1 => 4 * Kolmogorov.bitsValue v.1.1.2 - 1)

private theorem daviesDyadicDecoder_computable :
    Computable daviesDyadicDecoder := by
  have hlit : Computable
      (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hval : Computable
      (fun v : ((BitString × BitString) × ℕ) × ℕ =>
        4 * Kolmogorov.bitsValue v.1.1.2 - 1) :=
    Kolmogorov.computable₂_ratSub.comp
      (Kolmogorov.computable₂_ratMul.comp (Computable.const (4 : ℚ))
        (Kolmogorov.computable_bitsValue.comp hlit))
      (Computable.const (1 : ℚ))
  have hvec := computable_rational_coordinates
    (fun v : ((BitString × BitString) × ℕ) × ℕ =>
      fun _ : Fin 1 => 4 * Kolmogorov.bitsValue v.1.1.2 - 1)
    (fun _ => hval)
  exact (rationalEuclideanVectorCode_computable 1).comp hvec

/-- A real within `2⁻ʳ` of `N / 2^(a+1) - 1`, where `N < 2^(a+3)`, has
precision-`r` complexity at most `a` plus logarithmic overhead. -/
theorem davies_dyadic_precision_upper (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a r N : ℕ) (z : ℝ), N < 2 ^ (a + 3) →
      |z - ((N : ℝ) / 2 ^ (a + 1) - 1)| < dyadicRadius r →
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne z)
        (dyadicRadius r) : ℝ) ≤
        (a : ℝ) + C * Real.logb 2 ((a : ℝ) + 2) + C := by
  obtain ⟨C₁, hC₁, hRec⟩ :=
    precisionComplexityNat_le_of_reconstruction A 1 1
      daviesDyadicDecoder daviesDyadicDecoder_computable 1
  let K₀ : ℝ := (precisionComplexityNat (euclideanPresentation 1) A
    (euclideanOne 0) (dyadicRadius 0) : ℝ)
  have hK₀ : 0 ≤ K₀ := Nat.cast_nonneg _
  refine ⟨K₀ + 3 + 4 * C₁, by positivity, ?_⟩
  intro a r N z hN hz
  let w : BitString := daviesFixedBits (a + 3) N
  have hw_len : w.length = a + 3 := daviesFixedBits_length _ _
  let q : ℚ := 4 * Kolmogorov.bitsValue w - 1
  have hq : (q : ℝ) = (N : ℝ) / 2 ^ (a + 1) - 1 := by
    simp only [q, w]
    rw [bitsValue_daviesFixedBits hN]
    push_cast
    rw [pow_add, pow_add]
    field_simp
    ring
  have hbound := hRec (euclideanOne 0) (euclideanOne z) w 0 0 r (by
    intro i _
    refine ⟨0, Nat.zero_lt_one, fun _ => q, rfl, ?_⟩
    have hpt : rationalEuclideanPoint (fun _ : Fin 1 => q) = euclideanOne (q : ℝ) := rfl
    rw [hpt, davies_euclideanOne_dist, Real.dist_eq, abs_sub_comm, hq]
    exact hz)
  rw [hw_len] at hbound
  have hlog_lit : Real.logb 2 (((a + 3 : ℕ) : ℝ) + 2) ≤
      2 + Real.logb 2 ((a : ℝ) + 2) := by
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h1 : (((a + 3 : ℕ) : ℝ) + 2) ≤ 4 * ((a : ℝ) + 2) := by
      push_cast; linarith
    calc Real.logb 2 (((a + 3 : ℕ) : ℝ) + 2)
        ≤ Real.logb 2 (4 * ((a : ℝ) + 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 2 + Real.logb 2 ((a : ℝ) + 2) := by
          rw [Real.logb_mul (by norm_num) (by positivity)]
          have h4 : Real.logb 2 (4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
            simp [Real.logb_self_eq_one]
          rw [h4]
  have hlog_zero : Real.logb 2 (((0 : ℕ) : ℝ) + 2) = 1 := by
    simp [Real.logb_self_eq_one]
  have hloga : 0 ≤ Real.logb 2 ((a : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := (Nat.cast_nonneg a : (0 : ℝ) ≤ a); linarith)
  rw [hlog_zero] at hbound
  have hK₀' : (precisionComplexityNat (euclideanPresentation 1) A
      (euclideanOne 0) (dyadicRadius 0) : ℝ) = K₀ := rfl
  rw [hK₀'] at hbound
  push_cast at hbound hlog_lit
  have h1 := mul_le_mul_of_nonneg_left hlog_lit hC₁
  have h2 := mul_nonneg hK₀ hloga
  have h3 := mul_nonneg hC₁ hloga
  nlinarith

/-- The same bound at the precision `b` of a `2·2⁻ᵇ` approximation,
with the logarithm taken at the larger precision. -/
theorem davies_dyadic_precision_upper_two (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b N : ℕ) (z : ℝ), a ≤ b → 2 ≤ b →
      N < 2 ^ (a + 3) →
      |z - ((N : ℝ) / 2 ^ (a + 1) - 1)| ≤ 2 / 2 ^ b →
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne z)
        (dyadicRadius b) : ℝ) ≤
        (a : ℝ) + C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨C₁, hC₁, h₁⟩ := davies_dyadic_precision_upper A
  obtain ⟨C₂, hC₂, h₂⟩ := precisionComplexityNat_refine_const A 1 2
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro a b N z hab hb hN hz
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 2 := ⟨b - 2, by omega⟩
  have hrad : dyadicRadius r = 4 / 2 ^ (r + 2) := by
    rw [dyadicRadius, inv_pow, pow_add]
    field_simp
    norm_num
  have hz' : |z - ((N : ℝ) / 2 ^ (a + 1) - 1)| < dyadicRadius r := by
    rw [hrad]
    have hp : (0 : ℝ) < 2 ^ (r + 2) := by positivity
    calc |z - ((N : ℝ) / 2 ^ (a + 1) - 1)| ≤ 2 / 2 ^ (r + 2) := hz
      _ < 4 / 2 ^ (r + 2) := by
          apply div_lt_div_of_pos_right (by norm_num) hp
  have hA := h₁ a r N z hN hz'
  have hR := h₂ (euclideanOne z) r
  have hloga : Real.logb 2 ((a : ℝ) + 2) ≤ Real.logb 2 (((r + 2 : ℕ) : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num)
      (by have := (Nat.cast_nonneg a : (0 : ℝ) ≤ a); linarith)
    have : (a : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast hab
    linarith
  have hlogr : Real.logb 2 ((r : ℝ) + 2) ≤ Real.logb 2 (((r + 2 : ℕ) : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
    push_cast; linarith
  have hlogr0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
  nlinarith [mul_le_mul_of_nonneg_left hloga hC₁,
    mul_le_mul_of_nonneg_left hlogr hC₂]

/-! ### One selection step -/

/-- The projection of the corner `(U/2^b, M/2^a)` in direction `(c, s)`. -/
noncomputable def daviesCornerProjection (c s : ℝ) (a b U M : ℕ) : ℝ :=
  c * ((U : ℝ) / 2 ^ b) + s * ((M : ℝ) / 2 ^ a)

/-- The numerator of the `(a+1)`-digit dyadic rational just above the
corner projection. -/
noncomputable def daviesTargetInt (c s : ℝ) (a b U M : ℕ) : ℤ :=
  ⌈(2 : ℝ) ^ (a + 1) * daviesCornerProjection c s a b U M⌉

/-- The second coordinate at which the projection, from the first-coordinate
corner, equals the dyadic target. -/
noncomputable def daviesTargetSecond (c s : ℝ) (a b U M : ℕ) : ℝ :=
  ((daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1) - c * ((U : ℝ) / 2 ^ b)) / s

/-- The precision-`b` dyadic cell selected for the second coordinate. -/
noncomputable def daviesSelect (c s : ℝ) (a b U M : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ b * daviesTargetSecond c s a b U M⌋₊

/-- The natural-number code of the dyadic target: `target = T/2^(a+1) - 1`. -/
noncomputable def daviesTargetNat (c s : ℝ) (a b U M : ℕ) : ℕ :=
  (daviesTargetInt c s a b U M + 2 ^ (a + 1)).toNat

section Step

variable {c s : ℝ} {a b U M : ℕ}

private theorem daviesTargetSecond_mem (hs : 1 / 2 ≤ s) :
    (M : ℝ) / 2 ^ a ≤ daviesTargetSecond c s a b U M ∧
      daviesTargetSecond c s a b U M < (M : ℝ) / 2 ^ a + 1 / 2 ^ a := by
  have hspos : 0 < s := by linarith
  set L := daviesCornerProjection c s a b U M with hL
  have hpa : (0 : ℝ) < 2 ^ (a + 1) := by positivity
  have hceil1 : (2 : ℝ) ^ (a + 1) * L ≤ (daviesTargetInt c s a b U M : ℝ) :=
    Int.le_ceil _
  have hceil2 : (daviesTargetInt c s a b U M : ℝ) < (2 : ℝ) ^ (a + 1) * L + 1 :=
    Int.ceil_lt_add_one _
  have ht1 : L ≤ (daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1) := by
    rw [le_div_iff₀ hpa]; linarith
  have ht2 : (daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1) <
      L + 1 / 2 ^ (a + 1) := by
    rw [div_lt_iff₀ hpa, add_mul, div_mul_cancel₀ _ hpa.ne']; linarith
  have hW : daviesTargetSecond c s a b U M =
      (M : ℝ) / 2 ^ a +
        ((daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1) - L) / s := by
    simp only [daviesTargetSecond, hL, daviesCornerProjection]
    field_simp
    ring
  rw [hW]
  have hdiff_nonneg : 0 ≤ ((daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1) - L) / s :=
    div_nonneg (by linarith) hspos.le
  have hdiff_lt : ((daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1) - L) / s <
      1 / 2 ^ a := by
    rw [div_lt_iff₀ hspos]
    have hpa' : (0 : ℝ) < 2 ^ a := by positivity
    have : (1 : ℝ) / 2 ^ (a + 1) ≤ 1 / 2 ^ a * s := by
      rw [pow_succ]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hpa']
      nlinarith
    linarith
  constructor <;> linarith

/-- The selected cell lies inside the current prefix cell: its first `a`
digits are those of `M`. -/
theorem daviesSelect_div (hs : 1 / 2 ≤ s) (hab : a ≤ b) :
    daviesSelect c s a b U M / 2 ^ (b - a) = M := by
  obtain ⟨h1, h2⟩ := daviesTargetSecond_mem (c := c) (U := U) (b := b) (M := M) hs
  have hpow : (2 : ℝ) ^ b = 2 ^ a * 2 ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_cancel' hab]
  have hpa : (0 : ℝ) < 2 ^ a := by positivity
  have hpd : (0 : ℝ) < 2 ^ (b - a) := by positivity
  have hlow : ((M * 2 ^ (b - a) : ℕ) : ℝ) ≤ (2 : ℝ) ^ b * daviesTargetSecond c s a b U M := by
    push_cast
    rw [hpow]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ a * 2 ^ (b - a))
    calc (M : ℝ) * 2 ^ (b - a) = 2 ^ a * 2 ^ (b - a) * ((M : ℝ) / 2 ^ a) := by
          field_simp
      _ ≤ _ := this
  have hhigh : (2 : ℝ) ^ b * daviesTargetSecond c s a b U M < (((M + 1) * 2 ^ (b - a) : ℕ) : ℝ) := by
    push_cast
    rw [hpow]
    have := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 2 ^ a * 2 ^ (b - a))
    calc 2 ^ a * 2 ^ (b - a) * daviesTargetSecond c s a b U M
        < 2 ^ a * 2 ^ (b - a) * ((M : ℝ) / 2 ^ a + 1 / 2 ^ a) := this
      _ = ((M : ℝ) + 1) * 2 ^ (b - a) := by field_simp
  have hN1 : M * 2 ^ (b - a) ≤ daviesSelect c s a b U M := Nat.le_floor hlow
  have hN2 : daviesSelect c s a b U M < (M + 1) * 2 ^ (b - a) :=
    (Nat.floor_lt (le_trans (Nat.cast_nonneg _) hlow)).2 hhigh
  exact Nat.div_eq_of_lt_le hN1 hN2

/-- Every point of the selected cell projects close to the dyadic target. -/
theorem daviesSelect_projection_close (hc : |c| ≤ 1) (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1)
    {x z : ℝ}
    (hx1 : (U : ℝ) / 2 ^ b ≤ x) (hx2 : x ≤ ((U : ℝ) + 1) / 2 ^ b)
    (hz1 : (daviesSelect c s a b U M : ℝ) / 2 ^ b ≤ z)
    (hz2 : z ≤ ((daviesSelect c s a b U M : ℝ) + 1) / 2 ^ b) :
    |c * x + s * z - ((daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1))| ≤ 2 / 2 ^ b := by
  have hspos : 0 < s := by linarith
  obtain ⟨h1, _⟩ := daviesTargetSecond_mem (c := c) (U := U) (b := b) (M := M) hs
  set W := daviesTargetSecond c s a b U M with hWdef
  have hpb : (0 : ℝ) < 2 ^ b := by positivity
  have hWnonneg : 0 ≤ (2 : ℝ) ^ b * W :=
    mul_nonneg hpb.le (le_trans (by positivity) h1)
  have hfl1 : (daviesSelect c s a b U M : ℝ) ≤ 2 ^ b * W := Nat.floor_le hWnonneg
  have hfl2 : 2 ^ b * W < (daviesSelect c s a b U M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hW1 : (daviesSelect c s a b U M : ℝ) / 2 ^ b ≤ W := by
    rw [div_le_iff₀ hpb]; linarith
  have hW2 : W < ((daviesSelect c s a b U M : ℝ) + 1) / 2 ^ b := by
    rw [lt_div_iff₀ hpb]; linarith
  have hzW : |z - W| ≤ 1 / 2 ^ b := by
    rw [abs_le]
    constructor
    · have : ((daviesSelect c s a b U M : ℝ) + 1) / 2 ^ b =
          (daviesSelect c s a b U M : ℝ) / 2 ^ b + 1 / 2 ^ b := by ring
      linarith
    · have : ((daviesSelect c s a b U M : ℝ) + 1) / 2 ^ b =
          (daviesSelect c s a b U M : ℝ) / 2 ^ b + 1 / 2 ^ b := by ring
      linarith
  have hxU : |x - (U : ℝ) / 2 ^ b| ≤ 1 / 2 ^ b := by
    rw [abs_le]
    have : ((U : ℝ) + 1) / 2 ^ b = (U : ℝ) / 2 ^ b + 1 / 2 ^ b := by ring
    constructor <;> linarith
  have hkey : c * x + s * z - ((daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1)) =
      c * (x - (U : ℝ) / 2 ^ b) + s * (z - W) := by
    simp only [hWdef, daviesTargetSecond]
    field_simp
    ring
  rw [hkey]
  have hcx : |c * (x - (U : ℝ) / 2 ^ b)| ≤ 1 / 2 ^ b := by
    rw [abs_mul]
    calc |c| * |x - (U : ℝ) / 2 ^ b| ≤ 1 * (1 / 2 ^ b) :=
          mul_le_mul hc hxU (abs_nonneg _) zero_le_one
      _ = 1 / 2 ^ b := one_mul _
  have hsz : |s * (z - W)| ≤ 1 / 2 ^ b := by
    rw [abs_mul, abs_of_pos hspos]
    calc s * |z - W| ≤ 1 * (1 / 2 ^ b) :=
          mul_le_mul hs1 hzW (abs_nonneg _) zero_le_one
      _ = 1 / 2 ^ b := one_mul _
  calc |c * (x - (U : ℝ) / 2 ^ b) + s * (z - W)|
      ≤ |c * (x - (U : ℝ) / 2 ^ b)| + |s * (z - W)| := abs_add_le _ _
    _ ≤ 1 / 2 ^ b + 1 / 2 ^ b := add_le_add hcx hsz
    _ = 2 / 2 ^ b := by ring

/-- The dyadic target has a natural code with `a + 3` digits. -/
theorem daviesTargetNat_spec (hc : |c| ≤ 1) (hs1 : s ≤ 1) (hs0 : 0 ≤ s)
    (hU : U ≤ 2 ^ b) (hM : M ≤ 2 ^ a) :
    daviesTargetNat c s a b U M < 2 ^ (a + 3) ∧
      ((daviesTargetNat c s a b U M : ℝ) / 2 ^ (a + 1) - 1) =
        (daviesTargetInt c s a b U M : ℝ) / 2 ^ (a + 1) := by
  set T := daviesTargetInt c s a b U M with hT
  set L := daviesCornerProjection c s a b U M with hL
  have hpa : (0 : ℝ) < 2 ^ (a + 1) := by positivity
  have hUb : (U : ℝ) / 2 ^ b ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hU
  have hUb0 : 0 ≤ (U : ℝ) / 2 ^ b := by positivity
  have hMa : (M : ℝ) / 2 ^ a ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hM
  have hMa0 : 0 ≤ (M : ℝ) / 2 ^ a := by positivity
  have hcU : |c * ((U : ℝ) / 2 ^ b)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hUb0]
    calc |c| * ((U : ℝ) / 2 ^ b) ≤ 1 * 1 := mul_le_mul hc hUb hUb0 zero_le_one
      _ = 1 := one_mul 1
  have hL1 : -1 ≤ L := by
    simp only [hL, daviesCornerProjection]
    have := (abs_le.mp hcU).1
    nlinarith
  have hL2 : L ≤ 2 := by
    simp only [hL, daviesCornerProjection]
    have := (abs_le.mp hcU).2
    nlinarith
  have hT1 : (2 : ℝ) ^ (a + 1) * L ≤ (T : ℝ) := Int.le_ceil _
  have hT2 : (T : ℝ) < (2 : ℝ) ^ (a + 1) * L + 1 := Int.ceil_lt_add_one _
  have hlowR : -(2 : ℝ) ^ (a + 1) ≤ (T : ℝ) := by nlinarith
  have hhighR : (T : ℝ) < 2 ^ (a + 2) + 1 := by
    rw [pow_succ 2 (a + 1)]; nlinarith
  have hlowZ : -(2 : ℤ) ^ (a + 1) ≤ T := by exact_mod_cast hlowR
  have hhighZ : T ≤ (2 : ℤ) ^ (a + 2) := by
    have : (T : ℝ) < ((2 ^ (a + 2) + 1 : ℤ) : ℝ) := by push_cast; exact hhighR
    have := (Int.cast_lt (R := ℝ)).mp this
    omega
  have hnonneg : 0 ≤ T + 2 ^ (a + 1) := by linarith
  have hcast : ((daviesTargetNat c s a b U M : ℕ) : ℤ) = T + 2 ^ (a + 1) := by
    simp only [daviesTargetNat, ← hT]
    exact Int.toNat_of_nonneg hnonneg
  constructor
  · have h1 : T + 2 ^ (a + 1) < (2 : ℤ) ^ (a + 3) := by
      have e1 : (2 : ℤ) ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
      have e2 : (2 : ℤ) ^ (a + 3) = 4 * 2 ^ (a + 1) := by ring
      have hp : (0 : ℤ) < 2 ^ (a + 1) := by positivity
      rw [e2]; rw [e1] at hhighZ; linarith
    have : ((daviesTargetNat c s a b U M : ℕ) : ℤ) < ((2 ^ (a + 3) : ℕ) : ℤ) := by
      rw [hcast]; push_cast; exact h1
    exact_mod_cast this
  · have hR : ((daviesTargetNat c s a b U M : ℕ) : ℝ) = (T : ℝ) + 2 ^ (a + 1) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hcast
      push_cast at this
      exact this
    rw [hR]
    field_simp
    ring

end Step

/-! ### Block schedules and the selected stream -/

/-- A block schedule: the `n`-th block is `[lower n, upper n)`, blocks are
ordered, and `n < upper n`. -/
structure DaviesSchedule where
  lower : ℕ → ℕ
  upper : ℕ → ℕ
  lower_le_upper : ∀ n, lower n ≤ upper n
  upper_le_lower_succ : ∀ n, upper n ≤ lower (n + 1)
  lt_upper : ∀ n, n < upper n

namespace DaviesSchedule

variable (sch : DaviesSchedule)

theorem lower_mono : Monotone sch.lower :=
  monotone_nat_of_le_succ fun n =>
    (sch.lower_le_upper n).trans (sch.upper_le_lower_succ n)

theorem upper_le_lower_of_lt {m n : ℕ} (h : m < n) : sch.upper m ≤ sch.lower n :=
  (sch.upper_le_lower_succ m).trans (sch.lower_mono (Nat.succ_le_of_lt h))

end DaviesSchedule

/-- The stream after the first `n` selections, from a donor stream `y`.
The selection at block `n` is `sel n M`, where `M` is the prefix integer
of the current stream at `lower n`. -/
def daviesStage (sch : DaviesSchedule) (sel : ℕ → ℕ → ℕ) (y : ℕ → Bool) :
    ℕ → ℕ → Bool
  | 0 => y
  | n + 1 => fun k =>
      if sch.lower n ≤ k ∧ k < sch.upper n then
        Nat.testBit (sel n (daviesPrefixNat (daviesStage sch sel y n) (sch.lower n)))
          (sch.upper n - 1 - k)
      else daviesStage sch sel y n k

theorem daviesStage_succ_apply (sch : DaviesSchedule) (sel : ℕ → ℕ → ℕ)
    (y : ℕ → Bool) (n k : ℕ) :
    daviesStage sch sel y (n + 1) k =
      if sch.lower n ≤ k ∧ k < sch.upper n then
        Nat.testBit (sel n (daviesPrefixNat (daviesStage sch sel y n) (sch.lower n)))
          (sch.upper n - 1 - k)
      else daviesStage sch sel y n k := rfl

/-- The stream after all selections. -/
def daviesStream (sch : DaviesSchedule) (sel : ℕ → ℕ → ℕ) (y : ℕ → Bool) :
    ℕ → Bool :=
  fun k => daviesStage sch sel y (k + 1) k

section Stream

variable (sch : DaviesSchedule) (sel : ℕ → ℕ → ℕ) (y : ℕ → Bool)

theorem daviesStage_stable {m k : ℕ} (hk : k < sch.upper m) :
    ∀ j, m + 1 ≤ j → daviesStage sch sel y j k = daviesStage sch sel y (m + 1) k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hlow : sch.upper m ≤ sch.lower j :=
      sch.upper_le_lower_of_lt (by omega)
    rw [daviesStage_succ_apply, ite_eq_right (by omega), ih]

theorem daviesStream_eq_stage {n k : ℕ} (hk : k < sch.upper n) :
    daviesStream sch sel y k = daviesStage sch sel y (n + 1) k := by
  have h1 := daviesStage_stable sch sel y (sch.lt_upper k) (max (k + 1) (n + 1))
    (le_max_left _ _)
  have h2 := daviesStage_stable sch sel y hk (max (k + 1) (n + 1)) (le_max_right _ _)
  simp only [daviesStream]
  rw [← h1, h2]

theorem daviesStage_outside {k : ℕ} (hk : ∀ n, ¬ (sch.lower n ≤ k ∧ k < sch.upper n)) :
    ∀ j, daviesStage sch sel y j k = y k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [daviesStage_succ_apply, ite_eq_right (hk j), ih]

/-- Outside the blocks, the selected stream copies the donor. -/
theorem daviesStream_outside {k : ℕ} (hk : ∀ n, ¬ (sch.lower n ≤ k ∧ k < sch.upper n)) :
    daviesStream sch sel y k = y k :=
  daviesStage_outside sch sel y hk (k + 1)

private theorem nat_div_two_pow_succ (N j : ℕ) :
    N / 2 ^ j = 2 * (N / 2 ^ (j + 1)) + (if Nat.testBit N j then 1 else 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
  have := Nat.div_add_mod (N / 2 ^ j) 2
  rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ j) with h | h <;>
    simp [h] <;> omega

/-- The prefix of the stage stream at `upper n` is the selected integer. -/
theorem daviesStage_prefix_upper (n : ℕ)
    (hsel : sel n (daviesPrefixNat (daviesStage sch sel y n) (sch.lower n)) /
      2 ^ (sch.upper n - sch.lower n) =
        daviesPrefixNat (daviesStage sch sel y n) (sch.lower n)) :
    daviesPrefixNat (daviesStage sch sel y (n + 1)) (sch.upper n) =
      sel n (daviesPrefixNat (daviesStage sch sel y n) (sch.lower n)) := by
  set M := daviesPrefixNat (daviesStage sch sel y n) (sch.lower n) with hM
  set N := sel n M with hN
  have hbase : daviesPrefixNat (daviesStage sch sel y (n + 1)) (sch.lower n) = M := by
    rw [hM]
    apply daviesPrefixNat_congr
    intro k hk
    rw [daviesStage_succ_apply, ite_eq_right (by omega)]
  have hstep : ∀ d, d ≤ sch.upper n - sch.lower n →
      daviesPrefixNat (daviesStage sch sel y (n + 1)) (sch.lower n + d) =
        N / 2 ^ (sch.upper n - sch.lower n - d) := by
    intro d hd
    induction d with
    | zero => simp only [Nat.add_zero, Nat.sub_zero]; rw [hbase, hN, hsel]
    | succ d ih =>
      have hlu := sch.lower_le_upper n
      rw [← Nat.add_assoc, daviesPrefixNat, ih (by omega)]
      have hbit : daviesStage sch sel y (n + 1) (sch.lower n + d) =
          Nat.testBit N (sch.upper n - 1 - (sch.lower n + d)) := by
        rw [daviesStage_succ_apply, ite_eq_left (by omega)]
      rw [hbit]
      have hj : sch.upper n - sch.lower n - d =
          (sch.upper n - 1 - (sch.lower n + d)) + 1 := by omega
      have hj' : sch.upper n - sch.lower n - (d + 1) =
          sch.upper n - 1 - (sch.lower n + d) := by omega
      rw [hj, hj', nat_div_two_pow_succ N (sch.upper n - 1 - (sch.lower n + d))]
  have h := hstep (sch.upper n - sch.lower n) le_rfl
  rw [Nat.add_sub_cancel' (sch.lower_le_upper n), Nat.sub_self, pow_zero,
    Nat.div_one] at h
  exact h

/-- The prefix of the final stream at `lower n` is the prefix of the
`n`-th stage. -/
theorem daviesStream_prefix_lower (n : ℕ) :
    daviesPrefixNat (daviesStream sch sel y) (sch.lower n) =
      daviesPrefixNat (daviesStage sch sel y n) (sch.lower n) := by
  cases n with
  | zero =>
    apply daviesPrefixNat_congr
    intro k hk
    exact daviesStage_outside sch sel y (fun m hm => by
      have := sch.lower_mono (Nat.zero_le m); omega) (k + 1)
  | succ n =>
    apply daviesPrefixNat_congr
    intro k hk
    by_cases hk' : k < sch.upper n
    · exact daviesStream_eq_stage sch sel y hk'
    · have hout : ∀ m, ¬ (sch.lower m ≤ k ∧ k < sch.upper m) := by
        intro m ⟨h1, h2⟩
        rcases Nat.lt_or_ge m (n + 1) with hm | hm
        · have hum : sch.upper m ≤ sch.upper n := by
            rcases Nat.lt_or_ge m n with hmn | hmn
            · exact (sch.upper_le_lower_of_lt hmn).trans (sch.lower_le_upper n)
            · have : m = n := by omega
              rw [this]
          omega
        · have := sch.lower_mono hm
          omega
      rw [daviesStream_outside sch sel y hout, daviesStage_outside sch sel y hout]

end Stream

/-! ### The selected stream and the repaired Observation 26 -/

/-- The selection rule at block `n` for directions `(c n, s n)` and first
coordinate stream `X`. -/
noncomputable def daviesSelector (sch : DaviesSchedule) (c s : ℕ → ℝ)
    (X : ℕ → Bool) : ℕ → ℕ → ℕ :=
  fun n M => daviesSelect (c n) (s n) (sch.lower n) (sch.upper n)
    (daviesPrefixNat X (sch.upper n)) M

/-- The second-coordinate stream: the donor `y` with the block digits
replaced by the selections for the directions `(c n, s n)`. -/
noncomputable def daviesSelectedStream (sch : DaviesSchedule) (c s : ℕ → ℝ)
    (X y : ℕ → Bool) : ℕ → Bool :=
  daviesStream sch (daviesSelector sch c s X) y

theorem daviesSelectedStream_outside (sch : DaviesSchedule) (c s : ℕ → ℝ)
    (X y : ℕ → Bool) {k : ℕ}
    (hk : ∀ n, ¬ (sch.lower n ≤ k ∧ k < sch.upper n)) :
    daviesSelectedStream sch c s X y k = y k :=
  daviesStream_outside sch _ y hk

/-- At the end of block `n`, the selected stream has the selected prefix. -/
theorem daviesSelectedStream_prefix_upper (sch : DaviesSchedule) (c s : ℕ → ℝ)
    (hs : ∀ n, 1 / 2 ≤ s n) (X y : ℕ → Bool) (n : ℕ) :
    daviesPrefixNat (daviesSelectedStream sch c s X y) (sch.upper n) =
      daviesSelect (c n) (s n) (sch.lower n) (sch.upper n)
        (daviesPrefixNat X (sch.upper n))
        (daviesPrefixNat (daviesSelectedStream sch c s X y) (sch.lower n)) := by
  set sel := daviesSelector sch c s X
  have hcongr : daviesPrefixNat (daviesSelectedStream sch c s X y) (sch.upper n) =
      daviesPrefixNat (daviesStage sch sel y (n + 1)) (sch.upper n) :=
    daviesPrefixNat_congr fun k hk => daviesStream_eq_stage sch sel y hk
  have hlow : daviesPrefixNat (daviesSelectedStream sch c s X y) (sch.lower n) =
      daviesPrefixNat (daviesStage sch sel y n) (sch.lower n) :=
    daviesStream_prefix_lower sch sel y n
  rw [hcongr, hlow]
  exact daviesStage_prefix_upper sch sel y n
    (daviesSelect_div (hs n) (sch.lower_le_upper n))

/-- **Repaired Observation 26.** With one constant `C`, for every schedule,
every family of directions `(c n, s n)` with `|c n| ≤ 1` and
`1/2 ≤ s n ≤ 1`, every first-coordinate stream `X` and every donor `y`,
the projection of `(binaryReal X, binaryReal Z)` in the direction used at
block `n` has precision-`bₙ` complexity at most `aₙ + C log₂(bₙ+2) + C`,
where `Z` is the selected stream. -/
theorem daviesSelectedStream_projection_upper (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sch : DaviesSchedule) (c s : ℕ → ℝ),
      (∀ n, |c n| ≤ 1) → (∀ n, 1 / 2 ≤ s n) → (∀ n, s n ≤ 1) →
      ∀ (X y : ℕ → Bool) (n : ℕ), 2 ≤ sch.upper n →
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (c n * binaryReal X +
          s n * binaryReal (daviesSelectedStream sch c s X y)))
        (dyadicRadius (sch.upper n)) : ℝ) ≤
        (sch.lower n : ℝ) + C * Real.logb 2 ((sch.upper n : ℝ) + 2) + C := by
  obtain ⟨C, hC, hbound⟩ := davies_dyadic_precision_upper_two A
  refine ⟨C, hC, ?_⟩
  intro sch c s hc hs hs1 X y n hb
  set Z := daviesSelectedStream sch c s X y
  set a := sch.lower n
  set b := sch.upper n
  set U := daviesPrefixNat X b
  set M := daviesPrefixNat Z a
  have hN : daviesPrefixNat Z b = daviesSelect (c n) (s n) a b U M :=
    daviesSelectedStream_prefix_upper sch c s hs X y n
  obtain ⟨hx1, hx2⟩ := binaryReal_mem_daviesPrefix X b
  obtain ⟨hz1, hz2⟩ := binaryReal_mem_daviesPrefix Z b
  rw [hN] at hz1 hz2
  have hclose := daviesSelect_projection_close (hc n) (hs n) (hs1 n) hx1 hx2 hz1 hz2
  have hU : U ≤ 2 ^ b := (daviesPrefixNat_lt X b).le
  have hM : M ≤ 2 ^ a := (daviesPrefixNat_lt Z a).le
  obtain ⟨hNt, hNt_eq⟩ := daviesTargetNat_spec (c := c n) (s := s n) (a := a) (b := b)
    (hc n) (hs1 n) (by linarith [hs n]) hU hM
  rw [← hNt_eq] at hclose
  exact hbound a b _ _ (sch.lower_le_upper n) hb hNt hclose

end Kolmogorov.PointToSet
