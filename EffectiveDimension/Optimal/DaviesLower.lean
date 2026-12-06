/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DaviesSelector
import EffectiveDimension.Optimal.CHNonoptimalSetHausdorff
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Products.BlockSwap
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lower bound for the Davies-type planar points

This file proves the lower half of Stull's Lemma 28 pointwise. Fix the
Lemma 18 schedule `[a_n, b_n)` for `s ∈ (0, 1)`. Let `x` be random relative
to `A`, let `y` be random relative to `A` joined with the point oracle of `x`,
and let `z` be any selected stream (`daviesSelectedStream`) built from the
digits of `y`. Then

* `z` has a canonical binary expansion (a relatively random real has a zero
  digit in every late gap `[b_n, b_n²)`, and `z` copies `y` there);
* `dim^{A ⊕ x}(z) ≥ s`, because `z` agrees with `y` off the blocks;
* `dim^A(x, z) ≥ 1 + s`, by the chain rule with `x` as the condition.

The second item is obtained from the existing Lemma 19 lower bound
`stullSplicedPoint_pointDimension_lower` by presenting `z` as a two-stage
splice whose single predecessor carries the digits of `z` itself.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
§4.1, Lemma 28.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-! ### Binary digits of a canonical stream -/

theorem bitsNum_binaryPrefix (w : ℕ → Bool) (r : ℕ) :
    Kolmogorov.bitsNum (binaryPrefix w r) = daviesPrefixNat w r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hsplit : binaryPrefix w (r + 1) = binaryPrefix w r ++ [w r] := by
      simp [binaryPrefix, List.range_succ]
    rw [hsplit, Kolmogorov.bitsNum_append_singleton, ih, daviesPrefixNat]

/-- For a canonical stream, the dyadic floor of the binary real is the
prefix integer. -/
theorem floor_binaryReal_mul_two_pow (w : ℕ → Bool)
    (hw : HasCanonicalBinaryExpansion w) (r : ℕ) :
    ⌊binaryReal w * (2 : ℝ) ^ r⌋ = (daviesPrefixNat w r : ℤ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hlow := (binaryReal_mem_daviesPrefix w r).1
  have hhigh := binaryReal_prefix_strict_upper w hw r
  have hval : ((Kolmogorov.bitsValue (binaryPrefix w r) : ℚ) : ℝ) =
      (daviesPrefixNat w r : ℝ) / (2 : ℝ) ^ r := by
    rw [Kolmogorov.bitsValue, binaryPrefix_length, bitsNum_binaryPrefix]
    push_cast
    ring
  rw [hval] at hhigh
  apply Int.floor_eq_iff.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_right hlow hpow.le
    rw [div_mul_cancel₀ _ hpow.ne'] at h
    exact_mod_cast h
  · have h := mul_lt_mul_of_pos_right hhigh hpow
    rw [add_mul, div_mul_cancel₀ _ hpow.ne', div_mul_cancel₀ _ hpow.ne'] at h
    exact_mod_cast h

/-- The canonical signed binary digits of the binary real of a canonical
stream are the stream itself. -/
theorem signedBinaryBit_binaryReal (w : ℕ → Bool)
    (hw : HasCanonicalBinaryExpansion w) (n : ℕ) :
    signedBinaryBit (binaryReal w) n = w n := by
  unfold signedBinaryBit
  rw [mul_comm ((2 : ℝ) ^ (n + 1)), mul_comm ((2 : ℝ) ^ n),
    floor_binaryReal_mul_two_pow w hw, floor_binaryReal_mul_two_pow w hw,
    daviesPrefixNat]
  cases w n <;> simp

/-! ### The Lemma 18 schedule as a Davies schedule -/

/-- The blocks `[a_n, b_n)` of Stull's Lemma 18 schedule. -/
noncomputable def stullDaviesSchedule {s : ℝ} (hs : 0 < s) (hsone : s < 1) :
    DaviesSchedule where
  lower := stullBlockStart s
  upper := stullBlockEnd s
  lower_le_upper := stullBlockStart_le_end hs hsone
  upper_le_lower_succ := fun n => (stullBlockEnd_lt_start_succ hs hsone n).le
  lt_upper := fun n => by
    have h1 := stullBlockStart_index_le hs hsone n
    have h2 := stullBlockStart_le_end hs hsone n
    omega

/-! ### Streams agreeing with a random source off the blocks -/

/-- The two-element order `false < true`, in which `true` has the single
predecessor `false`. -/
private def boolPredecessorOrder : CountablePredecessorOrder Bool where
  r := (· < ·)
  wellFounded := wellFounded_lt
  isWellOrder := inferInstance
  predecessorCode := fun a _ => if h : false < a then some ⟨false, h⟩ else none
  predecessorCode_complete := by
    rintro a ⟨b, hb⟩
    refine ⟨0, ?_⟩
    have hb' : b = false ∧ a = true := by
      revert hb
      cases a <;> cases b <;> decide
    obtain ⟨rfl, rfl⟩ := hb'
    simp

private theorem boolPredecessorOrder_repeat (n : ℕ) :
    ∃ h, stullPredecessorRepeat boolPredecessorOrder true n = some ⟨false, h⟩ := by
  obtain ⟨b, hb⟩ := stullPredecessorRepeat_some boolPredecessorOrder true
    ⟨⟨false, Bool.false_lt_true⟩⟩ n
  obtain ⟨b, hb'⟩ := b
  have : b = false := by
    cases b
    · rfl
    · exact absurd hb' (lt_irrefl true)
  subst this
  exact ⟨hb', hb⟩

/-- A canonical stream that agrees with the digits of a relatively random
source outside the Lemma 18 blocks has lower dimension at least `s`.
The block contents are arbitrary. Stull, Lemma 19 and Lemma 28. -/
theorem blockAgreeing_pointDimension_lower {s : ℝ}
    (hs : 0 < s) (hsone : s < 1) (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin 1)) (hy : IsRelativePrefixRandom A y)
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (hoff : ∀ k, (¬ ∃ n, stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) →
      w k = signedBinaryBit (y 0) k) :
    ENNReal.ofReal s ≤
      (staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne (binaryReal w))).1 := by
  let X : Bool → EuclideanSpace ℝ (Fin 1) := fun b =>
    if b then y else euclideanOne (binaryReal w)
  have hsep : ∀ i j : ℕ, i < j → stullBlockEnd s i ≤ stullBlockStart s j :=
    fun i j hij => (stullBlockEnd_lt_start_of_lt hs hsone hij).le
  have hbits : stullSplicedBits boolPredecessorOrder (stullBlockStart s)
      (stullBlockEnd s) X true = w := by
    funext k
    by_cases hk : ∃ n, stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n
    · obtain ⟨n, hn⟩ := hk
      rw [stullSplicedBits_on_block boolPredecessorOrder _ _ hsep X true n k hn]
      obtain ⟨h, hrep⟩ := boolPredecessorOrder_repeat n
      rw [hrep]
      exact signedBinaryBit_binaryReal w hw k
    · rw [stullSplicedBits_off_blocks boolPredecessorOrder _ _ X true k hk]
      exact (hoff k hk).symm
  have h := stullSplicedPoint_pointDimension_lower hs hsone boolPredecessorOrder
    X A true hy (by rw [hbits]; exact hw)
  rwa [hbits] at h

/-! ### Canonicity of the selected stream -/

/-- A position in the gap `[b_n, a_{n+1})` lies in no block. -/
theorem stull_not_mem_blocks_of_gap {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    {n k : ℕ} (h1 : stullBlockEnd s n ≤ k) (h2 : k < stullBlockStart s (n + 1)) :
    ¬ ∃ m, stullBlockStart s m ≤ k ∧ k < stullBlockEnd s m := by
  rintro ⟨m, hm1, hm2⟩
  rcases le_or_gt m n with hmn | hmn
  · have := (stullBlockEnd_strictMono hs hsone).monotone hmn
    omega
  · have := (stullBlockStart_strictMono hs hsone).monotone (show n + 1 ≤ m by omega)
    omega

/-- Any stream copying a relatively random source off the blocks is
canonical. -/
theorem blockAgreeing_canonical {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (B : Set ℕ) (y : EuclideanSpace ℝ (Fin 1)) (hy : IsRelativePrefixRandom B y)
    (w : ℕ → Bool)
    (hoff : ∀ k, (¬ ∃ n, stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) →
      w k = signedBinaryBit (y 0) k) :
    HasCanonicalBinaryExpansion w := by
  obtain ⟨N, hN⟩ := stullRelativeRandom_zero_in_square_gap B y hy
  intro M
  let n := N + M
  have hend : n + 2 ≤ stullBlockEnd s n :=
    (stullBlockStart_index_le hs hsone n).trans (stullBlockStart_le_end hs hsone n)
  obtain ⟨k, hk1, hk2, hk⟩ := hN (stullBlockEnd s n) (by omega)
  refine ⟨k, by omega, ?_⟩
  rw [hoff k (stull_not_mem_blocks_of_gap hs hsone hk1
    (by rw [stullBlockStart_succ]; exact hk2))]
  exact hk

/-- The selected stream over the Lemma 18 schedule, with donor digits from a
real. -/
noncomputable def daviesBlockStream {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (c sn : ℕ → ℝ) (X : ℕ → Bool) (y : EuclideanSpace ℝ (Fin 1)) : ℕ → Bool :=
  daviesSelectedStream (stullDaviesSchedule hs hsone) c sn X (signedBinaryBit (y 0))

theorem daviesBlockStream_off {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (c sn : ℕ → ℝ) (X : ℕ → Bool) (y : EuclideanSpace ℝ (Fin 1)) (k : ℕ)
    (hk : ¬ ∃ n, stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n) :
    daviesBlockStream hs hsone c sn X y k = signedBinaryBit (y 0) k :=
  daviesSelectedStream_outside _ c sn X _ (fun n hn => hk ⟨n, hn⟩)

theorem daviesBlockStream_canonical {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (c sn : ℕ → ℝ) (X : ℕ → Bool) (B : Set ℕ)
    (y : EuclideanSpace ℝ (Fin 1)) (hy : IsRelativePrefixRandom B y) :
    HasCanonicalBinaryExpansion (daviesBlockStream hs hsone c sn X y) :=
  blockAgreeing_canonical hs hsone B y hy _
    (daviesBlockStream_off hs hsone c sn X y)

/-- The selected stream has lower dimension at least `s` relative to any
oracle for which its donor is random. -/
theorem daviesBlockStream_dimension_lower {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (c sn : ℕ → ℝ) (X : ℕ → Bool) (B : Set ℕ)
    (y : EuclideanSpace ℝ (Fin 1)) (hy : IsRelativePrefixRandom B y) :
    ENNReal.ofReal s ≤
      (staticPointDimensions (euclideanPresentation 1) B
        (euclideanOne (binaryReal (daviesBlockStream hs hsone c sn X y)))).1 :=
  blockAgreeing_pointDimension_lower hs hsone B y hy _
    (daviesBlockStream_canonical hs hsone c sn X B y hy)
    (daviesBlockStream_off hs hsone c sn X y)

/-! ### The planar lower bound -/

/-- A relatively random real has lower dimension at least one. -/
theorem isRelativePrefixRandom_dimension_one (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) (hx : IsRelativePrefixRandom A x) :
    1 ≤ (staticPointDimensions (euclideanPresentation 1) A x).1 := by
  obtain ⟨_, _, C, hC, hlow⟩ := hx
  have hlog : Tendsto (fun r : ℕ => Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) :=
    stullCopiedBlock_logarithm_tendsto_zero
  have hinv : Tendsto (fun r : ℕ => C / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have herr : Tendsto (fun r : ℕ =>
      C * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) + C / (r : ℝ)) atTop (𝓝 0) := by
    simpa using (hlog.const_mul C).add hinv
  have h := pinnedDyadicLowerDimension_of_eventual (euclideanPresentation 1) A x 1
  rw [ENNReal.ofReal_one] at h
  apply h
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 herr).2 ε hε)
  refine ⟨N + 1, fun r hr => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hb := hN r (by omega)
  have hb' : C * Real.logb 2 ((r : ℝ) + 2) + C ≤ ε * r := by
    have : (C * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) + C / (r : ℝ)) * r =
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
      field_simp
    nlinarith
  linarith [hlow r]

/-- The lower half of Stull's Lemma 28, pointwise: if `x` is random relative
to `A` and the donor `y` is random relative to `A` joined with the point oracle
of `x`, every selected point `(x, z)` has dimension at least `1 + s` relative
to `A`. The selector's input digits `X` are arbitrary. -/
theorem daviesPlanePoint_dimension_lower {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (c sn : ℕ → ℝ) (X : ℕ → Bool) (A : Set ℕ) (x : ℝ)
    (hx : IsRelativePrefixRandom A (euclideanOne x))
    (y : EuclideanSpace ℝ (Fin 1))
    (hy : IsRelativePrefixRandom
      (oracleJoin A (euclideanPointOracle 1 (euclideanOne x))) y) :
    ENNReal.ofReal (1 + s) ≤
      (staticPointDimensions (euclideanPresentation 2) A
        (kakeyaPlanePoint x
          (binaryReal (daviesBlockStream hs hsone c sn X y)))).1 := by
  set z := euclideanOne (binaryReal (daviesBlockStream hs hsone c sn X y))
  have h1 := isRelativePrefixRandom_dimension_one A _ hx
  have h2 := daviesBlockStream_dimension_lower hs hsone c sn X _ y hy
  have h3 := euclideanPointOracle_le_conditionalDimension 1 1 one_pos one_pos A
    (euclideanOne x) z
  have h4 := euclideanProduct_pointwise_chain_lower_right 1 1 one_pos one_pos A
    z (euclideanOne x)
  have h5 := euclideanAppend_dimension_swap 1 1 A z (euclideanOne x)
  rw [ENNReal.ofReal_add zero_le_one hs.le, ENNReal.ofReal_one]
  calc 1 + ENNReal.ofReal s
      ≤ (staticPointDimensions (euclideanPresentation 1) A (euclideanOne x)).1 +
          euclideanConditionalLowerDimension 1 1 one_pos one_pos A z (euclideanOne x) :=
        add_le_add h1 (h2.trans h3)
    _ ≤ _ := h4
    _ = _ := h5

end Kolmogorov.PointToSet
