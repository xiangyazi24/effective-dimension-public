/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.MonotoneComplexity.Omega.OmegaPrefixCore
import KolmogorovMathlib.MonotoneComplexity.Omega.OmegaBitsFromApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Binary prefixes and signed dyadic Euclidean grids

Binary words are stored with the first fractional bit first, in
contrast to the little-endian Nat.bits encoding. Fixed-length binary
decoding identifies rational dyadic grid centers with finite prefixes.
The resulting computable maps give uniform oracle-prefix-complexity
comparisons, also when the condition is a grid code at an independent
precision.

References: D. M. Stull, "The Dimension Spectrum Conjecture for
Planar Lines" (2022), Lemma 3 and Corollaries 4–5;
N. Lutz and D. M. Stull, "Bounding the Dimension of Points on a
Line" (2020), Appendix A.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- The bit of the fractional part of a signed real number obtained
by comparing successive signed dyadic integer floors.
Stull (2022), Section 3, binary representation. -/
noncomputable def signedBinaryBit (t : ℝ) (n : ℕ) : Bool :=
  decide (⌊(2 : ℝ) ^ (n + 1) * t⌋ -
    2 * ⌊(2 : ℝ) ^ n * t⌋ = (1 : ℤ))

/-- The value of a sequence of bits interpreted as a binary
fraction. Stull (2022), Section 3. -/
noncomputable def binaryReal (w : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, (if w n then (1 : ℝ) else 0) / 2 ^ (n + 1)

/-- A binary expansion is canonical if its digits are not
eventually all one. Dyadic rationals then use the expansion
ending in zeros. Stull (2022), Section 3. -/
def HasCanonicalBinaryExpansion (w : ℕ → Bool) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ w n = false

/-- The finite, most-significant-first binary prefix.
Stull (2022), Lemma 3. -/
def binaryPrefix (w : ℕ → Bool) (r : ℕ) : BitString :=
  (List.range r).map w

/-- The signed dyadic integer remainder on refining the precision
from n to n+1 is either zero or one, even for negative reals.
Stull (2022), Section 3, signed binary digits. -/
theorem signedBinary_floor_remainder (t : ℝ) (n : ℕ) :
    ⌊(2 : ℝ) ^ (n + 1) * t⌋ -
      2 * ⌊(2 : ℝ) ^ n * t⌋ = (0 : ℤ) ∨
    ⌊(2 : ℝ) ^ (n + 1) * t⌋ -
      2 * ⌊(2 : ℝ) ^ n * t⌋ = (1 : ℤ) := by
  obtain ⟨d, hd₀, hd₂, hfloor⟩ :=
    realDyadicFloor_precision_refinement t n 1
  have htwo : (2 : ℤ) ^ (1 : ℕ) = 2 := by norm_num
  rw [htwo] at hd₂ hfloor
  have hd : d = 0 ∨ d = 1 := by omega
  have hdiff :
      ⌊(2 : ℝ) ^ (n + 1) * t⌋ -
          2 * ⌊(2 : ℝ) ^ n * t⌋ = d := by
    calc
      ⌊(2 : ℝ) ^ (n + 1) * t⌋ -
          2 * ⌊(2 : ℝ) ^ n * t⌋ =
          ⌊t * (2 : ℝ) ^ (n + 1)⌋ -
            2 * ⌊t * (2 : ℝ) ^ n⌋ := by
          rw [mul_comm ((2 : ℝ) ^ (n + 1)) t,
            mul_comm ((2 : ℝ) ^ n) t]
      _ = (⌊t * (2 : ℝ) ^ n⌋ * 2 + d) -
          2 * ⌊t * (2 : ℝ) ^ n⌋ := by
          rw [hfloor]
      _ = d := by ring
  rcases hd with hz | ho
  · exact Or.inl (hdiff.trans hz)
  · exact Or.inr (hdiff.trans ho)

/-- Signed dyadic digits reconstruct the successive integer floors;
the digit is always in {0,1}, independently of the sign of t.
Stull (2022), Lemma 3, signed expansion. -/
theorem signedBinaryBit_floor_identity (t : ℝ) (n : ℕ) :
    ⌊(2 : ℝ) ^ (n + 1) * t⌋ =
      2 * ⌊(2 : ℝ) ^ n * t⌋ +
        (if signedBinaryBit t n then (1 : ℤ) else 0) := by
  have hcases := signedBinary_floor_remainder t n
  by_cases hone :
      ⌊(2 : ℝ) ^ (n + 1) * t⌋ -
        2 * ⌊(2 : ℝ) ^ n * t⌋ = (1 : ℤ)
  · have hb : signedBinaryBit t n = true := by
      simpa only [signedBinaryBit, decide_eq_true_eq] using hone
    simp only [hb, ite_true]
    linarith only [hone]
  · have hzero :
        ⌊(2 : ℝ) ^ (n + 1) * t⌋ -
          2 * ⌊(2 : ℝ) ^ n * t⌋ = (0 : ℤ) :=
      hcases.resolve_right hone
    have hb : signedBinaryBit t n = false := by
      simp [signedBinaryBit, hone]
    simp only [hb, Bool.false_eq_true, ite_false]
    linarith only [hzero]

/-- The list prefix has exactly r digits.
Stull (2022), Lemma 3. -/
theorem binaryPrefix_length (w : ℕ → Bool) (r : ℕ) :
    (binaryPrefix w r).length = r := by
  simp [binaryPrefix]

/-- The range-based prefix agrees with the canonical
most-significant-first Cantor prefix, not with Nat.bits.
Stull (2022), Lemma 3. -/
theorem binaryPrefix_eq_cantorPrefix (w : ℕ → Bool) (r : ℕ) :
    binaryPrefix w r = cantorPrefix w r := by
  apply List.ext_getElem
  · simp [binaryPrefix, cantorPrefix]
  · intro i hi hj
    simp [binaryPrefix, cantorPrefix]

/-- The binary-series real agrees with the value of the
Cantor sequence from the effective-randomness library.
Stull (2022), Section 3. -/
theorem binaryReal_eq_cantorReal (w : ℕ → Bool) :
    binaryReal w = Kolmogorov.cantorReal w := by
  unfold binaryReal Kolmogorov.cantorReal
  apply tsum_congr
  intro n
  cases h : w n <;> simp

private theorem binaryReal_prefix_value (w : ℕ → Bool) (r : ℕ) :
    ((Kolmogorov.bitsValue (binaryPrefix w r) : ℚ) : ℝ) =
      ∑ n ∈ Finset.range r,
        (if w n then (1 : ℝ) / 2 ^ (n + 1) else 0) := by
  rw [binaryPrefix_eq_cantorPrefix,
    Kolmogorov.bitsValue_cantorPrefix]
  push_cast
  exact Finset.sum_congr rfl (fun n _ => by
    cases h : w n <;> simp)

/-- The canonical binary fraction lies strictly inside the
half-open dyadic cell of every finite prefix. A zero beyond
the prefix makes the geometric tail strictly smaller than
its maximal possible sum.
Stull (2022), Lemma 3, uniqueness of binary prefixes. -/
theorem binaryReal_prefix_strict_upper
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (r : ℕ) :
    binaryReal w <
      ((Kolmogorov.bitsValue (binaryPrefix w r) : ℚ) : ℝ) +
        (1 : ℝ) / 2 ^ r := by
  let f : ℕ → ℝ := fun i =>
    if w (i + r) then (1 : ℝ) / 2 ^ (i + r + 1) else 0
  let g : ℕ → ℝ := fun i =>
    ((1 : ℝ) / 2) ^ (i + r + 1)
  have hgeom : Summable (fun i : ℕ => ((1 : ℝ) / 2) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hfactor (i : ℕ) :
      g i = ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ (r + 1) := by
    dsimp [g]
    rw [show i + r + 1 = i + (r + 1) by omega, pow_add]
  have hg : Summable g := by
    have h := hgeom.mul_right (((1 : ℝ) / 2) ^ (r + 1))
    exact h.congr (fun i => (hfactor i).symm)
  have hzero : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f]
    split_ifs <;> positivity
  have hdom : ∀ i, f i ≤ g i := by
    intro i
    have hpow :
        g i = (1 : ℝ) / 2 ^ (i + r + 1) := by
      dsimp [g]
      simp only [div_pow, one_pow]
    rw [hpow]
    by_cases hb : w (i + r) = true
    · simp only [f, hb, ite_true, le_refl]
    · simp only [f, hb]
      positivity
  obtain ⟨k, hk, hbit⟩ := hw r
  have hkr : k - r + r = k := Nat.sub_add_cancel hk
  have hfzero : f (k - r) = 0 := by
    simp [f, hkr, hbit]
  have hgpos : 0 < g (k - r) := by
    dsimp [g]
    positivity
  have htail :
      (∑' i : ℕ, f i) < ∑' i : ℕ, g i := by
    apply Summable.tsum_lt_tsum_of_nonneg (i := k - r)
      hzero hdom
    · simpa only [hfzero, zero_lt_iff] using hgpos
    · exact hg
  have hgeom_sum :
      (∑' i : ℕ, g i) = (1 : ℝ) / 2 ^ r := by
    calc
      (∑' i : ℕ, g i) =
          (∑' i : ℕ, ((1 : ℝ) / 2) ^ i) *
            ((1 : ℝ) / 2) ^ (r + 1) := by
              simpa only [hfactor] using
                hgeom.tsum_mul_right (((1 : ℝ) / 2) ^ (r + 1))
      _ = 2 * ((1 : ℝ) / 2) ^ (r + 1) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      _ = (1 : ℝ) / 2 ^ r := by
        rw [pow_succ, div_pow, one_pow]
        field_simp
  have hsplit :
      binaryReal w =
        ((Kolmogorov.bitsValue (binaryPrefix w r) : ℚ) : ℝ) +
          ∑' i : ℕ, f i := by
    calc
      binaryReal w = ∑' i : ℕ,
          (if w i then (1 : ℝ) / 2 ^ (i + 1) else 0) := by
            rw [binaryReal_eq_cantorReal]
            rfl
      _ = (∑ i ∈ Finset.range r,
            (if w i then (1 : ℝ) / 2 ^ (i + 1) else 0)) +
          ∑' i : ℕ, f i := by
            simpa only [f] using
              ((Kolmogorov.summable_cantorTerm w).sum_add_tsum_nat_add r).symm
      _ = _ := by rw [← binaryReal_prefix_value]
  linarith only [htail, hgeom_sum, hsplit]

/-- The binary prefix gives the exact signed rational dyadic
floor for a canonical expansion, including dyadic rationals
represented with trailing zeros.
Stull (2022), Lemma 3 and Corollary 4. -/
theorem binaryReal_realDyadicFloor
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (r : ℕ) :
    realDyadicFloor (binaryReal w) r =
      Kolmogorov.bitsValue (binaryPrefix w r) := by
  let q : ℚ := Kolmogorov.bitsValue (binaryPrefix w r)
  have hq :
      (q : ℝ) = (Kolmogorov.bitsNum (binaryPrefix w r) : ℝ) /
        (2 : ℝ) ^ r := by
    dsimp [q, Kolmogorov.bitsValue]
    rw [binaryPrefix_length]
    push_cast
    ring
  have hlow : (q : ℝ) ≤ binaryReal w := by
    change ((Kolmogorov.bitsValue (binaryPrefix w r) : ℚ) : ℝ) ≤
      binaryReal w
    rw [binaryReal_eq_cantorReal, binaryPrefix_eq_cantorPrefix]
    exact Kolmogorov.bitsValue_cantorPrefix_le w r
  have hhigh : binaryReal w < (q : ℝ) + (1 : ℝ) / 2 ^ r :=
    binaryReal_prefix_strict_upper w hw r
  have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hpowne : (2 : ℝ) ^ r ≠ 0 := ne_of_gt hpow
  have hscale :
      (q : ℝ) * (2 : ℝ) ^ r =
        (Kolmogorov.bitsNum (binaryPrefix w r) : ℝ) := by
    rw [hq]
    field_simp
  have hfloor :
      ⌊binaryReal w * (2 : ℝ) ^ r⌋ =
        (Kolmogorov.bitsNum (binaryPrefix w r) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · have hm := mul_le_mul_of_nonneg_right hlow hpow.le
      rw [hscale] at hm
      exact_mod_cast hm
    · have hm := mul_lt_mul_of_pos_right hhigh hpow
      have hunit : ((1 : ℝ) / 2 ^ r) * (2 : ℝ) ^ r = 1 := by
        field_simp
      rw [add_mul, hscale, hunit] at hm
      exact_mod_cast hm
  have hqRat :
      Kolmogorov.bitsValue (binaryPrefix w r) =
        (Kolmogorov.bitsNum (binaryPrefix w r) : ℚ) /
          (2 : ℚ) ^ r := by
    rw [Kolmogorov.bitsValue, binaryPrefix_length]
  unfold realDyadicFloor
  rw [hfloor, hqRat]
  simp only [Int.cast_natCast]

/-- The first r binary digits give exactly the signed dyadic floor
of the binary real as a finite rational sum.
Stull (2022), Lemma 3. -/
theorem binaryReal_realDyadicFloor_sum
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (r : ℕ) :
    realDyadicFloor (binaryReal w) r =
      ∑ n ∈ Finset.range r,
        (if w n then (1 : ℚ) else 0) / (2 : ℚ) ^ (n + 1) := by
  rw [binaryReal_realDyadicFloor w hw r]
  rw [binaryPrefix_eq_cantorPrefix,
    Kolmogorov.bitsValue_cantorPrefix]
  exact Finset.sum_congr rfl (fun n _ => by
    cases h : w n <;> simp)

/-- The first-coordinate grid code of a finite binary word
is computed from its exact rational binary value.
Stull (2022), Corollary 4. -/
def binaryPrefixToGridCode (w : BitString) : BitString :=
  rationalEuclideanVectorCode 1
    (fun _ : Fin 1 => Kolmogorov.bitsValue w)

/-- Turning a finite binary word into its one-dimensional
rational grid code is computable.
Stull (2022), Corollary 4. -/
theorem binaryPrefixToGridCode_computable :
    Computable binaryPrefixToGridCode := by
  have hvector :
      Computable (fun w : BitString =>
        fun _ : Fin 1 => Kolmogorov.bitsValue w) := by
    apply computable_rational_coordinates
    intro j
    exact Kolmogorov.computable_bitsValue
  have h := (rationalEuclideanVectorCode_computable 1).comp hvector
  exact h

/-- The fixed-width most-significant-first digits of a
nonnegative dyadic rational are computed from a rational
vector code and the precision.
Stull (2022), Corollary 5. -/
def binaryGridCodeToPrefix (z : BitString × ℕ) : BitString :=
  Kolmogorov.natToBits z.2
    (Kolmogorov.ratDyadicFloor
      (rationalEuclideanVectorDecode 1 z.1 0) z.2)

/-- Dyadic rational grid codes can be decoded to fixed-width
binary prefixes computably, including initial zeros.
Stull (2022), Corollary 5. -/
theorem binaryGridCodeToPrefix_computable :
    Computable binaryGridCodeToPrefix := by
  have hf : Computable (@Prod.fst BitString ℕ) :=
    Computable.fst
  have hs : Computable (@Prod.snd BitString ℕ) :=
    Computable.snd
  have hdecode :
      Computable (fun z : BitString × ℕ =>
        rationalEuclideanVectorDecode 1 z.1) := by
    have h := (rationalEuclideanVectorDecode_computable 1).comp hf
    exact h
  have hcoord :
      Computable (fun z : BitString × ℕ =>
        rationalEuclideanVectorDecode 1 z.1 0) := by
    have h := Computable.fin_app.comp hdecode
      (Computable.const (0 : Fin 1))
    exact h
  have hfloor :
      Computable (fun z : BitString × ℕ =>
        Kolmogorov.ratDyadicFloor
          (rationalEuclideanVectorDecode 1 z.1 0) z.2) := by
    have h := Kolmogorov.computable_ratDyadicFloor.comp hcoord hs
    exact h
  have h := Kolmogorov.computable₂_bitDecoder.comp hs hcoord
  exact h

/-- Coding the canonical binary prefix and then decoding its
dyadic rational value reproduces the same finite bit string.
Stull (2022), Corollary 5. -/
theorem binaryGridCodeToPrefix_value (w : BitString) :
    binaryGridCodeToPrefix (binaryPrefixToGridCode w, w.length) = w := by
  have hscale :
      Kolmogorov.bitsValue w * ((2 ^ w.length : ℕ) : ℚ) =
        (Kolmogorov.bitsNum w : ℚ) := by
    dsimp [Kolmogorov.bitsValue]
    push_cast
    field_simp
  have hfloor :
      Kolmogorov.ratDyadicFloor (Kolmogorov.bitsValue w) w.length =
        Kolmogorov.bitsNum w := by
    rw [Kolmogorov.ratDyadicFloor_eq_floor]
    rw [hscale]
    simp
  simp only [binaryGridCodeToPrefix, binaryPrefixToGridCode,
    rationalEuclideanVectorDecode_code]
  rw [hfloor, Kolmogorov.bitsNum_eq_devBitsToNat]
  exact Kolmogorov.natToBits_bitsToNat w

/-- The rational-vector grid code at precision r is exactly
the code computed from the length-r binary prefix.
Stull (2022), Corollary 4. -/
theorem binaryPrefixToGridCode_eq_grid
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (r : ℕ) :
    binaryPrefixToGridCode (binaryPrefix w r) =
      rationalEuclideanVectorCode 1
        (realDyadicGrid (euclideanOne (binaryReal w)) r) := by
  have hq := binaryReal_realDyadicFloor w hw r
  unfold binaryPrefixToGridCode
  congr 1
  funext j
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  change Kolmogorov.bitsValue (binaryPrefix w r) =
    realDyadicFloor (binaryReal w) r
  exact hq.symm

/-- The rational dyadic grid code and its precision reconstruct
the exact binary prefix under the canonical expansion convention.
Stull (2022), Corollary 5. -/
theorem binaryGridCodeToPrefix_eq_prefix
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (r : ℕ) :
    binaryGridCodeToPrefix
      (rationalEuclideanVectorCode 1
        (realDyadicGrid (euclideanOne (binaryReal w)) r), r) =
      binaryPrefix w r := by
  rw [← binaryPrefixToGridCode_eq_grid w hw r]
  have h := binaryGridCodeToPrefix_value (binaryPrefix w r)
  rw [binaryPrefix_length w r] at h
  exact h

/-- Oracle-relative conditional prefix complexities of a
finite binary prefix and its rational dyadic grid code agree
up to a logarithmic description of the precision. The
constant is uniform in the condition, point and precision.
Stull (2022), Corollaries 4–5. -/
private theorem binaryPrefix_gridCode_string_equiv (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : ℕ → Bool), HasCanonicalBinaryExpansion w →
      ∀ (r : ℕ) (condition : BitString),
        |(oraclePrefixComplexityNat A (binaryPrefix w r)
            condition : ℝ) -
          (oraclePrefixComplexityNat A
            (rationalEuclideanVectorCode 1
              (realDyadicGrid (euclideanOne (binaryReal w)) r))
              condition : ℝ)| ≤
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cForward, hForward⟩ :=
    oracle_output_map_le A
      binaryPrefixToGridCode binaryPrefixToGridCode_computable
  obtain ⟨cReverse, hReverse⟩ :=
    oracle_precision_parameter_conditional_cost A
      binaryGridCodeToPrefix binaryGridCodeToPrefix_computable
  let C : ℝ := |cReverse| + (cForward : ℝ) + 5
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro w hw r condition
  let P : BitString := binaryPrefix w r
  let G : BitString :=
    rationalEuclideanVectorCode 1
      (realDyadicGrid (euclideanOne (binaryReal w)) r)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hlog : 0 ≤ L := by
    dsimp [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hlogmono :
      Real.logb 2 ((r : ℝ) + 1) ≤ L := by
    dsimp [L]
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith
  have hForwardNat :
      oraclePrefixComplexityNat A G condition ≤
        oraclePrefixComplexityNat A P condition + cForward := by
    have h := hForward P condition
    rw [binaryPrefixToGridCode_eq_grid w hw r] at h
    exact h
  have hForwardReal :
      (oraclePrefixComplexityNat A G condition : ℝ) ≤
        (oraclePrefixComplexityNat A P condition : ℝ) +
          (cForward : ℝ) := by
    exact_mod_cast hForwardNat
  have hReverseReal :
      (oraclePrefixComplexityNat A P condition : ℝ) ≤
        (oraclePrefixComplexityNat A G condition : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + cReverse := by
    have h := hReverse G condition r
    rw [binaryGridCodeToPrefix_eq_prefix w hw r] at h
    exact h
  have hCoeff : 2 ≤ C := by
    dsimp [C]
    linarith [abs_nonneg cReverse,
      (Nat.cast_nonneg cForward : (0 : ℝ) ≤ (cForward : ℝ))]
  have hConstantForward : (cForward : ℝ) ≤ C := by
    dsimp [C]
    linarith [abs_nonneg cReverse]
  have hConstantReverse : cReverse ≤ C := by
    dsimp [C]
    linarith [le_abs_self cReverse,
      (Nat.cast_nonneg cForward : (0 : ℝ) ≤ (cForward : ℝ))]
  have hLogBound :
      2 * Real.logb 2 ((r : ℝ) + 1) + cReverse ≤
        C * L + C := by
    have hmul := mul_le_mul_of_nonneg_right hCoeff hlog
    linarith only [hlogmono, hmul, hConstantReverse]
  have hForwardBound :
      (cForward : ℝ) ≤ C * L + C := by
    nlinarith only [hConstantForward, mul_nonneg hC hlog]
  change |(oraclePrefixComplexityNat A P condition : ℝ) -
      (oraclePrefixComplexityNat A G condition : ℝ)| ≤ C * L + C
  apply abs_le.mpr
  constructor
  · linarith only [hForwardReal, hForwardBound]
  · linarith only [hReverseReal, hLogBound]

/-- Binary prefixes and one-dimensional signed dyadic grid codes
have oracle complexity differing by at most O(log r) for every
canonical expansion. The constant is independent of the
sequence and the precision.
Stull (2022), Lemma 3 and Corollaries 4–5. -/
theorem binaryReal_gridCode_equiv (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → Bool),
      HasCanonicalBinaryExpansion w →
      ∀ (r : ℕ), 1 ≤ r →
        realDyadicFloor (binaryReal w) r =
          ∑ n ∈ Finset.range r,
            (if w n then (1 : ℚ) else 0) /
              (2 : ℚ) ^ (n + 1) ∧
        |(oracleComplexity A (binaryPrefix w r) : ℝ) -
          (oracleComplexity A
            (rationalEuclideanVectorCode 1
              (realDyadicGrid (euclideanOne (binaryReal w)) r)) : ℝ)| ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hcomplexity⟩ :=
    binaryPrefix_gridCode_string_equiv A
  refine ⟨C, hC, ?_⟩
  intro w hw r hr
  refine ⟨binaryReal_realDyadicFloor_sum w hw r, ?_⟩
  simpa only [oracleComplexity] using
    hcomplexity w hw r ([] : BitString)

/-- The output precision t and condition precision r may differ.
Uniformly in the condition point and optional finite advice,
a canonical binary prefix has the same conditional oracle
complexity as the corresponding t-grid code up to
O(log(t+2)+log(r+2)).
Stull (2022), Corollary 5 and Lemma 10, coding step. -/
theorem binaryReal_gridCode_conditional_equiv (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : ℕ → Bool), HasCanonicalBinaryExpansion w →
      ∀ (p : PlanePoint) (σ : BitString) (t r : ℕ),
        |(oraclePrefixComplexityNat A (binaryPrefix w t)
            (pairCode
              (rationalEuclideanVectorCode 2 (realDyadicGrid p r))
              σ) : ℝ) -
          (oraclePrefixComplexityNat A
            (rationalEuclideanVectorCode 1
              (realDyadicGrid (euclideanOne (binaryReal w)) t))
            (pairCode
              (rationalEuclideanVectorCode 2 (realDyadicGrid p r))
              σ) : ℝ)| ≤
            C * (Real.logb 2 ((t : ℝ) + 2) +
              Real.logb 2 ((r : ℝ) + 2)) + C := by
  obtain ⟨C, hC, hc⟩ := binaryPrefix_gridCode_string_equiv A
  refine ⟨C, hC, ?_⟩
  intro w hw p σ t r
  have hrlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hscaled :
      C * Real.logb 2 ((t : ℝ) + 2) + C ≤
        C * (Real.logb 2 ((t : ℝ) + 2) +
          Real.logb 2 ((r : ℝ) + 2)) + C := by
    nlinarith only [mul_nonneg hC hrlog]
  exact (hc w hw t
    (pairCode (rationalEuclideanVectorCode 2
      (realDyadicGrid p r)) σ)).trans hscaled

end Kolmogorov.PointToSet
