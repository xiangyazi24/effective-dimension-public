/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OracleRankLength
import KolmogorovMathlib.Foundation.PrimrecExtras

/-!
# Effective emission and rank coding for line searches

Lutz–Stull, *Bounding the dimension of points on a line*, arXiv:1612.00143v3,
Lemma 6. Finite computable lists emitted at individual stages give an enumerable
union. Each string in a bounded union has a description consisting of the
integer headers and its rank, without a termination signal for the union.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- A word is emitted when it belongs to one of the finite stage outputs. -/
def lineEffectiveEmits (emit : BitString × ℕ → List BitString) (a w : BitString) : Prop :=
  ∃ t, w ∈ emit (a, t)

/-- Membership in the union of the finite emissions is uniformly semidecidable.
Repeated emissions of the same word do not create new ranks. -/
theorem lineEffectiveEmits_uniformlyREIn (A : Set ℕ) (emit : BitString × ℕ → List BitString)
    (hemit : Computable emit) : UniformlyREIn A (lineEffectiveEmits emit) := by
  change IsREIn A (fun z : BitString × BitString => ∃ t : ℕ, z.2 ∈ emit (z.1, t))
  let Input := (BitString × BitString) × ℕ
  let P (z : Input) : Prop := z.1.2 ∈ emit (z.1.1, z.2)
  have hword : Computable (fun z : Input => z.1.2) := Computable.snd.comp Computable.fst
  have hparam : Computable (fun z : Input => z.1.1) := Computable.fst.comp Computable.fst
  have htime : Computable (fun z : Input => z.2) := Computable.snd
  have hmem := (Kolmogorov.listMemDecide_primrec (β := BitString)).to_comp
  have hdec : Computable (fun z : Input => decide (z.1.2 ∈ emit (z.1.1, z.2))) := by
    refine (hmem.comp hword (hemit.comp (hparam.pair htime))).of_eq fun z => ?_
    exact congrArg (@decide (z.1.2 ∈ emit (z.1.1, z.2))) (Subsingleton.elim _ _)
  have hre : IsREIn A P := isREIn_of_computable_decide (P := fun z : Input =>
    z.1.2 ∈ emit (z.1.1, z.2)) hdec
  exact IsREIn.exists hre

/-- The partial selector of an emitted word by its zero-based rank. -/
noncomputable def lineEffectiveSelect (A : Set ℕ) (emit : BitString × ℕ → List BitString)
    (hemit : Computable emit) (a : BitString) (i : ℕ) : Part BitString :=
  enumRecord A (lineEffectiveEmits emit) (lineEffectiveEmits_uniformlyREIn A emit hemit) a i

/-- One partial oracle program implements the selector for every parameter
and rank. It need not recognize when no further word will be emitted. -/
theorem lineEffectiveSelect_partrecIn (A : Set ℕ) (emit : BitString × ℕ → List BitString)
    (hemit : Computable emit) :
    PartrecIn {charOracle A} (fun z : BitString × ℕ => lineEffectiveSelect A emit hemit z.1 z.2) :=
  enumRecord_partrecIn A _ _

/-- With unrelativized inputs, the rank selector is partial computable. -/
theorem lineEffectiveSelect_partrec (emit : BitString × ℕ → List BitString)
    (hemit : Computable emit) :
    Partrec (fun z : BitString × ℕ => lineEffectiveSelect ∅ emit hemit z.1 z.2) := by
  apply (lineEffectiveSelect_partrecIn ∅ emit hemit).partrec_of_oracle
  intro g hg
  have heq : g = ((fun _ : ℕ => Part.some 0) : ℕ →. ℕ) := by
    rw [Set.mem_singleton_iff.mp hg]
    funext n
    simp [charOracle]
  rw [heq]
  exact (Computable.const (0 : ℕ)).partrec

/-- The range of the selector is exactly the union of the finite emissions. -/
theorem lineEffectiveSelect_range (A : Set ℕ) (emit : BitString × ℕ → List BitString)
    (hemit : Computable emit) (a w : BitString) :
    lineEffectiveEmits emit a w ↔ ∃ i, w ∈ lineEffectiveSelect A emit hemit a i :=
  enumRecord_range A _ _ a w

/-- Every emitted word has a selector index below the size of any finite
set covering the whole corresponding section. -/
theorem lineEffectiveSelect_exists_lt_card (A : Set ℕ) (emit : BitString × ℕ → List BitString)
    (hemit : Computable emit) (a w : BitString) (hw : lineEffectiveEmits emit a w)
    (S : BitString → Finset BitString) (hS : ∀ b z, lineEffectiveEmits emit b z → z ∈ S b) :
    ∃ i < (S a).card, w ∈ lineEffectiveSelect A emit hemit a i := by
  let P := lineEffectiveEmits emit
  let hP := lineEffectiveEmits_uniformlyREIn A emit hemit
  let rank := enumRank A P hP a w
  have hle : rank ≤ (S a).card :=
    enumRank_le_card A P hP id S hS (fun _ _ _ _ _ heq => heq) a w hw
  have hpos : 0 < rank := enumRank_pos A P hP a w hw
  exact ⟨rank - 1, by omega, Part.eq_some_iff.mp (enumRecord_enumRank A P hP a w hw)⟩

/-- The emitted word costs the logarithm of the number of possible emissions,
plus the framed input and the logarithmic length header. The bound applies to
any finite covering set, including sets defined from the eventual emissions. -/
theorem lineEffectiveEmission_complexity (A : Set ℕ) (emit : BitString × ℕ → List BitString)
    (hemit : Computable emit) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a w : BitString), lineEffectiveEmits emit a w →
      ∀ S : BitString → Finset BitString, (∀ b z, lineEffectiveEmits emit b z → z ∈ S b) →
      (oracleComplexity A w : ℝ) ≤
        Real.logb 2 ((S a).card : ℝ) + 2 * (a.length : ℝ) + 2 +
          2 * Real.logb 2 (Real.logb 2 ((S a).card : ℝ) + 2 * (a.length : ℝ) + 3) + C := by
  obtain ⟨C, hC, hc⟩ := exists_oracleComplexity_le_short_rank A (lineEffectiveEmits emit)
    (lineEffectiveEmits_uniformlyREIn A emit hemit)
  refine ⟨C, hC, ?_⟩
  intro a w hw S hS
  let N := (S a).card
  let J := (natBits N).length
  have hJ : N < 2 ^ J := lt_two_pow_length_natBits N
  have hbits : (J : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := natBits_length_le_logb_add_one N
  have hlog : Real.logb 2 ((J : ℝ) + 2 * (a.length : ℝ) + 2) ≤
      Real.logb 2 (Real.logb 2 (N : ℝ) + 2 * (a.length : ℝ) + 3) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith only [hbits]
  have h := hc a w hw J S hS hJ
  change _ ≤ Real.logb 2 (N : ℝ) + 2 * (a.length : ℝ) + 2 +
    2 * Real.logb 2 (Real.logb 2 (N : ℝ) + 2 * (a.length : ℝ) + 3) + C
  linarith only [h, hbits, hlog]

/-- The three integer headers for an unconditional hitting enumeration. -/
def lineEffectiveHeader (r k ell : ℕ) : BitString :=
  pairCode (natBits r) (pairCode (natBits k) (natBits ell))

/-- Framing the integer headers has logarithmic cost in their sizes. -/
theorem lineEffectiveHeader_length (r k ell : ℕ) :
    (lineEffectiveHeader r k ell).length =
      2 * (natBits r).length + 2 * (natBits k).length + (natBits ell).length + 2 := by
  simp only [lineEffectiveHeader, length_pairCode]
  omega

/-- When the three parameters are bounded by `R`, their total framed length
is at most five binary logarithms of `R + 2` plus seven bits. -/
theorem lineEffectiveHeader_length_le (r k ell R : ℕ) (hr : r ≤ R) (hk : k ≤ R) (he : ell ≤ R) :
    ((lineEffectiveHeader r k ell).length : ℝ) ≤ Real.logb 2 ((R : ℝ) + 2) * 5 + 7 := by
  have hbits (j : ℕ) (hj : j ≤ R) : ((natBits j).length : ℝ) ≤ Real.logb 2 ((R : ℝ) + 2) + 1 := by
    have hb : ((natBits j).length : ℝ) ≤ Real.logb 2 (j : ℝ) + 1 := natBits_length_le_logb_add_one j
    have hlog : Real.logb 2 (j : ℝ) ≤ Real.logb 2 ((R : ℝ) + 2) := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst j
        simp only [Nat.cast_zero, Real.logb_zero]
        exact Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
      · have hj' : (j : ℝ) ≤ (R : ℝ) := by exact_mod_cast hj
        exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by linarith only [hj'])
    linarith only [hb, hlog]
  rw [lineEffectiveHeader_length]
  push_cast
  linarith only [hbits r hr, hbits k hk, hbits ell he]

end Kolmogorov.PointToSet
