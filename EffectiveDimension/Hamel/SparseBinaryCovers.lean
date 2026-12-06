/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.SparseBinary
import EffectiveDimension.Hamel.SparseBinaryCount
import EffectiveDimension.Metric.DimHZeroOfCovers
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compact sparse binary images and their dyadic covers

The support masks use the endpoint schedule `m_k = 2^(k^2)-1`.
The binary-image argument is the compactness and covering part of
Lutz–Qi–Yu (2024), Theorem 1.
-/

namespace Kolmogorov.PointToSet

open Classical
open scoped ENNReal Topology BigOperators

noncomputable section

private def binaryDigits (w : ℕ → Bool) (i : ℕ) : Fin 2 :=
  if w i then 1 else 0

private theorem binaryReal_eq_ofDigits (w : ℕ → Bool) :
    binaryReal w = Real.ofDigits (binaryDigits w) := by
  unfold binaryReal Real.ofDigits
  apply tsum_congr
  intro i
  cases h : w i <;>
    simp [binaryDigits, Real.ofDigitsTerm, h, div_eq_mul_inv]

private theorem binaryReal_summable (w : ℕ → Bool) :
    Summable (fun i : ℕ =>
      (if w i then (1 : ℝ) else 0) / 2 ^ (i + 1)) := by
  have h :
      (fun i : ℕ => (if w i then (1 : ℝ) else 0) / 2 ^ (i + 1)) =
        Real.ofDigitsTerm (binaryDigits w) := by
    funext i
    cases hw : w i <;>
      simp [binaryDigits, Real.ofDigitsTerm, hw, div_eq_mul_inv]
  rw [h]
  simpa using (Real.summable_ofDigitsTerm (digits := binaryDigits w))

private def binaryPrefixSum (w : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, Real.ofDigitsTerm (binaryDigits w) i

private theorem binaryReal_mem_prefixInterval (w : ℕ → Bool) (m : ℕ) :
    binaryReal w ∈ Set.Icc (binaryPrefixSum w m)
      (binaryPrefixSum w m + (2 : ℝ)⁻¹ ^ m) := by
  have hzero :
      0 ≤ Real.ofDigits (fun i => binaryDigits w (i + m)) :=
    Real.ofDigits_nonneg _
  have hone :
      Real.ofDigits (fun i => binaryDigits w (i + m)) ≤ 1 :=
    Real.ofDigits_le_one _
  have hpow : 0 ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
  have hlow :
      0 ≤ ((2 : ℝ) ^ m)⁻¹ *
        Real.ofDigits (fun i => binaryDigits w (i + m)) :=
    mul_nonneg hpow hzero
  have hhigh :
      ((2 : ℝ) ^ m)⁻¹ *
        Real.ofDigits (fun i => binaryDigits w (i + m)) ≤
          ((2 : ℝ) ^ m)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hone hpow
    simpa using h
  simp only [Set.mem_Icc]
  rw [binaryReal_eq_ofDigits,
    Real.ofDigits_eq_sum_add_ofDigits (binaryDigits w) m]
  change binaryPrefixSum w m ≤
      binaryPrefixSum w m +
        ((2 : ℝ) ^ m)⁻¹ *
          Real.ofDigits (fun i => binaryDigits w (i + m)) ∧
      binaryPrefixSum w m +
        ((2 : ℝ) ^ m)⁻¹ *
          Real.ofDigits (fun i => binaryDigits w (i + m)) ≤
      binaryPrefixSum w m + (2 : ℝ)⁻¹ ^ m
  constructor
  · exact le_add_of_nonneg_right hlow
  · rw [inv_pow]
    linarith only [hhigh]

/-- Suppressing all binary digits outside a mask is a continuous
map into the reals, in the product topology on binary sequences.
Lutz–Qi–Yu (2024), Theorem 1. -/
theorem continuous_binaryReal_suppressed (M : Set ℕ) :
    Continuous (fun b : ℕ → Bool =>
      binaryReal (fun i => if i ∈ M then b i else false)) := by
  let d : (ℕ → Bool) → (ℕ → Fin 2) :=
    fun b i => binaryDigits (fun j => if j ∈ M then b j else false) i
  have hd : Continuous d := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ M
    · have hc :
          Continuous (fun z : Bool => if z then (1 : Fin 2) else 0) :=
        continuous_of_discreteTopology
      simpa [d, binaryDigits, hi, Function.comp_def] using
        hc.comp (continuous_apply i :
          Continuous (fun b : ℕ → Bool => b i))
    · simpa [d, binaryDigits, hi] using
        (continuous_const : Continuous
          (fun _ : ℕ → Bool => (0 : Fin 2)))
  have heq :
      (fun b : ℕ → Bool =>
        binaryReal (fun i => if i ∈ M then b i else false)) =
      (fun b : ℕ → Bool => Real.ofDigits (d b)) := by
    funext b
    rw [binaryReal_eq_ofDigits]
  rw [heq]
  exact Real.continuous_ofDigits.comp hd

/-- The sparse binary image is compact because it is the
continuous image of Cantor space, a product of finite compact
spaces. Lutz–Qi–Yu (2024), Theorem 1. -/
theorem isCompact_binaryImage (M : Set ℕ) :
    IsCompact (binaryImage M) := by
  change IsCompact (Set.range
    (fun b : ℕ → Bool =>
      binaryReal (fun i => if i ∈ M then b i else false)))
  exact isCompact_range (continuous_binaryReal_suppressed M)

/-- Every supported binary fraction lies in the closed unit
interval. Lutz–Qi–Yu (2024), Theorem 1. -/
theorem binaryImage_subset_Icc (M : Set ℕ) :
    binaryImage M ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨b, hb⟩ := (mem_binaryImage_iff M x).mp hx
  rw [← hb, binaryReal_eq_ofDigits]
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- At precision m the binary image has a cover by at most
2 raised to the number of retained digits below m closed dyadic
intervals. Each interval has length and extended metric diameter
at most 2⁻¹ raised to m. The cover has the Fin-indexed shape
used by the Hausdorff dimension sparse-cover criterion.
Lutz–Qi–Yu (2024), Theorem 1. -/
theorem binaryImage_level_cover (M : Set ℕ) (m : ℕ) :
    ∃ N : ℕ,
      N ≤ 2 ^ ((Finset.range m).filter (fun i => i ∈ M)).card ∧
      ∃ U : Fin N → Set ℝ,
        (∀ j, ∃ a : ℝ,
          U j = Set.Icc a (a + (2 : ℝ)⁻¹ ^ m)) ∧
        (binaryImage M ⊆ ⋃ j, U j) ∧
        ∀ j, Metric.ediam (U j) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  let S : Finset ℕ := (Finset.range m).filter (fun i => i ∈ M)
  let d : (S → Bool) → (ℕ → Bool) :=
    fun t i => if h : i ∈ S then t ⟨i, h⟩ else false
  let e : (S → Bool) ≃ Fin (Fintype.card (S → Bool)) :=
    Fintype.equivFin _
  let U : Fin (Fintype.card (S → Bool)) → Set ℝ :=
    fun j => Set.Icc (binaryPrefixSum (d (e.symm j)) m)
      (binaryPrefixSum (d (e.symm j)) m + (2 : ℝ)⁻¹ ^ m)
  have hcard : Fintype.card (S → Bool) = 2 ^ S.card := by
    simp
  refine ⟨Fintype.card (S → Bool), ?_, U, ?_, ?_, ?_⟩
  · change Fintype.card (S → Bool) ≤ 2 ^ S.card
    exact hcard.le
  · intro j
    exact ⟨binaryPrefixSum (d (e.symm j)) m, rfl⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := (mem_binaryImage_iff M x).mp hx
    let t : S → Bool := fun k => b k
    have hprefix (i : ℕ) (hi : i < m) :
        (if i ∈ M then b i else false) = d t i := by
      by_cases hm : i ∈ M
      · have hs : i ∈ S := by simp [S, hi, hm]
        simp [d, t, hs, hm]
      · have hs : i ∉ S := by simp [S, hm]
        simp [d, hs, hm]
    have hsum :
        binaryPrefixSum (fun i => if i ∈ M then b i else false) m =
          binaryPrefixSum (d t) m := by
      unfold binaryPrefixSum
      apply Finset.sum_congr rfl
      intro i hi
      have hdigit :
          binaryDigits (fun j => if j ∈ M then b j else false) i =
            binaryDigits (d t) i := by
        simpa only [binaryDigits] using
          congrArg (fun z : Bool => if z then (1 : Fin 2) else 0)
            (hprefix i (Finset.mem_range.mp hi))
      simp only [Real.ofDigitsTerm, hdigit]
    apply Set.mem_iUnion.mpr
    refine ⟨e t, ?_⟩
    change binaryReal (fun i => if i ∈ M then b i else false) ∈
      Set.Icc (binaryPrefixSum (d (e.symm (e t))) m)
        (binaryPrefixSum (d (e.symm (e t))) m + (2 : ℝ)⁻¹ ^ m)
    rw [e.symm_apply_apply, ← hsum]
    exact binaryReal_mem_prefixInterval
      (fun i => if i ∈ M then b i else false) m
  · intro j
    have hscale :
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) =
          (2 : ℝ≥0∞)⁻¹ ^ m := by
      rw [ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    change Metric.ediam
      (Set.Icc (binaryPrefixSum (d (e.symm j)) m)
        (binaryPrefixSum (d (e.symm j)) m + (2 : ℝ)⁻¹ ^ m)) ≤
          (2 : ℝ≥0∞)⁻¹ ^ m
    rw [Real.ediam_Icc]
    simpa only [add_sub_cancel_left] using (le_of_eq hscale)

private theorem hamelBlockEndpoint_monotone :
    Monotone hamelBlockEndpoint := by
  intro k l hkl
  have hs : k ^ 2 ≤ l ^ 2 := by gcongr
  have hp : 2 ^ (k ^ 2) ≤ 2 ^ (l ^ 2) := by gcongr
  dsimp [hamelBlockEndpoint]
  exact Nat.sub_le_sub_right hp 1

/-- Alternating endpoint blocks of parity zero and parity one
do not overlap; the endpoint schedule is monotone.
Lutz–Qi–Yu (2024), Theorem 1. -/
theorem disjoint_hamelMask_zero_one :
    Disjoint (hamelMask (0 : Fin 2)) (hamelMask (1 : Fin 2)) := by
  apply Set.disjoint_left.mpr
  intro i hi₀ hi₁
  obtain ⟨k, hk₀, hk₁, hkpar⟩ := hi₀
  obtain ⟨l, hl₀, hl₁, hlpar⟩ := hi₁
  have hkpar' : k % 2 = 0 := by simpa using hkpar
  have hlpar' : l % 2 = 1 := by simpa using hlpar
  rcases lt_trichotomy k l with hkl | hkl | hlk
  · have hmono : hamelBlockEndpoint (k + 1) ≤ hamelBlockEndpoint l :=
      hamelBlockEndpoint_monotone (Nat.succ_le_of_lt hkl)
    exact (not_lt_of_ge hl₀) (lt_of_lt_of_le hk₁ hmono)
  · subst l
    omega
  · have hmono : hamelBlockEndpoint (l + 1) ≤ hamelBlockEndpoint k :=
      hamelBlockEndpoint_monotone (Nat.succ_le_of_lt hlk)
    exact (not_lt_of_ge hk₀) (lt_of_lt_of_le hl₁ hmono)

/-- Sums of binary fractions with disjoint digit supports
are fractions whose support lies in the union. Applied to
the alternating masks this is the digit-splitting identity.
Lutz–Qi–Yu (2024), Theorem 1. -/
theorem add_mem_binaryImage_union_hamelMask
    {a b : ℝ}
    (ha : a ∈ binaryImage (hamelMask (0 : Fin 2)))
    (hb : b ∈ binaryImage (hamelMask (1 : Fin 2))) :
    a + b ∈ binaryImage
      (hamelMask (0 : Fin 2) ∪ hamelMask (1 : Fin 2)) := by
  let M₀ := hamelMask (0 : Fin 2)
  let M₁ := hamelMask (1 : Fin 2)
  obtain ⟨u, hu⟩ := (mem_binaryImage_iff M₀ a).mp ha
  obtain ⟨v, hv⟩ := (mem_binaryImage_iff M₁ b).mp hb
  let u' : ℕ → Bool := fun i => if i ∈ M₀ then u i else false
  let v' : ℕ → Bool := fun i => if i ∈ M₁ then v i else false
  let w : ℕ → Bool := fun i => if i ∈ M₀ then u i else if i ∈ M₁ then v i else false
  let z : ℕ → Bool := fun i => if i ∈ M₀ ∪ M₁ then w i else false
  have hdisj : ∀ i, i ∈ M₀ → i ∈ M₁ → False := by
    intro i h₀ h₁
    exact (Set.disjoint_left.mp disjoint_hamelMask_zero_one) h₀ h₁
  have hterm (i : ℕ) :
      (if u' i then (1 : ℝ) else 0) / 2 ^ (i + 1) +
      (if v' i then (1 : ℝ) else 0) / 2 ^ (i + 1) =
      (if z i then (1 : ℝ) else 0) / 2 ^ (i + 1) := by
    by_cases h₀ : i ∈ M₀
    · have h₁ : i ∉ M₁ := fun h => hdisj i h₀ h
      simp [u', v', w, z, h₀, h₁]
    · by_cases h₁ : i ∈ M₁
      · simp [u', v', w, z, h₀, h₁]
      · simp [u', v', w, z, h₀, h₁]
  have hsum : binaryReal z = binaryReal u' + binaryReal v' := by
    unfold binaryReal
    calc
      (∑' i : ℕ, (if z i then (1 : ℝ) else 0) / 2 ^ (i + 1)) =
          ∑' i : ℕ,
            ((if u' i then (1 : ℝ) else 0) / 2 ^ (i + 1) +
             (if v' i then (1 : ℝ) else 0) / 2 ^ (i + 1)) := by
        apply tsum_congr
        intro i
        exact (hterm i).symm
      _ = (∑' i : ℕ, (if u' i then (1 : ℝ) else 0) / 2 ^ (i + 1)) +
          (∑' i : ℕ, (if v' i then (1 : ℝ) else 0) / 2 ^ (i + 1)) :=
        (binaryReal_summable u').tsum_add (binaryReal_summable v')
  apply (mem_binaryImage_iff (M₀ ∪ M₁) (a + b)).mpr
  refine ⟨w, ?_⟩
  have hu' : binaryReal u' = a := hu
  have hv' : binaryReal v' = b := hv
  rw [← hu', ← hv', ← hsum]
  apply congrArg binaryReal
  funext i
  by_cases hi : i ∈ M₀ ∪ M₁
  · rcases hi with hM0 | hM1
    · simp [z, w, hM0]
    · by_cases hM0 : i ∈ M₀
      · simp [z, w, hM0]
      · simp [z, w, hM0, hM1]
  · simp only [Set.mem_union, not_or] at hi
    simp [z, w, hi.1, hi.2]
end

end Kolmogorov.PointToSet
