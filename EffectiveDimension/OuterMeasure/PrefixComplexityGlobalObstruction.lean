/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.AtomicGlobalOptimal
import KolmogorovMathlib.AlgorithmicRandomness.NatLogPrimrec
import EffectiveDimension.OuterMeasure.FiniteWeightBlock
import Mathlib.Order.Interval.Finset.Nat

/-!
# The positive-dimensional global obstruction for the complexity outer measure

Rational dyadic shells on one coordinate axis support an effectively
approximable competing atomic outer measure. The finite-block comparison
then disproves every uniform positive domination factor.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Kolmogorov
open scoped ENNReal
open Classical

private def indexRat (q : ℚ) : ℕ :=
  @Encodable.encode ℚ (@Primcodable.toEncodable ℚ _) q

private def axis (d i : ℕ) : Fin (d + 1) → ℚ :=
  fun j => if j = 0 then Denumerable.ofNat ℚ i else 0

private def axisIndex {d : ℕ} (q : Fin (d + 1) → ℚ) : ℕ :=
  indexRat (q 0)

private theorem axisIndex_axis (d i : ℕ) : axisIndex (axis d i) = i := by
  simpa only [axisIndex, axis, indexRat, ite_true, eq_self_iff_true] using
    (Denumerable.encode_ofNat (α := ℚ) i)

private theorem axis_injective (d : ℕ) : Function.Injective (axis d) :=
  fun a b h => by simpa only [axisIndex_axis] using congrArg axisIndex h

private def shell (j : ℕ) : Finset ℕ := Finset.Ico (4 ^ j) (4 ^ (j + 1))

private theorem shell_card (j : ℕ) : (shell j).card = 3 * 4 ^ j := by
  rw [shell, Nat.card_Ico, pow_succ]
  omega

private theorem log2_div_eq_of_shell {j i : ℕ} (hi : i ∈ shell j) : i.log2 / 2 = j := by
  have hmem := Finset.mem_Ico.mp hi
  have hi0 : i ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hmem.1)
  have hp (k : ℕ) : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; rfl
  rw [hp, hp] at hmem
  have h₁ := (Nat.le_log2 hi0).2 hmem.1
  have h₂ := (Nat.log2_lt hi0).2 hmem.2
  omega

private theorem mem_shell_log2_div {i : ℕ} (hi : i ≠ 0) : i ∈ shell (i.log2 / 2) := by
  have hp (k : ℕ) : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; rfl
  apply Finset.mem_Ico.mpr
  rw [hp, hp]
  constructor
  · exact (Nat.le_log2 hi).1 (by omega)
  · exact (Nat.log2_lt hi).1 (by omega)

private noncomputable def axisMass (i : ℕ) : ℝ≥0∞ :=
  if i = 0 then 0 else ((8 : ℝ≥0∞) ^ (i.log2 / 2))⁻¹

private theorem axisMass_shell {j i : ℕ} (hi : i ∈ shell j) :
    axisMass i = ((8 : ℝ≥0∞) ^ j)⁻¹ := by
  have hi0 : i ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hi).1)
  simp [axisMass, hi0, log2_div_eq_of_shell hi]

private theorem tsum_axisMass : (∑' i, axisMass i) < ⊤ := by
  have hpoint (i : ℕ) :
      axisMass i ≤ ∑' j : ℕ, if i ∈ shell j then ((8 : ℝ≥0∞) ^ j)⁻¹ else 0 := by
    by_cases hi : i = 0
    · simp [axisMass, hi]
    · let j := i.log2 / 2
      have hm : i ∈ shell j := mem_shell_log2_div hi
      calc
        axisMass i = ((8 : ℝ≥0∞) ^ j)⁻¹ := axisMass_shell hm
        _ = (if i ∈ shell j then ((8 : ℝ≥0∞) ^ j)⁻¹ else 0) := by simp [hm]
        _ ≤ _ := ENNReal.le_tsum (f := fun j => if i ∈ shell j then
          ((8 : ℝ≥0∞) ^ j)⁻¹ else 0) j
  have hsum (j : ℕ) :
      (∑' i, if i ∈ shell j then ((8 : ℝ≥0∞) ^ j)⁻¹ else 0) =
        3 * ((2 : ℝ≥0∞)⁻¹) ^ j := by
    rw [tsum_eq_sum (s := shell j) (by intro i hi; simp [hi])]
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
      shell_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ENNReal.inv_pow, mul_assoc, ← mul_pow]
    have h : (4 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = 2⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        show (8 : ℝ≥0∞) = 2 * (2 * 2) by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm (2⁻¹ : ℝ≥0∞), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [h]
  calc
    (∑' i, axisMass i) ≤ ∑' i : ℕ, ∑' j : ℕ, if i ∈ shell j then
        ((8 : ℝ≥0∞) ^ j)⁻¹ else 0 := ENNReal.tsum_le_tsum hpoint
    _ = ∑' j : ℕ, ∑' i : ℕ, if i ∈ shell j then ((8 : ℝ≥0∞) ^ j)⁻¹ else 0 :=
      ENNReal.tsum_comm
    _ = ∑' j : ℕ, 3 * ((2 : ℝ≥0∞)⁻¹) ^ j := tsum_congr hsum
    _ < ⊤ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]; norm_num

private noncomputable def rationalAxisMass {d : ℕ} (q : Fin (d + 1) → ℚ) : ℝ≥0∞ :=
  if q = axis d (axisIndex q) then axisMass (axisIndex q) else 0

private theorem rationalAxisMass_axis (d i : ℕ) :
    rationalAxisMass (axis d i) = axisMass i := by simp [rationalAxisMass, axisIndex_axis]

private theorem tsum_rationalAxisMass (d : ℕ) : (∑' q : Fin (d + 1) → ℚ, rationalAxisMass q) < ⊤ := by
  have hs (q : Fin (d + 1) → ℚ) :
      rationalAxisMass q = if q ∈ Set.range (axis d) then rationalAxisMass q else 0 := by
    by_cases h : q ∈ Set.range (axis d)
    · simp [h]
    · have hn : q ≠ axis d (axisIndex q) := fun he => h ⟨_, he.symm⟩
      simp [rationalAxisMass, h, hn]
  rw [tsum_congr hs]
  change (∑' q, (Set.range (axis d)).indicator rationalAxisMass q) < ⊤
  rw [← tsum_subtype]
  let e : ℕ ≃ Set.range (axis d) := Equiv.ofInjective _ (axis_injective d)
  have he := e.tsum_eq (fun q : Set.range (axis d) => rationalAxisMass q.1)
  rw [← he]
  have hh (i : ℕ) : rationalAxisMass (e i).1 = axisMass i := rationalAxisMass_axis d i
  simpa only [hh] using tsum_axisMass

private def axisNumerator {d : ℕ} (s : ℕ) (q : Fin (d + 1) → ℚ) : ℕ :=
  let i := axisIndex q
  let e := 3 * (i.log2 / 2)
  if q = axis d i then
    if i = 0 then 0 else if e ≤ s then 2 ^ (s - e) else 0
  else 0

private theorem axisIndex_computable (d : ℕ) :
    Computable (axisIndex (d := d)) := by
  have h : Primrec (fun q : Fin (d + 1) → ℚ => q 0) :=
    (Primrec.vector_get (n := d + 1)).comp Primrec.vector_ofFn' (Primrec.const 0)
  exact Computable.encode.comp h.to_comp

private theorem axis_computable (d : ℕ) : Computable (axis d) := by
  have h (j : Fin (d + 1)) : Computable (fun i : ℕ => axis d i j) := by
    by_cases hj : j = 0
    · simpa only [axis, hj, ite_true] using (Primrec.ofNat ℚ).to_comp
    · simpa only [axis, hj, ite_false] using (Computable.const (0 : ℚ) : Computable (fun _ : ℕ => (0 : ℚ)))
  exact (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn h)).of_eq fun i => by
    funext j
    simp

private theorem axisNumerator_computable (d : ℕ) :
    Computable (fun p : ℕ × (Fin (d + 1) → ℚ) => axisNumerator p.1 p.2) := by
  let T := ℕ × (Fin (d + 1) → ℚ)
  have hs : Computable (Prod.fst : T → ℕ) := Computable.fst
  have hq : Computable (Prod.snd : T → Fin (d + 1) → ℚ) := Computable.snd
  have hi := (axisIndex_computable d).comp hq
  have hv := (axis_computable d).comp hi
  have hlog := NatLog.nat_log2_primrec.to_comp.comp hi
  have he := Primrec.nat_mul.to_comp.comp (Computable.const 3)
    (Primrec.nat_div.to_comp.comp hlog (Computable.const 2))
  have hEq := (Primrec.eq.decide.to_comp.comp hq hv)
  have hPos := (Primrec.eq.decide.to_comp.comp hi (Computable.const 0))
  have hLe := (Primrec.nat_le.decide.to_comp.comp he hs)
  have hnum := nat_pow_primrec₂.to_comp.comp (Computable.const 2)
    (Primrec.nat_sub.to_comp.comp hs he)
  have h := Computable.cond hEq (Computable.cond hPos (Computable.const 0)
    (Computable.cond hLe hnum (Computable.const 0))) (Computable.const 0)
  exact h.of_eq fun p => by
    simp only [cond_eq_ite, decide_eq_true_eq]
    rfl

private theorem dyadicValue_pow_sub {s e : ℕ} (he : e ≤ s) :
    dyadicValue (2 ^ (s - e)) s = ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  unfold dyadicValue
  push_cast
  have hs : s = (s - e) + e := by omega
  conv_lhs => rw [div_eq_mul_inv, show (2 : ℝ≥0∞) ^ s = 2 ^ (s - e) * 2 ^ e by
    conv_lhs => rw [hs, pow_add]]
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

private theorem axisNumerator_value {d : ℕ} (s : ℕ) (q : Fin (d + 1) → ℚ) :
    dyadicValue (axisNumerator s q) s =
      if 3 * ((axisIndex q).log2 / 2) ≤ s then rationalAxisMass q else 0 := by
  unfold axisNumerator rationalAxisMass
  dsimp only
  by_cases h₁ : q = axis d (axisIndex q)
  · rw [ite_eq_left h₁, ite_eq_left h₁]
    unfold axisMass
    by_cases h₂ : axisIndex q = 0
    · rw [ite_eq_left h₂, ite_eq_left h₂, dyadicValue_zero]
      split <;> rfl
    · rw [ite_eq_right h₂, ite_eq_right h₂]
      split
      · rename_i h₃
        rw [dyadicValue_pow_sub h₃, pow_mul]
        rw [show (2 : ℝ≥0∞) ^ (3 : ℕ) = 8 by norm_num]
      · exact dyadicValue_zero _
  · rw [ite_eq_right h₁, ite_eq_right h₁, dyadicValue_zero]
    split <;> rfl

private theorem axisAtomic_lsc (d : ℕ) :
    LowerSemicomputableOuterMeasure (rationalAtomicOuterMeasure (rationalAxisMass (d := d))) := by
  apply rationalAtomicOuterMeasure_lowerSemicomputable
  refine ⟨axisNumerator, ?_, ?_, ?_, axisNumerator_computable d⟩
  · intro q s
    rw [rationalAtomicOuterMeasure_singleton, axisNumerator_value]
    split <;> first | exact le_rfl | exact zero_le
  · intro q s
    rw [axisNumerator_value, axisNumerator_value]
    split
    · have hh : 3 * ((axisIndex q).log2 / 2) ≤ s + 1 := by omega
      rw [ite_eq_left hh]
    · split <;> exact zero_le
  · intro q
    simp only [rationalAtomicOuterMeasure_singleton, axisNumerator_value]
    apply le_antisymm
    · exact iSup_le fun s => by split <;> first | exact le_rfl | exact zero_le
    · exact le_iSup_of_le (3 * ((axisIndex q).log2 / 2)) (by rw [ite_eq_left le_rfl])

private theorem point_injective {n : ℕ} : Function.Injective (rationalEuclideanPoint (d := n)) := by
  intro q r h
  funext i
  have hc : (q i : ℝ) = (r i : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  exact_mod_cast hc

private theorem mem_rationalVectorSet {n : ℕ} {B : Finset (Fin n → ℚ)} {q : Fin n → ℚ} :
    rationalEuclideanPoint q ∈ rationalVectorSet B ↔ q ∈ B := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact point_injective h ▸ hr
  · intro h
    exact ⟨q, h, rfl⟩

/-- In positive ambient dimension the supremal prefix-complexity weight
does not globally dominate strongly finite lower-semicomputable outer measures. -/
theorem prefixComplexityOuterMeasure_not_globallyOptimal {n : ℕ} (hn : 0 < n)
    (U : Map) (hU : IsPrefixDecompressor U) :
    ¬ IsGloballyOptimal (prefixComplexityOuterMeasure (n := n) U) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  let k : (Fin (d + 1) → ℚ) → ℝ≥0∞ :=
    fun q => complexityWeight (KPPlain U (rationalEuclideanVectorCode (d + 1) q))
  let w := rationalAxisMass (d := d)
  let A (j : ℕ) := (shell j).image (axis d)
  apply fun h => dyadicBlocks_not_sum_le_sup A k w (fun j => ?_) (fun j => ?_)
    (fun j q hq => ?_) ?_
  · rw [Finset.card_image_of_injective _ (axis_injective d), shell_card]
    omega
  · calc
      (∑ q ∈ A j, k q) ≤ ∑' q, k q := ENNReal.sum_le_tsum _
      _ ≤ 1 := by
        simpa only [prefixComplexityOuterMeasure_singleton] using
          tsum_prefixComplexityOuterMeasure_singleton_le_one (n := d + 1) U hU
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact ((rationalAxisMass_axis d i).trans (axisMass_shell hi)).ge
  · obtain ⟨c, hc, hcomp⟩ := h.2.2 (rationalAtomicOuterMeasure w)
      (rationalAtomicOuterMeasure_stronglyFinite _ (tsum_rationalAxisMass d)) (axisAtomic_lsc d)
    refine ⟨c, hc, fun B => ?_⟩
    have hk : prefixComplexityOuterMeasure U (rationalVectorSet B) = ⨆ a : B, k a := by
      change (⨆ q, ⨆ _ : rationalEuclideanPoint q ∈ rationalVectorSet B, k q) = _
      simp_rw [mem_rationalVectorSet]
      exact (iSup_subtype'' _ _).symm
    have hw : rationalAtomicOuterMeasure w (rationalVectorSet B) = ∑ a ∈ B, w a := by
      rw [rationalAtomicOuterMeasure_apply]
      simp_rw [mem_rationalVectorSet]
      rw [tsum_eq_sum (s := B) (by intro q hq; simp [hq])]
      simp
    simpa only [hk, hw] using hcomp (rationalVectorSet B)

end Kolmogorov.PointToSet
