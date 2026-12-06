/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.GlobalOptimal
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational singleton masses as discrete semimeasures

Canonical rational-vector codes carry the rational singleton masses of
an outer measure. All other strings carry zero mass. A fixed power of
two normalizes a finite mass bound without losing lower semicomputability.

Reference: Lutz–Lutz, “Algorithmically Optimal Outer Measures” (2025),
Section 3, proof of Theorem 3.7.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- A rational-vector code is canonical exactly when decoding and
re-encoding returns the original string. Lutz–Lutz, “Algorithmically
Optimal Outer Measures”, Section 3, proof of Theorem 3.7. -/
abbrev IsCanonicalRationalVectorCode (n : ℕ) (s : BitString) : Prop :=
  rationalEuclideanVectorCode n (rationalEuclideanVectorDecode n s) = s

/-- Canonical strings are precisely the range of the rational-vector
encoder. Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
theorem isCanonicalRationalVectorCode_iff (n : ℕ) (s : BitString) :
    IsCanonicalRationalVectorCode n s ↔
      ∃ q : Fin n → ℚ, rationalEuclideanVectorCode n q = s := by
  constructor
  · intro hs
    exact ⟨rationalEuclideanVectorDecode n s, hs⟩
  · rintro ⟨q, rfl⟩
    simp only [IsCanonicalRationalVectorCode,
      rationalEuclideanVectorDecode_code]

/-- The computable singleton-mass numerator, restricted to canonical
strings and extended by zero. Lutz–Lutz, “Algorithmically Optimal
Outer Measures”, Section 3, proof of Theorem 3.7. -/
noncomputable def canonicalRationalVectorStage {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ)
    (k : ℕ) (s : BitString) : ℕ :=
  if IsCanonicalRationalVectorCode n s then
    hmass.choose k (rationalEuclideanVectorDecode n s)
  else 0

/-- The singleton-mass stages are jointly computable in the stage and
string. Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorStage_computable {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) :
    Computable (fun p : ℕ × BitString =>
      canonicalRationalVectorStage μ hmass p.1 p.2) := by
  have hc := (rationalEuclideanVectorCode_computable n).comp
    (rationalEuclideanVectorDecode_computable n)
  have heq : Computable₂ (fun a b : BitString => decide (a = b)) :=
    Primrec.eq.decide.to_comp
  have htest := heq.comp hc
    (Computable.id : Computable (fun s : BitString => s))
  have hfirst : Computable (fun p : ℕ × BitString => p.1) :=
    Computable.fst
  have hsecond : Computable (fun p : ℕ × BitString => p.2) :=
    Computable.snd
  have hd := (rationalEuclideanVectorDecode_computable n).comp hsecond
  have ha := hmass.choose_spec.2.2.2.comp (hfirst.pair hd)
  have hb := htest.comp hsecond
  have hz : Computable (fun _ : ℕ × BitString => (0 : ℕ)) :=
    Computable.const 0
  have h := Computable.cond hb ha hz
  exact h.of_eq fun p => by
    simp only [Bool.cond_decide, canonicalRationalVectorStage,
      IsCanonicalRationalVectorCode, id_eq]

/-- The dyadic values of the canonical singleton-mass stages increase
with the stage. Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorStage_monotone {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) (s : BitString) :
    Monotone (fun k =>
      dyadicValue (canonicalRationalVectorStage μ hmass k s) k) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hs : IsCanonicalRationalVectorCode n s
  · simpa only [canonicalRationalVectorStage, ite_eq_left hs] using
      hmass.choose_spec.2.1 (rationalEuclideanVectorDecode n s) k
  · simp [canonicalRationalVectorStage, hs, dyadicValue]

/-- The rational singleton mass transported to canonical bit strings,
defined by its monotone dyadic approximation. Lutz–Lutz,
“Algorithmically Optimal Outer Measures”, Section 3,
proof of Theorem 3.7. -/
noncomputable def canonicalRationalVectorMass {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ)
    (s : BitString) : ℝ≥0∞ :=
  ⨆ k, dyadicValue (canonicalRationalVectorStage μ hmass k s) k

/-- The transported mass is the decoded rational singleton mass on
canonical strings and zero elsewhere. Lutz–Lutz, “Algorithmically
Optimal Outer Measures”, Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_eq {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) (s : BitString) :
    canonicalRationalVectorMass μ hmass s =
      if IsCanonicalRationalVectorCode n s then
        μ {rationalEuclideanPoint (rationalEuclideanVectorDecode n s)}
      else 0 := by
  by_cases hs : IsCanonicalRationalVectorCode n s
  · simp only [canonicalRationalVectorMass, canonicalRationalVectorStage,
      ite_eq_left hs]
    exact hmass.choose_spec.2.2.1 (rationalEuclideanVectorDecode n s)
  · simp [canonicalRationalVectorMass, canonicalRationalVectorStage,
      hs, dyadicValue]

/-- Encoding a rational vector preserves its singleton mass.
Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
@[simp] theorem canonicalRationalVectorMass_code {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) (q : Fin n → ℚ) :
    canonicalRationalVectorMass μ hmass (rationalEuclideanVectorCode n q) =
      μ {rationalEuclideanPoint q} := by
  rw [canonicalRationalVectorMass_eq]
  simp [IsCanonicalRationalVectorCode]

/-- Every noncanonical string has zero transported mass.
Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_of_not_canonical {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) {s : BitString}
    (hs : ¬ IsCanonicalRationalVectorCode n s) :
    canonicalRationalVectorMass μ hmass s = 0 := by
  rw [canonicalRationalVectorMass_eq, ite_eq_right hs]

/-- The transported mass is lower semicomputable in the conditional
interface with a constant context. Lutz–Lutz, “Algorithmically
Optimal Outer Measures”, Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_isLSC {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) :
    IsLSC (fun s _ => canonicalRationalVectorMass μ hmass s) := by
  refine ⟨fun k s _ => canonicalRationalVectorStage μ hmass k s,
    ?_, ?_, ?_⟩
  · intro k s ctx
    exact canonicalRationalVectorStage_monotone μ hmass s (Nat.le_succ k)
  · intro s ctx
    rfl
  · have hfirst :
        Computable (fun p : ℕ × BitString × BitString => p.1) :=
      Computable.fst
    have htail :
        Computable (fun p : ℕ × BitString × BitString => p.2) :=
      Computable.snd
    have hout := (Computable.fst :
      Computable (fun p : BitString × BitString => p.1)).comp htail
    have h := (canonicalRationalVectorStage_computable μ hmass).comp
      (hfirst.pair hout)
    exact h.of_eq fun p => rfl

/-- The total transported mass is exactly the sum of rational
singleton masses, including when the sum is infinite. Lutz–Lutz,
“Algorithmically Optimal Outer Measures”, Section 3,
proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_tsum {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) :
    (∑' s : BitString, canonicalRationalVectorMass μ hmass s) =
      ∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q} := by
  have hinj : Function.Injective (rationalEuclideanVectorCode n) := by
    intro a b h
    simpa only [rationalEuclideanVectorDecode_code] using
      congrArg (rationalEuclideanVectorDecode n) h
  have hsupp :
      Function.support (canonicalRationalVectorMass μ hmass) ⊆
        Set.range (rationalEuclideanVectorCode n) := by
    intro s hs
    by_cases hc : IsCanonicalRationalVectorCode n s
    · exact ⟨rationalEuclideanVectorDecode n s, hc⟩
    · exact False.elim
        (hs (canonicalRationalVectorMass_of_not_canonical μ hmass hc))
  calc
    (∑' s : BitString, canonicalRationalVectorMass μ hmass s) =
        ∑' q : Fin n → ℚ, canonicalRationalVectorMass μ hmass
          (rationalEuclideanVectorCode n q) :=
      (hinj.tsum_eq hsupp).symm
    _ = ∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q} :=
      tsum_congr fun q => canonicalRationalVectorMass_code μ hmass q

/-- Division by a fixed normalizing constant commutes with the total
transported mass. Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_div_tsum {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) (b : ℝ≥0∞) :
    (∑' s : BitString, canonicalRationalVectorMass μ hmass s / b) =
      (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) / b := by
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, canonicalRationalVectorMass_tsum]

/-- Any positive finite upper bound normalizes the total mass to at
most one. This assertion concerns the mass bound alone.
Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_div_isSemimeasure {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ)
    (b : ℝ≥0∞) (hb : 0 < b) (hbfin : b < ⊤)
    (hbound : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) ≤ b) :
    IsSemimeasure (fun s => canonicalRationalVectorMass μ hmass s / b) := by
  change (∑' s : BitString, canonicalRationalVectorMass μ hmass s / b) ≤ 1
  rw [canonicalRationalVectorMass_div_tsum]
  exact (ENNReal.div_le_iff hb.ne' hbfin.ne).2
    (by simpa only [one_mul] using hbound)

private theorem dyadic_bound_pos_lt_top (b : ℝ≥0∞)
    (hb : ∃ d : ℕ, b = (2 : ℝ≥0∞) ^ d) :
    0 < b ∧ b < ⊤ := by
  obtain ⟨d, rfl⟩ := hb
  exact ⟨by positivity,
    lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (by norm_num))⟩

/-- A fixed power-of-two upper bound yields a lower-semicomputable
discrete semimeasure. The effective normalizer is chosen before
all stages and strings. Lutz–Lutz, “Algorithmically Optimal Outer
Measures”, Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_div_isLowerSemicomputableSemimeasure
    {n : ℕ} (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) (b : ℝ≥0∞)
    (hdyadic : ∃ d : ℕ, b = (2 : ℝ≥0∞) ^ d)
    (hbound : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) ≤ b) :
    IsLowerSemicomputableSemimeasure
      (fun s => canonicalRationalVectorMass μ hmass s / b) := by
  obtain ⟨hb, hbfin⟩ := dyadic_bound_pos_lt_top b hdyadic
  refine ⟨canonicalRationalVectorMass_div_isSemimeasure
    μ hmass b hb hbfin hbound, ?_⟩
  obtain ⟨d, rfl⟩ := hdyadic
  exact (canonicalRationalVectorMass_isLSC μ hmass).div_two_pow d

/-- The optimal prefix-complexity weight dominates the transported
mass, with the dyadic normalizer retained in the positive finite
coefficient. The coefficient is uniform in the string.
Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_le_prefixComplexityWeight_of_dyadic_bound
    {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) (b : ℝ≥0∞)
    (hdyadic : ∃ d : ℕ, b = (2 : ℝ≥0∞) ^ d)
    (hbound : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) ≤ b)
    {U : Map} (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, 0 < (2 : ℝ≥0∞)⁻¹ ^ c / b ∧
      (2 : ℝ≥0∞)⁻¹ ^ c / b < ⊤ ∧
      ∀ s, ((2 : ℝ≥0∞)⁻¹ ^ c / b) *
        canonicalRationalVectorMass μ hmass s ≤ prefixComplexityWeight U s := by
  obtain ⟨c, hc⟩ :=
    lowerSemicomputableSemimeasure_le_prefixComplexityWeight
      (canonicalRationalVectorMass_div_isLowerSemicomputableSemimeasure
        μ hmass b hdyadic hbound) hU
  obtain ⟨hb, hbfin⟩ := dyadic_bound_pos_lt_top b hdyadic
  refine ⟨c, ENNReal.div_pos (pow_ne_zero c (by norm_num)) hbfin.ne,
    ENNReal.div_lt_top (ENNReal.pow_ne_top (by norm_num)) hb.ne', ?_⟩
  intro s
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hc s

/-- Every universal lower-semicomputable semimeasure dominates the
transported mass with one positive finite coefficient divided by the
fixed dyadic normalizer. Lutz–Lutz, “Algorithmically Optimal Outer
Measures”, Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_le_universalSemimeasure_of_dyadic_bound
    {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ) (b : ℝ≥0∞)
    (hdyadic : ∃ d : ℕ, b = (2 : ℝ≥0∞) ^ d)
    (hbound : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) ≤ b)
    {m : BitString → ℝ≥0∞} (hm : IsUniversalSemimeasure m) :
    ∃ C : ℝ≥0∞, 0 < C / b ∧ C / b < ⊤ ∧
      ∀ s, (C / b) * canonicalRationalVectorMass μ hmass s ≤ m s := by
  obtain ⟨C, hC, hdom⟩ := hm.2
    (fun s => canonicalRationalVectorMass μ hmass s / b)
    (canonicalRationalVectorMass_div_isLowerSemicomputableSemimeasure
      μ hmass b hdyadic hbound)
  obtain ⟨hb, hbfin⟩ := dyadic_bound_pos_lt_top b hdyadic
  have hpos : 0 < min C 1 := lt_min hC (by norm_num)
  have hfin : min C 1 < (⊤ : ℝ≥0∞) :=
    lt_of_le_of_lt (min_le_right C 1) (by norm_num)
  have hsmall := DominatesUnary.mono_const (min_le_left C 1) hdom
  refine ⟨min C 1, ENNReal.div_pos hpos.ne' hbfin.ne,
    ENNReal.div_lt_top hfin.ne hb.ne', ?_⟩
  intro s
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsmall s


private theorem natural_le_two_pow (d : ℕ) :
    (d : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hone : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d :=
      one_le_pow₀ (by norm_num)
    calc
      ((d + 1 : ℕ) : ℝ≥0∞) = (d : ℝ≥0∞) + 1 := by simp
      _ ≤ (2 : ℝ≥0∞) ^ d + (2 : ℝ≥0∞) ^ d :=
        add_le_add ih hone
      _ = (2 : ℝ≥0∞) ^ (d + 1) := by rw [pow_succ]; ring

private theorem exists_dyadic_bound (b : ℝ≥0∞) (hbfin : b < ⊤) :
    ∃ d : ℕ, b ≤ (2 : ℝ≥0∞) ^ d := by
  obtain ⟨d, hd⟩ := ENNReal.exists_nat_gt hbfin.ne
  exact ⟨d, hd.le.trans (natural_le_two_pow d)⟩

/-- Any positive finite singleton-mass bound yields uniform domination
by the optimal prefix-complexity weight. A larger dyadic bound is used
internally; the stated coefficient retains the original bound.
Lutz–Lutz, “Algorithmically Optimal Outer Measures”,
Section 3, proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_le_prefixComplexityWeight {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ)
    (b : ℝ≥0∞) (hb : 0 < b) (hbfin : b < ⊤)
    (hbound : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) ≤ b)
    {U : Map} (hU : IsOptimalPrefixConditional U) :
    ∃ C : ℝ≥0∞, 0 < C / b ∧ C / b < ⊤ ∧
      ∀ s, (C / b) * canonicalRationalVectorMass μ hmass s ≤
        prefixComplexityWeight U s := by
  obtain ⟨d, hd⟩ := exists_dyadic_bound b hbfin
  obtain ⟨c, hpos, hfin, hdom⟩ :=
    canonicalRationalVectorMass_le_prefixComplexityWeight_of_dyadic_bound
      μ hmass ((2 : ℝ≥0∞) ^ d) ⟨d, rfl⟩ (hbound.trans hd) hU
  have hcancel :
      (b * ((2 : ℝ≥0∞)⁻¹ ^ c / (2 : ℝ≥0∞) ^ d)) / b =
        (2 : ℝ≥0∞)⁻¹ ^ c / (2 : ℝ≥0∞) ^ d := by
    rw [mul_comm b, ENNReal.mul_div_cancel_right hb.ne' hbfin.ne]
  refine ⟨b * ((2 : ℝ≥0∞)⁻¹ ^ c / (2 : ℝ≥0∞) ^ d), ?_⟩
  rw [hcancel]
  exact ⟨hpos, hfin, hdom⟩

/-- Any positive finite singleton-mass bound yields uniform domination
by every universal lower-semicomputable semimeasure. The coefficient
is positive, finite, and chosen before the string. Lutz–Lutz,
“Algorithmically Optimal Outer Measures”, Section 3,
proof of Theorem 3.7. -/
theorem canonicalRationalVectorMass_le_universalSemimeasure {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hmass : IsLowerSemicomputableSingletonMass μ)
    (b : ℝ≥0∞) (hb : 0 < b) (hbfin : b < ⊤)
    (hbound : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) ≤ b)
    {m : BitString → ℝ≥0∞} (hm : IsUniversalSemimeasure m) :
    ∃ C : ℝ≥0∞, 0 < C / b ∧ C / b < ⊤ ∧
      ∀ s, (C / b) * canonicalRationalVectorMass μ hmass s ≤ m s := by
  obtain ⟨d, hd⟩ := exists_dyadic_bound b hbfin
  obtain ⟨C, hpos, hfin, hdom⟩ :=
    canonicalRationalVectorMass_le_universalSemimeasure_of_dyadic_bound
      μ hmass ((2 : ℝ≥0∞) ^ d) ⟨d, rfl⟩ (hbound.trans hd) hm
  have hcancel :
      (b * (C / (2 : ℝ≥0∞) ^ d)) / b = C / (2 : ℝ≥0∞) ^ d := by
    rw [mul_comm b, ENNReal.mul_div_cancel_right hb.ne' hbfin.ne]
  refine ⟨b * (C / (2 : ℝ≥0∞) ^ d), ?_⟩
  rw [hcancel]
  exact ⟨hpos, hfin, hdom⟩

end Kolmogorov.PointToSet
