/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.RelativeKaryMayordomoTheorem
import KolmogorovMathlib.AlgorithmicProbability.Semimeasure
import KolmogorovMathlib.AlgorithmicProbability.UniversalSemimeasure
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring

/-!
# Relative k-ary prefix mass and complexity-dominating supergales

The mass of a finite word is the aggregate a priori weight of
finite descriptions extending that word. Its root has finite mass,
its children have total mass at most their parent, and it
dominates the prefix-complexity weight of the word.

The remaining effective ingredient is relative enumeration of the
strict rational lower cuts of the scaled mass. This is logically
separate from the prefix-mass inequalities.

Mayordomo (2002), complexity characterization of constructive
dimension; Lutz and Mayordomo (2008), Section 3.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal BigOperators

noncomputable section

/-- The oracle-prefix a priori weight of the fixed-width binary
encoding of a k-ary finite word. Mayordomo (2002). -/
def kAryOracleWordMass (k : ℕ) (A : Set ℕ)
    (v : List (Fin k)) : ℝ≥0∞ :=
  aprioriMeasure (optimalOraclePrefix A)
    (wordBits (Fin k) v) []

/-- The total a priori mass of finite words extending a prescribed
k-ary prefix. Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
def kAryOraclePrefixMass (k : ℕ) (A : Set ℕ)
    (w : List (Fin k)) : ℝ≥0∞ :=
  ∑' v : List (Fin k),
    if w <+: v then kAryOracleWordMass k A v else 0

/-- The sum of all k-ary word weights is at most one, because
the fixed-width encoding is injective and the oracle machine
has prefix-free domain. Mayordomo (2002), Kraft bound. -/
theorem kAryOracleWordMass_tsum_le_one
    (k : ℕ) (A : Set ℕ) :
    (∑' v : List (Fin k), kAryOracleWordMass k A v) ≤ 1 := by
  let U := optimalOraclePrefix A
  have hprefix : IsPrefixMachine U :=
    (exists_optimalOraclePrefix_spec A).2.1
  calc
    (∑' v : List (Fin k), kAryOracleWordMass k A v) =
        ∑' v : List (Fin k),
          aprioriMeasure U (wordBits (Fin k) v) [] := rfl
    _ ≤ ∑' x : BitString, aprioriMeasure U x [] :=
      ENNReal.tsum_comp_le_tsum_of_injective
        (kAryWordBits_injective k)
        (fun x : BitString => aprioriMeasure U x [])
    _ ≤ 1 := tsum_aprioriMeasure_le_one U [] hprefix

/-- The root prefix mass is at most one.
Mayordomo (2002), prefix-machine Kraft inequality. -/
theorem kAryOraclePrefixMass_root_le_one
    (k : ℕ) (A : Set ℕ) :
    kAryOraclePrefixMass k A [] ≤ 1 := by
  calc
    kAryOraclePrefixMass k A [] =
        ∑' v : List (Fin k), kAryOracleWordMass k A v := by
          simp [kAryOraclePrefixMass]
    _ ≤ 1 := kAryOracleWordMass_tsum_le_one k A

/-- Every prefix has finite mass, bounded by the total
prefix-machine output mass.
Mayordomo (2002), finite-capital requirement. -/
theorem kAryOraclePrefixMass_le_one
    (k : ℕ) (A : Set ℕ) (w : List (Fin k)) :
    kAryOraclePrefixMass k A w ≤ 1 := by
  calc
    kAryOraclePrefixMass k A w ≤
        ∑' v : List (Fin k), kAryOracleWordMass k A v := by
      unfold kAryOraclePrefixMass
      apply ENNReal.tsum_le_tsum
      intro v
      split_ifs <;> simp
    _ ≤ 1 := kAryOracleWordMass_tsum_le_one k A

private theorem kAryOraclePrefixMass_unique_child
    {k : ℕ} (w v : List (Fin k))
    {a b : Fin k}
    (ha : w ++ [a] <+: v) (hb : w ++ [b] <+: v) :
    a = b := by
  have hfirst := List.prefix_iff_eq_take.mp ha
  have hsecond := List.prefix_iff_eq_take.mp hb
  have hwords : w ++ [a] = w ++ [b] := by
    calc
      w ++ [a] = v.take (w ++ [a]).length := hfirst
      _ = v.take (w ++ [b]).length := by simp
      _ = w ++ [b] := hsecond.symm
  have htail := congrArg (List.drop w.length) hwords
  have hsingle : [a] = [b] := by simpa using htail
  simpa using hsingle

private theorem kAryOraclePrefixMass_child_weight_le
    {k : ℕ} (A : Set ℕ)
    (w v : List (Fin k)) :
    (∑ a : Fin k,
      if w ++ [a] <+: v then kAryOracleWordMass k A v else 0) ≤
      (if w <+: v then kAryOracleWordMass k A v else 0) := by
  classical
  by_cases hex : ∃ a : Fin k, w ++ [a] <+: v
  · obtain ⟨a, ha⟩ := hex
    have hw : w <+: v :=
      (List.prefix_append w [a]).trans ha
    have hsum :
        (∑ b : Fin k,
          if w ++ [b] <+: v then kAryOracleWordMass k A v else 0) =
          kAryOracleWordMass k A v := by
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro b _ hb
        have hnot : ¬ w ++ [b] <+: v := by
          intro hpre
          exact hb (kAryOraclePrefixMass_unique_child w v hpre ha)
        simp [hnot]
      · simp
    rw [hsum]
    simp [hw]
  · have hnone (a : Fin k) : ¬ w ++ [a] <+: v :=
      fun ha => hex ⟨a, ha⟩
    simp [hnone]

/-- The masses of the k immediate successor cylinders sum to
at most the mass of their parent.
Mayordomo (2002), tree semimeasure inequality. -/
theorem kAryOraclePrefixMass_children_le
    (k : ℕ) (A : Set ℕ) (w : List (Fin k)) :
    (∑ a : Fin k, kAryOraclePrefixMass k A (w ++ [a])) ≤
      kAryOraclePrefixMass k A w := by
  classical
  calc
    (∑ a : Fin k, kAryOraclePrefixMass k A (w ++ [a])) =
        ∑' a : Fin k, ∑' v : List (Fin k),
          if w ++ [a] <+: v then kAryOracleWordMass k A v else 0 := by
            simp [kAryOraclePrefixMass]
    _ = ∑' v : List (Fin k), ∑' a : Fin k,
          if w ++ [a] <+: v then kAryOracleWordMass k A v else 0 :=
      ENNReal.tsum_comm
    _ = ∑' v : List (Fin k), ∑ a : Fin k,
          if w ++ [a] <+: v then kAryOracleWordMass k A v else 0 := by
            simp
    _ ≤ ∑' v : List (Fin k),
          (if w <+: v then kAryOracleWordMass k A v else 0) :=
      ENNReal.tsum_le_tsum
        (kAryOraclePrefixMass_child_weight_le A w)
    _ = kAryOraclePrefixMass k A w := rfl

/-- The weight of the shortest oracle-prefix program for a word
is at most its a priori machine output weight.
Mayordomo (2002), complexity-to-probability inequality. -/
theorem kAryOracleWordMass_complexity_lower
    (k : ℕ) (A : Set ℕ) (w : List (Fin k)) :
    (2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k A w ≤
      kAryOracleWordMass k A w := by
  have hweight :
      (2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k A w =
        complexityWeight
          (KP (optimalOraclePrefix A) (wordBits (Fin k) w) []) := by
    unfold kAryWordComplexity oracleComplexity
      oraclePrefixComplexityNat oraclePrefixComplexity
    have hfinite :=
      exists_optimalOraclePrefix_finite A (wordBits (Fin k) w) []
    rw [← complexityWeight_coe, ENat.natCast_toNat hfinite]
  rw [hweight]
  exact complexityWeight_KP_le_aprioriMeasure
    (optimalOraclePrefix A) (wordBits (Fin k) w) []

/-- The prefix mass dominates the oracle complexity weight
without a multiplicative penalty.
Mayordomo (2002), pointwise weight bound. -/
theorem kAryOraclePrefixMass_complexity_lower
    (k : ℕ) (A : Set ℕ) (w : List (Fin k)) :
    (2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k A w ≤
      kAryOraclePrefixMass k A w := by
  calc
    (2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k A w ≤
        kAryOracleWordMass k A w :=
      kAryOracleWordMass_complexity_lower k A w
    _ ≤ kAryOraclePrefixMass k A w := by
      have hpre : w <+: w := ⟨[], by simp⟩
      have h := ENNReal.le_tsum
        (f := fun v : List (Fin k) =>
          if w <+: v then kAryOracleWordMass k A v else 0) w
      simpa only [kAryOraclePrefixMass, ite_eq_left hpre] using h

/-- The k-ary scale factor is the corresponding binary
information exponent, with base converted by log₂ k.
Lutz–Mayordomo (2008), Section 3, information normalization. -/
theorem kAryGaleFactor_eq_two_rpow
    (k : ℕ) (hk : 2 ≤ k) (s : ℚ) :
    kAryGaleFactor k s =
      (2 : ℝ≥0∞) ^ ((s : ℝ) * Real.logb 2 (k : ℝ)) := by
  have hkreal : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hk
  have hlog :
      (2 : ℝ) ^ Real.logb 2 (k : ℝ) = (k : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hkreal
  unfold kAryGaleFactor
  calc
    ENNReal.ofReal ((k : ℝ) ^ (s : ℝ)) =
        ENNReal.ofReal
          ((2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (s : ℝ))) := by
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hlog]
    _ = (2 : ℝ≥0∞) ^ (Real.logb 2 (k : ℝ) * (s : ℝ)) := by
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    _ = (2 : ℝ≥0∞) ^
        ((s : ℝ) * Real.logb 2 (k : ℝ)) := by
          congr 1
          ring

/-- The length factor is the binary exponential of the
k-ary information length.
Lutz–Mayordomo (2008), Section 3. -/
theorem kAryGaleFactor_pow_length
    (k : ℕ) (hk : 2 ≤ k) (s : ℚ) (w : List (Fin k)) :
    (kAryGaleFactor k s) ^ w.length =
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * (w.length : ℝ) * Real.logb 2 (k : ℝ)) := by
  rw [kAryGaleFactor_eq_two_rpow k hk s,
    ← ENNReal.rpow_mul_natCast]
  congr 1
  ring

/-- Prefix mass multiplied by the k-ary length factor.
Mayordomo (2002), constructive supergale construction. -/
def kAryOracleComplexityCapital
    (k : ℕ) (A : Set ℕ) (s : ℚ)
    (w : List (Fin k)) : ℝ≥0∞ :=
  (kAryGaleFactor k s) ^ w.length * kAryOraclePrefixMass k A w

/-- The complexity-based capital obeys the supergale equation,
has nonnegative exponent and finite initial capital.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
theorem kAryOracleComplexityCapital_isSupergale
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ) (s : ℚ)
    (hs : 0 ≤ s) :
    KaryIsSupergale k hk s
      (kAryOracleComplexityCapital k A s) := by
  refine ⟨hs, ?_, ?_⟩
  · have hroot :
        kAryOracleComplexityCapital k A s [] =
          kAryOraclePrefixMass k A [] := by
            simp [kAryOracleComplexityCapital]
    rw [hroot]
    exact (kAryOraclePrefixMass_root_le_one k A).trans_lt
      (by norm_num)
  · intro w
    have hchildren := kAryOraclePrefixMass_children_le k A w
    calc
      (∑ a : Fin k, kAryOracleComplexityCapital k A s (w ++ [a])) =
          ∑ a : Fin k,
            (kAryGaleFactor k s) ^ (w.length + 1) *
              kAryOraclePrefixMass k A (w ++ [a]) := by
                simp only [kAryOracleComplexityCapital,
                  List.length_append, List.length_singleton]
      _ = (kAryGaleFactor k s) ^ (w.length + 1) *
            (∑ a : Fin k, kAryOraclePrefixMass k A (w ++ [a])) := by
              rw [Finset.mul_sum]
      _ ≤ (kAryGaleFactor k s) ^ (w.length + 1) *
            kAryOraclePrefixMass k A w :=
        mul_le_mul' le_rfl hchildren
      _ = kAryGaleFactor k s *
            kAryOracleComplexityCapital k A s w := by
        simp only [kAryOracleComplexityCapital, pow_succ]
        ac_rfl

/-- The scaled prefix mass is finite at every finite word,
even though its values may grow without bound with word length.
Mayordomo (2002), finite-capital requirement. -/
theorem kAryOracleComplexityCapital_finite
    (k : ℕ) (A : Set ℕ) (s : ℚ) (w : List (Fin k)) :
    kAryOracleComplexityCapital k A s w ≠ ⊤ := by
  have hscale :
      (kAryGaleFactor k s) ^ w.length < ⊤ := by
        simp [kAryGaleFactor]
  have hbound :
      kAryOracleComplexityCapital k A s w ≤
        (kAryGaleFactor k s) ^ w.length := by
    unfold kAryOracleComplexityCapital
    calc
      (kAryGaleFactor k s) ^ w.length *
          kAryOraclePrefixMass k A w ≤
        (kAryGaleFactor k s) ^ w.length * 1 :=
        mul_le_mul' le_rfl (kAryOraclePrefixMass_le_one k A w)
      _ = (kAryGaleFactor k s) ^ w.length := by simp
  exact (hbound.trans_lt hscale).ne

/-- The scaled a priori mass directly dominates the binary
exponential of s times k-ary information minus oracle complexity,
with multiplicative constant one.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
theorem kAryOracleComplexityCapital_lower
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ) (s : ℚ)
    (w : List (Fin k)) :
    (2 : ℝ≥0∞) ^
        ((s : ℝ) * (w.length : ℝ) *
          Real.logb 2 (k : ℝ) -
          (kAryWordComplexity k A w : ℝ)) ≤
      kAryOracleComplexityCapital k A s w := by
  calc
    (2 : ℝ≥0∞) ^
        ((s : ℝ) * (w.length : ℝ) *
          Real.logb 2 (k : ℝ) -
          (kAryWordComplexity k A w : ℝ)) =
        (kAryGaleFactor k s) ^ w.length *
          (2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k A w := by
            rw [kAryGaleFactor_pow_length k hk s w,
              ENNReal.rpow_sub _ _ (by norm_num) (by norm_num),
              ENNReal.rpow_natCast, div_eq_mul_inv, ENNReal.inv_pow]
    _ ≤ (kAryGaleFactor k s) ^ w.length *
          kAryOraclePrefixMass k A w :=
      mul_le_mul' le_rfl
        (kAryOraclePrefixMass_complexity_lower k A w)
    _ = kAryOracleComplexityCapital k A s w := rfl

/-- Relative lower semicomputability of the explicit scaled
prefix mass suffices for the complexity supergale premise.
This separates the effective enumeration problem from the
Kraft inequality and k-ary tree geometry.
Mayordomo (2002), constructive complexity supergale. -/
theorem kAryComplexityGaleAvailable_of_massSemicomputable
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (hlsc : ∀ (s : ℚ), 0 ≤ s →
      IsLowerSemicomputableIn A
        (fun w : List (Fin k) =>
          (kAryOracleComplexityCapital k A s w).toReal)) :
    KaryComplexityGaleAvailable k hk A := by
  intro s hs
  refine ⟨kAryOracleComplexityCapital k A s, ?_, ?_, ?_⟩
  · exact kAryOracleComplexityCapital_isSupergale k hk A s hs
  · exact ⟨kAryOracleComplexityCapital_finite k A s, hlsc s hs⟩
  · intro w
    exact kAryOracleComplexityCapital_lower k hk A s w

end

end Kolmogorov.PointToSet
