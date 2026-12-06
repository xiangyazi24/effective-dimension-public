/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyEquality
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.PointToSet.Dynamics.BowenBalls
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# Full relative Billingsley dimension

The oracle complexity-capital family has a path on which its
one-supergale remains bounded. Its complexity domination forces
the lower information-complexity rate of this path to be at least
one. A constant positive capital and the Kraft coding estimate
bound every upper information-complexity rate by one.

Lutz–Mayordomo (2008), Theorem 4.1 and Corollary 6.7.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal Topology BigOperators Computability

noncomputable section

/-- The one-letter factors of a Billingsley one-supergale sum
to one. Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyOneFactors_sum {k : ℕ}
    (π : BillingsleyProbability k) :
    (∑ a : Fin k, billingsleyLetterFactor π 1 a) = 1 := by
  simp only [billingsleyLetterFactor, Rat.cast_one, Real.rpow_one]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun a _ => (π.positive a).le), π.sum_eq_one, ENNReal.ofReal_one]

/-- A Billingsley one-supergale has an infinite path whose capital
never exceeds its initial capital.
Lutz–Mayordomo (2008), Section 3 and Corollary 6.7. -/
private theorem billingsleyOneSupergale_exists_bounded_sequence
    {k : ℕ} (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π 1 d) :
    ∃ T : KarySequence k, ∀ m : ℕ,
      d (kAryPrefix T m) ≤ d [] := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hstep (w : List (Fin k)) :
      ∃ a : Fin k, d (w ++ [a]) ≤ d w := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin k => d (w ++ [a])) hne
    refine ⟨a, ?_⟩
    calc
      d (w ++ [a]) =
          d (w ++ [a]) *
            (∑ b : Fin k, billingsleyLetterFactor π 1 b) := by
        rw [billingsleyOneFactors_sum, mul_one]
      _ = ∑ b : Fin k,
          d (w ++ [a]) * billingsleyLetterFactor π 1 b := by
        rw [Finset.mul_sum]
      _ ≤ ∑ b : Fin k,
          d (w ++ [b]) * billingsleyLetterFactor π 1 b := by
        apply Finset.sum_le_sum
        intro b hb
        exact mul_le_mul' (ha b hb) le_rfl
      _ ≤ d w := hd.2.2 w
  choose a ha using hstep
  let W : ℕ → List (Fin k) :=
    Nat.rec [] (fun _ w => w ++ [a w])
  let T : KarySequence k := fun m => a (W m)
  have hwords : ∀ m : ℕ, kAryPrefix T m = W m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [kAryPrefix_succ, ih]
  have hbound : ∀ m : ℕ, d (W m) ≤ d [] := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (ha (W m)).trans ih
  refine ⟨T, ?_⟩
  intro m
  rw [hwords m]
  exact hbound m

/-- Some sequence has lower oracle information-complexity rate
at least one. The bounded path of the complexity one-supergale
cannot have a strict asymptotic complexity saving.
Lutz–Mayordomo (2008), Theorem 4.1 and Corollary 6.7. -/
private theorem exists_sequence_billingsleyLowerComplexityRate_ge_one
    {k : ℕ} (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (O : Set ℕ)
    (hπc : IsComputableRealFamilyIn O
      (fun a : Fin k => π.weight a)) :
    ∃ T : KarySequence k,
      1 ≤ billingsleyLowerComplexityRate π O T := by
  have hπ :=
    billingsleyProbabilityComputableIn_of_computableRealFamily O π hπc
  obtain ⟨d, hd, _, hgain⟩ :=
    billingsleyComplexityCapitalFamily_of_computable
      π O hπ 1 (by norm_num)
  obtain ⟨T, hbound⟩ :=
    billingsleyOneSupergale_exists_bounded_sequence π hk d hd
  refine ⟨T, ?_⟩
  apply le_of_not_gt
  intro hlt
  have hfinite : billingsleyLowerComplexityRate π O T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hlt.le
  have hreal :
      (billingsleyLowerComplexityRate π O T).toReal < (1 : ℝ) := by
    have h :=
      (ENNReal.toReal_lt_toReal hfinite ENNReal.one_ne_top).mpr hlt
    simpa only [ENNReal.toReal_one] using h
  obtain ⟨q, hq, hqone⟩ := exists_rat_btwn hreal
  have hrate :
      billingsleyLowerComplexityRate π O T <
        ENNReal.ofReal (q : ℝ) := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hq
  have hsuccess :=
    billingsleySucceeds_of_complexity_gain π hk O T q 1
      (by simpa only [Rat.cast_one] using hqone) d hgain
      (billingsleyFrequently_complexity_below
        π hk O T (q : ℝ) hrate)
  obtain ⟨B, hB⟩ := ENNReal.exists_nat_gt (ne_of_lt hd.2.1)
  obtain ⟨m, _, hm⟩ := hsuccess B 0
  exact (not_le_of_gt hB) (hm.trans (hbound m))

/-- Constant capital two is a Billingsley one-supergale.
Lutz–Mayordomo (2008), Section 3 and Theorem 4.1. -/
private theorem billingsleyConstantTwo_isSupergale {k : ℕ}
    (π : BillingsleyProbability k) :
    BillingsleyIsSupergale π 1
      (fun _ : List (Fin k) => (2 : ℝ≥0∞)) := by
  classical
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro w
  rw [← Finset.mul_sum, billingsleyOneFactors_sum, mul_one]

/-- Constant capital two is constructive relative to every oracle.
Lutz–Mayordomo (2008), Section 3 and Theorem 4.1. -/
private theorem billingsleyConstantTwo_constructive {k : ℕ}
    (O : Set ℕ) :
    BillingsleyConstructiveIn O
      (fun _ : List (Fin k) => (2 : ℝ≥0∞)) := by
  have hq : Computable
      (fun _ : List (Fin k) × ℕ => (2 : ℚ)) :=
    Computable.const _
  have hqO := hq.computableIn (O := {charOracle O})
  have hconstant : IsComputableRealFamilyIn O
      (fun _ : List (Fin k) => (2 : ℝ)) := by
    refine ⟨fun _ => (2 : ℚ), hqO, ?_⟩
    intro w p
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ p := by positivity
    simp
  refine ⟨fun _ => by norm_num, ?_⟩
  have hlower := birkhoff_computableIn_gt O
    (fun _ : List (Fin k) => (2 : ℝ)) hconstant
  simpa [IsLowerSemicomputableIn] using hlower

/-- A uniform description constant and the self-delimiting
length code are negligible relative to Billingsley information.
Lutz–Mayordomo (2008), Theorem 4.1. -/
private theorem billingsleyLengthCost_eventually_small {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (T : KarySequence k) (c : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ((billingsleyLengthCode m).length : ℝ) + (c : ℝ) ≤
        ε * billingsleyInformation π (kAryPrefix T m) := by
  have _hC : 0 ≤ (c : ℝ) + 3 := by positivity
  have hSlope : 0 < billingsleyInformationSlope π :=
    billingsleyInformationSlope_pos k hk π
  have hδ : 0 < ε * billingsleyInformationSlope π :=
    mul_pos hε hSlope
  obtain ⟨N, hN⟩ :=
    eventually_logarithmic_precision_bound ((c : ℝ) + 3)
      (ε * billingsleyInformationSlope π) hδ
  refine ⟨N, ?_⟩
  intro m hm
  have hLog :
      Real.logb 2 (((m + 1 : ℕ) : ℝ)) ≤
        Real.logb 2 ((m : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    push_cast
    linarith
  have hLog0 : 0 ≤ Real.logb 2 ((m : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hRemain :
      0 ≤ ((c : ℝ) + 1) * Real.logb 2 ((m : ℝ) + 2) :=
    mul_nonneg (by positivity) hLog0
  have hLength := billingsleyLengthCode_length_le m
  have hBound :
      ((c : ℝ) + 3) * Real.logb 2 ((m : ℝ) + 2) +
          ((c : ℝ) + 3) ≤
        (ε * billingsleyInformationSlope π) * (m : ℝ) :=
    hN m hm
  have hSlopeBound :
      billingsleyInformationSlope π * (m : ℝ) ≤
        billingsleyInformation π (kAryPrefix T m) := by
    simpa only [kAryPrefix_length] using
      (billingsleyInformation_ge_slope_length π (kAryPrefix T m))
  calc
    ((billingsleyLengthCode m).length : ℝ) + (c : ℝ) ≤
        ((c : ℝ) + 3) * Real.logb 2 ((m : ℝ) + 2) +
          ((c : ℝ) + 3) := by
      nlinarith only [hLength, hLog, hLog0, hRemain]
    _ ≤ (ε * billingsleyInformationSlope π) * (m : ℝ) := hBound
    _ = ε * (billingsleyInformationSlope π * (m : ℝ)) := by ring
    _ ≤ ε * billingsleyInformation π (kAryPrefix T m) :=
      mul_le_mul_of_nonneg_left hSlopeBound hε.le

/-- Relative strong Billingsley dimension is at most one for an
oracle-computable positive probability vector.
Lutz–Mayordomo (2008), Theorem 4.1 and Corollary 6.7. -/
theorem billingsleyStrongDimension_le_one {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (O : Set ℕ) (T : KarySequence k)
    (hπc : IsComputableRealFamilyIn O
      (fun a : Fin k => π.weight a)) :
    billingsleyStrongDimension π O T ≤ 1 := by
  rw [billingsleyStrongDimension_eq_upperComplexityRate π hk O T hπc]
  obtain ⟨c, hcode⟩ :=
    billingsleyLargeCapital_complexity_bound π O 1 (by norm_num)
      (fun _ : List (Fin k) => (2 : ℝ≥0∞))
      (billingsleyConstantTwo_isSupergale π)
      (billingsleyConstantTwo_constructive O) hπc
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hytop : y = ⊤
  · simp [hytop]
  have hyreal : (1 : ℝ) < y.toReal := by
    have h :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hytop).mpr hy
    simpa only [ENNReal.toReal_one] using h
  have hε : 0 < (y.toReal - 1) / 2 := by
    linarith only [hyreal]
  obtain ⟨N, hN⟩ :=
    billingsleyLengthCost_eventually_small
      π hk T c ((y.toReal - 1) / 2) hε
  have hsmall : ∀ᶠ m : ℕ in atTop,
      billingsleyComplexityRate π O T m ≤
        ENNReal.ofReal (1 + (y.toReal - 1) / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with m hm
    have hmN : N ≤ m := (le_max_left N 1).trans hm
    have hmpos : 0 < m := by omega
    have hK := hcode (kAryPrefix T m) (by norm_num)
    simp only [Rat.cast_one, one_mul, kAryPrefix_length] at hK
    have hcost := hN m hmN
    have hI : 0 < billingsleyInformation π (kAryPrefix T m) :=
      billingsleyInformation_prefix_pos π hk T m hmpos
    rw [billingsleyComplexityRate_eq_ofReal_div π hk O T m hmpos]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hI).2
    nlinarith only [hK, hcost]
  have hlim :
      billingsleyUpperComplexityRate π O T ≤
        ENNReal.ofReal (1 + (y.toReal - 1) / 2) :=
    Filter.limsup_le_of_le (by isBoundedDefault) hsmall
  refine hlim.trans ?_
  exact (ENNReal.ofReal_le_iff_le_toReal hytop).2 (by linarith only [hyreal])

/-- Lower Billingsley dimension does not exceed strong Billingsley
dimension. Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyDimension_le_strongDimension {k : ℕ}
    (π : BillingsleyProbability k) (O : Set ℕ)
    (T : KarySequence k) :
    billingsleyDimension π O T ≤
      billingsleyStrongDimension π O T := by
  unfold billingsleyStrongDimension
  refine le_iInf fun s => le_iInf fun _ => le_iInf fun hex => ?_
  obtain ⟨d, hd, hc, hsuc⟩ := hex
  exact billingsleyDimension_le_of_witness π O T s d hd hc hsuc.succeeds

/-- The full symbolic space contains a sequence whose lower and
strong Billingsley dimensions are both one relative to the given
oracle. Lutz–Mayordomo (2008), Corollary 6.7, symbolic-space step. -/
theorem exists_sequence_billingsleyDimension_eq_one {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k) (O : Set ℕ)
    (hπc : IsComputableRealFamilyIn O
      (fun a : Fin k => π.weight a)) :
    ∃ T : KarySequence k,
      billingsleyDimension π O T = 1 ∧
        billingsleyStrongDimension π O T = 1 := by
  obtain ⟨T, hT⟩ :=
    exists_sequence_billingsleyLowerComplexityRate_ge_one π hk O hπc
  have hLower : (1 : ℝ≥0∞) ≤ billingsleyDimension π O T :=
    hT.trans (billingsleyLowerComplexityRate_le_dimension π hk O T hπc)
  have hUpper : billingsleyStrongDimension π O T ≤ 1 :=
    billingsleyStrongDimension_le_one π hk O T hπc
  have hCompare :
      billingsleyDimension π O T ≤ billingsleyStrongDimension π O T :=
    billingsleyDimension_le_strongDimension π O T
  exact ⟨T, le_antisymm (hCompare.trans hUpper) hLower,
    le_antisymm hUpper (hLower.trans hCompare)⟩

end

end Kolmogorov.PointToSet
