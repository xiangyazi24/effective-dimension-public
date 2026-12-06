/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.RelativeKaryMayordomo
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Billingsley constructive dimensions and weighted gales

A strictly positive probability vector on a finite alphabet determines
product cylinder weights and their Shannon information.  The weighted
gale equation is the local form of the cylinder-weight equation in
Lutz--Mayordomo (2008), Section 3.  Constructive dimensions are defined
from lower-semicomputable supergales, independently of complexity.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Topology BigOperators

noncomputable section

/-- A strictly positive real probability vector on a finite alphabet.
The real-valued coordinates are intentional: self-similar weights such
as c_i^d need not be rational.  Lutz--Mayordomo (2008), Section 3. -/
structure BillingsleyProbability (k : ℕ) where
  weight : Fin k → ℝ
  positive : ∀ a, 0 < weight a
  sum_eq_one : ∑ a, weight a = 1

/-- Relative computability of a real probability vector is kept separate
from the probability-vector structure.  Both the coordinates and their
negatives are lower semicomputable, which is the two-sided real
computability condition.  Lutz--Mayordomo (2008), Section 3. -/
def BillingsleyProbabilityComputableIn {k : ℕ}
    (A : Set ℕ) (π : BillingsleyProbability k) : Prop :=
  IsLowerSemicomputableIn A (fun a : Fin k => π.weight a) ∧
    IsLowerSemicomputableIn A (fun a : Fin k => -π.weight a)

/-- The product probability of a finite cylinder.
Lutz--Mayordomo (2008), Section 3. -/
def billingsleyCylinderWeight {k : ℕ}
    (π : BillingsleyProbability k) : List (Fin k) → ℝ
  | [] => 1
  | a :: w => π.weight a * billingsleyCylinderWeight π w

/-- Product cylinder weights are positive.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyCylinderWeight_pos {k : ℕ}
    (π : BillingsleyProbability k) (w : List (Fin k)) :
    0 < billingsleyCylinderWeight π w := by
  induction w with
  | nil =>
      simp [billingsleyCylinderWeight]
  | cons a w ih =>
      change 0 < π.weight a * billingsleyCylinderWeight π w
      exact mul_pos (π.positive a) ih

/-- Product cylinder weights multiply under concatenation.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyCylinderWeight_append {k : ℕ}
    (π : BillingsleyProbability k)
    (u v : List (Fin k)) :
    billingsleyCylinderWeight π (u ++ v) =
      billingsleyCylinderWeight π u *
        billingsleyCylinderWeight π v := by
  induction u with
  | nil =>
      simp [billingsleyCylinderWeight]
  | cons a u ih =>
      simp [billingsleyCylinderWeight, ih, mul_assoc]

/-- Shannon information of a finite word under the product
probability determined by π.  Lutz--Mayordomo (2008), Section 3. -/
noncomputable def billingsleyInformation {k : ℕ}
    (π : BillingsleyProbability k) (w : List (Fin k)) : ℝ :=
  -Real.logb 2 (billingsleyCylinderWeight π w)

/-- Shannon information is additive under concatenation.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyInformation_append {k : ℕ}
    (π : BillingsleyProbability k)
    (u v : List (Fin k)) :
    billingsleyInformation π (u ++ v) =
      billingsleyInformation π u + billingsleyInformation π v := by
  simp only [billingsleyInformation]
  rw [billingsleyCylinderWeight_append,
    Real.logb_mul
      (ne_of_gt (billingsleyCylinderWeight_pos π u))
      (ne_of_gt (billingsleyCylinderWeight_pos π v))]
  ring

private theorem billingsleyProbability_univ_nonempty {k : ℕ}
    (π : BillingsleyProbability k) :
    (Finset.univ : Finset (Fin k)).Nonempty := by
  classical
  by_contra h
  have hk0 : k = 0 := by
    by_contra hk0
    exact h ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, Finset.mem_univ _⟩
  subst k
  have h1 := π.sum_eq_one
  simp at h1

/-- The largest coordinate of a finite probability vector.
Lutz--Mayordomo (2008), Section 3. -/
noncomputable def billingsleyMaxProbability {k : ℕ}
    (π : BillingsleyProbability k) : ℝ :=
  Finset.univ.sup' (billingsleyProbability_univ_nonempty π) π.weight

/-- Every coordinate is bounded by the largest probability.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyProbability_weight_le_max {k : ℕ}
    (π : BillingsleyProbability k) (a : Fin k) :
    π.weight a ≤ billingsleyMaxProbability π := by
  change π.weight a ≤
    Finset.univ.sup' (billingsleyProbability_univ_nonempty π) π.weight
  exact Finset.le_sup' π.weight (Finset.mem_univ a)

/-- If the alphabet has at least two letters, every coordinate
of a strictly positive probability vector is strictly below one.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyProbability_weight_lt_one
    (k : ℕ) (hk : 2 ≤ k)
    (π : BillingsleyProbability k) (a : Fin k) :
    π.weight a < 1 := by
  have hcardUniv : (Finset.univ : Finset (Fin k)).card = k := by
    simp
  have hcardErase : 1 ≤ (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), hcardUniv]
    omega
  have hnonempty : (Finset.univ.erase a).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hother :
      0 < ∑ i ∈ Finset.univ.erase a, π.weight i := by
    apply Finset.sum_pos
    · intro i hi
      exact π.positive i
    · exact hnonempty
  have hsum :
      π.weight a + (∑ i ∈ Finset.univ.erase a, π.weight i) = 1 := by
    calc
      π.weight a + (∑ i ∈ Finset.univ.erase a, π.weight i) =
          ∑ i ∈ (Finset.univ : Finset (Fin k)), π.weight i :=
        Finset.add_sum_erase _ _ (Finset.mem_univ a)
      _ = 1 := π.sum_eq_one
  linarith

/-- The maximum coordinate is positive when the alphabet is nonempty.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyMaxProbability_pos
    (k : ℕ) (π : BillingsleyProbability k) (hk : 0 < k) :
    0 < billingsleyMaxProbability π := by
  have ha : Fin k := ⟨0, hk⟩
  exact (π.positive ha).trans_le
    (billingsleyProbability_weight_le_max π ha)

/-- The maximum coordinate is strictly below one on an alphabet
with at least two letters.  Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyMaxProbability_lt_one
    (k : ℕ) (hk : 2 ≤ k) (π : BillingsleyProbability k) :
    billingsleyMaxProbability π < 1 := by
  change Finset.univ.sup'
    (billingsleyProbability_univ_nonempty π) π.weight < 1
  exact (Finset.sup'_lt_iff
    (billingsleyProbability_univ_nonempty π)).2
      (fun a _ => billingsleyProbability_weight_lt_one k hk π a)

/-- The uniform positive information gained per symbol, namely
-log₂(max_a π(a)).  Lutz--Mayordomo (2008), Section 3. -/
noncomputable def billingsleyInformationSlope {k : ℕ}
    (π : BillingsleyProbability k) : ℝ :=
  -Real.logb 2 (billingsleyMaxProbability π)

/-- The information slope is positive for an alphabet with at least
two letters.  Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyInformationSlope_pos
    (k : ℕ) (hk : 2 ≤ k) (π : BillingsleyProbability k) :
    0 < billingsleyInformationSlope π := by
  have hmaxPos := billingsleyMaxProbability_pos k π (by omega)
  have hmaxLt := billingsleyMaxProbability_lt_one k hk π
  have hinv : 1 < (billingsleyMaxProbability π)⁻¹ :=
    (one_lt_inv₀ hmaxPos).2 hmaxLt
  have hlog :
      0 < Real.logb 2 (billingsleyMaxProbability π)⁻¹ := by
    unfold Real.logb
    exact div_pos (Real.log_pos hinv)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  unfold billingsleyInformationSlope
  rw [← Real.logb_inv (2 : ℝ) (billingsleyMaxProbability π)]
  exact hlog

/-- Every word cylinder has probability at most the largest
one-letter probability raised to its length.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyCylinderWeight_le_max_pow
    (k : ℕ) (π : BillingsleyProbability k) (hk : 0 < k)
    (w : List (Fin k)) :
    billingsleyCylinderWeight π w ≤
      billingsleyMaxProbability π ^ w.length := by
  induction w with
  | nil =>
      simp [billingsleyCylinderWeight]
  | cons a w ih =>
      change π.weight a * billingsleyCylinderWeight π w ≤
        billingsleyMaxProbability π ^ (w.length + 1)
      rw [pow_succ]
      calc
        π.weight a * billingsleyCylinderWeight π w ≤
            billingsleyMaxProbability π *
              billingsleyCylinderWeight π w :=
          mul_le_mul_of_nonneg_right
            (billingsleyProbability_weight_le_max π a)
            (le_of_lt (billingsleyCylinderWeight_pos π w))
        _ ≤ billingsleyMaxProbability π *
              billingsleyMaxProbability π ^ w.length :=
          mul_le_mul_of_nonneg_left ih
            (le_of_lt (billingsleyMaxProbability_pos k π hk))
        _ = billingsleyMaxProbability π ^ w.length *
              billingsleyMaxProbability π := by
          ring

/-- Shannon information grows at least linearly, with slope
-log₂(max_a π(a)).  Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyInformation_ge_slope_length
    {k : ℕ}
    (π : BillingsleyProbability k) (w : List (Fin k)) :
    billingsleyInformationSlope π * (w.length : ℝ) ≤
      billingsleyInformation π w := by
  induction w with
  | nil =>
      simp [billingsleyInformation, billingsleyCylinderWeight]
  | cons a w ih =>
      have hlog :
          Real.logb 2 (π.weight a) ≤
            Real.logb 2 (billingsleyMaxProbability π) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2)
          (π.positive a)
          (billingsleyProbability_weight_le_max π a)
      have hletter :
          billingsleyInformationSlope π ≤
            billingsleyInformation π [a] := by
        simpa [billingsleyInformationSlope, billingsleyInformation,
          billingsleyCylinderWeight] using (neg_le_neg hlog)
      calc
        billingsleyInformationSlope π * ((a :: w).length : ℝ) =
            billingsleyInformationSlope π +
              billingsleyInformationSlope π * (w.length : ℝ) := by
                simp
                ring
        _ ≤ billingsleyInformation π [a] +
              billingsleyInformation π w :=
          add_le_add hletter ih
        _ = billingsleyInformation π ([a] ++ w) :=
          (billingsleyInformation_append π [a] w).symm
        _ = billingsleyInformation π (a :: w) := rfl

/-- The weighted one-step capital factor π(a)^s in an
s-gale.  Lutz--Mayordomo (2008), Section 3. -/
noncomputable def billingsleyLetterFactor {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (a : Fin k) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((π.weight a) ^ (s : ℝ))

/-- A finite-root Billingsley s-supergale.  The local weighted
inequality is equivalent, by positivity of cylinder weights, to the
paper's cylinder-weight supergale inequality.  Lutz--Mayordomo (2008),
Section 3. -/
def BillingsleyIsSupergale {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞) : Prop :=
  0 ≤ s ∧ d [] < ⊤ ∧
    ∀ w : List (Fin k),
      (∑ a : Fin k, d (w ++ [a]) * billingsleyLetterFactor π s a) ≤
        d w

/-- An exact Billingsley s-gale has equality in the weighted
children equation.  Lutz--Mayordomo (2008), Section 3. -/
def BillingsleyIsGale {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞) : Prop :=
  BillingsleyIsSupergale π s d ∧
    ∀ w : List (Fin k),
      (∑ a : Fin k, d (w ++ [a]) * billingsleyLetterFactor π s a) =
        d w

/-- Every exact Billingsley gale is a Billingsley supergale.
Lutz--Mayordomo (2008), Section 3. -/
theorem BillingsleyIsGale.isSupergale
    {k : ℕ} {π : BillingsleyProbability k} {s : ℚ}
    {d : List (Fin k) → ℝ≥0∞}
    (h : BillingsleyIsGale π s d) :
    BillingsleyIsSupergale π s d :=
  h.1

/-- The lower-semicomputability condition for Billingsley capital,
using the same relative notion as the k-ary construction.
Lutz--Mayordomo (2008), Section 3. -/
abbrev BillingsleyConstructiveIn {k : ℕ}
    (A : Set ℕ) (d : List (Fin k) → ℝ≥0∞) : Prop :=
  KaryConstructiveIn k A d

/-- Ordinary unbounded-capital success along arbitrarily late
prefixes.  Lutz--Mayordomo (2008), Section 3. -/
abbrev BillingsleySucceeds {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) (T : KarySequence k) : Prop :=
  KarySucceeds d T

/-- Strong success along every sufficiently late prefix.
Lutz--Mayordomo (2008), Section 3. -/
abbrev BillingsleyStronglySucceeds {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) (T : KarySequence k) : Prop :=
  KaryStronglySucceeds d T

/-- Billingsley's constructive dimension, defined independently as
the infimum of exponents of relatively lower-semicomputable
Billingsley supergales succeeding on the sequence.
Lutz--Mayordomo (2008), Section 3. -/
noncomputable def billingsleyDimension {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ)
    (T : KarySequence k) : ℝ≥0∞ :=
  ⨅ s : ℚ, ⨅ (_ : 0 ≤ s),
    ⨅ (_ : ∃ d : List (Fin k) → ℝ≥0∞,
      BillingsleyIsSupergale π s d ∧
        BillingsleyConstructiveIn A d ∧
        BillingsleySucceeds d T),
      ENNReal.ofReal (s : ℝ)

/-- Billingsley's constructive strong dimension, defined using
strong success of relatively lower-semicomputable Billingsley
supergales.  Lutz--Mayordomo (2008), Section 3. -/
noncomputable def billingsleyStrongDimension {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ)
    (T : KarySequence k) : ℝ≥0∞ :=
  ⨅ s : ℚ, ⨅ (_ : 0 ≤ s),
    ⨅ (_ : ∃ d : List (Fin k) → ℝ≥0∞,
      BillingsleyIsSupergale π s d ∧
        BillingsleyConstructiveIn A d ∧
        BillingsleyStronglySucceeds d T),
      ENNReal.ofReal (s : ℝ)

/-- The uniform probability vector on a finite alphabet.
Lutz--Mayordomo (2008), Section 3. -/
noncomputable def billingsleyUniformProbability
    (k : ℕ) (hk : 2 ≤ k) : BillingsleyProbability k where
  weight := fun _ => (k : ℝ)⁻¹
  positive := by
    intro a
    positivity
  sum_eq_one := by
    have hkR : (k : ℝ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by omega)
    simp [Finset.sum_const, Fintype.card_fin, hkR]

private theorem billingsleyUniformFactor
    (k : ℕ) (hk : 2 ≤ k) (s : ℚ) (a : Fin k) :
    billingsleyLetterFactor (billingsleyUniformProbability k hk) s a =
      (kAryGaleFactor k s)⁻¹ := by
  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hpow :
      ((k : ℝ)⁻¹) ^ (s : ℝ) =
        ((k : ℝ) ^ (s : ℝ))⁻¹ :=
    Real.inv_rpow hkR.le _
  have hpos : 0 < (k : ℝ) ^ (s : ℝ) :=
    Real.rpow_pos_of_pos hkR _
  unfold billingsleyLetterFactor
  change ENNReal.ofReal (((k : ℝ)⁻¹) ^ (s : ℝ)) =
    (kAryGaleFactor k s)⁻¹
  rw [hpow, ENNReal.ofReal_inv_of_pos hpos]
  rfl

private theorem billingsleyUniformWeightedSum
    (k : ℕ) (hk : 2 ≤ k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞) (w : List (Fin k)) :
    (∑ a : Fin k,
      d (w ++ [a]) *
        billingsleyLetterFactor (billingsleyUniformProbability k hk) s a) =
      (kAryGaleFactor k s)⁻¹ *
        (∑ a : Fin k, d (w ++ [a])) := by
  simp_rw [billingsleyUniformFactor k hk s]
  calc
    (∑ a : Fin k,
        d (w ++ [a]) * (kAryGaleFactor k s)⁻¹) =
      ∑ a : Fin k,
        (kAryGaleFactor k s)⁻¹ * d (w ++ [a]) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact mul_comm _ _
    _ = (kAryGaleFactor k s)⁻¹ *
          (∑ a : Fin k, d (w ++ [a])) := by
          rw [Finset.mul_sum]

/-- Under the uniform probability vector, the weighted supergale
inequality is exactly the existing k-ary supergale inequality.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyIsSupergale_uniform_iff
    (k : ℕ) (hk : 2 ≤ k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞) :
    BillingsleyIsSupergale (billingsleyUniformProbability k hk) s d ↔
      KaryIsSupergale k hk s d := by
  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hKpos : 0 < kAryGaleFactor k s := by
    unfold kAryGaleFactor
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hkR _)
  have hK0 : kAryGaleFactor k s ≠ 0 := hKpos.ne'
  have hKtop : kAryGaleFactor k s ≠ ⊤ := by
    simp [kAryGaleFactor]
  have hq0 : (kAryGaleFactor k s)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr hKtop
  have hqtop : (kAryGaleFactor k s)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr hK0
  constructor
  · rintro ⟨hs, hroot, hchildren⟩
    refine ⟨hs, hroot, ?_⟩
    intro w
    have hweighted :
        (kAryGaleFactor k s)⁻¹ *
            (∑ a : Fin k, d (w ++ [a])) ≤ d w := by
      rw [← billingsleyUniformWeightedSum k hk s d w]
      exact hchildren w
    simpa using
      (ENNReal.mul_le_iff_le_inv hq0 hqtop).mp hweighted
  · rintro ⟨hs, hroot, hchildren⟩
    refine ⟨hs, hroot, ?_⟩
    intro w
    have hsum :
        (∑ a : Fin k, d (w ++ [a])) ≤
          ((kAryGaleFactor k s)⁻¹)⁻¹ * d w := by
      simpa using hchildren w
    have hweighted :=
      (ENNReal.mul_le_iff_le_inv hq0 hqtop).2 hsum
    rw [billingsleyUniformWeightedSum k hk s d w]
    exact hweighted

/-- Under the uniform probability vector, the exact weighted gale
equation is exactly the existing k-ary gale equation.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyIsGale_uniform_iff
    (k : ℕ) (hk : 2 ≤ k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞) :
    BillingsleyIsGale (billingsleyUniformProbability k hk) s d ↔
      KaryIsGale k hk s d := by
  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hKpos : 0 < kAryGaleFactor k s := by
    unfold kAryGaleFactor
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hkR _)
  have hK0 : kAryGaleFactor k s ≠ 0 := hKpos.ne'
  have hKtop : kAryGaleFactor k s ≠ ⊤ := by
    simp [kAryGaleFactor]
  constructor
  · rintro ⟨hsuper, heq⟩
    refine ⟨(billingsleyIsSupergale_uniform_iff k hk s d).1 hsuper, ?_⟩
    intro w
    have hweighted :
        (kAryGaleFactor k s)⁻¹ *
            (∑ a : Fin k, d (w ++ [a])) = d w := by
      simpa only [billingsleyUniformWeightedSum] using heq w
    calc
      (∑ a : Fin k, d (w ++ [a])) =
          kAryGaleFactor k s *
            ((kAryGaleFactor k s)⁻¹ *
              (∑ a : Fin k, d (w ++ [a]))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hK0 hKtop, one_mul]
      _ = kAryGaleFactor k s * d w := by
        rw [hweighted]
  · rintro ⟨hsuper, heq⟩
    refine ⟨(billingsleyIsSupergale_uniform_iff k hk s d).2 hsuper, ?_⟩
    intro w
    have hweighted :
        (kAryGaleFactor k s)⁻¹ *
            (∑ a : Fin k, d (w ++ [a])) = d w := by
      calc
        (kAryGaleFactor k s)⁻¹ *
            (∑ a : Fin k, d (w ++ [a])) =
          (kAryGaleFactor k s)⁻¹ *
            (kAryGaleFactor k s * d w) := by
              rw [heq w]
        _ = d w := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKtop, one_mul]
    calc
      (∑ a : Fin k,
          d (w ++ [a]) *
            billingsleyLetterFactor
              (billingsleyUniformProbability k hk) s a) =
        (kAryGaleFactor k s)⁻¹ *
          (∑ a : Fin k, d (w ++ [a])) :=
        billingsleyUniformWeightedSum k hk s d w
      _ = d w := hweighted

/-- For the uniform probability vector, Billingsley's constructive
dimension agrees with the existing k-ary constructive dimension.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyDimension_uniform_eq
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    billingsleyDimension (billingsleyUniformProbability k hk) A T =
      kAryConstructiveDimension k hk A T := by
  unfold billingsleyDimension kAryConstructiveDimension
  apply le_antisymm
  · refine le_iInf fun s => le_iInf fun hs => le_iInf fun hK => ?_
    rcases hK with ⟨d, hd, hc, hsuccess⟩
    exact iInf_le_of_le s
      (iInf_le_of_le hs
        (iInf_le _ ⟨d,
          (billingsleyIsSupergale_uniform_iff k hk s d).2 hd,
          hc, hsuccess⟩))
  · refine le_iInf fun s => le_iInf fun hs => le_iInf fun hB => ?_
    rcases hB with ⟨d, hd, hc, hsuccess⟩
    exact iInf_le_of_le s
      (iInf_le_of_le hs
        (iInf_le _ ⟨d,
          (billingsleyIsSupergale_uniform_iff k hk s d).1 hd,
          hc, hsuccess⟩))

/-- For the uniform probability vector, Billingsley's constructive
strong dimension agrees with the existing k-ary strong dimension.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyStrongDimension_uniform_eq
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    billingsleyStrongDimension (billingsleyUniformProbability k hk) A T =
      kAryConstructiveStrongDimension k hk A T := by
  unfold billingsleyStrongDimension kAryConstructiveStrongDimension
  apply le_antisymm
  · refine le_iInf fun s => le_iInf fun hs => le_iInf fun hK => ?_
    rcases hK with ⟨d, hd, hc, hsuccess⟩
    exact iInf_le_of_le s
      (iInf_le_of_le hs
        (iInf_le _ ⟨d,
          (billingsleyIsSupergale_uniform_iff k hk s d).2 hd,
          hc, hsuccess⟩))
  · refine le_iInf fun s => le_iInf fun hs => le_iInf fun hB => ?_
    rcases hB with ⟨d, hd, hc, hsuccess⟩
    exact iInf_le_of_le s
      (iInf_le_of_le hs
        (iInf_le _ ⟨d,
          (billingsleyIsSupergale_uniform_iff k hk s d).1 hd,
          hc, hsuccess⟩))

end

end Kolmogorov.PointToSet
