/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyCapitalLowerCuts
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Billingsley lower-semicomputable complexity capital

Finite-word occurrence counts and finite products realize the
lower-semicomputable Billingsley capital.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3 and Theorem 4.1.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Topology BigOperators

noncomputable section

/-- The number of occurrences of a letter in a word, in a form suitable
for primitive-recursive evaluation. Mayordomo (2002), finite words. -/
private def billingsleyLetterCount {k : ℕ}
    (a : Fin k) (w : List (Fin k)) : ℕ :=
  w.foldr (fun b n => if b = a then n + 1 else n) 0

/-- The letter occurrence count is computable.
Mayordomo (2002), finite-word coding. -/
private theorem billingsleyLetterCount_computable {k : ℕ}
    (a : Fin k) :
    Computable (fun w : List (Fin k) => billingsleyLetterCount a w) := by
  have hEq : PrimrecPred
      (fun p : List (Fin k) × (Fin k × ℕ) => p.2.1 = a) :=
    PrimrecRel.comp Primrec.eq
      (Primrec.fst.comp Primrec.snd) (Primrec.const a)
  have hsucc : Primrec
      (fun p : List (Fin k) × (Fin k × ℕ) => p.2.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have hkeep : Primrec
      (fun p : List (Fin k) × (Fin k × ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hstep : Primrec₂
      (fun (_ : List (Fin k)) (p : Fin k × ℕ) =>
        if p.1 = a then p.2 + 1 else p.2) := by
    have h : Primrec
        (fun p : List (Fin k) × (Fin k × ℕ) =>
          if p.2.1 = a then p.2.2 + 1 else p.2.2) :=
      Primrec.ite hEq hsucc hkeep
    exact h.to₂
  have hfold : Primrec
      (fun w : List (Fin k) =>
        w.foldr (fun b n => if b = a then n + 1 else n) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) hstep
  exact hfold.to_comp.of_eq fun _ => rfl

/-- Adding a letter increments exactly its own occurrence count.
Mayordomo (2002), finite words. -/
private theorem billingsleyLetterCount_cons {k : ℕ}
    (a b : Fin k) (w : List (Fin k)) :
    billingsleyLetterCount a (b :: w) =
      billingsleyLetterCount a w + if b = a then 1 else 0 := by
  change (if b = a then billingsleyLetterCount a w + 1
    else billingsleyLetterCount a w) =
      billingsleyLetterCount a w + if b = a then 1 else 0
  by_cases h : b = a <;> simp [h]

/-- The product along a word equals the product over letters of their
powers by occurrence count. Mayordomo (2002), finite words. -/
private theorem billingsleyListProduct_count {k : ℕ}
    (f : Fin k → ℝ) (w : List (Fin k)) :
    (w.map f).prod =
      ∏ a : Fin k, f a ^ billingsleyLetterCount a w := by
  classical
  induction w with
  | nil =>
      simp [billingsleyLetterCount]
  | cons b w ih =>
      rw [List.map_cons, List.prod_cons, ih]
      have hcount (a : Fin k) :
          billingsleyLetterCount a (b :: w) =
            billingsleyLetterCount a w + if b = a then 1 else 0 :=
        billingsleyLetterCount_cons a b w
      have hprod :
          (∏ a : Fin k, f a ^ billingsleyLetterCount a (b :: w)) =
            (∏ a : Fin k, f a ^ billingsleyLetterCount a w) * f b := by
        calc
          (∏ a : Fin k, f a ^ billingsleyLetterCount a (b :: w)) =
              ∏ a : Fin k,
                (f a ^ billingsleyLetterCount a w) *
                  (f a ^ (if b = a then 1 else 0)) := by
                    apply Finset.prod_congr rfl
                    intro a ha
                    rw [hcount a, pow_add]
          _ = (∏ a : Fin k, f a ^ billingsleyLetterCount a w) *
                (∏ a : Fin k, f a ^ (if b = a then 1 else 0)) := by
                  rw [Finset.prod_mul_distrib]
          _ = (∏ a : Fin k, f a ^ billingsleyLetterCount a w) * f b := by
                congr 1
                have hsingle :
                    (∏ a : Fin k, f a ^ (if b = a then 1 else 0)) = f b := by
                  calc
                    (∏ a : Fin k, f a ^ (if b = a then 1 else 0)) =
                        ∏ a : Fin k, if a = b then f b else 1 := by
                          apply Finset.prod_congr rfl
                          intro a ha
                          by_cases h : a = b
                          · subst a; simp
                          · have hne : b ≠ a := Ne.symm h
                            simp [h, hne]
                    _ = f b := by
                      rw [Finset.prod_eq_single b]
                      · simp
                      · intro a ha hne
                        have hne' : b ≠ a := Ne.symm hne
                        simp [hne]
                      · simp
                exact hsingle
      calc
        (f b) * (∏ a : Fin k, f a ^ billingsleyLetterCount a w) =
            (∏ a : Fin k, f a ^ billingsleyLetterCount a w) * f b := by
              ring
        _ = ∏ a : Fin k, f a ^ billingsleyLetterCount a (b :: w) :=
          hprod.symm

/-- A constant positive letter factor raised to its computable
occurrence count remains lower semicomputable on finite words.
Lutz–Mayordomo (2008), Section 3; Mayordomo (2002). -/
private theorem billingsleyLetterPower_lowerSemicomputable {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (A : Set ℕ)
    (hletter : IsLowerSemicomputableIn A
      (fun b : Fin k => π.weight b ^ (-(s : ℝ))))
    (a : Fin k) :
    IsLowerSemicomputableIn A
      (fun w : List (Fin k) =>
        (π.weight a ^ (-(s : ℝ))) ^
          billingsleyLetterCount a w) := by
  have hconstant : IsLowerSemicomputableIn A
      (fun _ : List (Fin k) => π.weight a ^ (-(s : ℝ))) := by
    change IsREIn A (fun aq : Fin k × ℚ =>
      (aq.2 : ℝ) < π.weight aq.1 ^ (-(s : ℝ))) at hletter
    change IsREIn A (fun wq : List (Fin k) × ℚ =>
      (wq.2 : ℝ) < π.weight a ^ (-(s : ℝ)))
    have hWordQ : ComputableIn {charOracle A}
        (fun wq : List (Fin k) × ℚ => wq.2) :=
      ComputableIn.snd
    have hargs : ComputableIn {charOracle A}
        (fun wq : List (Fin k) × ℚ => (a, wq.2)) := by
      have h := (ComputableIn.const a).pair hWordQ
      exact h.of_eq (fun _ => rfl)
    exact IsREIn.comp hletter hargs
  exact billingsleyLowerSemicomputable_natPow A hconstant
    (fun _ => Real.rpow_pos_of_pos (π.positive a) _)
    (billingsleyLetterCount a)
    (billingsleyLetterCount_computable a)

/-- The real reciprocal cylinder scale, expressed as a finite product
over the alphabet. Lutz–Mayordomo (2008), Section 3. -/
private def billingsleyRealScale {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (w : List (Fin k)) : ℝ :=
  ∏ a : Fin k,
    (π.weight a ^ (-(s : ℝ))) ^ billingsleyLetterCount a w

/-- The finite-product expression for the real scale agrees with its
letter-by-letter expression. Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyRealScale_eq_listProduct {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (w : List (Fin k)) :
    billingsleyRealScale π s w =
      (w.map fun a => π.weight a ^ (-(s : ℝ))).prod := by
  unfold billingsleyRealScale
  exact (billingsleyListProduct_count
    (fun a => π.weight a ^ (-(s : ℝ))) w).symm

/-- The real reciprocal cylinder scale is positive.
Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyRealScale_pos {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (w : List (Fin k)) :
    0 < billingsleyRealScale π s w := by
  unfold billingsleyRealScale
  apply Finset.prod_pos
  intro a ha
  exact pow_pos (Real.rpow_pos_of_pos (π.positive a) _) _

/-- The reciprocal of a one-letter Billingsley factor has the expected
real value. Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyLetterFactor_inv_toReal {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (a : Fin k) :
    ((billingsleyLetterFactor π s a)⁻¹).toReal =
      π.weight a ^ (-(s : ℝ)) := by
  rw [ENNReal.toReal_inv, billingsleyLetterFactor]
  rw [ENNReal.toReal_ofReal
    (le_of_lt (Real.rpow_pos_of_pos (π.positive a) _))]
  rw [← Real.rpow_neg (le_of_lt (π.positive a))]

/-- The real reciprocal cylinder scale is the real-valued form of the
ENNReal scale used in the capital. Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyComplexityScale_toReal {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (w : List (Fin k)) :
    (billingsleyComplexityScale π s w).toReal =
      billingsleyRealScale π s w := by
  rw [billingsleyRealScale_eq_listProduct]
  induction w with
  | nil =>
      simp [billingsleyComplexityScale]
  | cons a w ih =>
      change
        ((billingsleyLetterFactor π s a)⁻¹ *
          billingsleyComplexityScale π s w).toReal =
          π.weight a ^ (-(s : ℝ)) *
            (w.map fun b => π.weight b ^ (-(s : ℝ))).prod
      rw [ENNReal.toReal_mul,
        billingsleyLetterFactor_inv_toReal, ih]

/-- The real reciprocal cylinder scale is lower semicomputable.
Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyRealScale_lowerSemicomputable {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (A : Set ℕ)
    (hletter : IsLowerSemicomputableIn A
      (fun a : Fin k => π.weight a ^ (-(s : ℝ)))) :
    IsLowerSemicomputableIn A (billingsleyRealScale π s) := by
  unfold billingsleyRealScale
  exact billingsleyLowerSemicomputable_finsetProd A Finset.univ
    (fun a w => (π.weight a ^ (-(s : ℝ))) ^ billingsleyLetterCount a w)
    (fun a ha =>
      billingsleyLetterPower_lowerSemicomputable π s A hletter a)
    (fun a ha w =>
      pow_pos (Real.rpow_pos_of_pos (π.positive a) _) _)

/-- Oracle prefix mass is lower semicomputable, by specializing the
uniform k-ary complexity-capital theorem to exponent zero.
Mayordomo (2002), relative a priori probability. -/
private theorem kAryOraclePrefixMass_lowerSemicomputable
    (k : ℕ) (A : Set ℕ) :
    IsLowerSemicomputableIn A
      (fun w : List (Fin k) => (kAryOraclePrefixMass k A w).toReal) := by
  have h := kAryOracleComplexityCapital_lowerSemicomputable
    k A 0 (by norm_num)
  have heq :
      (fun w : List (Fin k) =>
        (kAryOracleComplexityCapital k A 0 w).toReal) =
      (fun w : List (Fin k) =>
        (kAryOraclePrefixMass k A w).toReal) := by
    funext w
    simp [kAryOracleComplexityCapital, kAryGaleFactor]
  rw [heq] at h
  exact h

/-- The Billingsley-weighted oracle prefix-mass capital is finite and
lower semicomputable relative to its oracle. It is therefore an
admissible capital in the Billingsley constructive dimension.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3 and Theorem 4.1. -/
theorem billingsleyComplexityCapital_lowerSemicomputable {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (hs : 0 ≤ s)
    (A : Set ℕ) (hπ : BillingsleyProbabilityComputableIn A π) :
    BillingsleyConstructiveIn A (billingsleyComplexityCapital π s A) := by
  refine ⟨billingsleyComplexityCapital_ne_top π s A, ?_⟩
  have hletter := billingsleyLetterScale_lowerSemicomputable
    π s A hs hπ.2
  have hscale := billingsleyRealScale_lowerSemicomputable
    π s A hletter
  have hmass := kAryOraclePrefixMass_lowerSemicomputable k A
  have hproduct := billingsleyLowerSemicomputable_mul A hscale hmass
    (billingsleyRealScale_pos π s)
    (fun w => ENNReal.toReal_nonneg)
  have heq :
      (fun w : List (Fin k) =>
        (billingsleyComplexityCapital π s A w).toReal) =
      (fun w : List (Fin k) =>
        billingsleyRealScale π s w *
          (kAryOraclePrefixMass k A w).toReal) := by
    funext w
    simp [billingsleyComplexityCapital, ENNReal.toReal_mul,
      billingsleyComplexityScale_toReal]
  rw [heq]
  exact hproduct

end

end Kolmogorov.PointToSet
