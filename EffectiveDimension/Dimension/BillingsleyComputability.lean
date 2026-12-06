/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyGale
import EffectiveDimension.Dimension.BillingsleyCapitalLowerCuts
import EffectiveDimension.Dimension.BillingsleyCodingEffective
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.Entropy.Codes.Alphabet
import KolmogorovMathlib.Interface.ComputableReals.LowerSemicomputableReals
import KolmogorovMathlib.Oracle.Universal.Enumeration
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

open Kolmogorov
open Classical
open scoped ENNReal

/-- Rational exponentiation with a natural exponent is computable.
Mayordomo (2002), rational arithmetic. -/
private theorem billingsleyRatPow_computable :
    Computable (fun p : ℚ × ℕ => p.1 ^ p.2) := by
  let step : ℚ × ℕ → ℕ × ℚ → ℚ := fun z q => q.2 * z.1
  have hstep : Computable (fun p : (ℚ × ℕ) × (ℕ × ℚ) => p.2.2 * p.1.1) :=
    computable₂_ratMul.comp
      (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)
  have hrec := Computable.nat_rec (h := step) Computable.snd
    (Computable.const 1) hstep.to₂
  exact hrec.of_eq fun p => by
    induction p.2 with
    | zero => simp [step]
    | succ n ih => simp [step, ih, pow_succ, mul_comm]

/-- The cast of a nonnegative rational is its numerator divided by its
positive denominator.
Mayordomo (2002), rational arithmetic. -/
private theorem billingsleyRatCast (s : ℚ) (hs : 0 ≤ s) :
    (s : ℝ) =
      ((s.num.toNat : ℕ) : ℝ) / (s.den : ℝ) := by
  have hn : (0 : ℤ) ≤ s.num := Rat.num_nonneg.mpr hs
  have heq : ((s.num.toNat : ℕ) : ℤ) = s.num :=
    Int.toNat_of_nonneg hn
  calc
    (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
    _ = ((s.num.toNat : ℕ) : ℝ) / (s.den : ℝ) := by
      simpa only [Int.cast_natCast] using
        (congrArg
          (fun z : ℤ => (z : ℝ) / (s.den : ℝ)) heq).symm

/-- The fixed-width binary encoding of a word over Fin k is computable.
SUV Sections 7.1 and 7.3, pp. 213 and 226. -/
theorem wordBits_computable (k : ℕ) : Computable (wordBits (Fin k)) := by
  have hcode : Primrec (alphabetCode (Fin k)) :=
    Primrec.dom_finite (alphabetCode (Fin k))
  have hcode₂ : Primrec₂ (fun (_ : List (Fin k)) (a : Fin k) => alphabetCode (Fin k) a) :=
    hcode.comp₂ Primrec₂.right
  have hflat := Primrec.list_flatMap Primrec.id hcode₂
  exact hflat.to_comp.of_eq fun w => rfl

/-- The rational dyadic precision 2⁻ᵖ is computable.
SUV Section 3.2, dyadic rational precision. -/
private lemma computable_inv_two_pow :
    Computable (fun p : ℕ => (2 : ℚ)⁻¹ ^ p) := by
  have h :=
    billingsleyRatPow_computable.comp
      ((Computable.const ((2 : ℚ)⁻¹)).pair Computable.id)
  exact h.of_eq fun p => by simp

/-- A computable real family on a finite alphabet has enumerable lower
cuts for both its coordinates and their negatives.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyProbabilityComputableIn_of_computableRealFamily
    {k : ℕ} (A : Set ℕ) (π : BillingsleyProbability k)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    BillingsleyProbabilityComputableIn A π := by
  change
    IsREIn A (fun aq : Fin k × ℚ => (aq.2 : ℝ) < π.weight aq.1) ∧
      IsREIn A (fun aq : Fin k × ℚ => (aq.2 : ℝ) < -π.weight aq.1)
  constructor
  · exact birkhoff_computableIn_gt A π.weight hπc
  · rcases hπc with ⟨approx, happrox, herr⟩
    have hnegApprox : ComputableIn {charOracle A}
        (fun z : Fin k × ℕ => -approx z) := by
      have h := ComputableReals.computable_ratNeg.computableIn.comp happrox
      exact h.of_eq fun _ => rfl
    have hneg : IsComputableRealFamilyIn A
        (fun a : Fin k => -π.weight a) := by
      refine ⟨fun z => -approx z, hnegApprox, ?_⟩
      intro a p
      have hEq :
          -((approx (a, p) : ℚ) : ℝ) - (-π.weight a) =
            -(((approx (a, p) : ℚ) : ℝ) - π.weight a) := by
        ring
      simpa only [Rat.cast_neg, hEq, abs_neg] using herr a p
    exact birkhoff_computableIn_gt A (fun a : Fin k => -π.weight a) hneg

/-- A strictly positive finite probability vector has one positive rational lower bound
for all coordinates.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyProbability_exists_positive_rational_lower_bound
    {k : ℕ} (π : BillingsleyProbability k) :
    ∃ c : ℚ, 0 < c ∧ ∀ a, (c : ℝ) < π.weight a := by
  have hk : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    simpa using π.sum_eq_one
  have hnonempty : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hnonempty π.weight
  have hmpos : 0 < m := by
    obtain ⟨a, ha, hma⟩ :=
      Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin k)))
        hnonempty π.weight
    have hma' : m = π.weight a := by
      simpa [m] using hma
    rw [hma']
    exact π.positive a
  obtain ⟨c, hc, hcm⟩ := exists_rat_btwn hmpos
  have hcq : 0 < c := by exact_mod_cast hc
  refine ⟨c, hcq, ?_⟩
  intro a
  have hma : m ≤ π.weight a := by
    exact Finset.inf'_le π.weight (Finset.mem_univ a)
  exact hcm.trans_le hma

/-- Uniform rational positivity can be read from one sufficiently accurate
computable approximation, using finiteness of the alphabet.
Lutz--Mayordomo (2008), Section 3. -/
private theorem billingsleyProbability_exists_positive_rational_lower_bound_of_computableRealFamily
    {k : ℕ} (A : Set ℕ) (π : BillingsleyProbability k)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    ∃ c : ℚ, 0 < c ∧ ∀ a, (c : ℝ) < π.weight a := by
  rcases hπc with ⟨approx, _, hApprox⟩
  have hk : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    simpa using π.sum_eq_one
  have hnonempty : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hnonempty π.weight
  have hmpos : 0 < m := by
    obtain ⟨a, ha, hma⟩ :=
      Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin k)))
        hnonempty π.weight
    have hma' : m = π.weight a := by
      simpa [m] using hma
    rw [hma']
    exact π.positive a
  obtain ⟨p, hp⟩ := exists_two_mul_inv_two_pow_lt m hmpos
  let eps : ℚ := (2 : ℚ)⁻¹ ^ p
  have heps : (eps : ℝ) = (2 : ℝ)⁻¹ ^ p := by
    simp [eps]
  have htwoeps : (2 : ℝ) * (eps : ℝ) < m := by
    rw [heps]
    simpa [inv_pow] using hp
  have happroxLower (a : Fin k) :
      m - 2 * (eps : ℝ) <
        ((approx (a, p) : ℚ) : ℝ) - (eps : ℝ) := by
    have hmle : m ≤ π.weight a :=
      Finset.inf'_le π.weight (Finset.mem_univ a)
    have herrLo :
        -((eps : ℝ)) <
          ((approx (a, p) : ℚ) : ℝ) - π.weight a := by
      simpa only [heps] using (abs_lt.mp (hApprox a p)).1
    linarith
  have happroxPos (a : Fin k) :
      0 < ((approx (a, p) - eps : ℚ) : ℝ) := by
    have hbase : 0 < m - 2 * (eps : ℝ) := by
      linarith [htwoeps]
    have hreal :
        0 < ((approx (a, p) : ℚ) : ℝ) - (eps : ℝ) :=
      lt_trans hbase (happroxLower a)
    simpa only [Rat.cast_sub] using hreal
  let lowerApprox : Fin k → ℝ :=
    fun a => ((approx (a, p) - eps : ℚ) : ℝ)
  let m' : ℝ := Finset.univ.inf' hnonempty lowerApprox
  have hm'pos : 0 < m' := by
    obtain ⟨a, ha, hma⟩ :=
      Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin k)))
        hnonempty lowerApprox
    have hma' : m' = lowerApprox a := by
      simpa [m'] using hma
    rw [hma']
    exact happroxPos a
  obtain ⟨c, hc, hcm⟩ := exists_rat_btwn hm'pos
  have hcq : 0 < c := by exact_mod_cast hc
  refine ⟨c, hcq, ?_⟩
  intro a
  have hmle : m' ≤ lowerApprox a :=
    Finset.inf'_le lowerApprox (Finset.mem_univ a)
  have herrHi :
      ((approx (a, p) : ℚ) : ℝ) - π.weight a < (eps : ℝ) := by
    simpa [heps] using (abs_lt.mp (hApprox a p)).2
  have happroxBelow : lowerApprox a < π.weight a := by
    dsimp [lowerApprox]
    rw [Rat.cast_sub]
    linarith
  exact lt_trans hcm (lt_of_le_of_lt hmle happroxBelow)

/-- The rational predicate for a strict upper cut of 2 to a rational exponent is computable.
Lutz--Mayordomo (2008), Section 3. -/
def billingsleyTwoNegPowCut (q r : ℚ) : Prop :=
  if q < 0 then
    (2 : ℚ) ^ (-q).num.toNat < r ^ q.den
  else
    1 < r ^ q.den * (2 : ℚ) ^ q.num.toNat

/-- The rational predicate for a strict upper cut of 2 to a rational exponent is computable.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyTwoNegPowCut_computable :
    Computable (fun z : ℚ × ℚ =>
      decide (billingsleyTwoNegPowCut z.1 z.2)) := by
  have hden := computable_ratDen.comp
    (Computable.fst : Computable (fun z : ℚ × ℚ => z.1))
  have hnum := computable_ratNum.comp
    (Computable.fst : Computable (fun z : ℚ × ℚ => z.1))
  have hnumNat :=
    ComputableReals.primrec_intToNat.to_comp.comp hnum
  have hnegQ :=
    ComputableReals.computable_ratNeg.comp
      (Computable.fst : Computable (fun z : ℚ × ℚ => z.1))
  have hnegNum := computable_ratNum.comp hnegQ
  have hnegNumNat :=
    ComputableReals.primrec_intToNat.to_comp.comp hnegNum
  have hLargs :=
    (Computable.snd : Computable (fun z : ℚ × ℚ => z.2)).pair hden
  have hLpow := billingsleyRatPow_computable.comp hLargs
  have hTwoArgs := (Computable.const (2 : ℚ)).pair hnumNat
  have hTwoPow := billingsleyRatPow_computable.comp hTwoArgs
  have hNegTwoArgs := (Computable.const (2 : ℚ)).pair hnegNumNat
  have hNegTwoPow := billingsleyRatPow_computable.comp hNegTwoArgs
  have hPosMul := computable₂_ratMul.comp hLpow hTwoPow
  have hPosLt := computable₂_ratLt.comp
    (Computable.const (1 : ℚ)) hPosMul
  have hNegLt := computable₂_ratLt.comp hNegTwoPow hLpow
  have hSign := computable₂_ratLt.comp
    (Computable.fst : Computable (fun z : ℚ × ℚ => z.1))
    (Computable.const (0 : ℚ))
  have h := Computable.cond hSign hNegLt hPosLt
  exact h.of_eq fun z => by simp [billingsleyTwoNegPowCut]

/-- The rational comparison is equivalent to the real strict upper cut of 2 to a rational exponent.
Lutz--Mayordomo (2008), Section 3. -/
theorem billingsleyTwoNegPowCut_iff
    {q r : ℚ} (hr : 0 < r) :
    billingsleyTwoNegPowCut q r ↔
      (2 : ℝ) ^ (-(q : ℝ)) < (r : ℝ) := by
  by_cases hq : q < 0
  · rw [billingsleyTwoNegPowCut, ite_eq_left hq]
    have hqneg : 0 ≤ -q := by linarith
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hdR : 0 < (q.den : ℝ) := by
      exact_mod_cast q.den_pos
    have hexp :
        (-(q : ℝ)) * (q.den : ℝ) =
          (((-q).num.toNat : ℕ) : ℝ) := by
      have hcast := billingsleyRatCast (-q) hqneg
      have hmul :
          ((-q : ℚ) : ℝ) * ((-q).den : ℝ) =
            (((-q).num.toNat : ℕ) : ℝ) := by
        rw [hcast]
        field_simp
      simpa using hmul
    have hpow :
        ((2 : ℝ) ^ (-(q : ℝ))) ^ q.den =
          (2 : ℝ) ^ ((-q).num.toNat : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        hexp, Real.rpow_natCast]
    have hroot :
        ((2 : ℝ) ^ (-(q : ℝ)) < (r : ℝ)) ↔
          ((2 : ℝ) ^ (-(q : ℝ))) ^ q.den < (r : ℝ) ^ q.den := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      exact
        (Real.rpow_lt_rpow_iff
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
          (le_of_lt hrR) hdR).symm
    have hpoly :
        (2 : ℝ) ^ ((-q).num.toNat : ℕ) < (r : ℝ) ^ q.den ↔
          (2 : ℚ) ^ (-q).num.toNat < r ^ q.den := by
      constructor <;> intro h <;> exact_mod_cast h
    rw [hroot, hpow, hpoly]
  · have hq0 : 0 ≤ q := le_of_not_gt hq
    rw [billingsleyTwoNegPowCut, ite_eq_right hq]
    have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq0
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hdR : 0 < (q.den : ℝ) := by
      exact_mod_cast q.den_pos
    have hexp :
        (-(q : ℝ)) * (q.den : ℝ) =
          -((q.num.toNat : ℕ) : ℝ) := by
      rw [billingsleyRatCast q hq0]
      field_simp
    have hpow :
        ((2 : ℝ) ^ (-(q : ℝ))) ^ q.den =
          ((2 : ℝ) ^ (q.num.toNat : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast]
    have hroot :
        ((2 : ℝ) ^ (-(q : ℝ)) < (r : ℝ)) ↔
          ((2 : ℝ) ^ (-(q : ℝ))) ^ q.den < (r : ℝ) ^ q.den := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      exact
        (Real.rpow_lt_rpow_iff
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
          (le_of_lt hrR) hdR).symm
    have htwoPos : 0 < (2 : ℝ) ^ (q.num.toNat : ℕ) := by
      positivity
    have hpoly :
        ((2 : ℝ) ^ (q.num.toNat : ℕ))⁻¹ < (r : ℝ) ^ q.den ↔
          (1 : ℚ) < r ^ q.den * (2 : ℚ) ^ q.num.toNat := by
      constructor
      · intro h
        have hmul := mul_lt_mul_of_pos_left h htwoPos
        have hmul' :
            (1 : ℝ) <
              (r : ℝ) ^ q.den * (2 : ℝ) ^ (q.num.toNat : ℕ) := by
          simpa [mul_comm, htwoPos.ne'] using hmul
        exact_mod_cast hmul'
      · intro h
        have hmul :
            (1 : ℝ) <
              (r : ℝ) ^ q.den * (2 : ℝ) ^ (q.num.toNat : ℕ) := by
          exact_mod_cast h
        have hmul' :=
          mul_lt_mul_of_pos_right hmul (inv_pos.mpr htwoPos)
        have hdiv :
            ((2 : ℝ) ^ (q.num.toNat : ℕ))⁻¹ < (r : ℝ) ^ q.den := by
          simpa [mul_assoc, htwoPos.ne'] using hmul'
        exact hdiv
    rw [hroot, hpow, hpoly]

private theorem billingsleyLetterCount_computable
    {k : ℕ} (a : Fin k) :
    Computable (fun w : List (Fin k) => w.count a) := by
  have hfilter :=
    Primrec.listFilter (Primrec.eq.comp Primrec.id (Primrec.const a))
  have hlen := Primrec.list_length.comp hfilter
  have h := hlen.to_comp
  have hpred : (fun x : Fin k => decide (x = a)) =
      (fun x => x == a) := by
    funext x
    by_cases hx : x = a <;> simp [hx]
  exact h.of_eq fun w => by
    simp [List.count_eq_length_filter, hpred]

private theorem billingsleyCylinderWeight_eq_finsetProd
    {k : ℕ} (π : BillingsleyProbability k) (w : List (Fin k)) :
    billingsleyCylinderWeight π w =
      ∏ a : Fin k, π.weight a ^ w.count a := by
  have hmap :
      billingsleyCylinderWeight π w = (w.map π.weight).prod := by
    induction w with
    | nil => simp [billingsleyCylinderWeight]
    | cons a w ih => simp [billingsleyCylinderWeight, ih]
  rw [hmap, Finset.prod_list_map_count w π.weight]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro a ha hnot
  have hnot' : a ∉ w := by simpa using hnot
  simp [List.count_eq_zero_of_not_mem hnot']

private theorem billingsleyCylinderWeight_lowerSemicomputable
    {k : ℕ} (A : Set ℕ) (π : BillingsleyProbability k)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    IsLowerSemicomputableIn A (billingsleyCylinderWeight π) := by
  have hπ := billingsleyProbabilityComputableIn_of_computableRealFamily A π hπc
  obtain ⟨c, hcpos, hc⟩ :=
    billingsleyProbability_exists_positive_rational_lower_bound_of_computableRealFamily
      A π hπc
  have hprod :
      IsLowerSemicomputableIn A
        (fun w : List (Fin k) =>
          ∏ a : Fin k, π.weight a ^ w.count a) := by
    refine billingsleyLowerSemicomputable_finsetProd A Finset.univ
      (fun (a : Fin k) (w : List (Fin k)) => π.weight a ^ w.count a) ?_ ?_
    · intro a _
      have hweight := hπ.1
      change IsREIn A
        (fun xq : Fin k × ℚ => (xq.2 : ℝ) < π.weight xq.1) at hweight
      have hconst : IsLowerSemicomputableIn A
          (fun _ : List (Fin k) => π.weight a) := by
        change IsREIn A
          (fun xq : List (Fin k) × ℚ => (xq.2 : ℝ) < π.weight a)
        have hargs :=
          (ComputableIn.const a).pair
            (ComputableIn.snd : ComputableIn {charOracle A}
              (fun xq : List (Fin k) × ℚ => xq.2))
        exact IsREIn.comp hweight hargs
      exact billingsleyLowerSemicomputable_natPow A hconst
        (fun _ => π.positive a) (fun w => w.count a)
        (billingsleyLetterCount_computable a)
    · intro a _ w
      exact pow_pos (π.positive a) _
  have heq :
      (fun w : List (Fin k) => billingsleyCylinderWeight π w) =
        (fun w : List (Fin k) => ∏ a : Fin k, π.weight a ^ w.count a) := by
    funext w
    exact billingsleyCylinderWeight_eq_finsetProd π w
  change IsLowerSemicomputableIn A
    (fun w : List (Fin k) => billingsleyCylinderWeight π w)
  exact heq.symm ▸ hprod

private theorem billingsleyInformation_lt_twoNegPow_iff
    {k : ℕ} (π : BillingsleyProbability k) (w : List (Fin k)) (q : ℚ) :
    billingsleyInformation π w < (q : ℝ) ↔
      (2 : ℝ) ^ (-(q : ℝ)) < billingsleyCylinderWeight π w := by
  have hP : 0 < billingsleyCylinderWeight π w :=
    billingsleyCylinderWeight_pos π w
  simp only [billingsleyInformation]
  constructor
  · intro h
    have hlog : -(q : ℝ) < Real.logb 2 (billingsleyCylinderWeight π w) := by
      linarith
    exact
      (Real.lt_logb_iff_rpow_lt
        (by norm_num : (1 : ℝ) < 2) hP).mp hlog
  · intro h
    have hlog :
        -(q : ℝ) < Real.logb 2 (billingsleyCylinderWeight π w) :=
      (Real.lt_logb_iff_rpow_lt
        (by norm_num : (1 : ℝ) < 2) hP).mpr h
    linarith

private theorem billingsleyWordInformation_upperCut_of_probability
    {k : ℕ} (A : Set ℕ) (π : BillingsleyProbability k)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    IsREIn A
      (fun wq : List (Fin k) × ℚ =>
        billingsleyInformation π wq.1 < (wq.2 : ℝ)) := by
  let Z : Type := ((List (Fin k) × ℚ) × ℚ)
  let test : Z → Prop := fun z =>
    0 < z.2 ∧
      (z.2 : ℝ) < billingsleyCylinderWeight π z.1.1 ∧
      billingsleyTwoNegPowCut z.1.2 z.2
  have hP := billingsleyCylinderWeight_lowerSemicomputable A π hπc
  change IsREIn A
    (fun xq : List (Fin k) × ℚ =>
      (xq.2 : ℝ) < billingsleyCylinderWeight π xq.1) at hP
  have hfst : ComputableIn {charOracle A} (fun z : Z => z.1) :=
    ComputableIn.fst
  have hsnd : ComputableIn {charOracle A} (fun z : Z => z.2) :=
    ComputableIn.snd
  have hP' : IsREIn A
      (fun z : Z =>
        (z.2 : ℝ) < billingsleyCylinderWeight π z.1.1) := by
    have hargs := (ComputableIn.fst.comp hfst).pair hsnd
    exact IsREIn.comp hP hargs
  have hposDec := computable₂_ratLt.computableIn₂.comp
    (ComputableIn.const (0 : ℚ)) hsnd
  have hposDec' := hposDec.of_eq (fun _ => rfl)
  have hpos : IsREIn A (fun z : Z => 0 < z.2) :=
    isREIn_of_computableIn_decide A _ hposDec'
  have hcutArgs := (ComputableIn.snd.comp hfst).pair hsnd
  have hcutDec :=
    billingsleyTwoNegPowCut_computable.computableIn.comp hcutArgs
  have hcutDec' := hcutDec.of_eq (fun _ => rfl)
  have hcut : IsREIn A
      (fun z : Z => billingsleyTwoNegPowCut z.1.2 z.2) :=
    isREIn_of_computableIn_decide A _ hcutDec'
  have htest : IsREIn A test := by
    simpa [test, and_assoc] using (hpos.and hP').and hcut
  have hprojected : IsREIn A
      (fun xq : List (Fin k) × ℚ => ∃ r : ℚ, test (xq, r)) :=
    IsREIn.exists (A := A) (α := List (Fin k) × ℚ) (β := ℚ)
      (F := fun z : (List (Fin k) × ℚ) × ℚ => test z) htest
  have heq :
      (fun xq : List (Fin k) × ℚ =>
        billingsleyInformation π xq.1 < (xq.2 : ℝ)) =
      (fun xq : List (Fin k) × ℚ =>
        ∃ r : ℚ, test (xq, r)) := by
    funext xq
    apply propext
    constructor
    · intro hinfo
      have hthreshold :=
        (billingsleyInformation_lt_twoNegPow_iff π xq.1 xq.2).mp hinfo
      obtain ⟨r, hrlow, hrhigh⟩ := exists_rat_btwn hthreshold
      have hthresholdPos :
          0 < (2 : ℝ) ^ (-(xq.2 : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hrposR : 0 < (r : ℝ) :=
        hthresholdPos.trans hrlow
      have hrpos : 0 < r := by exact_mod_cast hrposR
      refine ⟨r, ?_⟩
      exact ⟨hrpos, hrhigh,
        (billingsleyTwoNegPowCut_iff hrpos).mpr hrlow⟩
    · rintro ⟨r, hrpos, hrhigh, hcut⟩
      have hrlow :=
        (billingsleyTwoNegPowCut_iff hrpos).mp hcut
      have hthreshold := lt_trans hrlow hrhigh
      exact
        (billingsleyInformation_lt_twoNegPow_iff π xq.1 xq.2).mpr hthreshold
  exact heq.symm ▸ hprojected

/-- Upper semicomputability of the effective Billingsley word-code cost follows
from a uniformly computable probability vector, without a computable logarithm.
Lutz--Mayordomo (2008), Theorem 4.1 and the coding construction of Section 3. -/
theorem billingsleyEncodedWordCost_upperSemicomputable_of_probability
    {k : ℕ} (A : Set ℕ) (π : BillingsleyProbability k)
    (s : ℚ) (hs : 0 < s)
    (lengthCode : ℕ → BitString)
    (hLength : Computable
      (fun n : ℕ => (lengthCode n).length))
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyConstructiveIn A d)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    IsUpperSemicomputableOnIn A
      (billingsleyWordCodeDomain d)
      (billingsleyEncodedWordCost π s lengthCode d) := by
  have hInformation :=
    billingsleyWordInformation_upperCut_of_probability A π hπc
  have hCost :=
    billingsleyWordCodingCost_upperCut A π s hs lengthCode hLength
      hInformation
  have hCode : Computable (wordBits (Fin k)) :=
    wordBits_computable k
  have hActive := billingsleyActiveWords_isREIn A d hd
  have hRelation :=
    billingsleyCodeUpperRelation_isREIn A π s lengthCode d
      hActive hCost hCode
  refine ⟨billingsleyCodeUpperRelation π s lengthCode d,
    hRelation, ?_, ?_⟩
  · intro x q hxq
    obtain ⟨w, hw, hx, hcost⟩ := hxq
    have hmem : billingsleyWordCodeDomain d x :=
      ⟨w, hw, hx⟩
    refine ⟨hmem, ?_⟩
    change billingsleyWordCodingCost π s lengthCode
      (billingsleyWordCodeDecode k x) < (q : ℝ)
    simp only at hx
    rw [← hx, billingsleyWordCodeDecode_wordBits]
    exact hcost
  · intro x ε hε
    obtain ⟨w, hw, hx⟩ := x.property
    obtain ⟨q, hlow, hhigh⟩ :=
      exists_rat_btwn
        (lt_add_of_pos_right
          (billingsleyWordCodingCost π s lengthCode w) hε)
    refine ⟨q, ⟨w, hw, hx, hlow⟩, ?_⟩
    have hDecode :
        billingsleyWordCodeDecode k x.val = w := by
      rw [← hx, billingsleyWordCodeDecode_wordBits]
    simpa only [billingsleyEncodedWordCost, hDecode] using hhigh

end Kolmogorov.PointToSet
