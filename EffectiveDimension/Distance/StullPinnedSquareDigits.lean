/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedFrostmanWitness
import KolmogorovMathlib.MonotoneComplexity.Omega.NullRealCantor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Computability.Primrec.List

/-!
# Sparse square digits and planar target fibers

Stull, arXiv:2207.12501v2, Lemma 30. Reserving square positions for
parameter digits still permits a variable density of free digits, with
a uniformly bounded discrepancy from the prescribed slope.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter MeasureTheory Set
open scoped ENNReal Computability Topology

noncomputable section

/-- The positive square positions are reserved for parameter digits.
The recurrence only tests this predicate on positive positions. -/
def pinnedSquareDigit (r : ℕ) : Prop := (Nat.sqrt r)^2 = r

/-- Square positions are decided by comparing the squared integer square root. -/
instance (r : ℕ) : Decidable (pinnedSquareDigit r) :=
  inferInstanceAs (Decidable ((Nat.sqrt r)^2 = r))

/-- The number of free digits written through depth `r` when each
non-square position can increase the counter up to its current target. -/
def pinnedSquareFreeCount (target : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => if pinnedSquareDigit (r+1) then pinnedSquareFreeCount target r else
      if pinnedSquareFreeCount target r < target (r+1) then
        pinnedSquareFreeCount target r + 1 else pinnedSquareFreeCount target r

/-- The free positions below a depth, as opposed to the reserved
square positions and the forced zero positions. -/
def pinnedSquareFreePositions (target : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  (Finset.range r).filter (fun i => ¬ pinnedSquareDigit (i+1) ∧
    pinnedSquareFreeCount target i < target (i+1))

/-- The count recurrence equals the number of free positions. -/
theorem pinnedSquareFreePositions_card (target : ℕ → ℕ) (r : ℕ) :
    (pinnedSquareFreePositions target r).card = pinnedSquareFreeCount target r := by
  induction r with
  | zero => simp [pinnedSquareFreePositions, pinnedSquareFreeCount]
  | succ r ih =>
    have hnot : r ∉ pinnedSquareFreePositions target r :=
      fun h => Finset.notMem_range_self (Finset.mem_filter.mp h).1
    by_cases hs : pinnedSquareDigit (r+1)
    · simpa [pinnedSquareFreePositions, pinnedSquareFreeCount, Finset.range_add_one,
        Finset.filter_insert, hs] using ih
    · by_cases h : pinnedSquareFreeCount target r < target (r+1)
      · rw [pinnedSquareFreeCount, ite_eq_right hs, ite_eq_left h]
        have heq : pinnedSquareFreePositions target (r+1) =
            insert r (pinnedSquareFreePositions target r) := by
          simp [pinnedSquareFreePositions, Finset.range_add_one, Finset.filter_insert, hs, h]
        rw [heq, Finset.card_insert_of_notMem hnot, ih]
      · simpa [pinnedSquareFreePositions, pinnedSquareFreeCount, Finset.range_add_one,
          Finset.filter_insert, hs, h] using ih

private theorem pinnedSquareDigit_not_consecutive {r : ℕ} (hr : 0 < r)
    (h : pinnedSquareDigit (r+1)) : ¬ pinnedSquareDigit r := by
  intro h'
  let i := Nat.sqrt r
  let j := Nat.sqrt (r+1)
  have hi : i^2 = r := h'
  have hj : j^2 = r+1 := h
  have hi1 : 1 ≤ i := Nat.le_sqrt.2 (by omega)
  have hij : i < j := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left hh 2
    omega
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hijR : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) hijR 2
  have ha : (i : ℝ)^2 = (r : ℝ) := by exact_mod_cast hi
  have hb : (j : ℝ)^2 = (r : ℝ) + 1 := by exact_mod_cast hj
  nlinarith only [hiR, hsq, ha, hb]

/-- A target profile within two bits of a slope in `[0, 1/2]` can
be followed at all depths despite the reserved square positions. -/
theorem pinnedSquareFreeCount_discrepancy
    (target : ℕ → ℕ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/2)
    (ht : ∀ r, δ * r - 2 ≤ (target r : ℝ) ∧ (target r : ℝ) ≤ δ * r)
    (r : ℕ) :
    0 ≤ δ * r - (pinnedSquareFreeCount target r : ℝ) ∧
      δ * r - (pinnedSquareFreeCount target r : ℝ) ≤
        if pinnedSquareDigit r then 5/2 else 2 := by
  induction r with
  | zero => norm_num [pinnedSquareFreeCount, pinnedSquareDigit]
  | succ r ih =>
    have ihBound : δ * r - (pinnedSquareFreeCount target r : ℝ) ≤ 5/2 := by
      by_cases hs : pinnedSquareDigit r
      · simpa only [ite_eq_left hs] using ih.2
      · exact (by simpa only [ite_eq_right hs] using ih.2 :
          δ * r - (pinnedSquareFreeCount target r : ℝ) ≤ 2).trans (by norm_num)
    by_cases hs : pinnedSquareDigit (r+1)
    · rw [pinnedSquareFreeCount, ite_eq_left hs, ite_eq_left hs, Nat.cast_succ, mul_add, mul_one]
      refine ⟨by linarith only [ih.1, hδ₀], ?_⟩
      by_cases hr : r = 0
      · subst r
        simp only [Nat.cast_zero, mul_zero, pinnedSquareFreeCount, sub_zero]
        linarith only [hδ₁]
      · have hns : ¬ pinnedSquareDigit r :=
          pinnedSquareDigit_not_consecutive (Nat.pos_of_ne_zero hr) hs
        have ih' := ih.2
        rw [ite_eq_right hns] at ih'
        linarith only [ih', hδ₁]
    · rw [pinnedSquareFreeCount, ite_eq_right hs, ite_eq_right hs]
      by_cases hinc : pinnedSquareFreeCount target r < target (r+1)
      · rw [ite_eq_left hinc]
        have hincR : ((pinnedSquareFreeCount target r + 1 : ℕ) : ℝ) ≤
            (target (r+1) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hinc)
        have ht' := (ht (r+1)).2
        push_cast at hincR ht' ⊢
        rw [mul_add, mul_one] at ht' ⊢
        exact ⟨by linarith only [hincR, ht'], by linarith only [ihBound, hδ₁]⟩
      · rw [ite_eq_right hinc]
        have hcount : (target (r+1) : ℝ) ≤
            (pinnedSquareFreeCount target r : ℝ) := by exact_mod_cast (le_of_not_gt hinc)
        have ht' := (ht (r+1)).1
        rw [Nat.cast_succ, mul_add, mul_one] at ht' ⊢
        exact ⟨by linarith only [ih.1, hδ₀], by linarith only [ht', hcount]⟩

private theorem square_le_four_pow (k : ℕ) : (k+1)^2 ≤ 4 * 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hh : (0 : ℝ) ≤ ((k : ℝ) - 2) * (k + 2) :=
        mul_nonneg (sub_nonneg.mpr hkR) (by positivity)
      have hstepR : ((k : ℝ)+2)^2 ≤ 2*((k : ℝ)+1)^2 := by nlinarith only [hh]
      have hstep : (k+2)^2 ≤ 2*(k+1)^2 := by exact_mod_cast hstepR
      calc
        (k+1+1)^2 ≤ 2*(k+1)^2 := hstep
        _ ≤ 2*(4*2^k) := Nat.mul_le_mul_left _ ih
        _ = 4*2^(k+1) := by rw [pow_succ]; ring
    · have h : k = 0 ∨ k = 1 := by omega
      rcases h with h | h <;> subst k <;> norm_num

/-- Truncating a binary parameter to the first square-root many digits
changes the depth-scaled target by less than one bit before rounding. -/
theorem pinnedSquare_parameter_error {z zPrefix : ℝ} (r : ℕ)
    (h : z - zPrefix ≤ (2 : ℝ)⁻¹ ^ Nat.sqrt r) :
    (r : ℝ) * (z - zPrefix) / 4 ≤ 1 := by
  have hh : r ≤ 4 * 2^(Nat.sqrt r) :=
    (Nat.lt_succ_sqrt' r).le.trans (square_le_four_pow (Nat.sqrt r))
  have hR : (r : ℝ) ≤ 4 * (2 : ℝ) ^ Nat.sqrt r := by exact_mod_cast hh
  have hpow : 0 < (2 : ℝ) ^ Nat.sqrt r := by positivity
  calc
    (r : ℝ) * (z - zPrefix) / 4 ≤ (r : ℝ) * (2 : ℝ)⁻¹ ^ Nat.sqrt r / 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)) (by norm_num)
    _ ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), one_mul,
        div_le_iff₀ hpow]
      exact hR

/-- The second-coordinate free-digit density attached to the parameter. -/
def pinnedSquareDensity (w : CantorSeq) : ℝ :=
  1/4 + cantorReal w / 4

/-- The target count uses just the first square-root many parameter digits. -/
def pinnedSquareTarget (w : CantorSeq) (r : ℕ) : ℕ :=
  ⌊(r : ℝ) * (1/4 + (dyLeft (cantorPrefix w (Nat.sqrt r)) : ℝ) / 4)⌋₊

/-- For the concrete binary parameter, the free count stays within
a fixed constant of the depth times its density. -/
theorem pinnedSquareTarget_discrepancy (w : CantorSeq) (r : ℕ) :
    0 ≤ pinnedSquareDensity w * r - (pinnedSquareFreeCount (pinnedSquareTarget w) r : ℝ) ∧
      pinnedSquareDensity w * r - (pinnedSquareFreeCount (pinnedSquareTarget w) r : ℝ) ≤ 5/2 := by
  have hb := cantorReal_mem_Icc w
  have hδ₀ : 0 ≤ pinnedSquareDensity w := by
    unfold pinnedSquareDensity
    linarith only [hb.1]
  have hδ₁ : pinnedSquareDensity w ≤ 1/2 := by
    unfold pinnedSquareDensity
    linarith only [hb.2]
  have ht (n : ℕ) : pinnedSquareDensity w * n - 2 ≤ (pinnedSquareTarget w n : ℝ) ∧
      (pinnedSquareTarget w n : ℝ) ≤ pinnedSquareDensity w * n := by
    let p := cantorPrefix w (Nat.sqrt n)
    have hcell : cantorReal w ∈ binaryClosedInterval p :=
      cantorReal_mem_binaryClosedInterval w (Nat.sqrt n)
    rw [binaryClosedInterval_eq_Icc_dy] at hcell
    have hleft : 0 ≤ (dyLeft p : ℝ) := by rw [dyLeft_cast]; positivity
    have hwidth : (dyRight p : ℝ) - (dyLeft p : ℝ) = (2 : ℝ)⁻¹ ^ Nat.sqrt n := by
      simpa only [p, cantorPrefix_length] using dyRight_sub_dyLeft p
    have herror : cantorReal w - (dyLeft p : ℝ) ≤ (2 : ℝ)⁻¹ ^ Nat.sqrt n := by
      rw [← hwidth]
      exact sub_le_sub_right hcell.2 _
    have he := pinnedSquare_parameter_error n herror
    have hN : 0 ≤ (n : ℝ) * (1/4 + (dyLeft p : ℝ) / 4) := by positivity
    have hlu := Nat.floor_le hN
    have hfl := Nat.lt_floor_add_one ((n : ℝ) * (1/4 + (dyLeft p : ℝ) / 4))
    have hm := mul_le_mul_of_nonneg_left hcell.1 (Nat.cast_nonneg (α := ℝ) n)
    change pinnedSquareDensity w * n - 2 ≤
        (⌊(n : ℝ) * (1/4 + (dyLeft p : ℝ) / 4)⌋₊ : ℝ) ∧
      (⌊(n : ℝ) * (1/4 + (dyLeft p : ℝ) / 4)⌋₊ : ℝ) ≤ pinnedSquareDensity w * n
    unfold pinnedSquareDensity
    constructor <;> nlinarith only [he, hlu, hfl, hm]
  obtain ⟨hlo, hhi⟩ := pinnedSquareFreeCount_discrepancy _ hδ₀ hδ₁ ht r
  refine ⟨hlo, ?_⟩
  split at hhi
  · exact hhi
  · exact hhi.trans (by norm_num)

/-- The second coordinate with parameter digits on the square
positions and independent bits on the selected free positions. -/
def pinnedSquareFibreDigits (parameter free : CantorSeq) (i : ℕ) : Bool :=
  if pinnedSquareDigit (i+1) then parameter (Nat.sqrt (i+1) - 1)
  else if pinnedSquareFreeCount (pinnedSquareTarget parameter) i <
      pinnedSquareTarget parameter (i+1) then free i else false

private theorem pinnedSquareTarget_eq_of_prefix {a b : CantorSeq} {r : ℕ}
    (h : ∀ i < Nat.sqrt r, a i = b i) :
    pinnedSquareTarget a r = pinnedSquareTarget b r := by
  have hp : cantorPrefix a (Nat.sqrt r) = cantorPrefix b (Nat.sqrt r) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hx : i < Nat.sqrt r := by simpa only [cantorPrefix_length] using hi
      simpa only [cantorPrefix_getElem] using h i hx
  simp only [pinnedSquareTarget, hp]

/-- At fixed depth the free count only uses the first square-root many parameter digits. -/
theorem pinnedSquareFreeCount_eq_of_prefix {a b : CantorSeq} (r : ℕ)
    (h : ∀ i < Nat.sqrt r, a i = b i) :
    pinnedSquareFreeCount (pinnedSquareTarget a) r =
      pinnedSquareFreeCount (pinnedSquareTarget b) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hmono := Nat.sqrt_le_sqrt (Nat.le_succ r)
    have hcount := ih fun i hi => h i (hi.trans_le hmono)
    simp only [pinnedSquareFreeCount, hcount, pinnedSquareTarget_eq_of_prefix h]

/-- The first `r` output digits depend on only the first square-root
many parameter digits and the first `r` free digits. -/
theorem pinnedSquareFibreDigits_eq_of_prefix
    {a b u v : CantorSeq} {r : ℕ}
    (hparam : ∀ i < Nat.sqrt r, a i = b i)
    (hfree : ∀ i < r, u i = v i) :
    ∀ i < r, pinnedSquareFibreDigits a u i = pinnedSquareFibreDigits b v i := by
  intro i hi
  have hmono := Nat.sqrt_le_sqrt (Nat.succ_le_of_lt hi)
  by_cases hs : pinnedSquareDigit (i+1)
  · have hx : 0 < Nat.sqrt (i+1) := Nat.sqrt_pos.mpr (Nat.succ_pos i)
    simp only [pinnedSquareFibreDigits, ite_eq_left hs]
    exact hparam _ (lt_of_lt_of_le (by omega : Nat.sqrt (i+1) - 1 < Nat.sqrt (i+1)) hmono)
  · have hcount := pinnedSquareFreeCount_eq_of_prefix (a := a) (b := b) i
      (fun j hj => hparam j (hj.trans_le (Nat.sqrt_le_sqrt hi.le)))
    have htarget := pinnedSquareTarget_eq_of_prefix (a := a) (b := b)
      (r := i+1) (fun j hj => hparam j (hj.trans_le hmono))
    simp only [pinnedSquareFibreDigits, ite_eq_right hs, hcount, htarget, hfree i hi]

/-- Each reserved square position contains the corresponding
parameter bit, regardless of the free bits. -/
theorem pinnedSquareFibreDigits_square (parameter free : CantorSeq) (j : ℕ) :
    pinnedSquareFibreDigits parameter free ((j+1)^2 - 1) = parameter j := by
  have hpos : 0 < (j+1)^2 := by positivity
  have hs : Nat.sqrt ((j+1)^2) = j+1 := Nat.sqrt_eq' _
  have hshift : (j+1)^2 - 1 + 1 = (j+1)^2 := Nat.sub_add_cancel hpos
  simp [pinnedSquareFibreDigits, hshift, pinnedSquareDigit, hs]

/-- Read the square-indexed parameter bits from a finite output word. -/
def pinnedSquarePrefixExtract (word : BitString) : BitString :=
  (List.range (Nat.sqrt word.length)).map (fun j => word.getD ((j+1)^2-1) false)

/-- Extracting the square-indexed bits uses only integer arithmetic and
finite list lookup. -/
theorem pinnedSquarePrefixExtract_computable : Computable pinnedSquarePrefixExtract := by
  have hlen : Primrec (fun word : BitString => word.length) := Primrec.list_length
  have hj : Primrec (fun p : BitString × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hind : Primrec (fun p : BitString × ℕ => (p.2+1)^2-1) := by
    simpa only [pow_two] using
      Primrec.nat_sub.comp (Primrec.nat_mul.comp hj hj) (Primrec.const 1)
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sqrt.comp hlen))
    ((Primrec.list_getD false).comp Primrec.fst hind).to₂).to_comp

/-- The extractor returns exactly the first square-root many
parameter digits of the encoded fibre word. -/
theorem pinnedSquarePrefixExtract_fibre (parameter free : CantorSeq) (r : ℕ) :
    pinnedSquarePrefixExtract (cantorPrefix (pinnedSquareFibreDigits parameter free) r) =
      cantorPrefix parameter (Nat.sqrt r) := by
  apply List.ext_getElem
  · simp [pinnedSquarePrefixExtract]
  · intro j hj hj'
    have hjs : j < Nat.sqrt r := by simpa only [cantorPrefix_length] using hj'
    have hle : (j+1)^2 ≤ r := by
      simpa only [pow_two] using
        (Nat.le_sqrt.mp (Nat.succ_le_of_lt hjs) : (j+1) * (j+1) ≤ r)
    have hpos : 0 < (j+1)^2 := by positivity
    have hindex : (j+1)^2 - 1 < (cantorPrefix (pinnedSquareFibreDigits parameter free) r).length := by
      rw [cantorPrefix_length]
      omega
    simp only [pinnedSquarePrefixExtract, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ hindex, cantorPrefix_getElem]
    exact pinnedSquareFibreDigits_square parameter free j

/-- A set of pins of dimension greater than one, each of which
defeats C3 or C4 for every target, obstructs the fixed-oracle
witness conclusion in Stull's Lemma 30. -/
theorem stullPinned_lemma30_noWitness_of_dimension
    {E P : Set PlanePoint} {s : ℝ} {A : Set ℕ}
    (hP : (1 : ℝ≥0∞) < dimH P)
    (hdeficit : ∀ x ∈ P, ∀ y ∈ E,
      ¬ PinnedConditionC3 s A y ∨ ¬ PinnedConditionC4 A x y) :
    ¬ (∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B → ∃ y ∈ E, PinnedConditions s A x y) := by
  rintro ⟨B, hB, hw⟩
  have hPB : P ⊆ B := by
    intro x hx
    by_contra hxb
    obtain ⟨y, hy, hc⟩ := hw x hxb
    exact (hdeficit x hx y hy).elim
      (fun h => h hc.1.2.2.2.1) (fun h => h hc.1.2.2.2.2)
  exact (not_le_of_gt hP) ((dimH_mono hPB).trans hB)

end

end Kolmogorov.PointToSet
