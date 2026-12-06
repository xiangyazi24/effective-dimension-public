/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareDigits
import EffectiveDimension.Spectrum.BinaryCoding
import KolmogorovMathlib.MonotoneComplexity.Omega.OmegaBitsFromApprox
import KolmogorovMathlib.StoppingComplexity.RatComputableExtras

/-!
# Finite words for square-digit fibres

Stull, arXiv:2207.12501v2, Lemma 30. Finite parameter and free
words determine the two coordinate prefixes by rational arithmetic.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Set
open scoped Computability BigOperators

noncomputable section

/-- Agreement on a finite initial segment gives identical Cantor prefixes. -/
theorem squarePrefix_eq {u v : CantorSeq} (r : ℕ) (h : ∀ i < r, u i = v i) :
    cantorPrefix u r = cantorPrefix v r := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < r := by simpa only [cantorPrefix_length] using hi
    simpa only [cantorPrefix_getElem] using h i hi'

/-- A finite binary word extended by a zero tail. -/
def squarePad (w : BitString) : CantorSeq := fun i => w.getD i false

/-- Padding a prefix preserves the original digits inside that prefix. -/
theorem squarePad_prefix (w : CantorSeq) (r : ℕ) :
    ∀ i < r, squarePad (cantorPrefix w r) i = w i := by
  intro i hi
  have hi' : i < (cantorPrefix w r).length := by simpa only [cantorPrefix_length]
  simp only [squarePad, List.getD_eq_getElem _ _ hi', cantorPrefix_getElem]

/-- Reading the original length recovers the complete padded word. -/
theorem squarePad_word (w : BitString) :
    cantorPrefix (squarePad w) w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [cantorPrefix_getElem, squarePad, List.getD_eq_getElem _ _ hi]

/-- The value of a padded word is the lower endpoint of its dyadic interval. -/
theorem squarePad_real (w : BitString) : cantorReal (squarePad w) = (dyLeft w : ℝ) := by
  calc
    cantorReal (squarePad w) = ∑ i ∈ Finset.range w.length, bitTerm (squarePad w) i := by
      rw [cantorReal_eq_tsum_bitTerm]
      apply tsum_eq_sum (s := Finset.range w.length)
      intro i hi
      have hle : w.length ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
      have hzero : squarePad w i = false := List.getD_eq_default _ _ hle
      simp only [bitTerm, hzero, Bool.false_eq_true, ite_false]
    _ = (dyLeft (cantorPrefix (squarePad w) w.length) : ℝ) :=
      (dyLeft_cantorPrefix (squarePad w) w.length).symm
    _ = (dyLeft w : ℝ) := by rw [squarePad_word]

private def squarePaddedPrefix (w : BitString) (r : ℕ) : BitString :=
  (List.range r).map (squarePad w)

private theorem squarePaddedPrefix_eq (w : BitString) (r : ℕ) :
    squarePaddedPrefix w r = cantorPrefix (squarePad w) r :=
  binaryPrefix_eq_cantorPrefix _ _

private theorem squarePaddedPrefix_computable :
    Computable (fun z : BitString × ℕ => squarePaddedPrefix z.1 z.2) :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to_comp

/-- The rational-arithmetic target count computed from a finite parameter word. -/
def squareWordTarget (w : BitString) (i : ℕ) : ℕ :=
  ⌊(i : ℚ) * (1/4 + dyLeft (squarePaddedPrefix w (Nat.sqrt i)) * (1/4))⌋₊

/-- The finite target agrees with the square-digit target of the padded parameter. -/
theorem squareWordTarget_eq (w : BitString) (i : ℕ) :
    squareWordTarget w i = pinnedSquareTarget (squarePad w) i := by
  unfold squareWordTarget pinnedSquareTarget
  rw [squarePaddedPrefix_eq]
  let u : ℚ := (i : ℚ) * (1/4 + dyLeft (cantorPrefix (squarePad w) (Nat.sqrt i)) * (1/4))
  have hu : 0 ≤ u := by dsimp [u, dyLeft]; positivity
  have hc : (u : ℝ) =
      (i : ℝ) * (1/4 + (dyLeft (cantorPrefix (squarePad w) (Nat.sqrt i)) : ℝ) / 4) := by
    dsimp [u]
    push_cast
    ring
  rw [← hc]
  apply Eq.symm
  apply (Nat.floor_eq_iff (by exact_mod_cast hu : 0 ≤ (u : ℝ))).mpr
  constructor
  · exact_mod_cast Nat.floor_le hu
  · exact_mod_cast Nat.lt_floor_add_one u

private theorem squareWordTarget_computable :
    Computable (fun z : BitString × ℕ => squareWordTarget z.1 z.2) := by
  have hp := squarePaddedPrefix_computable.comp
    (Computable.fst.pair (Primrec.nat_sqrt.to_comp.comp Computable.snd))
  have hq := computable_dyLeft.comp hp
  have hscale := computable₂_ratMul.comp hq (Computable.const (1/4 : ℚ))
  have ha := computable₂_ratAdd.comp (Computable.const (1/4 : ℚ)) hscale
  have hb := computable₂_ratMul.comp (computable_nat_to_rat.comp Computable.snd) ha
  exact primrec_rat_natFloor.to_comp.comp hb

/-- Testing whether a digit position is reserved is computable. -/
theorem squareDigit_computable : Computable (fun i : ℕ => decide (pinnedSquareDigit i)) := by
  have h := Primrec.eq.decide.comp
    (Primrec.nat_mul.comp Primrec.nat_sqrt Primrec.nat_sqrt) Primrec.id
  simpa only [pinnedSquareDigit, pow_two, id_eq] using h.to_comp

/-- The free digit count can be computed from a finite padded parameter. -/
theorem squareFreeCount_computable :
    Computable (fun z : BitString × ℕ => pinnedSquareFreeCount (squareWordTarget z.1) z.2) := by
  let step (w : BitString) (n c : ℕ) :=
    if pinnedSquareDigit (n+1) then c else if c < squareWordTarget w (n+1) then c+1 else c
  have hstep : Computable₂ (fun (z : BitString × ℕ) (k : ℕ × ℕ) => step z.1 k.1 k.2) := by
    let τ := (BitString × ℕ) × (ℕ × ℕ)
    have hn : Computable (fun a : τ => a.2.1 + 1) :=
      Computable.succ.comp (Computable.fst.comp Computable.snd)
    have hc : Computable (fun a : τ => a.2.2) := Computable.snd.comp Computable.snd
    have ht := squareWordTarget_computable.comp
      ((Computable.fst.comp Computable.fst).pair hn)
    have hlt : Computable (fun q : ℕ × ℕ => decide (q.1 < q.2)) :=
      Primrec.nat_lt.decide.to_comp
    have halt := hlt.comp (hc.pair ht)
    have hstepCore : Computable (fun z : τ => step z.1.1 z.2.1 z.2.2) :=
      (Computable.cond (squareDigit_computable.comp hn) hc
        (Computable.cond halt (Computable.succ.comp hc) hc)).of_eq
        (fun _ => by simp only [step, Bool.cond_decide])
    exact hstepCore.to₂
  refine (Computable.nat_rec Computable.snd (Computable.const 0) hstep).of_eq ?_
  rintro ⟨w,n⟩
  change Nat.rec 0 (fun i c => step w i c) n = pinnedSquareFreeCount (squareWordTarget w) n
  induction n with
  | zero => rfl
  | succ n ih =>
    change step w n (Nat.rec 0 (fun i c => step w i c) n) = _
    rw [ih]
    rfl

private def squareWordDigit (p y : BitString) (i : ℕ) : Bool :=
  if pinnedSquareDigit (i+1) then squarePad p (Nat.sqrt (i+1)-1)
  else if pinnedSquareFreeCount (squareWordTarget p) i < squareWordTarget p (i+1)
    then squarePad y i else false

private theorem squareWordDigit_eq (p y : BitString) (i : ℕ) :
    squareWordDigit p y i = pinnedSquareFibreDigits (squarePad p) (squarePad y) i := by
  have ht : squareWordTarget p = pinnedSquareTarget (squarePad p) :=
    funext (squareWordTarget_eq p)
  simp only [squareWordDigit, pinnedSquareFibreDigits, ht]

private theorem squareWordFree_computable :
    Computable (fun z : BitString × ℕ =>
      decide (pinnedSquareFreeCount (squareWordTarget z.1) z.2 <
        squareWordTarget z.1 (z.2 + 1))) := by
  have hs : Computable (fun z : BitString × ℕ => z.2 + 1) :=
    Computable.succ.comp Computable.snd
  have ht := squareWordTarget_computable.comp (Computable.fst.pair hs)
  have hlt : Computable (fun q : ℕ × ℕ => decide (q.1 < q.2)) :=
    Primrec.nat_lt.decide.to_comp
  exact hlt.comp (squareFreeCount_computable.pair ht)

private theorem squareWordDigit_computable :
    Computable (fun z : (BitString × BitString) × ℕ => squareWordDigit z.1.1 z.1.2 z.2) := by
  let τ := (BitString × BitString) × ℕ
  have hP : Computable (fun z : τ => z.1.1) := Computable.fst.comp Computable.fst
  have hY : Computable (fun z : τ => z.1.2) := Computable.snd.comp Computable.fst
  have hi : Computable (fun z : τ => z.2) := Computable.snd
  have hn : Computable (fun z : τ => z.2 + 1) := Computable.succ.comp hi
  have hpos : Computable (fun z : τ => Nat.sqrt (z.2+1)-1) :=
    Primrec.nat_sub.to_comp.comp (Primrec.nat_sqrt.to_comp.comp hn) (Computable.const 1)
  have hget : Computable₂ (squarePad : BitString → ℕ → Bool) :=
    (Primrec.list_getD false).to_comp
  have hreadP : Computable (fun z : τ => squarePad z.1.1 (Nat.sqrt (z.2+1)-1)) :=
    hget.comp hP hpos
  have hreadY : Computable (fun z : τ => squarePad z.1.2 z.2) :=
    hget.comp hY hi
  have hinc := squareWordFree_computable.comp (hP.pair hi)
  exact (Computable.cond (squareDigit_computable.comp hn) hreadP
    (Computable.cond hinc hreadY (Computable.const false))).of_eq
      (fun _ => by simp only [squareWordDigit, Bool.cond_decide])

/-- The finitely determined digit word of the second coordinate. -/
def squareOutputWord (p y : BitString) (r : ℕ) : BitString :=
  (List.range r).map (squareWordDigit p y)

/-- The finite output word agrees with the prefix of the padded-stream output. -/
theorem squareOutputWord_eq (p y : BitString) (r : ℕ) :
    squareOutputWord p y r = cantorPrefix (pinnedSquareFibreDigits (squarePad p) (squarePad y)) r := by
  have he : squareWordDigit p y = pinnedSquareFibreDigits (squarePad p) (squarePad y) :=
    funext (squareWordDigit_eq p y)
  rw [squareOutputWord, he]
  exact binaryPrefix_eq_cantorPrefix _ _

/-- The finitely determined second-coordinate word is computable. -/
theorem squareOutputWord_computable :
    Computable (fun z : (BitString × BitString) × ℕ => squareOutputWord z.1.1 z.1.2 z.2) := by
  have hl := Primrec.list_range.to_comp.comp (Computable.snd :
    Computable (fun z : (BitString × BitString) × ℕ => z.2))
  let τ := ((BitString × BitString) × ℕ) × ℕ
  have hword : Computable (fun z : τ => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hind : Computable (fun z : τ => z.2) := Computable.snd
  have hf := squareWordDigit_computable.comp (hword.pair hind)
  exact Computable.list_map hl hf.to₂

/-- The actual Cantor value lies in the closed interval determined by its prefix. -/
theorem squarePrefix_bounds (w : CantorSeq) (r : ℕ) :
    (dyLeft (cantorPrefix w r) : ℝ) ≤ cantorReal w ∧
      cantorReal w ≤ (dyLeft (cantorPrefix w r) : ℝ) + dyadicRadius r := by
  have h := cantorReal_mem_binaryClosedInterval w r
  rw [binaryClosedInterval_eq_Icc_dy] at h
  have he : (dyRight (cantorPrefix w r) : ℝ) -
      (dyLeft (cantorPrefix w r) : ℝ) = dyadicRadius r := by
    rw [dyRight_cast, dyLeft_cast, ← sub_div]
    simp [dyadicRadius, inv_pow]
  exact ⟨h.1, by linarith [h.2]⟩

end

end Kolmogorov.PointToSet
