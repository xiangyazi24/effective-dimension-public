/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicGreedyAcceptance
import EffectiveDimension.Projections.DyadicCellSemidecision
import EffectiveDimension.Projections.DyadicProfileCardinality

/-! # A computable budget and cap schedule for dyadic selection -/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The section key stores two integer budgets and the original advice in
a profile, with the scale in the enclosing pair. -/
def dyadicBudgetKey (n a b : ℕ) (w : BitString) : BitString :=
  pairCode (dyadicProfileAdvice [a,b] w) (natBits n)

private def dyadicBudgetTail (key : BitString) : BitString :=
  decodeSecond (decodeFirst key)

private def dyadicBudgetThird (key : BitString) : BitString :=
  decodeSecond (dyadicBudgetTail key)

/-- The fine scale appearing in the section key. -/
def dyadicBudgetScale (key : BitString) : ℕ :=
  decodeBits (decodeSecond key)

/-- The literal prefix-complexity budget. -/
def dyadicBudgetUpper (key : BitString) : ℕ :=
  decodeBits (decodeFirst (dyadicBudgetTail key))

/-- The integer numerator for the scaled slope. -/
def dyadicBudgetSlope (key : BitString) : ℕ :=
  decodeBits (decodeFirst (dyadicBudgetThird key))

/-- The original enumeration advice is the unframed remainder. -/
def dyadicBudgetAdvice (key : BitString) : BitString :=
  decodeSecond (dyadicBudgetThird key)

private theorem comp_budgetTail : Computable dyadicBudgetTail :=
  decodeSecond_computable.comp decodeFirst_computable

private theorem comp_budgetThird : Computable dyadicBudgetThird :=
  decodeSecond_computable.comp comp_budgetTail

private theorem comp_budgetScale : Computable dyadicBudgetScale :=
  decodeBits_computable.comp decodeSecond_computable

private theorem comp_budgetUpper : Computable dyadicBudgetUpper :=
  decodeBits_computable.comp (decodeFirst_computable.comp comp_budgetTail)

private theorem comp_budgetSlope : Computable dyadicBudgetSlope :=
  decodeBits_computable.comp (decodeFirst_computable.comp comp_budgetThird)

private theorem comp_budgetAdvice : Computable dyadicBudgetAdvice :=
  decodeSecond_computable.comp comp_budgetThird

/-- The packed fields decode without adding a second copy of the advice. -/
theorem dyadicBudgetKey_decode (n a b : ℕ) (w : BitString) :
    dyadicBudgetScale (dyadicBudgetKey n a b w) = n ∧
    dyadicBudgetUpper (dyadicBudgetKey n a b w) = a ∧
    dyadicBudgetSlope (dyadicBudgetKey n a b w) = b ∧
    dyadicBudgetAdvice (dyadicBudgetKey n a b w) = w := by
  have hbits (i : ℕ) : decodeBits (natBits i) = i := decodeBits_natBits i
  simp only [dyadicBudgetScale, dyadicBudgetUpper, dyadicBudgetSlope, dyadicBudgetAdvice,
    dyadicBudgetThird, dyadicBudgetTail, dyadicBudgetKey, dyadicProfileAdvice,
    List.foldr_cons, List.foldr_nil, decodeFirst_pairCode, decodeSecond_pairCode, hbits,
    and_self]

private def dyadicBudgetFamilyParam (key : BitString) : BitString :=
  pairCode (dyadicBudgetAdvice key) (decodeSecond key)

private def dyadicBudgetComplexityParam (key : BitString) : BitString :=
  pairCode (pairCode (natBits (dyadicBudgetUpper key)) []) (decodeSecond key)

private theorem comp_budgetFamilyParam : Computable dyadicBudgetFamilyParam := by
  have h := comp_budgetAdvice.pair decodeSecond_computable
  exact Computable.comp (f := fun p : BitString × BitString => pairCode p.1 p.2)
    (g := fun key => (dyadicBudgetAdvice key, decodeSecond key)) pairCode_computable h

private theorem comp_budgetComplexityParam : Computable dyadicBudgetComplexityParam := by
  have hn := natBits_computable.comp comp_budgetUpper
  have h₁ : Computable (fun key => (natBits (dyadicBudgetUpper key), ([] : BitString))) :=
    hn.pair (Computable.const [])
  have hhead : Computable (fun key => pairCode (natBits (dyadicBudgetUpper key)) []) :=
    Computable.comp (f := fun p : BitString × BitString => pairCode p.1 p.2)
      (g := fun key => (natBits (dyadicBudgetUpper key), [])) pairCode_computable h₁
  have h₂ := hhead.pair decodeSecond_computable
  exact Computable.comp (f := fun p : BitString × BitString => pairCode p.1 p.2)
    (g := fun key => (pairCode (natBits (dyadicBudgetUpper key)) [], decodeSecond key))
    pairCode_computable h₂

/-- The normalized complexity universe is independent of the supplied family. -/
def dyadicBudgetUniverse (A : Set ℕ) (key z : BitString) : Prop :=
  dyadicCellComplexityRelationPacked A (dyadicBudgetComplexityParam key) z

/-- The normalized complexity universe is uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicBudgetUniverse (A : Set ℕ) :
    UniformlyREIn A (dyadicBudgetUniverse A) := by
  let Z := BitString × BitString
  have hargs : Computable (fun z : Z => (dyadicBudgetComplexityParam z.1, z.2)) :=
    (comp_budgetComplexityParam.comp Computable.fst).pair Computable.snd
  change IsREIn A (fun z : Z => dyadicBudgetUniverse A z.1 z.2)
  have hRE : IsREIn A (fun z : Z => dyadicCellComplexityRelationPacked A z.1 z.2) :=
    dyadicCellComplexityRelation_uniformlyRE A
  exact IsREIn.comp
    (F := fun z : Z => dyadicCellComplexityRelationPacked A z.1 z.2)
    (f := fun z : Z => (dyadicBudgetComplexityParam z.1, z.2)) hRE hargs.computableIn

/-- A canonical budget key enumerates the words of its finite normalized fibre. -/
theorem dyadicBudgetUniverse_key_iff
    (A : Set ℕ) (n a b : ℕ) (w z : BitString) :
    dyadicBudgetUniverse A (dyadicBudgetKey n a b w) z ↔
      z ∈ (dyadicCellComplexityFiber A a n []).image (dyadicCellWord n) := by
  obtain ⟨_, ha, _, _⟩ := dyadicBudgetKey_decode n a b w
  unfold dyadicBudgetUniverse dyadicBudgetComplexityParam
  rw [ha]
  have hs : decodeSecond (dyadicBudgetKey n a b w) = natBits n := by
    unfold dyadicBudgetKey
    rw [decodeSecond_pairCode]
  rw [hs]
  exact enumeratesDyadicCellComplexityFiber A a n [] z

/-- Intersect one section of the supplied family with normalized words
having unconditional complexity at most the packed budget. -/
def dyadicBudgetIntersection (A : Set ℕ) (P : BitString → BitString → Prop)
    (key z : BitString) : Prop :=
  P (dyadicBudgetFamilyParam key) z ∧ dyadicBudgetUniverse A key z

/-- This common-key intersection is uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicBudgetIntersection
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    UniformlyREIn A (dyadicBudgetIntersection A P) := by
  let Z := BitString × BitString
  have hfst : Computable (@Prod.fst BitString BitString) := Computable.fst
  have hsnd : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hargs₁ : Computable (fun z : Z => (dyadicBudgetFamilyParam z.1, z.2)) :=
    (comp_budgetFamilyParam.comp hfst).pair hsnd
  change IsREIn A (fun z : Z => dyadicBudgetIntersection A P z.1 z.2)
  exact (hP.comp hargs₁.computableIn).and
    (uniformlyREIn_dyadicBudgetUniverse A)

/-- On a canonical key the stage input is exactly the stated original family
intersected with its finite normalized complexity universe. -/
theorem dyadicBudgetIntersection_key_iff
    (A : Set ℕ) (P : BitString → BitString → Prop) (n a b : ℕ) (w z : BitString) :
    dyadicBudgetIntersection A P (dyadicBudgetKey n a b w) z ↔
      P (pairCode w (natBits n)) z ∧
      z ∈ (dyadicCellComplexityFiber A a n []).image (dyadicCellWord n) := by
  obtain ⟨_, ha, _, hw⟩ := dyadicBudgetKey_decode n a b w
  have hs : decodeSecond (dyadicBudgetKey n a b w) = natBits n := by
    unfold dyadicBudgetKey
    rw [decodeSecond_pairCode]
  unfold dyadicBudgetIntersection dyadicBudgetUniverse dyadicBudgetFamilyParam dyadicBudgetComplexityParam
  rw [ha, hw, hs]
  exact and_congr_right (fun _ => enumeratesDyadicCellComplexityFiber A a n [] z)

/-- Active ancestor scales run from the fixed lower cutoff through the key's scale. -/
def dyadicBudgetScales (cutoff : ℕ) (key : BitString) : List ℕ :=
  (List.range (dyadicBudgetScale key + 1)).drop cutoff

/-- On a canonical key, exactly the scales between cutoff and n are active. -/
theorem mem_dyadicBudgetScales_key (cutoff n a b m : ℕ) (w : BitString) :
    m ∈ dyadicBudgetScales cutoff (dyadicBudgetKey n a b w) ↔ cutoff ≤ m ∧ m ≤ n := by
  obtain ⟨hn, _, _, _⟩ := dyadicBudgetKey_decode n a b w
  unfold dyadicBudgetScales
  rw [hn, List.range_eq_range', List.drop_range']
  simp only [Nat.mul_one, Nat.zero_add, List.mem_range'_1]
  omega

/-- Binary length of n+1 gives the logarithmic padding scale. -/
def dyadicBudgetPadding (d n : ℕ) : ℕ := d * (natBits (n+1)).length

private theorem comp_budgetPadding (d : ℕ) : Computable (dyadicBudgetPadding d) := by
  have hs : Computable (fun n : ℕ => n + 1) := Primrec.succ.to_comp
  have hb : Computable (fun n : ℕ => natBits (n+1)) := natBits_computable.comp hs
  have hl : Computable (fun n : ℕ => (natBits (n+1)).length) :=
    Computable.list_length.comp hb
  exact Primrec.nat_mul.to_comp.comp (Computable.const d) hl

/-- The integer cap at ancestor scale m is the paper's power of two;
the padding multiplier is fixed before the section is enumerated. -/
def dyadicBudgetCap (shift : ℕ) (key : BitString) (m : ℕ) : ℕ :=
  2 ^ (dyadicBudgetUpper key -
    (dyadicBudgetSlope key * m) / dyadicBudgetScale key +
    dyadicBudgetPadding shift (dyadicBudgetScale key))

/-- The active scale list is computable from its key. -/
theorem computable_dyadicBudgetScales (cutoff : ℕ) : Computable (dyadicBudgetScales cutoff) := by
  have hn : Computable (fun k => dyadicBudgetScale k + 1) :=
    Primrec.succ.to_comp.comp comp_budgetScale
  have hr := Primrec.list_range.to_comp.comp hn
  exact Primrec.list_drop.to_comp.comp (Computable.const cutoff) hr

/-- The caps are computable uniformly in section key and queried scale. -/
theorem computable_dyadicBudgetCap (shift : ℕ) : Computable₂ (dyadicBudgetCap shift) := by
  let Z := BitString × ℕ
  have hf : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hm : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have ha : Computable (fun z : Z => dyadicBudgetUpper z.1) := comp_budgetUpper.comp hf
  have hb : Computable (fun z : Z => dyadicBudgetSlope z.1) := comp_budgetSlope.comp hf
  have hn : Computable (fun z : Z => dyadicBudgetScale z.1) := comp_budgetScale.comp hf
  have hp : Computable (fun z : Z => dyadicBudgetSlope z.1 * z.2) :=
    Primrec.nat_mul.to_comp.comp hb hm
  have hq : Computable (fun z : Z => (dyadicBudgetSlope z.1 * z.2) / dyadicBudgetScale z.1) :=
    Primrec.nat_div.to_comp.comp hp hn
  have hdiff := Primrec.nat_sub.to_comp.comp ha hq
  have hpad := (comp_budgetPadding shift).comp hn
  have he := Primrec.nat_add.to_comp.comp hdiff hpad
  have hpow : Primrec₂ (fun u v : ℕ => u ^ v) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hpow.to_comp.comp (Computable.const 2) he

/-- The numerical schedule on a canonical key agrees with the integer cap formula. -/
theorem dyadicBudgetCap_key (shift n a b m : ℕ) (w : BitString) :
    dyadicBudgetCap shift (dyadicBudgetKey n a b w) m =
      2 ^ (a - b*m/n + dyadicBudgetPadding shift n) := by
  obtain ⟨hn, ha, hb, _⟩ := dyadicBudgetKey_decode n a b w
  unfold dyadicBudgetCap
  rw [hn,ha,hb]

/-- The selected relation uses the genuine budget intersection and genuine caps. -/
def dyadicBudgetSelection (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (cutoff shift : ℕ) (key z : BitString) : Prop :=
  ∃ i, dyadicGreedyStage A (dyadicBudgetIntersection A P)
    (uniformlyREIn_dyadicBudgetIntersection A P hP) (dyadicBudgetScales cutoff)
    (dyadicBudgetCap shift) key z i

/-- The concrete selection is uniformly oracle enumerable with the cutoff and
shift fixed. No terminal enumeration stage is part of the decoder. -/
theorem uniformlyREIn_dyadicBudgetSelection
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (cutoff shift : ℕ) :
    UniformlyREIn A (dyadicBudgetSelection A P hP cutoff shift) :=
  uniformlyREIn_dyadicGreedyAcceptance A (dyadicBudgetIntersection A P)
    (uniformlyREIn_dyadicBudgetIntersection A P hP) (dyadicBudgetScales cutoff)
    (dyadicBudgetCap shift) (computable_dyadicBudgetScales cutoff)
    (computable_dyadicBudgetCap shift)


private def dyadicBudgetQueryCap (padding : ℕ) (q : BitString × BitString) : ℕ :=
  dyadicBudgetCap padding q.1 (decodeBits (decodeFirst q.2))

private theorem comp_budgetQueryCap (padding : ℕ) :
    Computable (dyadicBudgetQueryCap padding) := by
  have hm : Computable (fun q : BitString × BitString => decodeBits (decodeFirst q.2)) :=
    decodeBits_computable.comp (decodeFirst_computable.comp Computable.snd)
  exact (computable_dyadicBudgetCap padding).comp Computable.fst hm

/-- The saturation search uses the entire budget universe, not the intersection
with the supplied family. The canonical caller can use an empty advice field. -/
def dyadicBudgetSaturation (A : Set ℕ) (padding : ℕ) (key query : BitString) : Prop :=
  ∃ i, prefixSaturationTest A (dyadicBudgetUniverse A)
    (uniformlyREIn_dyadicBudgetUniverse A) dyadicSaturationHit
    (dyadicBudgetQueryCap padding) (key,query) i

/-- The concrete saturation search is uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicBudgetSaturation (A : Set ℕ) (padding : ℕ) :
    UniformlyREIn A (dyadicBudgetSaturation A padding) :=
  uniformlyREIn_dyadicPrefixSaturation A (dyadicBudgetUniverse A)
    (uniformlyREIn_dyadicBudgetUniverse A) (dyadicBudgetQueryCap padding)
    (comp_budgetQueryCap padding)


/-- On canonical keys and candidate queries, a stage succeeds exactly when
the cap is at most the number of matching words in the full budget universe. -/
theorem dyadicBudgetSaturation_key_iff (A : Set ℕ)
    (padding n a b m : ℕ) (w candidate : BitString) :
    dyadicBudgetSaturation A padding (dyadicBudgetKey n a b w)
      (pairCode (natBits m) candidate) ↔
      dyadicBudgetCap padding (dyadicBudgetKey n a b w) m ≤
        (((dyadicCellComplexityFiber A a n []).image (dyadicCellWord n)).filter
          (fun z => dyadicSaturationHit
            (dyadicBudgetKey n a b w, pairCode (natBits m) candidate) z = true)).card := by
  unfold dyadicBudgetSaturation
  have h := exists_prefixSaturation_iff_fibreCard A (dyadicBudgetUniverse A)
    (uniformlyREIn_dyadicBudgetUniverse A) dyadicSaturationHit
    (dyadicBudgetQueryCap padding)
    (dyadicBudgetKey n a b w, pairCode (natBits m) candidate)
    ((dyadicCellComplexityFiber A a n []).image (dyadicCellWord n))
    (fun z => (dyadicBudgetUniverse_key_iff A n a b w z).symm)
  have hd : decodeBits (natBits m) = m := decodeBits_natBits m
  simpa only [dyadicBudgetQueryCap, decodeFirst_pairCode, hd] using h

end Kolmogorov.PointToSet
