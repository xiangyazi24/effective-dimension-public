/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicBudgetGreedy

/-!
# Budgets conditioned on the enumeration advice

The budget universe of `DyadicBudgetGreedy` collects normalized cells of
unconditional complexity at most the budget. Here the complexity is
conditioned on the advice field of the same section key. The keys, the
scale lists and the caps are those of `DyadicBudgetGreedy`.

Csörnyei–Stull, Proposition 3.6, in the conditional form needed for
Theorem 3.5:
the family there is enumerated with advice of linear length, and the
cardinality and cap estimates must not pay for that length.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem comp_condTail :
    Computable (fun key : BitString => decodeSecond (decodeFirst key)) :=
  decodeSecond_computable.comp decodeFirst_computable

private theorem comp_condUpper : Computable dyadicBudgetUpper :=
  decodeBits_computable.comp (decodeFirst_computable.comp comp_condTail)

private theorem comp_condAdvice : Computable dyadicBudgetAdvice :=
  decodeSecond_computable.comp (decodeSecond_computable.comp comp_condTail)

private theorem comp_condPair {X : Type*} [Primcodable X]
    {f g : X → BitString} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => pairCode (f x) (g x)) :=
  Computable.comp (f := fun z : BitString × BitString => pairCode z.1 z.2)
    (g := fun x => (f x, g x)) pairCode_computable (hf.pair hg)

private def dyadicCondBudgetFamilyParam (key : BitString) : BitString :=
  pairCode (dyadicBudgetAdvice key) (decodeSecond key)

private def dyadicCondBudgetComplexityParam (key : BitString) : BitString :=
  pairCode (pairCode (natBits (dyadicBudgetUpper key)) (dyadicBudgetAdvice key))
    (decodeSecond key)

private theorem comp_condFamilyParam : Computable dyadicCondBudgetFamilyParam :=
  comp_condPair comp_condAdvice decodeSecond_computable

private theorem comp_condComplexityParam : Computable dyadicCondBudgetComplexityParam :=
  comp_condPair (comp_condPair (natBits_computable.comp comp_condUpper) comp_condAdvice)
    decodeSecond_computable

private theorem decodeSecond_budgetKey (n a b : ℕ) (w : BitString) :
    decodeSecond (dyadicBudgetKey n a b w) = natBits n := by
  unfold dyadicBudgetKey
  rw [decodeSecond_pairCode]

/-- The normalized universe of cells with complexity at most the budget,
conditioned on the key's own advice. -/
def dyadicCondBudgetUniverse (A : Set ℕ) (key z : BitString) : Prop :=
  dyadicCellComplexityRelationPacked A (dyadicCondBudgetComplexityParam key) z

/-- The conditional universe is uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicCondBudgetUniverse (A : Set ℕ) :
    UniformlyREIn A (dyadicCondBudgetUniverse A) := by
  let Z := BitString × BitString
  have hargs : Computable (fun z : Z => (dyadicCondBudgetComplexityParam z.1, z.2)) :=
    (comp_condComplexityParam.comp Computable.fst).pair Computable.snd
  change IsREIn A (fun z : Z => dyadicCondBudgetUniverse A z.1 z.2)
  have hRE : IsREIn A (fun z : Z => dyadicCellComplexityRelationPacked A z.1 z.2) :=
    dyadicCellComplexityRelation_uniformlyRE A
  exact IsREIn.comp
    (F := fun z : Z => dyadicCellComplexityRelationPacked A z.1 z.2)
    (f := fun z : Z => (dyadicCondBudgetComplexityParam z.1, z.2)) hRE hargs.computableIn

/-- A canonical key enumerates the words of its conditional complexity fibre. -/
theorem dyadicCondBudgetUniverse_key_iff
    (A : Set ℕ) (n a b : ℕ) (w z : BitString) :
    dyadicCondBudgetUniverse A (dyadicBudgetKey n a b w) z ↔
      z ∈ (dyadicCellComplexityFiber A a n w).image (dyadicCellWord n) := by
  obtain ⟨_, ha, _, hw⟩ := dyadicBudgetKey_decode n a b w
  unfold dyadicCondBudgetUniverse dyadicCondBudgetComplexityParam
  rw [ha, hw, decodeSecond_budgetKey]
  exact enumeratesDyadicCellComplexityFiber A a n w z

/-- Intersect one section of the supplied family with the conditional universe. -/
def dyadicCondBudgetIntersection (A : Set ℕ) (P : BitString → BitString → Prop)
    (key z : BitString) : Prop :=
  P (dyadicCondBudgetFamilyParam key) z ∧ dyadicCondBudgetUniverse A key z

/-- The conditional intersection is uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicCondBudgetIntersection
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    UniformlyREIn A (dyadicCondBudgetIntersection A P) := by
  let Z := BitString × BitString
  have hargs₁ : Computable (fun z : Z => (dyadicCondBudgetFamilyParam z.1, z.2)) :=
    (comp_condFamilyParam.comp Computable.fst).pair Computable.snd
  change IsREIn A (fun z : Z => dyadicCondBudgetIntersection A P z.1 z.2)
  exact (hP.comp hargs₁.computableIn).and
    (uniformlyREIn_dyadicCondBudgetUniverse A)

/-- On a canonical key the intersection is the original section intersected
with the conditional fibre. -/
theorem dyadicCondBudgetIntersection_key_iff
    (A : Set ℕ) (P : BitString → BitString → Prop) (n a b : ℕ) (w z : BitString) :
    dyadicCondBudgetIntersection A P (dyadicBudgetKey n a b w) z ↔
      P (pairCode w (natBits n)) z ∧
      z ∈ (dyadicCellComplexityFiber A a n w).image (dyadicCellWord n) := by
  obtain ⟨_, ha, _, hw⟩ := dyadicBudgetKey_decode n a b w
  unfold dyadicCondBudgetIntersection dyadicCondBudgetUniverse dyadicCondBudgetFamilyParam
    dyadicCondBudgetComplexityParam
  rw [ha, hw, decodeSecond_budgetKey]
  exact and_congr_right (fun _ => enumeratesDyadicCellComplexityFiber A a n w z)

private def dyadicCondBudgetQueryCap (padding : ℕ) (q : BitString × BitString) : ℕ :=
  dyadicBudgetCap padding q.1 (decodeBits (decodeFirst q.2))

private theorem comp_condBudgetQueryCap (padding : ℕ) :
    Computable (dyadicCondBudgetQueryCap padding) := by
  have hm : Computable (fun q : BitString × BitString => decodeBits (decodeFirst q.2)) :=
    decodeBits_computable.comp (decodeFirst_computable.comp Computable.snd)
  exact (computable_dyadicBudgetCap padding).comp Computable.fst hm

/-- Saturation of a coarse word in the whole conditional universe. -/
def dyadicCondBudgetSaturation (A : Set ℕ) (padding : ℕ) (key query : BitString) : Prop :=
  ∃ i, prefixSaturationTest A (dyadicCondBudgetUniverse A)
    (uniformlyREIn_dyadicCondBudgetUniverse A) dyadicSaturationHit
    (dyadicCondBudgetQueryCap padding) (key,query) i

/-- The conditional saturation search is uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicCondBudgetSaturation (A : Set ℕ) (padding : ℕ) :
    UniformlyREIn A (dyadicCondBudgetSaturation A padding) :=
  uniformlyREIn_dyadicPrefixSaturation A (dyadicCondBudgetUniverse A)
    (uniformlyREIn_dyadicCondBudgetUniverse A) (dyadicCondBudgetQueryCap padding)
    (comp_condBudgetQueryCap padding)

/-- On canonical keys, saturation means the cap is at most the number of
matching words of the conditional fibre. -/
theorem dyadicCondBudgetSaturation_key_iff (A : Set ℕ)
    (padding n a b m : ℕ) (w candidate : BitString) :
    dyadicCondBudgetSaturation A padding (dyadicBudgetKey n a b w)
      (pairCode (natBits m) candidate) ↔
      dyadicBudgetCap padding (dyadicBudgetKey n a b w) m ≤
        (((dyadicCellComplexityFiber A a n w).image (dyadicCellWord n)).filter
          (fun z => dyadicSaturationHit
            (dyadicBudgetKey n a b w, pairCode (natBits m) candidate) z = true)).card := by
  unfold dyadicCondBudgetSaturation
  have h := exists_prefixSaturation_iff_fibreCard A (dyadicCondBudgetUniverse A)
    (uniformlyREIn_dyadicCondBudgetUniverse A) dyadicSaturationHit
    (dyadicCondBudgetQueryCap padding)
    (dyadicBudgetKey n a b w, pairCode (natBits m) candidate)
    ((dyadicCellComplexityFiber A a n w).image (dyadicCellWord n))
    (fun z => (dyadicCondBudgetUniverse_key_iff A n a b w z).symm)
  have hd : decodeBits (natBits m) = m := decodeBits_natBits m
  simpa only [dyadicCondBudgetQueryCap, decodeFirst_pairCode, hd] using h

/-- Rejection by the conditional saturation search is the strict room
condition that protects a designated leaf. -/
theorem dyadicCondBudgetFibre_lt_cap_iff_not_saturation
    (A : Set ℕ) (d n a b m : ℕ) (w candidate : BitString) :
    let key := dyadicBudgetKey n a b w
    let U := (dyadicCellComplexityFiber A a n w).image (dyadicCellWord n)
    ancestorFibreCard dyadicGreedyAncestor m candidate U < dyadicBudgetCap d key m ↔
      ¬ dyadicCondBudgetSaturation A d key (pairCode (natBits m) candidate) := by
  dsimp only
  rw [dyadicCondBudgetSaturation_key_iff, not_le]
  unfold ancestorFibreCard
  have h (z : BitString) :
      dyadicSaturationHit (dyadicBudgetKey n a b w, pairCode (natBits m) candidate) z = true ↔
        dyadicGreedyAncestor m z = candidate := by
    have hd : decodeBits (natBits m) = m := decodeBits_natBits m
    simp only [dyadicSaturationHit, decodeFirst_pairCode, decodeSecond_pairCode,
      hd, dyadicCoarseWordHit, dyadicGreedyAncestor, decide_eq_true_eq]
  simp only [h]

end Kolmogorov.PointToSet
