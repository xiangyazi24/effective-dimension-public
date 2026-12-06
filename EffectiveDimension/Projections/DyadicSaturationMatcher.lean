/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicScaleConditioned
import EffectiveDimension.Projections.SaturatedAncestorRE

/-! # Computable matching for saturated dyadic ancestors -/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Counting list entries satisfying a fixed computable test with a varying parameter
is computable. -/
theorem computable_list_countP {Q W : Type*} [Primcodable Q] [Primcodable W]
    (hit : Q → W → Bool) (hm : Computable₂ hit) :
    Computable (fun z : Q × List W => z.2.countP (hit z.1)) := by
  let f : (Q × List W) → ℕ → ℕ := fun z i =>
    Option.casesOn z.2[i]? 0 (fun w => cond (hit z.1 w) 1 0)
  have hf : Computable₂ f := by
    have hlook : Computable (fun z : (Q × List W) × ℕ => z.1.2[z.2]?) :=
      Computable.list_getElem?.comp (Computable.snd.comp Computable.fst) Computable.snd
    have hhit : Computable₂ (fun (z : (Q × List W) × ℕ) (w : W) =>
        cond (hit z.1.1 w) (1 : ℕ) 0) := (Computable.cond
      (hm.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)
      (Computable.const 1) (Computable.const 0)).to₂
    exact Computable.option_casesOn hlook (Computable.const 0) hhit
  let h := fun (z : Q × List W) (ik : ℕ × ℕ) => ik.2 + f z ik.1
  have hh : Computable₂ h :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec (Computable.list_length.comp Computable.snd)
    (Computable.const 0) hh).of_eq ?_
  intro z
  suffices ∀ i : ℕ,
      Nat.rec (motive := fun _ => ℕ) 0 (fun j k => h z (j,k)) i =
        (z.2.take i).countP (hit z.1) by
    simpa using this z.2.length
  intro i
  induction i with
  | zero => rfl
  | succ i hi =>
    change h z (i, Nat.rec (motive := fun _ => ℕ) 0 (fun j k => h z (j,k)) i) = _
    rw [hi, List.take_add_one, List.countP_append]
    unfold h f
    cases hread : z.2[i]? with
    | none => simp
    | some w => cases hw : hit z.1 w <;> simp [hw]

/-- Equality of a decoded coarse word with the candidate ancestor word. -/
def dyadicCoarseWordHit (m : ℕ) (candidate fine : BitString) : Bool :=
  decide (dyadicCoarseWordDecoder (pairCode (natBits m) fine) = candidate)

/-- The scale and both words may vary in the computable matching predicate. -/
theorem computable_dyadicCoarseWordHit :
    Computable (fun z : (ℕ × BitString) × BitString => dyadicCoarseWordHit z.1.1 z.1.2 z.2) := by
  let Z := (ℕ × BitString) × BitString
  have hfst : Computable (@Prod.fst (ℕ × BitString) BitString) := Computable.fst
  have hm : Computable (fun z : Z => z.1.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ BitString)).comp hfst
  have hn : Computable (fun z : Z => natBits z.1.1) :=
    natBits_computable.comp hm
  have hf : Computable (@Prod.snd (ℕ × BitString) BitString) := Computable.snd
  have hpair : Computable (fun z : Z => (natBits z.1.1, z.2)) := hn.pair hf
  have hp : Computable (fun z : Z => pairCode (natBits z.1.1) z.2) :=
    Computable.comp
      (f := fun p : BitString × BitString => pairCode p.1 p.2)
      (g := fun z : Z => (natBits z.1.1, z.2)) pairCode_computable hpair
  have hdecode : Computable (fun z : Z =>
      dyadicCoarseWordDecoder (pairCode (natBits z.1.1) z.2)) :=
    dyadicCoarseWordDecoder_computable.comp hp
  have hc : Computable (fun z : Z => z.1.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ BitString)).comp hfst
  have heq : Computable₂ (fun x y : BitString => decide (x = y)) :=
    (Primrec.eq : PrimrecRel (@Eq BitString)).decide.to_comp
  unfold dyadicCoarseWordHit
  exact Computable₂.comp
    (f := fun x y : BitString => decide (x = y))
    (g := fun z : Z => dyadicCoarseWordDecoder (pairCode (natBits z.1.1) z.2))
    (h := fun z : Z => z.1.2) heq hdecode hc

/-- On canonical cell words, the matcher compares the canonical ancestor word at scale m. -/
theorem dyadicCoarseWordHit_cell_iff (m n : ℕ) (Q : DyadicCellCode)
    (candidate : BitString) :
    dyadicCoarseWordHit m candidate (dyadicCellWord n Q) = true ↔
      dyadicCellWord m (dyadicAncestorAddress m n Q) = candidate := by
  simp [dyadicCoarseWordHit, dyadicCoarseWordDecoder_cell]

/-- Saturation of an enumerable section is semidecidable with any computable matcher. -/
theorem uniformlyREIn_prefixSaturation_of_computable
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (hit : (BitString × BitString) → BitString → Bool)
    (cap : BitString × BitString → ℕ) (hm : Computable₂ hit) (hc : Computable cap) :
    UniformlyREIn A (fun a w => ∃ t, prefixSaturationTest A P hP hit cap (a,w) t) := by
  let Q := BitString × BitString
  change IsREIn A (fun q : Q => ∃ t : ℕ, prefixSaturationTest A P hP hit cap q t)
  let test := fun z : Q × ℕ => prefixSaturationTest A P hP hit cap z.1 z.2
  apply IsREIn.exists (F := test)
  let _ : DecidablePred test := fun _ => Nat.decLe _ _
  apply isREIn_of_computableIn_decide
  have hargs : Computable (fun z : Q × ℕ => (z.1.1, z.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hprefix :=
    (enumerationPrefix_computableIn A (enumSection A P hP)
      (enumSection_computableIn A P hP)).comp (hargs.computableIn)
  have hcount := (computable_list_countP hit hm).computableIn.comp
    (ComputableIn.fst.pair hprefix)
  have hcap := hc.computableIn.comp (ComputableIn.fst :
    ComputableIn {charOracle A} (@Prod.fst Q ℕ))
  exact (PrimrecPred.decide Primrec.nat_le).to_comp.computableIn.comp (hcap.pair hcount)


/-- Decode the candidate query as a packed scale and coarse word; the section
parameter does not alter the geometric fibre test. -/
def dyadicSaturationHit (q : BitString × BitString) (fine : BitString) : Bool :=
  dyadicCoarseWordHit (decodeBits (decodeFirst q.2)) (decodeSecond q.2) fine

/-- The packed dyadic query supplies a total computable test. -/
theorem computable_dyadicSaturationHit : Computable₂ dyadicSaturationHit := by
  let Z := (BitString × BitString) × BitString
  have hq : Computable (fun z : Z => z.1.2) :=
    (Computable.snd : Computable (@Prod.snd BitString BitString)).comp
      (Computable.fst : Computable (@Prod.fst (BitString × BitString) BitString))
  have hfirst : Computable (fun z : Z => decodeFirst z.1.2) :=
    decodeFirst_computable.comp hq
  have hm : Computable (fun z : Z => decodeBits (decodeFirst z.1.2)) :=
    decodeBits_computable.comp hfirst
  have hc : Computable (fun z : Z => decodeSecond z.1.2) :=
    decodeSecond_computable.comp hq
  have hf : Computable (@Prod.snd (BitString × BitString) BitString) := Computable.snd
  have hpair : Computable (fun z : Z =>
      ((decodeBits (decodeFirst z.1.2), decodeSecond z.1.2), z.2)) := (hm.pair hc).pair hf
  exact Computable.comp
    (f := fun z : (ℕ × BitString) × BitString => dyadicCoarseWordHit z.1.1 z.1.2 z.2)
    (g := fun z : Z => ((decodeBits (decodeFirst z.1.2), decodeSecond z.1.2), z.2))
    computable_dyadicCoarseWordHit hpair

/-- A canonical packed query tests equality with the actual dyadic ancestor word. -/
theorem dyadicSaturationHit_cell_iff (a w : BitString) (m n : ℕ) (Q : DyadicCellCode) :
    dyadicSaturationHit (a, pairCode (natBits m) w) (dyadicCellWord n Q) = true ↔
      dyadicCellWord m (dyadicAncestorAddress m n Q) = w := by
  unfold dyadicSaturationHit
  rw [decodeFirst_pairCode, decodeSecond_pairCode]
  have hm : decodeBits (natBits m) = m := decodeBits_natBits m
  rw [hm]
  exact dyadicCoarseWordHit_cell_iff m n Q w

/-- For nonnegative addresses, the packed test detects equality of addresses,
not just equality after truncation in the word encoding. -/
theorem dyadicSaturationHit_address_iff (a : BitString) (m n : ℕ)
    (Q T : DyadicCellCode) (hQ : ∀ i, 0 ≤ Q i) (hT : ∀ i, 0 ≤ T i) :
    dyadicSaturationHit (a, pairCode (natBits m) (dyadicCellWord m T))
        (dyadicCellWord n Q) = true ↔ dyadicAncestorAddress m n Q = T := by
  have hanc (i : Fin 2) : 0 ≤ dyadicAncestorAddress m n Q i :=
    Int.ediv_nonneg (hQ i) (by positivity)
  rw [dyadicSaturationHit_cell_iff,
    dyadicCellWord_eq_iff m m (dyadicAncestorAddress m n Q) T hanc hT]
  simp

/-- The actual dyadic matcher instantiates the oracle saturation test. -/
theorem uniformlyREIn_dyadicPrefixSaturation
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (cap : BitString × BitString → ℕ) (hc : Computable cap) :
    UniformlyREIn A (fun a w =>
      ∃ t, prefixSaturationTest A P hP dyadicSaturationHit cap (a,w) t) :=
  uniformlyREIn_prefixSaturation_of_computable A P hP dyadicSaturationHit cap
    computable_dyadicSaturationHit hc

end Kolmogorov.PointToSet
