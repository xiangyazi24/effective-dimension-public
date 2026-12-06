/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CapGreedyList
import EffectiveDimension.Projections.ComputablePrefixFold
import EffectiveDimension.Projections.DyadicSaturationMatcher

/-! # Computability of capped dyadic greedy acceptance -/

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem all_eq_decide_countP_zero {W : Type*} (p : W → Bool) (xs : List W) :
    xs.all p = decide (xs.countP (fun w => !(p w)) = 0) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    cases hw : p w <;> simp [hw, ih]

/-- A finite universal Boolean test is computable uniformly in the test parameter. -/
theorem computable_list_all_param {Q W : Type*} [Primcodable Q] [Primcodable W]
    (p : Q → W → Bool) (hp : Computable₂ p) :
    Computable (fun z : Q × List W => z.2.all (p z.1)) := by
  have hn : Computable₂ (fun (a : Q) (w : W) => !(p a w)) :=
    (Primrec.not.to_comp.comp hp).to₂
  have hc := computable_list_countP (fun (a : Q) (w : W) => !(p a w)) hn
  have hz : Computable (fun n : ℕ => decide (n = 0)) :=
    (Primrec.eq : PrimrecRel (@Eq ℕ)).decide.to_comp.comp Computable.id (Computable.const 0)
  exact (hz.comp hc).of_eq (fun z => (all_eq_decide_countP_zero (p z.1) z.2).symm)

private theorem computable_word_mem :
    Computable (fun z : BitString × List BitString => decide (z.1 ∈ z.2)) := by
  have he : Computable₂ (fun q w : BitString => decide (w = q)) :=
    ((Primrec.eq : PrimrecRel (@Eq BitString)).decide.to_comp.comp
      (Computable.snd : Computable (@Prod.snd BitString BitString))
      (Computable.fst : Computable (@Prod.fst BitString BitString))).to₂
  have hc := computable_list_countP (fun q w : BitString => decide (w = q)) he
  have hz : Computable (fun n : ℕ => decide (0 < n)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp.comp ((Computable.const (0 : ℕ)).pair Computable.id)
  refine (hz.comp hc).of_eq ?_
  rintro ⟨q, xs⟩
  simp only [decide_eq_decide]
  exact List.countP_pos_iff.trans (by simp)

variable {Q : Type*} [Primcodable Q]

/-- An executable list step with computably varying scales and caps is computable. -/
theorem computable_capGreedyListStep
    (scales : Q → List ℕ) (cap : Q → ℕ → ℕ) (ancestor : ℕ → BitString → BitString)
    (hs : Computable scales) (hk : Computable₂ cap) (ha : Computable₂ ancestor) :
    Computable (fun z : (Q × List BitString) × BitString =>
      capGreedyListStep (scales z.1.1) ancestor (cap z.1.1) z.1.2 z.2) := by
  let S := List BitString
  let Z := (Q × S) × BitString
  let D := Z × ℕ
  let hit := fun (d : D) (y : BitString) => decide (ancestor d.2 y = ancestor d.2 d.1.2)
  have hf : Computable (@Prod.fst D BitString) := Computable.fst
  have hi : Computable (fun d : D => d.2) := Computable.snd
  have hx : Computable (fun d : D => d.1.2) := Computable.snd.comp Computable.fst
  have hd₁ : Computable (fun z : D × BitString => ancestor z.1.2 z.2) :=
    ha.comp (hi.comp hf) Computable.snd
  have hd₂ : Computable (fun z : D × BitString => ancestor z.1.2 z.1.1.2) :=
    ha.comp (hi.comp hf) (hx.comp hf)
  have he : Computable₂ (fun x y : BitString => decide (x = y)) :=
    (Primrec.eq : PrimrecRel (@Eq BitString)).decide.to_comp
  have hhit : Computable₂ hit := (he.comp hd₁ hd₂).to₂
  have hstate : Computable (fun d : D => d.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hc := (computable_list_countP hit hhit).comp (Computable.id.pair hstate)
  have hq : Computable (fun d : D => d.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hcap : Computable (fun d : D => cap d.1.1.1 d.2) := hk.comp hq hi
  let room := fun (z : Z) (i : ℕ) =>
    decide (z.1.2.countP (fun y => decide (ancestor i y = ancestor i z.2)) < cap z.1.1 i)
  have hlt : Computable (fun z : ℕ × ℕ => decide (z.1 < z.2)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp
  have hr : Computable₂ room := (hlt.comp (hc.pair hcap)).to₂
  have hscales : Computable (fun z : Z => scales z.1.1) :=
    hs.comp (Computable.fst.comp Computable.fst)
  have hall := (computable_list_all_param room hr).comp (Computable.id.pair hscales)
  have hstate' : Computable (fun z : Z => z.1.2) := Computable.snd.comp Computable.fst
  have hword : Computable (@Prod.snd (Q × S) BitString) := Computable.snd
  have hmem := computable_word_mem.comp (hword.pair hstate')
  have hcons := Computable.list_cons.comp hword hstate'
  refine (Computable.cond hmem hstate' (Computable.cond hall hcons hstate')).of_eq ?_
  intro z
  unfold capGreedyListStep
  by_cases h : z.2 ∈ z.1.2
  · simp [h]
  · by_cases ht : (scales z.1.1).all (room z) = true <;> simp [h, room] at ht ⊢

/-- The dyadic ancestor map on words is the shared coarse-word decoder. -/
def dyadicGreedyAncestor (m : ℕ) (w : BitString) : BitString :=
  dyadicCoarseWordDecoder (pairCode (natBits m) w)

/-- The ancestor map for the greedy step is computable on words. -/
theorem computable_dyadicGreedyAncestor : Computable₂ dyadicGreedyAncestor := by
  let Z := ℕ × BitString
  have hn : Computable (fun z : Z => natBits z.1) := natBits_computable.comp Computable.fst
  have hp : Computable (fun z : Z => (natBits z.1, z.2)) := hn.pair Computable.snd
  have hw : Computable (fun z : Z => pairCode (natBits z.1) z.2) :=
    Computable.comp (f := fun p : BitString × BitString => pairCode p.1 p.2)
      (g := fun z : Z => (natBits z.1, z.2)) pairCode_computable hp
  exact dyadicCoarseWordDecoder_computable.comp hw

/-- On a canonical input the word map agrees with geometric dyadic ancestry. -/
theorem dyadicGreedyAncestor_cell (m n : ℕ) (Q : DyadicCellCode) :
    dyadicGreedyAncestor m (dyadicCellWord n Q) =
      dyadicCellWord m (dyadicAncestorAddress m n Q) :=
  dyadicCoarseWordDecoder_cell m n Q

/-- The accepted state after a finite sequence of arrivals is computable. -/
theorem computable_dyadicGreedyList
    (scales : Q → List ℕ) (cap : Q → ℕ → ℕ)
    (hs : Computable scales) (hk : Computable₂ cap) :
    Computable (fun z : Q × List BitString =>
      z.2.foldl (capGreedyListStep (scales z.1) dyadicGreedyAncestor (cap z.1)) []) := by
  have h := computable_list_foldl_param
    (fun (q : Q) => capGreedyListStep (scales q) dyadicGreedyAncestor (cap q))
    (computable_capGreedyListStep scales cap dyadicGreedyAncestor hs hk
      computable_dyadicGreedyAncestor)
  exact h.comp (Computable.id.pair (Computable.const ([] : List BitString)))


/-- Membership in the accepted state at an oracle enumeration stage. -/
def dyadicGreedyStage (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (scales : BitString → List ℕ)
    (cap : BitString → ℕ → ℕ) (a w : BitString) (i : ℕ) : Prop :=
  w ∈ (enumerationPrefix (enumSection A P hP a) i).foldl
    (capGreedyListStep (scales a) dyadicGreedyAncestor (cap a)) []

/-- The word-stage predicate is membership in the finite capped selection
on the same oracle enumeration prefix. -/
theorem dyadicGreedyStage_iff_mem_capGreedySelect
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (scales : BitString → List ℕ) (cap : BitString → ℕ → ℕ)
    (a w : BitString) (i : ℕ) :
    dyadicGreedyStage A P hP scales cap a w i ↔
      w ∈ capGreedySelect (scales a).toFinset dyadicGreedyAncestor (cap a)
        (enumerationPrefix (enumSection A P hP a) i) := by
  have h := (capGreedyListSelect_spec (scales a) dyadicGreedyAncestor (cap a)
    (enumerationPrefix (enumSection A P hP a) i)).2
  unfold dyadicGreedyStage
  rw [← h, List.mem_toFinset]

/-- The canonical dyadic acceptance relation is uniformly oracle enumerable.
Distinct arrivals continue to be scanned in enumeration-prefix order. -/
theorem uniformlyREIn_dyadicGreedyAcceptance
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P)
    (scales : BitString → List ℕ) (cap : BitString → ℕ → ℕ)
    (hs : Computable scales) (hk : Computable₂ cap) :
    UniformlyREIn A (fun a w => ∃ i, dyadicGreedyStage A P hP scales cap a w i) := by
  let Z := BitString × BitString
  change IsREIn A (fun z : Z => ∃ i, dyadicGreedyStage A P hP scales cap z.1 z.2 i)
  let test := fun z : Z × ℕ => dyadicGreedyStage A P hP scales cap z.1.1 z.1.2 z.2
  apply IsREIn.exists (F := test)
  let _ : DecidablePred test := fun z => inferInstanceAs (Decidable (z.1.2 ∈ (enumerationPrefix
    (enumSection A P hP z.1.1) z.2).foldl
      (capGreedyListStep (scales z.1.1) dyadicGreedyAncestor (cap z.1.1)) []))
  apply isREIn_of_computableIn_decide
  have hkey : Computable (fun z : Z × ℕ => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hargs : Computable (fun z : Z × ℕ => (z.1.1, z.2)) := hkey.pair Computable.snd
  have hprefix := (enumerationPrefix_computableIn A (enumSection A P hP)
    (enumSection_computableIn A P hP)).comp hargs.computableIn
  have hfold := (computable_dyadicGreedyList scales cap hs hk).computableIn.comp
    (hkey.computableIn.pair hprefix)
  have hword : Computable (fun z : Z × ℕ => z.1.2) :=
    Computable.snd.comp Computable.fst
  let S := List BitString
  have hp : ComputableIn {charOracle A} (fun z : Z × ℕ =>
      (z.1.2, (enumerationPrefix (enumSection A P hP z.1.1) z.2).foldl
        (capGreedyListStep (scales z.1.1) dyadicGreedyAncestor (cap z.1.1)) [])) :=
    hword.computableIn.pair hfold
  exact ComputableIn.comp
    (f := fun z : BitString × S => decide (z.1 ∈ z.2))
    (g := fun z : Z × ℕ =>
      (z.1.2, (enumerationPrefix (enumSection A P hP z.1.1) z.2).foldl
        (capGreedyListStep (scales z.1.1) dyadicGreedyAncestor (cap z.1.1)) []))
    computable_word_mem.computableIn hp

end Kolmogorov.PointToSet
