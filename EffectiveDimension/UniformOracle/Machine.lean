/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic

/-!
# A uniform optimal oracle prefix machine

The library's `optimalOraclePrefix A` is chosen by `Classical.epsilon` separately for each
oracle `A`. This file defines one concrete machine `uniformOraclePrefix O`, given by a single
formula in the oracle `O`, and proves that it is optimal for every oracle
(`uniformOraclePrefix_optimal`).

The construction is the package's `taggedUnion (uniformFilter A)` from
`KolmogorovMathlib/Oracle/Universal/Optimal.lean`. The declarations there are `private`, so
they are copied below under new names (`uStageCandidate`, `uCandidateAllows`,
`uniformFilter`, ...) and made public so that the uniform invariance and the finite
approximation files can use them.

Attribution: the copied construction and proofs (from `uStageCandidate` to
`exists_KP_uniform_le_add`) are from the kolmogorov-complexity-lean package,
Copyright (c) 2024 Alexey Milovanov, released under the Apache 2.0 license.
-/

namespace Kolmogorov.PointToSet

/-- The program that appears at dovetail index `n` for the `e`-th oracle program on the context
`y`: the program decoded from the first component of `n`, provided that the bounded oracle
evaluation at the stage given by the second component of `n` has halted on it. -/
noncomputable def uStageCandidate (A : Set ℕ) (e : ℕ) (y : BitString) (n : ℕ) :
    Option BitString :=
  (Encodable.decode n.unpair.1 : Option BitString).bind fun p =>
    if (oracleStage A (n.unpair.2 + 1) e (Encodable.encode (p, y))).isSome then
      some p
    else
      none

/-- The local acceptance test of the prefix filter: the program `p` passes against an earlier
candidate `c` unless `c` is a distinct program comparable with `p` under the prefix order. -/
def uCandidateAllows (c : Option BitString) (p : BitString) : Bool :=
  match c with
  | none => true
  | some q => decide ¬ (q ≠ p ∧ (q <+: p ∨ p <+: q))

/-- A conjunction over a list of Boolean tests is `true` exactly when every test is `true`. -/
lemma uFoldr_and_true_iff (l : List ℕ) (f : ℕ → Bool) :
    l.foldr (fun n acc => f n && acc) true = true ↔ ∀ n ∈ l, f n = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The online prefix filter of the `e`-th oracle program: a program `p` is accepted on the
context `y` once it has appeared as a candidate, provided that no earlier candidate is a
distinct prefix-comparable program; its output is then the decoded value of `oracleEval`. -/
noncomputable def uniformFilter (A : Set ℕ) (e : ℕ) : Map := fun pr =>
  (Nat.rfind fun n => Part.some (decide (uStageCandidate A e pr.2 n = some pr.1))).bind fun N =>
    bif (List.range N).foldr
        (fun n acc => uCandidateAllows (uStageCandidate A e pr.2 n) pr.1 && acc) true then
      (oracleEval A e (Encodable.encode pr)).map
        (fun r => (Encodable.decode r : Option BitString).getD [])
    else
      Part.none

/-- Decoding a candidate and testing its bounded oracle computation is uniformly relatively
computable. -/
lemma computableIn_uStageCandidate (A : Set ℕ) :
    ComputableIn {charOracle A}
      (fun t : ℕ × BitString × ℕ => uStageCandidate A t.1 t.2.1 t.2.2) := by
  have hd : Computable (fun t : ℕ × BitString × ℕ =>
      (Encodable.decode t.2.2.unpair.1 : Option BitString)) :=
    Computable.decode.comp (Computable.fst.comp
      (Computable.unpair.comp (Computable.snd.comp Computable.snd)))
  have hp : Computable (fun t : ℕ × BitString × ℕ =>
      (Encodable.decode t.2.2.unpair.1 : Option BitString).getD []) :=
    Computable.option_getD hd (Computable.const [])
  have hargs : Computable (fun t : ℕ × BitString × ℕ =>
      (t.2.2.unpair.2 + 1, t.1,
        Encodable.encode
          ((Encodable.decode t.2.2.unpair.1 : Option BitString).getD [], t.2.1))) :=
    (Computable.succ.comp (Computable.snd.comp
      (Computable.unpair.comp (Computable.snd.comp Computable.snd)))).pair
      (Computable.fst.pair
        (Computable.encode.comp (hp.pair (Computable.fst.comp Computable.snd))))
  have hs := (oracleStage_computable A).comp hargs.computableIn
  have hb := Primrec.option_isSome.to_comp.computableIn.comp hs
  have hselect : Computable (fun t : Option BitString × Bool =>
      bif t.2 then t.1 else none) :=
    Computable.cond Computable.snd Computable.fst (Computable.const none)
  refine (hselect.computableIn.comp (hd.computableIn.pair hb)).of_eq ?_
  intro t
  change (bif (oracleStage A (t.2.2.unpair.2 + 1) t.1
      (Encodable.encode
        ((Encodable.decode t.2.2.unpair.1 : Option BitString).getD [], t.2.1))).isSome
    then (Encodable.decode t.2.2.unpair.1 : Option BitString) else none) =
      uStageCandidate A t.1 t.2.1 t.2.2
  unfold uStageCandidate
  cases h : (Encodable.decode t.2.2.unpair.1 : Option BitString) with
  | none => simp
  | some p =>
    simp only [Option.getD_some, Option.bind_some]
    exact cond_eq_ite _ _ _

/-- For any uniformly relatively computable candidate family, checking all earlier candidates
against the acceptance test is relatively computable, including the empty check. -/
lemma computableIn_foldr_uCandidateAllows
    {O : Set (ℕ →. ℕ)} (C : ℕ × BitString × ℕ → Option BitString)
    (hC : ComputableIn O C) :
    ComputableIn O (fun t : (ℕ × BitString × BitString) × ℕ =>
      (List.range t.2).foldr (fun n acc =>
        uCandidateAllows (C (t.1.1, t.1.2.2, n)) t.1.2.1 && acc) true) := by
  have hgood : Computable (fun qp : BitString × BitString =>
      decide ¬ (qp.1 ≠ qp.2 ∧ (qp.1 <+: qp.2 ∨ qp.2 <+: qp.1))) := by
    have heq : Primrec (fun qp : BitString × BitString => decide (qp.1 = qp.2)) :=
      Primrec.eq.decide
    have hpre := decide_prefix_primrec
    have hrev := decide_prefix_primrec.comp (Primrec.snd.pair Primrec.fst)
    refine (Primrec.not.comp
      (Primrec.and.comp (Primrec.not.comp heq) (Primrec.or.comp hpre hrev))).to_comp.of_eq ?_
    intro qp
    by_cases h1 : qp.1 = qp.2 <;> by_cases h2 : qp.1 <+: qp.2 <;>
      by_cases h3 : qp.2 <+: qp.1 <;> simp_all
  have hlocal : Computable (fun t : Option BitString × BitString =>
      uCandidateAllows t.1 t.2) := by
    refine (Computable.option_casesOn Computable.fst (Computable.const true)
      (hgood.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂).of_eq
        fun t => ?_
    cases t.1 <;> rfl
  let good (s : ℕ × BitString × BitString) (n : ℕ) : Bool :=
    uCandidateAllows (C (s.1, s.2.2, n)) s.2.1
  have hc : ComputableIn O (fun t : (ℕ × BitString × BitString) × ℕ =>
      C (t.1.1, t.1.2.2, t.2)) :=
    hC.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
        Computable.snd)).computableIn
  have hg : ComputableIn O (fun t : (ℕ × BitString × BitString) × ℕ =>
      good t.1 t.2) :=
    hlocal.computableIn.comp (hc.pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst)).computableIn)
  have hstep : ComputableIn O
      (fun t : ((ℕ × BitString × BitString) × ℕ) × (ℕ × Bool) =>
        good t.1.1 t.2.1 && t.2.2) := by
    have htest : ComputableIn O
        (fun t : ((ℕ × BitString × BitString) × ℕ) × (ℕ × Bool) =>
          good t.1.1 t.2.1) :=
      hg.comp ((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp Computable.snd)).computableIn
    have hand : Computable (fun b : Bool × Bool => b.1 && b.2) := Primrec.and.to_comp
    have hbool : ComputableIn O
        (fun t : ((ℕ × BitString × BitString) × ℕ) × (ℕ × Bool) => t.2.2) :=
      (Computable.snd.comp Computable.snd).computableIn
    have hpair := htest.pair hbool
    have hcomp := ComputableIn.comp hand.computableIn hpair
    exact hcomp.of_eq fun _ => rfl
  have hN : ComputableIn O (fun t : (ℕ × BitString × BitString) × ℕ => t.2) :=
    ComputableIn.snd
  have hrec := ComputableIn.nat_rec hN (ComputableIn.const true) hstep.to₂
  refine hrec.of_eq fun t => ?_
  have hfold (l : List ℕ) (b : Bool) :
      l.foldr (fun n acc => good t.1 n && acc) b =
        (l.foldr (fun n acc => good t.1 n && acc) true && b) := by
    induction l with
    | nil => simp
    | cons n l ih => simp [ih, Bool.and_assoc]
  change Nat.rec (motive := fun _ => Bool) true (fun n acc => good t.1 n && acc) t.2 =
    (List.range t.2).foldr (fun n acc => good t.1 n && acc) true
  generalize t.2 = N
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.foldr_append]
    change (good t.1 N && Nat.rec (motive := fun _ => Bool) true
      (fun n acc => good t.1 n && acc) N) =
        (List.range N).foldr (fun n acc => good t.1 n && acc) (good t.1 N && true)
    rw [hfold, ih]
    simp [Bool.and_comm]

/-- Parsing the unary tag of a program and checking its terminator preserves uniform relative
partial computability of an indexed family of machines. -/
lemma uPartrecIn_taggedUnion
    {O : Set (ℕ →. ℕ)} {M : ℕ → Map} (hM : PartrecIn₂ O M) :
    PartrecIn O (taggedUnion M) := by
  have hidx : Primrec (fun pr : BitString × BitString =>
      (pr.1.takeWhile id).length) :=
    (Primrec.list_findIdx Primrec.fst (Primrec.not.comp Primrec.snd).to₂).of_eq
      (fun pr => (takeWhile_id_length_eq_findIdx pr.1).symm)
  have hdrop : Primrec (fun pr : BitString × BitString =>
      pr.1.drop ((pr.1.takeWhile id).length + 1)) :=
    list_drop_primrec.comp Primrec.fst (Primrec.succ.comp hidx)
  have hguard : Computable (fun pr : BitString × BitString =>
      decide ((pr.1.takeWhile id).length < pr.1.length)) :=
    primrec_decide_nat_lt.to_comp.comp
      (hidx.to_comp.pair (Primrec.list_length.comp Primrec.fst).to_comp)
  have hargs : Computable (fun pr : BitString × BitString =>
      ((pr.1.takeWhile id).length,
        (pr.1.drop ((pr.1.takeWhile id).length + 1), pr.2))) :=
    hidx.to_comp.pair (hdrop.to_comp.pair Computable.snd)
  refine (PartrecIn.cond hguard.computableIn (PartrecIn.comp hM hargs.computableIn)
    PartrecIn.none).of_eq fun pr => ?_
  simp only [taggedUnion]
  by_cases h : (pr.1.takeWhile id).length < pr.1.length <;> simp [h]

/-- A partial map on pairs of bit strings that is partial recursive in the oracle `O` is an
`O`-recursive decompressor, i.e. its numerical encoding is `O`-recursive. -/
lemma uIsDecompressorIn_of_partrecIn
    {O : ℕ →. ℕ} {M : Map} (hM : PartrecIn {O} M) : IsDecompressorIn O M := by
  unfold IsDecompressorIn mapToNatFun
  have hd : Computable (fun n => Encodable.decode (α := BitString × BitString) n) :=
    Computable.decode
  have hopt := (Computable.ofOption hd).partrecIn (O := {O})
  have hmap : PartrecIn₂ {O} (fun (_ : ℕ) (a : BitString × BitString) =>
      (M a).map Encodable.encode) :=
    PartrecIn.map (hM.comp ComputableIn.snd)
      (Computable.encode.comp Computable.snd).computableIn.to₂
  exact RecursiveIn.iff_nat.mpr (PartrecIn.iff_nat.mp (PartrecIn.bind hopt hmap))

/-- The tagged union of the prefix filters is a decompressor recursive in the characteristic
oracle of `A`. -/
lemma isDecompressorIn_uniformOraclePrefix_aux (A : Set ℕ) :
    IsDecompressorIn (charOracle A) (taggedUnion (uniformFilter A)) := by
  let C : ℕ × BitString × ℕ → Option BitString := fun t => uStageCandidate A t.1 t.2.1 t.2.2
  have hC : ComputableIn {charOracle A} C := computableIn_uStageCandidate A
  have hcheck : ComputableIn {charOracle A}
      (fun t : (ℕ × BitString × BitString) × ℕ =>
        decide (C (t.1.1, t.1.2.2, t.2) = some t.1.2.1)) := by
    have hc : ComputableIn {charOracle A}
        (fun t : (ℕ × BitString × BitString) × ℕ => C (t.1.1, t.1.2.2, t.2)) :=
      hC.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
        Computable.snd)).computableIn
    have hs : Computable (fun t : (ℕ × BitString × BitString) × ℕ =>
        (some t.1.2.1 : Option BitString)) :=
      Computable.option_some.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
    have heq : Computable (fun p : Option BitString × Option BitString =>
        decide (p.1 = p.2)) := Primrec.eq.decide.to_comp
    exact heq.computableIn.comp (hc.pair hs.computableIn)
  have hfind : PartrecIn {charOracle A} (fun t : ℕ × BitString × BitString =>
      Nat.rfind fun n => Part.some (decide (C (t.1, t.2.2, n) = some t.2.1))) :=
    PartrecIn.rfind hcheck.partrecIn.to₂
  have hacc := computableIn_foldr_uCandidateAllows C hC
  have hargs : Computable (fun t : ℕ × BitString × BitString =>
      (t.1, Encodable.encode t.2)) :=
    Computable.fst.pair (Computable.encode.comp Computable.snd)
  have heval := (oracleStage_evaluator A).comp hargs.computableIn
  have hdecode : Computable (fun r : ℕ =>
      (Encodable.decode r : Option BitString).getD []) :=
    Computable.option_getD Computable.decode (Computable.const [])
  have hdecode' : ComputableIn₂ {charOracle A}
      (fun (_ : ℕ × BitString × BitString) (r : ℕ) =>
        (Encodable.decode r : Option BitString).getD []) :=
    (hdecode.comp Computable.snd).computableIn.to₂
  have hout := PartrecIn.map heval hdecode'
  have hout' := hout.comp (ComputableIn.fst (β := ℕ))
  have hbody := PartrecIn.cond hacc hout' PartrecIn.none
  have huniform := PartrecIn.bind hfind hbody.to₂
  have hfiltered : PartrecIn₂ {charOracle A} (uniformFilter A) := by
    apply huniform.of_eq
    intro t
    rfl
  apply uIsDecompressorIn_of_partrecIn
  exact uPartrecIn_taggedUnion hfiltered

/-- The tagged union of the prefix filters is a prefix machine, since in each filter a program
that is accepted is not prefix-comparable with any earlier accepted candidate. -/
lemma isPrefixMachine_uniformOraclePrefix_aux (A : Set ℕ) :
    IsPrefixMachine (taggedUnion (uniformFilter A)) := by
  apply taggedUnion_isPrefixMachine
  intro e y
  -- A halting computation supplies an appearance index and all earlier local checks.
  have hcert (p : BitString) (hp : (uniformFilter A e (p, y)).Dom) :
      ∃ N, uStageCandidate A e y N = some p ∧
        ∀ n < N, uCandidateAllows (uStageCandidate A e y n) p = true := by
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hp
    change x ∈ (Nat.rfind fun n => Part.some (decide (uStageCandidate A e y n = some p))).bind
      (fun N => bif (List.range N).foldr
          (fun n acc => uCandidateAllows (uStageCandidate A e y n) p && acc) true then
        (oracleEval A e (Encodable.encode (p, y))).map
          (fun r => (Encodable.decode r : Option BitString).getD [])
        else Part.none) at hx
    obtain ⟨N, hN, hx⟩ := Part.mem_bind_iff.mp hx
    have happ : uStageCandidate A e y N = some p :=
      of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hN)).symm
    have hacc : (List.range N).foldr
        (fun n acc => uCandidateAllows (uStageCandidate A e y n) p && acc) true = true := by
      cases hb : (List.range N).foldr
          (fun n acc => uCandidateAllows (uStageCandidate A e y n) p && acc) true with
      | false => rw [hb] at hx; simp at hx
      | true => rfl
    exact ⟨N, happ, fun n hn => (uFoldr_and_true_iff _ _).mp hacc n (List.mem_range.mpr hn)⟩
  intro p hp q hq hpre
  by_contra hne
  obtain ⟨Np, hNp, haccp⟩ := hcert p hp
  obtain ⟨Nq, hNq, haccq⟩ := hcert q hq
  have hNneq : Np ≠ Nq := by
    intro h
    subst Nq
    exact hne (Option.some.inj (hNp.symm.trans hNq))
  -- The later appearance must pass the check against the earlier, distinct program.
  rcases lt_or_gt_of_ne hNneq with hlt | hgt
  · have hgood := haccq Np hlt
    simp [uCandidateAllows, hNp, hne, hpre] at hgood
  · have hgood := haccp Nq hgt
    simp [uCandidateAllows, hNq, Ne.symm hne, hpre] at hgood

/-- Every `A`-recursive decompressor `M` is evaluated by some oracle program `e`: exact
relative enumeration and persistence identify the searched evaluator `oracleEval A e` with the
numerical encoding of `M`. -/
lemma uExists_oracleEval_eq_mapToNatFun
    (A : Set ℕ) (M : Map) (hM : IsDecompressorIn (charOracle A) M) :
    ∃ e : ℕ, ∀ n : ℕ, oracleEval A e n = mapToNatFun M n := by
  have h_partrec : PartrecIn {charOracle A} (mapToNatFun M) := hM
  obtain ⟨e, he⟩ := oracleStage_universal A (mapToNatFun M) h_partrec
  refine ⟨e, ?_⟩
  intro n
  apply Part.ext
  intro v
  change v ∈ Nat.rfindOpt (fun t => oracleStage A t e n) ↔
    v ∈ mapToNatFun M n
  have hmono : ∀ {a t s : ℕ}, t ≤ s →
      a ∈ oracleStage A t e n → a ∈ oracleStage A s e n := by
    intro a t s hts ha
    exact Option.mem_def.mpr
      (oracleStage_persistent A e n a t s hts
        (Option.mem_def.mp ha))
  have hs :
      v ∈ Nat.rfindOpt (fun t => oracleStage A t e n) ↔
        ∃ t, oracleStage A t e n = some v := by
    simpa only [Option.mem_def] using
      (Nat.rfindOpt_mono hmono (a := v))
  exact hs.trans (he n v).symm

/-- If `oracleEval A e` evaluates the machine `M`, a program `p` appears as a candidate for the
context `y` at some dovetail index exactly when `M` halts on `(p, y)`. -/
lemma exists_uStageCandidate_eq_some_iff_dom
    (A : Set ℕ) (M : Map) (e : ℕ) (p y : BitString)
    (he : ∀ n : ℕ, oracleEval A e n = mapToNatFun M n) :
    (∃ n : ℕ, uStageCandidate A e y n = some p) ↔ (M (p, y)).Dom := by
  classical
  have htest (o : Option ℕ) (q : BitString) :
      (if o.isSome then some q else none) = some p ↔
        q = p ∧ ∃ v, o = some v := by
    cases o <;> simp
  have hencoded : mapToNatFun M (Encodable.encode (p, y)) =
      (M (p, y)).map Encodable.encode := by
    simp only [mapToNatFun, Encodable.encodek, Part.ofOption,
      Part.bind_some]
  have hdom : (oracleEval A e (Encodable.encode (p, y))).Dom ↔
      (M (p, y)).Dom := by
    rw [he (Encodable.encode (p, y)), hencoded]
    rfl
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨q, _hq, hc⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨hqp, v, hv⟩ :=
      (htest (oracleStage A (n.unpair.2 + 1) e
        (Encodable.encode (q, y))) q).mp hc
    subst q
    apply hdom.mp
    change (Nat.rfindOpt
      (fun t => oracleStage A t e (Encodable.encode (p, y)))).Dom
    exact Nat.rfindOpt_dom.mpr
      ⟨n.unpair.2 + 1, v, Option.mem_def.mpr hv⟩
  · intro hM
    have hd := hdom.mpr hM
    change (Nat.rfindOpt
      (fun t => oracleStage A t e
        (Encodable.encode (p, y)))).Dom at hd
    obtain ⟨t, v, hv⟩ := Nat.rfindOpt_dom.mp hd
    have hs := oracleStage_persistent A e
      (Encodable.encode (p, y)) v t (t + 1)
      (Nat.le_succ t) (Option.mem_def.mp hv)
    refine ⟨Nat.pair (Encodable.encode p) t, ?_⟩
    simp only [uStageCandidate, Nat.unpair_pair, Encodable.encodek, Option.bind_some]
    exact (htest _ p).mpr ⟨rfl, v, hs⟩

/-- If `p` appears as a candidate at index `N` for a prefix machine `M` evaluated by
`oracleEval A e`, every acceptance check against the earlier candidates succeeds: all
candidates lie in the prefix-free domain of `M(·, y)`, so none is a distinct comparable
program. -/
lemma foldr_uCandidateAllows_eq_true
    (A : Set ℕ) (M : Map) (e : ℕ) (p y : BitString) (N : ℕ)
    (he : ∀ n : ℕ, oracleEval A e n = mapToNatFun M n)
    (hPre : IsPrefixMachine M) (hN : uStageCandidate A e y N = some p) :
    (List.range N).foldr
      (fun n acc => uCandidateAllows (uStageCandidate A e y n) p && acc) true = true := by
  rw [uFoldr_and_true_iff]
  intro n _
  cases hn : uStageCandidate A e y n with
  | none => rfl
  | some q =>
    simp only [uCandidateAllows, decide_eq_true_eq]
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp
      ((exists_uStageCandidate_eq_some_iff_dom A M e p y he).mp ⟨N, hN⟩)
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp
      ((exists_uStageCandidate_eq_some_iff_dom A M e q y he).mp ⟨n, hn⟩)
    rintro ⟨hneq, hpre | hpre⟩
    · exact hneq (IsPrefixMachine.eq_of_prefix hPre hz hx hpre)
    · exact hneq (IsPrefixMachine.eq_of_prefix hPre hx hz hpre).symm

/-- The decoded output of the oracle evaluation of an encoded input is the output of the
machine `M` that `oracleEval A e` evaluates. -/
lemma uMap_decode_oracleEval_eq
    (A : Set ℕ) (M : Map) (e : ℕ) (pr : BitString × BitString)
    (he : ∀ n : ℕ, oracleEval A e n = mapToNatFun M n) :
    (oracleEval A e (Encodable.encode pr)).map
      (fun r => (Encodable.decode r : Option BitString).getD []) = M pr := by
  ext b
  rw [he (Encodable.encode pr)]
  simp [mapToNatFun, Encodable.encodek]

/-- Filtering the oracle evaluation of an exactly represented prefix machine does not change
it: every genuine candidate passes the prefix filter. -/
lemma uniformFilter_eq_of_oracleEval_eq
    (A : Set ℕ) (M : Map) (e : ℕ)
    (he : ∀ n : ℕ, oracleEval A e n = mapToNatFun M n)
    (hPre : IsPrefixMachine M) :
    uniformFilter A e = M := by
  ext ⟨p, y⟩ r
  simp only [uniformFilter, Part.mem_bind_iff]
  constructor
  · rintro ⟨N, hN, hr⟩
    have hcand := of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hN)).symm
    rw [foldr_uCandidateAllows_eq_true A M e p y N he hPre hcand, Bool.cond_true,
      uMap_decode_oracleEval_eq A M e (p, y) he] at hr
    exact hr
  · intro hr
    obtain ⟨N₀, hN₀⟩ := (exists_uStageCandidate_eq_some_iff_dom A M e p y he).mpr
      (Part.dom_iff_mem.mpr ⟨r, hr⟩)
    have hdom : (Nat.rfind fun n =>
        Part.some (decide (uStageCandidate A e y n = some p))).Dom :=
      Nat.rfind_dom.mpr ⟨N₀, Part.mem_some_iff.mpr (decide_eq_true hN₀).symm,
        fun _ => trivial⟩
    obtain ⟨N, hN⟩ := Part.dom_iff_mem.mp hdom
    have hcand := of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hN)).symm
    refine ⟨N, hN, ?_⟩
    rw [foldr_uCandidateAllows_eq_true A M e p y N he hPre hcand, Bool.cond_true,
      uMap_decode_oracleEval_eq A M e (p, y) he]
    exact hr

/-- The tagged union of the prefix filters simulates every `A`-recursive prefix decompressor
with an additive constant: the program `p` of `M` becomes the program `1^e 0 p`. -/
lemma exists_KP_uniform_le_add
    (A : Set ℕ) (M : Map) (hM : IsDecompressorIn (charOracle A) M) (hPre : IsPrefixMachine M) :
    ∃ c : ℕ, ∀ x y,
      KP (taggedUnion (uniformFilter A)) x y ≤ KP M x y + (c : ENat) := by
  obtain ⟨e, he⟩ := uExists_oracleEval_eq_mapToNatFun A M hM
  have h_eq := uniformFilter_eq_of_oracleEval_eq A M e he hPre
  use e + 1
  intro x y
  cases eq_or_ne (KP M x y) ⊤ with
  | inl h_top =>
    rw [h_top]
    exact le_top
  | inr h_ne_top =>
    obtain ⟨p, hp_prod, hp_len⟩ := exists_program_of_KP_ne_top h_ne_top
    have hp_prod_F : produces (uniformFilter A e) p y x := by
      rw [h_eq]
      exact hp_prod
    have h_le := taggedUnion_KP_le_of_produces hp_prod_F
    calc
      KP (taggedUnion (uniformFilter A)) x y
        ≤ ((e + 1 + programLength p : ℕ) : ENat) := h_le
      _ = (e + 1 : ENat) + (programLength p : ENat) := by
        push_cast
        rfl
      _ = (programLength p : ENat) + (e + 1 : ENat) := by
        exact add_comm (e + 1 : ENat) (programLength p : ENat)
      _ = KP M x y + (e + 1 : ENat) := by
        rw [hp_len]


/-! ### The uniform machine -/

/-- The uniform oracle prefix machine: the tagged union of the prefix filters of all oracle
programs. It is defined by one formula in the oracle `O`, without any choice. -/
noncomputable def uniformOraclePrefix (O : Set ℕ) : Map :=
  taggedUnion (uniformFilter O)

/-- The uniform machine is optimal for every oracle. -/
theorem uniformOraclePrefix_optimal (O : Set ℕ) :
    IsOptimalOraclePrefix O (uniformOraclePrefix O) := by
  refine ⟨isDecompressorIn_uniformOraclePrefix_aux O,
    isPrefixMachine_uniformOraclePrefix_aux O, ?_⟩
  intro D hD hPre
  exact exists_KP_uniform_le_add O D hD hPre

/-- The uniform machine is a prefix machine. -/
theorem uniformOraclePrefix_isPrefixMachine (O : Set ℕ) :
    IsPrefixMachine (uniformOraclePrefix O) :=
  (uniformOraclePrefix_optimal O).2.1

/-- Two optimal oracle prefix machines for the same oracle agree up to an additive constant,
in both directions. -/
theorem exists_KP_le_add_of_optimal {O : Set ℕ} {U V : Map}
    (hU : IsOptimalOraclePrefix O U) (hV : IsOptimalOraclePrefix O V) :
    ∃ c : ℕ, ∀ x y, KP U x y ≤ KP V x y + c ∧ KP V x y ≤ KP U x y + c := by
  obtain ⟨c₁, h₁⟩ := hU.2.2 V hV.1 hV.2.1
  obtain ⟨c₂, h₂⟩ := hV.2.2 U hU.1 hU.2.1
  refine ⟨max c₁ c₂, fun x y => ⟨(h₁ x y).trans ?_, (h₂ x y).trans ?_⟩⟩
  · gcongr; exact_mod_cast le_max_left c₁ c₂
  · gcongr; exact_mod_cast le_max_right c₁ c₂

/-- The uniform machine and the library's chosen machine agree up to a constant depending on
the oracle. -/
theorem exists_KP_uniform_optimal_comparison (O : Set ℕ) :
    ∃ c : ℕ, ∀ x y, KP (uniformOraclePrefix O) x y ≤ oraclePrefixComplexity O x y + c ∧
      oraclePrefixComplexity O x y ≤ KP (uniformOraclePrefix O) x y + c :=
  exists_KP_le_add_of_optimal (uniformOraclePrefix_optimal O)
    (exists_optimalOraclePrefix_spec O)

/-- All conditional complexities of the uniform machine are finite. -/
theorem KP_uniformOraclePrefix_ne_top (O : Set ℕ) (x y : BitString) :
    KP (uniformOraclePrefix O) x y ≠ ⊤ := by
  obtain ⟨c, hc⟩ := exists_KP_uniform_optimal_comparison O
  have hfin : oraclePrefixComplexity O x y + c ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨exists_optimalOraclePrefix_finite O x y, ENat.natCast_ne_top _⟩
  exact ne_top_of_le_ne_top hfin (hc x y).1

/-- The natural shadow of the uniform conditional prefix complexity. -/
noncomputable def uK (O : Set ℕ) (x y : BitString) : ℕ :=
  (KP (uniformOraclePrefix O) x y).toNat

/-- The natural shadow recovers the extended value. -/
theorem uK_coe (O : Set ℕ) (x y : BitString) :
    (uK O x y : ENat) = KP (uniformOraclePrefix O) x y :=
  ENat.natCast_toNat (KP_uniformOraclePrefix_ne_top O x y)

/-- The library's natural shadow recovers the extended value. -/
theorem oraclePrefixComplexityNat_coe (O : Set ℕ) (x y : BitString) :
    (oraclePrefixComplexityNat O x y : ENat) = oraclePrefixComplexity O x y :=
  ENat.natCast_toNat (exists_optimalOraclePrefix_finite O x y)

/-- Comparison of the uniform complexity with the library's complexity for one oracle. The
constant depends on the oracle. -/
theorem exists_uK_oraclePrefixComplexityNat_comparison (O : Set ℕ) :
    ∃ c : ℕ, ∀ x y, uK O x y ≤ oraclePrefixComplexityNat O x y + c ∧
      oraclePrefixComplexityNat O x y ≤ uK O x y + c := by
  obtain ⟨c, hc⟩ := exists_KP_uniform_optimal_comparison O
  refine ⟨c, fun x y => ⟨?_, ?_⟩⟩
  · have h := (hc x y).1
    rw [← uK_coe, ← oraclePrefixComplexityNat_coe] at h
    exact_mod_cast h
  · have h := (hc x y).2
    rw [← uK_coe, ← oraclePrefixComplexityNat_coe] at h
    exact_mod_cast h

/-- A bound on the extended uniform complexity gives the same bound on its natural shadow. -/
theorem uK_le_of_KP_le {O O' : Set ℕ} {x y x' y' : BitString} {c : ℕ}
    (h : KP (uniformOraclePrefix O) x y ≤ KP (uniformOraclePrefix O') x' y' + c) :
    uK O x y ≤ uK O' x' y' + c := by
  rw [← uK_coe, ← uK_coe] at h
  exact_mod_cast h

end Kolmogorov.PointToSet
