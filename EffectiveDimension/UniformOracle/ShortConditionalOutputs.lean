/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationUniformPrograms
import KolmogorovMathlib.Complexity.Incompressibility
import KolmogorovMathlib.Foundation.PrimrecExtras
import KolmogorovMathlib.AlgorithmicStatistics.TwoPart.ModelsToSets2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Data.List.Dedup

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability BigOperators

local instance : BEq BitString := instBEqOfDecidableEq

noncomputable section

private def shortInputLength (h m k : ℕ) : ℕ :=
  2 ^ (h + 1) * (m + 2) + k + 2

private def shortFrequency (N m i : ℕ) : ℕ :=
  2 ^ (N - i * (m + 2))

private theorem shortProgram_exists {p x : BitString} {h : ℕ}
    (hp : uK ∅ p x ≤ h) :
    ∃ q : BitString, q.length ≤ h ∧ produces (uniformOraclePrefix ∅) q x p := by
  obtain ⟨q, hq, hlen⟩ :=
    exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top ∅ p x)
  have heq : q.length = uK ∅ p x :=
    ENat.natCast_inj.mp (hlen.trans (uK_coe ∅ p x).symm)
  exact ⟨q, by simpa only [heq] using hp, hq⟩

private theorem shortProgram_cost {p x q : BitString}
    (hp : produces (uniformOraclePrefix ∅) q x p) :
    uK ∅ p x ≤ q.length := by
  apply ENat.natCast_le_natCast.mp
  rw [uK_coe]
  exact KP_le_programLength_of_produces hp

private theorem shortGenerated_mem {h : ℕ} {p x : BitString}
    (hp : uK ∅ p x ≤ h) :
    p ∈ generatedWords (uniformOraclePrefix ∅) x h := by
  obtain ⟨q, hlen, hq⟩ := shortProgram_exists hp
  rw [generatedWords, List.mem_toFinset, List.mem_filterMap]
  exact ⟨q, mem_programsLe h q hlen, progToOut_eq_some.mpr hq⟩

private def shortOutputs (h m : ℕ) (x : BitString) : Finset BitString :=
  (generatedWords (uniformOraclePrefix ∅) x h).filter
    (fun p => p.length ≤ m ∧ uK ∅ p x ≤ h)

private theorem mem_shortOutputs {h m : ℕ} {x p : BitString} :
    p ∈ shortOutputs h m x ↔ p.length ≤ m ∧ uK ∅ p x ≤ h := by
  rw [shortOutputs, Finset.mem_filter]
  exact ⟨And.right, fun hp => ⟨shortGenerated_mem hp.2, hp⟩⟩

private theorem shortOutputs_card (h m : ℕ) (x : BitString) :
    (shortOutputs h m x).card < 2 ^ (h + 1) := by
  have hc := card_generatedWordsLe (uniformOraclePrefix ∅) x h
  have hs := Finset.card_filter_le
    (s := generatedWords (uniformOraclePrefix ∅) x h)
    (p := fun p => p.length ≤ m ∧ uK ∅ p x ≤ h)
  have hl := length_programsLe_add_one h
  change (shortOutputs h m x).card ≤ _ at hs
  omega

private def shortWitnesses (h m N : ℕ) (S : Finset BitString) : Finset BitString :=
  (stringsOfLength N).filter (fun x => S ⊆ shortOutputs h m x)

private theorem mem_shortWitnesses {h m N : ℕ} {S : Finset BitString}
    {x : BitString} :
    x ∈ shortWitnesses h m N S ↔
      x.length = N ∧ S ⊆ shortOutputs h m x := by
  simp only [shortWitnesses, Finset.mem_filter, mem_stringsOfLength]

private theorem emptyPrefix_replicate (t : ℕ) :
    charPrefix ∅ t = List.replicate t 0 := by
  apply List.ext_getElem
  · simp
  · intro n hn hn'
    rw [getElem_charPrefix]
    simp

-- A stage only checks ordinary finite computations, with the empty oracle.
private def shortStageHas (z : ℕ × ℕ × BitString × BitString) : Bool :=
  (List.range z.2.1).any fun n =>
    let q := (Encodable.decode (α := BitString) n).getD []
    decide (q.length ≤ z.1) &&
      decide (uApprox (List.replicate z.2.1 0) (q, z.2.2.1) = some z.2.2.2)

private theorem shortStageHas_primrec : Primrec shortStageHas := by
  let D := (ℕ × ℕ × BitString × BitString) × ℕ
  have hq : Primrec (fun d : D =>
      (Encodable.decode (α := BitString) d.2).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const [])
  have hh : Primrec (fun d : D => d.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun d : D => d.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hx : Primrec (fun d : D => d.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hp : Primrec (fun d : D => d.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hprefix : Primrec (fun d : D => List.replicate d.1.2.1 (0 : ℕ)) :=
    Primrec.list_replicate.comp ht (Primrec.const 0)
  have hrun := primrec_uApprox hprefix (hq.pair hx)
  have htest := Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.list_length.comp hq) hh)
    (Primrec.eq.decide.comp hrun (Primrec.option_some.comp hp))
  exact list_any_primrec
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) htest.to₂

private theorem shortStageHas_sound {h t : ℕ} {x p : BitString}
    (hp : shortStageHas (h,t,x,p) = true) : uK ∅ p x ≤ h := by
  unfold shortStageHas at hp
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp hp
  let q := (Encodable.decode (α := BitString) n).getD []
  have ht : q.length ≤ h ∧
      uApprox (List.replicate t 0) (q,x) = some p := by
    simpa only [q, Bool.and_eq_true, decide_eq_true_eq] using hn
  have hr := ht.2
  rw [← emptyPrefix_replicate] at hr
  exact (shortProgram_cost (uApprox_sound ∅ t (q,x) p hr)).trans ht.1

private theorem shortStageHas_complete {h : ℕ} {x p : BitString}
    (hp : uK ∅ p x ≤ h) :
    ∃ t₀, ∀ t ≥ t₀, shortStageHas (h,t,x,p) = true := by
  obtain ⟨q, hq, hrun⟩ := shortProgram_exists hp
  obtain ⟨s, hs⟩ := uApprox_complete ∅ (q,x) p hrun
  refine ⟨max s (Encodable.encode q + 1), fun t ht => ?_⟩
  have ht₁ : s ≤ t := (le_max_left _ _).trans ht
  have ht₂ : Encodable.encode q < t :=
    (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans ht)
  unfold shortStageHas
  apply List.any_eq_true.mpr
  refine ⟨Encodable.encode q, List.mem_range.mpr ht₂, ?_⟩
  have hr := hs t ht₁
  rw [emptyPrefix_replicate] at hr
  simp [Encodable.encodek, hq, hr]

private theorem eventualOnList {α : Type*} (l : List α) (P : α → ℕ → Prop)
    (h : ∀ x ∈ l, ∃ t₀, ∀ t ≥ t₀, P x t) :
    ∃ t₀, ∀ t ≥ t₀, ∀ x ∈ l, P x t := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨s, hs⟩ := h a (by simp)
    obtain ⟨u, hu⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨max s u, fun t ht x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs t ((le_max_left _ _).trans ht)
    · exact hu t ((le_max_right _ _).trans ht) x hx

private abbrev ShortParameters := ℕ × ℕ × ℕ × ℕ
private abbrev ShortCertificate := ℕ × List BitString × List BitString

private theorem shortTwoPow_primrec : Primrec (fun n : ℕ => 2 ^ n) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hpow.comp (Primrec.const 2) Primrec.id

private theorem shortInputLength_primrec :
    Primrec (fun a : ShortParameters => shortInputLength a.1 a.2.1 a.2.2.1) := by
  have hh : Primrec (fun a : ShortParameters => a.1) := Primrec.fst
  have hm : Primrec (fun a : ShortParameters => a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun a : ShortParameters => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (shortTwoPow_primrec.comp (Primrec.succ.comp hh))
        (Primrec.nat_add.comp hm (Primrec.const 2))) hk) (Primrec.const 2)

private theorem shortFrequency_primrec :
    Primrec (fun a : ShortParameters =>
      shortFrequency (shortInputLength a.1 a.2.1 a.2.2.1) a.2.1 a.2.2.2) := by
  have hm : Primrec (fun a : ShortParameters => a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun a : ShortParameters => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact shortTwoPow_primrec.comp (Primrec.nat_sub.comp shortInputLength_primrec
    (Primrec.nat_mul.comp hi (Primrec.nat_add.comp hm (Primrec.const 2))))

private def shortWitnessTest
    (a : ShortParameters × ShortCertificate) (x : BitString) : Bool :=
  decide (x.length = shortInputLength a.1.1 a.1.2.1 a.1.2.2.1) &&
    a.2.2.1.all (fun p => shortStageHas (a.1.1,a.2.1,x,p))

private theorem shortWitnessTest_primrec : Primrec₂ shortWitnessTest := by
  let D := (ShortParameters × ShortCertificate) × BitString
  have ha : Primrec (fun d : D => d.1.1) := Primrec.fst.comp Primrec.fst
  have hh : Primrec (fun d : D => d.1.1.1) := Primrec.fst.comp ha
  have ht : Primrec (fun d : D => d.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hS : Primrec (fun d : D => d.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have htest : Primrec₂ (fun (d : D) (p : BitString) =>
      shortStageHas (d.1.1.1,d.1.2.1,d.2,p)) :=
    (shortStageHas_primrec.comp
      ((hh.comp Primrec.fst).pair ((ht.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).to₂
  exact (Primrec.and.comp
    (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd)
      (shortInputLength_primrec.comp ha))
    (list_all_primrec hS htest)).to₂

private def shortCertificateTest (a : ShortParameters × ShortCertificate) : Bool :=
  let S := a.2.2.1
  let W := a.2.2.2
  decide ((_root_.List.dedup S).length = S.length) &&
  decide ((_root_.List.dedup W).length = W.length) &&
  decide (S.length = a.1.2.2.2) &&
  decide (shortFrequency (shortInputLength a.1.1 a.1.2.1 a.1.2.2.1)
    a.1.2.1 a.1.2.2.2 ≤ W.length) &&
  S.all (fun p => decide (p.length ≤ a.1.2.1)) &&
  W.all (shortWitnessTest a)

private theorem shortCertificateTest_primrec : Primrec shortCertificateTest := by
  let D := ShortParameters × ShortCertificate
  have hS : Primrec (fun a : D => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hW : Primrec (fun a : D => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hm : Primrec (fun a : D => a.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun a : D => a.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hsl := Primrec.list_length.comp hS
  have hwl := Primrec.list_length.comp hW
  have hsd := Primrec.eq.decide.comp
    (Primrec.list_length.comp (Kolmogorov.dedup_primrec.comp hS)) hsl
  have hwd := Primrec.eq.decide.comp
    (Primrec.list_length.comp (Kolmogorov.dedup_primrec.comp hW)) hwl
  have hsize := Primrec.eq.decide.comp hsl hi
  have hfreq := Primrec.nat_le.decide.comp
    (shortFrequency_primrec.comp Primrec.fst) hwl
  have hp : Primrec₂ (fun (a : D) (p : BitString) => decide (p.length ≤ a.1.2.1)) :=
    (Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.snd)
      (hm.comp Primrec.fst)).to₂
  have h01 := Primrec.and.comp hsd hwd
  have h012 := Primrec.and.comp h01 hsize
  have h0123 := Primrec.and.comp h012 hfreq
  have h01234 := Primrec.and.comp h0123 (list_all_primrec hS hp)
  exact Primrec.and.comp h01234 (list_all_primrec hW shortWitnessTest_primrec)

private theorem shortCertificateTest_iff (h m k i t : ℕ)
    (S W : List BitString) :
    shortCertificateTest ((h,m,k,i),(t,S,W)) = true ↔
      S.Nodup ∧ W.Nodup ∧ S.length = i ∧
      shortFrequency (shortInputLength h m k) m i ≤ W.length ∧
      (∀ p ∈ S, p.length ≤ m) ∧
      (∀ x ∈ W, x.length = shortInputLength h m k ∧
        ∀ p ∈ S, shortStageHas (h,t,x,p) = true) := by
  simp only [shortCertificateTest, shortWitnessTest, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, _root_.List.nodup_iff_length_dedup_eq, and_assoc]

private def shortCertificateCandidate (z : ShortParameters × ℕ) :
    Option (List BitString) :=
  (Encodable.decode (α := ShortCertificate) z.2).bind fun c =>
    bif shortCertificateTest (z.1,c) then some c.2.1 else none

private theorem shortCertificateCandidate_primrec : Primrec shortCertificateCandidate := by
  let D := (ShortParameters × ℕ) × ShortCertificate
  have hargs : Primrec (fun d : D => (d.1.1,d.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hS : Primrec (fun d : D => d.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.option_bind (Primrec.decode.comp Primrec.snd)
    (Primrec.cond (shortCertificateTest_primrec.comp hargs)
      (Primrec.option_some.comp hS) (Primrec.const none)).to₂

private def shortSelect (a : ShortParameters) : Part (List BitString) :=
  Nat.rfindOpt (fun n => shortCertificateCandidate (a,n))

private theorem shortSelect_partrec : Partrec shortSelect :=
  Partrec.rfindOpt shortCertificateCandidate_primrec.to_comp.to₂

private theorem shortSelect_sound {h m k i : ℕ} {S : List BitString}
    (hS : S ∈ shortSelect (h,m,k,i)) :
    S.Nodup ∧ S.length = i ∧
      shortFrequency (shortInputLength h m k) m i ≤
        (shortWitnesses h m (shortInputLength h m k) S.toFinset).card := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hS
  have hc : shortCertificateCandidate ((h,m,k,i),n) = some S :=
    Option.mem_def.mp hn
  unfold shortCertificateCandidate at hc
  obtain ⟨⟨t,L,W⟩, _, htest⟩ := Option.bind_eq_some_iff.mp hc
  cases he : shortCertificateTest ((h,m,k,i),(t,L,W)) with
  | false => simp [he] at htest
  | true =>
    have hLS : L = S := by simpa [he] using htest
    subst L
    obtain ⟨hnd, hWnd, hlen, hfreq, hplen, hx⟩ :=
      (shortCertificateTest_iff h m k i t S W).mp he
    have hsub : W.toFinset ⊆ shortWitnesses h m (shortInputLength h m k) S.toFinset := by
      intro x hmem
      have hw := hx x (List.mem_toFinset.mp hmem)
      apply mem_shortWitnesses.mpr
      refine ⟨hw.1, fun p hp => mem_shortOutputs.mpr ?_⟩
      have hp' := List.mem_toFinset.mp hp
      exact ⟨hplen p hp', shortStageHas_sound (hw.2 p hp')⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hWnd] at hcard
    exact ⟨hnd, hlen, hfreq.trans hcard⟩

private theorem shortSelect_complete {h m k i : ℕ} (S : Finset BitString)
    (hi : S.card = i)
    (hf : shortFrequency (shortInputLength h m k) m i ≤
      (shortWitnesses h m (shortInputLength h m k) S).card) :
    (shortSelect (h,m,k,i)).Dom := by
  let N := shortInputLength h m k
  let W := shortWitnesses h m N S
  have hfreqPos : 0 < shortFrequency N m i := by
    unfold shortFrequency
    exact Nat.pow_pos Nat.two_pos
  have hW : W.Nonempty := Finset.card_pos.mp (hfreqPos.trans_le hf)
  obtain ⟨_,hx₀⟩ := hW
  have hp (p : BitString) (hp : p ∈ S) : p.length ≤ m :=
    (mem_shortOutputs.mp ((mem_shortWitnesses.mp hx₀).2 hp)).1
  have hstage : ∀ x ∈ W.toList, ∃ t₀, ∀ t ≥ t₀,
      ∀ p ∈ S.toList, shortStageHas (h,t,x,p) = true := by
    intro x hx
    apply eventualOnList
    intro p hp'
    exact shortStageHas_complete (mem_shortOutputs.mp
      ((mem_shortWitnesses.mp (Finset.mem_toList.mp hx)).2
        (Finset.mem_toList.mp hp'))).2
  obtain ⟨t, ht⟩ := eventualOnList W.toList
    (fun x t => ∀ p ∈ S.toList, shortStageHas (h,t,x,p) = true) hstage
  have hcert : shortCertificateTest ((h,m,k,i),(t,S.toList,W.toList)) = true := by
    apply (shortCertificateTest_iff h m k i t _ _).mpr
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.length_toList] using hi
    · simpa only [Finset.length_toList, W, N] using hf
    · exact fun p hmem => hp p (Finset.mem_toList.mp hmem)
    · intro x hx
      exact ⟨(mem_shortWitnesses.mp (Finset.mem_toList.mp hx)).1,
        ht t le_rfl x hx⟩
  apply Nat.rfindOpt_dom.mpr
  refine ⟨Encodable.encode ((t,S.toList,W.toList) : ShortCertificate), S.toList, ?_⟩
  apply Option.mem_def.mpr
  simp [shortCertificateCandidate, Encodable.encodek, hcert]

private def shortDescription (h m k i j : ℕ) : BitString :=
  pairCode (natBits h) (pairCode (natBits m) (pairCode (natBits k)
    (pairCode (natBits i) (natBits j))))

private def shortTokens (w : BitString) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let m := decodeSecond w
  let k := decodeSecond m
  let i := decodeSecond k
  (decodeBits (decodeFirst w), decodeBits (decodeFirst m),
    decodeBits (decodeFirst k), decodeBits (decodeFirst i), decodeBits (decodeSecond i))

private theorem shortTokens_computable : Computable shortTokens := by
  have hm := decodeSecond_computable
  have hk := decodeSecond_computable.comp hm
  have hi := decodeSecond_computable.comp hk
  have hr := decodeBits_computable.comp decodeFirst_computable
  exact hr.pair ((hr.comp hm).pair ((hr.comp hk).pair
    ((hr.comp hi).pair (decodeBits_computable.comp (decodeSecond_computable.comp hi)))))

private theorem shortTokens_description (h m k i j : ℕ) :
    shortTokens (shortDescription h m k i j) = (h,m,k,i,j) := by
  have hb (n : ℕ) : decodeBits (natBits n) = n := decodeBits_natBits n
  simp only [shortTokens, shortDescription, decodeFirst_pairCode, decodeSecond_pairCode, hb]

private def shortDecode (z : BitString × BitString) : Part BitString :=
  let a := shortTokens z.2
  (shortSelect (a.1,a.2.1,a.2.2.1,a.2.2.2.1)).map
    (fun L => L.getD a.2.2.2.2 [])

private theorem shortDecode_partrec : Partrec shortDecode := by
  let D := BitString × BitString
  have ht := shortTokens_computable.comp (Computable.snd : Computable (fun z : D => z.2))
  have hh := Computable.fst.comp ht
  have hm := (Computable.fst.comp Computable.snd).comp ht
  have hk := (Computable.fst.comp (Computable.snd.comp Computable.snd)).comp ht
  have hi := (Computable.fst.comp (Computable.snd.comp
    (Computable.snd.comp Computable.snd))).comp ht
  have hj := (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp Computable.snd))).comp ht
  have hget : Computable₂ (fun (z : D) (L : List BitString) =>
      L.getD (shortTokens z.2).2.2.2.2 []) :=
    ((Primrec.list_getD ([] : BitString)).to_comp.comp Computable.snd
      (hj.comp Computable.fst)).to₂
  exact (shortSelect_partrec.comp (hh.pair (hm.pair (hk.pair hi)))).map hget

private theorem shortBits_le_clog (n : ℕ) :
    (natBits n).length ≤ Nat.clog 2 (n + 2) := by
  change (Nat.bits n).length ≤ Nat.clog 2 (n + 2)
  rw [Nat.size_eq_bits_len, Nat.size_le]
  exact (show n < n + 2 by omega).trans_le (Nat.le_pow_clog (by decide) _)

private theorem shortDescription_length (h m k i j : ℕ)
    (hi : i < 2 ^ (h + 1)) (hj : j < i) :
    (shortDescription h m k i j).length ≤
      9 * (h + Nat.clog 2 (m + 2) + Nat.clog 2 (k + 2) + 1) := by
  have hh : (natBits h).length ≤ h := length_natBits_le h
  have hm := shortBits_le_clog m
  have hk := shortBits_le_clog k
  have hi' : (natBits i).length ≤ h + 1 := by
    change (Nat.bits i).length ≤ h + 1
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact hi
  have hj' : (natBits j).length ≤ h + 1 := by
    change (Nat.bits j).length ≤ h + 1
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact hj.trans hi
  simp only [shortDescription, length_pairCode]
  omega

private theorem shortSelected_description :
    ∃ c : ℕ, ∀ (h m k i : ℕ) (S : List BitString),
      i < 2 ^ (h + 1) → S.length = i → S ∈ shortSelect (h,m,k,i) →
      ∀ p ∈ S, uK ∅ p [] ≤
        c * (h + Nat.clog 2 (m + 2) + Nat.clog 2 (k + 2) + 1) := by
  obtain ⟨d, hd⟩ := uK_le_literal_advice shortDecode shortDecode_partrec
  let e := uK ∅ ([] : BitString) [] + d
  refine ⟨27 + e, fun h m k i S hi hlen hS p hp => ?_⟩
  obtain ⟨j,hj,hp'⟩ := List.mem_iff_getElem.mp hp
  let a := shortDescription h m k i j
  have hmem : p ∈ shortDecode ([],a) := by
    unfold shortDecode
    rw [show shortTokens ([],a).2 = (h,m,k,i,j) from shortTokens_description h m k i j]
    apply (Part.mem_map_iff _).mpr
    refine ⟨S, hS, ?_⟩
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some] using hp'
  have hcost := hd ∅ [] a p [] hmem
  have hlen' := shortDescription_length h m k i j hi (hlen ▸ hj)
  let L := h + Nat.clog 2 (m + 2) + Nat.clog 2 (k + 2) + 1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hbase : a.length ≤ 9 * L := hlen'
  have hbits : (natBits a.length).length ≤ a.length := length_natBits_le a.length
  have hsizeBound : a.length + 2 * (natBits a.length).length ≤ 27 * L := by
    omega
  have hsmall : uK ∅ p [] ≤ (uK ∅ [] [] + d) + 27 * L := by
    omega
  have he' : uK ∅ [] [] + d ≤ (uK ∅ [] [] + d) * L := by
    calc
      uK ∅ [] [] + d = (uK ∅ [] [] + d) * 1 := by simp
      _ ≤ (uK ∅ [] [] + d) * L := Nat.mul_le_mul_left _ hL
  have htarget : uK ∅ p [] ≤ 27 * L + e * L := by
    dsimp [e]
    calc
      uK ∅ p [] ≤ (uK ∅ [] [] + d) + 27 * L := hsmall
      _ ≤ (uK ∅ [] [] + d) * L + 27 * L :=
        Nat.add_le_add_right he' _
      _ = 27 * L + (uK ∅ [] [] + d) * L := Nat.add_comm _ _
  change uK ∅ p [] ≤ (27 + e) * L
  rw [Nat.add_mul]
  exact htarget

private def shortLowWords (k : ℕ) : Finset BitString :=
  if k = 0 then ∅ else generatedWords (uniformOraclePrefix ∅) [] (k - 1)

private theorem shortLowWords_card (k : ℕ) :
    (shortLowWords k).card < 2 ^ k := by
  cases k with
  | zero => simp [shortLowWords]
  | succ n =>
    have hc := card_generatedWordsLe (uniformOraclePrefix ∅) [] n
    have hl := length_programsLe_add_one n
    simpa only [shortLowWords, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using
      (show (generatedWords (uniformOraclePrefix ∅) [] n).card < 2 ^ (n+1) by omega)

private theorem shortLowWords_mem {k : ℕ} {w : BitString} (hw : uK ∅ w [] < k) :
    w ∈ shortLowWords k := by
  have hk : k ≠ 0 := by omega
  simp only [shortLowWords, hk, ite_false]
  exact shortGenerated_mem (show uK ∅ w [] ≤ k-1 by omega)

/-- Finite nonextraction with bounded conditional descriptions, in the sense of
Vereshchagin–Vyugin (ECCC TR00-035). This is the finite string obstruction to the all-point uniformity asserted
in Lemma 8 of arXiv:1612.00143v3 and arXiv:2102.00134v3:
there is an input of the prescribed length with unconditional prefix complexity
at least k whose short bounded conditional outputs have low unconditional
prefix complexity. -/
theorem short_conditional_outputs_low_complexity :
    ∃ c : ℕ, ∀ h m k : ℕ,
      ∃ w : BitString,
        w.length = 2 ^ (h + 1) * (m + 2) + k + 2 ∧
        k ≤ uK ∅ w [] ∧
        ∀ p : BitString, p.length ≤ m →
          uK ∅ p w ≤ h →
          uK ∅ p [] ≤
            c * (h + Nat.clog 2 (m + 2) + Nat.clog 2 (k + 2) + 1) := by
  classical
  obtain ⟨c,hc⟩ := shortSelected_description
  refine ⟨c, fun h m k => ?_⟩
  let B := 2 ^ (h + 1)
  let N := shortInputLength h m k
  let T := shortFrequency N m
  let W := shortWitnesses h m N
  let P := fun i : ℕ => ∃ S : Finset BitString, S.card = i ∧ T i ≤ (W S).card
  have hzero : P 0 := by
    refine ⟨∅, by simp, ?_⟩
    have he : W ∅ = stringsOfLength N := by
      ext x
      simp [W, shortWitnesses]
    rw [he, card_stringsOfLength]
    simp [T, shortFrequency]
  let i := Nat.findGreatest P B
  obtain ⟨S₀,hS₀,hfreq₀⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le B) hzero
  have hdom : (shortSelect (h,m,k,i)).Dom :=
    shortSelect_complete S₀ hS₀ hfreq₀
  obtain ⟨L,hL⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨hnd,hlen,hfreq⟩ := shortSelect_sound hL
  let S := L.toFinset
  have hcardS : S.card = i := by
    rw [List.toFinset_card_of_nodup hnd]
    exact hlen
  have hfreqS : T i ≤ (W S).card := hfreq
  have hfreqPos : 0 < T i := by
    dsimp [T, shortFrequency]
    exact Nat.pow_pos Nat.two_pos
  have hW : (W S).Nonempty :=
    Finset.card_pos.mp (hfreqPos.trans_le hfreqS)
  obtain ⟨x,hx⟩ := hW
  have hSlt := (Finset.card_le_card (mem_shortWitnesses.mp hx).2).trans_lt
    (shortOutputs_card h m x)
  have hi : i < B := by simpa only [hcardS, B] using hSlt
  let U := (programsLe m).toFinset \ S
  let bad := U.biUnion (fun v => W (insert v S))
  have hnext (v : BitString) (hv : v ∈ U) : (W (insert v S)).card < T (i+1) := by
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have he : (insert v S).card = i+1 := by
      rw [Finset.card_insert_of_notMem hvS, hcardS]
    by_contra hn
    have hP : P (i+1) := ⟨insert v S,he,le_of_not_gt hn⟩
    have hle : i+1 ≤ i := Nat.le_findGreatest (P := P) (by omega) hP
    omega
  have hU : U.card ≤ 2 ^ (m+1) := by
    have hcU := Finset.card_le_card (show U ⊆ (programsLe m).toFinset from Finset.sdiff_subset)
    have hp := List.toFinset_card_le (programsLe m)
    have hm := length_programsLe_add_one m
    omega
  let Q := 2 ^ (m+1) * T (i+1)
  have hbad : bad.card ≤ Q := by
    calc
      bad.card ≤ ∑ v ∈ U, (W (insert v S)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ U, T (i+1) := Finset.sum_le_sum (fun v hv => (hnext v hv).le)
      _ = U.card * T (i+1) := by simp
      _ ≤ Q := Nat.mul_le_mul_right _ hU
  have hmul : (i+1) * (m+2) ≤ B * (m+2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp : N - i*(m+2) = (N - (i+1)*(m+2)) + (m+2) := by
    have hN : N = B*(m+2)+k+2 := rfl
    rw [Nat.add_mul, one_mul] at hmul ⊢
    omega
  have hdouble : T i = Q * 2 := by
    dsimp only [T, Q, shortFrequency]
    rw [hexp, pow_add, show m+2 = (m+1)+1 by omega, pow_succ]
    ring
  have hkexp : k ≤ N - (i+1)*(m+2) := by
    have hN : N = B*(m+2)+k+2 := rfl
    omega
  have hkQ : 2 ^ k ≤ Q := by
    have hpow : 2 ^ k ≤ T (i+1) := Nat.pow_le_pow_right (by decide) hkexp
    have hone : 1 ≤ 2 ^ (m+1) := Nat.succ_le_of_lt (Nat.pow_pos Nat.two_pos)
    calc
      2 ^ k ≤ T (i+1) := hpow
      _ = 1 * T (i+1) := by simp
      _ ≤ Q := Nat.mul_le_mul_right _ hone
  have hlow := shortLowWords_card k
  have havoid : (bad ∪ shortLowWords k).card < T i := by
    have hu := Finset.card_union_le bad (shortLowWords k)
    omega
  have hex : ∃ w ∈ W S, w ∉ bad ∪ shortLowWords k := by
    by_contra hn
    have hsub : W S ⊆ bad ∪ shortLowWords k := by
      intro w hw
      by_contra hh
      exact hn ⟨w,hw,hh⟩
    exact (not_lt_of_ge (hfreqS.trans (Finset.card_le_card hsub))) havoid
  obtain ⟨w,hw,havoidw⟩ := hex
  have hw' := mem_shortWitnesses.mp hw
  refine ⟨w,hw'.1,?_,fun p hplen hp => ?_⟩
  · by_contra hn
    exact havoidw (Finset.mem_union_right _ (shortLowWords_mem (lt_of_not_ge hn)))
  · have hpS : p ∈ S := by
      by_contra hn
      have hpU : p ∈ U :=
        Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (mem_programsLe m p hplen),hn⟩
      have hwp : w ∈ W (insert p S) := by
        apply mem_shortWitnesses.mpr
        refine ⟨hw'.1,fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact mem_shortOutputs.mpr ⟨hplen,hp⟩
        · exact hw'.2 hv
      exact havoidw (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hpU,hwp⟩))
    exact hc h m k i L hi hlen hL p (List.mem_toFinset.mp hpS)

end

end Kolmogorov.PointToSet
