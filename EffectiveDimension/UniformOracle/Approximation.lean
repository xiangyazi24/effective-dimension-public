/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.Invariance

/-!
# Finite approximation of the uniform machine

`uApprox l q` runs the algorithm of `uniformOraclePrefix` on the input `q` with every oracle
query answered from the finite list `l`, and with all searches bounded by `l.length`. It is a
primitive recursive function of `(l, q)` (`primrec_uApprox`), and on characteristic prefixes it
is sound (`uApprox_sound`) and eventually complete (`uApprox_complete`):

* `uApprox (charPrefix O u) q = some x → x ∈ uniformOraclePrefix O q`;
* `x ∈ uniformOraclePrefix O q → ∃ u₀, ∀ u ≥ u₀, uApprox (charPrefix O u) q = some x`.

So the uniform machine is itself given by one string operator, uniformly in the oracle. This is
what lets the uniform invariance theorem apply to machines that call the uniform machine
relative to a modified oracle.
-/

namespace Kolmogorov.PointToSet

open Nat.Partrec (Code)

/-! ### Searches over an initial segment of `ℕ` -/

/-- `findSome?` as a right fold. -/
theorem findSome?_eq_foldr' {β σ : Type*} (l : List β) (g : β → Option σ) :
    l.findSome? g = l.foldr (fun b s => (g b).or s) none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.foldr_cons, ← ih]
    cases g a <;> rfl

/-- `findSome?` only depends on the values of the function on the list. -/
theorem findSome?_congr' {β σ : Type*} {l : List β} {f g : β → Option σ}
    (h : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.findSome?_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- A conjunction fold only depends on the tests of the members of the list. -/
theorem foldr_and_congr' {l : List ℕ} {f g : ℕ → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.foldr (fun n acc => f n && acc) true = l.foldr (fun n acc => g n && acc) true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The first success of a search over `0, …, t-1`. -/
theorem findSome?_range_eq_some_iff {σ : Type*} {f : ℕ → Option σ} {t : ℕ} {x : σ} :
    (List.range t).findSome? f = some x ↔ ∃ i < t, f i = some x ∧ ∀ j < i, f j = none := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.findSome?_append]
    cases h : (List.range t).findSome? f with
    | some y =>
      obtain ⟨i', hi', hfi', hmin'⟩ := (ih (x := y)).mp h
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨i', by omega, hfi', hmin'⟩
      · rintro ⟨i, hi, hfi, hmin⟩
        rcases lt_trichotomy i i' with hlt | heq | hgt
        · rw [hmin' i hlt] at hfi; cases hfi
        · subst heq; rw [hfi'] at hfi; exact Option.some.inj hfi
        · rw [hmin i' hgt] at hfi'; cases hfi'
    | none =>
      have hnone : ∀ j < t, f j = none := fun j hj =>
        List.findSome?_eq_none_iff.mp h j (List.mem_range.mpr hj)
      simp only [Option.none_or, List.findSome?_singleton]
      constructor
      · intro hx
        exact ⟨t, by omega, hx, hnone⟩
      · rintro ⟨i, hi, hfi, _⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [hnone i hlt] at hfi; cases hfi
        · exact hfi

/-- No success in a search over `0, …, t-1`. -/
theorem findSome?_range_eq_none_iff {σ : Type*} {f : ℕ → Option σ} {t : ℕ} :
    (List.range t).findSome? f = none ↔ ∀ j < t, f j = none := by
  rw [List.findSome?_eq_none_iff]
  simp [List.mem_range]

/-- A bounded search is primitive recursive. -/
theorem primrec_findSome_range {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℕ} {g : α → ℕ → Option σ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (List.range (f a)).findSome? (g a)) := by
  have hor : Primrec₂ (fun (o₁ o₂ : Option σ) => o₁.or o₂) :=
    Primrec.option_orElse.of_eq fun o₁ o₂ => by cases o₁ <;> rfl
  have hh : Primrec₂ (fun (a : α) (q : ℕ × Option σ) => (g a q.1).or q.2) :=
    (hor.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr (Primrec.list_range.comp hf) (Primrec.const none) hh).of_eq ?_
  intro a
  rw [findSome?_eq_foldr']

/-- A bounded conjunction is primitive recursive. -/
theorem primrec_foldr_and_range {α : Type*} [Primcodable α]
    {f : α → ℕ} {g : α → ℕ → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (List.range (f a)).foldr (fun n acc => g a n && acc) true) := by
  have hh : Primrec₂ (fun (a : α) (q : ℕ × Bool) => g a q.1 && q.2) :=
    (Primrec.and.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr (Primrec.list_range.comp hf) (Primrec.const true) hh

/-- `bif b then some a else none` is `some c` exactly when `b` holds and `a = c`. -/
theorem cond_some_none_eq_some {β : Type*} {b : Bool} {a c : β} :
    (bif b then some a else none) = some c ↔ b = true ∧ a = c := by
  cases b <;> simp

/-- `bif b then some a else none` is `none` exactly when `b` fails. -/
theorem cond_some_none_eq_none {β : Type*} {b : Bool} {a : β} :
    (bif b then some a else none) = none ↔ b = false := by
  cases b <;> simp

/-! ### The finite approximants -/

/-- One bounded test of `oracleStage`, with the oracle prefix read from a finite list. -/
def finTest (l : List ℕ) (e m r : ℕ) : Option ℕ :=
  Code.evaln (Nat.unpair r).2 (Denumerable.ofNat Code e)
    (Encodable.encode (l.take (Nat.unpair r).1, m))

/-- The finite analogue of `oracleStage`. -/
def finStage (l : List ℕ) (t e m : ℕ) : Option ℕ :=
  (List.range t).findSome? (finTest l e m)

/-- The finite analogue of `uStageCandidate`. -/
def finCandidate (l : List ℕ) (e : ℕ) (w : BitString) (n : ℕ) : Option BitString :=
  (Encodable.decode n.unpair.1 : Option BitString).bind fun p =>
    bif (finStage l (n.unpair.2 + 1) e (Encodable.encode (p, w))).isSome then some p else none

/-- The finite analogue of the acceptance check of the prefix filter. -/
def finCheck (l : List ℕ) (e : ℕ) (p w : BitString) (N : ℕ) : Bool :=
  (List.range N).foldr (fun n acc => uCandidateAllows (finCandidate l e w n) p && acc) true

/-- The finite analogue of the prefix filter `uniformFilter`. -/
def finFilter (l : List ℕ) (e : ℕ) (p w : BitString) : Option BitString :=
  ((List.range l.length).findSome? fun N =>
      bif decide (finCandidate l e w N = some p) then some N else none).bind fun N =>
    bif finCheck l e p w N then
      ((List.range l.length).findSome? fun t => finStage l t e (Encodable.encode (p, w))).map
        (fun r => (Encodable.decode r : Option BitString).getD [])
    else none

/-- The finite approximant of the uniform machine. -/
def uApprox (l : List ℕ) (q : BitString × BitString) : Option BitString :=
  bif decide ((q.1.takeWhile id).length < q.1.length) then
    finFilter l (q.1.takeWhile id).length (q.1.drop ((q.1.takeWhile id).length + 1)) q.2
  else none

/-! ### Primitive recursiveness -/

section Primrec

variable {α : Type*} [Primcodable α]

theorem primrec_finTest {L : α → List ℕ} {E M R : α → ℕ} (hL : Primrec L) (hE : Primrec E)
    (hM : Primrec M) (hR : Primrec R) :
    Primrec (fun a => finTest (L a) (E a) (M a) (R a)) := by
  unfold finTest
  have hr2 : Primrec (fun a => (Nat.unpair (R a)).2) := Primrec.snd.comp (Primrec.unpair.comp hR)
  have hr1 : Primrec (fun a => (Nat.unpair (R a)).1) := Primrec.fst.comp (Primrec.unpair.comp hR)
  have hcode : Primrec (fun a => (Denumerable.ofNat Code (E a))) := (Primrec.ofNat Code).comp hE
  have htake : Primrec (fun a => (L a).take (Nat.unpair (R a)).1) := Primrec.list_take.comp hr1 hL
  have henc : Primrec (fun a => Encodable.encode ((L a).take (Nat.unpair (R a)).1, M a)) :=
    Primrec.encode.comp (htake.pair hM)
  exact Code.primrec_evaln.comp ((hr2.pair hcode).pair henc)

theorem primrec_finStage {L : α → List ℕ} {T E M : α → ℕ} (hL : Primrec L) (hT : Primrec T)
    (hE : Primrec E) (hM : Primrec M) :
    Primrec (fun a => finStage (L a) (T a) (E a) (M a)) := by
  unfold finStage
  exact primrec_findSome_range hT
    (primrec_finTest (hL.comp Primrec.fst) (hE.comp Primrec.fst) (hM.comp Primrec.fst)
      Primrec.snd).to₂

theorem primrec_finCandidate {L : α → List ℕ} {E N : α → ℕ} {W : α → BitString}
    (hL : Primrec L) (hE : Primrec E) (hW : Primrec W) (hN : Primrec N) :
    Primrec (fun a => finCandidate (L a) (E a) (W a) (N a)) := by
  unfold finCandidate
  have hdec : Primrec (fun a => (Encodable.decode (N a).unpair.1 : Option BitString)) :=
    Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp hN))
  have hstage : Primrec (fun q : α × BitString =>
      finStage (L q.1) ((N q.1).unpair.2 + 1) (E q.1) (Encodable.encode (q.2, W q.1))) :=
    primrec_finStage (hL.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp (hN.comp Primrec.fst))))
      (hE.comp Primrec.fst) (Primrec.encode.comp (Primrec.snd.pair (hW.comp Primrec.fst)))
  have hbody : Primrec₂ (fun (a : α) (p : BitString) =>
      bif (finStage (L a) ((N a).unpair.2 + 1) (E a) (Encodable.encode (p, W a))).isSome
        then some p else none) :=
    (Primrec.cond (Primrec.option_isSome.comp hstage) (Primrec.option_some.comp Primrec.snd)
      (Primrec.const none)).to₂
  exact Primrec.option_bind hdec hbody

theorem primrec_uCandidateAllows :
    Primrec (fun t : Option BitString × BitString => uCandidateAllows t.1 t.2) := by
  have hgood : Primrec (fun qp : BitString × BitString =>
      decide ¬ (qp.1 ≠ qp.2 ∧ (qp.1 <+: qp.2 ∨ qp.2 <+: qp.1))) := by
    have heq : Primrec (fun qp : BitString × BitString => decide (qp.1 = qp.2)) :=
      Primrec.eq.decide
    have hpre := decide_prefix_primrec
    have hrev := decide_prefix_primrec.comp (Primrec.snd.pair Primrec.fst)
    refine (Primrec.not.comp
      (Primrec.and.comp (Primrec.not.comp heq) (Primrec.or.comp hpre hrev))).of_eq ?_
    intro qp
    by_cases h1 : qp.1 = qp.2 <;> by_cases h2 : qp.1 <+: qp.2 <;>
      by_cases h3 : qp.2 <+: qp.1 <;> simp_all
  refine (Primrec.option_casesOn Primrec.fst (Primrec.const true)
    (hgood.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to₂).of_eq fun t => ?_
  cases t.1 <;> rfl

theorem primrec_finCheck {L : α → List ℕ} {E N : α → ℕ} {P W : α → BitString}
    (hL : Primrec L) (hE : Primrec E) (hP : Primrec P) (hW : Primrec W) (hN : Primrec N) :
    Primrec (fun a => finCheck (L a) (E a) (P a) (W a) (N a)) := by
  unfold finCheck
  exact primrec_foldr_and_range hN
    (primrec_uCandidateAllows.comp
      ((primrec_finCandidate (hL.comp Primrec.fst) (hE.comp Primrec.fst) (hW.comp Primrec.fst)
        Primrec.snd).pair (hP.comp Primrec.fst))).to₂

theorem primrec_finFilter {L : α → List ℕ} {E : α → ℕ} {P W : α → BitString}
    (hL : Primrec L) (hE : Primrec E) (hP : Primrec P) (hW : Primrec W) :
    Primrec (fun a => finFilter (L a) (E a) (P a) (W a)) := by
  unfold finFilter
  have hlen : Primrec (fun a => (L a).length) := Primrec.list_length.comp hL
  have hsearch : Primrec (fun a => (List.range (L a).length).findSome? fun N =>
      bif decide (finCandidate (L a) (E a) (W a) N = some (P a)) then some N else none) := by
    refine primrec_findSome_range hlen ?_
    have hc : Primrec (fun q : α × ℕ => finCandidate (L q.1) (E q.1) (W q.1) q.2) :=
      primrec_finCandidate (hL.comp Primrec.fst) (hE.comp Primrec.fst) (hW.comp Primrec.fst)
        Primrec.snd
    have hd : Primrec (fun q : α × ℕ =>
        decide (finCandidate (L q.1) (E q.1) (W q.1) q.2 = some (P q.1))) :=
      Primrec.eq.decide.comp hc (Primrec.option_some.comp (hP.comp Primrec.fst))
    exact (Primrec.cond hd (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  have hstages : Primrec (fun a => (List.range (L a).length).findSome? fun t =>
      finStage (L a) t (E a) (Encodable.encode (P a, W a))) :=
    primrec_findSome_range hlen
      (primrec_finStage (hL.comp Primrec.fst) Primrec.snd (hE.comp Primrec.fst)
        (Primrec.encode.comp ((hP.comp Primrec.fst).pair (hW.comp Primrec.fst)))).to₂
  have hdecode : Primrec (fun r : ℕ => (Encodable.decode r : Option BitString).getD []) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hout : Primrec (fun a => ((List.range (L a).length).findSome? fun t =>
      finStage (L a) t (E a) (Encodable.encode (P a, W a))).map
        (fun r => (Encodable.decode r : Option BitString).getD [])) :=
    Primrec.option_map hstages (hdecode.comp Primrec.snd).to₂
  have hbody : Primrec₂ (fun (a : α) (N : ℕ) =>
      bif finCheck (L a) (E a) (P a) (W a) N then
        ((List.range (L a).length).findSome? fun t =>
          finStage (L a) t (E a) (Encodable.encode (P a, W a))).map
            (fun r => (Encodable.decode r : Option BitString).getD [])
      else none) :=
    (Primrec.cond
      (primrec_finCheck (hL.comp Primrec.fst) (hE.comp Primrec.fst) (hP.comp Primrec.fst)
        (hW.comp Primrec.fst) Primrec.snd)
      (hout.comp Primrec.fst) (Primrec.const none)).to₂
  exact Primrec.option_bind hsearch hbody

theorem primrec_uApprox {L : α → List ℕ} {Q : α → BitString × BitString}
    (hL : Primrec L) (hQ : Primrec Q) :
    Primrec (fun a => uApprox (L a) (Q a)) := by
  unfold uApprox
  have hp : Primrec (fun a => (Q a).1) := Primrec.fst.comp hQ
  have htw : Primrec (fun a => ((Q a).1.takeWhile id).length) :=
    Primrec.list_length.comp ((Primrec.list_takeWhile Primrec.id).comp hp)
  have hguard : Primrec (fun a => decide (((Q a).1.takeWhile id).length < (Q a).1.length)) :=
    primrec_decide_nat_lt.comp (htw.pair (Primrec.list_length.comp hp))
  have hdrop : Primrec (fun a => (Q a).1.drop (((Q a).1.takeWhile id).length + 1)) :=
    Primrec.list_drop.comp (Primrec.succ.comp htw) hp
  exact Primrec.cond hguard (primrec_finFilter hL htw hdrop (Primrec.snd.comp hQ))
    (Primrec.const none)

end Primrec

/-! ### Agreement with the oracle computation on characteristic prefixes -/

/-- A finite stage on a long enough characteristic prefix is the oracle stage. -/
theorem finStage_charPrefix (O : Set ℕ) {t u : ℕ} (htu : t ≤ u) (e m : ℕ) :
    finStage (charPrefix O u) t e m = oracleStage O t e m := by
  unfold finStage oracleStage
  apply findSome?_congr'
  intro r hr
  have hr' := List.mem_range.mp hr
  have h1 : (Nat.unpair r).1 ≤ u := le_trans (Nat.unpair_left_le r) (by omega)
  simp only [finTest]
  rw [take_charPrefix O h1]
  rfl

/-- A finite candidate on a long enough characteristic prefix is the oracle candidate. -/
theorem finCandidate_charPrefix (O : Set ℕ) {n u : ℕ} (hn : n < u) (e : ℕ) (w : BitString) :
    finCandidate (charPrefix O u) e w n = uStageCandidate O e w n := by
  unfold finCandidate uStageCandidate
  cases (Encodable.decode n.unpair.1 : Option BitString) with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    rw [finStage_charPrefix O (by have := Nat.unpair_right_le n; omega)]
    exact cond_eq_ite _ _ _

/-- A finite check on a long enough characteristic prefix is the oracle check. -/
theorem finCheck_charPrefix (O : Set ℕ) {N u : ℕ} (hN : N ≤ u) (e : ℕ) (p w : BitString) :
    finCheck (charPrefix O u) e p w N =
      (List.range N).foldr (fun n acc => uCandidateAllows (uStageCandidate O e w n) p && acc)
        true := by
  unfold finCheck
  apply foldr_and_congr'
  intro n hn
  rw [finCandidate_charPrefix O (lt_of_lt_of_le (List.mem_range.mp hn) hN)]

/-- A successful oracle stage is an output of the oracle evaluator. -/
theorem mem_oracleEval_of_stage {O : Set ℕ} {e m t r : ℕ} (h : oracleStage O t e m = some r) :
    r ∈ oracleEval O e m := by
  have hmono : ∀ {a t s : ℕ}, t ≤ s →
      a ∈ oracleStage O t e m → a ∈ oracleStage O s e m := by
    intro a t s hts ha
    exact Option.mem_def.mpr (oracleStage_persistent O e m a t s hts (Option.mem_def.mp ha))
  exact (Nat.rfindOpt_mono hmono).mpr ⟨t, h⟩

/-- Soundness of the finite filter. -/
theorem finFilter_sound (O : Set ℕ) (u e : ℕ) (p w x : BitString)
    (h : finFilter (charPrefix O u) e p w = some x) : x ∈ uniformFilter O e (p, w) := by
  unfold finFilter at h
  obtain ⟨N, hN, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨N', hN'u, hfN, hmin⟩ := findSome?_range_eq_some_iff.mp hN
  obtain ⟨hdec, rfl⟩ := cond_some_none_eq_some.mp hfN
  have hcand : uStageCandidate O e w N' = some p := by
    rw [length_charPrefix] at hN'u
    rw [← finCandidate_charPrefix O hN'u]
    exact of_decide_eq_true hdec
  rw [length_charPrefix] at hN'u
  have hmin' : ∀ j < N', uStageCandidate O e w j ≠ some p := by
    intro j hj
    have := cond_some_none_eq_none.mp (hmin j hj)
    rw [← finCandidate_charPrefix O (u := u) (by omega)]
    exact of_decide_eq_false this
  cases hc : finCheck (charPrefix O u) e p w N' with
  | false => rw [hc] at h2; simp at h2
  | true =>
    rw [hc, Bool.cond_true] at h2
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨t, htu, hft, _⟩ := findSome?_range_eq_some_iff.mp hr
    rw [length_charPrefix] at htu
    rw [finStage_charPrefix O htu.le] at hft
    rw [finCheck_charPrefix O hN'u.le] at hc
    simp only [uniformFilter, Part.mem_bind_iff]
    refine ⟨N', Nat.mem_rfind.mpr ⟨?_, fun hm => ?_⟩, ?_⟩
    · simp [hcand]
    · simp [hmin' _ hm]
    · rw [hc, Bool.cond_true]
      exact Part.mem_map_iff _ |>.mpr ⟨r, mem_oracleEval_of_stage hft, rfl⟩

/-- Eventual completeness of the finite filter. -/
theorem finFilter_complete (O : Set ℕ) (e : ℕ) (p w x : BitString)
    (h : x ∈ uniformFilter O e (p, w)) :
    ∃ u₀, ∀ u ≥ u₀, finFilter (charPrefix O u) e p w = some x := by
  simp only [uniformFilter, Part.mem_bind_iff] at h
  obtain ⟨N, hN, hx⟩ := h
  have hspec := Nat.mem_rfind.mp hN
  have hcand : uStageCandidate O e w N = some p :=
    of_decide_eq_true (Part.mem_some_iff.mp hspec.1).symm
  have hmin : ∀ m < N, uStageCandidate O e w m ≠ some p := fun m hm =>
    of_decide_eq_false (Part.mem_some_iff.mp (hspec.2 hm)).symm
  cases hc : (List.range N).foldr
      (fun n acc => uCandidateAllows (uStageCandidate O e w n) p && acc) true with
  | false => rw [hc] at hx; simp at hx
  | true =>
    rw [hc, Bool.cond_true] at hx
    obtain ⟨r, hr, rfl⟩ := (Part.mem_map_iff _).mp hx
    obtain ⟨t₀, ht₀⟩ := Nat.rfindOpt_spec hr
    have ht₀' : oracleStage O t₀ e (Encodable.encode (p, w)) = some r := Option.mem_def.mp ht₀
    refine ⟨max (N + 1) (t₀ + 1), fun u hu => ?_⟩
    have hNu : N < u := by omega
    have htu : t₀ < u := by omega
    unfold finFilter
    have hfind : ((List.range (charPrefix O u).length).findSome? fun N' =>
        bif decide (finCandidate (charPrefix O u) e w N' = some p) then some N' else none) =
          some N := by
      rw [findSome?_range_eq_some_iff]
      refine ⟨N, by simpa using hNu, ?_, ?_⟩
      · rw [finCandidate_charPrefix O hNu, hcand]
        simp
      · intro j hj
        rw [finCandidate_charPrefix O (by omega)]
        simp [hmin j hj]
    have hstage : ((List.range (charPrefix O u).length).findSome? fun t =>
        finStage (charPrefix O u) t e (Encodable.encode (p, w))) = some r := by
      cases hs : ((List.range (charPrefix O u).length).findSome? fun t =>
          finStage (charPrefix O u) t e (Encodable.encode (p, w))) with
      | none =>
        have := findSome?_range_eq_none_iff.mp hs t₀ (by simpa using htu)
        rw [finStage_charPrefix O htu.le, ht₀'] at this
        cases this
      | some r' =>
        obtain ⟨t', ht'u, ht', _⟩ := findSome?_range_eq_some_iff.mp hs
        rw [length_charPrefix] at ht'u
        rw [finStage_charPrefix O ht'u.le] at ht'
        have h1 := oracleStage_persistent O e _ r' t' (max t' t₀) (le_max_left _ _) ht'
        have h2 := oracleStage_persistent O e _ r t₀ (max t' t₀) (le_max_right _ _) ht₀'
        rw [h1] at h2
        exact congrArg some (Option.some.inj h2)
    rw [hfind, Option.bind_some, finCheck_charPrefix O hNu.le, hc, Bool.cond_true, hstage]
    rfl

/-- Soundness of the finite approximant of the uniform machine. -/
theorem uApprox_sound (O : Set ℕ) (u : ℕ) (q : BitString × BitString) (x : BitString)
    (h : uApprox (charPrefix O u) q = some x) : x ∈ uniformOraclePrefix O q := by
  unfold uApprox at h
  unfold uniformOraclePrefix taggedUnion
  by_cases hlt : (q.1.takeWhile id).length < q.1.length
  · rw [decide_eq_true hlt, Bool.cond_true] at h
    simp only [hlt, ↓reduceIte]
    exact finFilter_sound O u _ _ _ x h
  · rw [decide_eq_false hlt] at h
    cases h

/-- Eventual completeness of the finite approximant of the uniform machine. -/
theorem uApprox_complete (O : Set ℕ) (q : BitString × BitString) (x : BitString)
    (h : x ∈ uniformOraclePrefix O q) :
    ∃ u₀, ∀ u ≥ u₀, uApprox (charPrefix O u) q = some x := by
  unfold uniformOraclePrefix taggedUnion at h
  by_cases hlt : (q.1.takeWhile id).length < q.1.length
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨u₀, hu₀⟩ := finFilter_complete O _ _ _ x h
    refine ⟨u₀, fun u hu => ?_⟩
    unfold uApprox
    rw [decide_eq_true hlt, Bool.cond_true]
    exact hu₀ u hu
  · simp only [hlt, ↓reduceIte] at h
    exact absurd h (Part.notMem_none x)

/-- The uniform machine is computed, uniformly in the oracle, by one string operator. -/
theorem uniformOraclePrefix_stringOperator :
    ∃ Φ : List ℕ × ℕ →. ℕ, Partrec Φ ∧ ∀ (O : Set ℕ) n v,
      v ∈ mapToNatFun (uniformOraclePrefix O) n ↔ ∃ u, v ∈ Φ (charPrefix O u, n) := by
  refine ⟨fun a => Part.ofOption ((Encodable.decode (α := BitString × BitString) a.2).bind
    fun q => (uApprox a.1 q).map Encodable.encode), ?_, ?_⟩
  · refine Computable.ofOption ?_
    refine (Primrec.option_bind (Primrec.decode.comp Primrec.snd) ?_).to_comp
    exact (Primrec.option_map (primrec_uApprox (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.encode.comp Primrec.snd).to₂).to₂
  · intro O n v
    simp only [mapToNatFun, Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def,
      Part.mem_map_iff]
    constructor
    · rintro ⟨q, hq, x, hx, rfl⟩
      obtain ⟨u₀, hu₀⟩ := uApprox_complete O q x hx
      exact ⟨u₀, by rw [hq, Option.bind_some, hu₀ u₀ le_rfl]; rfl⟩
    · rintro ⟨u, hu⟩
      obtain ⟨q, hq, hq'⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hq'
      exact ⟨q, hq, x, uApprox_sound O u q x hx, rfl⟩

end Kolmogorov.PointToSet
