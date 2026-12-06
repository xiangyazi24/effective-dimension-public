/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.Basic
import KolmogorovMathlib.Oracle.Universal.Enumeration
import Mathlib.Computability.Primrec.List

/-! First-hit selection for the enumeration in Stull's Lemma 12. -/

namespace Kolmogorov.PointToSet

open scoped Computability

variable {A B : Type*} [Primcodable A] [Primcodable B]

/-- A fixed partial decoder searches the bounded optional observations in
order; the finite conditioning input is passed to every observation. -/
noncomputable def pinnedFirstHitOfStage (e : A → ℕ → Option B) : A →. B :=
  fun a => Nat.rfindOpt (e a)

/-- A computable optional stage yields a single partial decoder relative to
the same oracle, independently of the eventual successful stage. -/
theorem pinnedFirstHitOfStage_partrec
    {O : Set (ℕ →. ℕ)} {e : A → ℕ → Option B} (h : ComputableIn₂ O e) :
    PartrecIn O (pinnedFirstHitOfStage e) := by
  exact PartrecIn.rfindOpt h

omit [Primcodable A] [Primcodable B] in
/-- The first-hit result is one of the realized observations. -/
theorem pinnedFirstHitOfStage_sound
    {e : A → ℕ → Option B} {a : A} {b : B}
    (h : b ∈ pinnedFirstHitOfStage e a) : ∃ t, e a t = some b := by
  obtain ⟨t, ht⟩ := Nat.rfindOpt_spec h
  exact ⟨t, Option.mem_def.mp ht⟩

omit [Primcodable A] [Primcodable B] in
/-- In particular, any one observed witness proves termination, even
when it is not the output that is selected. -/
theorem pinnedFirstHitOfStage_dom
    (e : A → ℕ → Option B) (a : A) :
    (pinnedFirstHitOfStage e a).Dom ↔ ∃ t b, e a t = some b := by
  change (Nat.rfindOpt (e a)).Dom ↔ _
  rw [Nat.rfindOpt_dom]
  simp only [Option.mem_def]

end Kolmogorov.PointToSet


/-! The uniform first-hit step in Stull's Lemma 12. -/

namespace Kolmogorov.PointToSet

open scoped Computability

variable {X Y : Type*} [Primcodable X] [Primcodable Y] [DecidableEq X]


/-- Find a witness in a relatively enumerable relation on codes. The input
is an ordinary finite condition, and the only oracle is the fixed observer. -/
theorem pinned_firstHit_of_isREIn
    (A : Set ℕ) (P : X × Y → Prop) (hP : IsREIn A P) :
    ∃ f : X →. Y, PartrecIn {charOracle A} f ∧
      (∀ x y, y ∈ f x → P (x, y)) ∧
      (∀ x, (f x).Dom ↔ ∃ y, P (x, y)) := by
  obtain ⟨e, heComp, heRange⟩ := (relative_enumeration A P).mp hP
  let choose : X × Option (X × Y) → Option Y := fun w =>
    w.2.bind fun q => if q.1 = w.1 then some q.2 else none
  have heq : Computable (fun p : X × X => decide (p.1 = p.2)) :=
    (Primrec.eq : PrimrecRel ((· = ·) : X → X → Prop)).decide.to_comp
  have htest : Computable (fun p : X × (X × Y) =>
      if p.2.1 = p.1 then some p.2.2 else none) := by
    have hl : Computable (fun p : X × (X × Y) => p.2.1) :=
      Computable.fst.comp Computable.snd
    have hr : Computable (fun p : X × (X × Y) => p.1) := Computable.fst
    have hv : Computable (fun p : X × (X × Y) => p.2.2) :=
      Computable.snd.comp Computable.snd
    have hc := heq.comp (hl.pair hr)
    have hg := Computable.option_some.comp hv
    have h := Computable.cond hc hg (Computable.const (none : Option Y))
    exact h.of_eq fun p => by by_cases hp : p.2.1 = p.1 <;> simp [hp]
  have hchoose : Computable choose := by
    have hkey : Computable (fun p : (X × Option (X × Y)) × (X × Y) => p.1.1) :=
      Computable.fst.comp Computable.fst
    exact Computable.option_bind Computable.snd
      (htest.comp (hkey.pair Computable.snd)).to₂
  let stage (x : X) (t : ℕ) : Option Y := choose (x, e t)
  have hstage : ComputableIn₂ {charOracle A} stage := by
    have h := hchoose.computableIn.comp (ComputableIn.fst.pair (heComp.comp ComputableIn.snd))
    exact h.to₂
  have hstageSpec (x : X) (t : ℕ) (y : Y) : stage x t = some y ↔ e t = some (x, y) := by
    unfold stage choose
    cases h : e t with
    | none => simp
    | some q =>
      rcases q with ⟨u, v⟩
      by_cases hu : u = x
      · subst u; simp
      · simp [hu]
  refine ⟨fun x => Nat.rfindOpt (stage x), PartrecIn.rfindOpt hstage, ?_, ?_⟩
  · intro x y hy
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hy
    exact (heRange (x, y)).mpr ⟨t, (hstageSpec x t y).mp (Option.mem_def.mp ht)⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨t, y, ht⟩ := Nat.rfindOpt_dom.mp hx
      exact ⟨y, (heRange (x, y)).mpr
        ⟨t, (hstageSpec x t y).mp (Option.mem_def.mp ht)⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := (heRange (x, y)).mp hy
      exact Nat.rfindOpt_dom.mpr ⟨t, y, Option.mem_def.mpr ((hstageSpec x t y).mpr ht)⟩

end Kolmogorov.PointToSet


/-! The bounded-program output search in Stull's Lemma 12. -/

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem graph_isREIn {X Y : Type*}
    [Primcodable X] [Primcodable Y] [DecidableEq Y]
    (A : Set ℕ) (U : X →. Y) (hU : PartrecIn {charOracle A} U) :
    IsREIn A (fun q : X × Y => q.2 ∈ U q.1) := by
  let f : X × Y →. ℕ := fun q =>
    (U q.1).bind fun v => cond (decide (v = q.2)) (Part.some 0) Part.none
  have heq : Computable (fun p : Y × Y => decide (p.1 = p.2)) :=
    (Primrec.eq : PrimrecRel ((· = ·) : Y → Y → Prop)).decide.to_comp
  have hg : ComputableIn₂ {charOracle A} (fun (q : X × Y) (v : Y) =>
      decide (v = q.2)) :=
    (heq.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).computableIn
  have hf1 : PartrecIn {charOracle A} (fun q : X × Y => U q.1) :=
    hU.comp ComputableIn.fst
  have hf2 : PartrecIn₂ {charOracle A}
      (fun (q : X × Y) (v : Y) =>
        cond (decide (v = q.2)) (Part.some (0 : ℕ)) Part.none) :=
    PartrecIn.cond hg (ComputableIn.const (0 : ℕ)).partrecIn PartrecIn.none
  refine ⟨f, hf1.bind hf2, ?_⟩
  intro q
  change q.2 ∈ U q.1 ↔ ((U q.1).bind _).Dom
  rw [Part.dom_iff_mem]
  constructor
  · intro h
    exact ⟨0, Part.mem_bind_iff.mpr ⟨q.2, h, by simp⟩⟩
  · intro h
    obtain ⟨_, hk⟩ := h
    obtain ⟨v, hv, hd⟩ := Part.mem_bind_iff.mp hk
    by_cases he : v = q.2
    · simpa [he] using hv
    · simp [he] at hd

/-- One observer-relative partial decoder finds an accepted output from a
short source program. All parameters, including the source advice string
and the length cap, are computable from the finite input. An accepted
witness establishes termination but is never an input to the decoder. -/
theorem pinned_shortOutput_of_isREIn {X Y : Type*}
    [Primcodable X] [Primcodable Y] [DecidableEq X] [DecidableEq Y]
    (source observer : Set ℕ)
    (hreducible : TuringReducible (charOracle source) (charOracle observer))
    (U : List Bool × List Bool →. Y)
    (hU : PartrecIn {charOracle source} U)
    (cap : X → ℕ) (advice : X → List Bool)
    (hcap : Computable cap) (hadv : Computable advice)
    (test : X × Y → Prop) (htest : IsREIn observer test) :
    ∃ f : X →. Y, PartrecIn {charOracle observer} f ∧
      (∀ x y, y ∈ f x →
        ∃ τ : List Bool, τ.length ≤ cap x ∧ y ∈ U (τ, advice x) ∧ test (x,y)) ∧
      (∀ x, (f x).Dom ↔
        ∃ (y : Y) (τ : List Bool), τ.length ≤ cap x ∧ y ∈ U (τ, advice x) ∧ test (x,y)) := by
  let Z := (X × Y) × List Bool
  let P : Z → Prop := fun z => z.2.length ≤ cap z.1.1 ∧
    z.1.2 ∈ U (z.2, advice z.1.1) ∧ test z.1
  have hx : Computable (fun z : Z => z.1.1) := Computable.fst.comp Computable.fst
  have hy : Computable (fun z : Z => z.1.2) := Computable.snd.comp Computable.fst
  have hp : Computable (fun z : Z => z.2) := Computable.snd
  have hlen := (Primrec.list_length : Primrec (List.length : List Bool → ℕ)).to_comp
  have hle : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
    (Primrec.nat_le : PrimrecRel ((· ≤ ·) : ℕ → ℕ → Prop)).decide.to_comp
  have hbound := hle.comp ((hlen.comp hp).pair (hcap.comp hx))
  have hlookup : ComputableIn {charOracle observer} (fun z : Z => ((z.2, advice z.1.1), z.1.2)) :=
    ((hp.pair (hadv.comp hx)).pair hy).computableIn
  have h01 := isREIn_of_computable_decide (A := observer) hbound
  have h02 := ((graph_isREIn source U hU).mono_oracle hreducible).comp hlookup
  have h03 := htest.comp (Computable.fst : Computable (fun z : Z => z.1)).computableIn
  have hP : IsREIn observer P := h01.and (h02.and h03)
  exact pinned_firstHit_of_isREIn observer _ hP.exists

end Kolmogorov.PointToSet
