/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereBallObservation
import EffectiveDimension.Projections.DirectionFiniteCertificates
import EffectiveDimension.Projections.ComputablePrefixFold
import KolmogorovMathlib.Oracle.Universal.Enumeration

/-! # Bounded evaluator on finite geometric observations

The first-index rational Cauchy name is computed using the observed
ball and the negative answers for preceding balls. Bounded evaluation
then uses only an explicitly observed finite segment of the name.
Lutz--Stull, Theorem 4.4. -/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Set MeasureTheory
open Nat.Partrec (Code)
open scoped Topology ENNReal Computability

private theorem samplerAnd_computable :
    Computable (fun p : Bool × Bool => p.1 && p.2) := Primrec.and.to_comp

private theorem samplerTake_computable :
    Computable (fun p : ℕ × BitString => List.take p.1 p.2) := Primrec.list_take.to_comp

private theorem samplerLe_computable :
    Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := Primrec.nat_le.decide.to_comp

private def samplerAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | t+1 => samplerAll f t && f t

private theorem samplerAll_spec (f : ℕ → Bool) (t : ℕ) :
    samplerAll f t = true ↔ ∀ k < t, f k = true := by
  induction t with
  | zero => simp [samplerAll]
  | succ t ih =>
      rw [samplerAll, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h,ht⟩ k hk
        by_cases he : k = t
        · simpa only [he] using ht
        · exact h k (by omega)
      · intro h
        exact ⟨fun k hk => h k (by omega),h t (by omega)⟩

private theorem samplerAll_rec (f : ℕ → Bool) (t : ℕ) :
    Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && f k) t =
      samplerAll f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact congrArg (fun o : Bool => o && f t) ih

private theorem samplerAll_computable {α : Type*} [Primcodable α]
    (f : α → ℕ → Bool) (hf : Computable₂ f) :
    Computable (fun p : α × ℕ => samplerAll (f p.1) p.2) := by
  have hb : Computable (fun p : (α × ℕ) × (ℕ × Bool) => f p.1.1 p.2.1) :=
    hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hstep := samplerAnd_computable.comp
    ((Computable.snd.comp Computable.snd).pair hb)
  have hrec := Computable.nat_rec
    (Computable.snd : Computable (fun p : α × ℕ => p.2))
    (Computable.const true) hstep.to₂
  exact hrec.of_eq (fun p => samplerAll_rec (f p.1) p.2)

private theorem samplerAll_eventually (f : ℕ → ℕ → Bool) (t : ℕ)
    (h : ∀ k < t, ∀ᶠ s : ℕ in atTop, f s k = true) :
    ∀ᶠ s : ℕ in atTop, samplerAll (f s) t = true := by
  induction t with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ t ih =>
    filter_upwards [ih (fun k hk => h k (by omega)), h t (by omega)] with s hs ht
    simp only [samplerAll, hs, ht, Bool.and_self]

private theorem samplerOptionValue_computable {α : Type*} [Primcodable α]
    (f : α → Option Bool) (hf : Computable f) :
    Computable (fun a => (f a).getD false) :=
  Computable.option_getD hf (Computable.const false)

private theorem samplerOptionValue_spec (o : Option Bool) (h : o.isSome = true) :
    o = some (o.getD false) := by
  cases o with
  | none => cases h
  | some v => rfl

private theorem samplerOptionIsSome_computable {α : Type*} [Primcodable α]
    (f : α → Option Bool) (hf : Computable f) :
    Computable (fun a => (f a).isSome) :=
  Primrec.option_isSome.to_comp.comp hf

/-- Observe the assertion that the least admissible center at
radius r has index i. No answer is returned until all the required
ball tests have an answer. -/
def sphereIndexObservation (d : ℕ) (a : Fin d → ℤ)
    (p : BitString) (r i : ℕ) : Option Bool :=
  if samplerAll (fun j => (sphereBallObservation d a p r j).isSome) (i+1)
  then some ((sphereBallObservation d a p r i).getD false &&
    samplerAll (fun j => !(sphereBallObservation d a p r j).getD false) i)
  else none

/-- The least-index observation is computable on finite parameters. -/
theorem sphereIndexObservation_computable (d : ℕ) (a : Fin d → ℤ) :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      sphereIndexObservation d a z.1.1 z.1.2 z.2) := by
  let f (u : BitString × ℕ) (i : ℕ) := sphereBallObservation d a u.1 u.2 i
  have hf : Computable₂ f :=
    Computable.comp
      (f := fun p : BitString × ℕ × ℕ => sphereBallObservation d a p.1 p.2.1 p.2.2)
      (g := fun z : (BitString × ℕ) × ℕ => (z.1.1, z.1.2, z.2))
      (sphereBallObservation_computable d a)
      ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))
  have hsome : Computable₂ (fun u i => (f u i).isSome) :=
    samplerOptionIsSome_computable _ hf
  have hval : Computable₂ (fun u i => (f u i).getD false) :=
    samplerOptionValue_computable _ hf
  have hneg : Computable₂ (fun u i => !(f u i).getD false) :=
    Primrec.not.to_comp.comp hval
  have hguard := (samplerAll_computable _ hsome).comp
    (Computable.fst.pair (Primrec.succ.to_comp.comp Computable.snd))
  have hprev := samplerAll_computable _ hneg
  have hret := Computable.option_some.comp
    (samplerAnd_computable.comp (hval.pair hprev))
  have h := Computable.cond hguard hret (Computable.const (none : Option Bool))
  exact h.of_eq (fun z => by
    cases hg : samplerAll (fun j => (f z.1 j).isSome) (z.2+1) <;>
      simp [sphereIndexObservation, f, hg])


/-- The least-index observation has its claimed meaning on all
extensions of the supplied word. -/
theorem sphereIndexObservation_sound (d : ℕ) (a : Fin d → ℤ)
    (p : BitString) (b : CantorSeq) (r i : ℕ) (v : Bool)
    (hp : b ∈ cantorCylinder p)
    (h : sphereIndexObservation d a p r i = some v) :
    v = true ↔ euclideanPointIndex (sphereChartSampler d a b).1 r = i := by
  unfold sphereIndexObservation at h
  split_ifs at h with hg
  · have hav := (samplerAll_spec _ _).mp hg
    have hball (j : ℕ) (hj : j < i+1) :
        (sphereBallObservation d a p r j).getD false = true ↔
          (sphereChartSampler d a b).1 ∈
            Metric.ball ((euclideanPresentation (d+1)).ι j) (dyadicRadius r) :=
      sphereBallObservation_sound d a p b r j _ hp
        (samplerOptionValue_spec _ (hav j hj))
    have hv := (Option.some.inj h).symm
    rw [hv, Bool.and_eq_true, samplerAll_spec, directionPointIndex_eq_iff]
    constructor
    · rintro ⟨hi,hprev⟩
      refine ⟨(hball i (by omega)).mp hi, ?_⟩
      intro j hj hm
      have ht := (hball j (by omega)).mpr hm
      have hn := hprev j hj
      rw [ht] at hn
      cases hn
    · rintro ⟨hi,hprev⟩
      refine ⟨(hball i (by omega)).mpr hi, ?_⟩
      intro j hj
      cases hv' : (sphereBallObservation d a p r j).getD false with
      | false => rfl
      | true => exact (hprev j hj ((hball j (by omega)).mp hv')).elim

/-- A finite word eventually resolves every least-index observation
if it eventually resolves each presentation ball. -/
theorem sphereIndexObservation_eventually (d : ℕ) (a : Fin d → ℤ)
    (b : CantorSeq) (r i : ℕ)
    (h : ∀ j : ℕ, ∀ᶠ s : ℕ in atTop,
      (sphereBallObservation d a (cantorPrefix b s) r j).isSome = true) :
    ∀ᶠ s : ℕ in atTop,
      (sphereIndexObservation d a (cantorPrefix b s) r i).isSome = true := by
  filter_upwards [samplerAll_eventually
    (fun s j => (sphereBallObservation d a (cantorPrefix b s) r j).isSome)
    (i+1) (fun j _ => h j)] with s hs
  simp [sphereIndexObservation,hs]

/-- A finite characteristic-oracle observation, in the same
numerical coding as pointOracle. -/
def sphereOracleObservation (d : ℕ) (a : Fin d → ℤ)
    (p : BitString) (k : ℕ) : Option Bool :=
  sphereIndexObservation d a p (Nat.unpair k).1 (Nat.unpair k).2

/-- Characteristic-oracle observations are computable. -/
theorem sphereOracleObservation_computable (d : ℕ) (a : Fin d → ℤ) :
    Computable₂ (sphereOracleObservation d a) := by
  have hu := Computable.unpair.comp (Computable.snd :
    Computable (fun z : BitString × ℕ => z.2))
  have h : Computable (fun z : BitString × ℕ =>
      sphereIndexObservation d a z.1 (Nat.unpair z.2).1 (Nat.unpair z.2).2) :=
    Computable.comp
      (f := fun z : (BitString × ℕ) × ℕ => sphereIndexObservation d a z.1.1 z.1.2 z.2)
      (g := fun z : BitString × ℕ => ((z.1, (Nat.unpair z.2).1), (Nat.unpair z.2).2))
      (sphereIndexObservation_computable d a)
      ((Computable.fst.pair (Computable.fst.comp hu)).pair
        (Computable.snd.comp hu))
  exact h

/-- An available characteristic answer agrees with pointOracle. -/
theorem sphereOracleObservation_sound (d : ℕ) (a : Fin d → ℤ)
    (p : BitString) (b : CantorSeq) (k : ℕ) (v : Bool)
    (hp : b ∈ cantorCylinder p)
    (h : sphereOracleObservation d a p k = some v) :
    v = true ↔ k ∈ pointOracle (sphereChartSampler d a b).1 := by
  change v = true ↔ (Nat.unpair k).2 =
    euclideanPointIndex (sphereChartSampler d a b).1 (Nat.unpair k).1
  exact (sphereIndexObservation_sound d a p b _ _ v hp h).trans eq_comm

/-- Almost every fair input eventually supplies every numerical
query of the point oracle. -/
theorem sphereOracleObservation_ae_eventually (d : ℕ) (hd : 0 < d)
    (a : Fin d → ℤ) :
    ∀ᵐ b ∂uniformMeasure, ∀ k : ℕ, ∀ᶠ s : ℕ in atTop,
      (sphereOracleObservation d a (cantorPrefix b s) k).isSome = true := by
  filter_upwards [sphereBallObservation_ae_resolved d hd a] with b hb
  intro k
  exact sphereIndexObservation_eventually d a b _ _ (hb (Nat.unpair k).1)

private theorem samplerConcat_computable {β : Type*} [Primcodable β] :
    Computable (fun p : List β × β => p.1 ++ [p.2]) := Primrec.list_concat.to_comp

private theorem samplerRangeMap_rec {β : Type*} (f : ℕ → β) (t : ℕ) :
    Nat.rec (motive := fun _ => List β) [] (fun k acc => acc ++ [f k]) t =
      (List.range t).map f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← ih]

private theorem samplerRangeMap_computable {α β : Type*}
    [Primcodable α] [Primcodable β]
    (f : α → ℕ → β) (hf : Computable₂ f) :
    Computable (fun p : α × ℕ => (List.range p.2).map (f p.1)) := by
  have hb : Computable (fun z : (α × ℕ) × (ℕ × List β) => f z.1.1 z.2.1) :=
    hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hstep := samplerConcat_computable.comp
    ((Computable.snd.comp Computable.snd).pair hb)
  have hrec := Computable.nat_rec
    (Computable.snd : Computable (fun p : α × ℕ => p.2))
    (Computable.const ([] : List β)) hstep.to₂
  exact hrec.of_eq (fun p => samplerRangeMap_rec (f p.1) p.2)

/-- The finite characteristic word read by the bounded evaluator.
An unresolved entry is given a default only inside this total
auxiliary function. The outer observation requires all relevant
entries to be available before using the result. -/
def samplerOracleWord (Q : BitString → ℕ → Option Bool)
    (p : BitString) (t : ℕ) : List ℕ :=
  (List.range t).map (fun k => if (Q p k).getD false then 1 else 0)

private theorem samplerOracleWord_computable (Q : BitString → ℕ → Option Bool)
    (hQ : Computable₂ Q) :
    Computable₂ (samplerOracleWord Q) := by
  have hval := samplerOptionValue_computable _ hQ
  have hn := Computable.cond hval (Computable.const (1 : ℕ)) (Computable.const 0)
  have hn2 : Computable₂ (fun (p : BitString) (k : ℕ) =>
      if (Q p k).getD false then (1 : ℕ) else 0) :=
    hn.of_eq (fun p => by cases h : (Q p.1 p.2).getD false <;> simp [h])
  exact (samplerRangeMap_computable _ hn2).of_eq (fun _ => rfl)

private def samplerOracleTest (Q : BitString → ℕ → Option Bool)
    (p : BitString × ℕ × ℕ) (k : ℕ) : Option ℕ :=
  Code.evaln (Nat.unpair k).2 (Denumerable.ofNat Code p.2.1)
    (Encodable.encode (samplerOracleWord Q p.1 (Nat.unpair k).1,p.2.2))

/-- Explicit ordinary bounded evaluation with the finite observations
of the oracle. The numerical dovetail order is precisely oracleStage. -/
def samplerOracleStage (Q : BitString → ℕ → Option Bool)
    (p : BitString) (t j i : ℕ) : Option ℕ :=
  (List.range t).findSome? (samplerOracleTest Q (p,j,i))

private theorem samplerOracleStage_rec (Q : BitString → ℕ → Option Bool)
    (p : BitString × ℕ × ℕ) (t : ℕ) :
    Nat.rec (motive := fun _ => Option ℕ) none
      (fun k acc => acc.or (samplerOracleTest Q p k)) t =
    samplerOracleStage Q p.1 t p.2.1 p.2.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hs : samplerOracleStage Q p.1 (t+1) p.2.1 p.2.2 =
          (samplerOracleStage Q p.1 t p.2.1 p.2.2).or (samplerOracleTest Q p t) := by
        simp only [samplerOracleStage, List.range_succ, List.findSome?_append,
          List.findSome?_singleton]
      exact (congrArg (fun o : Option ℕ => o.or (samplerOracleTest Q p t)) ih).trans hs.symm

/-- Explicit bounded evaluation is computable jointly in the input
word, stage, program index and numerical input. -/
theorem samplerOracleStage_computable (Q : BitString → ℕ → Option Bool)
    (hQ : Computable₂ Q) :
    Computable (fun p : (BitString × ℕ × ℕ) × ℕ =>
      samplerOracleStage Q p.1.1 p.2 p.1.2.1 p.1.2.2) := by
  have hu := Computable.unpair.comp (Computable.snd :
    Computable (fun z : (BitString × ℕ × ℕ) × ℕ => z.2))
  have ht := Computable.snd.comp hu
  have hc : Computable (fun z : (BitString × ℕ × ℕ) × ℕ =>
      Denumerable.ofNat Code z.1.2.1) :=
    (Computable.ofNat Code).comp (Computable.fst.comp
      (Computable.snd.comp Computable.fst))
  have hw := (samplerOracleWord_computable Q hQ).comp
    (Computable.fst.comp Computable.fst) (Computable.fst.comp hu)
  have hi := Computable.encode.comp
    (hw.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have htest := Code.primrec_evaln.to_comp.comp ((ht.pair hc).pair hi)
  have hor : Computable (fun p : Option ℕ × Option ℕ => p.1.or p.2) :=
    Primrec.option_orElse.to_comp.of_eq fun p => by cases p.1 <;> rfl
  have htest' : Computable (fun z : ((BitString × ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) =>
      samplerOracleTest Q z.1.1 z.2.1) :=
    Computable.comp (f := fun w : (BitString × ℕ × ℕ) × ℕ => samplerOracleTest Q w.1 w.2)
      (g := fun z : ((BitString × ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) => (z.1.1, z.2.1))
      (htest.of_eq (fun z => rfl))
      ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd))
  have hstep := hor.comp ((Computable.snd.comp Computable.snd).pair htest')
  have hrec := Computable.nat_rec
    (Computable.snd : Computable (fun p : (BitString × ℕ × ℕ) × ℕ => p.2))
    (Computable.const (none : Option ℕ)) hstep.to₂
  exact hrec.of_eq (fun p => samplerOracleStage_rec Q p.1 p.2)

private theorem samplerFindSome_congr {α β : Type*}
    (l : List α) (f g : α → Option β)
    (h : ∀ a ∈ l, f a = g a) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha := h a List.mem_cons_self
      have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      change ([a] ++ l).findSome? f = ([a] ++ l).findSome? g
      simp only [List.findSome?_append,List.findSome?_singleton,ha,hl]

/-- Agreement on the finite characteristic segment makes the
ordinary evaluator identical to the specified oracle evaluator. -/
theorem samplerOracleStage_sound (Q : BitString → ℕ → Option Bool)
    (p : BitString) (A : Set ℕ) (t j i : ℕ)
    (h : ∀ k < t, (Q p k).getD false = true ↔ k ∈ A) :
    samplerOracleStage Q p t j i = oracleStage A t j i := by
  classical
  unfold samplerOracleStage oracleStage
  apply samplerFindSome_congr
  intro k hk
  unfold samplerOracleTest
  have hkt := List.mem_range.mp hk
  have he : samplerOracleWord Q p (Nat.unpair k).1 =
      (List.range (Nat.unpair k).1).map
        (fun l => if l ∈ A then (1 : ℕ) else 0) := by
    unfold samplerOracleWord
    apply List.map_congr_left
    intro l hl
    have hlt := ((List.mem_range.mp hl).trans_le (Nat.unpair_left_le k)).trans hkt
    by_cases ha : l ∈ A
    · simp only [ha, (h l hlt).mpr ha, ite_true]
    · have hn : (Q p l).getD false = false := by
        cases hv : (Q p l).getD false with
        | false => rfl
        | true => exact (ha ((h l hlt).mp hv)).elim
      simp [ha,hn]
  rw [he]

/-- A finite observation of the complete numerical test. The outer
option distinguishes an unresolved input from a resolved failed
bounded computation. -/
def sphereProgramObservation (d : ℕ) (a : Fin d → ℤ) (j : ℕ)
    (p : BitString) (k : ℕ) : Option (Option ℕ) :=
  if decide ((Nat.unpair k).2 ≤ sphereSamplerPrecision d p) &&
      samplerAll (fun l => (sphereOracleObservation d a p l).isSome) (Nat.unpair k).1
  then some (samplerOracleStage (sphereOracleObservation d a)
    p (Nat.unpair k).1 j
    (Encodable.encode ((sphereSamplerWord d 0 p).take (Nat.unpair k).2, ([] : BitString))))
  else none

/-- Finite observations of numerical tests are computable. -/
theorem sphereProgramObservation_computable (d : ℕ) (a : Fin d → ℤ) (j : ℕ) :
    Computable₂ (sphereProgramObservation d a j) := by
  let Q := sphereOracleObservation d a
  have hQ : Computable₂ Q := sphereOracleObservation_computable d a
  have hu := Computable.unpair.comp (Computable.snd :
    Computable (fun p : BitString × ℕ => p.2))
  have ht := Computable.fst.comp hu
  have hl := Computable.snd.comp hu
  have hfst : Computable (fun z : BitString × ℕ => z.1) := Computable.fst
  have hprec := (sphereSamplerPrecision_computable d).comp hfst
  have hle : Computable (fun z : BitString × ℕ =>
      decide ((Nat.unpair z.2).2 ≤ sphereSamplerPrecision d z.1)) :=
    samplerLe_computable.comp (hl.pair hprec)
  have hobs : Computable₂ (fun p l => (Q p l).isSome) :=
    samplerOptionIsSome_computable _ hQ
  have hall := (samplerAll_computable _ hobs).comp (Computable.fst.pair ht)
  have hg := samplerAnd_computable.comp (hle.pair hall)
  have hword := (sphereSamplerWord_computable d 0).comp hfst
  have hp := samplerTake_computable.comp (hl.pair hword)
  have hi := Computable.encode.comp (hp.pair (Computable.const ([] : BitString)))
  have hresult := (samplerOracleStage_computable Q hQ).comp
    ((Computable.fst.pair ((Computable.const j).pair hi)).pair ht)
  have h := Computable.cond hg (Computable.option_some.comp hresult)
    (Computable.const (none : Option (Option ℕ)))
  refine h.of_eq ?_
  intro p
  by_cases h₁ : (Nat.unpair p.2).2 ≤ sphereSamplerPrecision d p.1
  · cases h₂ : samplerAll (fun l => (Q p.1 l).isSome) (Nat.unpair p.2).1 <;>
      simp [sphereProgramObservation,Q,h₁,h₂]
  · simp [sphereProgramObservation,h₁]

/-- The finite numerical observation is correct on the entire
binary cylinder. -/
theorem sphereProgramObservation_sound (d : ℕ) (a : Fin d → ℤ) (j : ℕ)
    (b : CantorSeq) (p : BitString) (k : ℕ) (v : Option ℕ)
    (hp : b ∈ cantorCylinder p)
    (h : sphereProgramObservation d a j p k = some v) :
    directionProgramTest (d+1) j (sphereChartSampler d a b).1
      (sphereChartSampler d a b).2 k = v := by
  classical
  unfold sphereProgramObservation at h
  split_ifs at h with hg
  · rw [Bool.and_eq_true] at hg
    have hguard := hg
    have hlen : (Nat.unpair k).2 ≤ sphereSamplerPrecision d p :=
      of_decide_eq_true hguard.1
    have hav := (samplerAll_spec _ _).mp hguard.2
    have ho (l : ℕ) (hl : l < (Nat.unpair k).1) :
        (sphereOracleObservation d a p l).getD false = true ↔
          l ∈ pointOracle (sphereChartSampler d a b).1 :=
      sphereOracleObservation_sound d a p b l _ hp
        (samplerOptionValue_spec _ (hav l hl))
    have he := samplerOracleStage_sound (sphereOracleObservation d a) p
      (pointOracle (sphereChartSampler d a b).1) (Nat.unpair k).1 j
      (Encodable.encode ((sphereSamplerWord d 0 p).take (Nat.unpair k).2,
        ([] : BitString))) ho
    have hw : (sphereSamplerWord d 0 p).take (Nat.unpair k).2 =
        cantorPrefix (sphereChartSampler d a b).2 (Nat.unpair k).2 := by
      rw [sphereSamplerWord_eq_prefix d 0 p b hp]
      exact cantorPrefix_take _ _ _ hlen
    rw [hw] at he h
    exact he.symm.trans (Option.some.inj h)

/-- For almost every input, all numerical tests are eventually
resolved to their exact results. -/
theorem sphereProgramObservation_ae_exact (d : ℕ) (hd : 0 < d)
    (a : Fin d → ℤ) (j : ℕ) :
    ∀ᵐ b ∂uniformMeasure, ∀ k : ℕ, ∀ᶠ s : ℕ in atTop,
      sphereProgramObservation d a j (cantorPrefix b s) k =
        some (directionProgramTest (d+1) j (sphereChartSampler d a b).1
          (sphereChartSampler d a b).2 k) := by
  filter_upwards [sphereOracleObservation_ae_eventually d hd a] with b hb
  intro k
  have hall := samplerAll_eventually
    (fun s l => (sphereOracleObservation d a (cantorPrefix b s) l).isSome)
    (Nat.unpair k).1 (fun l _ => hb l)
  have hlen : ∀ᶠ s : ℕ in atTop,
      (Nat.unpair k).2 ≤ sphereSamplerPrecision d (cantorPrefix b s) := by
    filter_upwards [eventually_ge_atTop ((d+1)*(Nat.unpair k).2)] with s hs
    simp only [sphereSamplerPrecision, cantorPrefix_length]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
    simpa only [Nat.mul_comm] using hs
  filter_upwards [hall,hlen] with s hs hl
  let p := cantorPrefix b s
  have hp : b ∈ cantorCylinder p :=
    (isCantorPrefix_iff_cantorPrefix_eq _ _).mpr (by simp [p])
  have hsome : (sphereProgramObservation d a j p k).isSome = true := by
    simp [sphereProgramObservation,p,hs,hl]
  cases hv : sphereProgramObservation d a j p k with
  | none => simp [hv] at hsome
  | some v =>
    have hv' := sphereProgramObservation_sound d a j b p k v hp hv
    rw [hv']

end Kolmogorov.PointToSet
