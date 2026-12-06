/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakUsePrinciple
import EffectiveDimension.Distance.CholakProjectionGeometry
import EffectiveDimension.Distance.CholakOverloadRank
import EffectiveDimension.Projections.DyadicCellSemidecision
import EffectiveDimension.Products.ComplementaryKraftCounting

/-!
# Objects of the candidate-centre argument for Cholak et al. Theorem 4

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5.
This module fixes the finite objects of the proof and their computability:

* parameter records: finitely many natural numbers packed into one string;
* rational planar vectors, their codes, dyadic grids and the scalar product;
* the centre read from a finite oracle string;
* the condition stencil and the admission of a target by a program.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Parameter records -/

/-- A finite list of natural parameters as one self-delimiting string. -/
def paramCode (l : List ℕ) : BitString := listCode (l.map natBits)

/-- The `i`-th parameter of a record. -/
def param (a : BitString) (i : ℕ) : ℕ := decodeBits (decodeFirst (decodeSecond^[i] a))

theorem param_paramCode (l : List ℕ) (i : ℕ) (h : i < l.length) :
    param (paramCode l) i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons n l ih =>
    cases i with
    | zero =>
      simp [param, paramCode, decodeFirst_pairCode, natBits, decodeBits_natBits]
    | succ i =>
      have hi : i < l.length := by simpa using h
      have := ih i hi
      simp only [param, paramCode, List.map_cons, listCode_cons, Function.iterate_succ,
        Function.comp_apply, decodeSecond_pairCode] at this ⊢
      simpa using this

theorem iterate_decodeSecond_computable (i : ℕ) :
    Computable (fun a : BitString => decodeSecond^[i] a) := by
  induction i with
  | zero => exact Computable.id
  | succ i ih =>
    refine (ih.comp decodeSecond_computable).of_eq ?_
    intro a
    simp [Function.iterate_succ]

theorem param_computable (i : ℕ) : Computable (fun a => param a i) :=
  decodeBits_computable.comp (decodeFirst_computable.comp (iterate_decodeSecond_computable i))

theorem length_natBits_le_of_lt {n ℓ : ℕ} (h : n < 2 ^ ℓ) : (natBits n).length ≤ ℓ := by
  unfold natBits
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

theorem paramCode_length_le (l : List ℕ) (ℓ : ℕ) (h : ∀ n ∈ l, n < 2 ^ ℓ) :
    (paramCode l).length ≤ l.length * (2 * ℓ + 1) := by
  induction l with
  | nil => simp [paramCode]
  | cons n l ih =>
    have hn := length_natBits_le_of_lt (h n (by simp))
    have hl := ih (fun m hm => h m (by simp [hm]))
    simp only [paramCode, List.map_cons] at hl ⊢
    rw [length_listCode_cons]
    simp only [List.length_cons]
    nlinarith

/-! ## Rational planar vectors -/

/-- Rational planar vectors. -/
abbrev Q2 := Fin 2 → ℚ

/-- The code of a rational planar vector. -/
def vcode (g : Q2) : BitString := rationalEuclideanVectorCode 2 g

/-- The vector decoded from a string. -/
def vdec (z : BitString) : Q2 := rationalEuclideanVectorDecode 2 z

@[simp] theorem vdec_vcode (g : Q2) : vdec (vcode g) = g :=
  rationalEuclideanVectorDecode_code 2 g

theorem vcode_injective : Function.Injective vcode := by
  intro g h hgh
  have := congrArg vdec hgh
  simpa using this

theorem vcode_computable : Computable vcode := rationalEuclideanVectorCode_computable 2

theorem vdec_computable : Computable vdec := rationalEuclideanVectorDecode_computable 2

/-- The scalar product of rational planar vectors. -/
def dot (v g : Q2) : ℚ := v 0 * g 0 + v 1 * g 1

/-- The rational vector named by a presentation index. -/
def indexVector (i : ℕ) : Q2 :=
  (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0

theorem indexVector_computable : Computable indexVector :=
  Computable.option_getD Computable.decode (Computable.const 0)

theorem euclideanPresentation_ι_eq (i : ℕ) :
    (euclideanPresentation 2).ι i = rationalEuclideanPoint (indexVector i) := rfl

theorem computable_coords {α : Type*} [Primcodable α] (f : α → Q2)
    (hf : ∀ j : Fin 2, Computable (fun a => f a j)) : Computable f := by
  have hv : Computable (fun a : α => List.Vector.ofFn (fun j : Fin 2 => f a j)) :=
    Computable.vector_ofFn hf
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun a => by funext j; simp only [List.Vector.get_ofFn])

theorem computable_apply_coord {α : Type*} [Primcodable α] {f : α → Q2}
    (hf : Computable f) (j : Fin 2) : Computable (fun a => f a j) :=
  (Primrec.fin_app.comp Primrec.id (Primrec.const j)).to_comp.comp hf

theorem dot_computable {α : Type*} [Primcodable α] {v g : α → Q2}
    (hv : Computable v) (hg : Computable g) : Computable (fun a => dot (v a) (g a)) := by
  have m (i : Fin 2) : Computable (fun a => v a i * g a i) :=
    computable₂_ratMul.comp (computable_apply_coord hv i) (computable_apply_coord hg i)
  exact computable₂_ratAdd.comp (m 0) (m 1)

/-- The precision-`r` dyadic floor of a rational vector. -/
def grid (g : Q2) (r : ℕ) : Q2 := rationalDyadicGrid g r

theorem grid_computable {α : Type*} [Primcodable α] {g : α → Q2} {r : α → ℕ}
    (hg : Computable g) (hr : Computable r) : Computable (fun a => grid (g a) (r a)) := by
  apply computable_coords
  intro j
  have h := rationalDyadicFloor_computable.comp ((computable_apply_coord hg j).pair hr)
  exact h.of_eq (fun a => rfl)

theorem grid_grid (g : Q2) {s r : ℕ} (h : s ≤ r) : grid (grid g r) s = grid g s :=
  rationalDyadicGrid_rationalDyadicGrid g h

/-- The centre named by a finite oracle string at precision `r`, floored to
the precision-`r` grid. -/
def centreOf (r : ℕ) (w : List ℕ) : Q2 := grid (indexVector (readCentreIndex r w)) r

theorem centreOf_computable {α : Type*} [Primcodable α] {r : α → ℕ} {w : α → List ℕ}
    (hr : Computable r) (hw : Computable w) : Computable (fun a => centreOf (r a) (w a)) :=
  grid_computable (indexVector_computable.comp
    (readCentreIndex_primrec.to_comp.comp (hr.pair hw))) hr

/-- The `a`-th stencil value for the condition at precision `s`. -/
def condValue (s K₀ : ℕ) (v g : Q2) (a : ℕ) : ℚ :=
  rationalDyadicFloor (dot v (grid g s)) s + (((a : ℤ) - K₀ : ℤ) : ℚ) / ((2 ^ s : ℕ) : ℚ)

/-- The one-dimensional code of a stencil value. -/
def condCode (s K₀ : ℕ) (v g : Q2) (a : ℕ) : BitString :=
  rationalEuclideanVectorCode 1 (fun _ => condValue s K₀ v g a)

/-- The scalar decoded from a one-dimensional output code. -/
def outValue (o : BitString) : ℚ := rationalEuclideanVectorDecode 1 o 0

theorem condCode_computable {α : Type*} [Primcodable α] {s a : α → ℕ} {v g : α → Q2}
    (K₀ : ℕ) (hs : Computable s) (hv : Computable v) (hg : Computable g)
    (ha : Computable a) : Computable (fun x => condCode (s x) K₀ (v x) (g x) (a x)) := by
  have hfloor := rationalDyadicFloor_computable.comp
    ((dot_computable hv (grid_computable hg hs)).pair hs)
  have hN : Computable (fun x => (a x : ℤ) + (-(K₀ : ℤ))) := by
    have hcast : Computable (fun x => (a x : ℤ)) :=
      ComputableReals.primrec_natCastInt.to_comp.comp ha
    exact ComputableReals.primrec_intAdd.to_comp.comp hcast (Computable.const _)
  have hD : Computable (fun x => 2 ^ s x) := comp_pow.comp hs
  have hq : Computable (fun x => (((a x : ℤ) - K₀ : ℤ) : ℚ) / ((2 ^ s x : ℕ) : ℚ)) :=
    computable_of_num_den hN hD (fun x => by positivity)
      (fun _ => by rw [sub_eq_add_neg])
  have hval : Computable (fun x => condValue (s x) K₀ (v x) (g x) (a x)) :=
    computable₂_ratAdd.comp hfloor hq
  have hvec : Computable (fun x => (fun _ : Fin 1 => condValue (s x) K₀ (v x) (g x) (a x))) := by
    have hv1 : Computable (fun x : α => List.Vector.ofFn
        (fun _ : Fin 1 => condValue (s x) K₀ (v x) (g x) (a x))) :=
      Computable.vector_ofFn (fun _ => hval)
    exact (Primrec.vector_get'.to_comp.comp hv1).of_eq
      (fun x => by funext j; simp only [List.Vector.get_ofFn])
  exact (rationalEuclideanVectorCode_computable 1).comp hvec

theorem outValue_computable : Computable outValue :=
  (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 1))).to_comp.comp
    (rationalEuclideanVectorDecode_computable 1)

/-- Closeness of two scalars at precision `r` with slack `B`. -/
def scalarClose (r B : ℕ) (x y : ℚ) : Bool :=
  decide (x - y ≤ (B : ℚ) / ((2 ^ r : ℕ) : ℚ)) && decide (y - x ≤ (B : ℚ) / ((2 ^ r : ℕ) : ℚ))

theorem scalarClose_iff (r B : ℕ) (x y : ℚ) :
    scalarClose r B x y = true ↔ |x - y| ≤ (B : ℚ) / (2 : ℚ) ^ r := by
  simp only [scalarClose, Bool.and_eq_true, decide_eq_true_eq, abs_le, Nat.cast_pow,
    Nat.cast_ofNat]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩

theorem scalarClose_computable {α : Type*} [Primcodable α] {r : α → ℕ} {x y : α → ℚ}
    (B : ℕ) (hr : Computable r) (hx : Computable x) (hy : Computable y) :
    Computable (fun a => scalarClose (r a) B (x a) (y a)) := by
  have hD : Computable (fun a => 2 ^ r a) := comp_pow.comp hr
  have hb : Computable (fun a => (B : ℚ) / ((2 ^ r a : ℕ) : ℚ)) :=
    computable_of_num_den (N := fun _ => (B : ℤ)) (Computable.const _) hD
      (fun a => by positivity) (fun a => by push_cast; rfl)
  have hle {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
      Computable (fun a => decide (f a ≤ g a)) :=
    ComputableReals.primrec_ratLe.decide.to_comp.comp hf hg
  have h1 := hle (ComputableReals.computable_ratSub.comp hx hy) hb
  have h2 := hle (ComputableReals.computable_ratSub.comp hy hx) hb
  exact (Primrec.and.to_comp.comp h1 h2).of_eq (fun a => rfl)

/-! ## Admission of a target by a short program -/

/-- A program of length at most `m` maps one of the `2K₀+1` stencil conditions
of the target `g` to a scalar within `B 2^{-r}` of `⟨v,g⟩`. -/
def Admits (Ψ : BitString → BitString → Part BitString) (r s m K₀ B : ℕ) (v g : Q2) :
    Prop :=
  ∃ a : ℕ, ∃ π : BitString, (a ≤ 2 * K₀ ∧ π.length ≤ m) ∧
    ∃ out ∈ Ψ π (condCode s K₀ v g a), |outValue out - dot v g| ≤ (B : ℚ) / (2 : ℚ) ^ r

theorem isREIn_exists_mem {α β : Type*} [Primcodable α] [Primcodable β] (A : Set ℕ)
    (f : α →. β) (hf : PartrecIn {charOracle A} f) (Q : α → β → Bool) (hQ : Computable₂ Q) :
    IsREIn A (fun x => ∃ y ∈ f x, Q x y = true) := by
  refine ⟨fun x => (f x).bind (fun y => cond (Q x y) (Part.some (0 : ℕ)) Part.none), ?_, ?_⟩
  · have htail := PartrecIn.cond (hQ.computableIn (O := {charOracle A}))
      (ComputableIn.const (0 : ℕ)).partrecIn PartrecIn.none
    exact hf.bind htail.to₂
  · intro x
    rw [Part.dom_iff_mem]
    constructor
    · rintro ⟨y, hy, hQy⟩
      exact ⟨0, Part.mem_bind_iff.mpr ⟨y, hy, by simp [hQy]⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨y, hy, hguard⟩ := Part.mem_bind_iff.mp hn
      cases hq : Q x y
      · simp [hq] at hguard
      · exact ⟨y, hy, hq⟩

theorem isREIn_of_iff {α : Type*} [Primcodable α] {A : Set ℕ} {F G : α → Prop}
    (hF : IsREIn A F) (h : ∀ x, F x ↔ G x) : IsREIn A G := by
  obtain ⟨f, hf, hdom⟩ := hF
  exact ⟨f, hf, fun x => (h x).symm.trans (hdom x)⟩

theorem isREIn_admits {κ : Type*} [Primcodable κ] (A : Set ℕ)
    (Ψ : κ × (BitString × BitString) →. BitString) (hΨ : PartrecIn {charOracle A} Ψ)
    {r s m : κ → ℕ} {v g : κ → Q2} (hr : Computable r) (hs : Computable s)
    (hm : Computable m) (hv : Computable v) (hg : Computable g) (K₀ B : ℕ) :
    IsREIn A (fun k => Admits (fun π c => Ψ (k, (π, c))) (r k) (s k) (m k) K₀ B (v k) (g k)) := by
  have hk : Computable (fun x : κ × (ℕ × BitString) => x.1) := Computable.fst
  have ha : Computable (fun x : κ × (ℕ × BitString) => x.2.1) :=
    Computable.fst.comp Computable.snd
  have hπ : Computable (fun x : κ × (ℕ × BitString) => x.2.2) :=
    Computable.snd.comp Computable.snd
  have hcond := condCode_computable K₀ (hs.comp hk) (hv.comp hk) (hg.comp hk) ha
  have hf : PartrecIn {charOracle A} (fun x : κ × (ℕ × BitString) =>
      Ψ (x.1, (x.2.2, condCode (s x.1) K₀ (v x.1) (g x.1) x.2.1))) :=
    hΨ.comp (hk.pair (hπ.pair hcond)).computableIn
  let Q : κ × (ℕ × BitString) → BitString → Bool := fun x out =>
    decide (x.2.1 ≤ 2 * K₀) && decide (x.2.2.length ≤ m x.1) &&
      scalarClose (r x.1) B (outValue out) (dot (v x.1) (g x.1))
  have hQ : Computable₂ Q := by
    have hx : Computable (fun p : (κ × (ℕ × BitString)) × BitString => p.1) := Computable.fst
    have ho : Computable (fun p : (κ × (ℕ × BitString)) × BitString => p.2) := Computable.snd
    have h1 : Computable (fun p : (κ × (ℕ × BitString)) × BitString =>
        decide (p.1.2.1 ≤ 2 * K₀)) :=
      (PrimrecRel.decide Primrec.nat_le).to_comp.comp (ha.comp hx) (Computable.const _)
    have h2 : Computable (fun p : (κ × (ℕ × BitString)) × BitString =>
        decide (p.1.2.2.length ≤ m p.1.1)) :=
      (PrimrecRel.decide Primrec.nat_le).to_comp.comp
        (Computable.list_length.comp (hπ.comp hx)) (hm.comp (hk.comp hx))
    have h3 := scalarClose_computable B (hr.comp (hk.comp hx)) (outValue_computable.comp ho)
      (dot_computable (hv.comp (hk.comp hx)) (hg.comp (hk.comp hx)))
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3).to₂
  have hE := IsREIn.exists (β := ℕ × BitString) (isREIn_exists_mem A _ hf Q hQ)
  refine isREIn_of_iff hE ?_
  intro k
  constructor
  · rintro ⟨⟨a, π⟩, out, hout, hq⟩
    simp only [Q, Bool.and_eq_true, decide_eq_true_eq, scalarClose_iff] at hq
    exact ⟨a, π, ⟨hq.1.1, hq.1.2⟩, out, hout, hq.2⟩
  · rintro ⟨a, π, ⟨h1, h2⟩, out, hout, hc⟩
    refine ⟨(a, π), out, hout, ?_⟩
    simp only [Q, Bool.and_eq_true, decide_eq_true_eq, scalarClose_iff]
    exact ⟨⟨h1, h2⟩, hc⟩

/-- The string-level operator obtained from a use-principle operator `Φ`:
run it on the finite oracle string `w`, the program and the condition. -/
def stringOp (Φ : List ℕ × ℕ →. ℕ) (w : List ℕ) (π c : BitString) : Part BitString :=
  (Φ (w, Encodable.encode (π, c))).bind
    (fun o => Part.ofOption (Encodable.decode (α := BitString) o))

theorem stringOp_partrec (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) :
    Partrec (fun z : List ℕ × (BitString × BitString) => stringOp Φ z.1 z.2.1 z.2.2) := by
  have hargs : Computable (fun z : List ℕ × (BitString × BitString) =>
      (z.1, Encodable.encode z.2)) :=
    Computable.fst.pair (Computable.encode.comp Computable.snd)
  have hdec : Computable (fun p : (List ℕ × (BitString × BitString)) × ℕ =>
      Encodable.decode (α := BitString) p.2) :=
    Computable.decode.comp Computable.snd
  exact (hΦ.comp hargs).bind hdec.ofOption.to₂

end

end Kolmogorov.PointToSet.Cholak
