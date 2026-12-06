/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionCentres

/-!
# The two-strip decoder

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5, step 7.
Given two candidate strings as the condition, a common target `d` of their
rows is recovered from

* the code of its precision-`s` floor,
* the parameter record,
* the two admitting programs and stencil indices,
* two integer offsets of `2^r d` from the intersection of the two central
  lines `⟨g_u,·⟩ = o_u`, `⟨g_v,·⟩ = o_v`.

The decoder is exact (`mem_decoderOut`), and its description cost is the
sum of the costs of the eight components (`decoderOut_complexity_le`).
The offsets are bounded by `4B/τ + 1` when the determinant of the two
centres is at least `τ` (`decoderOffset_abs_le`).
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Rational helpers -/

theorem computable_ratInv : Computable (fun q : ℚ => q⁻¹) := by
  have hden : Primrec (fun q : ℚ => q.den) := ComputableReals.primrec_ratDen
  have hnum : Primrec (fun q : ℚ => q.num) := ComputableReals.primrec_ratNum
  have hneg : Primrec (fun q : ℚ => ((0 : ℕ) : ℤ) - (q.den : ℤ)) :=
    ComputableReals.primrec_natSubInt.comp (Primrec.const 0) hden
  have hpos : Primrec (fun q : ℚ => (q.den : ℤ)) := ComputableReals.primrec_natCastInt.comp hden
  have hlt : PrimrecPred (fun q : ℚ => q < 0) :=
    ComputableReals.primrec_ratLt.comp Primrec.id (Primrec.const 0)
  have heq : PrimrecPred (fun q : ℚ => q = 0) := Primrec.eq.comp Primrec.id (Primrec.const 0)
  have hN : Primrec (fun q : ℚ =>
      if q < 0 then ((0 : ℕ) : ℤ) - (q.den : ℤ) else if q = 0 then (0 : ℤ) else (q.den : ℤ)) :=
    Primrec.ite hlt hneg (Primrec.ite heq (Primrec.const 0) hpos)
  have hD : Primrec (fun q : ℚ => max q.num.natAbs 1) :=
    Primrec.nat_max.comp (ComputableReals.primrec_intNatAbs.comp hnum) (Primrec.const 1)
  refine computable_of_num_den hN.to_comp hD.to_comp
    (fun q => Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)) (fun q => ?_)
  have hinv : q⁻¹ = (q.den : ℚ) / (q.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [inv_div]
  rcases lt_trichotomy q 0 with h | h | h
  · have hn : q.num < 0 := Rat.num_neg.mpr h
    have hD' : (max q.num.natAbs 1 : ℕ) = q.num.natAbs := max_eq_left (by omega)
    simp only [h, ↓reduceIte, hD', hinv]
    have habs : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hn)]
    rw [habs]
    push_cast
    ring
  · subst h; simp
  · have hn : 0 < q.num := Rat.num_pos.mpr h
    have hD' : (max q.num.natAbs 1 : ℕ) = q.num.natAbs := max_eq_left (by omega)
    simp only [not_lt.mpr h.le, h.ne', ↓reduceIte, hD', hinv]
    have habs : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)]
    rw [habs]
    push_cast
    ring

/-- The `i`-th component of a list code. -/
def tupleAt (x : BitString) (i : ℕ) : BitString := decodeFirst (decodeSecond^[i] x)

theorem tupleAt_computable (i : ℕ) : Computable (fun x => tupleAt x i) :=
  decodeFirst_computable.comp (iterate_decodeSecond_computable i)

theorem tupleAt_listCode (l : List BitString) (i : ℕ) (h : i < l.length) :
    tupleAt (listCode l) i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => simp [tupleAt, decodeFirst_pairCode]
    | succ i =>
      simp only [tupleAt, listCode_cons, Function.iterate_succ, Function.comp_apply,
        decodeSecond_pairCode, List.getElem_cons_succ]
      exact ih i (by simpa using h)

/-- A planar rational vector from its two coordinates. -/
def pt2 (x y : ℚ) : Q2 := fun i => if i = 0 then x else y

theorem pt2_computable {α : Type*} [Primcodable α] {x y : α → ℚ} (hx : Computable x)
    (hy : Computable y) : Computable (fun a => pt2 (x a) (y a)) := by
  apply computable_coords
  intro j
  fin_cases j
  · exact hx.of_eq (fun _ => by simp [pt2])
  · exact hy.of_eq (fun _ => by simp [pt2])

theorem pt2_eta (g : Q2) : pt2 (g 0) (g 1) = g := by
  funext i
  fin_cases i <;> simp [pt2]

/-- The determinant of two planar rational vectors. -/
def det2 (g h : Q2) : ℚ := g 0 * h 1 - g 1 * h 0

/-- The intersection of the lines `⟨g,·⟩ = o` and `⟨h,·⟩ = p`. -/
def stripSolve (g h : Q2) (o p : ℚ) : Q2 :=
  pt2 ((o * h 1 - p * g 1) * (det2 g h)⁻¹) ((g 0 * p - h 0 * o) * (det2 g h)⁻¹)

theorem stripSolve_computable {α : Type*} [Primcodable α] {g h : α → Q2} {o p : α → ℚ}
    (hg : Computable g) (hh : Computable h) (ho : Computable o) (hp : Computable p) :
    Computable (fun a => stripSolve (g a) (h a) (o a) (p a)) := by
  have c (i : Fin 2) (f : α → Q2) (hf : Computable f) : Computable (fun a => f a i) :=
    computable_apply_coord hf i
  have mul {u v : α → ℚ} (hu : Computable u) (hv : Computable v) :
      Computable (fun a => u a * v a) := computable₂_ratMul.comp hu hv
  have sub {u v : α → ℚ} (hu : Computable u) (hv : Computable v) :
      Computable (fun a => u a - v a) := ComputableReals.computable_ratSub.comp hu hv
  have hdet : Computable (fun a => (det2 (g a) (h a))⁻¹) :=
    computable_ratInv.comp (sub (mul (c 0 g hg) (c 1 h hh)) (mul (c 1 g hg) (c 0 h hh)))
  exact pt2_computable (mul (sub (mul ho (c 1 h hh)) (mul hp (c 1 g hg))) hdet)
    (mul (sub (mul (c 0 g hg) hp) (mul (c 0 h hh) ho)) hdet)

theorem dot_stripSolve (g h : Q2) (o p : ℚ) (hdet : det2 g h ≠ 0) :
    dot g (stripSolve g h o p) = o ∧ dot h (stripSolve g h o p) = p := by
  have e0 : stripSolve g h o p 0 = (o * h 1 - p * g 1) * (det2 g h)⁻¹ := by
    simp [stripSolve, pt2]
  have e1 : stripSolve g h o p 1 = (g 0 * p - h 0 * o) * (det2 g h)⁻¹ := by
    simp [stripSolve, pt2]
  unfold dot
  rw [e0, e1]
  constructor
  · have key : g 0 * ((o * h 1 - p * g 1) * (det2 g h)⁻¹) +
        g 1 * ((g 0 * p - h 0 * o) * (det2 g h)⁻¹) = o * det2 g h * (det2 g h)⁻¹ := by
      unfold det2; ring
    rw [key, mul_assoc, mul_inv_cancel₀ hdet, mul_one]
  · have key : h 0 * ((o * h 1 - p * g 1) * (det2 g h)⁻¹) +
        h 1 * ((g 0 * p - h 0 * o) * (det2 g h)⁻¹) = p * det2 g h * (det2 g h)⁻¹ := by
      unfold det2; ring
    rw [key, mul_assoc, mul_inv_cancel₀ hdet, mul_one]

/-- A dyadic floor shifted by an integer number of grid steps. -/
def shiftCoord (x : ℚ) (r : ℕ) (k : ℤ) : ℚ :=
  rationalDyadicFloor x r + (k : ℚ) / ((2 ^ r : ℕ) : ℚ)

theorem shiftCoord_computable {α : Type*} [Primcodable α] {x : α → ℚ} {r : α → ℕ}
    {k : α → ℤ} (hx : Computable x) (hr : Computable r) (hk : Computable k) :
    Computable (fun a => shiftCoord (x a) (r a) (k a)) := by
  have hD : Computable (fun a => 2 ^ r a) := comp_pow.comp hr
  have hq : Computable (fun a => (k a : ℚ) / ((2 ^ r a : ℕ) : ℚ)) :=
    computable_of_num_den hk hD (fun a => by positivity) (fun _ => rfl)
  have h1 : Computable (fun a => rationalDyadicFloor (x a) (r a)) :=
    (rationalDyadicFloor_computable.comp (hx.pair hr)).of_eq (fun _ => rfl)
  exact (computable₂_ratAdd.comp h1 hq).of_eq (fun _ => rfl)

/-- The offset of the grid point `y` from the floor of `x`, in grid steps. -/
def gridOffset (x y : ℚ) (r : ℕ) : ℤ := ⌊y * (2 : ℚ) ^ r⌋ - ⌊x * (2 : ℚ) ^ r⌋

theorem shiftCoord_gridOffset (x y : ℚ) (r : ℕ) :
    shiftCoord x r (gridOffset x y r) = rationalDyadicFloor y r := by
  unfold shiftCoord gridOffset rationalDyadicFloor
  push_cast
  ring

/-- Integers as binary words. -/
def zcode (k : ℤ) : BitString := natBits (Encodable.encode k)

def zdecode (b : BitString) : ℤ := (Encodable.decode (α := ℤ) (decodeBits b)).getD 0

theorem zdecode_zcode (k : ℤ) : zdecode (zcode k) = k := by
  simp only [zdecode, zcode, natBits, decodeBits_natBits, Encodable.encodek, Option.getD_some]

theorem zdecode_computable : Computable zdecode :=
  Computable.option_getD (Computable.decode.comp decodeBits_computable) (Computable.const 0)

/-! ## The decoder -/

section Decoder

variable (Φ : List ℕ × ℕ →. ℕ) (K₀ : ℕ)

/-- The input of the first (`u = 1`) or second (`u = 2`) admitting computation. -/
def decInput (side : Bool) (x c : BitString) : List ℕ × (BitString × BitString) :=
  let a := tupleAt x 1
  let w := wdec (cond side (decodeFirst c) (decodeSecond c))
  (w, (tupleAt x (cond side 2 3),
    condCode (param a 1) K₀ (centreOf (param a 0) w) (vdec (tupleAt x 0))
      (decodeBits (tupleAt x (cond side 4 5)))))

theorem decInput_computable (side : Bool) :
    Computable (fun y : BitString × BitString => decInput K₀ side y.1 y.2) := by
  have ha : Computable (fun y : BitString × BitString => tupleAt y.1 1) :=
    (tupleAt_computable 1).comp Computable.fst
  have hw : Computable (fun y : BitString × BitString =>
      wdec (cond side (decodeFirst y.2) (decodeSecond y.2))) := by
    cases side
    · exact wdec_computable.comp (decodeSecond_computable.comp Computable.snd)
    · exact wdec_computable.comp (decodeFirst_computable.comp Computable.snd)
  have hr : Computable (fun y : BitString × BitString => param (tupleAt y.1 1) 0) :=
    (param_computable 0).comp ha
  have hs : Computable (fun y : BitString × BitString => param (tupleAt y.1 1) 1) :=
    (param_computable 1).comp ha
  have hcond := condCode_computable K₀ hs (centreOf_computable hr hw)
    (vdec_computable.comp ((tupleAt_computable 0).comp Computable.fst))
    (decodeBits_computable.comp ((tupleAt_computable (cond side 4 5)).comp Computable.fst))
  exact hw.pair (((tupleAt_computable (cond side 2 3)).comp Computable.fst).pair hcond)

/-- The decoded target from the two outputs. -/
def decFinish (x c ou ov : BitString) : BitString :=
  let a := tupleAt x 1
  let r := param a 0
  let p := stripSolve (centreOf r (wdec (decodeFirst c))) (centreOf r (wdec (decodeSecond c)))
    (outValue ou) (outValue ov)
  vcode (pt2 (shiftCoord (p 0) r (zdecode (tupleAt x 6)))
    (shiftCoord (p 1) r (zdecode (tupleAt x 7))))

theorem decFinish_computable :
    Computable (fun y : (BitString × BitString) × (BitString × BitString) =>
      decFinish y.1.1 y.1.2 y.2.1 y.2.2) := by
  have hx : Computable (fun y : (BitString × BitString) × (BitString × BitString) => y.1.1) :=
    Computable.fst.comp Computable.fst
  have hc : Computable (fun y : (BitString × BitString) × (BitString × BitString) => y.1.2) :=
    Computable.snd.comp Computable.fst
  have hr := (param_computable 0).comp ((tupleAt_computable 1).comp hx)
  have hgu := centreOf_computable hr (wdec_computable.comp (decodeFirst_computable.comp hc))
  have hgv := centreOf_computable hr (wdec_computable.comp (decodeSecond_computable.comp hc))
  have hp := stripSolve_computable hgu hgv (outValue_computable.comp
    (Computable.fst.comp Computable.snd)) (outValue_computable.comp
    (Computable.snd.comp Computable.snd))
  have h0 := shiftCoord_computable (computable_apply_coord hp 0) hr
    (zdecode_computable.comp ((tupleAt_computable 6).comp hx))
  have h1 := shiftCoord_computable (computable_apply_coord hp 1) hr
    (zdecode_computable.comp ((tupleAt_computable 7).comp hx))
  exact vcode_computable.comp (pt2_computable h0 h1)

/-- Run both admitting computations and decode. -/
def decoderOut (x c : BitString) : Part BitString :=
  (stringOp Φ (decInput K₀ true x c).1 (decInput K₀ true x c).2.1
      (decInput K₀ true x c).2.2).bind fun ou =>
    (stringOp Φ (decInput K₀ false x c).1 (decInput K₀ false x c).2.1
      (decInput K₀ false x c).2.2).map fun ov => decFinish x c ou ov

theorem decoderOut_partrec (hΦ : Partrec Φ) :
    Partrec (fun y : BitString × BitString => decoderOut Φ K₀ y.1 y.2) := by
  have hS := stringOp_partrec Φ hΦ
  have h1 := hS.comp (decInput_computable K₀ true)
  have h2 : Partrec (fun z : (BitString × BitString) × BitString =>
      stringOp Φ (decInput K₀ false z.1.1 z.1.2).1 (decInput K₀ false z.1.1 z.1.2).2.1
        (decInput K₀ false z.1.1 z.1.2).2.2) :=
    hS.comp ((decInput_computable K₀ false).comp Computable.fst)
  have hfin : Computable₂ (fun (z : (BitString × BitString) × BitString) (ov : BitString) =>
      decFinish z.1.1 z.1.2 z.2 ov) :=
    (decFinish_computable.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂
  exact (h1.bind (h2.map hfin).to₂).of_eq (fun _ => rfl)

/-- The decoder recovers every common target exactly. -/
theorem mem_decoderOut {a z : BitString} {wu wv : List ℕ} {πu πv ou ov : BitString}
    {au av : ℕ} (hz : gridCode z (param a 0) = z)
    (hou : ou ∈ stringOp Φ wu πu
      (condCode (param a 1) K₀ (centreOf (param a 0) wu) (vdec z) au))
    (hov : ov ∈ stringOp Φ wv πv
      (condCode (param a 1) K₀ (centreOf (param a 0) wv) (vdec z) av)) :
    let p := stripSolve (centreOf (param a 0) wu) (centreOf (param a 0) wv)
      (outValue ou) (outValue ov)
    z ∈ decoderOut Φ K₀ (listCode [gridCode z (param a 1), a, πu, πv, natBits au, natBits av,
      zcode (gridOffset (p 0) (vdec z 0) (param a 0)),
      zcode (gridOffset (p 1) (vdec z 1) (param a 0))]) (pairCode (wcode wu) (wcode wv)) := by
  intro p
  set x := listCode [gridCode z (param a 1), a, πu, πv, natBits au, natBits av,
      zcode (gridOffset (p 0) (vdec z 0) (param a 0)),
      zcode (gridOffset (p 1) (vdec z 1) (param a 0))]
  have t0 : tupleAt x 0 = gridCode z (param a 1) := tupleAt_listCode _ 0 (by simp)
  have t1 : tupleAt x 1 = a := tupleAt_listCode _ 1 (by simp)
  have t2 : tupleAt x 2 = πu := tupleAt_listCode _ 2 (by simp)
  have t3 : tupleAt x 3 = πv := tupleAt_listCode _ 3 (by simp)
  have t4 : tupleAt x 4 = natBits au := tupleAt_listCode _ 4 (by simp)
  have t5 : tupleAt x 5 = natBits av := tupleAt_listCode _ 5 (by simp)
  have t6 : tupleAt x 6 = zcode (gridOffset (p 0) (vdec z 0) (param a 0)) :=
    tupleAt_listCode _ 6 (by simp)
  have t7 : tupleAt x 7 = zcode (gridOffset (p 1) (vdec z 1) (param a 0)) :=
    tupleAt_listCode _ 7 (by simp)
  have hgrid : vdec z = grid (vdec z) (param a 0) := by
    conv_lhs => rw [← hz]
    simp [gridCode]
  have hcond (w : List ℕ) (i : ℕ) :
      condCode (param a 1) K₀ (centreOf (param a 0) w) (vdec (gridCode z (param a 1))) i =
        condCode (param a 1) K₀ (centreOf (param a 0) w) (vdec z) i := by
    simp only [condCode, condValue, gridCode, vdec_vcode, grid_grid _ le_rfl]
  have hnb (n : ℕ) : decodeBits (natBits n) = n := by simp [natBits, decodeBits_natBits]
  unfold decoderOut
  refine Part.mem_bind_iff.mpr ⟨ou, ?_, (Part.mem_map_iff _).mpr ⟨ov, ?_, ?_⟩⟩
  · simpa [decInput, t0, t1, t2, t4, hnb, decodeFirst_pairCode, wdec_wcode, hcond] using hou
  · simpa [decInput, t0, t1, t3, t5, hnb, decodeSecond_pairCode, wdec_wcode, hcond] using hov
  · simp only [decFinish, t1, t6, t7, zdecode_zcode, decodeFirst_pairCode, decodeSecond_pairCode,
      wdec_wcode]
    rw [shiftCoord_gridOffset, shiftCoord_gridOffset]
    have h0 : rationalDyadicFloor (vdec z 0) (param a 0) = vdec z 0 := by
      conv_rhs => rw [hgrid]
      rfl
    have h1 : rationalDyadicFloor (vdec z 1) (param a 0) = vdec z 1 := by
      conv_rhs => rw [hgrid]
      rfl
    rw [h0, h1, pt2_eta]
    conv_rhs => rw [← hz]
    simp only [gridCode]
    rw [← hgrid]

/-- The conditional cost of a common target is the sum of the costs of the
decoder's eight components, up to a constant. -/
theorem decoderOut_complexity_le (A : Set ℕ) (hΦ : Partrec Φ) :
    ∃ C : ℕ, ∀ (xs : List BitString) (c z : BitString), xs.length = 8 →
      z ∈ decoderOut Φ K₀ (listCode xs) c →
      oraclePrefixComplexityNat A z c ≤ (xs.map (oracleComplexity A)).sum + C := by
  obtain ⟨c₁, h₁⟩ := oracle_partial_map_le A (fun y => decoderOut Φ K₀ y.1 y.2)
    (Partrec.recursiveIn (decoderOut_partrec Φ K₀ hΦ))
  obtain ⟨c₂, h₂⟩ := oracle_condition_map_le A (fun _ => []) (Computable.const [])
  obtain ⟨c₃, h₃⟩ := oracle_tuple_bounds_composition A 8 (fun xs => Part.some (listCode xs))
    (Partrec.recursiveIn listCode_computable.partrec)
  refine ⟨c₁ + c₂ + c₃, fun xs c z hlen hz => ?_⟩
  have e1 := h₁ (listCode xs) c z hz
  have e2 := h₂ (listCode xs) c
  have e3 := h₃ xs (listCode xs) hlen (Part.mem_some _)
  simp only [oracleComplexity] at e3 ⊢
  omega

end Decoder

end

end Kolmogorov.PointToSet.Cholak
