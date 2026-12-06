/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceGeometry
import EffectiveDimension.Distance.CholakProjectionCounting

/-!
# The two-annulus decoder

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3, repaired form. A
common target `z` of two centres is recovered from its coarse floor, the
parameter record, the two admitting programs and stencil indices, the side
of the line through the centres, and two integer offsets. The decoder runs
both admitting programs, searches the precision-`r` grid for the first point
of the target box that passes both annulus tests on the chosen side, and
shifts it by the offsets. `decoder_offset_bound` bounds the offsets by the
two-annulus inverse.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Candidate grid points and the annulus test -/

/-- The precision-`r` grid point whose integer coordinates are coded by `n`. -/
def candPt (r n : ℕ) : Q2 :=
  pt2 (((Denumerable.ofNat (ℤ × ℤ) n).1 : ℚ) / ((2 ^ r : ℕ) : ℚ))
    (((Denumerable.ofNat (ℤ × ℤ) n).2 : ℚ) / ((2 ^ r : ℕ) : ℚ))

theorem candPt_computable : Computable₂ candPt := by
  have hk : Computable (fun p : ℕ × ℕ => Denumerable.ofNat (ℤ × ℤ) p.2) :=
    (Computable.ofNat (ℤ × ℤ)).comp Computable.snd
  have hD : Computable (fun p : ℕ × ℕ => 2 ^ p.1) := comp_pow.comp Computable.fst
  have h0 : Computable (fun p : ℕ × ℕ =>
      ((Denumerable.ofNat (ℤ × ℤ) p.2).1 : ℚ) / ((2 ^ p.1 : ℕ) : ℚ)) :=
    computable_of_num_den (Computable.fst.comp hk) hD (fun _ => by positivity) (fun _ => rfl)
  have h1 : Computable (fun p : ℕ × ℕ =>
      ((Denumerable.ofNat (ℤ × ℤ) p.2).2 : ℚ) / ((2 ^ p.1 : ℕ) : ℚ)) :=
    computable_of_num_den (Computable.snd.comp hk) hD (fun _ => by positivity) (fun _ => rfl)
  exact (pt2_computable h0 h1).to₂

theorem candPt_encode (r : ℕ) (k : ℤ × ℤ) :
    candPt r (Encodable.encode k) = pt2 ((k.1 : ℚ) / ((2 ^ r : ℕ) : ℚ)) ((k.2 : ℚ) / ((2 ^ r : ℕ) : ℚ)) := by
  rw [candPt, Denumerable.ofNat_encode]

/-- A precision-`r` grid point is a candidate. -/
theorem exists_candPt_eq {z : Q2} {r : ℕ} (hz : grid z r = z) : ∃ n, candPt r n = z := by
  refine ⟨Encodable.encode (⌊z 0 * (2 : ℚ) ^ r⌋, ⌊z 1 * (2 : ℚ) ^ r⌋), ?_⟩
  rw [candPt_encode]
  conv_rhs => rw [← hz, ← pt2_eta (grid z r)]
  simp [grid, rationalDyadicGrid, rationalDyadicFloor]

theorem det2_computable {α : Type*} [Primcodable α] {g h : α → Q2} (hg : Computable g)
    (hh : Computable h) : Computable (fun a => det2 (g a) (h a)) := by
  have c (k : Fin 2) (f : α → Q2) (hf : Computable f) : Computable (fun a => f a k) :=
    computable_apply_coord hf k
  exact (ComputableReals.computable_ratSub.comp (computable₂_ratMul.comp (c 0 g hg) (c 1 h hh))
    (computable₂_ratMul.comp (c 1 g hg) (c 0 h hh))).of_eq (fun _ => rfl)

/-- The side of the line through `gu` and `gv` on which `g` lies. -/
def sideBit (gu gv g : Q2) : Bool := decide (0 < det2 (sub2 g gu) (sub2 gv gu))

theorem sideBit_computable {α : Type*} [Primcodable α] {gu gv g : α → Q2} (hu : Computable gu)
    (hv : Computable gv) (hg : Computable g) : Computable (fun a => sideBit (gu a) (gv a) (g a)) :=
  ComputableReals.primrec_ratLt.decide.to_comp.comp (Computable.const 0)
    (det2_computable (sub2_computable hg hu) (sub2_computable hv hu))

section Decoder

variable (Φ : List ℕ × ℕ →. ℕ) (K₀ B : ℕ) (a₀ : Q2) (wA : ℚ)

/-- Both annulus tests, the box test and the side test. -/
def annTest (r : ℕ) (gu gv : Q2) (ou ov : ℚ) (side : Bool) (g : Q2) : Bool :=
  boxTest a₀ wA g && scalarClose r B ou (rdist r gu g) && scalarClose r B ov (rdist r gv g) &&
    decide (sideBit gu gv g = side)

theorem annTest_iff (r : ℕ) (gu gv : Q2) (ou ov : ℚ) (side : Bool) (g : Q2) :
    annTest B a₀ wA r gu gv ou ov side g = true ↔
      BoxOK a₀ wA g ∧ |ou - rdist r gu g| ≤ (B : ℚ) / 2 ^ r ∧
        |ov - rdist r gv g| ≤ (B : ℚ) / 2 ^ r ∧ sideBit gu gv g = side := by
  simp only [annTest, Bool.and_eq_true, decide_eq_true_eq, scalarClose_iff, BoxOK, and_assoc]

theorem annTest_computable {α : Type*} [Primcodable α] {r : α → ℕ} {gu gv : α → Q2}
    {ou ov : α → ℚ} {side : α → Bool} {g : α → Q2} (hr : Computable r) (hu : Computable gu)
    (hv : Computable gv) (hou : Computable ou) (hov : Computable ov) (hs : Computable side)
    (hg : Computable g) :
    Computable (fun x => annTest B a₀ wA (r x) (gu x) (gv x) (ou x) (ov x) (side x) (g x)) := by
  have h1 := boxTest_computable a₀ wA hg
  have h2 := scalarClose_computable B hr hou (rdist_computable hr hu hg)
  have h3 := scalarClose_computable B hr hov (rdist_computable hr hv hg)
  have h4 := computable_decide_eq (sideBit_computable hu hv hg) hs
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3)
    h4).of_eq (fun _ => rfl)

/-- The input of the first (`true`) or second (`false`) admitting computation. -/
def decInputD (side : Bool) (x c : BitString) : List ℕ × (BitString × BitString) :=
  let a := tupleAt x 1
  let w := wdec (cond side (decodeFirst c) (decodeSecond c))
  (w, (tupleAt x (cond side 2 3),
    condCodeD (param a 1) K₀ (centreOf (param a 0) w) (vdec (tupleAt x 0))
      (decodeBits (tupleAt x (cond side 4 5)))))

theorem decInputD_computable (side : Bool) :
    Computable (fun y : BitString × BitString => decInputD K₀ side y.1 y.2) := by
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
  have hcond := condCodeD_computable K₀ hs (centreOf_computable hr hw)
    (vdec_computable.comp ((tupleAt_computable 0).comp Computable.fst))
    (decodeBits_computable.comp ((tupleAt_computable (cond side 4 5)).comp Computable.fst))
  exact hw.pair (((tupleAt_computable (cond side 2 3)).comp Computable.fst).pair hcond)

/-- The side bit stored in the description. -/
def storedSide (x : BitString) : Bool := decide (decodeBits (tupleAt x 6) = 1)

theorem storedSide_computable : Computable storedSide :=
  computable_decide_eq (decodeBits_computable.comp (tupleAt_computable 6)) (Computable.const 1)

/-- The precision of the description. -/
def precOf (x : BitString) : ℕ := param (tupleAt x 1) 0

theorem precOf_computable : Computable precOf := (param_computable 0).comp (tupleAt_computable 1)

/-- The search predicate. -/
def searchTest (x c ou ov : BitString) (n : ℕ) : Bool :=
  annTest B a₀ wA (precOf x) (centreOf (precOf x) (wdec (decodeFirst c)))
    (centreOf (precOf x) (wdec (decodeSecond c))) (outValue ou) (outValue ov) (storedSide x)
    (candPt (precOf x) n)

theorem searchTest_computable :
    Computable (fun y : ((BitString × BitString) × (BitString × BitString)) × ℕ =>
      searchTest B a₀ wA y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2) := by
  have hx : Computable (fun y : ((BitString × BitString) × (BitString × BitString)) × ℕ =>
      y.1.1.1) := Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hc : Computable (fun y : ((BitString × BitString) × (BitString × BitString)) × ℕ =>
      y.1.1.2) := Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hr := precOf_computable.comp hx
  exact annTest_computable B a₀ wA hr
    (centreOf_computable hr (wdec_computable.comp (decodeFirst_computable.comp hc)))
    (centreOf_computable hr (wdec_computable.comp (decodeSecond_computable.comp hc)))
    (outValue_computable.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
    (outValue_computable.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    (storedSide_computable.comp hx) (candPt_computable.comp hr Computable.snd)

/-- The decoded target from the found grid point. -/
def decFinishD (x : BitString) (n : ℕ) : BitString :=
  vcode (pt2 (shiftCoord (candPt (precOf x) n 0) (precOf x) (zdecode (tupleAt x 7)))
    (shiftCoord (candPt (precOf x) n 1) (precOf x) (zdecode (tupleAt x 8))))

theorem decFinishD_computable : Computable₂ decFinishD := by
  have hx : Computable (fun y : BitString × ℕ => y.1) := Computable.fst
  have hr := precOf_computable.comp hx
  have hg := candPt_computable.comp hr Computable.snd
  have h0 := shiftCoord_computable (computable_apply_coord hg 0) hr
    (zdecode_computable.comp ((tupleAt_computable 7).comp hx))
  have h1 := shiftCoord_computable (computable_apply_coord hg 1) hr
    (zdecode_computable.comp ((tupleAt_computable 8).comp hx))
  exact (vcode_computable.comp (pt2_computable h0 h1)).to₂

/-- Run both admitting computations, search and decode. -/
def decoderOutD (x c : BitString) : Part BitString :=
  (stringOp Φ (decInputD K₀ true x c).1 (decInputD K₀ true x c).2.1
      (decInputD K₀ true x c).2.2).bind fun ou =>
    (stringOp Φ (decInputD K₀ false x c).1 (decInputD K₀ false x c).2.1
      (decInputD K₀ false x c).2.2).bind fun ov =>
      (Nat.rfind fun n => Part.some (searchTest B a₀ wA x c ou ov n)).map (decFinishD x)

theorem decoderOutD_partrec (hΦ : Partrec Φ) :
    Partrec (fun y : BitString × BitString => decoderOutD Φ K₀ B a₀ wA y.1 y.2) := by
  have hS := stringOp_partrec Φ hΦ
  have h1 := hS.comp (decInputD_computable K₀ true)
  have h2 : Partrec (fun z : (BitString × BitString) × BitString =>
      stringOp Φ (decInputD K₀ false z.1.1 z.1.2).1 (decInputD K₀ false z.1.1 z.1.2).2.1
        (decInputD K₀ false z.1.1 z.1.2).2.2) :=
    hS.comp ((decInputD_computable K₀ false).comp Computable.fst)
  have hsearch : Partrec (fun z : (BitString × BitString) × (BitString × BitString) =>
      Nat.rfind fun n => Part.some (searchTest B a₀ wA z.1.1 z.1.2 z.2.1 z.2.2 n)) := by
    refine Partrec.rfind ?_
    exact (searchTest_computable B a₀ wA).partrec.to₂
  have h3 : Partrec (fun z : ((BitString × BitString) × BitString) × BitString =>
      (Nat.rfind fun n => Part.some (searchTest B a₀ wA z.1.1.1 z.1.1.2 z.1.2 z.2 n)).map
        (decFinishD z.1.1.1)) := by
    have hs' := hsearch.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))
    exact hs'.map (decFinishD_computable.comp
      (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
      Computable.snd).to₂
  have h23 : Partrec (fun z : (BitString × BitString) × BitString =>
      (stringOp Φ (decInputD K₀ false z.1.1 z.1.2).1 (decInputD K₀ false z.1.1 z.1.2).2.1
        (decInputD K₀ false z.1.1 z.1.2).2.2).bind fun ov =>
        (Nat.rfind fun n => Part.some (searchTest B a₀ wA z.1.1 z.1.2 z.2 ov n)).map
          (decFinishD z.1.1)) :=
    h2.bind h3.to₂
  exact (h1.bind h23.to₂).of_eq (fun _ => rfl)

/-- The decoder recovers every common target exactly, for some grid point
`g` passing the tests. -/
theorem mem_decoderOutD {a z : BitString} {wu wv : List ℕ} {πu πv ou ov : BitString}
    {au av : ℕ} (hz : gridCode z (param a 0) = z) (hbox : BoxOK a₀ wA (vdec z))
    (hou : ou ∈ stringOp Φ wu πu
      (condCodeD (param a 1) K₀ (centreOf (param a 0) wu) (vdec z) au))
    (hov : ov ∈ stringOp Φ wv πv
      (condCodeD (param a 1) K₀ (centreOf (param a 0) wv) (vdec z) av))
    (hcu : |outValue ou - rdist (param a 0) (centreOf (param a 0) wu) (vdec z)| ≤
      (B : ℚ) / 2 ^ param a 0)
    (hcv : |outValue ov - rdist (param a 0) (centreOf (param a 0) wv) (vdec z)| ≤
      (B : ℚ) / 2 ^ param a 0) :
    ∃ g : Q2, BoxOK a₀ wA g ∧
      |outValue ou - rdist (param a 0) (centreOf (param a 0) wu) g| ≤ (B : ℚ) / 2 ^ param a 0 ∧
      |outValue ov - rdist (param a 0) (centreOf (param a 0) wv) g| ≤ (B : ℚ) / 2 ^ param a 0 ∧
      sideBit (centreOf (param a 0) wu) (centreOf (param a 0) wv) g =
        sideBit (centreOf (param a 0) wu) (centreOf (param a 0) wv) (vdec z) ∧
      z ∈ decoderOutD Φ K₀ B a₀ wA (listCode [gridCode z (param a 1), a, πu, πv, natBits au,
        natBits av,
        natBits (cond (sideBit (centreOf (param a 0) wu) (centreOf (param a 0) wv) (vdec z)) 1 0),
        zcode (gridOffset (g 0) (vdec z 0) (param a 0)),
        zcode (gridOffset (g 1) (vdec z 1) (param a 0))]) (pairCode (wcode wu) (wcode wv)) := by
  obtain ⟨r, hr⟩ : ∃ t, t = param a 0 := ⟨_, rfl⟩
  obtain ⟨gu, hgu⟩ : ∃ g, g = centreOf r wu := ⟨_, rfl⟩
  obtain ⟨gv, hgv⟩ : ∃ g, g = centreOf r wv := ⟨_, rfl⟩
  obtain ⟨sd, hsd⟩ : ∃ b, b = sideBit gu gv (vdec z) := ⟨_, rfl⟩
  rw [← hr] at hz hou hov hcu hcv ⊢
  rw [← hgu] at hou hcu ⊢
  rw [← hgv] at hov hcv ⊢
  rw [← hsd]
  have hgrid : grid (vdec z) r = vdec z := by
    conv_rhs => rw [← hz]
    simp [gridCode]
  -- the search succeeds
  obtain ⟨nz, hnz⟩ := exists_candPt_eq hgrid
  set P : ℕ → Bool := fun n => annTest B a₀ wA r gu gv (outValue ou) (outValue ov) sd (candPt r n)
  have hPz : P nz = true := by
    simp only [P, hnz, annTest_iff]
    exact ⟨hbox, hcu, hcv, hsd.symm⟩
  have hdom : (Nat.rfind fun n => Part.some (P n)).Dom :=
    Nat.rfind_dom.mpr ⟨nz, by simp [hPz], fun _ => trivial⟩
  set n₀ := (Nat.rfind fun n => Part.some (P n)).get hdom
  have hn₀ : n₀ ∈ Nat.rfind fun n => Part.some (P n) := Part.get_mem hdom
  have hP₀ : P n₀ = true := by
    have := Nat.rfind_spec hn₀
    simpa using this
  set g := candPt r n₀
  have hg := (annTest_iff B a₀ wA r gu gv _ _ sd g).mp hP₀
  refine ⟨g, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, ?_⟩
  -- the decoder
  set x := listCode [gridCode z (param a 1), a, πu, πv, natBits au, natBits av,
    natBits (cond sd 1 0), zcode (gridOffset (g 0) (vdec z 0) r),
    zcode (gridOffset (g 1) (vdec z 1) r)]
  have t0 : tupleAt x 0 = gridCode z (param a 1) := tupleAt_listCode _ 0 (by simp)
  have t1 : tupleAt x 1 = a := tupleAt_listCode _ 1 (by simp)
  have t2 : tupleAt x 2 = πu := tupleAt_listCode _ 2 (by simp)
  have t3 : tupleAt x 3 = πv := tupleAt_listCode _ 3 (by simp)
  have t4 : tupleAt x 4 = natBits au := tupleAt_listCode _ 4 (by simp)
  have t5 : tupleAt x 5 = natBits av := tupleAt_listCode _ 5 (by simp)
  have t6 : tupleAt x 6 = natBits (cond sd 1 0) := tupleAt_listCode _ 6 (by simp)
  have t7 : tupleAt x 7 = zcode (gridOffset (g 0) (vdec z 0) r) := tupleAt_listCode _ 7 (by simp)
  have t8 : tupleAt x 8 = zcode (gridOffset (g 1) (vdec z 1) r) := tupleAt_listCode _ 8 (by simp)
  have hnb (n : ℕ) : decodeBits (natBits n) = n := by simp [natBits, decodeBits_natBits]
  have hprec : precOf x = r := by rw [precOf, t1, hr]
  have hside : storedSide x = sd := by
    rw [storedSide, t6, hnb]; cases sd <;> simp
  have hcond (w : Q2) (k : ℕ) :
      condCodeD (param a 1) K₀ w (vdec (gridCode z (param a 1))) k =
        condCodeD (param a 1) K₀ w (vdec z) k := by
    simp only [condCodeD, condValueD, gridCode, vdec_vcode, grid_grid _ le_rfl]
  have hsearch : (fun n => Part.some (searchTest B a₀ wA x (pairCode (wcode wu) (wcode wv)) ou ov n))
      = fun n => Part.some (P n) := by
    funext n
    simp only [searchTest, hprec, hside, decodeFirst_pairCode, decodeSecond_pairCode, wdec_wcode,
      ← hgu, ← hgv, P]
  unfold decoderOutD
  refine Part.mem_bind_iff.mpr ⟨ou, ?_, Part.mem_bind_iff.mpr ⟨ov, ?_, ?_⟩⟩
  · simpa [decInputD, t0, t1, t2, t4, hnb, decodeFirst_pairCode, wdec_wcode, hcond, ← hr, ← hgu]
      using hou
  · simpa [decInputD, t0, t1, t3, t5, hnb, decodeSecond_pairCode, wdec_wcode, hcond, ← hr, ← hgv]
      using hov
  · rw [hsearch]
    refine (Part.mem_map_iff _).mpr ⟨n₀, hn₀, ?_⟩
    simp only [decFinishD, hprec, t7, t8, zdecode_zcode]
    rw [shiftCoord_gridOffset, shiftCoord_gridOffset]
    have h0 : rationalDyadicFloor (vdec z 0) r = vdec z 0 := by
      conv_rhs => rw [← hgrid]
      rfl
    have h1 : rationalDyadicFloor (vdec z 1) r = vdec z 1 := by
      conv_rhs => rw [← hgrid]
      rfl
    rw [h0, h1, pt2_eta]
    conv_rhs => rw [← hz]
    simp only [gridCode]
    rw [hgrid]

/-- The conditional cost of a decoded target is the sum of the costs of the
nine components, up to a constant. -/
theorem decoderOutD_complexity_le (A : Set ℕ) (hΦ : Partrec Φ) :
    ∃ C : ℕ, ∀ (xs : List BitString) (c z : BitString), xs.length = 9 →
      z ∈ decoderOutD Φ K₀ B a₀ wA (listCode xs) c →
      oraclePrefixComplexityNat A z c ≤ (xs.map (oracleComplexity A)).sum + C := by
  obtain ⟨c₁, h₁⟩ := oracle_partial_map_le A (fun y => decoderOutD Φ K₀ B a₀ wA y.1 y.2)
    (Partrec.recursiveIn (decoderOutD_partrec Φ K₀ B a₀ wA hΦ))
  obtain ⟨c₂, h₂⟩ := oracle_condition_map_le A (fun _ => []) (Computable.const [])
  obtain ⟨c₃, h₃⟩ := oracle_tuple_bounds_composition A 9 (fun xs => Part.some (listCode xs))
    (Partrec.recursiveIn listCode_computable.partrec)
  refine ⟨c₁ + c₂ + c₃, fun xs c z hlen hz => ?_⟩
  have e1 := h₁ (listCode xs) c z hz
  have e2 := h₂ (listCode xs) c
  have e3 := h₃ xs (listCode xs) hlen (Part.mem_some _)
  simp only [oracleComplexity] at e3 ⊢
  omega

end Decoder

/-! ## The offset bound -/

theorem rat_abs_cast_le {x y : ℚ} (h : |x| ≤ y) : |(x : ℝ)| ≤ (y : ℝ) := by
  have := Rat.cast_le (K := ℝ).mpr h
  simpa using this

theorem dist_rat_eq (g v : Q2) :
    dist (rationalEuclideanPoint g) (rationalEuclideanPoint v) ^ 2 =
      ((g 0 : ℝ) - v 0) ^ 2 + ((g 1 : ℝ) - v 1) ^ 2 := by
  rw [← dot_sub2_real]
  simp only [dot, sub2]
  push_cast
  ring

/-- Two grid points passing both annulus tests on the same side are within
`O(2^{2q})` grid steps when the centres span a parallelogram of area at
least `τ` with the target. -/
theorem decoder_offset_bound (r B : ℕ) (gu gv g z : Q2) (ou ov : ℚ) (R τ : ℝ) (hτ : 0 < τ)
    (hR : ∀ k, |(g k : ℝ) - gu k| ≤ R ∧ |(z k : ℝ) - gu k| ≤ R ∧ |(g k : ℝ) - gv k| ≤ R ∧
      |(z k : ℝ) - gv k| ≤ R ∧ |(gv k : ℝ) - gu k| ≤ R)
    (hgu : |ou - rdist r gu g| ≤ (B : ℚ) / 2 ^ r) (hzu : |ou - rdist r gu z| ≤ (B : ℚ) / 2 ^ r)
    (hgv : |ov - rdist r gv g| ≤ (B : ℚ) / 2 ^ r) (hzv : |ov - rdist r gv z| ≤ (B : ℚ) / 2 ^ r)
    (hside : sideBit gu gv g = sideBit gu gv z)
    (hdet : τ ≤ |((det2 (sub2 z gu) (sub2 gv gu) : ℚ) : ℝ)|) (k : Fin 2) :
    |((gridOffset (g k) (z k) r : ℤ) : ℝ)| ≤ 12 * R ^ 2 * (2 * B + 2) / τ + 1 := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0).1
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  -- distances
  have hdist (c p q : Q2) (o : ℚ) (hp : |o - rdist r c p| ≤ (B : ℚ) / 2 ^ r)
      (hq : |o - rdist r c q| ≤ (B : ℚ) / 2 ^ r)
      (hpb : ∀ k, |(p k : ℝ) - c k| ≤ R) (hqb : ∀ k, |(q k : ℝ) - c k| ≤ R) :
      |(((p 0 : ℝ) - c 0) ^ 2 + ((p 1 : ℝ) - c 1) ^ 2) -
        (((q 0 : ℝ) - c 0) ^ 2 + ((q 1 : ℝ) - c 1) ^ 2)| ≤ 4 * R * ((2 * B + 2) / 2 ^ r) := by
    have e1 := rdist_close r c p
    have e2 := rdist_close r c q
    have f1 := rat_abs_cast_le hp
    have f2 := rat_abs_cast_le hq
    push_cast at f1 f2
    set dp := dist (rationalEuclideanPoint p) (rationalEuclideanPoint c)
    set dq := dist (rationalEuclideanPoint q) (rationalEuclideanPoint c)
    have hdd : |dp - dq| ≤ (2 * B + 2) / 2 ^ r := by
      have a1 := abs_le.mp e1
      have a2 := abs_le.mp e2
      have a3 := abs_le.mp f1
      have a4 := abs_le.mp f2
      have hB : (2 * (B : ℝ) + 2) / 2 ^ r = 1 / 2 ^ r + B / 2 ^ r + B / 2 ^ r + 1 / 2 ^ r := by
        ring
      rw [hB, abs_le]
      constructor <;> linarith
    have hsq (t : Q2) (ht : ∀ k, |(t k : ℝ) - c k| ≤ R) :
        dist (rationalEuclideanPoint t) (rationalEuclideanPoint c) ≤ 2 * R := by
      have h := dist_rat_eq t c
      have h0 := abs_le.mp (ht 0)
      have h1 := abs_le.mp (ht 1)
      have hd := dist_nonneg (x := rationalEuclideanPoint t) (y := rationalEuclideanPoint c)
      nlinarith
    rw [← dist_rat_eq, ← dist_rat_eq]
    have hp2 := hsq p hpb
    have hq2 := hsq q hqb
    have hdp := dist_nonneg (x := rationalEuclideanPoint p) (y := rationalEuclideanPoint c)
    have hdq := dist_nonneg (x := rationalEuclideanPoint q) (y := rationalEuclideanPoint c)
    have : dp ^ 2 - dq ^ 2 = (dp - dq) * (dp + dq) := by ring
    change |dp ^ 2 - dq ^ 2| ≤ _
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ dp + dq)]
    have hε : 0 ≤ (2 * (B : ℝ) + 2) / 2 ^ r := by positivity
    nlinarith [abs_nonneg (dp - dq)]
  have hEu := hdist gu g z ou hgu hzu (fun k => (hR k).1) (fun k => (hR k).2.1)
  have hEv := hdist gv g z ov hgv hzv (fun k => (hR k).2.2.1) (fun k => (hR k).2.2.2.1)
  have hside' : (0 < ((g 0 : ℝ) - gu 0) * ((gv 1 : ℝ) - gu 1) - ((g 1 : ℝ) - gu 1) * ((gv 0 : ℝ) - gu 0))
      ↔ (0 < ((z 0 : ℝ) - gu 0) * ((gv 1 : ℝ) - gu 1) - ((z 1 : ℝ) - gu 1) * ((gv 0 : ℝ) - gu 0)) := by
    have e (t : Q2) : (((t 0 : ℝ) - gu 0) * ((gv 1 : ℝ) - gu 1) - ((t 1 : ℝ) - gu 1) * ((gv 0 : ℝ) - gu 0))
        = ((det2 (sub2 t gu) (sub2 gv gu) : ℚ) : ℝ) := by
      simp only [det2, sub2]; push_cast; ring
    rw [e, e, Rat.cast_pos, Rat.cast_pos]
    simpa [sideBit] using hside
  have hdet' : τ ≤ |((z 0 : ℝ) - gu 0) * ((gv 1 : ℝ) - gu 1) - ((z 1 : ℝ) - gu 1) * ((gv 0 : ℝ) - gu 0)| := by
    have e : ((det2 (sub2 z gu) (sub2 gv gu) : ℚ) : ℝ) =
        ((z 0 : ℝ) - gu 0) * ((gv 1 : ℝ) - gu 1) - ((z 1 : ℝ) - gu 1) * ((gv 0 : ℝ) - gu 0) := by
      simp only [det2, sub2]; push_cast; ring
    rw [← e]; exact hdet
  have hm (k : Fin 2) : |((g k : ℝ) + z k) / 2 - gu k| ≤ R := by
    have h1 := abs_le.mp (hR k).1
    have h2 := abs_le.mp (hR k).2.1
    rw [abs_le]; constructor <;> linarith
  obtain ⟨b0, b1⟩ := annulus_coord_bound (g 0) (g 1) (z 0) (z 1) (gu 0) (gu 1) (gv 0) (gv 1)
    (4 * R * ((2 * B + 2) / 2 ^ r)) τ R hEu hEv hτ hdet' hside' (hR 0).2.2.2.2 (hR 1).2.2.2.2
    (hm 0) (hm 1)
  have hgz : |(g k : ℝ) - z k| ≤ 3 * R * (4 * R * ((2 * B + 2) / 2 ^ r)) / τ := by
    fin_cases k
    · exact b0
    · exact b1
  -- the offset
  have hfl := abs_floor_sub_floor_le (((z k : ℚ) : ℝ) * 2 ^ r) (((g k : ℚ) : ℝ) * 2 ^ r)
  have hc (t : ℚ) : ⌊t * (2 : ℚ) ^ r⌋ = ⌊(t : ℝ) * 2 ^ r⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]; push_cast; rfl
  unfold gridOffset
  rw [hc, hc]
  refine hfl.trans ?_
  have e : ((z k : ℝ) * 2 ^ r - (g k : ℝ) * 2 ^ r) = -(((g k : ℝ) - z k) * 2 ^ r) := by ring
  rw [e, abs_neg, abs_mul, abs_of_pos hpos]
  have : |(g k : ℝ) - z k| * 2 ^ r ≤ 12 * R ^ 2 * (2 * B + 2) / τ := by
    have h := mul_le_mul_of_nonneg_right hgz hpos.le
    have e2 : 3 * R * (4 * R * ((2 * B + 2) / 2 ^ r)) / τ * 2 ^ r = 12 * R ^ 2 * (2 * B + 2) / τ := by
      field_simp; ring
    linarith
  linarith

end

end Kolmogorov.PointToSet.Cholak
