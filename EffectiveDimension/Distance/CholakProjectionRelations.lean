/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionCandidateCoding

/-!
# The enumerable relations of the candidate-centre argument

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5.
All relations are indexed by one parameter record `a` (see `paramCode`), with
the parameters in this order:

| index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| name | r | s | q | k_X | k_S | m | t | k_E | b |

* `XRel`: precision-`r` grid targets with `K^A ≤ k_X` and a precision-`s`
  floor with `K^A ≤ k_S`;
* `RowRel`: the targets admitted by a candidate oracle string `w`;
* `TrueRowRel`: the targets admitted by the true joined oracle, which is
  enumerable only relative to that oracle;
* `NomRel`: nominated centre cells, with a large row and a chart condition;
* `KeptRel`: nominations kept by the per-parent cap `2^b`.

Each is uniformly enumerable in its oracle, so the rank constants do not
depend on the parameters.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Finite sublevel sets -/

theorem oracleSublevel_finite (B : Set ℕ) (w : BitString) (k : ℕ) :
    {u : BitString | oraclePrefixComplexityNat B u w ≤ k}.Finite := by
  by_contra h
  obtain ⟨F, hFs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (2 ^ k + 1)
  have := oracleConditionalSublevel_card_le B w F k (fun u hu => hFs hu)
  omega

/-! ## Grid codes and candidate strings -/

/-- The code of the precision-`r` floor of the vector coded by `z`. -/
def gridCode (z : BitString) (r : ℕ) : BitString := vcode (grid (vdec z) r)

theorem gridCode_computable {α : Type*} [Primcodable α] {z : α → BitString} {r : α → ℕ}
    (hz : Computable z) (hr : Computable r) :
    Computable (fun x => gridCode (z x) (r x)) :=
  vcode_computable.comp (grid_computable (vdec_computable.comp hz) hr)

theorem gridCode_vcode (g : Q2) (r : ℕ) : gridCode (vcode g) r = vcode (grid g r) := by
  simp [gridCode, vdec_vcode]

/-- A finite oracle string as a binary word. -/
def wcode (w : List ℕ) : BitString := natBits (Encodable.encode w)

/-- The inverse of `wcode`. -/
def wdec (b : BitString) : List ℕ := (Encodable.decode (α := List ℕ) (decodeBits b)).getD []

theorem wdec_wcode (w : List ℕ) : wdec (wcode w) = w := by
  simp [wdec, wcode, natBits, decodeBits_natBits]

theorem wcode_computable : Computable wcode :=
  natBits_computable.comp Computable.encode

theorem wdec_computable : Computable wdec :=
  Computable.option_getD (Computable.decode.comp decodeBits_computable) (Computable.const [])

/-- The section key of the row of a candidate string. -/
def rowKey (a : BitString) (w : List ℕ) : BitString := pairCode a (wcode w)

theorem rowKey_computable : Computable₂ rowKey :=
  (pairCode_computable.comp (Computable.fst.pair (wcode_computable.comp Computable.snd))).to₂

/-! ## Decision helpers -/

theorem computable_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => decide (f x = g x)) :=
  ((Primrec.eq : PrimrecRel (@Eq β)).decide.to_comp.comp hf hg)

theorem isREIn_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    (A : Set ℕ) {f g : α → β} (hf : Computable f) (hg : Computable g) :
    IsREIn A (fun x => f x = g x) :=
  isREIn_of_computable_decide (computable_decide_eq hf hg)

theorem isREIn_complexity_le {α : Type*} [Primcodable α] (A : Set ℕ) {z : α → BitString}
    {k : α → ℕ} (hz : Computable z) (hk : Computable k) :
    IsREIn A (fun x => oracleComplexity A (z x) ≤ k x) :=
  complexity_bound_isREIn A z (fun _ => []) k hz (Computable.const _) hk

/-! ## Targets -/

/-- Precision-`r` grid targets of bounded complexity whose precision-`s`
floor also has bounded complexity. -/
def XRel (A : Set ℕ) (a z : BitString) : Prop :=
  gridCode z (param a 0) = z ∧ oracleComplexity A z ≤ param a 3 ∧
    oracleComplexity A (gridCode z (param a 1)) ≤ param a 4

theorem isREIn_XRel_comp {κ : Type*} [Primcodable κ] (A : Set ℕ) {a z : κ → BitString}
    (ha : Computable a) (hz : Computable z) : IsREIn A (fun k => XRel A (a k) (z k)) := by
  unfold XRel
  have hp (i : ℕ) : Computable (fun k => param (a k) i) := (param_computable i).comp ha
  refine (isREIn_eq A (gridCode_computable hz (hp 0)) hz).and
    ((isREIn_complexity_le A hz (hp 3)).and ?_)
  exact isREIn_complexity_le A (gridCode_computable hz (hp 1)) (hp 4)

theorem uniformlyREIn_XRel (A : Set ℕ) : UniformlyREIn A (XRel A) :=
  isREIn_XRel_comp A Computable.fst Computable.snd

theorem XRel_finite (A : Set ℕ) (a : BitString) : {z | XRel A a z}.Finite :=
  (oracleSublevel_finite A [] (param a 3)).subset (fun _ hz => hz.2.1)

/-! ## Rows of candidate strings -/

/-- The targets admitted by the candidate string coded in the second half of
the key, at the parameters coded in its first half. -/
def RowRel (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (K₀ B : ℕ) (k z : BitString) : Prop :=
  XRel A (decodeFirst k) z ∧
    Admits (stringOp Φ (wdec (decodeSecond k))) (param (decodeFirst k) 0)
      (param (decodeFirst k) 1) (param (decodeFirst k) 5) K₀ B
      (centreOf (param (decodeFirst k) 0) (wdec (decodeSecond k))) (vdec z)

theorem RowRel_rowKey (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (K₀ B : ℕ) (a : BitString)
    (w : List ℕ) (z : BitString) :
    RowRel A Φ K₀ B (rowKey a w) z ↔
      XRel A a z ∧ Admits (stringOp Φ w) (param a 0) (param a 1) (param a 5) K₀ B
        (centreOf (param a 0) w) (vdec z) := by
  simp [RowRel, rowKey, decodeFirst_pairCode, decodeSecond_pairCode, wdec_wcode]

theorem uniformlyREIn_RowRel (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ)
    (K₀ B : ℕ) : UniformlyREIn A (RowRel A Φ K₀ B) := by
  unfold UniformlyREIn RowRel
  have hk : Computable (fun p : BitString × BitString => decodeFirst p.1) :=
    decodeFirst_computable.comp Computable.fst
  have hw : Computable (fun p : BitString × BitString => wdec (decodeSecond p.1)) :=
    wdec_computable.comp (decodeSecond_computable.comp Computable.fst)
  have hp (i : ℕ) : Computable (fun p : BitString × BitString => param (decodeFirst p.1) i) :=
    (param_computable i).comp hk
  refine (isREIn_XRel_comp A hk Computable.snd).and ?_
  have hS := stringOp_partrec Φ hΦ
  have hmap : Computable (fun y : (BitString × BitString) × (BitString × BitString) =>
      (wdec (decodeSecond y.1.1), y.2)) :=
    (hw.comp Computable.fst).pair Computable.snd
  have hΨ : PartrecIn {charOracle A}
      (fun y : (BitString × BitString) × (BitString × BitString) =>
        stringOp Φ (wdec (decodeSecond y.1.1)) y.2.1 y.2.2) :=
    Partrec.recursiveIn (hS.comp hmap)
  exact isREIn_admits A _ hΨ (hp 0) (hp 1) (hp 5)
    (centreOf_computable (hp 0) hw) (vdec_computable.comp Computable.snd) K₀ B

/-! ## The true row -/

/-- The targets admitted by the optimal machine relative to `O`, with the
centre `vO r` supplied by `O` itself. -/
def TrueRowRel (A O : Set ℕ) (vO : ℕ → Q2) (K₀ B : ℕ) (a z : BitString) : Prop :=
  XRel A a z ∧
    Admits (fun π c => optimalOraclePrefix O (π, c)) (param a 0) (param a 1) (param a 5)
      K₀ B (vO (param a 0)) (vdec z)

theorem computableIn_mono_reducible {α β : Type*} [Primcodable α] [Primcodable β]
    {P O : Set ℕ} {f : α → β} (hf : ComputableIn {charOracle P} f)
    (hPO : TuringReducible (charOracle P) (charOracle O)) :
    ComputableIn {charOracle O} f := by
  refine RecursiveIn.subst hf fun g hg => ?_
  obtain rfl := Set.mem_singleton_iff.mp hg
  exact hPO

theorem uniformlyREIn_TrueRowRel (A O : Set ℕ)
    (hAO : TuringReducible (charOracle A) (charOracle O)) (vO : ℕ → Q2)
    (hvO : ComputableIn {charOracle O} vO) (K₀ B : ℕ) :
    UniformlyREIn O (TrueRowRel A O vO K₀ B) := by
  have hX : IsREIn O (fun p : BitString × BitString => XRel A p.1 p.2) :=
    (isREIn_XRel_comp A Computable.fst Computable.snd).mono_oracle hAO
  have hU : PartrecIn {charOracle O} (optimalOraclePrefix O) :=
    (isDecompressorIn_iff_partrecIn _ _).mp (exists_optimalOraclePrefix_spec O).1
  have hΨ : PartrecIn {charOracle O}
      (fun y : ((BitString × BitString) × Q2) × (BitString × BitString) =>
        optimalOraclePrefix O y.2) :=
    hU.comp ComputableIn.snd
  have hp (i : ℕ) : Computable (fun k : (BitString × BitString) × Q2 => param k.1.1 i) :=
    (param_computable i).comp (Computable.fst.comp Computable.fst)
  have hadm := isREIn_admits O _ hΨ (hp 0) (hp 1) (hp 5) Computable.snd
    (vdec_computable.comp (Computable.snd.comp Computable.fst)) K₀ B
  have hr : ComputableIn {charOracle O} (fun p : BitString × BitString => param p.1 0) :=
    ((param_computable 0).comp Computable.fst).computableIn
  have hmap : ComputableIn {charOracle O}
      (fun p : BitString × BitString => (p, vO (param p.1 0))) :=
    ComputableIn.id.pair (hvO.comp hr)
  have h3 := IsREIn.comp hadm hmap
  exact hX.and (isREIn_of_iff h3 (fun p => Iff.rfl))

theorem TrueRowRel_finite (A O : Set ℕ) (vO : ℕ → Q2) (K₀ B : ℕ) (a : BitString) :
    {z | TrueRowRel A O vO K₀ B a z}.Finite :=
  (XRel_finite A a).subset (fun _ hz => hz.1)

/-! ## Nominated centres -/

/-- The chart test: within `1/8` of `e₀` in each coordinate and within
`9·2^{-r}` of the unit circle. -/
def chartTest (e₀ : Q2) (r : ℕ) (g : Q2) : Bool :=
  scalarClose 3 1 (g 0) (e₀ 0) && scalarClose 3 1 (g 1) (e₀ 1) && scalarClose r 9 (dot g g) 1

/-- Centres in the chart around `e₀`. -/
def chartOK (e₀ : Q2) (r : ℕ) (g : Q2) : Prop := chartTest e₀ r g = true

instance (e₀ : Q2) (r : ℕ) (g : Q2) : Decidable (chartOK e₀ r g) :=
  inferInstanceAs (Decidable (chartTest e₀ r g = true))

theorem chartOK_iff (e₀ : Q2) (r : ℕ) (g : Q2) :
    chartOK e₀ r g ↔ |g 0 - e₀ 0| ≤ 1 / 8 ∧ |g 1 - e₀ 1| ≤ 1 / 8 ∧
      |dot g g - 1| ≤ 9 / 2 ^ r := by
  simp only [chartOK, chartTest, Bool.and_eq_true, scalarClose_iff]
  norm_num [and_assoc]

theorem chartTest_computable {α : Type*} [Primcodable α] (e₀ : Q2) {r : α → ℕ} {g : α → Q2}
    (hr : Computable r) (hg : Computable g) :
    Computable (fun x => chartTest e₀ (r x) (g x)) := by
  have h0 := scalarClose_computable 1 (Computable.const 3) (computable_apply_coord hg 0)
    (Computable.const (e₀ 0))
  have h1 := scalarClose_computable 1 (Computable.const 3) (computable_apply_coord hg 1)
    (Computable.const (e₀ 1))
  have h2 := scalarClose_computable 9 hr (dot_computable hg hg) (Computable.const (1 : ℚ))
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h0 h1) h2).of_eq (fun _ => rfl)

/-- The duplicate-free enumeration of the rows. -/
def rowEnum (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ) :
    BitString → ℕ → Option BitString :=
  enumSection A (RowRel A Φ K₀ B) (uniformlyREIn_RowRel A Φ hΦ K₀ B)

/-- A row has at least `2^t` enumerated elements. -/
def LargeRow (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B t : ℕ)
    (k : BitString) : Prop :=
  ∃ n, 2 ^ t ≤ (enumerationPrefix (rowEnum A Φ hΦ K₀ B k) n).length

theorem isREIn_largeRow {κ : Type*} [Primcodable κ] (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ)
    (hΦ : Partrec Φ) (K₀ B : ℕ) {t : κ → ℕ} {k : κ → BitString} (ht : Computable t)
    (hk : Computable k) : IsREIn A (fun x => LargeRow A Φ hΦ K₀ B (t x) (k x)) := by
  have hpre := enumerationPrefix_computableIn A (rowEnum A Φ hΦ K₀ B)
    (enumSection_computableIn A _ _)
  have hargs : Computable (fun y : κ × ℕ => (k y.1, y.2)) :=
    (hk.comp Computable.fst).pair Computable.snd
  have hlen : ComputableIn {charOracle A} (fun y : κ × ℕ =>
      (enumerationPrefix (rowEnum A Φ hΦ K₀ B (k y.1)) y.2).length) :=
    Computable.list_length.computableIn.comp (hpre.comp hargs.computableIn)
  have hpow : Computable (fun y : κ × ℕ => 2 ^ t y.1) := comp_pow.comp (ht.comp Computable.fst)
  have hle : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
    (PrimrecPred.decide Primrec.nat_le).to_comp
  have htest : ComputableIn {charOracle A} (fun y : κ × ℕ =>
      decide (2 ^ t y.1 ≤ (enumerationPrefix (rowEnum A Φ hΦ K₀ B (k y.1)) y.2).length)) :=
    (hle.computableIn.comp (hpow.computableIn.pair hlen)).of_eq (fun _ => rfl)
  exact (isREIn_of_computableIn_decide A _ htest).exists

/-- Nominated centre cells: grid cells in the chart, of bounded complexity,
carrying a candidate string whose row is large. -/
def NomRel (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ) (e₀ : Q2)
    (a z : BitString) : Prop :=
  gridCode z (param a 0) = z ∧ chartOK e₀ (param a 0) (vdec z) ∧
    oracleComplexity A z ≤ param a 7 ∧
    ∃ w : List ℕ, vcode (centreOf (param a 0) w) = z ∧
      LargeRow A Φ hΦ K₀ B (param a 6) (rowKey a w)

theorem uniformlyREIn_NomRel (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ)
    (K₀ B : ℕ) (e₀ : Q2) : UniformlyREIn A (NomRel A Φ hΦ K₀ B e₀) := by
  have ha : Computable (fun p : BitString × BitString => p.1) := Computable.fst
  have hz : Computable (fun p : BitString × BitString => p.2) := Computable.snd
  have hp (i : ℕ) : Computable (fun p : BitString × BitString => param p.1 i) :=
    (param_computable i).comp ha
  have h1 := isREIn_eq A (gridCode_computable hz (hp 0)) hz
  have h2 : IsREIn A (fun p : BitString × BitString => chartOK e₀ (param p.1 0) (vdec p.2)) :=
    isREIn_eq A (chartTest_computable e₀ (hp 0) (vdec_computable.comp hz))
      (Computable.const true)
  have h3 := isREIn_complexity_le A hz (hp 7)
  have hq : Computable (fun y : (BitString × BitString) × List ℕ => y.1.1) :=
    Computable.fst.comp Computable.fst
  have hw : Computable (fun y : (BitString × BitString) × List ℕ => y.2) := Computable.snd
  have h4a := isREIn_eq A (vcode_computable.comp
    (centreOf_computable ((param_computable 0).comp hq) hw)) (Computable.snd.comp Computable.fst)
  have h4b := isREIn_largeRow A Φ hΦ K₀ B ((param_computable 6).comp hq)
    (rowKey_computable.comp hq hw)
  have h4 := (h4a.and h4b).exists
  exact h1.and (h2.and (h3.and h4))

/-- The duplicate-free enumeration of the nominations. -/
def nomEnum (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ) (e₀ : Q2) :
    BitString → ℕ → Option BitString :=
  enumSection A (NomRel A Φ hΦ K₀ B e₀) (uniformlyREIn_NomRel A Φ hΦ K₀ B e₀)

/-- The precision-`q` parent cell of a centre cell. -/
def parentOf (a z : BitString) : BitString := gridCode z (param a 2)

theorem parentOf_computable : Computable₂ parentOf :=
  (gridCode_computable Computable.snd ((param_computable 2).comp Computable.fst)).to₂

/-- The per-parent cap. -/
def capOf (a : BitString) : ℕ := 2 ^ param a 8

theorem capOf_computable : Computable capOf := comp_pow.comp (param_computable 8)

/-- A nomination is kept when fewer than `2^b` earlier nominations share its
parent. -/
def KeptRel (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ) (e₀ : Q2)
    (a z : BitString) : Prop :=
  ∃ t, nomEnum A Φ hΦ K₀ B e₀ a t = some z ∧
    (enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ a) t).countP
      (fun y => decide (parentOf a y = parentOf a z)) < capOf a

theorem uniformlyREIn_KeptRel (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ)
    (K₀ B : ℕ) (e₀ : Q2) : UniformlyREIn A (KeptRel A Φ hΦ K₀ B e₀) := by
  have hN : ComputableIn {charOracle A}
      (fun z : BitString × ℕ => nomEnum A Φ hΦ K₀ B e₀ z.1 z.2) :=
    enumSection_computableIn A _ _
  have hkey : Computable (fun y : (BitString × BitString) × ℕ => y.1.1) :=
    Computable.fst.comp Computable.fst
  have hz : Computable (fun y : (BitString × BitString) × ℕ => y.1.2) :=
    Computable.snd.comp Computable.fst
  have hks : Computable (fun y : (BitString × BitString) × ℕ => (y.1.1, y.2)) :=
    hkey.pair Computable.snd
  have hstage : ComputableIn {charOracle A}
      (fun y : (BitString × BitString) × ℕ => nomEnum A Φ hΦ K₀ B e₀ y.1.1 y.2) :=
    ComputableIn.comp (f := fun z : BitString × ℕ => nomEnum A Φ hΦ K₀ B e₀ z.1 z.2)
      (g := fun y : (BitString × BitString) × ℕ => (y.1.1, y.2)) hN hks.computableIn
  have heq1 : ComputableIn {charOracle A} (fun y : (BitString × BitString) × ℕ =>
      decide (nomEnum A Φ hΦ K₀ B e₀ y.1.1 y.2 = some y.1.2)) :=
    ComputableIn.comp
      (f := fun p : Option BitString × Option BitString => decide (p.1 = p.2))
      (g := fun y : (BitString × BitString) × ℕ =>
        (nomEnum A Φ hΦ K₀ B e₀ y.1.1 y.2, some y.1.2))
      ((Primrec.eq : PrimrecRel (@Eq (Option BitString))).decide.to_comp.computableIn)
      (hstage.pair (Computable.option_some.comp hz).computableIn)
  have htest : Computable₂ (fun (y : BitString × BitString) (w : BitString) =>
      decide (parentOf y.1 w = parentOf y.1 y.2)) :=
    (computable_decide_eq (parentOf_computable.comp (Computable.fst.comp Computable.fst)
      Computable.snd) (parentOf_computable.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst))).to₂
  have hcount := computable_list_countP _ htest
  have hpre : ComputableIn {charOracle A} (fun y : (BitString × BitString) × ℕ =>
      enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ y.1.1) y.2) :=
    ComputableIn.comp
      (f := fun z : BitString × ℕ => enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ z.1) z.2)
      (g := fun y : (BitString × BitString) × ℕ => (y.1.1, y.2))
      (enumerationPrefix_computableIn A (nomEnum A Φ hΦ K₀ B e₀) hN) hks.computableIn
  have hcount' : ComputableIn {charOracle A} (fun y : (BitString × BitString) × ℕ =>
      (enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ y.1.1) y.2).countP
        (fun w => decide (parentOf y.1.1 w = parentOf y.1.1 y.1.2))) :=
    ComputableIn.comp
      (f := fun z : (BitString × BitString) × List BitString =>
        z.2.countP (fun w => decide (parentOf z.1.1 w = parentOf z.1.1 z.1.2)))
      (g := fun y : (BitString × BitString) × ℕ =>
        (y.1, enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ y.1.1) y.2))
      hcount.computableIn (ComputableIn.fst.pair hpre)
  have hlt : Computable (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp
  have hcmp : ComputableIn {charOracle A} (fun y : (BitString × BitString) × ℕ =>
      decide ((enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ y.1.1) y.2).countP
        (fun w => decide (parentOf y.1.1 w = parentOf y.1.1 y.1.2)) < capOf y.1.1)) :=
    ComputableIn.comp (f := fun p : ℕ × ℕ => decide (p.1 < p.2))
      (g := fun y : (BitString × BitString) × ℕ =>
        ((enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ y.1.1) y.2).countP
          (fun w => decide (parentOf y.1.1 w = parentOf y.1.1 y.1.2)), capOf y.1.1))
      hlt.computableIn (hcount'.pair (capOf_computable.comp hkey).computableIn)
  have hE1 := isREIn_of_computableIn_decide A (fun y : (BitString × BitString) × ℕ =>
    nomEnum A Φ hΦ K₀ B e₀ y.1.1 y.2 = some y.1.2) heq1
  have hE2 := isREIn_of_computableIn_decide A (fun y : (BitString × BitString) × ℕ =>
    (enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ y.1.1) y.2).countP
        (fun w => decide (parentOf y.1.1 w = parentOf y.1.1 y.1.2)) < capOf y.1.1) hcmp
  exact (hE1.and hE2).exists
end

end Kolmogorov.PointToSet.Cholak
