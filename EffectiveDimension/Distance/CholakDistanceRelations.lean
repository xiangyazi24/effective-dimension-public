/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceRationalObjects

/-!
# Enumerable relations of the distance argument

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3, repaired form. Targets
lie in a fixed box and are admitted at a candidate centre by a short program
evaluated on a distance stencil condition. The admitted targets of a centre
are sorted into slope bins `⌊2^q (g − v)_{i'} / (g − v)_i⌋`. A bin is crowded
when it enumerates at least `2^Q` targets, and a candidate centre is
nominated when it enumerates at least `2^T` crowded bins. Nominations are
capped per precision-`q` parent by `GKept`. The same relations relative to a
joined oracle, with the true centre supplied by the oracle, are the true
versions used to show that the true centre is nominated.

Parameter layout of the record `a`: `0 r`, `1 s`, `2 q`, `3 kX`, `4 kS`,
`5 m`, `6 Q`, `7 kE`, `8 b`, `9 T`.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Large enumeration prefixes -/

/-- An enumeration section has at least `2^t` enumerated elements. -/
theorem isREIn_large {κ : Type*} [Primcodable κ] (A : Set ℕ)
    (E : BitString → ℕ → Option BitString)
    (hE : ComputableIn {charOracle A} (fun z : BitString × ℕ => E z.1 z.2))
    {t : κ → ℕ} {k : κ → BitString} (ht : Computable t) (hk : Computable k) :
    IsREIn A (fun x => ∃ n, 2 ^ t x ≤ (enumerationPrefix (E (k x)) n).length) := by
  have hpre := enumerationPrefix_computableIn A E hE
  have hargs : Computable (fun y : κ × ℕ => (k y.1, y.2)) :=
    (hk.comp Computable.fst).pair Computable.snd
  have hlen : ComputableIn {charOracle A} (fun y : κ × ℕ =>
      (enumerationPrefix (E (k y.1)) y.2).length) :=
    Computable.list_length.computableIn.comp (hpre.comp hargs.computableIn)
  have hpow : Computable (fun y : κ × ℕ => 2 ^ t y.1) := comp_pow.comp (ht.comp Computable.fst)
  have hle : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
    (PrimrecPred.decide Primrec.nat_le).to_comp
  have htest : ComputableIn {charOracle A} (fun y : κ × ℕ =>
      decide (2 ^ t y.1 ≤ (enumerationPrefix (E (k y.1)) y.2).length)) :=
    (hle.computableIn.comp (hpow.computableIn.pair hlen)).of_eq (fun _ => rfl)
  exact (isREIn_of_computableIn_decide A _ htest).exists

section Relations

variable (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ) (i : Fin 2)
  (a₀ : Q2) (wA : ℚ) (b₀ : Q2) (wB : ℚ)

/-! ## Targets -/

/-- Targets of the `kX/kS`-capped family lying in the target box. -/
def XRelD (a z : BitString) : Prop := XRel A a z ∧ BoxOK a₀ wA (vdec z)

theorem isREIn_XRelD_comp {κ : Type*} [Primcodable κ] {a z : κ → BitString}
    (ha : Computable a) (hz : Computable z) : IsREIn A (fun k => XRelD A a₀ wA (a k) (z k)) :=
  (isREIn_XRel_comp A ha hz).and
    (isREIn_eq A (boxTest_computable a₀ wA (vdec_computable.comp hz)) (Computable.const true))

theorem XRelD_finite (a : BitString) : {z | XRelD A a₀ wA a z}.Finite :=
  (XRel_finite A a).subset (fun _ hz => hz.1)

/-! ## Rows of candidate strings -/

/-- The targets admitted at the centre of the candidate string coded in the
second half of the key. -/
def RowRelD (k z : BitString) : Prop :=
  XRelD A a₀ wA (decodeFirst k) z ∧
    AdmitsD (stringOp Φ (wdec (decodeSecond k))) (param (decodeFirst k) 0)
      (param (decodeFirst k) 1) (param (decodeFirst k) 5) K₀ B
      (centreOf (param (decodeFirst k) 0) (wdec (decodeSecond k))) (vdec z)

theorem RowRelD_rowKey (a : BitString) (w : List ℕ) (z : BitString) :
    RowRelD A Φ K₀ B a₀ wA (rowKey a w) z ↔
      XRelD A a₀ wA a z ∧ AdmitsD (stringOp Φ w) (param a 0) (param a 1) (param a 5) K₀ B
        (centreOf (param a 0) w) (vdec z) := by
  simp [RowRelD, rowKey, decodeFirst_pairCode, decodeSecond_pairCode, wdec_wcode]

include hΦ in
theorem uniformlyREIn_RowRelD : UniformlyREIn A (RowRelD A Φ K₀ B a₀ wA) := by
  unfold UniformlyREIn RowRelD
  have hk : Computable (fun p : BitString × BitString => decodeFirst p.1) :=
    decodeFirst_computable.comp Computable.fst
  have hw : Computable (fun p : BitString × BitString => wdec (decodeSecond p.1)) :=
    wdec_computable.comp (decodeSecond_computable.comp Computable.fst)
  have hp (j : ℕ) : Computable (fun p : BitString × BitString => param (decodeFirst p.1) j) :=
    (param_computable j).comp hk
  refine (isREIn_XRelD_comp A a₀ wA hk Computable.snd).and ?_
  have hS := stringOp_partrec Φ hΦ
  have hmap : Computable (fun y : (BitString × BitString) × (BitString × BitString) =>
      (wdec (decodeSecond y.1.1), y.2)) :=
    (hw.comp Computable.fst).pair Computable.snd
  have hΨ : PartrecIn {charOracle A}
      (fun y : (BitString × BitString) × (BitString × BitString) =>
        stringOp Φ (wdec (decodeSecond y.1.1)) y.2.1 y.2.2) :=
    Partrec.recursiveIn (hS.comp hmap)
  exact isREIn_admitsD A _ hΨ (hp 0) (hp 1) (hp 5)
    (centreOf_computable (hp 0) hw) (vdec_computable.comp Computable.snd) K₀ B

/-! ## Slope bins of candidate strings -/

/-- The key of the bin with label code `c` of the row `k`. -/
def binKey (k c : BitString) : BitString := pairCode k c

/-- The admitted targets of the row `decodeFirst k` whose slope label is the
integer coded by `decodeSecond k`. -/
def BinRel (k z : BitString) : Prop :=
  RowRelD A Φ K₀ B a₀ wA (decodeFirst k) z ∧
    slopeLabel i (param (decodeFirst (decodeFirst k)) 2)
      (centreOf (param (decodeFirst (decodeFirst k)) 0) (wdec (decodeSecond (decodeFirst k))))
      (vdec z) = zdecode (decodeSecond k)

theorem BinRel_binKey (a : BitString) (w : List ℕ) (j : ℤ) (z : BitString) :
    BinRel A Φ K₀ B i a₀ wA (binKey (rowKey a w) (zcode j)) z ↔
      RowRelD A Φ K₀ B a₀ wA (rowKey a w) z ∧
        slopeLabel i (param a 2) (centreOf (param a 0) w) (vdec z) = j := by
  simp [BinRel, binKey, rowKey, decodeFirst_pairCode, decodeSecond_pairCode, wdec_wcode,
    zdecode_zcode]

include hΦ in
theorem uniformlyREIn_BinRel : UniformlyREIn A (BinRel A Φ K₀ B i a₀ wA) := by
  unfold UniformlyREIn BinRel
  have hk : Computable (fun p : BitString × BitString => decodeFirst p.1) :=
    decodeFirst_computable.comp Computable.fst
  have hrow : IsREIn A (fun p : BitString × BitString =>
      RowRelD A Φ K₀ B a₀ wA (decodeFirst p.1) p.2) :=
    IsREIn.comp (F := fun z : BitString × BitString => RowRelD A Φ K₀ B a₀ wA z.1 z.2)
      (f := fun p : BitString × BitString => (decodeFirst p.1, p.2))
      (uniformlyREIn_RowRelD A Φ hΦ K₀ B a₀ wA) (hk.pair Computable.snd).computableIn
  have ha : Computable (fun p : BitString × BitString => decodeFirst (decodeFirst p.1)) :=
    decodeFirst_computable.comp hk
  have hw : Computable (fun p : BitString × BitString => wdec (decodeSecond (decodeFirst p.1))) :=
    wdec_computable.comp (decodeSecond_computable.comp hk)
  have hlab := slopeLabel_computable i ((param_computable 2).comp ha)
    (centreOf_computable ((param_computable 0).comp ha) hw)
    (vdec_computable.comp Computable.snd)
  exact hrow.and (isREIn_eq A hlab
    (zdecode_computable.comp (decodeSecond_computable.comp Computable.fst)))

/-- The duplicate-free enumeration of the bins. -/
def binEnum : BitString → ℕ → Option BitString :=
  enumSection A (BinRel A Φ K₀ B i a₀ wA) (uniformlyREIn_BinRel A Φ hΦ K₀ B i a₀ wA)

/-- A bin enumerates at least `2^Q` targets. -/
def Crowded (k : BitString) : Prop :=
  ∃ n, 2 ^ param (decodeFirst (decodeFirst k)) 6 ≤
    (enumerationPrefix (binEnum A Φ hΦ K₀ B i a₀ wA k) n).length

/-- The canonical label codes of the crowded bins of the row `k`. -/
def CrowdRel (k c : BitString) : Prop :=
  zcode (zdecode c) = c ∧ Crowded A Φ hΦ K₀ B i a₀ wA (binKey k c)

theorem uniformlyREIn_CrowdRel : UniformlyREIn A (CrowdRel A Φ hΦ K₀ B i a₀ wA) := by
  unfold UniformlyREIn CrowdRel Crowded
  have hc : Computable (fun p : BitString × BitString => p.2) := Computable.snd
  have hkey : Computable (fun p : BitString × BitString => binKey p.1 p.2) :=
    pairCode_computable.comp (Computable.fst.pair Computable.snd)
  refine (isREIn_eq A (computable_zcode.comp (zdecode_computable.comp hc)) hc).and ?_
  have ht : Computable (fun p : BitString × BitString =>
      param (decodeFirst (decodeFirst (binKey p.1 p.2))) 6) :=
    (param_computable 6).comp (decodeFirst_computable.comp (decodeFirst_computable.comp hkey))
  exact isREIn_large A (binEnum A Φ hΦ K₀ B i a₀ wA) (enumSection_computableIn A _ _) ht hkey

/-- The duplicate-free enumeration of the crowded labels of a row. -/
def crowdEnum : BitString → ℕ → Option BitString :=
  enumSection A (CrowdRel A Φ hΦ K₀ B i a₀ wA) (uniformlyREIn_CrowdRel A Φ hΦ K₀ B i a₀ wA)

/-- A row enumerates at least `2^T` crowded labels. -/
def CrowdedRow (k : BitString) : Prop :=
  ∃ n, 2 ^ param (decodeFirst k) 9 ≤ (enumerationPrefix (crowdEnum A Φ hΦ K₀ B i a₀ wA k) n).length

theorem isREIn_crowdedRow {κ : Type*} [Primcodable κ] {k : κ → BitString} (hk : Computable k) :
    IsREIn A (fun x => CrowdedRow A Φ hΦ K₀ B i a₀ wA (k x)) :=
  isREIn_large A (crowdEnum A Φ hΦ K₀ B i a₀ wA) (enumSection_computableIn A _ _)
    ((param_computable 9).comp (decodeFirst_computable.comp hk)) hk

/-! ## Nominated and kept centres -/

/-- Nominated centre cells: grid cells in the centre box, of bounded
complexity, carrying a candidate string whose row has many crowded bins. -/
def NomRelD (a z : BitString) : Prop :=
  gridCode z (param a 0) = z ∧ BoxOK b₀ wB (vdec z) ∧ oracleComplexity A z ≤ param a 7 ∧
    ∃ w : List ℕ, vcode (centreOf (param a 0) w) = z ∧
      CrowdedRow A Φ hΦ K₀ B i a₀ wA (rowKey a w)

theorem uniformlyREIn_NomRelD : UniformlyREIn A (NomRelD A Φ hΦ K₀ B i a₀ wA b₀ wB) := by
  have ha : Computable (fun p : BitString × BitString => p.1) := Computable.fst
  have hz : Computable (fun p : BitString × BitString => p.2) := Computable.snd
  have hp (j : ℕ) : Computable (fun p : BitString × BitString => param p.1 j) :=
    (param_computable j).comp ha
  have h1 := isREIn_eq A (gridCode_computable hz (hp 0)) hz
  have h2 : IsREIn A (fun p : BitString × BitString => BoxOK b₀ wB (vdec p.2)) :=
    isREIn_eq A (boxTest_computable b₀ wB (vdec_computable.comp hz)) (Computable.const true)
  have h3 := isREIn_complexity_le A hz (hp 7)
  have hq : Computable (fun y : (BitString × BitString) × List ℕ => y.1.1) :=
    Computable.fst.comp Computable.fst
  have hw : Computable (fun y : (BitString × BitString) × List ℕ => y.2) := Computable.snd
  have h4a := isREIn_eq A (vcode_computable.comp
    (centreOf_computable ((param_computable 0).comp hq) hw)) (Computable.snd.comp Computable.fst)
  have h4b := isREIn_crowdedRow A Φ hΦ K₀ B i a₀ wA (rowKey_computable.comp hq hw)
  have h4 := (h4a.and h4b).exists
  exact h1.and (h2.and (h3.and h4))

/-- Kept nominations: at most `2^b` per precision-`q` parent. -/
def KeptD (a z : BitString) : Prop :=
  GKept A (NomRelD A Φ hΦ K₀ B i a₀ wA b₀ wB) (uniformlyREIn_NomRelD A Φ hΦ K₀ B i a₀ wA b₀ wB)
    a z

theorem KeptD_finite (a : BitString) : {z | KeptD A Φ hΦ K₀ B i a₀ wA b₀ wB a z}.Finite :=
  (oracleSublevel_finite A [] (param a 7)).subset (fun _ hz => by
    have h := GKept.nom A _ _ hz
    exact h.2.2.1)

end Relations

/-! ## The true relations -/

section TrueRelations

variable (A O : Set ℕ) (hAO : TuringReducible (charOracle A) (charOracle O)) (vO : ℕ → Q2)
  (hvO : ComputableIn {charOracle O} vO) (K₀ B : ℕ) (i : Fin 2) (a₀ : Q2) (wA : ℚ)

/-- The targets admitted by the optimal machine relative to `O`, at the
centre `vO r` supplied by `O`. -/
def TrueRowRelD (a z : BitString) : Prop :=
  XRelD A a₀ wA a z ∧
    AdmitsD (fun π c => optimalOraclePrefix O (π, c)) (param a 0) (param a 1) (param a 5)
      K₀ B (vO (param a 0)) (vdec z)

include hAO hvO in
theorem isREIn_TrueRowRelD_comp {κ : Type*} [Primcodable κ] {a z : κ → BitString}
    (ha : Computable a) (hz : Computable z) :
    IsREIn O (fun x => TrueRowRelD A O vO K₀ B a₀ wA (a x) (z x)) := by
  have hX : IsREIn O (fun x => XRelD A a₀ wA (a x) (z x)) :=
    (isREIn_XRelD_comp A a₀ wA ha hz).mono_oracle hAO
  have hU : PartrecIn {charOracle O} (optimalOraclePrefix O) :=
    (isDecompressorIn_iff_partrecIn _ _).mp (exists_optimalOraclePrefix_spec O).1
  have hΨ : PartrecIn {charOracle O}
      (fun y : (κ × Q2) × (BitString × BitString) => optimalOraclePrefix O y.2) :=
    hU.comp ComputableIn.snd
  have hp (j : ℕ) : Computable (fun k : κ × Q2 => param (a k.1) j) :=
    (param_computable j).comp (ha.comp Computable.fst)
  have hadm := isREIn_admitsD O _ hΨ (hp 0) (hp 1) (hp 5) Computable.snd
    (vdec_computable.comp (hz.comp Computable.fst)) K₀ B
  have hr : ComputableIn {charOracle O} (fun x => param (a x) 0) :=
    ((param_computable 0).comp ha).computableIn
  have hmap : ComputableIn {charOracle O} (fun x => (x, vO (param (a x) 0))) :=
    ComputableIn.id.pair (hvO.comp hr)
  have h3 := IsREIn.comp hadm hmap
  exact hX.and (isREIn_of_iff h3 (fun _ => Iff.rfl))

theorem TrueRowRelD_finite (a : BitString) : {z | TrueRowRelD A O vO K₀ B a₀ wA a z}.Finite :=
  (XRelD_finite A a₀ wA a).subset (fun _ hz => hz.1)

/-- The true bins, keyed by `pairCode a c`. -/
def TrueBinRel (k z : BitString) : Prop :=
  TrueRowRelD A O vO K₀ B a₀ wA (decodeFirst k) z ∧
    slopeLabel i (param (decodeFirst k) 2) (vO (param (decodeFirst k) 0)) (vdec z) =
      zdecode (decodeSecond k)

theorem TrueBinRel_pairCode (a : BitString) (j : ℤ) (z : BitString) :
    TrueBinRel A O vO K₀ B i a₀ wA (pairCode a (zcode j)) z ↔
      TrueRowRelD A O vO K₀ B a₀ wA a z ∧
        slopeLabel i (param a 2) (vO (param a 0)) (vdec z) = j := by
  simp [TrueBinRel, decodeFirst_pairCode, decodeSecond_pairCode, zdecode_zcode]

include hAO hvO in
theorem uniformlyREIn_TrueBinRel : UniformlyREIn O (TrueBinRel A O vO K₀ B i a₀ wA) := by
  unfold UniformlyREIn TrueBinRel
  have hk : Computable (fun p : BitString × BitString => decodeFirst p.1) :=
    decodeFirst_computable.comp Computable.fst
  have hrow := isREIn_TrueRowRelD_comp A O hAO vO hvO K₀ B a₀ wA hk Computable.snd
  have hr : ComputableIn {charOracle O} (fun p : BitString × BitString => param (decodeFirst p.1) 0) :=
    ((param_computable 0).comp hk).computableIn
  have hlab : ComputableIn {charOracle O} (fun p : BitString × BitString =>
      slopeLabel i (param (decodeFirst p.1) 2) (vO (param (decodeFirst p.1) 0)) (vdec p.2)) := by
    have hf : Computable (fun y : (ℕ × Q2) × Q2 => slopeLabel i y.1.1 y.1.2 y.2) :=
      slopeLabel_computable i (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst) Computable.snd
    exact ComputableIn.comp (f := fun y : (ℕ × Q2) × Q2 => slopeLabel i y.1.1 y.1.2 y.2)
      (g := fun p : BitString × BitString =>
        ((param (decodeFirst p.1) 2, vO (param (decodeFirst p.1) 0)), vdec p.2))
      hf.computableIn ((((param_computable 2).comp hk).computableIn.pair (hvO.comp hr)).pair
        (vdec_computable.comp Computable.snd).computableIn)
  have hzd : ComputableIn {charOracle O} (fun p : BitString × BitString =>
      zdecode (decodeSecond p.1)) :=
    (zdecode_computable.comp (decodeSecond_computable.comp Computable.fst)).computableIn
  have heq : ComputableIn {charOracle O} (fun p : BitString × BitString =>
      decide (slopeLabel i (param (decodeFirst p.1) 2) (vO (param (decodeFirst p.1) 0)) (vdec p.2) =
        zdecode (decodeSecond p.1))) :=
    ComputableIn.comp (f := fun p : ℤ × ℤ => decide (p.1 = p.2))
      ((Primrec.eq : PrimrecRel (@Eq ℤ)).decide.to_comp.computableIn) (hlab.pair hzd)
  exact hrow.and (isREIn_of_computableIn_decide O _ heq)

/-- The duplicate-free enumeration of the true bins. -/
def trueBinEnum : BitString → ℕ → Option BitString :=
  enumSection O (TrueBinRel A O vO K₀ B i a₀ wA) (uniformlyREIn_TrueBinRel A O hAO vO hvO K₀ B i a₀ wA)

/-- A true bin enumerates at least `2^Q` targets. -/
def TrueCrowded (k : BitString) : Prop :=
  ∃ n, 2 ^ param (decodeFirst k) 6 ≤
    (enumerationPrefix (trueBinEnum A O hAO vO hvO K₀ B i a₀ wA k) n).length

/-- The canonical label codes of the crowded true bins. -/
def TrueCrowdRel (a c : BitString) : Prop :=
  zcode (zdecode c) = c ∧ TrueCrowded A O hAO vO hvO K₀ B i a₀ wA (pairCode a c)

theorem uniformlyREIn_TrueCrowdRel : UniformlyREIn O (TrueCrowdRel A O hAO vO hvO K₀ B i a₀ wA) := by
  unfold UniformlyREIn TrueCrowdRel TrueCrowded
  have hc : Computable (fun p : BitString × BitString => p.2) := Computable.snd
  have hkey : Computable (fun p : BitString × BitString => pairCode p.1 p.2) :=
    pairCode_computable.comp (Computable.fst.pair Computable.snd)
  refine (isREIn_eq O (computable_zcode.comp (zdecode_computable.comp hc)) hc).and ?_
  have ht : Computable (fun p : BitString × BitString => param (decodeFirst (pairCode p.1 p.2)) 6) :=
    (param_computable 6).comp (decodeFirst_computable.comp hkey)
  exact isREIn_large O (trueBinEnum A O hAO vO hvO K₀ B i a₀ wA) (enumSection_computableIn O _ _)
    ht hkey

/-- The duplicate-free enumeration of the crowded true labels. -/
def trueCrowdEnum : BitString → ℕ → Option BitString :=
  enumSection O (TrueCrowdRel A O hAO vO hvO K₀ B i a₀ wA)
    (uniformlyREIn_TrueCrowdRel A O hAO vO hvO K₀ B i a₀ wA)

end TrueRelations

end

end Kolmogorov.PointToSet.Cholak
