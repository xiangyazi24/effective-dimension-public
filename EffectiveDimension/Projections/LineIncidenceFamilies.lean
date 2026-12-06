/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicTubeWitness
import EffectiveDimension.Projections.DyadicConditionalWindowProfile
import EffectiveDimension.Projections.CsornyeiStullEndpoints

/-!
# The tube and point families of the Csörnyei–Stull incidence argument

Csörnyei–Stull, Theorem 3.5 (proof, pp. 8–9) and Theorem 3.7, work with

* the family `𝒯` of normalized tube cells of complexity at most `K(ℓ)`,
  and its subfamily of tubes meeting the point cell of `x`;
* the family `𝒫` of point cells of complexity at most `K(x)` that carry a
  large nonconcentrated family of tubes from `𝒯`.

Both are oracle enumerable. The tube family is enumerated with the advice
`(K(ℓ), cell of x)`, which has linear length; the point family with a few
natural numbers only. The witness of a point cell is a finite list of
tube words checked by `dyadicTubeWitnessCheck`.

This file also bridges the integer cell codes `Fin 2 → ℤ` of the complexity
engine to the addresses `ℤ × ℤ` used in the statement of the Ren–Wang estimate.
-/

namespace Kolmogorov.PointToSet

open scoped Computability
open Encodable

/-! ## Cell codes and dyadic addresses -/

/-- The `ℤ × ℤ` address of an integer cell code. -/
def cellCodeAddress (Q : DyadicCellCode) : DyadicCellAddress := (Q 0, Q 1)

/-- The integer cell code of a `ℤ × ℤ` address. -/
def addressCellCode (Q : DyadicCellAddress) : DyadicCellCode := ![Q.1, Q.2]

theorem cellCodeAddress_addressCellCode (Q : DyadicCellAddress) :
    cellCodeAddress (addressCellCode Q) = Q := rfl

theorem addressCellCode_cellCodeAddress (Q : DyadicCellCode) :
    addressCellCode (cellCodeAddress Q) = Q := by
  funext i
  fin_cases i <;> rfl

theorem cellCodeAddress_injective : Function.Injective cellCodeAddress := by
  intro P Q h
  rw [← addressCellCode_cellCodeAddress P, ← addressCellCode_cellCodeAddress Q, h]

theorem cellCodeAddress_eq_iff (P : DyadicCellCode) (Q : DyadicCellAddress) :
    cellCodeAddress P = Q ↔ P = addressCellCode Q := by
  constructor
  · rintro rfl
    exact (addressCellCode_cellCodeAddress P).symm
  · rintro rfl
    rfl

/-- The point label is the address of the coordinate code. -/
theorem label_eq_cellCodeAddress (n : ℕ) (z : PlanePoint) :
    FrostmanDyadic.label n z = cellCodeAddress (FrostmanDyadic.coord n z) := rfl

theorem parent_iterate (k : ℕ) (a : DyadicCellAddress) :
    (FrostmanDyadic.parent^[k]) a = (a.1 / 2^k, a.2 / 2^k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [FrostmanDyadic.parent, pow_succ']
    rw [Int.ediv_ediv_of_nonneg (by norm_num), Int.ediv_ediv_of_nonneg (by norm_num)]

/-- Parent iteration on addresses is integer division on codes. -/
theorem dyadicAncestor_cellCodeAddress (m n : ℕ) (Q : DyadicCellCode) :
    dyadicAncestor m n (cellCodeAddress Q) =
      cellCodeAddress (dyadicAncestorAddress m n Q) := by
  unfold dyadicAncestor
  rw [parent_iterate]
  rfl

/-- The scale-`m` side to the power `s` is `2^{-s m}`. -/
theorem side_rpow (m : ℕ) (s : ℝ) :
    (FrostmanDyadic.side m) ^ s = (2:ℝ)^(-s*(m:ℝ)) := by
  have h : FrostmanDyadic.side m = (2:ℝ)^(-(m:ℝ)) := by
    rw [FrostmanDyadic.side, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [h, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- Descendants of an address family are descendants of the code family. -/
theorem card_dyadicDescendants_image (m n : ℕ) (W : Finset DyadicCellCode)
    (Q : DyadicCellAddress) :
    (dyadicDescendants m n (W.image cellCodeAddress) Q).card =
      dyadicDescendantCount (dyadicAddressFamily n W) m (addressCellCode Q) := by
  classical
  unfold dyadicDescendants dyadicDescendantCount
  rw [Finset.filter_image, Finset.card_image_of_injective _ cellCodeAddress_injective]
  congr 1
  apply Finset.filter_congr
  intro R _
  rw [dyadicAncestor_cellCodeAddress, cellCodeAddress_eq_iff]
  rfl

/-- Normalized caps on a code family give Definition 3.1 for its addresses. -/
theorem isDyadicNonconcentrated_image {n : ℕ} {s C : ℝ} {W : Finset DyadicCellCode}
    (hW : W.Nonempty) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hcap : ∀ m ≤ n, ∀ Q, (dyadicDescendantCount (dyadicAddressFamily n W) m Q:ℝ) ≤
      C*(2:ℝ)^(-s*(m:ℝ))*(W.card:ℝ)) :
    IsDyadicNonconcentrated n s C (W.image cellCodeAddress) := by
  refine ⟨hW.image _, hs, hC, ?_⟩
  intro m hm Q
  rw [card_dyadicDescendants_image, Finset.card_image_of_injective _ cellCodeAddress_injective,
    side_rpow]
  exact hcap m hm _

/-- A rational certificate gives the real normalized caps. -/
theorem descendantCount_le_of_rational {n : ℕ} {F : DyadicFamilyIndex DyadicCellCode n}
    {a b : ℕ} {C : ℚ} (h : IsDyadicNonconcentratedRational F a b C) (m : ℕ) (hm : m ≤ n)
    (Q : DyadicCellCode) :
    (dyadicDescendantCount F m Q:ℝ) ≤
      (C:ℝ)*(2:ℝ)^(-((a:ℝ)/(b:ℝ))*(m:ℝ))*(F.cells.card:ℝ) := by
  obtain ⟨_, hb, hC, hrow⟩ := (dyadicNonconcentratedRational_iff_all_cells F a b C).mp h
  have hq := hrow m hm Q
  have hr : ((dyadicDescendantCount F m Q:ℝ))^b * (2:ℝ)^(a*m) ≤
      ((C:ℝ)*(F.cells.card:ℝ))^b := by
    rw [mul_pow]
    exact_mod_cast hq
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have h2 : (0:ℝ) < (2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)) := by positivity
  have hpow : ((2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)))^b = (2:ℝ)^(a*m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hD : (0:ℝ) ≤ dyadicDescendantCount F m Q := Nat.cast_nonneg _
  have hCR : (0:ℝ) ≤ (C:ℝ)*(F.cells.card:ℝ) := by
    have : (0:ℝ) ≤ (C:ℝ) := by exact_mod_cast hC
    positivity
  have hle : (dyadicDescendantCount F m Q:ℝ) * (2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)) ≤
      (C:ℝ)*(F.cells.card:ℝ) := by
    rw [← hpow, ← mul_pow] at hr
    exact (pow_le_pow_iff_left₀ (by positivity) hCR hb.ne').mp hr
  rw [neg_mul, Real.rpow_neg (by norm_num)]
  rw [show (C:ℝ) * ((2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)))⁻¹ * (F.cells.card:ℝ) =
    ((C:ℝ)*(F.cells.card:ℝ)) / (2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)) by field_simp]
  exact (le_div_iff₀ h2).mpr hle

/-! ## Words of normalized cells -/

theorem normalized_toNat_cast {n : ℕ} (Q : DyadicCellCode) (hQ : ∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n)
    (i : Fin 2) : ((Q i).toNat : ℤ) = Q i :=
  Int.toNat_of_nonneg (hQ i).1

/-- The natural coordinates decoded from a cell word. -/
theorem tubeWitnessCoordinates_cellWord (n : ℕ) (Q : DyadicCellCode) :
    tubeWitnessCoordinates (dyadicCellWord n Q) = ((Q 0).toNat, (Q 1).toNat) := by
  have hd (k : ℕ) : decodeBits (natBits k) = k := decodeBits_natBits k
  simp only [tubeWitnessCoordinates, dyadicCellWord, decodeFirst_pairCode,
    decodeSecond_pairCode, hd]

/-- The integer casts of the natural coordinates of a normalized cell are its address. -/
theorem natCoords_address {n : ℕ} (Q : DyadicCellCode) (hQ : ∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) :
    ((((Q 0).toNat : ℕ) : ℤ), (((Q 1).toNat : ℕ) : ℤ)) = cellCodeAddress Q := by
  rw [normalized_toNat_cast Q hQ 0, normalized_toNat_cast Q hQ 1]
  rfl

/-- The code of the natural coordinates of a normalized cell is the cell. -/
theorem natDNCAddressCode_natCoords {n : ℕ} (Q : DyadicCellCode) (hQ : ∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) :
    natDNCAddressCode ((Q 0).toNat, (Q 1).toNat) = Q := by
  funext i
  fin_cases i
  · exact normalized_toNat_cast Q hQ 0
  · exact normalized_toNat_cast Q hQ 1

/-- Members of a complexity fibre are normalized. -/
theorem normalized_of_mem_fiber {A : Set ℕ} {a n : ℕ} {w : BitString} {Q : DyadicCellCode}
    (hQ : Q ∈ dyadicCellComplexityFiber A a n w) : ∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n :=
  ((mem_dyadicCellComplexityFiber A a n w Q).mp hQ).1

/-! ## The budget of the low-complexity tube family -/

/-- The packed budget whose section is the unconditional fibre at level `a`. -/
def lineFibreBudget (a n : ℕ) : BitString :=
  pairCode (pairCode (natBits a) []) (natBits n)

theorem lineFibreBudget_iff (A : Set ℕ) (a n : ℕ) (z : BitString) :
    dyadicCellComplexityRelationPacked A (lineFibreBudget a n) z ↔
      z ∈ (dyadicCellComplexityFiber A a n []).image (dyadicCellWord n) :=
  enumeratesDyadicCellComplexityFiber A a n [] z

/-! ## The tubes through a point cell -/

/-- The scale field of a section key. -/
def lineKeyScale (key : BitString) : ℕ := decodeBits (decodeSecond key)

/-- The fibre budget named by a tube key `((a, cell of x), n)`. -/
def lineTubeBudgetOf (key : BitString) : BitString :=
  pairCode (pairCode (decodeFirst (decodeFirst key)) []) (decodeSecond key)

/-- The header of the single-word incidence test of a tube key. -/
def lineTubeHeader (key : BitString) : TubeWitnessParams :=
  ((lineKeyScale key, 0, 0, 0, 0), 0, tubeWitnessCoordinates (decodeSecond (decodeFirst key)))

private theorem computable_lineKeyScale : Computable lineKeyScale :=
  decodeBits_computable.comp decodeSecond_computable

private theorem computable_lineTubeBudgetOf : Computable lineTubeBudgetOf := by
  have h1 : Computable (fun key : BitString => decodeFirst (decodeFirst key)) :=
    decodeFirst_computable.comp decodeFirst_computable
  have h2 : Computable (fun key : BitString => pairCode (decodeFirst (decodeFirst key)) []) :=
    Computable.comp (f := fun z : BitString × BitString => pairCode z.1 z.2)
      (g := fun key => (decodeFirst (decodeFirst key), ([] : BitString))) pairCode_computable
      (h1.pair (Computable.const _))
  have h3 := Computable.comp (f := fun z : BitString × BitString => pairCode z.1 z.2)
      (g := fun key => (pairCode (decodeFirst (decodeFirst key)) [], decodeSecond key))
      pairCode_computable (h2.pair decodeSecond_computable)
  exact h3

private theorem computable_lineTubeHeader : Computable lineTubeHeader := by
  have hs : Computable (fun key : BitString => (lineKeyScale key, 0, 0, 0, 0)) :=
    computable_lineKeyScale.pair (Computable.const _)
  have hp : Computable (fun key : BitString =>
      tubeWitnessCoordinates (decodeSecond (decodeFirst key))) :=
    computable_tubeWitnessCoordinates.comp (decodeSecond_computable.comp decodeFirst_computable)
  have h := hs.pair ((Computable.const 0).pair hp)
  exact h

/-- Tube words of the fibre named by the key that meet the key's point cell. -/
def lineTubeRelation (A : Set ℕ) (key z : BitString) : Prop :=
  dyadicCellComplexityRelationPacked A (lineTubeBudgetOf key) z ∧
    tubeWitnessWord (lineTubeHeader key) z = true

/-- The tube relation is uniformly oracle enumerable. -/
theorem uniformlyREIn_lineTubeRelation (A : Set ℕ) :
    UniformlyREIn A (lineTubeRelation A) := by
  let Z := BitString × BitString
  have hargs : Computable (fun z : Z => (lineTubeBudgetOf z.1, z.2)) :=
    (computable_lineTubeBudgetOf.comp Computable.fst).pair Computable.snd
  have h1 : IsREIn A (fun z : Z => dyadicCellComplexityRelationPacked A (lineTubeBudgetOf z.1) z.2) :=
    IsREIn.comp (F := fun z : Z => dyadicCellComplexityRelationPacked A z.1 z.2)
      (f := fun z : Z => (lineTubeBudgetOf z.1, z.2))
      (dyadicCellComplexityRelation_uniformlyRE A) hargs.computableIn
  have hc : Computable (fun z : Z => tubeWitnessWord (lineTubeHeader z.1) z.2) :=
    computable_tubeWitnessWord.comp (computable_lineTubeHeader.comp Computable.fst) Computable.snd
  have h2 : IsREIn A (fun z : Z => tubeWitnessWord (lineTubeHeader z.1) z.2 = true) :=
    isREIn_of_computable_decide (hc.of_eq (fun z => by simp))
  change IsREIn A (fun z : Z => lineTubeRelation A z.1 z.2)
  exact h1.and h2

/-- The advice for the tubes through the cell `Qx`: the budget and the cell word. -/
def lineTubeAdvice (a n : ℕ) (Qx : DyadicCellCode) : BitString :=
  pairCode (natBits a) (dyadicCellWord n Qx)

/-- The tubes of complexity at most `a` meeting the cell `Qx`. -/
noncomputable def lineTubeFamily (A : Set ℕ) (a n : ℕ) (Qx : DyadicCellCode) :
    Finset DyadicCellCode := by
  classical
  exact (dyadicCellComplexityFiber A a n []).filter
    (fun L => DyadicTubeMeetsPointCell n (cellCodeAddress Qx) (cellCodeAddress L))

theorem mem_lineTubeFamily (A : Set ℕ) (a n : ℕ) (Qx L : DyadicCellCode) :
    L ∈ lineTubeFamily A a n Qx ↔ L ∈ dyadicCellComplexityFiber A a n [] ∧
      DyadicTubeMeetsPointCell n (cellCodeAddress Qx) (cellCodeAddress L) := by
  classical
  unfold lineTubeFamily
  exact Finset.mem_filter

theorem lineTubeFamily_subset (A : Set ℕ) (a n : ℕ) (Qx : DyadicCellCode) :
    lineTubeFamily A a n Qx ⊆ dyadicCellComplexityFiber A a n [] :=
  fun _ h => ((mem_lineTubeFamily A _ _ _ _).mp h).1

/-- The tubes through a normalized point cell are enumerated with the
advice `(a, cell word)`. -/
theorem enumerates_lineTubeFamily (A : Set ℕ) (a n : ℕ) (Qx : DyadicCellCode)
    (hQx : ∀ i, 0 ≤ Qx i ∧ Qx i < (2:ℤ)^n) :
    EnumeratesDyadicFamily (lineTubeRelation A) n (lineTubeAdvice a n Qx)
      (lineTubeFamily A a n Qx) := by
  intro z
  have hb : lineTubeBudgetOf (pairCode (lineTubeAdvice a n Qx) (natBits n)) =
      lineFibreBudget a n := by
    simp only [lineTubeBudgetOf, lineTubeAdvice, lineFibreBudget, decodeFirst_pairCode,
      decodeSecond_pairCode]
  have hh : lineTubeHeader (pairCode (lineTubeAdvice a n Qx) (natBits n)) =
      ((n,0,0,0,0),0,((Qx 0).toNat,(Qx 1).toNat)) := by
    have hd (k : ℕ) : decodeBits (natBits k) = k := decodeBits_natBits k
    simp only [lineTubeHeader, lineKeyScale, lineTubeAdvice, decodeFirst_pairCode,
      decodeSecond_pairCode, hd, tubeWitnessCoordinates_cellWord]
  unfold lineTubeRelation
  rw [hb, hh, lineFibreBudget_iff, tubeWitnessWord_iff]
  constructor
  · rintro ⟨hz, -, hmeet⟩
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨L, (mem_lineTubeFamily A a n Qx L).mpr ⟨hL, ?_⟩, rfl⟩
    rw [tubeWitnessCoordinates_cellWord] at hmeet
    rw [natCoords_address Qx hQx, natCoords_address L (normalized_of_mem_fiber hL)] at hmeet
    exact hmeet
  · intro hz
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hL, hmeet⟩ := (mem_lineTubeFamily A a n Qx L).mp hL
    have hLn := normalized_of_mem_fiber hL
    refine ⟨Finset.mem_image.mpr ⟨L, hL, rfl⟩,
      (tubeWitnessCanonical_iff n _).mpr ⟨L, rfl, hLn⟩, ?_⟩
    rw [tubeWitnessCoordinates_cellWord, natCoords_address Qx hQx, natCoords_address L hLn]
    exact hmeet

/-! ## The point cells carrying many tubes -/

/-- Parameters of the point family: point budget, tube budget, size
exponent, cap exponent, and numerator and denominator of the tube exponent. -/
abbrev LinePointParams := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Decode the point-family parameters from a section key. -/
def linePointParamsOf (key : BitString) : LinePointParams :=
  (decode (decodeBits (decodeFirst key))).getD default

/-- The advice of the point family: the encoded parameters. -/
def linePointAdvice (p : LinePointParams) : BitString := natBits (encode p)

theorem linePointParamsOf_key (p : LinePointParams) (n : ℕ) :
    linePointParamsOf (pairCode (linePointAdvice p) (natBits n)) = p := by
  have hd (k : ℕ) : decodeBits (natBits k) = k := decodeBits_natBits k
  simp only [linePointParamsOf, linePointAdvice, decodeFirst_pairCode, hd, encodek,
    Option.getD_some]

theorem lineKeyScale_key (w : BitString) (n : ℕ) :
    lineKeyScale (pairCode w (natBits n)) = n := by
  simp only [lineKeyScale, decodeSecond_pairCode]
  exact decodeBits_natBits n

/-- Header of the witness check of a point: scale, tube exponent, cap
`2^e`, the size of the witness and the point's natural coordinates. -/
def linePointHeader (p : LinePointParams) (n M : ℕ) (pt : DNCAddress) : TubeWitnessParams :=
  ((n, p.2.2.2.2.1, p.2.2.2.2.2, 2^p.2.2.2.1, 1), M, pt)

/-- Witness key of a point: header and the tube budget. -/
def linePointWitnessKey (p : LinePointParams) (n M : ℕ) (pt : DNCAddress) : BitString :=
  tubeWitnessKey (linePointHeader p n M pt) (lineFibreBudget p.2.1 n)

/-- At least `2^k` low-complexity tubes meeting the cell, nonconcentrated. -/
def linePointWitness (A : Set ℕ) (p : LinePointParams) (n : ℕ) (pt : DNCAddress) : Prop :=
  ∃ M : ℕ, 2^p.2.2.1 ≤ M ∧ ∃ xs : List BitString,
    dyadicTubeWitnessCheck (linePointWitnessKey p n M pt) xs = true ∧
    ∀ tube ∈ xs, dyadicTubeWitnessBudgetRelation (dyadicCellComplexityRelationPacked A)
      (linePointWitnessKey p n M pt) tube

/-- Point words of complexity at most the point budget that carry a witness. -/
def linePointRelation (A : Set ℕ) (key z : BitString) : Prop :=
  dyadicCellComplexityRelationPacked A
      (lineFibreBudget (linePointParamsOf key).1 (lineKeyScale key)) z ∧
    linePointWitness A (linePointParamsOf key) (lineKeyScale key) (tubeWitnessCoordinates z)

private theorem computable_linePointParamsOf : Computable linePointParamsOf := by
  have hd : Primrec (@decode LinePointParams _) := Primrec.decode
  have hg : Primrec (fun x : Option LinePointParams => x.getD default) :=
    Primrec.option_getD_default
  exact hg.to_comp.comp (hd.to_comp.comp (decodeBits_computable.comp decodeFirst_computable))

attribute [local irreducible] linePointParamsOf

private theorem computable_lineFibreBudget :
    Computable (fun z : ℕ × ℕ => lineFibreBudget z.1 z.2) := by
  have h1 : Computable (fun z : ℕ × ℕ => pairCode (natBits z.1) []) :=
    Computable.comp (f := fun y : BitString × BitString => pairCode y.1 y.2)
      (g := fun z : ℕ × ℕ => (natBits z.1, ([] : BitString))) pairCode_computable
      ((natBits_computable.comp Computable.fst).pair (Computable.const _))
  have h2 := Computable.comp (f := fun y : BitString × BitString => pairCode y.1 y.2)
      (g := fun z : ℕ × ℕ => (pairCode (natBits z.1) [], natBits z.2)) pairCode_computable
      (h1.pair (natBits_computable.comp Computable.snd))
  exact h2

private abbrev LinePointKeyInput := LinePointParams × ℕ × ℕ × DNCAddress

private theorem computable_linePointWitnessKey :
    Computable (fun y : LinePointKeyInput => linePointWitnessKey y.1 y.2.1 y.2.2.1 y.2.2.2) := by
  have hp : Computable (fun y : LinePointKeyInput => y.1) := Computable.fst
  have hn : Computable (fun y : LinePointKeyInput => y.2.1) :=
    Computable.fst.comp Computable.snd
  have hM : Computable (fun y : LinePointKeyInput => y.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hpt : Computable (fun y : LinePointKeyInput => y.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hv : Computable (fun y : LinePointKeyInput => y.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hp))
  have he : Computable (fun y : LinePointKeyInput => y.1.2.2.2.1) := Computable.fst.comp hv
  have hrn : Computable (fun y : LinePointKeyInput => y.1.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp hv)
  have hrd : Computable (fun y : LinePointKeyInput => y.1.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp hv)
  have hpow : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hN : Computable (fun y : LinePointKeyInput => 2^y.1.2.2.2.1) :=
    hpow.to_comp.comp (Computable.const 2) he
  have hhead : Computable (fun y : LinePointKeyInput => linePointHeader y.1 y.2.1 y.2.2.1 y.2.2.2) :=
    ((hn.pair (hrn.pair (hrd.pair (hN.pair (Computable.const 1))))).pair (hM.pair hpt)).of_eq
      (fun _ => rfl)
  have haℓ : Computable (fun y : LinePointKeyInput => y.1.2.1) := Computable.fst.comp
    (Computable.snd.comp hp)
  have hbud : Computable (fun y : LinePointKeyInput => lineFibreBudget y.1.2.1 y.2.1) := by
    have h := computable_lineFibreBudget.comp (haℓ.pair hn)
    exact h.of_eq (fun _ => rfl)
  have hcode : Computable (fun y : LinePointKeyInput =>
      natBits (encode (linePointHeader y.1 y.2.1 y.2.2.1 y.2.2.2))) :=
    natBits_computable.comp (Computable.encode.comp hhead)
  have h := Computable.comp (f := fun y : BitString × BitString => pairCode y.1 y.2)
    (g := fun y : LinePointKeyInput =>
      (natBits (encode (linePointHeader y.1 y.2.1 y.2.2.1 y.2.2.2)),
        lineFibreBudget y.1.2.1 y.2.1)) pairCode_computable (hcode.pair hbud)
  exact h.of_eq (fun _ => rfl)

private def linePointKeyOf (y : (BitString × BitString) × ℕ) : BitString :=
  linePointWitnessKey (linePointParamsOf y.1.1) (lineKeyScale y.1.1) y.2
    (tubeWitnessCoordinates y.1.2)

private def linePointInput (y : (BitString × BitString) × ℕ) : LinePointKeyInput :=
  (linePointParamsOf y.1.1, lineKeyScale y.1.1, y.2, tubeWitnessCoordinates y.1.2)

private theorem computable_linePointInput : Computable linePointInput := by
  have hq : Computable (fun y : (BitString × BitString) × ℕ => linePointParamsOf y.1.1) :=
    computable_linePointParamsOf.comp (Computable.fst.comp Computable.fst)
  have hn : Computable (fun y : (BitString × BitString) × ℕ => lineKeyScale y.1.1) :=
    computable_lineKeyScale.comp (Computable.fst.comp Computable.fst)
  have hpt : Computable (fun y : (BitString × BitString) × ℕ => tubeWitnessCoordinates y.1.2) :=
    computable_tubeWitnessCoordinates.comp (Computable.snd.comp Computable.fst)
  have hM : Computable (fun y : (BitString × BitString) × ℕ => y.2) := Computable.snd
  exact hq.pair (hn.pair (hM.pair hpt))

private theorem computable_linePointKeyOf : Computable linePointKeyOf := by
  have h := computable_linePointWitnessKey.comp computable_linePointInput
  exact h

private def linePointSizeOf (y : (BitString × BitString) × ℕ) : ℕ :=
  2^(linePointParamsOf y.1.1).2.2.1

private theorem computable_linePointSizeOf : Computable linePointSizeOf := by
  have hpow : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hk : Computable (fun y : (BitString × BitString) × ℕ => (linePointParamsOf y.1.1).2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (computable_linePointParamsOf.comp (Computable.fst.comp Computable.fst))))
  have h := hpow.to_comp.comp (Computable.const 2) hk
  exact h

private def linePointBudgetOf (z : BitString × BitString) : BitString :=
  lineFibreBudget (linePointParamsOf z.1).1 (lineKeyScale z.1)

private theorem computable_linePointBudgetOf : Computable linePointBudgetOf := by
  have hp : Computable (fun z : BitString × BitString => (linePointParamsOf z.1).1) :=
    Computable.fst.comp (computable_linePointParamsOf.comp Computable.fst)
  have hs : Computable (fun z : BitString × BitString => lineKeyScale z.1) :=
    computable_lineKeyScale.comp Computable.fst
  have h := computable_lineFibreBudget.comp (hp.pair hs)
  exact h

/-- The point relation is uniformly oracle enumerable. -/
theorem uniformlyREIn_linePointRelation (A : Set ℕ) :
    UniformlyREIn A (linePointRelation A) := by
  have hW := isREIn_dyadicTubeWitness A (dyadicCellComplexityRelationPacked A)
    (dyadicCellComplexityRelation_uniformlyRE A)
  have hle : Computable (fun v : ℕ × ℕ => decide (v.1 ≤ v.2)) := Primrec.nat_le.decide.to_comp
  have hG1 : IsREIn A (fun y : (BitString × BitString) × ℕ => linePointSizeOf y ≤ y.2) :=
    isREIn_of_computable_decide (hle.comp (computable_linePointSizeOf.pair Computable.snd))
  have hG2 := hW.comp computable_linePointKeyOf.computableIn
  have hE := (hG1.and hG2).exists
  have h1 := IsREIn.comp (F := fun z : BitString × BitString =>
      dyadicCellComplexityRelationPacked A z.1 z.2)
    (f := fun z : BitString × BitString => (linePointBudgetOf z, z.2))
    (dyadicCellComplexityRelation_uniformlyRE A)
    (computable_linePointBudgetOf.pair Computable.snd).computableIn
  have hR := h1.and hE
  exact hR

/-- The point cells of complexity at most `p.1` carrying a witness. -/
noncomputable def linePointFamily (A : Set ℕ) (p : LinePointParams) (n : ℕ) :
    Finset DyadicCellCode := by
  classical
  exact (dyadicCellComplexityFiber A p.1 n []).filter
    (fun Q => linePointWitness A p n ((Q 0).toNat, (Q 1).toNat))

theorem mem_linePointFamily (A : Set ℕ) (p : LinePointParams) (n : ℕ) (Q : DyadicCellCode) :
    Q ∈ linePointFamily A p n ↔ Q ∈ dyadicCellComplexityFiber A p.1 n [] ∧
      linePointWitness A p n ((Q 0).toNat, (Q 1).toNat) := by
  classical
  unfold linePointFamily
  exact Finset.mem_filter

theorem linePointFamily_subset (A : Set ℕ) (p : LinePointParams) (n : ℕ) :
    linePointFamily A p n ⊆ dyadicCellComplexityFiber A p.1 n [] :=
  fun _ h => ((mem_linePointFamily A _ _ _).mp h).1

/-- The point family is enumerated with the short parameter advice. -/
theorem enumerates_linePointFamily (A : Set ℕ) (p : LinePointParams) (n : ℕ) :
    EnumeratesDyadicFamily (linePointRelation A) n (linePointAdvice p)
      (linePointFamily A p n) := by
  intro z
  unfold linePointRelation
  rw [linePointParamsOf_key, lineKeyScale_key, lineFibreBudget_iff]
  constructor
  · rintro ⟨hz, hw⟩
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hz
    rw [tubeWitnessCoordinates_cellWord] at hw
    exact Finset.mem_image.mpr ⟨Q, (mem_linePointFamily A p n Q).mpr ⟨hQ, hw⟩, rfl⟩
  · intro hz
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hQ, hw⟩ := (mem_linePointFamily A p n Q).mp hQ
    rw [tubeWitnessCoordinates_cellWord]
    exact ⟨Finset.mem_image.mpr ⟨Q, hQ, rfl⟩, hw⟩

/-- A witness gives an actual finite family of tubes. -/
theorem exists_tubes_of_mem_linePointFamily {A : Set ℕ} {p : LinePointParams} {n : ℕ}
    {Q : DyadicCellCode} (hQ : Q ∈ linePointFamily A p n) :
    ∃ W : Finset DyadicCellCode, W ⊆ dyadicCellComplexityFiber A p.2.1 n [] ∧
      2^p.2.2.1 ≤ W.card ∧
      (∀ L ∈ W, DyadicTubeMeetsPointCell n (cellCodeAddress Q) (cellCodeAddress L)) ∧
      IsDyadicNonconcentratedRational (dyadicAddressFamily n W) p.2.2.2.2.1 p.2.2.2.2.2
        (((2^p.2.2.2.1 : ℕ) : ℚ)/((1:ℕ):ℚ)) := by
  classical
  obtain ⟨hQf, M, hM, xs, hcheck, hbud⟩ := (mem_linePointFamily A p n Q).mp hQ
  have hQn := normalized_of_mem_fiber hQf
  unfold linePointWitnessKey linePointHeader at hcheck hbud
  have hrat := dyadicTubeWitnessCheck_rat n _ _ _ _ M _ _ xs hcheck
  obtain ⟨hlen, hnd, hcan, -⟩ := (dyadicTubeWitnessCheck_iff _ _ _).mp hcheck
  have hword (w : BitString) (hw : w ∈ xs) :
      ∃ L ∈ dyadicCellComplexityFiber A p.2.1 n [], dyadicCellWord n L = w := by
    have h := (dyadicTubeWitnessBudgetRelation_key _ _ _ _).mp (hbud w hw)
    exact Finset.mem_image.mp ((lineFibreBudget_iff A _ _ _).mp h)
  have hnd' := tubeWitnessCoordinates_nodup_map n xs hnd (fun w hw => (hcan w hw).1)
  refine ⟨(xs.map tubeWitnessCoordinates).toFinset.map natDNCAddressCode, ?_, ?_, ?_, hrat⟩
  · intro L hL
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hL
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨L', hL', rfl⟩ := hword w hw
    rw [tubeWitnessCoordinates_cellWord,
      natDNCAddressCode_natCoords L' (normalized_of_mem_fiber hL')]
    exact hL'
  · rw [Finset.card_map, List.toFinset_card_of_nodup hnd', List.length_map, hlen]
    exact hM
  · intro L hL
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hL
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    have hmeet := (hcan w hw).2
    obtain ⟨L', hL', rfl⟩ := hword w hw
    have hLn := normalized_of_mem_fiber hL'
    rw [tubeWitnessCoordinates_cellWord, natDNCAddressCode_natCoords L' hLn]
    rw [tubeWitnessCoordinates_cellWord, natCoords_address L' hLn] at hmeet
    rw [← natCoords_address Q hQn]
    exact hmeet

/-- A finite family of tubes is a witness. -/
theorem mem_linePointFamily_of_tubes {A : Set ℕ} {p : LinePointParams} {n : ℕ}
    {Q : DyadicCellCode} (hQ : Q ∈ dyadicCellComplexityFiber A p.1 n [])
    (W : Finset DyadicCellCode) (hW : W ⊆ dyadicCellComplexityFiber A p.2.1 n [])
    (hk : 2^p.2.2.1 ≤ W.card)
    (hmeet : ∀ L ∈ W, DyadicTubeMeetsPointCell n (cellCodeAddress Q) (cellCodeAddress L))
    (hrat : IsDyadicNonconcentratedRational (dyadicAddressFamily n W) p.2.2.2.2.1 p.2.2.2.2.2
      (((2^p.2.2.2.1 : ℕ) : ℚ)/((1:ℕ):ℚ))) :
    Q ∈ linePointFamily A p n := by
  classical
  have hQn := normalized_of_mem_fiber hQ
  have hWn (L : DyadicCellCode) (hL : L ∈ W) := normalized_of_mem_fiber (hW hL)
  let xs := (W.image (dyadicCellWord n)).toList
  have hmem (w : BitString) : w ∈ xs ↔ ∃ L ∈ W, dyadicCellWord n L = w := by
    simp only [xs, Finset.mem_toList, Finset.mem_image]
  have hnd : xs.Nodup := Finset.nodup_toList _
  have hinj : Set.InjOn (dyadicCellWord n) W := by
    intro P hP R hR h
    exact ((dyadicCellWord_eq_iff n n P R (fun i => (hWn P hP i).1)
      (fun i => (hWn R hR i).1)).mp h).2
  have hlen : xs.length = W.card := by
    simp only [xs, Finset.length_toList]
    exact Finset.card_image_of_injOn hinj
  have hcan (w : BitString) (hw : w ∈ xs) : tubeWitnessCanonical n w := by
    obtain ⟨L, hL, rfl⟩ := (hmem w).mp hw
    exact (tubeWitnessCanonical_iff n _).mpr ⟨L, rfl, hWn L hL⟩
  have hnd' := tubeWitnessCoordinates_nodup_map n xs hnd hcan
  have hfam : (xs.map tubeWitnessCoordinates).toFinset.map natDNCAddressCode = W := by
    ext L
    constructor
    · intro hL
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hL
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      obtain ⟨L', hL', rfl⟩ := (hmem w).mp hw
      rw [tubeWitnessCoordinates_cellWord, natDNCAddressCode_natCoords L' (hWn L' hL')]
      exact hL'
    · intro hL
      refine Finset.mem_map.mpr ⟨((L 0).toNat, (L 1).toNat), ?_,
        natDNCAddressCode_natCoords L (hWn L hL)⟩
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨dyadicCellWord n L, ?_, ?_⟩)
      · exact (hmem _).mpr ⟨L, hL, rfl⟩
      · exact tubeWitnessCoordinates_cellWord n L
  refine (mem_linePointFamily A p n Q).mpr ⟨hQ, W.card, hk, xs, ?_, ?_⟩
  · unfold linePointWitnessKey linePointHeader
    refine (dyadicTubeWitnessCheck_iff _ _ _).mpr ⟨hlen, hnd, ?_, ?_⟩
    · intro w hw
      refine ⟨hcan w hw, ?_⟩
      obtain ⟨L, hL, rfl⟩ := (hmem w).mp hw
      rw [tubeWitnessCoordinates_cellWord, natCoords_address L (hWn L hL),
        natCoords_address Q hQn]
      exact hmeet L hL
    · apply (natDyadicListNonconcentratedBool_iff _).mp
      apply (natDyadicListNonconcentratedBool_iff_rat _ n _ _ _ 1 hnd' one_pos).mpr
      rw [hfam]
      exact hrat
  · intro w hw
    unfold linePointWitnessKey
    rw [dyadicTubeWitnessBudgetRelation_key, lineFibreBudget_iff]
    obtain ⟨L, hL, rfl⟩ := (hmem w).mp hw
    exact Finset.mem_image.mpr ⟨L, hW hL, rfl⟩

end Kolmogorov.PointToSet
