/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ProductGainBounds
import EffectiveDimension.Products.ComplementaryDimensions
import EffectiveDimension.Euclidean.RationalTranslation
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing dimension as a Hausdorff product gain

For a Euclidean set `E`, the Hausdorff-dimension gain obtained by
adjoining an arbitrary second factor is bounded above by the packing
dimension of `E`. For the reverse inequality, a partner set is fixed
from the unrelativized lower point dimension before the product-attaining
oracle is chosen. A point of `E` with large relative upper dimension is
translated by its coordinatewise integer floors into the unit cube,
where the complementary-point construction applies. Rational translation
preserves the relevant point dimensions and returns the resulting pair
to `E` times the fixed partner set.

The native result uses extended nonnegative truncated subtraction. The
real result takes the supremum of ordinary signed differences. For an
empty first factor the individual signed gains can be negative, but their
supremum is still zero because the empty second factor realizes zero.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Theorem 2 and Section 6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology ENNReal Computability

noncomputable section

private def packingDimensionReal {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (metricPackingDimension E).toReal

private def packingPartnerSet (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | (staticPointDimensions (euclideanPresentation n)
      (∅ : Set ℕ) y).1 ≤
    ENNReal.ofReal ((n : ℝ) - packingDimensionReal E + ε)}

private def packingFloorShift {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℚ :=
  fun c => ((⌊x c⌋ : ℤ) : ℚ)

private def packingUnitRepresentative {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - rationalTranslationVector (packingFloorShift x)

private def packingFirstBlockShift {n : ℕ}
    (q : Fin n → ℚ) : Fin (n + n) → ℚ :=
  Fin.append q (fun _ : Fin n => 0)

private def packingProductDelta (n : ℕ) (ε a : ℝ) : ℝ :=
  min (1 / 2)
    (min (ε / (2 * (2 * (n : ℝ) + 1)))
      (((n : ℝ) - a) / (2 * (n : ℝ))))

private theorem rationalTranslationVector_apply_local
    {d : ℕ} (q : Fin d → ℚ) (j : Fin d) :
    rationalTranslationVector q j = (q j : ℝ) := by
  simp [rationalTranslationVector]

private theorem packingUnitRepresentative_apply
    {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (c : Fin n) :
    packingUnitRepresentative x c = x c - (⌊x c⌋ : ℝ) := by
  simp [packingUnitRepresentative, packingFloorShift,
    rationalTranslationVector_apply_local]

private theorem packingUnitRepresentative_mem_unitCube
    {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsUnitCubePoint (packingUnitRepresentative x) := by
  intro c
  rw [Set.mem_Icc, packingUnitRepresentative_apply]
  constructor
  · exact sub_nonneg.mpr (Int.floor_le (x c))
  · have h := Int.lt_floor_add_one (x c)
    linarith

private theorem packingUnitRepresentative_add_shift
    {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    packingUnitRepresentative x +
        rationalTranslationVector (packingFloorShift x) = x := by
  simp only [packingUnitRepresentative, sub_add_cancel]

private theorem euclideanAppend_packingUnitRepresentative_add_shift
    {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanAppend (packingUnitRepresentative x) y +
        rationalTranslationVector
          (packingFirstBlockShift (packingFloorShift x)) =
      euclideanAppend x y := by
  apply (EuclideanSpace.equiv (Fin (n + n)) ℝ).injective
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp [euclideanAppend, packingUnitRepresentative,
      packingFirstBlockShift, packingFloorShift,
      rationalTranslationVector, Fin.append]
  · intro j
    simp [euclideanAppend, packingFirstBlockShift,
      rationalTranslationVector, Fin.append]
    simp only [← Fin.natAdd_eq_addNat n j, Fin.addCases_right]
    simp

private theorem euclideanPackingDimension_ne_top
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    metricPackingDimension E ≠ ⊤ := by
  exact ne_top_of_le_ne_top
    (by simp : (n : ℝ≥0∞) ≠ ⊤)
    (euclideanPackingDimension_le_ambient n E)

private theorem packingDimensionReal_nonneg
    {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ packingDimensionReal E := by
  exact ENNReal.toReal_nonneg

private theorem packingDimensionReal_le_ambient
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    packingDimensionReal E ≤ (n : ℝ) := by
  have h := ENNReal.toReal_mono
    (by simp : (n : ℝ≥0∞) ≠ ⊤)
    (euclideanPackingDimension_le_ambient n E)
  simpa only [packingDimensionReal, ENNReal.toReal_natCast] using h

private theorem euclideanLowerPointDimension_ne_top
    (n : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A x).1 ≠ ⊤ := by
  exact ne_top_of_le_ne_top
    (by simp : (n : ℝ≥0∞) ≠ ⊤)
    ((euclidean_lower_relative_dimension_le_upper n A x).trans
      (euclidean_upper_relative_dimension_le_ambient n A x))

private theorem euclideanUpperPointDimension_ne_top
    (n : ℕ) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A x).2 ≠ ⊤ := by
  exact ne_top_of_le_ne_top
    (by simp : (n : ℝ≥0∞) ≠ ⊤)
    (euclidean_upper_relative_dimension_le_ambient n A x)

private theorem packingPartnerSet_dimH_le
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    dimH (packingPartnerSet n E ε) ≤
      ENNReal.ofReal ((n : ℝ) - packingDimensionReal E + ε) := by
  calc
    dimH (packingPartnerSet n E ε) ≤
        ⨆ y ∈ packingPartnerSet n E ε,
          (staticPointDimensions (euclideanPresentation n)
            (∅ : Set ℕ) y).1 :=
      hausdorffLeSupPointDimension
        (euclideanPresentation n) (packingPartnerSet n E ε)
        (∅ : Set ℕ)
    _ ≤ ENNReal.ofReal ((n : ℝ) - packingDimensionReal E + ε) := by
      apply iSup_le
      intro y
      apply iSup_le
      intro hy
      exact hy

private theorem exists_mem_upperPointDimension_ge_sub
    {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE : E.Nonempty) (A : Set ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x ∈ E,
      packingDimensionReal E - δ ≤
        (staticPointDimensions (euclideanPresentation n) A x).2.toReal := by
  classical
  by_cases hsmall : packingDimensionReal E ≤ δ
  · obtain ⟨x, hx⟩ := hE
    refine ⟨x, hx, ?_⟩
    have hnonneg :
        0 ≤ (staticPointDimensions
          (euclideanPresentation n) A x).2.toReal :=
      ENNReal.toReal_nonneg
    linarith
  · have hδp : δ < packingDimensionReal E := lt_of_not_ge hsmall
    have hp : 0 < packingDimensionReal E := hδ.trans hδp
    have hsub : 0 ≤ packingDimensionReal E - δ :=
      sub_nonneg.mpr hδp.le
    have hpack :
        metricPackingDimension E =
          ENNReal.ofReal (packingDimensionReal E) := by
      exact (ENNReal.ofReal_toReal
        (euclideanPackingDimension_ne_top n E)).symm
    have hbelow :
        ENNReal.ofReal (packingDimensionReal E - δ) <
          metricPackingDimension E := by
      rw [hpack]
      exact (ENNReal.ofReal_lt_ofReal_iff hp).2 (by linarith)
    have hsup := hbelow.trans_le
      (packingLeSupPointDimension (euclideanPresentation n) E A)
    simp only [lt_iSup_iff, exists_prop] at hsup
    obtain ⟨x, hx, hpoint⟩ := hsup
    have hreal :
        packingDimensionReal E - δ <
          (staticPointDimensions
            (euclideanPresentation n) A x).2.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hsub
        (euclideanUpperPointDimension_ne_top n A x)).1 hpoint
    exact ⟨x, hx, hreal.le⟩

private theorem exists_translated_complementaryPoint
    {n : ℕ} (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    ∃ y : EuclideanSpace ℝ (Fin n), IsUnitCubePoint y ∧
      ENNReal.ofReal ((n : ℝ) - δ * (n : ℝ)) ≤
        (staticPointDimensions (euclideanPresentation (n + n)) A
          (euclideanAppend x y)).1 ∧
      (staticPointDimensions (euclideanPresentation n)
        (∅ : Set ℕ) y).1.toReal ≤
        (n : ℝ) + 2 * δ * (n : ℝ) -
          (staticPointDimensions (euclideanPresentation n) A x).2.toReal := by
  obtain ⟨y, hyCube, hPairLower, hPairUpper,
      hOrdinary, hConditional, hComplement⟩ :=
    exists_complementaryPoint_dimensions hn A
      (packingUnitRepresentative x)
      (packingUnitRepresentative_mem_unitCube x) δ hδ hδone
  have hPairEq :=
    staticPointDimensions_rationalTranslation (n + n) A
      (packingFirstBlockShift (packingFloorShift x))
      (euclideanAppend (packingUnitRepresentative x) y)
  rw [euclideanAppend_packingUnitRepresentative_add_shift] at hPairEq
  have hSourceEq :=
    staticPointDimensions_rationalTranslation n A
      (packingFloorShift x) (packingUnitRepresentative x)
  rw [packingUnitRepresentative_add_shift] at hSourceEq
  refine ⟨y, hyCube, ?_, ?_⟩
  · rw [hPairEq]
    exact hPairLower
  · rw [hSourceEq]
    exact hComplement

private theorem packingProductDelta_properties
    {n : ℕ} (hn : 0 < n) {ε a : ℝ}
    (hε : 0 < ε) (ha : a < (n : ℝ)) :
    0 < packingProductDelta n ε a ∧
      packingProductDelta n ε a < 1 ∧
      (2 * (n : ℝ) + 1) * packingProductDelta n ε a < ε ∧
      a < (n : ℝ) - packingProductDelta n ε a * (n : ℝ) := by
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgap : 0 < (n : ℝ) - a := sub_pos.mpr ha
  have hcoef : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hδpos : 0 < packingProductDelta n ε a := by
    unfold packingProductDelta
    apply lt_min
    · norm_num
    · apply lt_min
      · positivity
      · positivity
  have hδone : packingProductDelta n ε a < 1 := by
    calc
      packingProductDelta n ε a ≤ (1 / 2 : ℝ) := by
        unfold packingProductDelta
        exact min_le_left _ _
      _ < 1 := by norm_num
  have hεbound :
      packingProductDelta n ε a ≤
        ε / (2 * (2 * (n : ℝ) + 1)) := by
    unfold packingProductDelta
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hgapbound :
      packingProductDelta n ε a ≤
        ((n : ℝ) - a) / (2 * (n : ℝ)) := by
    unfold packingProductDelta
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hcost :
      (2 * (n : ℝ) + 1) * packingProductDelta n ε a < ε := by
    calc
      (2 * (n : ℝ) + 1) * packingProductDelta n ε a ≤
          (2 * (n : ℝ) + 1) *
            (ε / (2 * (2 * (n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hεbound hcoef.le
      _ = ε / 2 := by
        field_simp [ne_of_gt hcoef]
      _ < ε := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgapbound hnreal.le
  have hmulEq :
      (n : ℝ) * (((n : ℝ) - a) / (2 * (n : ℝ))) =
        ((n : ℝ) - a) / 2 := by
    field_simp [ne_of_gt hnreal]
  rw [hmulEq] at hmul
  have hpair :
      a < (n : ℝ) - packingProductDelta n ε a * (n : ℝ) := by
    nlinarith
  exact ⟨hδpos, hδone, hcost, hpair⟩

private theorem ambient_le_partner_product_dimH
    {n : ℕ} (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : E.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    (n : ℝ≥0∞) ≤
      dimH (euclideanProductSet n n E (packingPartnerSet n E ε)) := by
  classical
  obtain ⟨A, hEmptyA, hAttain⟩ :=
    classicalPointToSet_attained
      (euclideanPresentation (n + n))
      (euclideanProductSet n n E (packingPartnerSet n E ε))
      (∅ : Set ℕ)
  have hHausdorff :
      dimH (euclideanProductSet n n E (packingPartnerSet n E ε)) =
        ⨆ z ∈ euclideanProductSet n n E (packingPartnerSet n E ε),
          (staticPointDimensions (euclideanPresentation (n + n)) A z).1 :=
    (hAttain A (le_refl (charOracle A))).1
  apply le_of_forall_lt
  intro a ha
  have haFinite : a ≠ ⊤ := ha.ne_top
  have haReal : a.toReal < (n : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal haFinite
      (by simp : (n : ℝ≥0∞) ≠ ⊤)).2 ha
    simpa only [ENNReal.toReal_natCast] using h
  let δ := packingProductDelta n ε a.toReal
  have hδdata := packingProductDelta_properties hn hε haReal
  have hδ : 0 < δ := hδdata.1
  have hδone : δ < 1 := hδdata.2.1
  have hδcost : (2 * (n : ℝ) + 1) * δ < ε := hδdata.2.2.1
  have hδpair : a.toReal < (n : ℝ) - δ * (n : ℝ) := hδdata.2.2.2
  obtain ⟨x, hxE, hxDimension⟩ :=
    exists_mem_upperPointDimension_ge_sub E hE A δ hδ
  obtain ⟨y, hyCube, hPairLower, hyComplement⟩ :=
    exists_translated_complementaryPoint hn A x δ hδ hδone
  have hyStrict :
      (staticPointDimensions (euclideanPresentation n)
        (∅ : Set ℕ) y).1.toReal <
        (n : ℝ) - packingDimensionReal E + ε := by
    nlinarith only [hyComplement, hxDimension, hδcost]
  have hpAmbient := packingDimensionReal_le_ambient n E
  have hthreshold :
      0 ≤ (n : ℝ) - packingDimensionReal E + ε := by
    linarith
  have hyPartner : y ∈ packingPartnerSet n E ε := by
    change (staticPointDimensions (euclideanPresentation n)
      (∅ : Set ℕ) y).1 ≤
        ENNReal.ofReal ((n : ℝ) - packingDimensionReal E + ε)
    apply (ENNReal.toReal_le_toReal
      (euclideanLowerPointDimension_ne_top n (∅ : Set ℕ) y)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hthreshold]
    exact hyStrict.le
  have hPairMem :
      euclideanAppend x y ∈
        euclideanProductSet n n E (packingPartnerSet n E ε) :=
    euclideanAppend_mem_productSet hxE hyPartner
  have hPairLeProduct :
      (staticPointDimensions (euclideanPresentation (n + n)) A
        (euclideanAppend x y)).1 ≤
      dimH (euclideanProductSet n n E (packingPartnerSet n E ε)) := by
    rw [hHausdorff]
    exact le_iSup_of_le (euclideanAppend x y)
      (le_iSup_of_le hPairMem le_rfl)
  have hlowerPos : 0 < (n : ℝ) - δ * (n : ℝ) := by
    have haNonneg : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    linarith
  have haLower :
      a < ENNReal.ofReal ((n : ℝ) - δ * (n : ℝ)) := by
    rw [← ENNReal.ofReal_toReal haFinite]
    exact (ENNReal.ofReal_lt_ofReal_iff hlowerPos).2 hδpair
  exact haLower.trans_le (hPairLower.trans hPairLeProduct)

private theorem exists_productGain_real_ge_sub
    {n : ℕ} (hn : 0 < n)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : E.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)),
      packingDimensionReal E - ε ≤
        (dimH (euclideanProductSet n n E F)).toReal -
          (dimH F).toReal := by
  refine ⟨packingPartnerSet n E ε, ?_⟩
  have hProduct := ambient_le_partner_product_dimH hn E hE ε hε
  have hFactor := packingPartnerSet_dimH_le n E ε
  have hProductReal :
      (n : ℝ) ≤
        (dimH (euclideanProductSet n n E
          (packingPartnerSet n E ε))).toReal := by
    have h := ENNReal.toReal_mono (Real.dimH_ne_top _) hProduct
    simpa only [ENNReal.toReal_natCast] using h
  have hthreshold :
      0 ≤ (n : ℝ) - packingDimensionReal E + ε := by
    have hp := packingDimensionReal_le_ambient n E
    linarith
  have hFactorReal :
      (dimH (packingPartnerSet n E ε)).toReal ≤
        (n : ℝ) - packingDimensionReal E + ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFactor
    simpa only [ENNReal.toReal_ofReal hthreshold] using h
  linarith

private theorem packingDimensionReal_pos_ambient
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (h : 0 < packingDimensionReal E) : 0 < n := by
  have hle := packingDimensionReal_le_ambient n E
  have hnreal : (0 : ℝ) < (n : ℝ) := h.trans_le hle
  exact_mod_cast hnreal

private theorem packingDimensionReal_pos_nonempty
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (h : 0 < packingDimensionReal E) : E.Nonempty := by
  by_contra hE
  have hEmpty : E = ∅ := by
    ext x
    constructor
    · intro hx
      exact (hE ⟨x, hx⟩).elim
    · intro hx
      exact (Set.notMem_empty x hx).elim
  have hzero : packingDimensionReal E = 0 := by
    rw [hEmpty]
    simp [packingDimensionReal, euclideanPackingDimension_empty]
  linarith

/-- For every Euclidean set, its packing dimension is the supremum
of the truncated Hausdorff-dimension gains obtained by adjoining an
arbitrary Euclidean factor of the same coordinate dimension. This is
the native extended-nonnegative form of N. Lutz, Theorem 2. -/
theorem euclideanPackingDimension_eq_iSup_productGain
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    metricPackingDimension E =
      ⨆ F : Set (EuclideanSpace ℝ (Fin n)),
        dimH (euclideanProductSet n n E F) - dimH F := by
  classical
  have hUpper :
      (⨆ F : Set (EuclideanSpace ℝ (Fin n)),
        dimH (euclideanProductSet n n E F) - dimH F) ≤
          metricPackingDimension E := by
    apply iSup_le
    intro F
    exact euclideanProduct_gain_upper n E F
  apply le_antisymm ?_ hUpper
  have hPackingFinite := euclideanPackingDimension_ne_top n E
  have hSupFinite :
      (⨆ F : Set (EuclideanSpace ℝ (Fin n)),
        dimH (euclideanProductSet n n E F) - dimH F) ≠ ⊤ :=
    ne_top_of_le_ne_top hPackingFinite hUpper
  by_cases hzero : packingDimensionReal E = 0
  · have hPackingZero : metricPackingDimension E = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 hzero).resolve_right hPackingFinite
    rw [hPackingZero]
    exact bot_le
  · have hpositive : 0 < packingDimensionReal E :=
      lt_of_le_of_ne (packingDimensionReal_nonneg E) (Ne.symm hzero)
    have hn := packingDimensionReal_pos_ambient hpositive
    have hE := packingDimensionReal_pos_nonempty hpositive
    apply (ENNReal.toReal_le_toReal hPackingFinite hSupFinite).mp
    apply le_of_forall_lt
    intro a ha
    have hε : 0 < (packingDimensionReal E - a) / 2 := by
      change a < packingDimensionReal E at ha
      linarith
    obtain ⟨F, hGain⟩ :=
      exists_productGain_real_ge_sub hn E hE
        ((packingDimensionReal E - a) / 2) hε
    have hGainEq := euclideanProduct_gain_toReal_sub_of_nonempty
      n E F hE
    have hTermLe :
        dimH (euclideanProductSet n n E F) - dimH F ≤
          ⨆ G : Set (EuclideanSpace ℝ (Fin n)),
            dimH (euclideanProductSet n n E G) - dimH G :=
      le_iSup (fun G : Set (EuclideanSpace ℝ (Fin n)) =>
        dimH (euclideanProductSet n n E G) - dimH G) F
    have hTermReal := ENNReal.toReal_mono hSupFinite hTermLe
    rw [hGainEq] at hTermReal
    linarith

/-- For every Euclidean set, the real packing dimension is the
supremum of the ordinary signed Hausdorff-dimension gains. If the
first factor is empty, nonempty second factors give negative gains,
but the empty second factor gives zero, so the same equality remains
valid without a nonemptiness premise. This is the literal real form
of N. Lutz, Theorem 2. -/
theorem euclideanPackingDimension_toReal_eq_sSup_productGain
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    (metricPackingDimension E).toReal =
      sSup (Set.range fun F : Set (EuclideanSpace ℝ (Fin n)) =>
        (dimH (euclideanProductSet n n E F)).toReal -
          (dimH F).toReal) := by
  classical
  let gains : Set ℝ := Set.range fun F : Set (EuclideanSpace ℝ (Fin n)) =>
    (dimH (euclideanProductSet n n E F)).toReal -
      (dimH F).toReal
  have hBdd : BddAbove gains := by
    refine ⟨packingDimensionReal E, ?_⟩
    intro z hz
    rcases hz with ⟨F, rfl⟩
    simpa only [packingDimensionReal] using
      euclideanProduct_gain_upper_real n E F
  change packingDimensionReal E = sSup gains
  apply le_antisymm
  · by_cases hzero : packingDimensionReal E = 0
    · have hEmptyGain :
          (dimH (euclideanProductSet n n E
            (∅ : Set (EuclideanSpace ℝ (Fin n))))).toReal -
              (dimH (∅ : Set (EuclideanSpace ℝ (Fin n)))).toReal = 0 := by
        simp [euclideanProductSet_empty_right]
      calc
        packingDimensionReal E = 0 := hzero
        _ = (dimH (euclideanProductSet n n E
              (∅ : Set (EuclideanSpace ℝ (Fin n))))).toReal -
              (dimH (∅ : Set (EuclideanSpace ℝ (Fin n)))).toReal :=
          hEmptyGain.symm
        _ ≤ sSup gains :=
          le_csSup hBdd (Set.mem_range_self
            (∅ : Set (EuclideanSpace ℝ (Fin n))))
    · have hpositive : 0 < packingDimensionReal E :=
        lt_of_le_of_ne (packingDimensionReal_nonneg E) (Ne.symm hzero)
      have hn := packingDimensionReal_pos_ambient hpositive
      have hE := packingDimensionReal_pos_nonempty hpositive
      apply le_of_forall_lt
      intro a ha
      have hε : 0 < (packingDimensionReal E - a) / 2 := by linarith
      obtain ⟨F, hGain⟩ :=
        exists_productGain_real_ge_sub hn E hE
          ((packingDimensionReal E - a) / 2) hε
      have hTerm :
          (dimH (euclideanProductSet n n E F)).toReal -
              (dimH F).toReal ≤ sSup gains :=
        le_csSup hBdd (Set.mem_range_self F)
      linarith
  · apply csSup_le (Set.range_nonempty _)
    intro z hz
    rcases hz with ⟨F, rfl⟩
    simpa only [packingDimensionReal] using
      euclideanProduct_gain_upper_real n E F

end

end Kolmogorov.PointToSet
