/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Line.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse transfer of a rational condition centre

A fine rational condition centre of one point can be transformed into
a coarse rational condition centre of a nearby point by a fixed
finite family of computable grid operations. The finite advice word
is preserved as a condition of the same oracle machine.

Lutz–Stull (2018), MFCS, Lemma 9, and Lutz–Lutz (2018), Theorem 3,
conditional grid coding.
-/

namespace Kolmogorov.PointToSet

open scoped Topology Computability

noncomputable section

/-- The rational scale which moves a separation of at most three
dyadic units at precision k into the unit ball. Lutz–Lutz (2018),
Theorem 3, signed dyadic-grid coding. -/
private def normalCoarseScale (k : ℕ) : ℚ :=
  (2 : ℚ) ^ (k - 1) * (1 / 2 : ℚ)

/-- The inverse rational scale used to return to the original
Euclidean coordinates. Lutz–Lutz (2018), Theorem 3. -/
private def normalCoarseScaleInv (k : ℕ) : ℚ :=
  2 * ((2 : ℚ) ^ (k - 1))⁻¹

/-- Positive rational powers of two are computable. -/
private theorem normalCoarsePow_computable :
    Computable (fun k : ℕ => (2 : ℚ) ^ k) := by
  have h := computable_nat_to_rat.comp comp_pow
  exact h.of_eq fun k => by
    simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- The scale and inverse scale are computable in the precision. -/
private theorem normalCoarseScale_computable :
    Computable normalCoarseScale := by
  have hsub : Computable (fun k : ℕ => k - 1) :=
    Computable₂.comp Primrec.nat_sub.to_comp
      Computable.id (Computable.const 1)
  have hpow := normalCoarsePow_computable.comp hsub
  have h := computable₂_ratMul.comp hpow
    (Computable.const (1 / 2 : ℚ))
  exact h.of_eq fun _ => rfl

/-- The inverse scale is computable in the precision. -/
private theorem normalCoarseScaleInv_computable :
    Computable normalCoarseScaleInv := by
  have hsub : Computable (fun k : ℕ => k - 1) :=
    Computable₂.comp Primrec.nat_sub.to_comp
      Computable.id (Computable.const 1)
  have hpow := computable_rational_dyadic_unit.comp hsub
  have h := computable₂_ratMul.comp
    (Computable.const (2 : ℚ)) hpow
  exact h.of_eq fun _ => rfl

/-- The scale and inverse scale multiply to one. -/
private theorem normalCoarseScale_mul_inv (k : ℕ) :
    (normalCoarseScale k : ℝ) *
      (normalCoarseScaleInv k : ℝ) = 1 := by
  have hp : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  simp only [normalCoarseScale, normalCoarseScaleInv]
  push_cast
  field_simp

/-- At precision k the scale times the dyadic radius is one quarter. -/
private theorem normalCoarseScale_radius (k : ℕ)
    (hk : 1 ≤ k) :
    (normalCoarseScale k : ℝ) * dyadicRadius k = 1 / 4 := by
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hpow : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  rw [hk']
  simp only [normalCoarseScale, dyadicRadius]
  push_cast
  rw [pow_succ]
  simp only [one_div, inv_pow]
  field_simp [hpow]
  ring

/-- At the preceding annular radius the scaled radius is one half. -/
private theorem normalCoarseScale_radius_pred (k : ℕ)
    (hk : 1 ≤ k) :
    (normalCoarseScale k : ℝ) * dyadicRadius (k - 1) = 1 / 2 := by
  have hrad : dyadicRadius (k - 1) =
      2 * dyadicRadius k := by
    have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
    calc
      dyadicRadius (k - 1) =
          2 * dyadicRadius (k - 1 + 1) := by
            simp [dyadicRadius, pow_succ]
            ring
      _ = 2 * dyadicRadius k := by rw [hk']
  rw [hrad]
  calc
    (normalCoarseScale k : ℝ) * (2 * dyadicRadius k) =
        2 * ((normalCoarseScale k : ℝ) * dyadicRadius k) := by ring
    _ = 2 * (1 / 4 : ℝ) := by rw [normalCoarseScale_radius k hk]
    _ = 1 / 2 := by norm_num

/-- Scaling the precision-three grid back to the original plane
gives a valid precision-k rational centre. -/
private theorem normalCoarseScaleInv_radius_three (k : ℕ)
    (hk : 1 ≤ k) :
    (normalCoarseScaleInv k : ℝ) * dyadicRadius 3 =
      dyadicRadius (k + 1) := by
  have hk' : k = (k - 1) + 1 := by omega
  rw [hk']
  simp only [normalCoarseScaleInv, dyadicRadius]
  push_cast
  simp only [pow_succ, inv_pow]
  field_simp

/-- Multiplication by a real scalar scales Euclidean distance by
its absolute value. -/
private theorem normalCoarse_dist_smul (c : ℝ)
    (x y : PlanePoint) :
    dist (c • x) (c • y) = |c| * dist x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_eq_abs, dist_eq_norm]

/-- Rational Euclidean realization commutes with scalar
multiplication by a rational. -/
private theorem normalCoarse_rationalPoint_smul
    (q : Fin 2 → ℚ) (c : ℚ) :
    rationalEuclideanPoint (fun j => q j * c) =
      (c : ℝ) • rationalEuclideanPoint q := by
  apply PiLp.ext
  intro j
  simp [rationalEuclideanPoint]
  ring

/-- A scaled fine grid of z lies in the unit ball around the
scaled point w whenever z and w satisfy the coarse separation
hypothesis. -/
private theorem normalCoarse_scaled_grid_nearby
    (z w : PlanePoint) (r k : ℕ)
    (hk : 1 ≤ k) (hkr : k ≤ r)
    (hzw : dist z w < dyadicRadius (k - 1)) :
    rationalEuclideanPoint
        (fun j => realDyadicGrid z r j * normalCoarseScale k) ∈
      Metric.ball ((normalCoarseScale k : ℝ) • w)
        (dyadicRadius 0) := by
  have hscale : 0 < (normalCoarseScale k : ℝ) := by
    have hrat : (0 : ℚ) < normalCoarseScale k := by
      unfold normalCoarseScale
      positivity
    exact_mod_cast hrat
  have hrad : dyadicRadius r ≤ dyadicRadius k :=
    dyadicRadius_antitone hkr
  have hgrid := realDyadicGrid_dist_le z r
  have hbase :
      dist (rationalEuclideanPoint (realDyadicGrid z r)) w ≤
        Real.sqrt 2 * dyadicRadius r +
          dyadicRadius (k - 1) := by
    calc
      _ ≤ dist (rationalEuclideanPoint (realDyadicGrid z r)) z +
          dist z w := dist_triangle _ _ _
      _ ≤ _ := add_le_add hgrid hzw.le
  have hscaled :
      dist
          ((normalCoarseScale k : ℝ) •
            rationalEuclideanPoint (realDyadicGrid z r))
          ((normalCoarseScale k : ℝ) • w) =
        (normalCoarseScale k : ℝ) *
          dist (rationalEuclideanPoint (realDyadicGrid z r)) w := by
    rw [normalCoarse_dist_smul, abs_of_pos hscale]
  have hbound :
      (normalCoarseScale k : ℝ) *
          dist (rationalEuclideanPoint (realDyadicGrid z r)) w < 1 := by
    calc
      _ ≤ (normalCoarseScale k : ℝ) *
          (Real.sqrt 2 * dyadicRadius r +
            dyadicRadius (k - 1)) :=
        mul_le_mul_of_nonneg_left hbase hscale.le
      _ ≤ (normalCoarseScale k : ℝ) *
          (Real.sqrt 2 * dyadicRadius k +
            dyadicRadius (k - 1)) := by
        apply mul_le_mul_of_nonneg_left
        · exact add_le_add
            (mul_le_mul_of_nonneg_left hrad (by positivity))
            le_rfl
        · exact hscale.le
      _ = Real.sqrt 2 / 4 + 1 / 2 := by
        calc
          _ = Real.sqrt 2 *
                ((normalCoarseScale k : ℝ) * dyadicRadius k) +
              (normalCoarseScale k : ℝ) *
                dyadicRadius (k - 1) := by ring
          _ = Real.sqrt 2 / 4 + 1 / 2 := by
            rw [normalCoarseScale_radius k hk,
              normalCoarseScale_radius_pred k hk]
            ring
      _ < 1 := by
        have hs : Real.sqrt 2 < 2 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        linarith
  have hpoint :
      rationalEuclideanPoint
          (fun j => realDyadicGrid z r j * normalCoarseScale k) =
        (normalCoarseScale k : ℝ) •
          rationalEuclideanPoint (realDyadicGrid z r) :=
    normalCoarse_rationalPoint_smul _ _
  rw [hpoint, Metric.mem_ball, hscaled]
  simpa [dyadicRadius] using hbound

/-- The inverse-scaled precision-three grid of the scaled point is
within the precision-k ball about the original point. -/
private theorem normalCoarse_unscaled_grid_center
    (w : PlanePoint) (k : ℕ) (hk : 1 ≤ k) :
    rationalEuclideanPoint
        (fun j =>
          realDyadicGrid ((normalCoarseScale k : ℝ) • w) 3 j *
            normalCoarseScaleInv k) ∈
      Metric.ball w (dyadicRadius k) := by
  have hscale : 0 < (normalCoarseScaleInv k : ℝ) := by
    have hrat : (0 : ℚ) < normalCoarseScaleInv k := by
      unfold normalCoarseScaleInv
      positivity
    exact_mod_cast hrat
  have hprod := normalCoarseScale_mul_inv k
  have hgrid := realDyadicGrid_dist_le
    ((normalCoarseScale k : ℝ) • w) 3
  have hpoint :
      rationalEuclideanPoint
          (fun j =>
            realDyadicGrid ((normalCoarseScale k : ℝ) • w) 3 j *
              normalCoarseScaleInv k) =
        (normalCoarseScaleInv k : ℝ) •
          rationalEuclideanPoint
            (realDyadicGrid ((normalCoarseScale k : ℝ) • w) 3) :=
    normalCoarse_rationalPoint_smul _ _
  have hcenter :
      (normalCoarseScaleInv k : ℝ) •
          ((normalCoarseScale k : ℝ) • w) = w := by
    rw [smul_smul,
      mul_comm (normalCoarseScaleInv k : ℝ)
        (normalCoarseScale k : ℝ), hprod, one_smul]
  have hdist :
      dist
          (rationalEuclideanPoint
            (fun j =>
              realDyadicGrid ((normalCoarseScale k : ℝ) • w) 3 j *
                normalCoarseScaleInv k))
          w =
        (normalCoarseScaleInv k : ℝ) *
          dist
            (rationalEuclideanPoint
              (realDyadicGrid ((normalCoarseScale k : ℝ) • w) 3))
            ((normalCoarseScale k : ℝ) • w) := by
    calc
      _ = dist
            ((normalCoarseScaleInv k : ℝ) •
              rationalEuclideanPoint
                (realDyadicGrid ((normalCoarseScale k : ℝ) • w) 3))
            ((normalCoarseScaleInv k : ℝ) •
              ((normalCoarseScale k : ℝ) • w)) := by
                rw [hpoint, hcenter]
      _ = _ := by
        rw [normalCoarse_dist_smul, abs_of_pos hscale]
  have hrad := normalCoarseScaleInv_radius_three k hk
  have hsqrt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsmall :
      Real.sqrt 2 * dyadicRadius (k + 1) <
        dyadicRadius k := by
    have hsucc :
        dyadicRadius (k + 1) =
          dyadicRadius k / 2 := by
      simp [dyadicRadius, pow_succ, div_eq_mul_inv]
    rw [hsucc]
    have hscaled :=
      mul_lt_mul_of_pos_right hsqrt (dyadicRadius_pos k)
    nlinarith only [hscaled]
  rw [Metric.mem_ball, hdist]
  calc
    (normalCoarseScaleInv k : ℝ) *
        dist
          (rationalEuclideanPoint
            (realDyadicGrid ((normalCoarseScale k : ℝ) • w) 3))
          ((normalCoarseScale k : ℝ) • w)
      ≤ (normalCoarseScaleInv k : ℝ) *
          (Real.sqrt 2 * dyadicRadius 3) :=
        mul_le_mul_of_nonneg_left hgrid hscale.le
    _ = Real.sqrt 2 * dyadicRadius (k + 1) := by
      calc
        _ = Real.sqrt 2 *
            ((normalCoarseScaleInv k : ℝ) * dyadicRadius 3) := by ring
        _ = _ := by rw [hrad]
    _ < dyadicRadius k := hsmall

/-- A rational vector scaled into the plane, with its ordinary
vector code. -/
private def normalCoarseScaleVectorCode
    (s : BitString) (k : ℕ) : BitString :=
  rationalEuclideanVectorCode 2
    (fun j => rationalEuclideanVectorDecode 2 s j *
      normalCoarseScale k)

/-- The inverse-scaled rational vector code. -/
private def normalCoarseUnscaleVectorCode
    (s : BitString) (k : ℕ) : BitString :=
  rationalEuclideanVectorCode 2
    (fun j => rationalEuclideanVectorDecode 2 s j *
      normalCoarseScaleInv k)

/-- The scaled rational vector code is computable. -/
private theorem normalCoarseScaleVectorCode_computable :
    Computable (fun p : BitString × ℕ =>
      normalCoarseScaleVectorCode p.1 p.2) := by
  have hfst : Computable (fun p : BitString × ℕ => p.1) :=
    Computable.fst
  have hsnd : Computable (fun p : BitString × ℕ => p.2) :=
    Computable.snd
  have hdecode :=
    (rationalEuclideanVectorDecode_computable 2).comp hfst
  have hscale := normalCoarseScale_computable.comp hsnd
  have hcoord : ∀ j : Fin 2, Computable
      (fun p : BitString × ℕ =>
        rationalEuclideanVectorDecode 2 p.1 j *
          normalCoarseScale p.2) := by
    intro j
    have hleft :=
      Computable.fin_app.comp hdecode (Computable.const j)
    exact computable₂_ratMul.comp hleft hscale
  have hv := computable_rational_coordinates
    (fun p : BitString × ℕ => fun j =>
      rationalEuclideanVectorDecode 2 p.1 j *
        normalCoarseScale p.2) hcoord
  have h := (rationalEuclideanVectorCode_computable 2).comp hv
  exact h.of_eq fun _ => rfl

/-- The inverse-scaled rational vector code is computable. -/
private theorem normalCoarseUnscaleVectorCode_computable :
    Computable (fun p : BitString × ℕ =>
      normalCoarseUnscaleVectorCode p.1 p.2) := by
  have hfst : Computable (fun p : BitString × ℕ => p.1) :=
    Computable.fst
  have hsnd : Computable (fun p : BitString × ℕ => p.2) :=
    Computable.snd
  have hdecode :=
    (rationalEuclideanVectorDecode_computable 2).comp hfst
  have hscale := normalCoarseScaleInv_computable.comp hsnd
  have hcoord : ∀ j : Fin 2, Computable
      (fun p : BitString × ℕ =>
        rationalEuclideanVectorDecode 2 p.1 j *
          normalCoarseScaleInv p.2) := by
    intro j
    have hleft :=
      Computable.fin_app.comp hdecode (Computable.const j)
    exact computable₂_ratMul.comp hleft hscale
  have hv := computable_rational_coordinates
    (fun p : BitString × ℕ => fun j =>
      rationalEuclideanVectorDecode 2 p.1 j *
        normalCoarseScaleInv p.2) hcoord
  have h := (rationalEuclideanVectorCode_computable 2).comp hv
  exact h.of_eq fun _ => rfl

/-- The finite choices used to move from a fine condition grid to
a coarse grid around a nearby point. -/
private abbrev NormalCoarseIndices :=
  Fin (nearbyAdviceBound 2) ×
    Fin (refinementAdviceBound 2) ×
      Fin (nearbyAdviceBound 2)

/-- The finite index set for nearby-grid choices is nonempty. -/
private theorem nearbyAdviceBound_two_pos :
    0 < nearbyAdviceBound 2 := by
  unfold nearbyAdviceBound
  exact Nat.zero_lt_succ _

/-- The finite index set for refinement choices is nonempty. -/
private theorem refinementAdviceBound_two_pos :
    0 < refinementAdviceBound 2 := by
  unfold refinementAdviceBound
  exact Nat.zero_lt_succ _

/-- The first nearby-grid, refinement, and unscaling operations
which construct a rational centre of the second point. -/
private def normalCoarseConditionFirst
    (a : NormalCoarseIndices) (q : BitString) (k : ℕ) :
    BitString :=
  let near := rationalConditionalNearbyCode 2
    (normalCoarseScaleVectorCode q k) 0 a.1.val
  let refined := rationalConditionalRefinementCode 2
    near 0 a.2.1.val
  let unscaled := normalCoarseUnscaleVectorCode refined k
  rationalConditionalNearbyCode 2 unscaled k a.2.2.val

/-- The first part of the coarse-condition transformation is
computable uniformly in its input and precision. -/
private theorem normalCoarseConditionFirst_computable
    (a : NormalCoarseIndices) :
    Computable (fun p : BitString × ℕ =>
      normalCoarseConditionFirst a p.1 p.2) := by
  have hnear := rationalConditionalNearbyCode_computable 2
  have href := rationalConditionalRefinementCode_computable 2
  have hscaleArgs :
      Computable (fun p : BitString × ℕ =>
        ((normalCoarseScaleVectorCode p.1 p.2, 0), a.1.val)) :=
    (normalCoarseScaleVectorCode_computable.pair
      (Computable.const 0)).pair (Computable.const a.1.val)
  have hnearValue :
      Computable (fun p : BitString × ℕ =>
        rationalConditionalNearbyCode 2
          (normalCoarseScaleVectorCode p.1 p.2) 0 a.1.val) := by
    have h := hnear.comp hscaleArgs
    exact h.of_eq (fun _ => rfl)
  have hrefArgs :
      Computable (fun p : BitString × ℕ =>
        ((rationalConditionalNearbyCode 2
          (normalCoarseScaleVectorCode p.1 p.2) 0 a.1.val, 0),
          a.2.1.val)) :=
    (hnearValue.pair (Computable.const 0)).pair
      (Computable.const a.2.1.val)
  have hrefValue :
      Computable (fun p : BitString × ℕ =>
        rationalConditionalRefinementCode 2
          (rationalConditionalNearbyCode 2
            (normalCoarseScaleVectorCode p.1 p.2) 0 a.1.val)
          0 a.2.1.val) := by
    have h := href.comp hrefArgs
    exact h.of_eq (fun _ => rfl)
  have hsnd : Computable (fun p : BitString × ℕ => p.2) :=
    Computable.snd
  have hunscaleArgs :
      Computable (fun p : BitString × ℕ =>
        (rationalConditionalRefinementCode 2
          (rationalConditionalNearbyCode 2
            (normalCoarseScaleVectorCode p.1 p.2) 0 a.1.val)
          0 a.2.1.val, p.2)) :=
    hrefValue.pair hsnd
  have hunscaleValue :
      Computable (fun p : BitString × ℕ =>
        normalCoarseUnscaleVectorCode
          (rationalConditionalRefinementCode 2
            (rationalConditionalNearbyCode 2
              (normalCoarseScaleVectorCode p.1 p.2) 0 a.1.val)
            0 a.2.1.val) p.2) := by
    have h := normalCoarseUnscaleVectorCode_computable.comp
      hunscaleArgs
    exact h.of_eq (fun _ => rfl)
  have hlastArgs :
      Computable (fun p : BitString × ℕ =>
        ((normalCoarseUnscaleVectorCode
            (rationalConditionalRefinementCode 2
              (rationalConditionalNearbyCode 2
                (normalCoarseScaleVectorCode p.1 p.2) 0 a.1.val)
              0 a.2.1.val) p.2, p.2), a.2.2.val)) :=
    (hunscaleValue.pair hsnd).pair
      (Computable.const a.2.2.val)
  have h := hnear.comp hlastArgs
  exact h.of_eq (fun p => by
    dsimp only [normalCoarseConditionFirst])

/-- The full transformation retains the original finite advice
word and replaces only the rational condition centre. -/
private def normalCoarseConditionTransform
    (a : NormalCoarseIndices) (p : BitString × ℕ) : BitString :=
  pairCode
    (normalCoarseConditionFirst a
      (decodeFirst p.1) (Nat.unpair p.2).2)
    (decodeSecond p.1)

/-- The finite condition transformation is computable. -/
private theorem normalCoarseConditionTransform_computable
    (a : NormalCoarseIndices) :
    Computable (normalCoarseConditionTransform a) := by
  have hfst : Computable (fun p : BitString × ℕ => p.1) :=
    Computable.fst
  have hsnd : Computable (fun p : BitString × ℕ => p.2) :=
    Computable.snd
  have hunpair :=
    Primrec.unpair.to_comp.comp hsnd
  have hprecision := Computable.snd.comp hunpair
  have hfirst :=
    (normalCoarseConditionFirst_computable a).comp
      ((decodeFirst_computable.comp hfst).pair hprecision)
  have hsecond := decodeSecond_computable.comp hfst
  have h := pairCode_computable.comp (hfirst.pair hsecond)
  exact h.of_eq fun _ => rfl

/-- The two-dimensional dyadic-grid shift is three. -/
private theorem normalCoarseGridShift_two :
    dyadicGridShift 2 = 3 := by
  norm_num [dyadicGridShift]

/-- A fine signed grid of z determines, with finitely many choices,
the canonical coarse grid of w whenever the two points are within
the preceding dyadic radius. -/
private theorem normalCoarseConditionTransform_exists
    (z w : PlanePoint) (r k : ℕ)
    (hk : 1 ≤ k) (hkr : k ≤ r)
    (hzw : dist z w < dyadicRadius (k - 1))
    (σ : BitString) :
    ∃ a : NormalCoarseIndices,
      normalCoarseConditionTransform a
        (pairCode
          (rationalEuclideanVectorCode 2 (realDyadicGrid z r)) σ,
          Nat.pair r k) =
        pairCode
          (rationalEuclideanVectorCode 2 (realDyadicGrid w k)) σ := by
  let scaledW : PlanePoint := (normalCoarseScale k : ℝ) • w
  let pscaled : Fin 2 → ℚ :=
    fun j => realDyadicGrid z r j * normalCoarseScale k
  have hscaled :
      rationalEuclideanPoint pscaled ∈
        Metric.ball scaledW (dyadicRadius 0) := by
    simpa only [scaledW, pscaled] using
      normalCoarse_scaled_grid_nearby z w r k hk hkr hzw
  obtain ⟨aNear, haNear, hNear⟩ :=
    rationalConditionalNearbyCode_exists scaledW pscaled 0 hscaled
  obtain ⟨aRef, haRef, hRef⟩ :=
    rationalConditionalRefinementCode_exists scaledW 0
  have hscaleCode :
      normalCoarseScaleVectorCode
          (rationalEuclideanVectorCode 2 (realDyadicGrid z r)) k =
        rationalEuclideanVectorCode 2 pscaled := by
    simp [normalCoarseScaleVectorCode, pscaled]
  have hnearCode :
      rationalConditionalNearbyCode 2
          (normalCoarseScaleVectorCode
            (rationalEuclideanVectorCode 2 (realDyadicGrid z r)) k)
          0 aNear =
        rationalEuclideanVectorCode 2
          (realDyadicGrid scaledW 0) := by
    rw [hscaleCode]
    exact hNear
  have hshift : 0 + dyadicGridShift 2 = 3 := by
    simp only [normalCoarseGridShift_two, zero_add]
  have hrefCode :
      rationalConditionalRefinementCode 2
          (rationalConditionalNearbyCode 2
            (normalCoarseScaleVectorCode
              (rationalEuclideanVectorCode 2 (realDyadicGrid z r)) k)
            0 aNear)
          0 aRef =
        rationalEuclideanVectorCode 2 (realDyadicGrid scaledW 3) := by
    rw [hnearCode]
    simpa only [hshift] using hRef
  let qPrime : Fin 2 → ℚ :=
    fun j => realDyadicGrid scaledW 3 j * normalCoarseScaleInv k
  have hqPrime :
      rationalEuclideanPoint qPrime ∈
        Metric.ball w (dyadicRadius k) := by
    simpa [qPrime, scaledW] using
      normalCoarse_unscaled_grid_center w k hk
  obtain ⟨aLast, haLast, hLast⟩ :=
    rationalConditionalNearbyCode_exists w qPrime k hqPrime
  let iNear : Fin (nearbyAdviceBound 2) := ⟨aNear, haNear⟩
  let iRef : Fin (refinementAdviceBound 2) := ⟨aRef, haRef⟩
  let iLast : Fin (nearbyAdviceBound 2) := ⟨aLast, haLast⟩
  refine ⟨(iNear, iRef, iLast), ?_⟩
  simp only [normalCoarseConditionTransform, Nat.unpair_pair,
    decodeFirst_pairCode, decodeSecond_pairCode]
  simp only [normalCoarseConditionFirst, iNear, iRef, iLast]
  rw [hrefCode]
  simp only [normalCoarseUnscaleVectorCode,
    rationalEuclideanVectorDecode_code]
  exact congrArg (fun s : BitString => pairCode s σ) hLast

/-- The logarithmic cost of pairing two precision indices bounded
by r is at most four logarithms of r+2. -/
private theorem normalCoarse_pair_log_bound
    (r k : ℕ) (hkr : k ≤ r) :
    2 * Real.logb 2 ((Nat.pair r k : ℝ) + 1) ≤
      4 * Real.logb 2 ((r : ℝ) + 2) := by
  have hmax : max r k = r := max_eq_left hkr
  have hpair := Nat.pair_lt_max_add_one_sq r k
  have hpairNat : Nat.pair r k + 1 ≤ (r + 1) ^ 2 := by
    rw [hmax] at hpair
    omega
  have hpairReal :
      (Nat.pair r k : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
    exact_mod_cast hpairNat
  have hpow :
      ((r : ℝ) + 1) ^ 2 ≤ ((r : ℝ) + 2) ^ 2 := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity) (hpairReal.trans hpow)
  calc
    2 * Real.logb 2 ((Nat.pair r k : ℝ) + 1) ≤
        2 * Real.logb 2 (((r : ℝ) + 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = 4 * Real.logb 2 ((r : ℝ) + 2) := by
      rw [Real.logb_pow]
      ring

/-- Coarse condition transfer for nearby planar points. The constant
is chosen before the advice, precision, coarse scale, and competing
point. The condition string remains an ordinary finite condition of
the same fixed oracle machine.

Lutz–Stull (2018), MFCS Lemma 9, and Lutz–Lutz (2018), Theorem 3,
conditional grid coding. -/
theorem advisedConditionalPrecision_coarse_transfer
    (B : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (σ : BitString) (r k : ℕ) (z w : PlanePoint),
        1 ≤ k → k ≤ r →
        dist z w < dyadicRadius (k - 1) →
        (advisedConditionalPrecisionComplexityNat
          2 2 (by norm_num) (by norm_num)
          B w z r r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by norm_num) (by norm_num)
          B w w r k σ : ℝ) +
          D * Real.logb 2 ((r : ℝ) + 2) + D := by
  let : Nonempty NormalCoarseIndices :=
    ⟨(⟨0, nearbyAdviceBound_two_pos⟩,
      ⟨0, refinementAdviceBound_two_pos⟩,
      ⟨0, nearbyAdviceBound_two_pos⟩)⟩
  obtain ⟨cGrid, hGrid⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 2 (by norm_num) (by norm_num) B
  obtain ⟨cTransform, hTransform⟩ :=
    oracle_condition_precision_finite_cost B
      (fun a : NormalCoarseIndices =>
        normalCoarseConditionTransform a)
      normalCoarseConditionTransform_computable
  let D : ℝ := 2 * |cGrid| + |cTransform| + 4
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨D, hD, ?_⟩
  intro σ r k z w hk hkr hzw
  let U := rationalEuclideanVectorCode 2 (realDyadicGrid w r)
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid z r)
  let W := rationalEuclideanVectorCode 2 (realDyadicGrid w k)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith)
  have hleft :
      (advisedConditionalPrecisionComplexityNat
        2 2 (by norm_num) (by norm_num) B w z r r σ : ℝ) ≤
        (oraclePrefixComplexityNat B U (pairCode V σ) : ℝ) +
          cGrid * L + cGrid := by
    have hh := (hGrid σ w z r r).1
    simpa [U, V, L] using hh
  obtain ⟨a, ha⟩ :=
    normalCoarseConditionTransform_exists z w r k hk hkr hzw σ
  have htransform :=
    hTransform a U (pairCode V σ) (Nat.pair r k)
  have htransform' :
      (oraclePrefixComplexityNat B U (pairCode V σ) : ℝ) ≤
        (oraclePrefixComplexityNat B U (pairCode W σ) : ℝ) +
          2 * Real.logb 2 ((Nat.pair r k : ℝ) + 1) +
          cTransform := by
    have hrew :
        normalCoarseConditionTransform a
          (pairCode V σ, Nat.pair r k) = pairCode W σ := by
      simpa [V, W] using ha
    rw [hrew] at htransform
    simpa [U] using htransform
  have hright :
      (oraclePrefixComplexityNat B U (pairCode W σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by norm_num) (by norm_num) B w w r k σ : ℝ) +
          cGrid * L + cGrid := by
    have hh := (hGrid σ w w r k).2
    simpa [U, W, L, max_eq_left hkr] using hh
  have hpair := normalCoarse_pair_log_bound r k hkr
  have hpair' :
      2 * Real.logb 2 ((Nat.pair r k : ℝ) + 1) ≤ 4 * L := by
    simpa [L] using hpair
  have hraw :
      (advisedConditionalPrecisionComplexityNat
        2 2 (by norm_num) (by norm_num) B w z r r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by norm_num) (by norm_num) B w w r k σ : ℝ) +
          (2 * cGrid + 4) * L + (2 * cGrid + cTransform) := by
    dsimp only [L] at hleft hright
    linarith only [hleft, htransform', hright, hpair']
  have hcoeff : 2 * cGrid + 4 ≤ D := by
    dsimp [D]
    linarith [le_abs_self cGrid, abs_nonneg cTransform]
  have hconst : 2 * cGrid + cTransform ≤ D := by
    dsimp [D]
    linarith [le_abs_self cGrid, le_abs_self cTransform]
  have hscaled := mul_le_mul_of_nonneg_right hcoeff hL
  change
    (advisedConditionalPrecisionComplexityNat
      2 2 (by norm_num) (by norm_num) B w z r r σ : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        2 2 (by norm_num) (by norm_num) B w w r k σ : ℝ) +
        D * L + D
  dsimp only [L] at hraw hscaled
  linarith only [hraw, hscaled, hconst]

end

end Kolmogorov.PointToSet

