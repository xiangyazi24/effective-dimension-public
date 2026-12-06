/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryPairComplexity
import EffectiveDimension.Products.ComplementaryConditionalDimension
import EffectiveDimension.Intersections.MixedChain
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complementary points and their dimension bounds

Every point of the closed unit cube admits a chosen coherent binary
source expansion for the complementary construction. The uniform
squared-logarithmic information bound gives the upper conditional
dimension comparison after normalization by positive precisions.
The mixed dimension chain then bounds the ordinary lower dimension
of the complementary point by the pair bound minus the source's
upper dimension.

N. Lutz, Fractal Intersections and Products via Algorithmic Dimension,
Section 6, Lemma 11, Corollaries 13 and 14, and the proof of Theorem 2.
-/

namespace Kolmogorov.PointToSet

open Filter
open Kolmogorov
open scoped Topology ENNReal Computability

noncomputable section

private theorem exists_binaryReal_eq_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    ∃ w : ℕ → Bool, binaryReal w = x := by
  obtain ⟨d, _, hd⟩ :=
    (Real.ofDigits_SurjOn (b := 2) (by norm_num)) hx
  refine ⟨fun k => decide ((d k).val = 1), ?_⟩
  rw [← hd]
  unfold binaryReal Real.ofDigits
  apply tsum_congr
  intro k
  have hk : (d k).val < 2 := (d k).isLt
  have hcases : (d k).val = 0 ∨ (d k).val = 1 := by omega
  rcases hcases with hzero | hone
  · simp [Real.ofDigitsTerm, hzero, div_eq_mul_inv]
  · simp [Real.ofDigitsTerm, hone, div_eq_mul_inv]

private def coordinateBinaryWords {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) : CoherentInterleavedWords n where
  word := interleavedPrefix hn digits
  word_length := interleavedPrefix_length hn digits
  word_isPrefix := by
    intro r s hrs
    induction hrs with
    | refl => exact List.prefix_rfl
    | @step s hrs ih =>
        exact ih.trans (interleavedPrefix_isPrefix_succ hn digits s)

private theorem coordinateBinaryWords_coordinate {n : ℕ} (hn : 0 < n)
    (digits : Fin n → ℕ → Bool) (c : Fin n) :
    coherentCoordinateWord hn (coordinateBinaryWords hn digits) c = digits c := by
  funext i
  have hprefix :
      binaryPrefix
        (coherentCoordinateWord hn (coordinateBinaryWords hn digits) c) (i + 1) =
      binaryPrefix (digits c) (i + 1) := by
    rw [← deinterleaveCoordinate_coherentWord]
    exact deinterleaveCoordinate_interleavedPrefix hn digits (i + 1) c
  have hread (w : ℕ → Bool) :
      (binaryPrefix w (i + 1)).getD i false = w i := by
    rw [List.getD_eq_getElem _ _ (by
      rw [binaryPrefix_length]
      exact Nat.lt_succ_self i)]
    simp only [binaryPrefix, List.getElem_map, List.getElem_range]
  have h := congrArg (fun s : BitString => s.getD i false) hprefix
  simpa only [hread] using h

/-- Every point of the closed unit cube is the selected source of
complementary block parameters with the prescribed oracle and ratio.
The binary representation includes endpoints and dyadic coordinates.
N. Lutz, Section 6, construction preceding Lemmas 11 and 12. -/
theorem exists_complementaryBlockParameters {n : ℕ} (hn : 0 < n)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : IsUnitCubePoint x)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    ∃ P : ComplementaryBlockParameters n,
      P.baseOracle = A ∧ P.ratio = δ ∧ complementarySourcePoint P = x := by
  classical
  have hcoords : ∀ c : Fin n, ∃ w : ℕ → Bool, binaryReal w = x c :=
    fun c => exists_binaryReal_eq_of_mem_Icc (hx c)
  obtain ⟨digits, hdigits⟩ := Classical.skolem.mp hcoords
  refine ⟨⟨hn, A, coordinateBinaryWords hn digits, δ, hδ, hδone⟩,
    rfl, rfl, ?_⟩
  change coherentInterleavedPoint hn (coordinateBinaryWords hn digits) = x
  ext c
  rw [coherentInterleavedPoint_apply, coordinateBinaryWords_coordinate]
  exact hdigits c

/-- The source point's upper dimension is no greater than its
upper conditional dimension given the complementary point. The
uniform squared-logarithmic error vanishes after division by the
precision. N. Lutz, Section 6, Corollary 14. -/
theorem complementarySource_upperDimension_le_conditional {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    (staticPointDimensions (euclideanPresentation n) P.baseOracle
      (complementarySourcePoint P)).2 ≤
      euclideanConditionalUpperDimension n n P.positive P.positive
        P.baseOracle (complementarySourcePoint P) (complementaryPoint P) := by
  obtain ⟨C, hC, hcost⟩ :=
    complementarySource_conditionalInformation_bound P
  have hshift :
      Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsquare :
      Tendsto (fun r : ℕ =>
        complementaryConditionalLog r ^ 2 / (r : ℝ))
        atTop (nhds (0 : ℝ)) := by
    have h :=
      (Real.tendsto_pow_logb_div_mul_add_atTop
        (b := (2 : ℝ)) 1 (-2) 2 (by norm_num)).comp hshift
    refine h.congr (fun r => ?_)
    simp only [complementaryConditionalLog, Function.comp_apply, one_mul]
    rw [show (r : ℝ) + 2 + -2 = (r : ℝ) by ring]
  have hreal :
      Tendsto (fun r : ℕ =>
        (C * complementaryConditionalLog r ^ 2 + C) / (r : ℝ))
        atTop (nhds (0 : ℝ)) := by
    have h := (hsquare.const_mul C).add
      (tendsto_const_div_atTop_nhds_zero_nat C)
    simp only [mul_zero, add_zero] at h
    refine h.congr (fun r => ?_)
    ring
  have hnext :
      Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have hzero :
      Tendsto (fun k : ℕ =>
        ENNReal.ofReal
          ((C * complementaryConditionalLog (k + 1) ^ 2 + C) /
            ((k + 1 : ℕ) : ℝ))) atTop (nhds (0 : ℝ≥0∞)) := by
    have h := (ENNReal.tendsto_ofReal hreal).comp hnext
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using h
  have hdyadic :
      (staticPointDimensions (euclideanPresentation n) P.baseOracle
        (complementarySourcePoint P)).2 =
      limsup (fun k : ℕ =>
        (precisionComplexityNat (euclideanPresentation n) P.baseOracle
          (complementarySourcePoint P) (dyadicRadius (k + 1)) : ℝ≥0∞) /
          ((k + 1 : ℕ) : ℝ≥0∞)) atTop := by
    rw [dimension_along_scales_upper
      (euclideanPresentation n) P.baseOracle (complementarySourcePoint P)
      dyadicRadius dyadicRadius_pos
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div]
    calc
      limsup (fun r : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n)
            P.baseOracle (complementarySourcePoint P) (dyadicRadius r))
          atTop =
        limsup (fun k : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation n)
            P.baseOracle (complementarySourcePoint P)
            (dyadicRadius (k + 1))) atTop :=
        (limsup_nat_add _ 1).symm
      _ = _ := by
        congr 1
        funext k
        rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
          (euclideanPresentation n) P.baseOracle
          (complementarySourcePoint P) (k + 1) (by omega)]
        have hrpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        simp only [ENNReal.ofReal_div_of_pos hrpos, ENNReal.ofReal_natCast]
  have hAt (k : ℕ) :
      (precisionComplexityNat (euclideanPresentation n) P.baseOracle
        (complementarySourcePoint P) (dyadicRadius (k + 1)) : ℝ≥0∞) /
        ((k + 1 : ℕ) : ℝ≥0∞) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
        (k + 1) (k + 1) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) +
      ENNReal.ofReal
        ((C * complementaryConditionalLog (k + 1) ^ 2 + C) /
          ((k + 1 : ℕ) : ℝ)) := by
    have hrpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiv :
        (precisionComplexityNat (euclideanPresentation n) P.baseOracle
          (complementarySourcePoint P) (dyadicRadius (k + 1)) : ℝ) /
          ((k + 1 : ℕ) : ℝ) ≤
        (conditionalPrecisionComplexityNat n n P.positive P.positive
          P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
          (k + 1) (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) +
        (C * complementaryConditionalLog (k + 1) ^ 2 + C) /
          ((k + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ ((conditionalPrecisionComplexityNat n n P.positive P.positive
              P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
              (k + 1) (k + 1) : ℝ) +
              C * complementaryConditionalLog (k + 1) ^ 2 + C) /
              ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hcost (k + 1) (by omega)) hrpos.le
        _ = _ := by ring
    have hnormalized :=
      (ENNReal.ofReal_le_ofReal hdiv).trans ENNReal.ofReal_add_le
    simpa only [ENNReal.ofReal_div_of_pos hrpos,
      ENNReal.ofReal_natCast] using hnormalized
  rw [hdyadic, euclideanConditionalUpperDimension]
  calc
    _ ≤ limsup (fun k : ℕ =>
        (conditionalPrecisionComplexityNat n n P.positive P.positive
          P.baseOracle (complementarySourcePoint P) (complementaryPoint P)
          (k + 1) (k + 1) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal
          ((C * complementaryConditionalLog (k + 1) ^ 2 + C) /
            ((k + 1 : ℕ) : ℝ))) atTop :=
      limsup_le_limsup (Eventually.of_forall hAt)
        (by isBoundedDefault) (by isBoundedDefault)
    _ = _ := ENNReal.limsup_add_of_right_tendsto_zero hzero _

/-- The complementary point's ordinary lower dimension is bounded by
its pair-dimension upper bound minus the source's upper dimension.
N. Lutz, Section 6, Lemma 11 and Corollaries 13 and 14. -/
theorem complementaryPoint_lowerDimension_le_sourceUpperComplement
    {n : ℕ} (P : ComplementaryBlockParameters n) :
    (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ)
      (complementaryPoint P)).1.toReal ≤
      (n : ℝ) + 2 * P.ratio * (n : ℝ) -
        (staticPointDimensions (euclideanPresentation n) P.baseOracle
          (complementarySourcePoint P)).2.toReal := by
  have hOracle := complementaryPoint_lowerDimension_chain P
  have hSource := complementarySource_upperDimension_le_conditional P
  have hMixed := euclideanProduct_pointwise_chain_mixed_lower_right
    n n P.positive P.positive P.baseOracle
    (complementarySourcePoint P) (complementaryPoint P)
  have hSum := (add_le_add (hOracle.1.trans hOracle.2) hSource).trans hMixed
  have hBound := hSum.trans (complementaryPair_pointDimensions P).2
  have hPairFinite :
      (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P)
          (complementaryPoint P))).2 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : ((n + n : ℕ) : ℝ≥0∞) ≠ ⊤)
      (euclidean_upper_relative_dimension_le_ambient (n + n) P.baseOracle
        (euclideanAppend (complementarySourcePoint P) (complementaryPoint P)))
  have hConditionalBound :
      euclideanConditionalUpperDimension n n P.positive P.positive
        P.baseOracle (complementarySourcePoint P) (complementaryPoint P) ≤
      (staticPointDimensions (euclideanPresentation (n + n)) P.baseOracle
        (euclideanAppend (complementarySourcePoint P)
          (complementaryPoint P))).2 := by
    calc
      _ = 0 + euclideanConditionalUpperDimension n n P.positive P.positive
          P.baseOracle (complementarySourcePoint P) (complementaryPoint P) :=
        (zero_add _).symm
      _ ≤ (staticPointDimensions (euclideanPresentation n) P.baseOracle
          (complementaryPoint P)).1 +
          euclideanConditionalUpperDimension n n P.positive P.positive
            P.baseOracle (complementarySourcePoint P) (complementaryPoint P) :=
        add_le_add zero_le le_rfl
      _ ≤ _ := hMixed
  have hConditionalFinite :=
    ne_top_of_le_ne_top hPairFinite hConditionalBound
  have hSourceFinite := ne_top_of_le_ne_top hConditionalFinite hSource
  have hPointFinite :
      (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ)
        (complementaryPoint P)).1 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : (n : ℝ≥0∞) ≠ ⊤)
      ((euclidean_lower_relative_dimension_le_upper
        n (∅ : Set ℕ) (complementaryPoint P)).trans
        (euclidean_upper_relative_dimension_le_ambient
          n (∅ : Set ℕ) (complementaryPoint P)))
  have hNonneg : 0 ≤ (n : ℝ) + 2 * P.ratio * (n : ℝ) := by
    have hRatio := P.ratio_pos
    positivity
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [ENNReal.toReal_add hPointFinite hSourceFinite,
    ENNReal.toReal_ofReal hNonneg] at hReal
  linarith only [hReal]

/-- Every point of the closed unit cube admits a complementary point
whose pair dimensions satisfy the prescribed band, whose ordinary
lower dimension is preserved at the base oracle, and whose conditioning
does not lower the source's upper dimension. Its ordinary lower
dimension is at most the pair upper bound minus the source upper
dimension. N. Lutz, Section 6, Lemma 11, Corollaries 13 and 14, and
the proof of Theorem 2. -/
theorem exists_complementaryPoint_dimensions {n : ℕ} (hn : 0 < n)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : IsUnitCubePoint x)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    ∃ y : EuclideanSpace ℝ (Fin n), IsUnitCubePoint y ∧
      ENNReal.ofReal ((n : ℝ) - δ * (n : ℝ)) ≤
        (staticPointDimensions (euclideanPresentation (n + n)) A
          (euclideanAppend x y)).1 ∧
      (staticPointDimensions (euclideanPresentation (n + n)) A
        (euclideanAppend x y)).2 ≤
        ENNReal.ofReal ((n : ℝ) + 2 * δ * (n : ℝ)) ∧
      (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) y).1 ≤
        (staticPointDimensions (euclideanPresentation n) A y).1 ∧
      (staticPointDimensions (euclideanPresentation n) A x).2 ≤
        euclideanConditionalUpperDimension n n hn hn A x y ∧
      (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) y).1.toReal ≤
        (n : ℝ) + 2 * δ * (n : ℝ) -
          (staticPointDimensions (euclideanPresentation n) A x).2.toReal := by
  obtain ⟨P, hOracle, hRatio, hSource⟩ :=
    exists_complementaryBlockParameters hn A x hx δ hδ hδone
  refine ⟨complementaryPoint P, complementaryPoint_mem_unitCube P,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hOracle, hRatio, hSource] using
      (complementaryPair_pointDimensions P).1
  · simpa only [hOracle, hRatio, hSource] using
      (complementaryPair_pointDimensions P).2
  · have h := complementaryPoint_lowerDimension_chain P
    simpa only [hOracle] using h.1.trans h.2
  · simpa only [hOracle, hSource] using
      complementarySource_upperDimension_le_conditional P
  · simpa only [hOracle, hRatio, hSource] using
      complementaryPoint_lowerDimension_le_sourceUpperComplement P

end

end Kolmogorov.PointToSet
