/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29Ordinary
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Chord information on a pinned circle

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, arXiv:2509.05211v2, Lemma 8,
equation (33). The chord determines the finite condition consisting of its
unit direction and the pin's scalar projection on that direction.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-- Lemma 8 at integer precision, on the domain of the chord scale in (33).
The constant works for all competitors on the fixed circle about `x` through
`y`. The projection-direction conditional term uses the empty oracle. -/
theorem cholak_lemma8_subunit_chord (A : Set ℕ) (x y : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : PlanePoint) (r : ℕ)
      (hyz : y ≠ z) (_ : dist x y = dist x z)
      (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z),
      let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
      let e := pinnedChordDirection y z
      let p := euclideanAppend (euclideanOne (projectionScalar e x)) e
      (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius t) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y (r - t) r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x p
          (r - t) (r - t) : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc, h⟩ := pinnedLemma29_at_points_ordinary A x y
  obtain ⟨a, ha⟩ := ordinaryConditional_le_emptyAdvice 2 2 (by decide) (by decide) A
  obtain ⟨b, hb⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  refine ⟨c + (a : ℝ) + b, add_nonneg (add_nonneg hc (Nat.cast_nonneg a)) (Nat.cast_nonneg b), ?_⟩
  intro z r hyz hcircle hsmall hr t e p
  have hCircle := h z [] r hyz hcircle hsmall hr
  change (advisedPrecisionComplexityNat 2 A y t [] : ℝ) +
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y
        (r - t) r [] : ℝ) ≤
    (advisedPrecisionComplexityNat 2 A z r [] : ℝ) +
      (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x p
        (r - t) (r - t) : ℝ) + c * Real.logb 2 ((r : ℝ) + 2) + c at hCircle
  have hy : (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius t) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A y t [] : ℝ) := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 A y t
  have hx : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y (r - t) r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y
        (r - t) r [] : ℝ) + a := by
    exact_mod_cast ha x y (r - t) r
  have hz : (advisedPrecisionComplexityNat 2 A z r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) + b := by
    exact_mod_cast hb [] z r
  have hlog := mul_nonneg (show 0 ≤ (a : ℝ) + b by positivity) (capLogScale_nonneg r)
  rw [add_mul] at hlog
  repeat rw [add_mul]
  linarith only [hCircle, hy, hx, hz, hlog]

private def unitChordRatNormal (p : (Fin 2 → ℚ) × (Fin 2 → ℚ)) : Fin 2 → ℚ :=
  ![p.2 1 - p.1 1, p.1 0 - p.2 0]

private theorem unitChordRatNormal_computable : Computable unitChordRatNormal := by
  have h₁ (j : Fin 2) : Computable (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => p.1 j) :=
    Computable.fin_app.comp Computable.fst (Computable.const j)
  have h₂ (j : Fin 2) : Computable (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => p.2 j) :=
    Computable.fin_app.comp Computable.snd (Computable.const j)
  apply computable_rational_coordinates
  intro j
  fin_cases j
  · exact (computable₂_ratSub.comp (h₂ 1) (h₁ 1)).of_eq
      (fun _ => by simp [unitChordRatNormal])
  · exact (computable₂_ratSub.comp (h₁ 0) (h₂ 0)).of_eq
      (fun _ => by simp [unitChordRatNormal])

private theorem unitChordRatNormal_real (q v : Fin 2 → ℚ) :
    rationalEuclideanPoint (unitChordRatNormal (q, v)) =
      planarRotation (rationalEuclideanPoint q - rationalEuclideanPoint v) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [unitChordRatNormal, planarRotation, PiLp.sub_apply]

private def unitChordRatCondition (q v : Fin 2 → ℚ) : Fin 3 → ℚ :=
  pinnedChordJointRational (unitChordRatNormal (q, v)) (pinnedChordRationalMidpoint q v)

private theorem unitChordRatCondition_computable :
    Computable (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => unitChordRatCondition p.1 p.2) := by
  have hPair := unitChordRatNormal_computable.pair pinnedChordRationalMidpoint_computable
  have hJoint := pinnedChordJointRational_computable.comp hPair
  exact hJoint.of_eq (fun _ => rfl)

private theorem unitChordRatCondition_near (x y z : PlanePoint)
    (heq : dist x y = dist x z) (hdist : dist y z = 1)
    (R : ℝ) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) (r : ℕ) :
    let e := pinnedChordDirection y z
    let u := euclideanAppend (euclideanOne (projectionScalar e x)) e
    dist (rationalEuclideanPoint (unitChordRatCondition (realDyadicGrid y r) (realDyadicGrid z r))) u ≤
      (14 + 4 * R) * dyadicRadius r := by
  intro e u
  have hyz : y ≠ z := by
    intro h; simp [h] at hdist
  let δ := dyadicRadius r
  let q := realDyadicGrid y r
  let v := realDyadicGrid z r
  have hδ : 0 ≤ δ := (dyadicRadius_pos r).le
  have hδ₁ : δ ≤ 1 := by
    have h := dyadicRadius_antitone (Nat.zero_le r)
    simpa [δ, dyadicRadius] using h
  have hgrid (w : PlanePoint) : dist (rationalEuclideanPoint (realDyadicGrid w r)) w ≤ 2 * δ := by
    have h := realDyadicGrid_dist_le w r
    have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have hmul := mul_le_mul_of_nonneg_right hs hδ
    norm_num at h
    exact h.trans hmul
  have hmid : ‖pinnedChordMidpoint y z‖ ≤ R := by
    have h := norm_add_le y z
    rw [pinnedChordMidpoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith only [h, hy, hz]
  have hmidQ :
      dist (rationalEuclideanPoint (pinnedChordRationalMidpoint q v)) (pinnedChordMidpoint y z) ≤
        2 * δ := by
    rw [pinnedChordRationalMidpoint_real]
    have h := pinnedChordMidpoint_stability (rationalEuclideanPoint q) (rationalEuclideanPoint v) y z
    linarith only [h, hgrid y, hgrid z]
  have heq' : e = y - z := by
    have hnorm : ‖y - z‖ = 1 := by rwa [← dist_eq_norm]
    change ‖y - z‖⁻¹ • (y - z) = _
    rw [hnorm, inv_one, one_smul]
  have hnorm : ‖rationalEuclideanPoint (unitChordRatNormal (q, v)) -
      pinnedChordPerpendicular y z‖ ≤ 4 * δ := by
    rw [unitChordRatNormal_real]
    change ‖planarRotation (rationalEuclideanPoint q - rationalEuclideanPoint v) -
      planarRotation e‖ ≤ _
    rw [← planarRotation_sub, planarRotation_norm, heq']
    have hexpand : (rationalEuclideanPoint q - rationalEuclideanPoint v) - (y - z) =
        (rationalEuclideanPoint q - y) - (rationalEuclideanPoint v - z) := by abel
    rw [hexpand]
    have h := norm_sub_le (rationalEuclideanPoint q - y) (rationalEuclideanPoint v - z)
    rw [← dist_eq_norm (rationalEuclideanPoint q) y,
      ← dist_eq_norm (rationalEuclideanPoint v) z] at h
    linarith only [h, hgrid y, hgrid z]
  have hν : 0 ≤ 4 * δ := by positivity
  have h := pinnedChordJointRational_dist x y z hyz heq R (2 * δ) (4 * δ) hν hmid
    (unitChordRatNormal (q, v)) (pinnedChordRationalMidpoint q v) hnorm hmidQ
  have hmul := mul_le_mul_of_nonneg_right (show 1 + 4 * δ ≤ 5 by linarith only [hδ₁])
    (show 0 ≤ 2 * δ by positivity)
  change dist (rationalEuclideanPoint (unitChordRatCondition q v)) u ≤ (14 + 4 * R) * δ
  change dist (rationalEuclideanPoint (unitChordRatCondition q v)) u ≤
    (1 + 4 * δ) * (2 * δ) + R * (4 * δ) + 4 * δ at h
  refine h.trans ?_
  calc
    _ ≤ 5 * (2 * δ) + R * (4 * δ) + 4 * δ := add_le_add (add_le_add hmul le_rfl) le_rfl
    _ = (14 + 4 * R) * δ := by ring

private def unitChordContextArguments (w : BitString) : (BitString × ℕ) × ℕ :=
  let v := pinnedChordContextCenters (decodeFirst w)
  let p := Nat.unpair (decodeBits (decodeSecond w))
  let a := (Nat.unpair (Nat.unpair p.2).2).1
  ((rationalEuclideanVectorCode 3 (unitChordRatCondition v.1 v.2), p.1), a)

private theorem unitChordContextArguments_computable : Computable unitChordContextArguments := by
  have hcentres := pinnedChordContextCenters_computable.comp decodeFirst_computable
  have hrat := unitChordRatCondition_computable.comp hcentres
  have hcode := (rationalEuclideanVectorCode_computable 3).comp hrat
  have hp : Computable (fun w : BitString => Nat.unpair (decodeBits (decodeSecond w))) :=
    Primrec.unpair.to_comp.comp (decodeBits_computable.comp decodeSecond_computable)
  have htail := Primrec.unpair.to_comp.comp (Computable.snd.comp hp)
  have hstencil := Primrec.unpair.to_comp.comp (Computable.snd.comp htail)
  have hargs := (hcode.pair (Computable.fst.comp hp)).pair (Computable.fst.comp hstencil)
  exact hargs.of_eq (fun _ => rfl)

private def unitChordContext (w : BitString) : BitString :=
  let p := unitChordContextArguments w
  rationalConditionalNearbyCode 3 p.1.1 p.1.2 p.2

private theorem unitChordContext_computable : Computable unitChordContext := by
  have h := (rationalConditionalNearbyCode_computable 3).comp unitChordContextArguments_computable
  exact h.of_eq (fun _ => rfl)

private theorem unitChordContext_apply (q v : Fin 2 → ℚ) (r a : ℕ) :
    unitChordContext (pairCode (pairCode (rationalEuclideanVectorCode 2 q)
        (rationalEuclideanVectorCode 2 v)) (pinnedChordAdvice r r a false false)) =
      rationalConditionalNearbyCode 3 (rationalEuclideanVectorCode 3 (unitChordRatCondition q v)) r a := by
  simp only [unitChordContext, unitChordContextArguments, pinnedChordContextCenters, decodeFirst_pairCode,
    rationalEuclideanVectorDecode_code, decodeSecond_pairCode, pinnedChordAdvice,
    natBits, decodeBits_natBits, Nat.unpair_pair]

private theorem unitChord_empty_reducible (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  change PartrecIn {charOracle A} (charOracle (∅ : Set ℕ))
  exact (ComputableIn.const (0 : ℕ)).partrecIn.of_eq (fun _ => by simp [charOracle])

/-- Lemma 8 for unit chords, where the logarithmic chord scale is zero.
The chord's known length allows direct rational reconstruction without
normalizing the approximate chord. -/
theorem cholak_lemma8_unit_chord (A : Set ℕ) (x y : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : PlanePoint) (r : ℕ), dist x y = dist x z → dist y z = 1 →
      let e := pinnedChordDirection y z
      let u := euclideanAppend (euclideanOne (projectionScalar e x)) e
      (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius 0) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x u r r : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let R : ℝ := ‖y‖ + 1
  let M : ℝ := 14 + 4 * R
  obtain ⟨N, hN⟩ := exists_nat_ge (M + 2)
  obtain ⟨d, hd, hAdvice⟩ := pinnedChordAdvice_cost A (lineMetricNearbyAdviceBound 3 N)
  obtain ⟨a, hA⟩ := oracle_two_stage_condition_map_le A unitChordContext unitChordContext_computable
  obtain ⟨b, hB⟩ := oracle_condition_map_le A (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨c, hC⟩ := oraclePrefixComplexityNat_mono_oracle_conditional ∅ A (unitChord_empty_reducible A)
  obtain ⟨f, hf, hF⟩ := conditionalGrid_mixed_equiv 2 2 (by decide) (by decide) A
  obtain ⟨g, hg, hG⟩ := conditionalGrid_mixed_equiv 2 3 (by decide) (by decide) (∅ : Set ℕ)
  obtain ⟨k, hK⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  let K₀ := precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius 0)
  let C : ℝ := 12 + d + (a : ℝ) + b + c + f + g + |k| + K₀
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro z r heq hdist e u
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid x r)
  let Y := rationalEuclideanVectorCode 2 (realDyadicGrid y r)
  let Z := rationalEuclideanVectorCode 2 (realDyadicGrid z r)
  let U := rationalEuclideanVectorCode 3 (realDyadicGrid u r)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hy : ‖y‖ ≤ R := by dsimp [R]; linarith
  have hz : ‖z‖ ≤ R := by
    have h := dist_triangle z y (0 : PlanePoint)
    rw [dist_zero_right, dist_zero_right, dist_comm z y, hdist] at h
    dsimp only [R]
    linarith only [h]
  obtain ⟨i, hi, hread⟩ := lineMetricNearbyGrid_code 3 u
    (unitChordRatCondition (realDyadicGrid y r) (realDyadicGrid z r)) M r N hN
    (unitChordRatCondition_near x y z heq hdist R hy hz r)
  let τ := pinnedChordAdvice r r i false false
  have hτ := hAdvice r r i false false le_rfl hi
  have hchain := hA X Y Z τ
  have hmap : unitChordContext (pairCode (pairCode Y Z) τ) = U := by
    dsimp only [Y, Z, U, τ]
    rw [unitChordContext_apply]
    exact hread
  rw [hmap] at hchain
  have hchain' : (oraclePrefixComplexityNat A X Y : ℝ) ≤
      (oraclePrefixComplexityNat A Z Y : ℝ) + (oraclePrefixComplexityNat A X U : ℝ) +
        (oracleComplexity A τ : ℝ) + a := by exact_mod_cast hchain
  have hz' : (oraclePrefixComplexityNat A Z Y : ℝ) ≤ (oracleComplexity A Z : ℝ) + b := by
    exact_mod_cast hB Z Y
  have hu' : (oraclePrefixComplexityNat A X U : ℝ) ≤
      (oraclePrefixComplexityNat ∅ X U : ℝ) + c := by exact_mod_cast hC X U
  have hLeft := (hF x y r r).1
  have hRight := (hG x u r r).2
  simp only [max_self] at hLeft hRight
  have hKz := (hK z r).2
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hbig : 0 ≤ (d + (a : ℝ) + b + c + |k| + K₀) * L :=
    mul_nonneg (by positivity) hL
  change (K₀ : ℝ) + _ ≤ _ + _ + C * L + C
  dsimp only [C, L, X, Y, Z, U, τ] at *
  repeat rw [add_mul] at hbig
  repeat rw [add_mul]
  linarith only [hchain', hz', hu', hLeft, hRight, hKz, hτ, hbig, le_abs_self k]

/-- Lemma 8, equation (33), for the full domain where both dyadic precisions
are nonnegative. The chord precision is the natural floor of its
negative binary logarithm, including zero for a unit chord. -/
theorem cholak_lemma8 (A : Set ℕ) (x y : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : PlanePoint) (r : ℕ),
      dist x y = dist x z → dyadicRadius r ≤ dist y z → dist y z ≤ 1 →
      let t := ⌊-Real.logb 2 (dist y z)⌋₊
      let e := pinnedChordDirection y z
      let u := euclideanAppend (euclideanOne (projectionScalar e x)) e
      (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius t) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y (r - t) r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x u
          (r - t) (r - t) : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc, hsmall⟩ := cholak_lemma8_subunit_chord A x y
  obtain ⟨d, _, hunit⟩ := cholak_lemma8_unit_chord A x y
  refine ⟨max c d, hc.trans (le_max_left _ _), ?_⟩
  intro z r hcircle hlow hhigh t e u
  have hL := capLogScale_nonneg r
  rcases lt_or_eq_of_le hhigh with hlt | hEq
  · have hne : y ≠ z := dist_pos.mp ((dyadicRadius_pos r).trans_le hlow)
    let k := pinnedChordDyadicPrecision y z hne r hlt hlow
    have hs := pinnedChordDyadicPrecision_log y z hne r hlt hlow
    have ht : t = k :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg (α := ℝ) k).trans hs.1)).2 hs
    dsimp only [e, u]
    rw [ht]
    have h := hsmall z r hne hcircle hlt hlow
    have hcoeff := mul_le_mul_of_nonneg_right (le_max_left c d) hL
    exact h.trans (add_le_add (add_le_add le_rfl hcoeff) (le_max_left c d))
  · have ht : t = 0 := by simp [t, hEq]
    dsimp only [e, u]
    rw [ht, Nat.sub_zero]
    have h := hunit z r hcircle hEq
    have hcoeff := mul_le_mul_of_nonneg_right (le_max_right c d) hL
    exact h.trans (add_le_add (add_le_add le_rfl hcoeff) (le_max_right c d))

end

end Kolmogorov.PointToSet.Cholak
