/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ComparisonPinChords
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Oracle.LiteralLength

/-!
# Finite-cap competitor coding for the endpoint of Fiedler–Stull Lemma 42

Starting with just a capped name and a short literal payload, construct a
comparison-circle candidate. If the pin error times the chord length is
small enough, an exact competitor costs at most the cap height plus the
payload length and logarithmic overhead. The quantifiers permit the choice
of the payload after the name has been chosen.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem comparisonPin_literal (A : Set ℕ)
    (f : (Fin 2 → ℚ) × BitString → (Fin 2 → ℚ)) (hf : Computable f) :
    ∃ D : ℝ, ∀ (Y : Fin 2 → ℚ) (w σ : BitString),
      (oraclePrefixComplexityNat A (rationalEuclideanVectorCode 2 (f (Y,w))) σ : ℝ) ≤
      (oraclePrefixComplexityNat A (rationalEuclideanVectorCode 2 Y) σ : ℝ) + w.length +
        2*Real.logb 2 ((w.length:ℝ)+1) + D := by
  let g : BitString → BitString := fun p => rationalEuclideanVectorCode 2
    (f (rationalEuclideanVectorDecode 2 (decodeFirst p), decodeSecond p))
  have hg : Computable g := (rationalEuclideanVectorCode_computable 2).comp
    (hf.comp (((rationalEuclideanVectorDecode_computable 2).comp decodeFirst_computable).pair
      decodeSecond_computable))
  obtain ⟨c,hm⟩ := oracle_output_map_le A g hg
  obtain ⟨a,ha⟩ := oracle_chain_upper A
  obtain ⟨b,hb⟩ := oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨c+(a:ℝ)+b,?_⟩
  intro Y w σ
  let v := rationalEuclideanVectorCode 2 Y
  let k := Kolmogorov.prefixCondComplexityContext σ v (oraclePrefixComplexityNat A v σ)
  have h₁ : (oraclePrefixComplexityNat A (pairCode v w) σ : ENat) ≤
      (oraclePrefixComplexityNat A v σ : ENat) + (oraclePrefixComplexityNat A w k : ENat) + a := by
    rw [oraclePrefixComplexity_coe, oraclePrefixComplexity_coe, oraclePrefixComplexity_coe]
    exact ha σ v w
  have h₂ : oraclePrefixComplexityNat A (pairCode v w) σ ≤
      oraclePrefixComplexityNat A v σ + oraclePrefixComplexityNat A w k + a :=
    ENat.natCast_le_natCast.mp (by simpa only [Nat.cast_add] using h₁)
  have h₃ := hm (pairCode v w) σ
  simp only [g, decodeFirst_pairCode, decodeSecond_pairCode, v, rationalEuclideanVectorDecode_code] at h₃
  have h₄ : oraclePrefixComplexityNat A (rationalEuclideanVectorCode 2 (f (Y,w))) σ ≤
      oraclePrefixComplexityNat A v σ + oraclePrefixComplexityNat A w k + a + c :=
    h₃.trans (Nat.add_le_add_right h₂ c)
  have h₅ : (oraclePrefixComplexityNat A (rationalEuclideanVectorCode 2 (f (Y,w))) σ : ℝ) ≤
      (oraclePrefixComplexityNat A v σ : ℝ) + (oraclePrefixComplexityNat A w k : ℝ) + a + c := by
    exact_mod_cast h₄
  dsimp only [v] at h₅
  linarith only [h₅,hb w k]

/-- A low-cap name and a literal comparison-circle payload give an exact
competitor with cost bounded by the height plus the payload. This upper
bound for Fiedler–Stull Lemma 42 preserves the approximate chord depth. -/
theorem comparisonPin_capCompetitor (A : Set ℕ) (y : PlanePoint) (M : ℝ)
    (f : (Fin 2 → ℚ) × BitString → (Fin 2 → ℚ)) (hf : Computable f) :
    ∃ C : ℝ, ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ, ∃ Y : Fin 2 → ℚ,
      dist (rationalEuclideanPoint Y) y < dyadicRadius r ∧
      ∀ (x u : PlanePoint) (w : BitString), w.length ≤ r →
        let V := rationalEuclideanPoint Y
        let p := rationalEuclideanPoint (f (Y,w))
        0 < dist x V → dist u p = dist u V →
        2 * dist x u * dist V p ≤ (M * dyadicRadius r) * dist x V →
        ∃ z : PlanePoint, dist x z = dist x y ∧ dist p z < (M+1)*dyadicRadius r ∧
          |dist y z - dist V p| < (M+2)*dyadicRadius r ∧
          (advisedPrecisionComplexityNat 2 A z r (advisedCapAdvice 2 (by decide) A y η r) : ℝ) ≤
            η*(r:ℝ) + w.length + C*Real.logb 2 ((r:ℝ)+2)+C := by
  obtain ⟨D,hD⟩ := comparisonPin_circleCode A M
  obtain ⟨b,hb⟩ := comparisonPin_literal A f hf
  obtain ⟨J,hJ,hm⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  refine ⟨|D|+J+|b|+2,?_⟩
  intro η hη r
  let σ := advisedCapAdvice 2 (by decide) A y η r
  obtain ⟨i,hi,hcost⟩ := lineEnumeration_advised_center_attained 2 A y r σ
  let Y := ((@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0)
  have hcenter : (euclideanPresentation 2).ι i = rationalEuclideanPoint Y :=
    euclideanPresentation_center_rationalVector 2 i
  have hY : dist (rationalEuclideanPoint Y) y < dyadicRadius r := hcenter ▸ hi
  have hcode : natBits (euclideanCanonicalIndex 2 i) = rationalEuclideanVectorCode 2 Y := rfl
  rw [hcode] at hcost
  have hprofile := (abs_le.mp ((hm η hη r).2 r le_rfl)).2
  change (advisedPrecisionComplexityNat 2 A y r σ : ℝ) - _ ≤ _ at hprofile
  rw [hcost] at hprofile
  refine ⟨Y,hY,?_⟩
  intro x u w hw
  dsimp only
  intro hpos hc hprod
  obtain ⟨z,hz,hnear,hd,hK⟩ := hD x u y (rationalEuclideanPoint Y) (f (Y,w)) r hpos hY hc hprod
  refine ⟨z,hz,hnear,hd,?_⟩
  have hl : Real.logb 2 ((w.length:ℝ)+1) ≤ Real.logb 2 ((r:ℝ)+2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by have : (w.length:ℝ) ≤ r := by exact_mod_cast hw
          linarith)
  have hlog : 0 ≤ Real.logb 2 ((r:ℝ)+2) := Real.logb_nonneg (by norm_num)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) r])
  have hcoef : D+J+2 ≤ |D|+J+|b|+2 := by linarith only [le_abs_self D, abs_nonneg b]
  change (advisedPrecisionComplexityNat 2 A z r σ : ℝ) ≤ _
  linarith only [hK σ,hb Y w σ,hprofile,min_le_left (η*(r:ℝ))
    (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ),
    hl,mul_le_mul_of_nonneg_right hcoef hlog,le_abs_self D,le_abs_self b]

end Kolmogorov.PointToSet
