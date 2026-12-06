/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformLocalDecoder
import EffectiveDimension.Euclidean.ConditionalOutputMap

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

private theorem localDyadic_two (s : ℕ) (hs : 0 < s) :
    dyadicRadius (s-1) = 2*dyadicRadius s := by
  have h : (s-1)+1 = s := by omega
  conv_rhs => rw [← h]
  simp only [dyadicRadius,pow_succ]
  ring

private theorem localAnnulus (r a : ℕ) (d : ℝ)
    (hl : dyadicRadius r ≤ d) (ha : d < dyadicRadius a) :
    ∃ s : ℕ, a < s ∧ s ≤ r ∧ dyadicRadius s ≤ d ∧
      d < dyadicRadius (s-1) := by
  let H : ∃ u : ℕ, dyadicRadius u ≤ d := ⟨r,hl⟩
  let s := Nat.find H
  have hlow : dyadicRadius s ≤ d := Nat.find_spec H
  have hsr : s ≤ r := Nat.find_min' H hl
  have has : a < s := by
    by_contra! h
    exact (not_lt_of_ge ((dyadicRadius_antitone h).trans hlow)) ha
  have hp : s-1 < s := by omega
  have hh : ¬ dyadicRadius (s-1) ≤ d := Nat.find_min H hp
  exact ⟨s,has,hsr,hlow,lt_of_not_ge hh⟩

private theorem localFibre_near_code (A : Set ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ y : BitString) (w : PlanePoint) (r : ℕ),
      dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) w ≤ M*dyadicRadius r →
      (advisedPrecisionComplexityNat 2 A w r σ : ℝ) ≤
        (oraclePrefixComplexityNat A y σ : ℝ)+C*Real.logb 2 ((r : ℝ)+2)+C := by
  obtain ⟨c,hc⟩ := advisedPrecisionComplexityNat_le_nearby_rationalCode 2
    (by norm_num) A M
  let recode := fun y => rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 y)
  have hrec : Computable recode :=
    (rationalEuclideanVectorCode_computable 2).comp (rationalEuclideanVectorDecode_computable 2)
  obtain ⟨d,hd⟩ := oracle_output_map_le A recode hrec
  refine ⟨|c|+(d : ℝ),by positivity,?_⟩
  intro σ y w r h
  have h₁ := hc σ w (rationalEuclideanVectorDecode 2 y) r h
  have h₂ : (oraclePrefixComplexityNat A (recode y) σ : ℝ) ≤
      (oraclePrefixComplexityNat A y σ : ℝ)+(d : ℝ) := by exact_mod_cast hd y σ
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hmul := mul_le_mul_of_nonneg_right (le_abs_self c) hlog
  have hdlog := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlog
  rw [add_mul]
  dsimp only [recode] at h₂
  linarith only [h₁,h₂,hmul,hdlog,le_abs_self c]

/-- The exact-fibre competitor threshold with fractional direction
slope. It uses the same cap advice on every interior annulus; the
last two refinement bits are covered by the separate near budget. -/
def FractionalFibreCompetitorCondition
    (A : Set ℕ) (z e : PlanePoint) (slope : ℝ)
    (η θ : ℚ) (r a : ℕ) : Prop :=
  ∀ s : ℕ, a ≤ s → s + 3 ≤ r →
    ∀ w : PlanePoint,
      dist z w < dyadicRadius a →
      dyadicRadius s ≤ dist z w →
      dist z w < dyadicRadius (s - 1) →
      projectionScalar e w = projectionScalar e z →
      (η : ℝ) * (r : ℝ) +
        min ((θ : ℝ) * (r : ℝ))
          (slope * ((r - s : ℕ) : ℝ) - (θ : ℝ) * (r : ℝ)) ≤
        (advisedPrecisionComplexityNat 2 A w r
          (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ)

/-- A rational first hit below the cap budget can be corrected with
at most four cap-tolerance units divided by the fractional slope,
measured as a two-coordinate refinement cost. This supplies the
fractional separation step of Fiedler–Stull, Lemma 13. -/
theorem fractionalFibre_annularRank_bound (A : Set ℕ) (z : PlanePoint)
    (slope : ℝ) (hsl : 0 < slope)
    (θ : ℚ) (hθ : 0 < θ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ N : ℕ, 4 ≤ N ∧
      ∀ (η : ℚ) (e w : PlanePoint) (r a : ℕ) (y : BitString),
        N ≤ r → a ≤ r →
        dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) w ≤ M*dyadicRadius r →
        dist z w < dyadicRadius a →
        projectionScalar e w = projectionScalar e z →
        FractionalFibreCompetitorCondition A z e slope η θ r a →
        (oraclePrefixComplexityNat A y
          (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
          ((η : ℝ)+(θ : ℝ)/2)*(r : ℝ) →
        ∃ s : ℕ, s ≤ r ∧
          dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) z ≤
            (M+2)*dyadicRadius s ∧
          2*((r-s : ℕ):ℝ) ≤ (4*(θ : ℝ)/slope)*(r : ℝ) := by
  obtain ⟨C,_hC,hCode⟩ := localFibre_near_code A M
  have hθ' : 0 < (θ : ℝ) := by exact_mod_cast hθ
  obtain ⟨N,hN,hSmall⟩ := fibreFirstHit_annular_error_threshold C (θ : ℝ) hθ'
  obtain ⟨J,hJ⟩ := exists_nat_gt (slope / (θ : ℝ))
  refine ⟨max N J, hN.trans (le_max_left _ _), ?_⟩
  intro η e w r a y hNr har hloc hnear hproj hComp hCap
  let q := rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)
  have htri := dist_triangle q w z
  by_cases hW : dist z w < dyadicRadius r
  · refine ⟨r,le_rfl,?_,?_⟩
    · change dist q z ≤ (M+2)*dyadicRadius r
      rw [dist_comm w z] at htri
      linarith only [htri,hloc,hW,(dyadicRadius_pos r).le]
    · simp only [Nat.sub_self,Nat.cast_zero,mul_zero]
      positivity
  · obtain ⟨s,has,hsr,hlow,hhigh⟩ := localAnnulus r a (dist z w)
      (le_of_not_gt hW) hnear
    have hCodeW := hCode (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) y w r hloc
    have hsErr : C * Real.logb 2 ((r : ℝ)+2)+C < (θ : ℝ)*(r : ℝ)/2 := by
      convert hSmall r ((le_max_left _ _).trans hNr) using 1; ring
    have hscale : 2*((r-s : ℕ):ℝ) ≤ (4*(θ : ℝ)/slope)*(r : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsl]
      by_cases hfar : s + 3 ≤ r
      · have hLower := hComp s has.le hfar w hnear hlow hhigh hproj
        have hrem : slope * ((r - s : ℕ) : ℝ) < 2 * (θ : ℝ) * (r : ℝ) := by
          by_contra! hbig
          have heq : min ((θ : ℝ) * (r : ℝ))
              (slope * ((r - s : ℕ) : ℝ) - (θ : ℝ) * (r : ℝ)) =
              ((θ : ℝ) * (r : ℝ)) := min_eq_left (by linarith only [hbig])
          rw [heq] at hLower
          linarith only [hLower,hCodeW,hCap,hsErr]
        linarith only [hrem]
      · have hlast : ((r - s : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast (show r - s ≤ 2 by omega)
        have hJr : (J : ℝ) ≤ (r : ℝ) :=
          Nat.cast_le.mpr ((le_max_right _ _).trans hNr)
        have hprod : slope ≤ (r : ℝ) * (θ : ℝ) :=
          (div_le_iff₀ hθ').mp (hJ.le.trans hJr)
        have hdim := mul_le_mul_of_nonneg_right hlast hsl.le
        linarith only [hprod, hdim]
    refine ⟨s,hsr,?_,hscale⟩
    change dist q z ≤ (M+2)*dyadicRadius s
    rw [dist_comm w z] at htri
    rw [localDyadic_two s (by omega)] at hhigh
    have hMle := mul_le_mul_of_nonneg_left (dyadicRadius_antitone hsr) hM
    linarith only [htri,hloc,hhigh,hMle]

end
end Kolmogorov.PointToSet
