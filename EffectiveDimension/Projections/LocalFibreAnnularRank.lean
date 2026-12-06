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

/-- Local fibre rank plus geometric incidence yields a scale suitable
for the variable correction; the near case needs no competitor bound. -/
theorem localFibre_annularRank_bound (A : Set ℕ) (z : PlanePoint)
    (θ : ℚ) (hθ : 0 < θ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 4 ≤ N ∧
      ∀ (η : ℚ) (e w : PlanePoint) (r a : ℕ) (y : BitString),
        N ≤ r → a ≤ r →
        dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) w ≤ M*dyadicRadius r →
        dist z w < dyadicRadius a →
        projectionScalar e w = projectionScalar e z →
        AdvisedFibreCompetitorCondition A z e η θ r a →
        (oraclePrefixComplexityNat A y
          (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
          ((η : ℝ)+(θ : ℝ)/2)*(r : ℝ) →
        ∃ s : ℕ, s ≤ r ∧
          dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) z ≤
            (M+2)*dyadicRadius s ∧
          2*((r-s : ℕ):ℝ) ≤
            3*(θ : ℝ)*(r : ℝ)+2*C*Real.logb 2 ((r : ℝ)+2)+2*C := by
  obtain ⟨C,hC,hCode⟩ := localFibre_near_code A M
  obtain ⟨N,hN,hRank⟩ := fibreFirstHit_twoDimensional_rank_uniform A z θ hθ C hC
  refine ⟨C,hC,N,hN,?_⟩
  intro η e w r a y hNr har hloc hnear hproj hComp hCap
  let q := rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)
  have htri := dist_triangle q w z
  by_cases hW : dist z w < dyadicRadius r
  · refine ⟨r,le_rfl,?_,?_⟩
    · change dist q z ≤ (M+2)*dyadicRadius r
      rw [dist_comm w z] at htri
      linarith only [htri,hloc,hW,(dyadicRadius_pos r).le]
    · simp only [Nat.sub_self,Nat.cast_zero,mul_zero]
      have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
      have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
        Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
      positivity
  · obtain ⟨s,has,hsr,hlow,hhigh⟩ := localAnnulus r a (dist z w)
      (le_of_not_gt hW) hnear
    have hCodeW := hCode (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) y w r hloc
    have hbound :
        (advisedPrecisionComplexityNat 2 A w r
          (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
          (η : ℝ)*(r : ℝ)+((θ : ℝ)/2)*(r : ℝ) + C*Real.logb 2 ((r : ℝ)+2)+C := by
      linarith only [hCodeW,hCap]
    refine ⟨s,hsr,?_,hRank η e w r a s hNr has.le hsr hnear hlow hhigh hproj hComp hbound⟩
    change dist q z ≤ (M+2)*dyadicRadius s
    rw [dist_comm w z] at htri
    rw [localDyadic_two s (by omega)] at hhigh
    have hMle := mul_le_mul_of_nonneg_left (dyadicRadius_antitone hsr) hM
    linarith only [htri, hloc,hhigh,hMle]


end
end Kolmogorov.PointToSet
