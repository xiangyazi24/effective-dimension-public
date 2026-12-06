/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionCapComparison
import EffectiveDimension.Projections.DirectionInformation
import EffectiveDimension.Projections.UniformNormalDecoder
import EffectiveDimension.Projections.FiniteFibreYellowTeal
import EffectiveDimension.Euclidean.OneDimensionalPresentation

/-!
# Projection at a finite direction cutoff

Fiedler--Stull, Universal Sets for Projections, Theorem 9.
The direction deficit and the loss of point information are charged
at the terminal precision. The annular normal comparison uses only
finite conditions, with the same advice word on both sides.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability RealInnerProductSpace

noncomputable section

/-- The finite-scale projection estimate with separate direction and
retention deficits. Fiedler--Stull, Theorem 9. -/
theorem fiedlerStull_finiteScaleProjection
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (η s : ℝ) (hη : 0 ≤ η) (hηs : η < s) (hs : s ≤ 1)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation 2) B z).1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ N : ℕ,
      ∀ (d q : ℝ) (r : ℕ), 0 ≤ d → 0 ≤ q → N ≤ r →
        (∀ u : ℕ, u ≤ r →
          s*(u : ℝ)-d*(r : ℝ) ≤ finiteFibrePointCost B e u) →
        finiteFibrePointCost B z r-q*(r : ℝ) ≤ finiteFibrePointCost O z r →
        η*(r : ℝ)-(1+2/(s-η))*((d+q)*(r : ℝ))-
          (H*finiteConditionedLog r+H) ≤
          (precisionComplexityNat realPresentation O
            (projectionScalar e z) (dyadicRadius r) : ℝ) := by
  let j := euclideanPointIndex z 4
  let c := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) j).getD 0
  have hc : dist (rationalEuclideanPoint c) z < 1/8 := by
    have hj := euclideanPointIndex_spec z 4
    change dist ((euclideanPresentation 2).ι j) z < dyadicRadius 4 at hj
    rw [euclideanPresentation_center_rationalVector] at hj
    exact hj.trans (by norm_num [dyadicRadius])
  obtain ⟨m,hm⟩ := exists_nat_gt (‖rationalEuclideanPoint c‖+3)
  let M : ℚ := m
  have hM : ‖rationalEuclideanPoint c‖+3 ≤ (M : ℝ) := by
    simpa only [M,Rat.cast_natCast] using hm.le
  have hgap : 0 < 1-(1-s)-η := by linarith
  have hgap' : 0 < s-η := sub_pos.mpr hηs
  obtain ⟨P,hP,hProject⟩ := projection_precision_lower_of_conditional
    (by decide : 0 < 2) B O hBO e z he heO η (1-s) hη hgap hηdim c M hc hM
  obtain ⟨S,hS,hSym⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry
    B O hBO e z heO
  obtain ⟨T,hT,hPres⟩ := advisedCap_condition_preservation_uniform
    2 2 (by decide) (by decide) B z
  obtain ⟨V,hV,hNormal⟩ := planarNormalConditionalBoundsUniform_of_P5
    B z (planarNearbyCoarseBound_holds B z)
  obtain ⟨a,ha⟩ := precisionComplexityNat_real_euclideanOne_equiv O
  let D := S+T+V+3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let H := P+2/(s-η)*D+(a : ℝ)
  have hH : 0 ≤ H := by
    dsimp only [H]
    positivity
  have ht : Tendsto dyadicRadius atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmin : ∀ᶠ r : ℕ in atTop, dyadicRadius r ≤ 1/8 :=
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))).mono
      (fun _ h => h.le)
  have hprod : Tendsto (fun r : ℕ =>
      ((M : ℝ)+‖rationalEuclideanPoint c‖+2)*dyadicRadius r)
      atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using ht.const_mul ((M : ℝ)+‖rationalEuclideanPoint c‖+2)
  have hsmall : ∀ᶠ r : ℕ in atTop,
      ((M : ℝ)+‖rationalEuclideanPoint c‖+2)*dyadicRadius r ≤ 1/2 :=
    (hprod.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).mono
      (fun _ h => h.le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hmin.and hsmall)
  refine ⟨H,hH,N,?_⟩
  intro d q r hd hq hr hDir hRet
  let L := finiteConditionedLog r
  let σ := advisedCapAdvice 2 (by decide) B z η r
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans (finiteConditionedLog_one_le r)
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hAnn (w : PlanePoint) (k : ℕ)
      (hk : 1 ≤ k) (hkr : k ≤ r)
      (heq : inner ℝ e w = inner ℝ e z) (_hu : dist w z < 1)
      (hlo : dyadicRadius k ≤ dist z w)
      (hhi : dist z w < dyadicRadius (k-1)) :
      s*((r-k : ℕ) : ℝ)-(d+q)*(r : ℝ)-(D*L+D) ≤
        (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          B w z r r σ : ℝ) := by
    by_cases hsuf : k+3 ≤ r
    · have hS' := hSym (r-k) r (Nat.sub_le _ _)
      have hT' := hPres η hη e (r-k) r
      have hV' := (hNormal e he σ r k hk hsuf w heq hlo hhi).1
      have hDir' := hDir (r-k) (Nat.sub_le _ _)
      change finiteFibrePointCost B e (r-k)+finiteFibrePointCost O z r ≤
        finiteFibrePointCost B z r+finiteFibreConditionCost B e z (r-k) r+
          S*L+S at hS'
      change finiteFibreConditionCost B e z (r-k) r ≤
        (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          B e z (r-k) r σ : ℝ)+T*L+T at hT'
      change _ ≤ _+V*L+V at hV'
      dsimp only [D]
      nlinarith only [hS',hT',hV',hDir',hRet,hL]
    · have hwidth : ((r-k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show r-k ≤ 3 by omega)
      have hmul := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (r-k))
      have herror := mul_nonneg hD hL
      have hdef := mul_nonneg (add_nonneg hd hq) hr0
      have hD3 : 3 ≤ D := by dsimp only [D]; linarith
      have hnon : (0 : ℝ) ≤ (advisedConditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) B w z r r σ : ℝ) := by positivity
      linarith only [hwidth,hmul,herror,hdef,hD3,hnon]
  have hNI : finiteFibrePointCost B z r-(d+q)*(r : ℝ) ≤ finiteFibrePointCost O z r := by
    nlinarith only [hRet,mul_nonneg hd hr0]
  have hsub : 1-(1-s) = s := by ring
  have hproj := hProject D (d+q) r
  simp only [hsub] at hproj
  have h := hproj hD (add_nonneg hd hq) (hN r hr).1 (hN r hr).2 hNI hAnn
  have hcScalar :
      (precisionComplexityNat (euclideanPresentation 1) O
        (euclideanOne (projectionScalar e z)) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat realPresentation O
        (projectionScalar e z) (dyadicRadius r) : ℝ)+(a : ℝ) := by
    exact_mod_cast (ha (projectionScalar e z) r).2
  change η*(r : ℝ)-(1+2/(s-η))*((d+q)*(r : ℝ))-
      ((P+2/(s-η)*D)*L+(P+2/(s-η)*D)) ≤
    (precisionComplexityNat (euclideanPresentation 1) O
      (euclideanOne (projectionScalar e z)) (dyadicRadius r) : ℝ) at h
  change _-(H*L+H) ≤ _
  dsimp only [H]
  nlinarith only [h,hcScalar,mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hL]

/-- Theorem 9 of Fiedler--Stull, with a stabilized logarithm and
the lower effective dimension expressed as an extended real.
Both printed finite-scale hypotheses have the same tolerance. -/
theorem fiedlerStullTheoremNine
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (s ε : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ r : ℕ,
      (∀ u : ℕ, u ≤ r →
        s*(u : ℝ)-ε*(r : ℝ) ≤ finiteFibrePointCost B e u) →
      finiteFibrePointCost B z r-ε*(r : ℝ) ≤ finiteFibrePointCost O z r →
      ((min ((staticPointDimensions (euclideanPresentation 2) B z).1)
        (ENNReal.ofReal s)).toReal)*(r : ℝ)-10*Real.sqrt ε*(r : ℝ)-
        (H*finiteConditionedLog r+H) ≤
        (precisionComplexityNat realPresentation O
          (projectionScalar e z) (dyadicRadius r) : ℝ) := by
  let μ := min ((staticPointDimensions (euclideanPresentation 2) B z).1)
    (ENNReal.ofReal s)
  have hfin : μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  let m := μ.toReal
  let δ := Real.sqrt ε
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm : ENNReal.ofReal m = μ := ENNReal.ofReal_toReal hfin
  have hms : m ≤ s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show μ ≤ ENNReal.ofReal s from min_le_right _ _)
    rw [ENNReal.toReal_ofReal hs.le] at h
    exact h
  have hδ : 0 < δ := Real.sqrt_pos.2 hε
  have hδsq : δ^2 = ε := Real.sq_sqrt hε.le
  by_cases hsmall : m ≤ δ
  · refine ⟨0,le_rfl,?_⟩
    intro r _ _
    change m*(r : ℝ)-10*δ*(r : ℝ)-(0*finiteConditionedLog r+0) ≤ _
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have h1 := mul_le_mul_of_nonneg_right hsmall hr
    have h2 := mul_nonneg hδ.le hr
    have h3 : (0 : ℝ) ≤ (precisionComplexityNat realPresentation O
        (projectionScalar e z) (dyadicRadius r) : ℝ) := by positivity
    linarith only [h1,h2,h3]
  · have hδm : δ < m := lt_of_not_ge hsmall
    let η := m-δ
    have hη : 0 ≤ η := sub_nonneg.mpr hδm.le
    have hηs : η < s := by dsimp only [η]; linarith
    have hηm : η < m := by dsimp only [η]; linarith
    have hηdim : ENNReal.ofReal η <
        (staticPointDimensions (euclideanPresentation 2) B z).1 := by
      have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη).2 hηm
      rw [hm] at h
      exact h.trans_le (min_le_left _ _)
    obtain ⟨P,hP,N,hProj⟩ := fiedlerStull_finiteScaleProjection
      B O hBO e z he heO η s hη hηs hs1 hηdim
    let H := P+(N : ℝ)
    have hH : 0 ≤ H := add_nonneg hP (Nat.cast_nonneg N)
    refine ⟨H,hH,?_⟩
    intro r hDir hRet
    change m*(r : ℝ)-10*δ*(r : ℝ)-(H*finiteConditionedLog r+H) ≤ _
    have hL : 0 ≤ finiteConditionedLog r :=
      (by norm_num : (0 : ℝ) ≤ 1).trans (finiteConditionedLog_one_le r)
    have hδ1 : δ ≤ 1 := hδm.le.trans (hms.trans hs1)
    have hgap : δ ≤ s-η := by dsimp only [η]; linarith
    have hquot : 2*ε/(s-η) ≤ 2*δ := by
      apply (div_le_iff₀ (sub_pos.mpr hηs)).2
      nlinarith only [hδsq,mul_nonneg hδ.le (sub_nonneg.mpr hgap)]
    have hεle : ε ≤ δ := by
      nlinarith only [hδsq,mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have hpay : (1+2/(s-η))*(ε+ε) ≤ 6*δ := by
      calc
        _ = 2*ε+2*(2*ε/(s-η)) := by ring
        _ ≤ 6*δ := by linarith only [hquot,hεle]
    have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    by_cases hr : N ≤ r
    · have h := hProj ε ε r hε.le hε.le hr hDir hRet
      have hpayR := mul_le_mul_of_nonneg_right hpay hr0
      have hcost :
          (1+2/(s-η))*((ε+ε)*(r : ℝ)) ≤ 6*δ*(r : ℝ) := by
        rw [← mul_assoc]
        exact hpayR
      dsimp only [H,η] at h ⊢
      nlinarith only [h,hcost,mul_nonneg hδ.le hr0,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hL,
        Nat.cast_nonneg (α := ℝ) N]
    · have hrN : (r : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show r ≤ N by omega)
      have hmR := mul_le_mul_of_nonneg_right (hms.trans hs1) hr0
      have hnon : (0 : ℝ) ≤ (precisionComplexityNat realPresentation O
          (projectionScalar e z) (dyadicRadius r) : ℝ) := by positivity
      dsimp only [H]
      nlinarith only [hrN,hmR,hnon,hP,mul_nonneg hP hL,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hL,mul_nonneg hδ.le hr0]

end

end Kolmogorov.PointToSet
