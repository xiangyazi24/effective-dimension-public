/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullProjectionBlocks

/-!
# Linear error budgets for a near-regular point

Fiedler--Stull, Universal Sets for Projections, Proposition 20.
The finite enumeration theorem is applied with a variable additive
deficit. Its linear coefficient depends only on the retained slope,
whereas the coefficient of the logarithm may depend on the point.
This distinction is needed when a point is selected using an optimal
Hausdorff oracle.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- A variable additive deficit in the two finite information
inequalities costs at most 2+2/s bits per unit of deficit, in
addition to a logarithmic term and the excess above the target.
Fiedler--Stull, Proposition 20. -/
theorem fiedlerStull_profile_deficit
    (A : Set ℕ) (x : PlanePoint) (s : ℝ) (hs : 0 < s) :
    ∃ Z : ℝ, 0 ≤ Z ∧
      ∀ (e : PlanePoint) (a b : ℕ) (T δ : ℝ),
        ‖e‖ = 1 → 1 ≤ a → a ≤ b → 0 ≤ T → 0 ≤ δ →
        (∀ u : ℕ, u ≤ b-a →
          s*(u : ℝ)-δ ≤ finiteFibreConditionCost A e x u b) →
        (∀ k : ℕ, a ≤ k → k ≤ b →
          T-δ ≤ finiteFibrePointCost A x k+s*((b-k : ℕ) : ℝ)) →
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤
          max 0 (finiteFibrePointCost A x b-T)+(2+2/s)*δ+
            Z*finiteFibreAllowance b := by
  obtain ⟨C,hC,D,hD,hEnum⟩ := finiteFibre_enumeration_log A x
  obtain ⟨P,hP,hProfile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A x
  obtain ⟨Q,hQ,hPreserve⟩ := advisedCap_condition_preservation_uniform
    2 2 (by decide) (by decide) A x
  obtain ⟨N,hN,hNormal⟩ := planar_normal_row_uniform A x
  obtain ⟨R,hR,hRemove⟩ := fibreCapWordRemoval_fourPrecision_uniform A x
  obtain ⟨I,hI,hIgnore⟩ := finiteFibre_advised_le_point A
  let E := P+Q+N
  let G := E+P+C+1
  let H₀ := 3+(E+P+C)/s
  let Z := 2*H₀+D+P+I+G+R
  have hG : 0 ≤ G := by dsimp only [G,E]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀,E]; positivity
  refine ⟨Z,by dsimp only [Z]; positivity,?_⟩
  intro e a b T δ he ha hab _hT hδ hDir hTarget
  let L := finiteConditionedLog b
  let U := finiteFibreAllowance b
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans (finiteConditionedLog_one_le b)
  have hU : 1 ≤ U := by change 1 ≤ L+1; linarith
  have hUp : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hUL (c : ℝ) : c*L+c=c*U := by
    change c*L+c=c*(L+1)
    ring
  have hb : 0 < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ha.trans hab))
  let t := max 0 (T-2*δ-G*U)
  have ht : 0 ≤ t := le_max_left _ _
  let η := t/(b : ℝ)
  have hη : 0 ≤ η := div_nonneg ht hb.le
  have hηb : η*(b : ℝ)=t := div_mul_cancel₀ _ hb.ne'
  let τ := advisedCapAdvice 2 (by decide) A x η b
  obtain ⟨_,hPr⟩ := hProfile η hη b
  have hCap : (advisedPrecisionComplexityNat 2 A x b τ : ℝ) ≤ t+P*U := by
    have h := (abs_le.mp (hPr b le_rfl)).2
    change (advisedPrecisionComplexityNat 2 A x b τ : ℝ)-
      min (η*(b : ℝ)) (finiteFibrePointCost A x b) ≤ P*L+P at h
    rw [hηb,hUL P] at h
    linarith only [h,min_le_left t (finiteFibrePointCost A x b)]
  let H := δ/s+H₀*U
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hAdv : (advisedFibreConditionalComplexityNat A x e b a τ : ℝ) ≤
      2*δ/s+(2*H₀+D+P+I)*U := by
    by_cases hSmall : T ≤ 2*δ+G*U
    · have ht0 : t=0 := by dsimp only [t]; exact max_eq_left (by linarith)
      rw [ht0,zero_add] at hCap
      have h := hIgnore x e b a τ
      have hI' := mul_le_mul_of_nonneg_left hU hI
      have hnon := mul_nonneg (show 0 ≤ 2*H₀+D by positivity) hUp.le
      have hδs : 0 ≤ 2*δ/s := by positivity
      nlinarith only [h,hCap,hI',hnon,hδs]
    · have ht' : t=T-2*δ-G*U := by
        dsimp only [t]
        exact max_eq_right (by linarith)
      have h := hEnum τ e b a H he ha hab hH (by
        intro k hak hkb w _hnear hlo hhi heq hUpper
        let d : ℝ := ((b-k : ℕ) : ℝ)
        have hUpper' : (advisedPrecisionComplexityNat 2 A w b τ : ℝ) ≤
            t+(P+C)*U := by
          change _ ≤ (advisedPrecisionComplexityNat 2 A x b τ : ℝ)+C*L+C at hUpper
          have hh := hUL C
          linarith only [hUpper,hCap,hh]
        by_cases hSep : k+3 ≤ b
        · have hN' := hNormal e he τ b k (by omega) hSep w heq hlo hhi
          change _-N*L-N ≤ _ at hN'
          have hPr' := (abs_le.mp (hPr k hkb)).1
          change -(P*L+P) ≤ (advisedPrecisionComplexityNat 2 A x k τ : ℝ)-
            min (η*(b : ℝ)) (finiteFibrePointCost A x k) at hPr'
          rw [hηb,hUL P] at hPr'
          have hPres := hPreserve η hη e (b-k) b
          change finiteFibreConditionCost A e x (b-k) b ≤
            (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
              A e x (b-k) b τ : ℝ)+Q*L+Q at hPres
          have hDir' := hDir (b-k) (by omega)
          change s*d-δ ≤ _ at hDir'
          have hLower : min t (finiteFibrePointCost A x k)+s*d-δ-E*U ≤
              (advisedPrecisionComplexityNat 2 A w b τ : ℝ) := by
            change (advisedPrecisionComplexityNat 2 A x k τ : ℝ)+
              (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
                A e x (b-k) b τ : ℝ)-N*L-N ≤ _ at hN'
            have hNerr := hUL N
            have hQerr := hUL Q
            dsimp only [E]
            nlinarith only [hN',hPr',hPres,hDir',hNerr,hQerr]
          by_cases hUnsat : finiteFibrePointCost A x k ≤ t
          · have hTar := hTarget k hak.le hkb
            change T-δ ≤ finiteFibrePointCost A x k+s*d at hTar
            rw [min_eq_right hUnsat] at hLower
            have hGap : G*U > (E+P+C)*U := by
              dsimp only [G]
              nlinarith only [hUp]
            exfalso
            nlinarith only [hUpper',hLower,hTar,ht',hGap]
          · rw [min_eq_left (le_of_lt (lt_of_not_ge hUnsat))] at hLower
            have hDef : d ≤ δ/s+((E+P+C)/s)*U := by
              calc
                d ≤ (δ+(E+P+C)*U)/s := (le_div_iff₀ hs).2 (by
                  nlinarith only [hLower,hUpper'])
                _ = _ := by ring
            have hCoef : (E+P+C)/s ≤ H₀ := by dsimp only [H₀]; linarith
            exact hDef.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCoef hUp.le))
        · have hd' : d ≤ 3 := by dsimp only [d]; exact_mod_cast (show b-k ≤ 3 by omega)
          have hCoef : 3 ≤ H₀ := by
            dsimp only [H₀,E]
            have h : 0 ≤ (P+Q+N+P+C)/s := by positivity
            linarith
          have hh := mul_le_mul_of_nonneg_right hCoef hUp.le
          have hh' := mul_le_mul_of_nonneg_left hU (show 0 ≤ (3 : ℝ) by norm_num)
          have hδs : 0 ≤ δ/s := by positivity
          dsimp only [H]
          linarith only [hd',hh,hh',hδs])
      change _ ≤ 2*H+D*L+D at h
      have herr := hUL D
      have hExtra := mul_nonneg (show 0 ≤ P+I by positivity) hUp.le
      dsimp only [H] at h
      have hexp : 2*δ/s+(2*H₀+D+P+I)*U =
          2*(δ/s+H₀*U)+D*U+(P+I)*U := by ring
      linarith only [h,herr,hExtra,hexp]
  have hRemoval := hRemove η hη e b a
  change (fibreConditionalComplexityNat A x e b a : ℝ) ≤
    (advisedFibreConditionalComplexityNat A x e b a τ : ℝ)+
      max 0 (finiteFibrePointCost A x b-η*(b : ℝ))+R*L+R at hRemoval
  rw [hηb] at hRemoval
  have hDiff : T-2*δ-G*U ≤ t := le_max_right _ _
  have hMax : max 0 (finiteFibrePointCost A x b-t) ≤
      max 0 (finiteFibrePointCost A x b-T)+2*δ+G*U := by
    apply max_le
    · exact add_nonneg (add_nonneg (le_max_left _ _) (by positivity)) (mul_nonneg hG hUp.le)
    · have h := le_max_right (0 : ℝ) (finiteFibrePointCost A x b-T)
      linarith only [hDiff,h]
  have herr := hUL R
  change _ ≤ max 0 (finiteFibrePointCost A x b-T)+(2+2/s)*δ+Z*U
  dsimp only [Z]
  have hexp : max 0 (finiteFibrePointCost A x b-T)+(2+2/s)*δ+
      (2*H₀+D+P+I+G+R)*U =
      (2*δ/s+(2*H₀+D+P+I)*U)+
        (max 0 (finiteFibrePointCost A x b-T)+2*δ+G*U)+R*U := by ring
  linarith only [hRemoval,hAdv,hMax,herr,hexp]

end

end Kolmogorov.PointToSet
