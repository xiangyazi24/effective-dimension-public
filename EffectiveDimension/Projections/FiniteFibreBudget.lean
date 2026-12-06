/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreYellowTeal

/-!
# Finite fibre estimates with independent direction and colour allowances

Fiedler--Stull, Universal Sets for Projections, Section 3,
Lemmas 11--13 and 14--17. The direction allowance U dominates
the logarithmic metadata. The colour allowance gamma is independent.
The finite annular enumeration and cap word work with the joint
projection-direction condition at integer endpoints.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- A cap at a target T with colour deficit gamma has finite fibre
cost at most the positive excess above T, plus gamma and a uniform
multiple of the direction allowance. Fiedler--Stull, Lemmas 12--17.
The constant precedes the scale-dependent allowances. -/
theorem finiteFibre_profile_budget (A : Set ℕ) (x : PlanePoint)
    (σ c : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (a b : ℕ) (U T γ : ℝ),
        ‖e‖ = 1 → 1 ≤ a → a ≤ b → finiteFibreAllowance b ≤ U →
        0 ≤ T → 0 ≤ γ →
        (∀ u : ℕ, u ≤ b-a →
          σ*(u : ℝ)-c*U ≤ finiteFibreConditionCost A e x u b) →
        (∀ s : ℕ, a ≤ s → s ≤ b →
          T-γ ≤ finiteFibrePointCost A x s+σ*((b-s : ℕ) : ℝ)) →
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤
          max 0 (finiteFibrePointCost A x b-T)+γ+D*U := by
  obtain ⟨C,hC,D,hD,hEnum⟩ := finiteFibre_enumeration_log A x
  obtain ⟨P,hP,hProfile⟩ := advisedCapAdvice_profile_uniform 2 (by norm_num) A x
  obtain ⟨Q,hQ,hPreserve⟩ := advisedCap_condition_preservation_uniform
    2 2 (by norm_num) (by norm_num) A x
  obtain ⟨N,hN,hNormal⟩ := planar_normal_row_uniform A x
  obtain ⟨R,hR,hRemove⟩ := fibreCapWordRemoval_fourPrecision_uniform A x
  obtain ⟨I,hI,hIgnore⟩ := finiteFibre_advised_le_point A
  let E := P+Q+N+c
  let G := E+P+C+1
  let H₀ := 3+(E+P+C)/σ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  let Z := 2*H₀+D+P+I+G+R
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  refine ⟨Z,hZ,?_⟩
  intro e a b U T γ he ha hab hAllowance hT hγ hDirection hTarget
  let L := finiteConditionedLog b
  have hUL : L+1 ≤ U := hAllowance
  have hU : 1 ≤ U := by
    have h := finiteConditionedLog_one_le b
    change 1 ≤ L at h
    linarith only [h,hUL]
  have hUp : 0 < U := lt_of_lt_of_le (by norm_num) hU
  have hLogCost (q : ℝ) (hq : 0 ≤ q) : q*L+q ≤ q*U := by
    have hh := mul_le_mul_of_nonneg_left hUL hq
    linarith only [hh]
  have hb : 0 < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ha.trans hab))
  let t := max 0 (T-γ-G*U)
  have ht : 0 ≤ t := le_max_left _ _
  let η := t/(b : ℝ)
  have hη : 0 ≤ η := div_nonneg ht hb.le
  have hηb : η*(b : ℝ)=t := by
    dsimp only [η]
    exact div_mul_cancel₀ _ hb.ne'
  let τ := advisedCapAdvice 2 (by norm_num) A x η b
  obtain ⟨_,hPr⟩ := hProfile η hη b
  have hCap : (advisedPrecisionComplexityNat 2 A x b τ : ℝ) ≤ t+P*U := by
    have h := (abs_le.mp (hPr b le_rfl)).2
    change (advisedPrecisionComplexityNat 2 A x b τ : ℝ) -
      min (η*(b : ℝ)) (finiteFibrePointCost A x b) ≤ P*L+P at h
    rw [hηb] at h
    linarith only [h,min_le_left t (finiteFibrePointCost A x b),hLogCost P hP]
  have hAdv : (advisedFibreConditionalComplexityNat A x e b a τ : ℝ) ≤
      (2*H₀+D+P+I)*U := by
    by_cases hSmall : T ≤ γ+G*U
    · have ht0 : t=0 := by
        dsimp only [t]
        exact max_eq_left (by linarith only [hSmall])
      have h := hIgnore x e b a τ
      have hI' := mul_le_mul_of_nonneg_left hU hI
      have hnon := mul_nonneg (show 0 ≤ 2*H₀+D by positivity) hUp.le
      rw [ht0,zero_add] at hCap
      nlinarith only [h,hCap,hI',hnon]
    · have ht' : t=T-γ-G*U := by
        dsimp only [t]
        exact max_eq_right (by linarith only [lt_of_not_ge hSmall])
      have h := hEnum τ e b a (H₀*U) he ha hab (mul_nonneg hH₀ hUp.le) (by
        intro s has hsb w _hnear hlow hhigh hproj hUpper
        let d : ℝ := ((b-s : ℕ) : ℝ)
        have hd : 0 ≤ d := by dsimp only [d]; positivity
        have hUpper' : (advisedPrecisionComplexityNat 2 A w b τ : ℝ) ≤
            t+(P+C)*U := by
          change _ ≤ (advisedPrecisionComplexityNat 2 A x b τ : ℝ)+C*L+C at hUpper
          nlinarith only [hUpper,hCap,hLogCost C hC]
        by_cases hSep : s+3 ≤ b
        · have hNormal' := hNormal e he τ b s (by omega) hSep w hproj hlow hhigh
          change (advisedPrecisionComplexityNat 2 A x s τ : ℝ)+
            (advisedConditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num)
              A e x (b-s) b τ : ℝ)-N*L-N ≤ _ at hNormal'
          have hPr' := (abs_le.mp (hPr s hsb)).1
          change -(P*L+P) ≤ (advisedPrecisionComplexityNat 2 A x s τ : ℝ) -
            min (η*(b : ℝ)) (finiteFibrePointCost A x s) at hPr'
          rw [hηb] at hPr'
          have hPres := hPreserve η hη e (b-s) b
          change finiteFibreConditionCost A e x (b-s) b ≤
            (advisedConditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num)
              A e x (b-s) b τ : ℝ)+Q*L+Q at hPres
          have hDir := hDirection (b-s) (by omega)
          change σ*d-c*U ≤ _ at hDir
          have hLower : min t (finiteFibrePointCost A x s)+σ*d-E*U ≤
              (advisedPrecisionComplexityNat 2 A w b τ : ℝ) := by
            dsimp only [E]
            nlinarith only [hNormal',hPr',hPres,hDir,hLogCost N hN,
              hLogCost P hP,hLogCost Q hQ]
          by_cases hUnsat : finiteFibrePointCost A x s ≤ t
          · have hTar := hTarget s has.le hsb
            change T-γ ≤ finiteFibrePointCost A x s+σ*d at hTar
            rw [min_eq_right hUnsat] at hLower
            have hGap : G*U > (E+P+C)*U := by
              dsimp only [G]
              nlinarith only [hUp]
            exfalso
            linarith only [hUpper',hLower,hTar,ht',hGap]
          · rw [min_eq_left (le_of_lt (lt_of_not_ge hUnsat))] at hLower
            have hDef : d ≤ ((E+P+C)/σ)*U := by
              rw [div_mul_eq_mul_div]
              apply (le_div_iff₀ hσ).2
              nlinarith only [hLower,hUpper']
            have hCoef : (E+P+C)/σ ≤ H₀ := by dsimp only [H₀]; linarith
            exact hDef.trans (mul_le_mul_of_nonneg_right hCoef hUp.le)
        · have hd' : d ≤ 3 := by
            dsimp only [d]
            exact_mod_cast (show b-s ≤ 3 by omega)
          have hCoef : 3 ≤ H₀ := by
            dsimp only [H₀]
            have : 0 ≤ (E+P+C)/σ := by positivity
            linarith
          have h₁ := mul_le_mul_of_nonneg_right hCoef hUp.le
          have h₂ := mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ 3 by norm_num)
          linarith only [hd',h₁,h₂])
      change _ ≤ 2*(H₀*U)+D*L+D at h
      have hExtra := mul_nonneg (show 0 ≤ P+I by positivity) hUp.le
      nlinarith only [h,hExtra,hLogCost D hD]
  have hRemoval := hRemove η hη e b a
  change (fibreConditionalComplexityNat A x e b a : ℝ) ≤
    (advisedFibreConditionalComplexityNat A x e b a τ : ℝ) +
      max 0 (finiteFibrePointCost A x b-η*(b : ℝ))+R*L+R at hRemoval
  rw [hηb] at hRemoval
  have hDiff : T-γ-G*U ≤ t := le_max_right _ _
  have hMax : max 0 (finiteFibrePointCost A x b-t) ≤
      max 0 (finiteFibrePointCost A x b-T)+γ+G*U := by
    apply max_le
    · exact add_nonneg (add_nonneg (le_max_left _ _) hγ) (mul_nonneg hG hUp.le)
    · have h := le_max_right (0 : ℝ) (finiteFibrePointCost A x b-T)
      linarith only [hDiff,h]
  dsimp only [Z]
  nlinarith only [hRemoval,hAdv,hMax,hLogCost R hR]

/-- Finite-condition yellow and teal bounds with separate losses.
The error in the yellow case is at most twice the colour allowance
and a multiple of the direction allowance; the teal case needs
only one colour allowance. Fiedler--Stull, Lemmas 11--13. -/
theorem finiteFibre_yellow_teal_budget (A : Set ℕ) (x : PlanePoint)
    (σ c : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (a b : ℕ) (U γ : ℝ),
        ‖e‖ = 1 → 1 ≤ a → a ≤ b → finiteFibreAllowance b ≤ U → 0 ≤ γ →
        (∀ u : ℕ, u ≤ b-a →
          σ*(u : ℝ)-c*U ≤ finiteFibreConditionCost A e x u b) →
        ((∀ s : ℕ, a ≤ s → s ≤ b →
            σ*((s-a : ℕ) : ℝ)-γ ≤ finiteFibreConditionCost A x x s a) →
          (fibreConditionalComplexityNat A x e b a : ℝ) ≤
            finiteFibreConditionCost A x x b a-σ*((b-a : ℕ) : ℝ)+2*γ+D*U) ∧
        ((∀ s : ℕ, a ≤ s → s ≤ b →
            finiteFibreConditionCost A x x b s ≤ σ*((b-s : ℕ) : ℝ)+γ) →
          (fibreConditionalComplexityNat A x e b a : ℝ) ≤ γ+D*U) := by
  obtain ⟨P,hP,hLower⟩ := finiteFibre_self_chain_lower A x
  obtain ⟨q,hUpper⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨R,hR,hProfile⟩ := finiteFibre_profile_budget A x σ c hσ hc
  let D := R+P+2*|q|
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro e a b U γ he ha hab hU hγ hDir
  have hUone : 1 ≤ U := by
    have hh := finiteConditionedLog_one_le b
    change finiteConditionedLog b+1 ≤ U at hU
    linarith only [hh,hU]
  have hUn : 0 ≤ U := by linarith only [hUone]
  have hqU : q ≤ |q| * U := (le_abs_self q).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hUone (abs_nonneg q))
  have hMon (s : ℕ) (hs : s ≤ b) : finiteFibreAllowance s ≤ U := by
    have hh : finiteConditionedLog s ≤ finiteConditionedLog b := by
      unfold finiteConditionedLog
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast Nat.add_le_add_right hs 2
    change finiteConditionedLog s+1 ≤ U
    change finiteConditionedLog b+1 ≤ U at hU
    linarith only [hh,hU]
  constructor
  · intro hYellow
    let T := finiteFibrePointCost A x a+σ*((b-a : ℕ) : ℝ)
    have hT : 0 ≤ T := by dsimp only [T,finiteFibrePointCost]; positivity
    have hProf := hProfile e a b U T (γ+P*U)
      he ha hab hU hT (add_nonneg hγ (mul_nonneg hP hUn)) hDir (by
        intro s has hsb
        have hY := hYellow s has hsb
        have hL := hLower a s has
        have hMP := mul_le_mul_of_nonneg_left (hMon s hsb) hP
        have hSum : (((s-a : ℕ) : ℝ))+(((b-s : ℕ) : ℝ)) = (((b-a : ℕ) : ℝ)) := by
          exact_mod_cast (show s-a+(b-s)=b-a by omega)
        have hσSum : σ*(((s-a : ℕ) : ℝ))+σ*(((b-s : ℕ) : ℝ)) = σ*(((b-a : ℕ) : ℝ)) := by
          rw [← mul_add, hSum]
        dsimp only [T]
        linarith only [hY,hL,hMP,hσSum])
    have hY := hYellow b hab le_rfl
    have hUp := hUpper x b a
    change finiteFibrePointCost A x b ≤
      finiteFibrePointCost A x a+finiteFibreConditionCost A x x b a+q at hUp
    have hMax : max 0 (finiteFibrePointCost A x b-T) ≤
        finiteFibreConditionCost A x x b a-σ*((b-a : ℕ) : ℝ)+γ+|q| * U := by
      apply max_le
      · linarith only [hY,mul_nonneg (abs_nonneg q) hUn]
      · dsimp only [T]
        linarith only [hUp,hqU,hγ]
    dsimp only [D]
    nlinarith only [hProf,hMax,mul_nonneg (abs_nonneg q) hUn]
  · intro hTeal
    have hT : 0 ≤ finiteFibrePointCost A x b := by
      unfold finiteFibrePointCost
      positivity
    have hProf := hProfile e a b U (finiteFibrePointCost A x b)
      (γ+|q| * U) he ha hab hU hT
      (add_nonneg hγ (mul_nonneg (abs_nonneg q) hUn)) hDir (by
        intro s has hsb
        have hTe := hTeal s has hsb
        have hUp := hUpper x b s
        change finiteFibrePointCost A x b ≤
          finiteFibrePointCost A x s+finiteFibreConditionCost A x x b s+q at hUp
        linarith only [hTe,hUp,hqU])
    rw [sub_self,max_self,zero_add] at hProf
    dsimp only [D]
    nlinarith only [hProf,mul_nonneg hP hUn,mul_nonneg (abs_nonneg q) hUn]

end

end Kolmogorov.PointToSet
