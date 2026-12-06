/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreSeparateCentres
import EffectiveDimension.Line.ConditionalDimension

/-!
# Quantitative finite-conditioned enumeration and interval estimates

Fiedler–Stull, Universal sets for projections, Lemmas 14, 16 and 17.
The enumeration estimate here uses one oracle and integer annuli.
The yellow and teal estimates retain the coefficient of the variable
colour error, with independent finite rational centres. The teal
estimate also admits a full point oracle as its direction condition.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

private theorem intervalAllowance_one (b : ℕ) :
    1 ≤ finiteFibreAllowance b := by
  have h := finiteConditionedLog_one_le b
  unfold finiteFibreAllowance
  linarith

private theorem intervalAllowance_mono {s b : ℕ} (hs : s ≤ b) :
    finiteFibreAllowance s ≤ finiteFibreAllowance b := by
  have h : finiteConditionedLog s ≤ finiteConditionedLog b := by
    unfold finiteConditionedLog
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast Nat.add_le_add_right hs 2
  unfold finiteFibreAllowance
  linarith

/-- In the same-oracle advised enumeration, a capped competitor
lower bound excludes the large-cost alternative and bounds the
remaining separation deficit. Fiedler–Stull, Lemma 14.
The two-oracle enumeration is not included in this statement. -/
theorem finiteFibre_capped_enumeration
    (A : Set ℕ) (x : PlanePoint) (rate : ℝ) (hrate : 0 < rate) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (τ : BitString) (e : PlanePoint) (a b : ℕ)
        (T p q : ℝ), ‖e‖ = 1 → 1 ≤ a → a ≤ b →
        0 ≤ p →
        (advisedPrecisionComplexityNat 2 A x b τ : ℝ) ≤ T+p →
        p+C*finiteFibreAllowance b < q →
        (∀ s : ℕ, a < s → s ≤ b → ∀ w : PlanePoint,
          dist x w < dyadicRadius a →
          dyadicRadius s ≤ dist x w →
          dist x w < dyadicRadius (s-1) →
          projectionScalar e w = projectionScalar e x →
          T+min q (rate*((b-s : ℕ) : ℝ)-p) ≤
            (advisedPrecisionComplexityNat 2 A w b τ : ℝ)) →
        (advisedFibreConditionalComplexityNat A x e b a τ : ℝ) ≤
          4*p/rate+D*finiteFibreAllowance b := by
  obtain ⟨C,hC,E,hE,hEnum⟩ := finiteFibre_enumeration_log A x
  refine ⟨C, E+2*C/rate, hC, by positivity, ?_⟩
  intro τ e a b T p q he ha hab hp hseed hescape hcompetitor
  let U := finiteFibreAllowance b
  have hU : 0 ≤ U := (le_trans (by norm_num) (intervalAllowance_one b))
  have hH : 0 ≤ (2*p+C*U)/rate := by positivity
  have h := hEnum τ e b a ((2*p+C*U)/rate) he ha hab hH (by
    intro s has hsb w hw hlow hhigh hproj hcost
    have hlowCost := hcompetitor s has hsb w hw hlow hhigh hproj
    have hcost' : (advisedPrecisionComplexityNat 2 A w b τ : ℝ) ≤
        T+p+C*U := by
      change _ ≤ (advisedPrecisionComplexityNat 2 A x b τ : ℝ) +
        C*finiteConditionedLog b+C at hcost
      dsimp only [U,finiteFibreAllowance]
      linarith only [hcost,hseed]
    by_cases hmin : q ≤ rate*((b-s : ℕ) : ℝ)-p
    · rw [min_eq_left hmin] at hlowCost
      exfalso
      exact (not_le_of_gt hescape) (by
        change _ < q at hescape
        linarith only [hlowCost,hcost'])
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hmin))] at hlowCost
      apply (le_div_iff₀ hrate).2
      nlinarith only [hlowCost,hcost'])
  change _ ≤ 2*((2*p+C*U)/rate)+E*finiteConditionedLog b+E at h
  change _ ≤ 4*p/rate+(E+2*C/rate)*U
  have hEq : 2*((2*p+C*U)/rate)+E*finiteConditionedLog b+E =
      4*p/rate+(E+2*C/rate)*U := by
    dsimp only [U,finiteFibreAllowance]
    ring
  exact h.trans_eq hEq

/-- A lower profile with absolute error d yields a signed-excess
bound with coefficient 4/rate on d. The constants precede the
profile and its error. Fiedler–Stull, Lemmas 16 and 17. -/
theorem finiteFibre_profile_error_uniform (A : Set ℕ) (x : PlanePoint)
    (rate : ℝ) (hrate : 0 < rate) (hrateOne : rate ≤ 1) :
    ∃ Z : ℝ, 0 ≤ Z ∧
      ∀ (e : PlanePoint) (a b : ℕ) (T d : ℝ),
        ‖e‖ = 1 → 1 ≤ a → a ≤ b → 0 ≤ T → 0 ≤ d →
        (∀ u : ℕ, u ≤ b-a →
          rate*(u : ℝ)-d ≤ finiteFibreConditionCost A e x u b) →
        (∀ s : ℕ, a ≤ s → s ≤ b →
          T-d ≤ finiteFibrePointCost A x s+
            rate*((b-s : ℕ) : ℝ)) →
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤
          finiteFibrePointCost A x b-T+4/rate*d+
            Z*finiteFibreAllowance b := by
  obtain ⟨C,hC,D,hD,hEnum⟩ := finiteFibre_enumeration_log A x
  obtain ⟨P,hP,hProfile⟩ := advisedCapAdvice_profile_uniform 2 (by norm_num) A x
  obtain ⟨Q,hQ,hPreserve⟩ := advisedCap_condition_preservation_uniform
    2 2 (by norm_num) (by norm_num) A x
  obtain ⟨N,hN,hNormal⟩ := planar_normal_row_uniform A x
  obtain ⟨R,hR,hRemove⟩ := fibreCapWordRemoval_fourPrecision_uniform A x
  obtain ⟨I,hI,hIgnore⟩ := finiteFibre_advised_le_point A
  let E₀ := P+Q+N
  let E₁ := E₀+P+C
  let G₀ := E₁+1
  let Z := 6+D+P+I+G₀+R+2*E₁/rate
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hE₁ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hG₀ : 0 ≤ G₀ := by dsimp only [G₀]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  refine ⟨Z,hZ,?_⟩
  intro e a b T d he ha hab hT hd hDirection hTarget
  let L := finiteConditionedLog b
  let U := finiteFibreAllowance b
  have hU : 1 ≤ U := intervalAllowance_one b
  have hUp : 0 < U := lt_of_lt_of_le (by norm_num) hU
  have hUL : U=L+1 := rfl
  have hb : 0 < (b : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ha.trans hab))
  let G := 2*d+G₀*U
  let H := 3*U+(d+E₁*U)/rate
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hGd : d ≤ G := by
    dsimp only [G]
    linarith only [hd,mul_nonneg hG₀ hUp.le]
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hHlarge : 3*U ≤ H := by
    dsimp only [H]
    have hh : 0 ≤ (d+E₁*U)/rate := by positivity
    linarith
  have hGap : 2*d+E₁*U < G := by
    dsimp only [G,G₀]
    nlinarith only [hUp]
  let t := max 0 (T-G)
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
    nlinarith only [h,min_le_left t (finiteFibrePointCost A x b),hUL]
  have hAdv : (advisedFibreConditionalComplexityNat A x e b a τ : ℝ) ≤
      2*H+(D+P+I)*U := by
    by_cases hSmall : T ≤ G
    · have ht0 : t=0 := max_eq_left (sub_nonpos.mpr hSmall)
      have h := hIgnore x e b a τ
      have hI' := mul_le_mul_of_nonneg_left hU hI
      have hDU := mul_nonneg hD hUp.le
      rw [ht0,zero_add] at hCap
      nlinarith only [h,hCap,hI',hDU,hH]
    · have ht' : t=T-G := max_eq_right
        (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hSmall)))
      have h := hEnum τ e b a H he ha hab hH (by
        intro s has hsb w _hnear hlow hhigh hproj hUpper
        let v : ℝ := ((b-s : ℕ) : ℝ)
        have hUpper' : (advisedPrecisionComplexityNat 2 A w b τ : ℝ) ≤
            t+(P+C)*U := by
          change _ ≤ (advisedPrecisionComplexityNat 2 A x b τ : ℝ)+C*L+C at hUpper
          nlinarith only [hUpper,hCap,hUL]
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
          change rate*v-d ≤ _ at hDir
          have hLower : min t (finiteFibrePointCost A x s)+rate*v-d-E₀*U ≤
              (advisedPrecisionComplexityNat 2 A w b τ : ℝ) := by
            dsimp only [E₀]
            nlinarith only [hNormal',hPr',hPres,hDir,hUL]
          by_cases hUnsat : finiteFibrePointCost A x s ≤ t
          · have hTar := hTarget s has.le hsb
            change T-d ≤ finiteFibrePointCost A x s+rate*v at hTar
            rw [min_eq_right hUnsat] at hLower
            have hGap' : 2*d+(E₀+P+C)*U < G := by
              exact hGap
            exfalso
            linarith only [hUpper',hLower,hTar,ht',hGap']
          · rw [min_eq_left (le_of_lt (lt_of_not_ge hUnsat))] at hLower
            have hDef : v ≤ (d+E₁*U)/rate := by
              apply (le_div_iff₀ hrate).2
              dsimp only [E₁]
              nlinarith only [hLower,hUpper']
            change v ≤ H
            dsimp only [H]
            linarith only [hDef,hUp]
        · have hv : v ≤ 3 := by
            dsimp only [v]
            exact_mod_cast (show b-s ≤ 3 by omega)
          change v ≤ H
          linarith only [hv,hHlarge,hU])
      change _ ≤ 2*H+D*L+D at h
      have hExtra := mul_nonneg (show 0 ≤ P+I by positivity) hUp.le
      nlinarith only [h,hExtra,hUL]
  have hRemoval := hRemove η hη e b a
  change (fibreConditionalComplexityNat A x e b a : ℝ) ≤
    (advisedFibreConditionalComplexityNat A x e b a τ : ℝ) +
      max 0 (finiteFibrePointCost A x b-η*(b : ℝ))+R*L+R at hRemoval
  rw [hηb] at hRemoval
  have hDiff : T-G ≤ t := le_max_right _ _
  have hEnd := hTarget b hab le_rfl
  simp only [Nat.sub_self,Nat.cast_zero,mul_zero,add_zero] at hEnd
  have hMax : max 0 (finiteFibrePointCost A x b-t) ≤
      finiteFibrePointCost A x b-T+G := by
    apply max_le
    · linarith only [hEnd,hGd]
    · linarith only [hDiff]
  have hBudget : 2*H+(D+P+I)*U+G+R*U =
      (2+2/rate)*d+Z*U := by
    dsimp only [H,G,Z]
    ring
  have hTwo : (2 : ℝ) ≤ 2/rate := by
    apply (le_div_iff₀ hrate).2
    linarith only [hrateOne]
  have hCoef : 2+2/rate ≤ 4/rate := by
    have hEq : 2/rate+2/rate=4/rate := by ring
    linarith only [hTwo,hEq]
  have hScale := mul_le_mul_of_nonneg_right hCoef hd
  change _ ≤ finiteFibrePointCost A x b-T+4/rate*d+Z*U
  nlinarith only [hRemoval,hAdv,hMax,hBudget,hScale,hUL]

/-- Uniform coefficient for the yellow and teal conditions, including
independent finite rational centres. Fiedler–Stull, Lemmas 16 and 17. -/
theorem finiteFibre_colour_error_uniform (A : Set ℕ) (x : PlanePoint)
    (rate : ℝ) (hrate : 0 < rate) (hrateOne : rate ≤ 1) :
    ∃ Z : ℝ, 0 ≤ Z ∧
      ∀ (e : PlanePoint) (a b : ℕ) (err : ℝ),
        ‖e‖ = 1 → 1 ≤ a → a ≤ b → 0 ≤ err →
        (∀ u : ℕ, u ≤ b-a →
          rate*(u : ℝ)-err ≤ finiteFibreConditionCost A e x u b) →
        ((∀ s : ℕ, a ≤ s → s ≤ b →
          rate*((s-a : ℕ) : ℝ)-err ≤ finiteFibreConditionCost A x x s a) →
          (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
            finiteFibreConditionCost A x x b a-rate*((b-a : ℕ) : ℝ)+
              4/rate*err+Z*finiteFibreAllowance b) ∧
        ((∀ s : ℕ, a ≤ s → s ≤ b →
          finiteFibreConditionCost A x x b s ≤ rate*((b-s : ℕ) : ℝ)+err) →
          (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
            4/rate*err+Z*finiteFibreAllowance b) := by
  obtain ⟨R,hR,hProfile⟩ := finiteFibre_profile_error_uniform A x rate hrate hrateOne
  obtain ⟨P,hP,hLower⟩ := finiteFibre_self_chain_lower A x
  obtain ⟨q,hUpper⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨S,hS,hSeparate⟩ := finiteFibre_separate_le_joint A
  let M := P+|q|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let Z := R+S+4/rate*M+|q|
  refine ⟨Z,by dsimp only [Z]; positivity,?_⟩
  intro e a b err he ha hab herr hDir
  let U := finiteFibreAllowance b
  have hU : 1 ≤ U := intervalAllowance_one b
  have hUp : 0 ≤ U := by linarith only [hU]
  let d := err+M*U
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdErr : err ≤ d := by
    dsimp only [d]
    linarith only [mul_nonneg hM hUp]
  have hDir' : ∀ u : ℕ, u ≤ b-a →
      rate*(u : ℝ)-d ≤ finiteFibreConditionCost A e x u b := by
    intro u hu
    have h := hDir u hu
    linarith only [h,hdErr]
  have hqU : q ≤ |q| * U := (le_abs_self q).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (abs_nonneg q))
  have hSep := hSeparate x e b a
  change _ ≤ _+S*U at hSep
  constructor
  · intro hYellow
    let T := finiteFibrePointCost A x a+rate*((b-a : ℕ) : ℝ)
    have hT : 0 ≤ T := by dsimp only [T,finiteFibrePointCost]; positivity
    have hProf := hProfile e a b T d he ha hab hT hd hDir' (by
      intro s has hsb
      have hY := hYellow s has hsb
      have hL := hLower a s has
      have hMon : finiteFibreAllowance s ≤ U := intervalAllowance_mono hsb
      have hMP := mul_le_mul_of_nonneg_left hMon hP
      have hSum : (((s-a : ℕ) : ℝ))+(((b-s : ℕ) : ℝ)) =
          (((b-a : ℕ) : ℝ)) := by
        exact_mod_cast (show s-a+(b-s)=b-a by omega)
      have hRateSum : rate * (((s-a : ℕ) : ℝ)) +
          rate * (((b-s : ℕ) : ℝ)) = rate * (((b-a : ℕ) : ℝ)) := by
        rw [← mul_add,hSum]
      have hExtra := mul_nonneg (abs_nonneg q) hUp
      dsimp only [T,d,M]
      nlinarith only [hY,hL,hMP,hRateSum,hExtra])
    have hUpper' := hUpper x b a
    change finiteFibrePointCost A x b ≤
      finiteFibrePointCost A x a+finiteFibreConditionCost A x x b a+q at hUpper'
    have hBudget : 4/rate*d+R*U+S*U+|q| * U =
        4/rate*err+Z*U := by
      dsimp only [d,Z]
      ring
    change _ ≤ finiteFibrePointCost A x b-T+4/rate*d+R*U at hProf
    dsimp only [T] at hProf
    change _ ≤ _+4/rate*err+Z*U
    linarith only [hProf,hUpper',hqU,hBudget,hSep]
  · intro hTeal
    have hT : 0 ≤ finiteFibrePointCost A x b := by
      unfold finiteFibrePointCost
      positivity
    have hProf := hProfile e a b (finiteFibrePointCost A x b) d
      he ha hab hT hd hDir' (by
        intro s has hsb
        have hTe := hTeal s has hsb
        have hUp' := hUpper x b s
        change finiteFibrePointCost A x b ≤
          finiteFibrePointCost A x s+finiteFibreConditionCost A x x b s+q at hUp'
        have hExtra := mul_nonneg hP hUp
        dsimp only [d,M]
        nlinarith only [hTe,hUp',hqU,hExtra])
    change _ ≤ finiteFibrePointCost A x b-finiteFibrePointCost A x b+
      4/rate*d+R*U at hProf
    have hBudget : 4/rate*d+R*U+S*U+|q| * U =
        4/rate*err+Z*U := by
      dsimp only [d,Z]
      ring
    change _ ≤ 4/rate*err+Z*U
    linarith only [hProf,hSep,hBudget,mul_nonneg (abs_nonneg q) hUp]

private theorem intervalLog_square_budget (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ b : ℕ, B ≤ b →
      D*finiteFibreAllowance b ≤ 3*(Real.logb 2 (b : ℝ))^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max D 1)
  refine ⟨max 2 (2^k),le_max_left _ _,?_⟩
  intro b hb
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hpow : (2 : ℝ)^k ≤ (b : ℝ) := by
    exact_mod_cast ((le_max_right 2 (2^k)).trans hb)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (2 : ℝ)^k) hpow
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  have hDL : D ≤ Real.logb 2 (b : ℝ) :=
    ((le_max_left D 1).trans hk.le).trans hlog
  have hL : 1 ≤ Real.logb 2 (b : ℝ) :=
    ((le_max_right D 1).trans hk.le).trans hlog
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
  have hshift := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
    (by positivity : 0 < (b : ℝ)+2)
    (show (b : ℝ)+2 ≤ 2*(b : ℝ) by linarith)
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hbpos.ne',
    Real.logb_self_eq_one (by norm_num)] at hshift
  have hU : finiteFibreAllowance b ≤ 3*Real.logb 2 (b : ℝ) := by
    unfold finiteFibreAllowance finiteConditionedLog
    linarith only [hshift,hL]
  calc
    _ ≤ D*(3*Real.logb 2 (b : ℝ)) := mul_le_mul_of_nonneg_left hU hD
    _ ≤ Real.logb 2 (b : ℝ)*(3*Real.logb 2 (b : ℝ)) :=
      mul_le_mul_of_nonneg_right hDL (by positivity)
    _ = _ := by ring

/-- The printed quantitative yellow estimate at positive integer
endpoints, with the threshold uniform in the colour constant and
in the unit direction. Fiedler–Stull, Lemma 16. -/
theorem fiedlerStullYellowInterval (A : Set ℕ) (x : PlanePoint)
    (rate : ℝ) (hrate : 0 < rate) (hrateOne : rate ≤ 1) :
    ∃ B : ℕ, 2 ≤ B ∧
      ∀ (e : PlanePoint) (a b c : ℕ), ‖e‖ = 1 → 1 ≤ a →
        a ≤ b → B ≤ b →
        (∀ u : ℕ, u ≤ b-a → rate*(u : ℝ)-(c : ℝ)*Real.logb 2 (b : ℝ) ≤
          finiteFibreConditionCost A e x u b) →
        (∀ s : ℕ, a ≤ s → s ≤ b →
          rate*((s-a : ℕ) : ℝ)-(c : ℝ)*Real.logb 2 (b : ℝ) ≤
            finiteFibreConditionCost A x x s a) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
          finiteFibreConditionCost A x x b a-rate*((b-a : ℕ) : ℝ)+
            (4*(c : ℝ)/rate)*Real.logb 2 (b : ℝ)+3*(Real.logb 2 (b : ℝ))^2 := by
  obtain ⟨D,hD,hColour⟩ := finiteFibre_colour_error_uniform A x rate hrate hrateOne
  obtain ⟨B,hB,hBudget⟩ := intervalLog_square_budget D hD
  refine ⟨B,hB,?_⟩
  intro e a b c he ha hab hb hDir hYellow
  have hlog : 0 ≤ Real.logb 2 (b : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ b by omega))
  have h := (hColour e a b ((c : ℝ)*Real.logb 2 (b : ℝ))
    he ha hab (mul_nonneg (Nat.cast_nonneg c) hlog) hDir).1 hYellow
  have heq : 4/rate*((c : ℝ)*Real.logb 2 (b : ℝ)) =
      (4*(c : ℝ)/rate)*Real.logb 2 (b : ℝ) := by ring
  rw [heq] at h
  linarith only [h,hBudget b hb]

/-- The printed quantitative teal estimate with a full point
condition for the direction. The threshold is independent of the
colour constant; all output and conditioning scales are integer.
Fiedler–Stull, Lemma 17. -/
theorem fiedlerStullTealInterval (A : Set ℕ) (x : PlanePoint)
    (rate : ℝ) (hrate : 0 < rate) (hrateOne : rate ≤ 1) :
    ∃ B : ℕ, 2 ≤ B ∧
      ∀ (e : PlanePoint) (a b c : ℕ), ‖e‖ = 1 → 1 ≤ a →
        a ≤ b → B ≤ b →
        (∀ u : ℕ, u ≤ b-a → rate*(u : ℝ)-(c : ℝ)*Real.logb 2 (b : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) e (dyadicRadius u) : ℝ)) →
        (∀ s : ℕ, a ≤ s → s ≤ b →
          finiteFibreConditionCost A x x b s ≤
            rate*((b-s : ℕ) : ℝ)+(c : ℝ)*Real.logb 2 (b : ℝ)) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
          (4*(c : ℝ)/rate)*Real.logb 2 (b : ℝ)+3*(Real.logb 2 (b : ℝ))^2 := by
  obtain ⟨D,hD,hColour⟩ := finiteFibre_colour_error_uniform A x rate hrate hrateOne
  obtain ⟨F,G,hF,hG,hTransfer⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      2 2 (by norm_num) (by norm_num) A x
  let Z := D+4/rate*(F+G)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  obtain ⟨B,hB,hBudget⟩ := intervalLog_square_budget Z hZ
  refine ⟨B,hB,?_⟩
  intro e a b c he ha hab hb hDir hTeal
  have hlog : 0 ≤ Real.logb 2 (b : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ b by omega))
  let U := finiteFibreAllowance b
  have hU : 1 ≤ U := intervalAllowance_one b
  have hUp : 0 ≤ U := by linarith only [hU]
  let err := (c : ℝ)*Real.logb 2 (b : ℝ)+(F+G)*U
  have herr : 0 ≤ err := by dsimp only [err]; positivity
  have hDir' : ∀ u : ℕ, u ≤ b-a →
      rate*(u : ℝ)-err ≤ finiteFibreConditionCost A e x u b := by
    intro u hu
    have h := hTransfer e u b (by omega)
    have hbase := hDir u hu
    change _ ≤ finiteFibreConditionCost A e x u b+F*finiteConditionedLog b+G at h
    have hF' := mul_le_mul_of_nonneg_left hU hF
    have hG' := mul_le_mul_of_nonneg_left hU hG
    dsimp only [err,U,finiteFibreAllowance] at hF' hG' ⊢
    nlinarith only [h,hbase,hF,hG',hF']
  have hTeal' : ∀ s : ℕ, a ≤ s → s ≤ b →
      finiteFibreConditionCost A x x b s ≤ rate*((b-s : ℕ) : ℝ)+err := by
    intro s has hsb
    have h := hTeal s has hsb
    dsimp only [err]
    linarith only [h,mul_nonneg (add_nonneg hF hG) hUp]
  have h := (hColour e a b err he ha hab herr hDir').2 hTeal'
  change _ ≤ 4/rate*err+D*U at h
  have heq : 4/rate*err+D*U =
      (4*(c : ℝ)/rate)*Real.logb 2 (b : ℝ)+Z*U := by
    dsimp only [err,Z]
    ring
  rw [heq] at h
  exact h.trans (add_le_add le_rfl (hBudget b hb))

end

end Kolmogorov.PointToSet
