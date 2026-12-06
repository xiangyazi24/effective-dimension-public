/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreEnumeration
import EffectiveDimension.Projections.UniformNormalDecoder
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Line.AdvisedPrecisionSymmetry

/-!
# Logarithmic finite-conditioned yellow and teal estimates

Fiedler--Stull, Universal Sets for Projections, Lemmas 11 and 14--17.
The cap has uniform logarithmic slack. The theorem uses natural
endpoints and the joint projection-direction condition ball of
fibreConditionalComplexityNat.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- Unadvised planar precision information. Fiedler--Stull, Section 2. -/
abbrev finiteFibrePointCost (A : Set ℕ) (x : PlanePoint) (b : ℕ) : ℝ :=
  (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius b) : ℝ)

/-- Finite-conditioned planar information. Fiedler--Stull, Section 2. -/
abbrev finiteFibreConditionCost
    (A : Set ℕ) (y x : PlanePoint) (b a : ℕ) : ℝ :=
  (conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num) A y x b a : ℝ)

/-- Positive logarithmic allowance. Fiedler--Stull, Lemma 11. -/
abbrev finiteFibreAllowance (b : ℕ) : ℝ := finiteConditionedLog b + 1

private theorem allowance_one (b : ℕ) : 1 ≤ finiteFibreAllowance b := by
  have h := finiteConditionedLog_one_le b
  unfold finiteFibreAllowance
  linarith

private theorem allowance_pos (b : ℕ) : 0 < finiteFibreAllowance b :=
  lt_of_lt_of_le (by norm_num) (allowance_one b)

private theorem finiteFibre_log_mono {s b : ℕ} (hs : s ≤ b) :
    finiteConditionedLog s ≤ finiteConditionedLog b := by
  unfold finiteConditionedLog
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  exact_mod_cast Nat.add_le_add_right hs 2

private theorem finiteFibre_scaled_log {s b : ℕ} (hs : s ≤ b) (d : ℝ) :
    d * finiteConditionedLog s + d ≤ |d| * finiteFibreAllowance b := by
  have hL : 0 ≤ finiteConditionedLog s :=
    le_trans (by norm_num) (finiteConditionedLog_one_le s)
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self d) hL
  have h₂ := mul_le_mul_of_nonneg_left (finiteFibre_log_mono hs) (abs_nonneg d)
  unfold finiteFibreAllowance
  linarith only [h₁,h₂,le_abs_self d]

private theorem finiteFibre_constant_log (b : ℕ) (d : ℝ) :
    d ≤ |d| * finiteFibreAllowance b :=
  (le_abs_self d).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (allowance_one b) (abs_nonneg d))

private theorem finiteFibre_attained_point
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d))
    (r : ℕ) (σ : BitString) :
    ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
      advisedPrecisionComplexityNat d A z r σ =
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ := by
  classical
  let S : Set ℕ :=
    {k | ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ = k}
  let i₀ : ℕ := euclideanPointIndex z r
  have hi₀ :
      dist ((euclideanPresentation d).ι i₀) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  have hS : S.Nonempty := by
    refine ⟨_, i₀, hi₀, rfl⟩
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := S) hS
  have hleast (j : ℕ)
      (hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius r) :
      oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ ≤
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d j)) σ := by
    rw [hmin]
    exact Nat.sInf_le ⟨j, hj, rfl⟩
  have hvalue :
      advisedPrecisionComplexity d A z r σ =
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ : ENat) := by
    apply le_antisymm
    · unfold advisedPrecisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    · unfold advisedPrecisionComplexity
      refine le_iInf fun j => le_iInf fun hj => ?_
      exact_mod_cast hleast j hj
  refine ⟨i, hi, ?_⟩
  change (advisedPrecisionComplexity d A z r σ).toNat =
    oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex d i)) σ
  rw [hvalue]
  rfl

/-- A point description can ignore both finite geometric conditions.
Fiedler--Stull, Lemma 14, small complexity case. -/
theorem finiteFibre_advised_le_point (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x e : PlanePoint) (b a : ℕ) (τ : BitString),
      (advisedFibreConditionalComplexityNat A x e b a τ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A x b τ : ℝ) + C := by
  obtain ⟨c,hc⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨(c : ℝ)+1,by positivity,?_⟩
  intro x e b a τ
  obtain ⟨i,hi,heq⟩ := finiteFibre_attained_point 2 A x b τ
  let E := (advisedPrecisionComplexityNat 2 A x b τ : ℝ)+(c : ℝ)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have h := fibreAdvisedConditionalComplexityNat_le_of_real_centres A x e b a τ E hE (by
    intro j _ k _
    refine ⟨i,hi,?_⟩
    have h' := hc (natBits (euclideanCanonicalIndex 2 i))
      (pairCode (pairCode (natBits (euclideanCanonicalIndex 3 j))
        (natBits (euclideanCanonicalIndex 2 k))) τ)
    rw [decodeSecond_pairCode,←heq] at h'
    dsimp only [E]
    exact_mod_cast h')
  dsimp only [E] at h
  linarith only [h]

private def emptyAdvicePair (v : BitString) : BitString := pairCode v []

private theorem emptyAdvicePair_computable : Computable emptyAdvicePair := by
  have h := pairCode_computable.comp
    ((Computable.id : Computable (fun v : BitString => v)).pair
      (Computable.const ([] : BitString)))
  exact h.of_eq (fun _ => rfl)

/-- Lower self-chain estimate with finite rational conditions.
Fiedler--Stull, Section 2 and Lemma 16. -/
theorem finiteFibre_self_chain_lower (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, a ≤ b →
      finiteFibrePointCost A x a + finiteFibreConditionCost A x x b a ≤
        finiteFibrePointCost A x b + C*finiteFibreAllowance b := by
  obtain ⟨c₁,h₁⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨c₂,h₂⟩ := advisedPrecisionComplexity_gridCode_equiv 2 (by norm_num) A
  obtain ⟨c₃,h₃⟩ := conditionalPrecisionComplexityNat_gridCode_twoScales 2 (by norm_num) A
  obtain ⟨c₄,h₄⟩ := advisedConditionalPrecisionComplexity_gridCode_equiv
    2 2 (by norm_num) (by norm_num) A
  obtain ⟨c₅,h₅⟩ := oracle_condition_map_le A emptyAdvicePair emptyAdvicePair_computable
  obtain ⟨c₆,h₆⟩ := advisedCoarse_add_conditional_le_precisionComplexity 2 (by norm_num) A x
  obtain ⟨c₇,h₇⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  let C := 12+|c₁|+|c₂|+|c₃|+|c₄|+(c₅ : ℝ)+|c₆|+(c₇ : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a b hab
  let L := finiteConditionedLog b
  let U := finiteFibreAllowance b
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid x a)
  let W := rationalEuclideanVectorCode 2 (realDyadicGrid x b)
  have hL : 0 ≤ L := le_trans (by norm_num) (finiteConditionedLog_one_le b)
  have hU : 1 ≤ U := allowance_one b
  have hmon := finiteFibre_log_mono hab
  have hcoarse : finiteFibrePointCost A x a ≤
      (oraclePrefixComplexityNat A V [] : ℝ) +
        4*finiteConditionedLog a+c₁ := by
    simpa only [V,finiteFibrePointCost,oracleComplexity,finiteConditionedLog] using (h₁ x a).1
  have hcoarse' : (oraclePrefixComplexityNat A V [] : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A x a [] : ℝ) +
        c₂*finiteConditionedLog a+c₂ := by
    simpa only [V,finiteConditionedLog] using (h₂ [] x a).2
  have hself : finiteFibreConditionCost A x x b a ≤
      (oraclePrefixComplexityNat A W V : ℝ)+8*L+c₃ := by
    simpa only [W,V,L,finiteConditionedLog,finiteFibreConditionCost] using (h₃ x b a hab).1
  have hself' : (oraclePrefixComplexityNat A W (pairCode V []) : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num)
        A x x b a [] : ℝ)+c₄*L+c₄ := by
    simpa only [W,V,L,finiteConditionedLog,max_eq_left hab] using (h₄ [] x x b a).2
  have hmap : (oraclePrefixComplexityNat A W V : ℝ) ≤
      (oraclePrefixComplexityNat A W (pairCode V []) : ℝ)+(c₅ : ℝ) := by
    have h := h₅ W V
    change oraclePrefixComplexityNat A W V ≤
      oraclePrefixComplexityNat A W (pairCode V [])+c₅ at h
    exact_mod_cast h
  have hchain := h₆ [] b a hab
  change _ ≤ _+c₆*L+c₆ at hchain
  have hdrop : (advisedPrecisionComplexityNat 2 A x b [] : ℝ) ≤
      finiteFibrePointCost A x b+(c₇ : ℝ) := by
    unfold finiteFibrePointCost
    exact_mod_cast h₇ [] x b
  have h₂' := finiteFibre_scaled_log hab c₂
  have h₄' := finiteFibre_scaled_log (s := b) (b := b) le_rfl c₄
  have h₆' := finiteFibre_scaled_log (s := b) (b := b) le_rfl c₆
  have h₁' := finiteFibre_constant_log b c₁
  have h₃' := finiteFibre_constant_log b c₃
  have h₅' : (c₅ : ℝ) ≤ (c₅ : ℝ)*U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg c₅)
  have h₇' : (c₇ : ℝ) ≤ (c₇ : ℝ)*U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg c₇)
  change c₂*finiteConditionedLog a+c₂ ≤ |c₂| * U at h₂'
  change c₄*L+c₄ ≤ |c₄| * U at h₄'
  change c₆*L+c₆ ≤ |c₆| * U at h₆'
  change c₁ ≤ |c₁| * U at h₁'
  change c₃ ≤ |c₃| * U at h₃'
  change finiteConditionedLog a ≤ L at hmon
  have hLU : L ≤ U := by dsimp only [L,U,finiteFibreAllowance]; linarith
  change _ ≤ finiteFibrePointCost A x b+C*U
  dsimp only [C]
  nlinarith only [hcoarse,hcoarse',hself,hself',hmap,hchain,hdrop,
    h₂',h₄',h₆',h₁',h₃',h₅',h₇',hmon,hLU]

/-- Finite-conditioned fibre complexity bounded by the positive excess
over a target profile. Fiedler--Stull, Lemmas 14--17.
All constants are uniform in the cap, integer scales and unit direction. -/
theorem finiteFibre_profile_log (A : Set ℕ) (x : PlanePoint)
    (σ c : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (a b : ℕ) (T : ℝ),
        ‖e‖ = 1 → 1 ≤ a → a ≤ b → 0 ≤ T →
        (∀ u : ℕ, u ≤ b-a →
          σ*(u : ℝ)-c*finiteFibreAllowance b ≤ finiteFibreConditionCost A e x u b) →
        (∀ s : ℕ, a ≤ s → s ≤ b →
          T-c*finiteFibreAllowance b ≤ finiteFibrePointCost A x s+σ*((b-s : ℕ) : ℝ)) →
        (fibreConditionalComplexityNat A x e b a : ℝ) ≤
          max 0 (finiteFibrePointCost A x b-T)+D*finiteFibreAllowance b := by
  obtain ⟨C,hC,D,hD,hEnum⟩ := finiteFibre_enumeration_log A x
  obtain ⟨P,hP,hProfile⟩ := advisedCapAdvice_profile_uniform 2 (by norm_num) A x
  obtain ⟨Q,hQ,hPreserve⟩ := advisedCap_condition_preservation_uniform
    2 2 (by norm_num) (by norm_num) A x
  obtain ⟨N,hN,hNormal⟩ := planar_normal_row_uniform A x
  obtain ⟨R,hR,hRemove⟩ := fibreCapWordRemoval_fourPrecision_uniform A x
  obtain ⟨I,hI,hIgnore⟩ := finiteFibre_advised_le_point A
  let E := P+Q+N+c
  let G := c+E+P+C+1
  let H₀ := 3+(E+P+C)/σ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  let Z := 2*H₀+D+P+I+G+R
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  refine ⟨Z,hZ,?_⟩
  intro e a b T he ha hab hT hDirection hTarget
  let L := finiteConditionedLog b
  let U := finiteFibreAllowance b
  have hU : 1 ≤ U := allowance_one b
  have hUp : 0 < U := allowance_pos b
  have hUL : U=L+1 := rfl
  have hb : 0 < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ha.trans hab))
  let t := max 0 (T-G*U)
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
      (2*H₀+D+P+I)*U := by
    by_cases hSmall : T ≤ G*U
    · have ht0 : t=0 := by
        dsimp only [t]
        exact max_eq_left (sub_nonpos.mpr hSmall)
      have h := hIgnore x e b a τ
      have hI' := mul_le_mul_of_nonneg_left hU hI
      have hnon := mul_nonneg (show 0 ≤ 2*H₀+D by positivity) hUp.le
      rw [ht0,zero_add] at hCap
      nlinarith only [h,hCap,hI',hnon]
    · have ht' : t=T-G*U := by
        dsimp only [t]
        exact max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hSmall)))
      have h := hEnum τ e b a (H₀*U) he ha hab (mul_nonneg hH₀ hUp.le) (by
        intro s has hsb w _hnear hlow hhigh hproj hUpper
        let d : ℝ := ((b-s : ℕ) : ℝ)
        have hd : 0 ≤ d := by dsimp only [d]; positivity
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
          change σ*d-c*U ≤ _ at hDir
          have hLower : min t (finiteFibrePointCost A x s)+σ*d-E*U ≤
              (advisedPrecisionComplexityNat 2 A w b τ : ℝ) := by
            dsimp only [E]
            nlinarith only [hNormal',hPr',hPres,hDir,hUL]
          by_cases hUnsat : finiteFibrePointCost A x s ≤ t
          · have hTar := hTarget s has.le hsb
            change T-c*U ≤ finiteFibrePointCost A x s+σ*d at hTar
            rw [min_eq_right hUnsat] at hLower
            have hGap : G*U > (c+E+P+C)*U := by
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
      nlinarith only [h,hExtra,hUL]
  have hRemoval := hRemove η hη e b a
  change (fibreConditionalComplexityNat A x e b a : ℝ) ≤
    (advisedFibreConditionalComplexityNat A x e b a τ : ℝ) +
      max 0 (finiteFibrePointCost A x b-η*(b : ℝ))+R*L+R at hRemoval
  rw [hηb] at hRemoval
  have hDiff : T-G*U ≤ t := le_max_right _ _
  have hMax : max 0 (finiteFibrePointCost A x b-t) ≤
      max 0 (finiteFibrePointCost A x b-T)+G*U := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (mul_nonneg hG hUp.le)
    · have h := le_max_right (0 : ℝ) (finiteFibrePointCost A x b-T)
      linarith only [hDiff,h]
  dsimp only [Z]
  nlinarith only [hRemoval,hAdv,hMax,hUL]

/-- The yellow and teal estimates at integer endpoints for the
joint-centre finite condition. Fiedler--Stull, Lemma 11.
The error is logarithmic, and the constant is uniform in direction
and endpoints for fixed A, x, rate and colour allowance. -/
theorem finiteFibre_yellow_teal_log (A : Set ℕ) (x : PlanePoint)
    (σ c : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 → 1 ≤ a → a ≤ b →
        (∀ u : ℕ, u ≤ b-a →
          σ*(u : ℝ)-c*finiteFibreAllowance b ≤ finiteFibreConditionCost A e x u b) →
        ((∀ s : ℕ, a ≤ s → s ≤ b →
            σ*((s-a : ℕ) : ℝ)-c*finiteFibreAllowance b ≤ finiteFibreConditionCost A x x s a) →
          (fibreConditionalComplexityNat A x e b a : ℝ) ≤
            finiteFibreConditionCost A x x b a-σ*((b-a : ℕ) : ℝ)+D*finiteFibreAllowance b) ∧
        ((∀ s : ℕ, a ≤ s → s ≤ b →
            finiteFibreConditionCost A x x b s ≤ σ*((b-s : ℕ) : ℝ)+c*finiteFibreAllowance b) →
          (fibreConditionalComplexityNat A x e b a : ℝ) ≤ D*finiteFibreAllowance b) := by
  obtain ⟨P,hP,hLower⟩ := finiteFibre_self_chain_lower A x
  obtain ⟨q,hUpper⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  let B := c+P+|q|
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨R,hR,hProfile⟩ := finiteFibre_profile_log A x σ B hσ hB
  let D := R+B
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro e a b he ha hab hDir
  let U := finiteFibreAllowance b
  have hU : 1 ≤ U := allowance_one b
  have hUp : 0 < U := allowance_pos b
  have hcB : c ≤ B := by dsimp only [B]; linarith [abs_nonneg q]
  have hcBU := mul_le_mul_of_nonneg_right hcB hUp.le
  have hDir' : ∀ u : ℕ, u ≤ b-a →
      σ*(u : ℝ)-B*U ≤ finiteFibreConditionCost A e x u b := by
    intro u hu
    have h := hDir u hu
    linarith only [h,hcBU]
  have hqU : q ≤ |q| * U := finiteFibre_constant_log b q
  constructor
  · intro hYellow
    let T := finiteFibrePointCost A x a+σ*((b-a : ℕ) : ℝ)
    have hT : 0 ≤ T := by dsimp only [T,finiteFibrePointCost]; positivity
    have hProf := hProfile e a b T he ha hab hT hDir' (by
      intro s has hsb
      have hY := hYellow s has hsb
      have hL := hLower a s has
      have hM := finiteFibre_log_mono hsb
      have hM' : finiteFibreAllowance s ≤ U := by
        unfold finiteFibreAllowance U
        linarith only [hM]
      have hMP := mul_le_mul_of_nonneg_left hM' hP
      have hSum : (((s-a : ℕ) : ℝ))+(((b-s : ℕ) : ℝ)) = (((b-a : ℕ) : ℝ)) := by
        exact_mod_cast (show s-a+(b-s)=b-a by omega)
      have hσSum : σ*(((s-a : ℕ) : ℝ))+σ*(((b-s : ℕ) : ℝ)) = σ*(((b-a : ℕ) : ℝ)) := by
        rw [← mul_add, hSum]
      have hE := mul_nonneg (abs_nonneg q) hUp.le
      dsimp only [T,B,U] at hE hMP ⊢
      nlinarith only [hY,hL,hMP,hσSum,hE])
    have hY := hYellow b hab le_rfl
    have hUpp := hUpper x b a
    change finiteFibrePointCost A x b ≤
      finiteFibrePointCost A x a+finiteFibreConditionCost A x x b a+q at hUpp
    have hqB : |q| ≤ B := by dsimp only [B]; linarith
    have hqBU := mul_le_mul_of_nonneg_right hqB hUp.le
    have hMax : max 0 (finiteFibrePointCost A x b-T) ≤
        finiteFibreConditionCost A x x b a-σ*((b-a : ℕ) : ℝ)+B*U := by
      apply max_le
      · linarith only [hY,hcBU]
      · dsimp only [T]
        linarith only [hUpp,hqU,hqBU]
    dsimp only [D]
    change _ ≤ max 0 (finiteFibrePointCost A x b-T)+R*U at hProf
    change _ ≤ _+(R+B)*U
    nlinarith only [hProf,hMax]
  · intro hTeal
    have hT : 0 ≤ finiteFibrePointCost A x b := by
      unfold finiteFibrePointCost
      positivity
    have hProf := hProfile e a b (finiteFibrePointCost A x b)
      he ha hab hT hDir' (by
        intro s has hsb
        have hTe := hTeal s has hsb
        have hUp' := hUpper x b s
        change finiteFibrePointCost A x b ≤
          finiteFibrePointCost A x s+finiteFibreConditionCost A x x b s+q at hUp'
        have hExtra := mul_nonneg hP hUp.le
        dsimp only [B]
        nlinarith only [hTe,hUp',hqU,hExtra])
    rw [sub_self,max_self,zero_add] at hProf
    change _ ≤ R*U at hProf
    change _ ≤ (R+B)*U
    linarith only [hProf,mul_nonneg hB hUp.le]

end

end Kolmogorov.PointToSet
