/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullProjectionBlockCounterexample
import EffectiveDimension.Distance.StullProjectionCutoffCounterexample

/-! # The direction-uniform quantifier order of Fiedler–Stull, Proposition 38 -/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal

private abbrev fs38HalfDirectionProfile (A : Set ℕ) (x : PlanePoint)
    (t : ℕ) (v : PlanePoint) : Prop :=
  ∀ u : ℕ, u ≤ t → (u:ℝ)/2-5 ≤
    (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) v (dyadicRadius u):ℝ)

private theorem fs38_rejectHalfProfile
    (H : ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x : PlanePoint),
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal (1/2) →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (1/2+γ) →
      ∀ σ ε : ℚ, 0 < σ → σ < 1 → (σ : ℝ) < 1/2 → 0 < ε →
        ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r → r ≤ 4*t → ‖v‖ = 1 →
          fs38HalfDirectionProfile A x t v →
          stullProjectionConditionalInformation A x v r ≤
            pinnedDistancePrecisionProfile A x r - (σ : ℝ)*(r:ℝ) + (ε : ℝ)*(r:ℝ)) :
    False := by
  obtain ⟨γ,hγ,hH⟩ := H
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < γ/2 by positivity)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  let M : ℕ := n+3
  let L : ℕ := n+3
  have hL : 3 ≤ L := by unfold L; omega
  have hPow : (2:ℝ)⁻¹ ^ M ≤ (2:ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold M; omega)
  have hsmall : (1:ℝ)/(2:ℝ)^M < γ/2 := by
    rw [one_div, ← inv_pow]
    exact hPow.trans_lt hn
  have hsmall' : (1:ℝ)/(2:ℝ)^L+1/(2:ℝ)^M < γ := by
    change (1:ℝ)/(2:ℝ)^M+1/(2:ℝ)^M < γ
    linarith only [hsmall]
  let m : ℕ := 2^M
  let θ : ℝ := 1/(16*(m:ℝ)*(2:ℝ)^L)
  have hθ : 0 < θ := by dsimp [θ,m]; positivity
  obtain ⟨ε,hεr,hεmin⟩ := exists_rat_btwn
    (lt_min (show (0:ℝ)<1/4 by norm_num) hθ)
  have hεθ : (ε:ℝ) < θ := hεmin.trans_le (min_le_right _ _)
  have hεquarter : (ε:ℝ) < 1/4 := hεmin.trans_le (min_le_left _ _)
  have hε : 0 < ε := by exact_mod_cast hεr
  let σ : ℚ := 1/2-ε
  have hσeq : (σ:ℝ) = 1/2-(ε:ℝ) := by norm_num [σ]
  have hσd : (σ:ℝ) < 1/2 := by rw [hσeq]; linarith only [hεr]
  have hσ : 0 < σ := by
    exact_mod_cast (show (0:ℝ) < (σ:ℝ) by rw [hσeq]; linarith only [hεquarter])
  have hσ1 : σ < 1 := by
    exact_mod_cast (show (σ:ℝ) < 1 by linarith only [hσd])
  obtain ⟨A,D,hD,hTable⟩ := fs38_projection_table_bound M L hL
  obtain ⟨bx,bys,hbx,hbys,Ds,hDs,hProfile,hDim,hUpper⟩ := fs38_source A M L hL
  let x := kakeyaPlanePoint (binaryReal (maskedBits (fs38SourceMaskX M L) bx))
    (binaryReal (maskedBits (fs38SourceMaskY M L) bys))
  have hUpper' : (staticPointDimensions (euclideanPresentation 2) A x).2 <
      ENNReal.ofReal (1/2+γ) := by
    apply hUpper.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    linarith only [hsmall']
  obtain ⟨R,hR⟩ := hH A x hDim hUpper' σ ε hσ hσ1 hσd hε
  obtain ⟨J,hJ,hPayment⟩ := fiedlerStull_projection_joint_payment A x
  let E : ℝ := D+J+5
  obtain ⟨Rlog,hRlog⟩ := eventually_atTop.1
    (dilution_logError_eventually E (ε:ℝ) hεr)
  let j := max R Rlog
  let h := fs38StageWidth L j
  let w := h/2
  let k := h/2^L
  let r := fs38StageStart M L (j+1)
  let t := m*(2*w)
  obtain ⟨hh,hk,_hkw⟩ := fs38_width_facts L j hL
  change h=2*w at hh
  change h=2^L*k at hk
  have hr : r = 4*m*h := by
    unfold r
    rw [fs38StageStart_succ, fs38StageStart_eq]
    change 2*(2*m*h) = 4*m*h
    ring
  have hrt : r=4*t := by unfold t; rw [hr,hh]; ring
  have ht : t≤r := by omega
  have hjr : j ≤ r := (Nat.le_succ j).trans (fs38StageStart_ge_index M L (j+1))
  have hrR : R≤r := (le_max_left _ _).trans hjr
  have hrlog : Rlog≤r := (le_max_right _ _).trans hjr
  have hhpos : 0<h := by unfold h fs38StageWidth; positivity
  have hwpos : 0<w := by omega
  have hrpos : 0<(r:ℝ) := by unfold r fs38StageStart; positivity
  obtain ⟨p,hp,hDir⟩ := fiedlerStull_exists_blockMaskDirection
    (oracleJoin A (pointOracle x)) m w hwpos
  let v := radialSlopeDirection (fiedlerStullAlignedBlockSlope m w p)
  have hv : ‖v‖=1 := radialSlopeDirection_unit _
  have hDirAt := hDir t le_rfl
  change (t:ℝ)/2-5 ≤
    (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) v (dyadicRadius t):ℝ) at hDirAt
  have hMono : (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) v (dyadicRadius t):ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) v (dyadicRadius r):ℝ) := by
    exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone
      2 (oracleJoin A (pointOracle x)) v t r ht
  have htR : (t:ℝ)=2*(m:ℝ)*(w:ℝ) := by
    dsimp only [t]
    push_cast
    ring
  have hDirR : (m:ℝ)*(w:ℝ)-5 ≤
    (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) v (dyadicRadius r):ℝ) := by
    rw [htR] at hDirAt
    nlinarith only [hDirAt,hMono]
  have hTableAt := hTable bx bys hbx hbys j p hp
  change (precisionComplexityNat (euclideanPresentation 3) A
    (stullProjectionConditionPoint x v) (dyadicRadius r):ℝ) ≤
      (fs38SourceCount M L r:ℝ)-(k:ℝ)+(m:ℝ)*w+
        D*Real.logb 2 ((r:ℝ)+2)+D at hTableAt
  have hPay := hPayment v r
  have hPrinted := hR r t v hrR hrt.le hv hDir
  rw [hσeq] at hPrinted
  have hUpperCost : stullProjectionConditionalInformation A x v r ≤
      pinnedDistancePrecisionProfile A x r - (r:ℝ)/2+2*(ε:ℝ)*r := by
    nlinarith only [hPrinted]
  have hCountAt := fs38SourceCount_stage M L (j+1) hL
  change (fs38SourceCount M L r:ℝ) =
    ((r:ℝ)-fs38StageStart M L 0)/2 at hCountAt
  have hCount : (fs38SourceCount M L r:ℝ) ≤ (r:ℝ)/2 := by
    linarith only [hCountAt,Nat.cast_nonneg (α:=ℝ) (fs38StageStart M L 0)]
  have hErrorAt := hRlog r hrlog
  have hlog0 : 0 ≤ Real.logb 2 ((r:ℝ)+2) :=
    zero_le_one.trans (finiteConditionedLog_one_le r)
  have hError : (D+J)*Real.logb 2 ((r:ℝ)+2)+(D+J)+5 ≤ (ε:ℝ)*r := by
    dsimp only [E] at hErrorAt
    nlinarith only [hErrorAt,hlog0]
  have hrReal : (r:ℝ)=4*(m:ℝ)*(h:ℝ) := by exact_mod_cast hr
  have hkReal : (h:ℝ)=(2:ℝ)^L*(k:ℝ) := by exact_mod_cast hk
  have hkr : (k:ℝ)=4*θ*(r:ℝ) := by
    rw [hrReal,hkReal]
    dsimp only [θ]
    have hmne : (m:ℝ) ≠ 0 := by dsimp [m]; positivity
    have hqne : (2:ℝ)^L ≠ 0 := by positivity
    field_simp [hmne,hqne]
    ring
  have hGap : 3*(ε:ℝ)*r < (k:ℝ) := by
    have hεrlt := mul_lt_mul_of_pos_right hεθ hrpos
    have hεrpos := mul_pos hεr hrpos
    nlinarith only [hkr,hεrlt,hεrpos]
  have hBad : (k:ℝ) ≤ 3*(ε:ℝ)*r := by
    nlinarith only [hPay,hTableAt,hDirR,hUpperCost,hCount,hError]
  exact (not_le_of_gt hGap) hBad

/-- Fiedler–Stull, Proposition 38 fails in the direction-uniform reading
with the stabilized logarithmic convention of its corrected theorem. -/
theorem not_fiedlerStullProposition38DirectionUniform : ¬ FiedlerStullProposition38DirectionUniform := by
  intro H
  apply fs38_rejectHalfProfile
  obtain ⟨γ,hγ,hH⟩ := H (1/2) 4 (by norm_num) (by norm_num)
  refine ⟨γ,hγ,?_⟩
  intro A x hLow hUp σ ε hσ hσ1 hσd hε
  obtain ⟨R,hR⟩ := hH A x hLow hUp σ ε 5 hσ hσ1 hσd hε (by norm_num)
  refine ⟨R,?_⟩
  intro r t v hr ht hv hd
  apply hR r t v hr ht hv
  intro u hu
  have h := hd u hu
  have hlog : (1:ℝ) ≤ Real.logb 2 ((u:ℝ)+2) :=
    finiteConditionedLog_one_le u
  have hmul := mul_le_mul_of_nonneg_right hσd.le (Nat.cast_nonneg (α:=ℝ) u)
  linarith only [h,hlog,hmul]

/-- The direction-uniform reading of Fiedler–Stull, Proposition 38
with the literal logarithm in (P3), including its natural-number coefficient.
At precision zero the logarithm is zero by the usual real-log convention. -/
def FiedlerStullProposition38DirectionUniformLiteralLog : Prop :=
  ∀ (d : ℝ) (C : ℕ), 0 < d → 0 < C →
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x : PlanePoint),
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d+γ) →
      ∀ (σ ε : ℚ) (C' : ℕ), 0 < σ → σ < 1 → (σ : ℝ) < d → 0 < ε →
        ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r → r ≤ C*t → ‖v‖ = 1 →
          (∀ s : ℕ, s ≤ t → (σ:ℝ)*(s:ℝ)-(C':ℝ)*Real.logb 2 (s:ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2)
              (oracleJoin A (pointOracle x)) v (dyadicRadius s):ℝ)) →
          stullProjectionConditionalInformation A x v r ≤
            pinnedDistancePrecisionProfile A x r - (σ : ℝ)*(r:ℝ) + (ε : ℝ)*(r:ℝ)

/-- Fiedler–Stull, Proposition 38 fails under its stronger, literal
direction-randomness requirement (P3), with the same fixed pin
and direction-logarithm constant five. -/
theorem not_fiedlerStullProposition38DirectionUniformLiteralLog : ¬ FiedlerStullProposition38DirectionUniformLiteralLog := by
  intro H
  apply fs38_rejectHalfProfile
  obtain ⟨γ,hγ,hH⟩ := H (1/2) 4 (by norm_num) (by norm_num)
  refine ⟨γ,hγ,?_⟩
  intro A x hLow hUp σ ε hσ hσ1 hσd hε
  obtain ⟨R,hR⟩ := hH A x hLow hUp σ ε 5 hσ hσ1 hσd hε
  refine ⟨R,?_⟩
  intro r t v hr ht hv hd
  apply hR r t v hr ht hv
  intro u hu
  change (σ:ℝ)*(u:ℝ)-5*Real.logb 2 (u:ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) v (dyadicRadius u):ℝ)
  by_cases hu0 : u = 0
  · subst u
    simp
  by_cases hu1 : u = 1
  · subst u
    have hp : (1:ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius 1):ℝ) := by
      exact_mod_cast stull_precisionComplexityNat_pos 2
        (oracleJoin A (pointOracle x)) v 1
    have hle : (σ:ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius 1):ℝ) := by
      linarith only [hp,hσd]
    simpa using hle
  have hu2 : (2:ℝ) ≤ (u:ℝ) := by
    exact_mod_cast (show 2≤u by omega)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by norm_num : (0:ℝ)<2) hu2
  rw [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hlog
  have hmul := mul_le_mul_of_nonneg_right hσd.le (Nat.cast_nonneg (α:=ℝ) u)
  have h := hd u hu
  linarith only [h,hlog,hmul]

end Kolmogorov.PointToSet
