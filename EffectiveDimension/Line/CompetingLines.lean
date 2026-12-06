/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Line.ConditionalDimension
import EffectiveDimension.Line.LineSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Competing line parameters under finite information caps

The slope/intercept order is used for line parameters; all
complexities are relative to a fixed oracle and use the same
finite advice string at the prescribed precision.
Lutz–Stull (2020), proof of Theorem 1.1.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem competingLines_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- Every distance strictly between zero and one has a
dyadic annulus; if it is at least the r-th radius, then
the annulus exponent is at most r.
Lutz–Stull (2020), Lemma 3.1 and proof of Theorem 1.1. -/
theorem exists_dyadicRadius_bracket
    (d : ℝ) (r : ℕ) (hd : 0 < d) (hdOne : d < 1)
    (hr : dyadicRadius r ≤ d) :
    ∃ k : ℕ, k ≤ r ∧
      dyadicRadius (k + 1) < d ∧
      d ≤ dyadicRadius k := by
  classical
  let Q : ℕ → Prop := fun n => dyadicRadius n < d
  have hEx : ∃ n : ℕ, Q n := exists_dyadicRadius_lt hd
  let n : ℕ := Nat.find hEx
  have hn : dyadicRadius n < d := Nat.find_spec hEx
  have hnNonzero : n ≠ 0 := by
    intro hz
    have hOne : dyadicRadius 0 = (1 : ℝ) := by
      norm_num [dyadicRadius]
    rw [hz, hOne] at hn
    linarith only [hn, hdOne]
  have hnPos : 0 < n := Nat.pos_of_ne_zero hnNonzero
  let k : ℕ := n - 1
  have hkSucc : k + 1 = n := by
    dsimp only [k]
    omega
  have hBefore : ¬ Q (n - 1) := by
    intro hPrev
    have hh : n ≤ n - 1 := Nat.find_min' hEx hPrev
    omega
  have hUpper : d ≤ dyadicRadius (n - 1) :=
    le_of_not_gt hBefore
  have hStrict :
      dyadicRadius (r + 1) < dyadicRadius r := by
    change ((2 : ℝ)⁻¹) ^ (r + 1) < ((2 : ℝ)⁻¹) ^ r
    rw [pow_succ]
    have hp : 0 < ((2 : ℝ)⁻¹) ^ r := by positivity
    have hHalf : ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num
    rw [hHalf] at hp ⊢
    nlinarith only [hp]
  have hExBound : Q (r + 1) := hStrict.trans_le hr
  have hnBound : n ≤ r + 1 := Nat.find_min' hEx hExBound
  have hkBound : k ≤ r := by
    dsimp only [k]
    omega
  refine ⟨k, hkBound, ?_, ?_⟩
  · rw [hkSucc]
    exact hn
  · simpa only [k] using hUpper

private theorem competingLines_log_div_tendsto_zero :
    Tendsto
      (fun r : ℕ =>
        Real.log ((r : ℝ) + 2) / (r : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  have hSucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 2)
        atTop atTop :=
    tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop
  have hLeft :
      Tendsto
        (fun r : ℕ =>
          Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (𝓝 (0 : ℝ)) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hSucc).tendsto_div_nhds_zero
  have hRight :
      Tendsto
        (fun r : ℕ => 1 + 2 / (r : ℝ))
        atTop (𝓝 (1 : ℝ)) := by
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have h := hLeft.mul hRight
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrNonzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hTwo : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private theorem competingLines_logarithmic_ratio
    (C c : ℝ) :
    Tendsto
      (fun r : ℕ =>
        (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  have h :
      Tendsto
        (fun r : ℕ =>
          (C / Real.log 2) *
            (Real.log ((r : ℝ) + 2) / (r : ℝ)) +
            c / (r : ℝ))
        atTop (𝓝 ((C / Real.log 2) * 0 + 0)) :=
    (competingLines_log_div_tendsto_zero.const_mul
      (C / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

/-- Every fixed logarithmic coding overhead is bounded by an
arbitrarily small positive multiple of the precision, uniformly
at sufficiently large natural precisions.
Lutz–Stull (2020), proof of Theorem 1.1. -/
theorem eventually_logarithmic_precision_bound
    (C ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      C * Real.logb 2 ((r : ℝ) + 2) + C ≤
        ε * (r : ℝ) := by
  have hT :=
    competingLines_logarithmic_ratio C C
  have hEventually :
      ∀ᶠ r : ℕ in atTop,
        (C * Real.logb 2 ((r : ℝ) + 2) + C) /
          (r : ℝ) < ε :=
    hT.eventually (eventually_lt_nhds hε)
  have hPos : ∀ᶠ r : ℕ in atTop, 0 < r :=
    eventually_gt_atTop 0
  have hEventuallyBound :
      ∀ᶠ r : ℕ in atTop,
        C * Real.logb 2 ((r : ℝ) + 2) + C ≤
          ε * (r : ℝ) := by
    filter_upwards [hEventually, hPos] with r hBound hr
    have hrReal : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast hr
    exact (div_le_iff₀ hrReal).mp (le_of_lt hBound)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hEventuallyBound
  exact ⟨R, fun r hr => hR r hr⟩


/-- Under the lower precision-growth bounds for the line
parameters and the abscissa relative to those parameters, the
finite advice at cap level η satisfies the two hypotheses
of the line-enumeration lemma at every sufficiently large scale.
The same advice is used for the line and every competing line.
Lutz–Stull (2020), proof of Theorem 1.1. -/
theorem capAdvice_lineEnumeration_hypotheses
    (A : Set ℕ) (a b x d e η ε : ℝ)
    (hη : 0 < η) (hηd : η < d) (hηe : η < e)
    (hε : 0 < ε)
    (hP : ∀ ε' : ℝ, 0 < ε' → ∃ C : ℝ, ∀ k : ℕ,
      (d - ε') * (k : ℝ) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (lineParameters a b) (dyadicRadius k) : ℝ))
    (hX : ∀ ε' : ℝ, 0 < ε' → ∃ C : ℝ, ∀ k : ℕ,
      (e - ε') * (k : ℝ) - C ≤
        (precisionComplexityNat (euclideanPresentation 1)
          (lineParameterOracle A a b) (euclideanOne x)
          (dyadicRadius k) : ℝ)) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (advisedPrecisionComplexityNat 2 A (lineParameters a b) r
        (advisedCapAdvice 2 (by decide) A
          (lineParameters a b) η r) : ℝ) ≤
          (η + ε) * (r : ℝ) ∧
      (∀ u v : ℝ, u * x + v = a * x + b →
        0 < dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) < 1 →
        dyadicRadius r ≤
          dist (lineParameters u v) (lineParameters a b) →
        (η - ε) * (r : ℝ) +
          (e - η) * ((r : ℝ) +
            Real.logb 2 (dist
              (lineParameters u v) (lineParameters a b))) ≤
        (advisedPrecisionComplexityNat 2 A
          (lineParameters u v) r
          (advisedCapAdvice 2 (by decide) A
            (lineParameters a b) η r) : ℝ)) := by
  classical
  let p : PlanePoint := lineParameters a b
  let ρ : ℝ := min (ε / 2) ((d - η) / 2)
  have hD : 0 < d - η := sub_pos.mpr hηd
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min (half_pos hε) (half_pos hD)
  have hρeps : ρ ≤ ε / 2 := by
    dsimp only [ρ]
    exact min_le_left _ _
  have hρd : ρ ≤ d - η := by
    have hh : ρ ≤ (d - η) / 2 := by
      dsimp only [ρ]
      exact min_le_right _ _
    linarith only [hh, hD]
  obtain ⟨Cp, hParam⟩ := hP ρ hρ
  obtain ⟨Cx, hAbscissa⟩ := hX ρ hρ
  obtain ⟨Ccap, hCap⟩ :=
    advisedCapAdvice_profile 2 (by decide) A p η hη.le
  obtain ⟨Cpres, hPres⟩ :=
    advisedCap_condition_preservation
      1 2 (by decide) (by decide) A p η hη.le
  obtain ⟨Ctwo, cTwo, hCtwo, hcTwo, hTwo⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) A p
  obtain ⟨Csep, hSep⟩ :=
    lineAlternative_complexity_with_advice A a b x
  let B : ℝ :=
    20 + |Ccap| + |Cpres| + |Ctwo| +
      |Csep| + |cTwo| + |Cx| + |Cp|
  have _hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hCapBound : Ccap ≤ B := by
    dsimp only [B]
    linarith [le_abs_self Ccap, abs_nonneg Cpres,
      abs_nonneg Ctwo, abs_nonneg Csep,
      abs_nonneg cTwo, abs_nonneg Cx, abs_nonneg Cp]
  have hCoefficient :
      Ccap + Cpres + Ctwo + Csep ≤ B := by
    dsimp only [B]
    linarith [le_abs_self Ccap, le_abs_self Cpres,
      le_abs_self Ctwo, le_abs_self Csep,
      abs_nonneg cTwo, abs_nonneg Cx, abs_nonneg Cp]
  have hConstant :
      Ccap + Cpres + cTwo + Csep + Cx + |Cp| ≤ B := by
    dsimp only [B]
    linarith [le_abs_self Ccap, le_abs_self Cpres,
      le_abs_self cTwo, le_abs_self Csep,
      le_abs_self Cx, abs_nonneg Ctwo, abs_nonneg Cp]
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound
      B (ε / 2) (half_pos hε)
  refine ⟨R, ?_⟩
  intro r hr
  let σ : BitString :=
    advisedCapAdvice 2 (by decide) A p η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := competingLines_log_nonneg r
  have hAbsorb : B * L + B ≤ (ε / 2) * (r : ℝ) := by
    simpa only [L] using hR r hr
  have hCapError :
      Ccap * L + Ccap ≤ B * L + B := by
    have hh := mul_le_mul_of_nonneg_right hCapBound hL
    linarith only [hh, hCapBound]
  have hProfileR :
      |(advisedPrecisionComplexityNat 2 A p r σ : ℝ) -
        min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2)
            A p (dyadicRadius r) : ℝ)| ≤
        Ccap * L + Ccap := by
    simpa only [σ, L] using (hCap r).2 r le_rfl
  have hFirst :
      (advisedPrecisionComplexityNat 2 A p r σ : ℝ) ≤
        (η + ε) * (r : ℝ) := by
    have hCapUpper := (abs_le.mp hProfileR).2
    have hMinUpper :
        min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2)
            A p (dyadicRadius r) : ℝ) ≤
          η * (r : ℝ) := min_le_left _ _
    have hHalf :
        (ε / 2) * (r : ℝ) ≤ ε * (r : ℝ) := by
      have hNonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith only [mul_nonneg hε.le hNonneg]
    linarith only [hCapUpper, hMinUpper, hCapError,
      hAbsorb, hHalf]
  constructor
  · simpa only [σ, p] using hFirst
  · intro u v hInc hPos hUnit hDyadic
    let z : ℝ := dist (lineParameters u v) p
    have hz : 0 < z := by
      simpa only [z, p] using hPos
    have hzOne : z < 1 := by
      simpa only [z, p] using hUnit
    have hzRadius : dyadicRadius r ≤ z := by
      simpa only [z, p] using hDyadic
    obtain ⟨k, hkr, hkLower, hkUpper⟩ :=
      exists_dyadicRadius_bracket z r hz hzOne hzRadius
    have hkrReal : (k : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hkr
    have hRk : 0 ≤ (r : ℝ) - (k : ℝ) := by
      linarith only [hkrReal]
    have hSub :
        ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) :=
      Nat.cast_sub hkr
    have hNonzero : (u, v) ≠ (a, b) := by
      intro hPair
      have hu : u = a := congrArg Prod.fst hPair
      have hv : v = b := congrArg Prod.snd hPair
      subst u
      subst v
      simp only [dist_self] at hPos
      exact (not_lt_of_ge le_rfl) hPos
    have hReverse : dist p (lineParameters u v) = z := by
      dsimp only [z, p]
      exact dist_comm _ _
    have hSeparation :
        (advisedPrecisionComplexityNat 2 A p k σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            1 2 (by decide) (by decide) A
            (euclideanOne x) p (r - k) r σ : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters u v) r σ : ℝ) +
            Csep * L + Csep := by
      have hLow :
          dyadicRadius (k + 1) ≤
            dist p (lineParameters u v) := by
        rw [hReverse]
        exact hkLower.le
      have hHigh :
          dist p (lineParameters u v) ≤ dyadicRadius k := by
        rw [hReverse]
        exact hkUpper
      have hh := hSep σ u v r k hInc hNonzero hLow hHigh hkr
      simpa only [p, σ, L] using hh
    have hProfileK :
        |(advisedPrecisionComplexityNat 2 A p k σ : ℝ) -
          min (η * (r : ℝ))
            (precisionComplexityNat (euclideanPresentation 2)
              A p (dyadicRadius k) : ℝ)| ≤
            Ccap * L + Ccap := by
      simpa only [σ, L] using (hCap r).2 k hkr
    have hMinCost :
        min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2)
            A p (dyadicRadius k) : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A p k σ : ℝ) +
            Ccap * L + Ccap := by
      have hh := (abs_le.mp hProfileK).1
      linarith only [hh]
    have hPreservation :
        (conditionalPrecisionComplexityNat
          1 2 (by decide) (by decide) A
          (euclideanOne x) p (r - k) r : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat
            1 2 (by decide) (by decide) A
            (euclideanOne x) p (r - k) r σ : ℝ) +
            Cpres * L + Cpres := by
      simpa only [σ, L] using
        hPres (euclideanOne x) (r - k) r
    have hTwoScales :
        (precisionComplexityNat (euclideanPresentation 1)
          (lineParameterOracle A a b) (euclideanOne x)
          (dyadicRadius (r - k)) : ℝ) ≤
          (conditionalPrecisionComplexityNat
            1 2 (by decide) (by decide) A
            (euclideanOne x) p (r - k) r : ℝ) +
            Ctwo * L + cTwo := by
      simpa only [lineParameterOracle, p, L] using
        hTwo (euclideanOne x) (r - k) r (Nat.sub_le r k)
    have hAbscissaLower :
        (e - ρ) * ((r : ℝ) - (k : ℝ)) - Cx ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle A a b) (euclideanOne x)
            (dyadicRadius (r - k)) : ℝ) := by
      have hh := hAbscissa (r - k)
      simpa only [hSub] using hh
    have hParamLower :
        (d - ρ) * (k : ℝ) - Cp ≤
          (precisionComplexityNat (euclideanPresentation 2)
            A p (dyadicRadius k) : ℝ) := by
      simpa only [p] using hParam k
    have hMinLower :
        η * (k : ℝ) - |Cp| ≤
          min (η * (r : ℝ))
            (precisionComplexityNat (euclideanPresentation 2)
              A p (dyadicRadius k) : ℝ) := by
      apply le_min
      · have hh :=
          mul_le_mul_of_nonneg_left hkrReal hη.le
        linarith only [hh, abs_nonneg Cp]
      · have hDiff : 0 ≤ d - ρ - η := by
          linarith only [hρd]
        have hPositive :
            0 ≤ (d - ρ - η) * (k : ℝ) :=
          mul_nonneg hDiff (Nat.cast_nonneg k)
        linarith only [hParamLower, hPositive, le_abs_self Cp]
    have hCoefficients :
        (Ccap + Cpres + Ctwo + Csep) * L ≤ B * L :=
      mul_le_mul_of_nonneg_right hCoefficient hL
    have hCombined :
        η * (k : ℝ) +
          (e - ρ) * ((r : ℝ) - (k : ℝ)) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters u v) r σ : ℝ) + B * L + B := by
      linarith only [hSeparation, hMinCost, hPreservation,
        hTwoScales, hAbscissaLower, hMinLower,
        hCoefficients, hConstant]
    have hLogDistance :
        Real.logb 2 z ≤ -(k : ℝ) := by
      have hMono :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hz hkUpper
      have hRadius := neg_logb_dyadicRadius k
      linarith only [hMono, hRadius]
    have hGeometric :
        (e - η) * ((r : ℝ) + Real.logb 2 z) ≤
          (e - η) * ((r : ℝ) - (k : ℝ)) := by
      have hh :
          (r : ℝ) + Real.logb 2 z ≤
            (r : ℝ) - (k : ℝ) := by
        linarith only [hLogDistance]
      exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hηe.le)
    have hRhoBound :
        ρ * ((r : ℝ) - (k : ℝ)) ≤
          (ε / 2) * (r : ℝ) := by
      calc
        ρ * ((r : ℝ) - (k : ℝ)) ≤
            ρ * (r : ℝ) := by
          have hkNonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          exact mul_le_mul_of_nonneg_left (by linarith only [hkNonneg]) hρ.le
        _ ≤ (ε / 2) * (r : ℝ) :=
          mul_le_mul_of_nonneg_right hρeps (Nat.cast_nonneg r)
    have hIdentity :
        η * (r : ℝ) +
          (e - η) * ((r : ℝ) - (k : ℝ)) =
        η * (k : ℝ) +
          (e - ρ) * ((r : ℝ) - (k : ℝ)) +
          ρ * ((r : ℝ) - (k : ℝ)) := by
      ring
    have hEpsilon :
        (ε / 2) * (r : ℝ) + (ε / 2) * (r : ℝ) =
          ε * (r : ℝ) := by
      ring
    have hConclusion :
        (η - ε) * (r : ℝ) +
          (e - η) * ((r : ℝ) + Real.logb 2 z) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters u v) r σ : ℝ) := by
      linarith only [hCombined, hAbsorb,
        hGeometric, hRhoBound, hIdentity, hEpsilon]
    simpa only [z, p, σ] using hConclusion

end Kolmogorov.PointToSet
