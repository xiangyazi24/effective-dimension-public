/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullChartDimensions
import EffectiveDimension.Projections.RadialLineParameters
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Euclidean.ConditionalOutputSensitivity

/-!
# Direction windows for line incidence

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7. A direction has
no more mixed-precision conditional information than its line, up
to a logarithmic term. This permits the direction-window premise.
-/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

noncomputable section

local notation "K[" A "," z "," r "]" =>
  (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ)

local notation "C[" A "," z "," x "," m "," n "]" =>
  (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A z x m n : ℝ)

local notation "L[" n "]" => Real.logb 2 ((n : ℝ) + 2)

private def slopeDirectionApprox (chart reversed : Bool) (a : ℚ) (r : ℕ) :
    Fin 2 → ℚ :=
  let s := positiveRatRecip (rationalDyadicSqrtUpper (1 + a * a) r)
  fun i => ((if reversed then -1 else 1) : ℚ) *
    ((if (if chart then i = 1 else i = 0) then 1 else a) * s)

private theorem slopeDirectionApprox_computable (chart reversed : Bool) :
    Computable (fun p : ℚ × ℕ => slopeDirectionApprox chart reversed p.1 p.2) := by
  apply computable_rational_coordinates
  intro i
  have harg : Computable (fun p : ℚ × ℕ => 1 + p.1 * p.1) :=
    computable₂_ratAdd.comp (Computable.const 1)
      (computable₂_ratMul.comp Computable.fst Computable.fst)
  have hs := positiveRatRecip_computable.comp
    (rationalDyadicSqrtUpper_computable.comp (harg.pair Computable.snd))
  have hc : Computable (fun p : ℚ × ℕ => if (if chart then i = 1 else i = 0) then (1 : ℚ) else p.1) := by
    by_cases h : (if chart then i = 1 else i = 0)
    · simpa only [ite_eq_left h] using
        (Computable.const (1 : ℚ) : Computable (fun _ : ℚ × ℕ => (1 : ℚ)))
    · simpa only [ite_eq_right h] using
        (Computable.fst : Computable (fun p : ℚ × ℕ => p.1))
  exact computable₂_ratMul.comp (Computable.const _) (computable₂_ratMul.comp hc hs)

private theorem slopeDirectionApprox_dist (chart reversed : Bool) (a : ℚ) (r : ℕ) :
    dist (rationalEuclideanPoint (slopeDirectionApprox chart reversed a r))
      (radialLineDirectionMap chart reversed (lineParameters (a : ℝ) 0)) ≤ dyadicRadius r := by
  let v := lineParameters 1 (a : ℝ)
  let d := ‖v‖
  let S : ℚ := rationalDyadicSqrtUpper (1 + a * a) r
  have hdSq : d ^ 2 = ((1 + a * a : ℚ) : ℝ) := by
    change ‖lineParameters 1 (a : ℝ)‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [pow_two]
  have hd : d = Real.sqrt ((1 + a * a : ℚ) : ℝ) := by
    rw [← hdSq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg v)]
  have hd₁ : 1 ≤ d := by
    simpa only [d, v, lineParameters_zero, norm_one] using
      (PiLp.norm_apply_le v (0 : Fin 2))
  obtain ⟨hS, hSD, herror⟩ := rationalDyadicSqrtUpper_bounds (1 + a * a)
    (by nlinarith) r
  change 0 < (S : ℝ) at hS
  change Real.sqrt ((1 + a * a : ℚ) : ℝ) ≤ (S : ℝ) at hSD
  change (S : ℝ) - Real.sqrt ((1 + a * a : ℚ) : ℝ) ≤ _ at herror
  rw [← hd] at hSD herror
  have hδ : ((2 : ℝ) ^ r)⁻¹ = dyadicRadius r := by
    simp [dyadicRadius, ← inv_pow]
  rw [hδ] at herror
  let σ : ℝ := if reversed then -1 else 1
  have hform : rationalEuclideanPoint (slopeDirectionApprox chart reversed a r) =
      radialChartPoint chart (σ • ((S : ℝ)⁻¹ • v)) := by
    have hSQ : 0 < S := by exact_mod_cast hS
    cases chart <;> cases reversed <;> ext i <;> fin_cases i <;>
      simp [slopeDirectionApprox, S, σ, v, radialChartPoint, PiLp.smul_apply,
        positiveRatRecip_eq_inv hSQ, mul_comm]
  have hform' : radialLineDirectionMap chart reversed (lineParameters (a : ℝ) 0) =
      radialChartPoint chart (σ • (d⁻¹ • v)) := by
    cases reversed <;> simp [radialLineDirectionMap, σ, radialSlopeDirection, d, v]
  have hσ : |σ| = 1 := by cases reversed <;> norm_num [σ]
  rw [hform, hform', radialChartPoint_dist, dist_eq_norm, ← smul_sub, ← sub_smul,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hσ, one_mul]
  change |(S : ℝ)⁻¹ - d⁻¹| * d ≤ dyadicRadius r
  have hdp : 0 < d := zero_lt_one.trans_le hd₁
  have hr : (S : ℝ)⁻¹ ≤ d⁻¹ := inv_le_inv₀ hS hdp |>.mpr hSD
  rw [abs_of_nonpos (sub_nonpos.mpr hr)]
  have he : -((S : ℝ)⁻¹ - d⁻¹) * d = ((S : ℝ) - d) / (S : ℝ) := by
    field_simp [hS.ne', hdp.ne']
    ring
  rw [he]
  exact (div_le_self (sub_nonneg.mpr hSD) (hd₁.trans hSD)).trans herror

private def slopeDirectionArguments (u : BitString × ℕ) : ℚ × ℕ :=
  (rationalEuclideanVectorDecode 2 u.1 0, u.2)

private def slopeDirectionVectorCoding (chart reversed : Bool) (u : ℚ × ℕ) : BitString :=
  rationalEuclideanVectorCode 2 (slopeDirectionApprox chart reversed u.1 u.2)

private def slopeDirectionEncoded (chart reversed : Bool) : BitString × ℕ → BitString :=
  slopeDirectionVectorCoding chart reversed ∘ slopeDirectionArguments

private theorem rationalSlopeDecoding_computable :
    Computable (fun out : BitString => rationalEuclideanVectorDecode 2 out 0) :=
  Computable.fin_app.comp (rationalEuclideanVectorDecode_computable 2)
    (Computable.const (0 : Fin 2))

private theorem slopeDirectionVectorCoding_computable (chart reversed : Bool) :
    Computable (slopeDirectionVectorCoding chart reversed) :=
  (rationalEuclideanVectorCode_computable 2).comp
    (slopeDirectionApprox_computable chart reversed)

private theorem slopeDirectionArguments_computable : Computable slopeDirectionArguments := by
  have hout : Computable (fun u : BitString × ℕ => u.1) := Computable.fst
  have hprec : Computable (fun u : BitString × ℕ => u.2) := Computable.snd
  have hslope : Computable (fun u : BitString × ℕ => rationalEuclideanVectorDecode 2 u.1 0) :=
    rationalSlopeDecoding_computable.comp hout
  exact hslope.pair hprec

private theorem slopeDirectionEncoded_computable (chart reversed : Bool) :
    Computable (slopeDirectionEncoded chart reversed) := by
  unfold slopeDirectionEncoded
  exact Computable.comp (f := slopeDirectionVectorCoding chart reversed)
    (g := slopeDirectionArguments) (slopeDirectionVectorCoding_computable chart reversed)
    slopeDirectionArguments_computable

private def slopeDirectionCode (chart reversed : Bool) (r : ℕ)
    (out _cond : BitString) : BitString :=
  slopeDirectionEncoded chart reversed (out, r)

private theorem slopeDirectionCode_computable (chart reversed : Bool) :
    Computable (fun p : (ℕ × BitString) × BitString =>
      slopeDirectionCode chart reversed p.1.1 p.1.2 p.2) := by
  have h : Primrec (fun p : (ℕ × BitString) × BitString => (p.1.2, p.1.1)) :=
    (Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)
  exact (slopeDirectionEncoded_computable chart reversed).comp h.to_comp

private theorem slopeDirectionCode_approx (chart reversed : Bool) (ℓ : PlanePoint)
    (m i : ℕ) (hi : dist ((euclideanPresentation 2).ι i) ℓ < dyadicRadius (m + 3)) (ctx : BitString) :
    dist ((euclideanPresentation 2).ι (decodeBits
      (slopeDirectionCode chart reversed (m + 3) (natBits (euclideanCanonicalIndex 2 i)) ctx)))
      (radialLineDirectionMap chart reversed ℓ) < dyadicRadius m := by
  let p := rationalEuclideanVectorDecode 2 (natBits (euclideanCanonicalIndex 2 i))
  have hp : rationalEuclideanPoint p = (euclideanPresentation 2).ι i := by
    calc
      rationalEuclideanPoint p = (euclideanPresentation 2).ι (euclideanCanonicalIndex 2 i) := by
        rw [euclideanPresentation_center_rationalVector]
        unfold p rationalEuclideanVectorDecode
        have hbits : decodeBits (natBits (euclideanCanonicalIndex 2 i)) =
            euclideanCanonicalIndex 2 i := decodeBits_natBits _
        rw [hbits]
        rfl
      _ = _ := euclideanCanonicalIndex_center 2 i
  rw [slopeDirectionCode, slopeDirectionEncoded, Function.comp_apply, slopeDirectionVectorCoding,
    slopeDirectionArguments, euclideanPresentation_rationalVectorCode_center]
  have hq₀ : (rationalEuclideanPoint p) 0 = (p 0 : ℝ) := rfl
  have hmap : radialLineDirectionMap chart reversed (lineParameters (p 0 : ℝ) 0) =
      radialLineDirectionMap chart reversed (rationalEuclideanPoint p) := by
    simp only [radialLineDirectionMap, lineParameters_zero, hq₀]
  have h₁ := slopeDirectionApprox_dist chart reversed (p 0) (m + 3)
  rw [hmap] at h₁
  have h₂ := (radialLineDirectionMap_lipschitz chart reversed).dist_le_mul
    (rationalEuclideanPoint p) ℓ
  have hi' : dist (rationalEuclideanPoint p) ℓ < dyadicRadius (m + 3) := by rwa [hp]
  have hδ : dyadicRadius (m + 3) = dyadicRadius m / 8 := by
    unfold dyadicRadius
    rw [pow_add]
    norm_num
    ring
  have htri := dist_triangle
    (rationalEuclideanPoint (slopeDirectionApprox chart reversed (p 0) (m + 3)))
    (radialLineDirectionMap chart reversed (rationalEuclideanPoint p))
    (radialLineDirectionMap chart reversed ℓ)
  change dist (rationalEuclideanPoint (slopeDirectionApprox chart reversed (p 0) (m + 3)))
    (radialLineDirectionMap chart reversed ℓ) < dyadicRadius m
  change _ ≤ (2 : ℝ) * _ at h₂
  rw [hδ] at h₁ hi'
  linarith only [h₁, h₂, hi', htri, dyadicRadius_pos m]

/-- Recovering the unit direction from a line costs only logarithmically
many extra bits with the same point condition. -/
theorem radialLineDirection_conditional_le (A : Set ℕ) (chart reversed : Bool) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x ℓ : PlanePoint) (m n : ℕ), m ≤ n →
      C[A,radialLineDirectionMap chart reversed ℓ,x,m,n] ≤ C[A,ℓ,x,m,n] + c * L[n] + c := by
  obtain ⟨a, ha⟩ := ordinaryConditional_le_emptyAdvice 2 2 two_pos two_pos A
  obtain ⟨b, hb⟩ := advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
    2 2 two_pos two_pos A
  obtain ⟨d, hd, hD⟩ := advisedConditionalPrecisionComplexityNat_le_of_output_map
    2 2 2 two_pos two_pos two_pos A _ (slopeDirectionCode_computable chart reversed)
  obtain ⟨e, he, hE⟩ := conditionalPrecisionComplexityNat_output_sensitivity
    2 2 two_pos two_pos A
  let c := a + b + 6 + 3 * (d + e)
  refine ⟨c, by dsimp [c]; positivity, fun x ℓ m n hm => ?_⟩
  let v := radialLineDirectionMap chart reversed ℓ
  have h₁ : C[A,v,x,m,n] ≤
      (advisedConditionalPrecisionComplexityNat 2 2 two_pos two_pos A v x m n [] : ℝ) + a := by
    exact_mod_cast ha v x m n
  have h₂ := hD [] (m + 3) m n v ℓ x (fun i j hi _ =>
    slopeDirectionCode_approx chart reversed ℓ m i hi (natBits (euclideanCanonicalIndex 2 j)))
  have h₃ : (advisedConditionalPrecisionComplexityNat 2 2 two_pos two_pos A ℓ x (m + 3) n [] : ℝ) ≤
      C[A,ℓ,x,m + 3,n] + b := by exact_mod_cast hb [] ℓ x (m + 3) n
  have h₄ := hE ℓ x m n 3
  have hlog : 0 ≤ L[n] := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlog' : Real.logb 2 ((m : ℝ) + 3 + 2) ≤ L[n] + 2 := by
    calc
      _ ≤ Real.logb 2 (4 * ((n : ℝ) + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by linarith [(show (m : ℝ) ≤ n by exact_mod_cast hm), Nat.cast_nonneg (α := ℝ) n])
      _ = L[n] + 2 := by
        rw [Real.logb_mul (by norm_num) (by positivity),
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        ring
  push_cast at h₂ h₄
  have hp := mul_le_mul_of_nonneg_left hlog' (add_nonneg hd he)
  have hcoef : 0 ≤ c - (d + e) := by
    dsimp [c]
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hq := mul_nonneg hcoef hlog
  dsimp [c] at hq ⊢
  linarith

/-- **Csörnyei–Stull, Theorem 3.7, with separate accuracy and window.**
The rate hypothesis uses the oriented unit direction encoded by the line.
The conclusion measures the information in the full line. -/
theorem csornyeiStull_theorem3_7 (A : Set ℕ) (chart reversed : Bool)
    (x ℓ : PlanePoint)
    (hinc : (radialChartPoint chart x) 1 = ℓ 0 * (radialChartPoint chart x) 0 + ℓ 1)
    {t s : ℝ} (ht : 0 < t)
    (hdim : ENNReal.ofReal t < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ((∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n →
          s * m ≤ C[A,radialLineDirectionMap chart reversed ℓ,x,m,n]) →
        ∃ N : ℕ, ∀ n ≥ N, C[A,ℓ,x,n,n] + (phi t s - ε) * n ≤ K[A,ℓ,n]) := by
  let d := min (s / 2) (ε / 2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hds : d ≤ s / 2 := min_le_left _ _
  have hdε : d ≤ ε / 2 := min_le_right _ _
  obtain ⟨θ, hθ, hθ₁, H⟩ := csornyeiStull_theorem3_7_line A chart x ℓ hinc ht hdim
    (show 0 < s - d by linarith) (ε / 2) (by positivity)
  obtain ⟨c, hc, hC⟩ := radialLineDirection_conditional_le A chart reversed
  refine ⟨θ, hθ, hθ₁, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨R, hR⟩ := eventually_log_add_le c c (d * θ) hc (by positivity)
  have hwin : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n →
      (s - d) * m ≤ C[A,ℓ,x,m,n] := by
    refine ⟨N + R, fun n m hn hθm hmn => ?_⟩
    have hm := mul_le_mul_of_nonneg_left hθm hd.le
    have hprod : d * (θ * (n : ℝ)) = d * θ * n := by ring
    have hdiff : (s - d) * (m : ℝ) = s * m - d * m := by ring
    linarith [hN n m (by omega) hθm hmn, hR n (by omega), hC x ℓ m n hmn]
  obtain ⟨N', hN'⟩ := H hwin
  refine ⟨N', fun n hn => ?_⟩
  have hg := phi_sub_le_phi_of_le (t := t) (show s - d ≤ s by linarith)
  have hg' : (phi t s - ε) * (n : ℝ) ≤ (phi t (s - d) - ε / 2) * n :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith [hN' n hn]

end

end Kolmogorov.PointToSet
