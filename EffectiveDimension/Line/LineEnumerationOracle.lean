/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationTheorem
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.Euclidean.PrecisionOutputSensitivity
import EffectiveDimension.Projections.ConditionalOracleSimulation

/-!
# Line enumeration with an independent observation oracle

In Lutz and Stull, arXiv:1612.00143v3, Lemma 6, the search uses the
unrelativized machine even when the observation is described relative to
an oracle. We allow a search oracle reducible to the observation oracle.
The localization estimate retains its explicit inverse-separation loss.
-/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

private theorem advisedPrecision_simulation (B A : Set ℕ) (hBA : charOracle B ≤ᵀ charOracle A) :
    ∃ d : ℕ, ∀ n (z : EuclideanSpace ℝ (Fin n)) r w,
      advisedPrecisionComplexityNat n A z r w ≤ advisedPrecisionComplexityNat n B z r w + d := by
  obtain ⟨d, hd⟩ := oraclePrefixComplexityNat_mono_oracle_conditional B A hBA
  refine ⟨d, fun n z r w => ?_⟩
  obtain ⟨q, hq, h⟩ := fixedConditionPrecisionComplexityNat_attained n B z r w
  change fixedConditionPrecisionComplexityNat n A z r w ≤
    fixedConditionPrecisionComplexityNat n B z r w + d
  rw [h]
  exact (fixedConditionPrecisionComplexityNat_le n A z r w q hq).trans (hd _ w)

private theorem lineParameter_budget_log (B : Set ℕ) (a b : ℝ) :
    ∃ D : ℝ, ∀ σ r,
      Real.logb 2 ((advisedPrecisionComplexityNat 2 B (lineParameters a b) r σ : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + |b|)
  obtain ⟨c, hc, h⟩ := euclideanPrecisionComplexity_linear_shell B 2 N
  obtain ⟨d, hd⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  have hbox : ∀ i : Fin 2, |lineParameters a b i| ≤ (N : ℝ) := by
    intro i
    fin_cases i
    · change |lineParameters a b 0| ≤ _
      rw [lineParameters_zero]
      linarith [abs_nonneg b]
    · change |lineParameters a b 1| ≤ _
      rw [lineParameters_one]
      linarith [abs_nonneg a]
  let F : ℝ := c + d + 2
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨Real.logb 2 F, fun σ r => ?_⟩
  have h₁ := h _ hbox r
  have h₂ : (advisedPrecisionComplexityNat 2 B (lineParameters a b) r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B (lineParameters a b) (dyadicRadius r) : ℝ) + d := by
    exact_mod_cast hd σ (lineParameters a b) r
  have hle : (advisedPrecisionComplexityNat 2 B (lineParameters a b) r σ : ℝ) + 2 ≤
      ((r : ℝ) + 2) * F := by
    dsimp only [F]
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r), (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      mul_nonneg ((Nat.cast_nonneg r : (0 : ℝ) ≤ r)) ((Nat.cast_nonneg d : (0 : ℝ) ≤ d))]
  rw [← Real.logb_mul (by positivity : (r : ℝ) + 2 ≠ 0) hF.ne']
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hle

/-- The two machine simulations use constants fixed before the rates and the separation
parameter. The inverse-separation loss comes solely from locating the parameter pair. -/
theorem lineEnumeration_of_oracle_reducible
    (B A : Set ℕ) (hBA : charOracle B ≤ᵀ charOracle A) (a b x : ℝ) :
    ∃ C : ℝ, ∃ R : ℕ, ∀ (r : ℕ), R ≤ r → ∀ (σ : BitString) (ε η δ : ℝ),
      0 < ε → 0 < δ →
      (advisedPrecisionComplexityNat 2 B (lineParameters a b) r σ : ℝ) ≤ (η + ε) * r →
      (∀ u v : ℝ, u * x + v = a * x + b →
        0 < dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) < 1 →
        dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
        (η - ε) * r + δ * ((r : ℝ) + Real.logb 2 (dist (lineParameters u v) (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 B (lineParameters u v) r σ : ℝ)) →
      (advisedPrecisionComplexityNat 3 A (lineTriplePoint a b x) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A (linePoint a b x) r σ : ℝ) +
        (4 * ε / δ) * r + C * (1 + 1 / δ) * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨p, M, hp, hM, hSearch⟩ := lineEnumeration_search_choice B a b x
  obtain ⟨c, R, hInc⟩ := lineEnumeration_incident_choice B a b x p M hp hM
  obtain ⟨f, hRef⟩ := lineEnumeration_parameters_from_augmented_condition B a b x p M hM
  obtain ⟨t, hTriple⟩ := lineTriple_pointPrecisionWord_bound A a b x
  obtain ⟨d, hd⟩ := advisedPrecision_simulation B A hBA
  obtain ⟨g, hg⟩ := lineParameter_budget_log B a b
  let C : ℝ := 2 * |c| + |f| + |t| + d + 2 * |g| + 4
  refine ⟨C, max R 3, fun r hr σ ε η δ hε hδ hbudget hsep => ?_⟩
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  let budget := advisedPrecisionComplexityNat 2 B (lineParameters a b) r σ
  let ctx := pairCode σ (pairCode (linePointPrecisionWord a b x r) (natBits budget))
  obtain ⟨y, hy, ht, hcost⟩ := hSearch σ r ((le_max_right _ _).trans hr)
  obtain ⟨_, hu, hi⟩ := hInc σ r y ((le_max_left _ _).trans hr) ht
  have hcost' : (oraclePrefixComplexityNat B y σ : ℝ) ≤ (advisedPrecisionComplexityNat 2 B (lineParameters a b) r σ : ℝ) := by exact_mod_cast hcost
  have hci := mul_le_mul_of_nonneg_right (le_abs_self c) hL
  obtain ⟨hs, hnear, hgap⟩ := lineEnumeration_localization B a b x δ hδ p M hp hM
    |c| (abs_nonneg c) ε η hε σ r y ht hu (by
      dsimp only [L] at hci
      linarith only [hi, hci, le_abs_self c, hcost', hbudget]) hsep
  have hpr := hRef σ r _ budget y hs hnear hy
  have hm : (advisedPrecisionComplexityNat 2 A (lineParameters a b) r ctx : ℝ) ≤
      (advisedPrecisionComplexityNat 2 B (lineParameters a b) r ctx : ℝ) + d := by
    exact_mod_cast hd 2 (lineParameters a b) r ctx
  have htr := hTriple σ r budget
  have hlog := hg σ r
  change (advisedPrecisionComplexityNat 2 B (lineParameters a b) r ctx : ℝ) ≤ _ at hpr
  change _ ≤ _ + (advisedPrecisionComplexityNat 2 A (lineParameters a b) r ctx : ℝ) +
    t * L + 2 * Real.logb 2 ((budget : ℝ) + 2) + t at htr
  change Real.logb 2 ((budget : ℝ) + 2) ≤ L + g at hlog
  let V := 2 * |c| / δ
  have hterm : (2 / δ) * (|c| * L + |c|) = V * (L + 1) := by dsimp [V]; ring
  have hf := mul_le_mul_of_nonneg_right (le_abs_self f) hL
  have ht' := mul_le_mul_of_nonneg_right (le_abs_self t) hL
  have hrest : (|f| + |t| + d + 2 * |g| + 4) * (L + 1) +
      V * (L + 1) ≤ C * (1 + 1 / δ) * (L + 1) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    dsimp only [C, V]
    field_simp [hδ.ne']
    nlinarith [abs_nonneg c, abs_nonneg f, abs_nonneg t, abs_nonneg g,
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d), mul_nonneg (abs_nonneg c) hδ.le]
  have hlogdef : Real.logb 2 ((r : ℝ) + 2) = L := rfl
  rw [hlogdef] at hgap hpr ⊢
  rw [hterm] at hgap
  nlinarith only [htr, hm, hpr, hgap, hlog, hf, ht', hrest, le_abs_self f,
    le_abs_self t, le_abs_self g, mul_nonneg ((Nat.cast_nonneg d : (0 : ℝ) ≤ d)) hL,
    mul_nonneg (abs_nonneg g) hL, hL]

/-- Lutz–Stull, arXiv:1612.00143v3, Lemma 6 for a fixed separation
parameter and observation oracle. The hypotheses use ordinary unrelativized
precision complexity. The logarithmic constant is uniform in the scale
and both rates, and may depend on the separation parameter and oracle. -/
theorem lutzStull1612_lemma6_for_separation (A : Set ℕ) (a b x δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (r : ℕ) (ε η : ℝ), 0 < ε →
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius r) : ℝ) ≤ (η + ε) * r →
      (∀ u v : ℝ, u * x + v = a * x + b →
        0 < dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) < 1 →
        dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
        (η - ε) * r + δ * ((r : ℝ) + Real.logb 2 (dist (lineParameters u v) (lineParameters a b))) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters u v) (dyadicRadius r) : ℝ)) →
      (precisionComplexityNat (euclideanPresentation 3) A (lineTriplePoint a b x) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A (linePoint a b x) (dyadicRadius r) : ℝ) +
        (4 * ε / δ) * r + C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  have hBA : charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
    have h : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
      funext k
      simp [charOracle]
    rw [h]
    exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn
  obtain ⟨D, R, h⟩ := lineEnumeration_of_oracle_reducible ∅ A hBA a b x
  obtain ⟨c, hc⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 ∅
  obtain ⟨d, hd⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  let T := precisionComplexityNat (euclideanPresentation 3) A (lineTriplePoint a b x)
    (dyadicRadius (R + 1))
  let G : ℝ := |D| * (1 + 1 / δ)
  let B : ℝ := 4 * c / δ + d + T
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨G + B, fun r ε η hε hcost hsep => ?_⟩
  let L := Real.logb 2 ((r : ℝ) + 2) + 1
  have hL : 1 ≤ L := by
    dsimp [L]
    have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ (r : ℝ) + 2 by
      linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    linarith
  have hadd : B ≤ B * L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hB
  have hGL : 0 ≤ G * L := mul_nonneg hG (zero_le_one.trans hL)
  have hlogdef : Real.logb 2 ((r : ℝ) + 2) + 1 = L := rfl
  rw [hlogdef]
  rw [add_mul]
  by_cases hr : R + 1 ≤ r
  · have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    let e := (c : ℝ) / r
    have he : 0 ≤ e := by dsimp [e]; positivity
    have her : e * (r : ℝ) = c := div_mul_cancel₀ _ hr'.ne'
    have hparam : (advisedPrecisionComplexityNat 2 ∅ (lineParameters a b) r [] : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) : ℝ) + c := by
      exact_mod_cast hc [] (lineParameters a b) r
    have hraw := h r (by omega) [] (ε + e) η δ (by linarith) hδ
      (by linarith only [hcost, hparam, her]) (by
      intro u v huv hpos hunit hrad
      have hlow := hsep u v huv hpos hunit hrad
      have hm : (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters u v) (dyadicRadius r) : ℝ) ≤
          (advisedPrecisionComplexityNat 2 ∅ (lineParameters u v) r [] : ℝ) := by
        exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 ∅ (lineParameters u v) r
      linarith only [hlow, hm, her, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)])
    have htr : (precisionComplexityNat (euclideanPresentation 3) A (lineTriplePoint a b x) (dyadicRadius r) : ℝ) ≤
        (advisedPrecisionComplexityNat 3 A (lineTriplePoint a b x) r [] : ℝ) := by
      exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 3 A (lineTriplePoint a b x) r
    have hpt : (advisedPrecisionComplexityNat 2 A (linePoint a b x) r [] : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A (linePoint a b x) (dyadicRadius r) : ℝ) + d := by
      exact_mod_cast hd [] (linePoint a b x) r
    have herr : (4 * (ε + e) / δ) * r = (4 * ε / δ) * r + 4 * c / δ := by
      rw [← her]
      ring
    have hD : D * (1 + 1 / δ) ≤ G :=
      mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
    have hDL := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hL)
    rw [hlogdef] at hraw
    rw [herr] at hraw
    dsimp only [B] at hadd
    linarith only [hraw, htr, hpt, hDL, hadd, (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  · have hT : (precisionComplexityNat (euclideanPresentation 3) A (lineTriplePoint a b x) (dyadicRadius r) : ℝ) ≤ T := by
      exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 3 A (lineTriplePoint a b x) r (R+1) (by omega)
    have hTB : (T : ℝ) ≤ B := le_add_of_nonneg_left (by positivity)
    have hnon : 0 ≤ (4 * ε / δ) * (r : ℝ) := by positivity
    linarith only [hT, hTB, hGL, hadd, hnon,
      (Nat.cast_nonneg (precisionComplexityNat (euclideanPresentation 2) A (linePoint a b x) (dyadicRadius r)) :
        (0 : ℝ) ≤ _)]

end Kolmogorov.PointToSet
