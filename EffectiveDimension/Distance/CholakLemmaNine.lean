/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma12
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.Optimal.DilutionScale
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Projections.LutzStullLemmaA2

/-!
# Recovering a point from a pinned distance

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, arXiv:2509.05211v2, Lemma 9.
The seed threshold is `(η + ε / 2) * r`. The prepared Stull recovery
search absorbs recoding and fine-center refinement in its program cap.
-/

namespace Kolmogorov.PointToSet.Cholak

open Filter
open scoped Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

private theorem empty_reducible (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  change PartrecIn {charOracle A} (charOracle (∅ : Set ℕ))
  exact (ComputableIn.const (0 : ℕ)).partrecIn.of_eq (fun _ => by simp [charOracle])

private theorem stull_radius_eq (r : ℕ) : stullRadius r = dyadicRadius r := by
  simp [stullRadius, dyadicRadius, inv_pow]

private theorem scalar_center_dist (i : ℕ) (d : ℝ) :
    dist ((euclideanPresentation 1).ι i) (euclideanOne d) =
      |(stullRationalCenter 1 i 0 : ℝ) - d| := by
  rw [stullRationalCenter_ι]
  have h : WithLp.toLp 2 (fun j : Fin 1 => (stullRationalCenter 1 i j : ℝ)) =
      euclideanOne (stullRationalCenter 1 i 0 : ℝ) := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [h, euclideanOne_dist, Real.dist_eq]

/-- The separation hypothesis in Lemma 9, with the logarithmic scale defined
for nonzero chords and with the cutoff `s ≤ r`. -/
def LemmaNineSeparation (B : Set ℕ) (x y : PlanePoint) (r t : ℕ) (σ : ℝ) (ε η : ℚ) : Prop :=
  ∀ z : PlanePoint, z ≠ y → dist z y < dyadicRadius t → dist x z = dist x y →
    -Real.logb 2 (dist z y) ≤ (r : ℝ) →
    (η : ℝ) * (r : ℝ) + min ((ε : ℝ) * (r : ℝ))
      (σ * ((r : ℝ) + Real.logb 2 (dist z y)) - (ε : ℝ) * (r : ℝ)) ≤
        (precisionComplexityNat (euclideanPresentation 2) B z (dyadicRadius r) : ℝ)

/-- Lemma 9 with the uniform cutoff in the proof. The loss coefficient
is uniform in the target, both precisions and the positive rational parameters.
The two conditional complexities use the same exact pin oracle and coarse
rational condition. -/
theorem cholak_lemma9 (B : Set ℕ) (x : PlanePoint) :
    let O := oracleJoin B (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℚ), 0 < ε → ∃ N : ℕ,
      ∀ (σ : ℝ) (y : PlanePoint) (η : ℚ) (r t : ℕ), 0 < σ → σ ≤ 1 →
        0 ≤ η → N ≤ r → t < r →
        (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) ≤
          ((η : ℝ) + (ε : ℝ) / 2) * (r : ℝ) →
        LemmaNineSeparation B x y r t σ ε η →
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
          (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
            (euclideanOne (dist x y)) y r t : ℝ) +
          (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
          3 * (ε : ℝ) * (r : ℝ) / σ + (C * Real.logb 2 ((r : ℝ) + 2) + C) / σ := by
  let O := oracleJoin B (pointOracle x)
  obtain ⟨cLift, _, hLift⟩ := stull_refine_short_center B
  obtain ⟨cSeed, hSeed⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  let cCap : ℕ := ⌈cLift⌉₊ + cSeed
  obtain ⟨cPrep, hcPrep, hPrep⟩ := stull_recovery_distance_of_slope B x
    (stullRecoveryCap cCap) (stullRecoveryCap_computable cCap)
  obtain ⟨cParam, hParam⟩ := oraclePrefixComplexityNat_mono_oracle_conditional ∅ O
    (empty_reducible O)
  obtain ⟨cChain, hcChain, hChain⟩ := stull_prefix_conditional_chain O
  obtain ⟨a, ha⟩ := ordinaryConditional_le_emptyAdvice 2 2 (by decide) (by decide) O
  obtain ⟨b, hb⟩ := advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
    1 2 (by decide) (by decide) O
  let C₀ : ℝ := 15 + 2 * (cCap : ℝ) + cPrep + cParam + cChain
  let C : ℝ := C₀ + (a : ℝ) + b
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (dilution_logError_eventually ((cCap : ℝ) + 3) ((ε : ℝ) / 4) (by positivity))
  refine ⟨max 1 N, ?_⟩
  intro σ y η r t hσ hσ₁ hη hr ht hy hsep
  let L := Real.logb 2 ((r : ℝ) + 2)
  let θ := stullParameterWord ε η
  let H : ℝ := 2 * L + cCap + 3
  let G : ℝ := (oracleComplexity ∅ θ : ℝ) + 3 * (ε : ℝ) * (r : ℝ) / σ +
    (C₀ * L + C₀) / σ
  let KD := advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
    (euclideanOne (dist x y)) y r t []
  let KY := advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t []
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hHsmall : H < (ε : ℝ) * (r : ℝ) / 2 := by
    have hbound := hN r ((le_max_right _ _).trans hr)
    have hmul := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ (cCap : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) cCap]) hL
    have hr' : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (show 0 < r from (le_max_left 1 N).trans hr)
    dsimp only [H, L] at hmul ⊢
    linarith only [hbound, hmul, mul_pos hε' hr']
  have hS : StullCircleSeparationSlope B x y r t σ ε η [] := by
    intro z hz hloc hcircle hscale
    rw [stull_radius_eq] at hloc
    have ha : (precisionComplexityNat (euclideanPresentation 2) B z (dyadicRadius r) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 B z r [] : ℝ) := by
      exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 B z r
    exact (hsep z hz hloc hcircle hscale).trans ha
  obtain ⟨hcapLower, hcapUpper⟩ := stullRecoveryCap_bounds cCap r ![ε, η]
    (by simpa using hε.le) (by simpa using hη)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcapLower hcapUpper
  have hcap : (stullRecoveryCap cCap (θ, r) : ℝ) ≤
      ((η : ℝ) + (ε : ℝ) / 2) * (r : ℝ) + H := by
    dsimp only [θ, stullParameterWord, H, L]
    linarith only [hcapUpper]
  obtain ⟨q₀, hq₀, hmin⟩ := stull_initialCenter_attained B y r []
  obtain ⟨fine, hfine, hFineCost⟩ := hLift y r [] q₀ hq₀
  rw [← hmin] at hFineCost
  have hSeedCost : (advisedPrecisionComplexityNat 2 B y r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) + cSeed := by
    exact_mod_cast hSeed [] y r
  have hLiftLe : cLift + (cSeed : ℝ) ≤ (cCap : ℝ) := by
    dsimp only [cCap]
    push_cast
    linarith only [Nat.le_ceil cLift]
  have hFine : oraclePrefixComplexityNat B (stullVectorCode 2 fine) [] ≤
      stullRecoveryCap cCap (θ, r) := by
    exact_mod_cast (show (oraclePrefixComplexityNat B (stullVectorCode 2 fine) [] : ℝ) ≤
      (stullRecoveryCap cCap (θ, r) : ℝ) by
        dsimp only [θ, stullParameterWord]
        linarith only [hFineCost, hSeedCost, hy, hLiftLe, hcapLower])
  have hPar : (oracleComplexity O θ : ℝ) ≤ (oracleComplexity ∅ θ : ℝ) + cParam := by
    exact_mod_cast hParam θ []
  have hPrecision : KY ≤ KD + ⌊G⌋₊ := by
    apply advisedConditionalPrecisionComplexityNat_le_of_centers
    intro j hj
    obtain ⟨k, hk, hkK⟩ := advisedConditionalPrecisionComplexityNat_output_at_condition
      1 2 (by decide) (by decide) O (euclideanOne (dist x y)) y r t [] j hj
    let q := stullRationalCenter 2 j
    let v := stullRationalCenter 1 k
    have hq : dist (rationalPoint q) y < stullRadius t := by
      rw [stull_radius_eq]
      simpa only [stullRationalCenter_ι, rationalPoint, q] using hj
    have hv : |(v 0 : ℝ) - dist x y| < stullRadius r := by
      rw [stull_radius_eq]
      simpa only [scalar_center_dist, v] using hk
    obtain ⟨p, hp, hpK⟩ := hPrep θ [] y r t σ (ε : ℝ) (η : ℝ) H q v fine
      hσ ht hε'.le hH hHsmall hcap hFine hfine hq hv hS
    let i := decodeBits (stullVectorCode 2 p)
    refine ⟨i, ?_, ?_⟩
    · dsimp only [i]
      rw [stullRationalCenter_explicit_ι, ← stull_radius_eq]
      exact hp
    · rw [add_comm KD, ← Nat.floor_add_natCast hG]
      apply Nat.le_floor
      rw [show natBits (euclideanCanonicalIndex 2 i) = stullVectorCode 2 p from
        stullRationalCenter_explicit_code 2 p, stullRationalCenter_code 2 j]
      have hcost := hChain (stullVectorCode 2 p) (stullVectorCode 2 q)
        (stullVectorCode 1 v) []
      have hkK' : (oraclePrefixComplexityNat O (stullVectorCode 1 v)
          (pairCode (stullVectorCode 2 q) []) : ℝ) ≤ (KD : ℝ) := by
        dsimp only [q, v]
        rw [← stullRationalCenter_code 1 k, ← stullRationalCenter_code 2 j]
        exact_mod_cast hkK
      change (oraclePrefixComplexityNat O (stullVectorCode 2 p)
        (pairCode (pairCode (stullVectorCode 1 v) (stullVectorCode 2 q)) []) : ℝ) ≤ _ at hpK
      have hOver : 2 * H + σ * (8 * L + cPrep + (cParam : ℝ) + cChain) ≤ C₀ * L + C₀ := by
        have hbase : 0 ≤ 8 * L + cPrep + (cParam : ℝ) + cChain := by positivity
        have hmul := mul_le_of_le_one_left hbase hσ₁
        have hcoef := mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ C₀ by
          dsimp only [C₀]; linarith only [hcPrep, hcChain, Nat.cast_nonneg (α := ℝ) cCap,
            Nat.cast_nonneg (α := ℝ) cParam]) hL
        dsimp only [H]
        calc
          _ ≤ 12 * L + (6 + 2 * (cCap : ℝ) + cPrep + cParam + cChain) := by
            linarith only [hmul]
          _ ≤ _ := by dsimp only [C₀] at hcoef ⊢; linarith only [hcoef]
      have hOver' : (2 * H) / σ + (8 * L + cPrep + (cParam : ℝ) + cChain) ≤
          (C₀ * L + C₀) / σ := by
        calc
          _ = (2 * H + (8 * L + cPrep + (cParam : ℝ) + cChain) * σ) / σ := by
            rw [add_div, mul_div_cancel_right₀ _ hσ.ne']
          _ ≤ _ := by
            apply (div_le_div_iff_of_pos_right hσ).2
            simpa only [mul_comm] using hOver
      rw [add_div] at hpK
      change (oraclePrefixComplexityNat O (stullVectorCode 2 p)
        (pairCode (stullVectorCode 2 q) []) : ℝ) ≤ G + (KD : ℝ)
      dsimp only [G]
      change _ ≤ (oracleComplexity O θ : ℝ) +
        (3 * (ε : ℝ) * (r : ℝ) / σ + 2 * H / σ) + 8 * L + cPrep at hpK
      linarith only [hcost, hkK', hpK, hPar, hOver']
  have hY : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
      (KY : ℝ) + a := by exact_mod_cast ha y y r t
  have hD : (KD : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
        (euclideanOne (dist x y)) y r t : ℝ) + b := by
    exact_mod_cast hb [] (euclideanOne (dist x y)) y r t
  have hKY : (KY : ℝ) ≤ (KD : ℝ) + G := by
    have h := Nat.floor_le hG
    have hcast : (KY : ℝ) ≤ (KD : ℝ) + (⌊G⌋₊ : ℝ) := by exact_mod_cast hPrecision
    linarith only [h, hcast]
  have hExtra : (C₀ * L + C₀) / σ + ((a : ℝ) + b) ≤ (C * L + C) / σ := by
    have hab : 0 ≤ (a : ℝ) + b := by positivity
    have hmul := mul_le_of_le_one_right hab hσ₁
    have hlog := mul_nonneg hab hL
    calc
      _ = (C₀ * L + C₀ + ((a : ℝ) + b) * σ) / σ := by
        symm
        rw [add_div, mul_div_cancel_right₀ _ hσ.ne']
      _ ≤ _ := by
        apply (div_le_div_iff_of_pos_right hσ).2
        dsimp only [C]
        repeat rw [add_mul]
        rw [add_mul] at hlog hmul
        linarith only [hmul, hlog]
  change _ ≤ _ + (oracleComplexity ∅ θ : ℝ) +
    3 * (ε : ℝ) * (r : ℝ) / σ + (C * L + C) / σ
  dsimp only [G] at hKY
  linarith only [hY, hD, hKY, hExtra]

/-- Lemma 9 for fixed `B`, `x`, `y`, and `ε`, at every pair of precisions. -/
theorem cholak_lemma9_at_points (B : Set ℕ) (x y : PlanePoint) (ε : ℚ) (hε : 0 < ε) :
    let O := oracleJoin B (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (η : ℚ) (r t : ℕ), 0 < σ → σ ≤ 1 →
      0 ≤ η → t < r →
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) ≤
        ((η : ℝ) + (ε : ℝ) / 2) * (r : ℝ) →
      LemmaNineSeparation B x y r t σ ε η →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
          (euclideanOne (dist x y)) y r t : ℝ) +
        (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
        3 * (ε : ℝ) * (r : ℝ) / σ + (C * Real.logb 2 ((r : ℝ) + 2) + C) / σ := by
  let O := oracleJoin B (pointOracle x)
  obtain ⟨C, hC, h⟩ := cholak_lemma9 B x
  obtain ⟨N, hN⟩ := h ε hε
  obtain ⟨c, hc⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat_twoScale
    2 2 (by decide) (by decide) O
  let M : ℕ := precisionComplexityNat (euclideanPresentation 2) O y (dyadicRadius N) + c
  refine ⟨C + (M : ℝ), by positivity, ?_⟩
  intro σ η r t hσ hσ₁ hη ht hy hs
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hML : 0 ≤ (M : ℝ) * L := by positivity
  have hExtra : (C * L + C) / σ + (M : ℝ) ≤
      ((C + (M : ℝ)) * L + (C + (M : ℝ))) / σ := by
    have hmul := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) M) hσ₁
    calc
      _ = (C * L + C + (M : ℝ) * σ) / σ := by
        symm
        rw [add_div, mul_div_cancel_right₀ _ hσ.ne']
      _ ≤ _ := by
        apply (div_le_div_iff_of_pos_right hσ).2
        rw [add_mul]
        linarith only [hmul, hML]
  change _ ≤ _ + (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (r : ℝ) / σ + ((C + (M : ℝ)) * L + (C + (M : ℝ))) / σ
  by_cases hr : N ≤ r
  · have hlarge := hN σ y η r t hσ hσ₁ hη hr ht hy hs
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith only [hlarge, hExtra, hM]
  · have hK := hc y y r t
    have hmono := euclideanPrecisionComplexityNat_scale_monotone 2 O y r N (le_of_not_ge hr)
    have hsmall : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
        (M : ℝ) := by
      exact_mod_cast hK.trans (Nat.add_le_add_right hmono c)
    have hbase : 0 ≤ (C * L + C) / σ := by positivity
    have hremainder : 0 ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
          (euclideanOne (dist x y)) y r t : ℝ) +
        (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
          3 * (ε : ℝ) * (r : ℝ) / σ := by positivity
    linarith only [hsmall, hExtra, hbase, hremainder]

end Kolmogorov.PointToSet.Cholak
