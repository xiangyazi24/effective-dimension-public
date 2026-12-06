/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.BoundedDrawdownProjection
import EffectiveDimension.Distance.FiedlerStullLemma42

/-!
# Fiedler–Stull (2309.11701), Lemma 42, from the projection saving at one loss

The competitor bounds and the teal reconstruction of Lemma 42 use the
projection estimate of Proposition 40 once, at a loss proportional to the
requested slack. Here that estimate is assumed at a single loss
(`FiedlerStullProjectionRowAt`), and the conclusions hold for every slack
above the corresponding multiple of it. This is what a pin of lower
dimension at least one with a small positive gap to its upper dimension
provides.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

private def chordLog (b : ℕ) : ℝ := Real.logb 2 ((b : ℝ) + 2)

private theorem chordLog_nonneg (b : ℕ) : 0 ≤ chordLog b :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) b])

private theorem chordLog_mono {a b : ℕ} (h : a ≤ b) : chordLog a ≤ chordLog b :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (by have : (a : ℝ) ≤ b := by exact_mod_cast h
        linarith)

/-- Long chords with an arbitrary cap height (Fiedler–Stull, Lemma 42), from
the projection saving at the single loss `ε / 2` at scale ratio `2 C₀`. -/
theorem fiedlerStullCapLong_of_rowAt (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y) (C₀ : ℕ)
    (ε : ℚ) (hε : 0 < ε) (hProj : FiedlerStullProjectionRowAt A x C₀ (ε / 2)) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r →
        r ≤ C₀ * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        ∀ η : ℝ, 0 ≤ η →
          min (η * (r : ℝ))
              (pinned28PointK A y (pinnedChordDyadicPrecision y z hyz r hsmall hrz)) +
            ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) -
              (ε : ℝ) * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r
            (advisedCapAdvice 2 (by decide) A y η r) : ℝ) := by
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨k, Cc, _, hdir⟩ := pinned28ChordPrefix_of_C2 A x y hxy hc2
  obtain ⟨Np, hNp⟩ := hProj Cc
  obtain ⟨cL, hcL, hL⟩ := pinnedLemma29_at_points A x y
  obtain ⟨cF, hF⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 3 (by decide) (by decide) A
  obtain ⟨cM, hcM, NM, hmix⟩ := pinned28AdvisedMixedNoninterference A x y hc4
  obtain ⟨p, hp, hprofile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  let E := cL + (cF : ℝ) + cM + p
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨NE, hNE⟩ := pinnedLemma31LogAbsorption_proved E E ((ε : ℝ) / 2) hE hE (by positivity)
  refine ⟨max (4 * (k + 1) * (C₀ + 1)) (max (2 * Np + 2) (max NM NE)), ?_⟩
  intro r hr z hyz hsmall hrz heq hs2 hsC η hη
  let σ := advisedCapAdvice 2 (by decide) A y η r
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let T := s - k
  let v := pinnedChordDirection y z
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hr1 : 4 * (k + 1) * (C₀ + 1) ≤ r := (le_max_left _ _).trans hr
  have hrNp : 2 * Np + 2 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrNM : NM ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hrNE : NE ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  change 2 * s ≤ r at hs2
  change r ≤ C₀ * s at hsC
  -- s is large compared to k
  have hks : 2 * k ≤ s := by
    by_contra hbad
    push Not at hbad
    have : C₀ * s ≤ C₀ * (2 * k) := Nat.mul_le_mul_left _ hbad.le
    nlinarith
  have hRN : Np ≤ R := by dsimp [R]; omega
  have hTR : T ≤ R := by dsimp [T, R]; omega
  have hRT : R ≤ (2 * C₀) * T := by
    have h1 : R ≤ C₀ * s := by dsimp [R]; omega
    have h2 : s ≤ 2 * T := by dsimp [T]; omega
    calc R ≤ C₀ * s := h1
      _ ≤ C₀ * (2 * T) := Nat.mul_le_mul_left _ h2
      _ = 2 * C₀ * T := by ring
  have hRand : ∀ u : ℕ, u ≤ T →
      (u : ℝ) - (Cc : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ) := by
    intro u hu
    exact hdir z hyz heq.symm r hsmall hrz u hu
  have hP := hNp R T v hRN hTR hRT (pinnedChordDirection_unit y z hyz) hRand
  let w := euclideanAppend (euclideanOne (projectionScalar v x)) v
  have hFσ : (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
      A x w R R σ : ℝ) ≤ stullProjectionConditionalInformation A x v R + (cF : ℝ) := by
    simp only [stullProjectionConditionalInformation, stullProjectionConditionPoint]
    exact_mod_cast hF σ x w R R
  have hL' : (advisedPrecisionComplexityNat 2 A y s σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y R r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
          A x w R R σ : ℝ) + pinned28Log cL r := by
    simpa only [pinned28Log, add_assoc] using hL z σ r hyz heq.symm hsmall hrz
  have hMix := hmix η hη R r hrNM (Nat.sub_le _ _)
  change pinned28PointK A x R - pinned28Log cM r ≤
    (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A x y R r σ : ℝ) at hMix
  have hProf := (abs_le.mp ((hprofile η hη r).2 s hsr)).1
  change -pinned28Log p r ≤ (advisedPrecisionComplexityNat 2 A y s σ : ℝ) -
    min (η * (r : ℝ)) (pinned28PointK A y s) at hProf
  have hErr := hNE r hrNE
  change pinned28Log E r ≤ (ε : ℝ) / 2 * (r : ℝ) at hErr
  have hLogE : pinned28Log E r = pinned28Log cL r + pinned28Log (cF : ℝ) r +
      pinned28Log cM r + pinned28Log p r := by dsimp [E, pinned28Log]; ring
  rw [hLogE] at hErr
  have hcF : (cF : ℝ) ≤ pinned28Log (cF : ℝ) r := by
    have hq : 0 ≤ (cF : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _) (chordLog_nonneg r)
    unfold pinned28Log; linarith only [hq]
  have hRr : (R : ℝ) = (r : ℝ) - (s : ℝ) := by
    dsimp [R]; push_cast [hsr]; ring
  have hRle : (R : ℝ) ≤ r := by rw [hRr]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hδR := mul_le_mul_of_nonneg_left hRle (show (0:ℝ) ≤ (ε:ℝ)/2 by positivity)
  have hPK : pinnedDistancePrecisionProfile A x R = pinned28PointK A x R := rfl
  change min (η * (r : ℝ)) (pinned28PointK A y s) + ((r : ℝ) - (s : ℝ)) - (ε : ℝ) * (r : ℝ) ≤
    (advisedPrecisionComplexityNat 2 A z r σ : ℝ)
  push_cast at hP
  rw [hPK] at hP
  linarith only [hP, hFσ, hL', hMix, hProf, hErr, hcF, hRr, hδR]

/-- The clipped competitor row on intervals of ratio at most `C₀`, for every
cap height, from the projection saving at the single loss `ε / 4`. Each exact-circle competitor within `2^{-a}` of `y` has fine
complexity at least the clipped profile at its chord depth plus the
remaining unit-rate bits. -/
theorem fiedlerStullCapCompetitors_of_rowAt (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y) (C₀ : ℕ)
    (ε : ℚ) (hε : 0 < ε) (hProj : FiedlerStullProjectionRowAt A x C₀ (ε / 2 / 2)) :
    ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ C₀ * a → R ≤ b →
      ∀ η : ℝ, 0 ≤ η →
      ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
        dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
        ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
          min (pinnedDistancePrecisionProfile A y s) (η * (b : ℝ)) +
              ((b : ℝ) + Real.logb 2 (dist w y)) - (ε : ℝ) * (b : ℝ) ≤
            (advisedPrecisionComplexityNat 2 A w b
              (advisedCapAdvice 2 (by decide) A y η b) : ℝ) := by
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨NS, hS⟩ := fiedlerStullCapShort A x y hxy hC5 ((ε : ℝ) / 2) (by positivity)
  obtain ⟨NL, hL⟩ := fiedlerStullCapLong_of_rowAt A x y hxy hc2 hc4 C₀ (ε / 2) (by positivity) hProj
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨NA, hNA⟩ := pinnedLemma31LogAbsorption_proved CG (CG + 2) ((ε : ℝ) / 2)
    hCG (by positivity) (by positivity)
  refine ⟨max (max NS NL) NA, ?_⟩
  intro a b ha hab hbC hR η hη w hwy hnear hcircle hdeep
  have hyw : y ≠ w := hwy.symm
  have hpos : 0 < dist w y := dist_pos.mpr hwy
  obtain ⟨has, hsb, hceil, hround, hd₀, _⟩ :=
    interval_roundChordDepth a b (dist w y) hpos hnear hdeep
  set s := ⌈-Real.logb 2 (dist w y)⌉₊ with hs_def
  have hradius : stullRadius a ≤ (1 / 2 : ℝ) := by
    have : stullRadius a ≤ stullRadius 1 := by
      unfold stullRadius
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    simpa [stullRadius] using this
  have hsmall : dist y w < 1 := by rw [dist_comm]; linarith
  have hrz : dyadicRadius b ≤ dist y w := by
    rw [dist_comm]
    have hmono : dyadicRadius b ≤ dyadicRadius s := by
      unfold dyadicRadius
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsb
    exact hmono.trans hd₀
  set t := pinnedChordDyadicPrecision y w hyw b hsmall hrz with ht_def
  obtain ⟨htlo, hthi⟩ := pinnedChordDyadicPrecision_log y w hyw b hsmall hrz
  rw [dist_comm] at htlo hthi
  change (t : ℝ) ≤ -Real.logb 2 (dist w y) at htlo
  change -Real.logb 2 (dist w y) < (t : ℝ) + 1 at hthi
  -- `s` is `t` or `t + 1`.
  have hts : t ≤ s := by exact_mod_cast htlo.trans hceil
  have hst : s ≤ t + 1 := by
    have : (s : ℝ) < (t : ℝ) + 2 := by linarith
    have : s < t + 2 := by exact_mod_cast this
    omega
  have hat : a ≤ t := by
    have hlogRadius (n : ℕ) : Real.logb 2 (dyadicRadius n) = -(n : ℝ) := by
      simp [dyadicRadius, Real.logb_pow, Real.logb_inv]
    have hrad : stullRadius a = dyadicRadius a := by
      simp [stullRadius, dyadicRadius, inv_pow]
    have hm := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos
      (show dist w y < dyadicRadius a by rw [← hrad]; exact hnear)
    rw [hlogRadius] at hm
    have : (a : ℝ) < (t : ℝ) + 1 := by linarith
    have : a < t + 1 := by exact_mod_cast this
    omega
  have hcirc : dist x w = dist x y := hcircle
  -- The chord bound at depth `t`.
  have hchord : min (η * (b : ℝ)) (pinned28PointK A y t) + ((b : ℝ) - (t : ℝ)) -
      (ε : ℝ) / 2 * (b : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A w b (advisedCapAdvice 2 (by decide) A y η b) : ℝ) := by
    rcases le_total b (2 * t) with hshort | hlong
    · exact hS b (by omega) w hyw hsmall hrz hcirc hshort η hη
    · have hC : b ≤ C₀ * t := hbC.trans (Nat.mul_le_mul_left C₀ hat)
      have h := hL b (by omega) w hyw hsmall hrz hcirc hlong hC η hη
      push_cast at h
      exact h
  -- One-step growth from `t` to `s`.
  have hgrow : pinned28PointK A y s - pinned28PointK A y t ≤
      2 * ((s : ℝ) - (t : ℝ)) + CG * Real.logb 2 ((s : ℝ) + 2) + CG := hG t s hts
  have hst' : (s : ℝ) - (t : ℝ) ≤ 1 := by
    have : (s : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hst
    linarith
  have hlogsb : Real.logb 2 ((s : ℝ) + 2) ≤ chordLog b := chordLog_mono hsb
  have habs : CG * chordLog b + (CG + 2) ≤ (ε : ℝ) / 2 * (b : ℝ) := hNA b (by omega)
  refine ⟨s, has, hsb, hceil, ?_⟩
  have hFs : pinnedDistancePrecisionProfile A y s ≤
      pinned28PointK A y t + 2 + CG * chordLog b + CG := by
    change pinned28PointK A y s ≤ _
    nlinarith only [hgrow, hst', hlogsb, hCG]
  have hmin : min (pinnedDistancePrecisionProfile A y s) (η * (b : ℝ)) ≤
      min (η * (b : ℝ)) (pinned28PointK A y t) + 2 + CG * chordLog b + CG := by
    rcases le_total (η * (b : ℝ)) (pinned28PointK A y t) with h | h
    · rw [min_eq_left h]
      have := min_le_right (pinnedDistancePrecisionProfile A y s) (η * (b : ℝ))
      have : 0 ≤ CG * chordLog b := mul_nonneg hCG (chordLog_nonneg b)
      linarith
    · rw [min_eq_right h]
      have := min_le_left (pinnedDistancePrecisionProfile A y s) (η * (b : ℝ))
      linarith
  linarith only [hchord, hmin, habs, htlo]

/-- Fiedler–Stull, Lemma 42, with the projection saving known at the single
loss `ε / 4` only: on a teal interval `[a, b]` with `b ≤ C₀ a`, the
three-precision term plus the cost of the cap advice is at most `δ b`, for
every `δ > 12 ε`. -/
theorem fiedlerStullTealReconstruction_of_rowAt (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y) (C₀ : ℕ)
    (ε : ℚ) (hε : 0 < ε) (hεs : (ε : ℝ) < 1 / 16)
    (hProj : FiedlerStullProjectionRowAt A x C₀ (ε / 2 / 2)) :
    ∀ δ : ℝ, 12 * (ε : ℝ) < δ → ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ C₀ * a → R ≤ b →
      PinnedDistanceTealInterval (pinnedDistancePrecisionProfile A y) a b →
      ∃ (σ : BitString) (M : ℕ),
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          b b a σ ≤ (M : ENat) ∧
        (M : ℝ) + (oracleComplexity (oracleJoin A (pointOracle x)) σ : ℝ) ≤
          δ * (b : ℝ) := by
  let F := pinnedDistancePrecisionProfile A y
  let B := oracleJoin A (pointOracle x)
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨CC, hCC, hC⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨CL, hCL, hL⟩ := stull_pinnedLemma12 A x
  obtain ⟨CS, hS⟩ := oracleComplexity_le_length_add_log B
  intro δ hδ
  have hε₀ : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hεδ : (ε : ℝ) < δ / 12 := by linarith only [hδ]
  obtain ⟨CP₀, hP⟩ := interval_cap_parameter ε hε
  let Czero := oracleComplexity ∅ (stullParameterWord ε (0 : ℚ))
  let CP := max CP₀ Czero
  obtain ⟨NL, hNL⟩ := hL ε hε
  obtain ⟨NH, hNH⟩ := fiedlerStullCapCompetitors_of_rowAt A x y hxy hc2 hc4 hC5 C₀ ε hε hProj
  have hF₀ : 0 ≤ F 0 := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  obtain ⟨NG, hNG⟩ := pinnedLemma31LogAbsorption_proved CG (CG + F 0)
    ((ε : ℝ) / 2) hCG (by positivity) (by positivity)
  obtain ⟨NC, hNC⟩ := pinnedLemma31LogAbsorption_proved CC CC
    ((ε : ℝ) / 2) hCC hCC (by positivity)
  obtain ⟨NR, hNR⟩ := pinnedLemma31LogAbsorption_proved
    (CL + 2) (CL + (CP : ℝ) + |CS| + 4) (ε : ℝ)
    (by positivity) (by positivity) hε₀
  refine ⟨max (max NL NH) (max NG (max NC NR)), ?_⟩
  intro a b ha hab hbC hR hteal
  have hB : 0 < b := by omega
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hB
  have hG' : ∀ i : ℕ, i ≤ b →
      F b - F i ≤ 2 * ((b : ℝ) - i) + CG * chordLog b + CG := by
    intro i hi
    exact hG i b hi
  have hGlog : CG * chordLog b + (CG + F 0) ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNG b (by omega)
  have hClog : CC * chordLog b + CC ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNC b (by omega)
  have hRlog : (CL + 2) * chordLog b + (CL + (CP : ℝ) + |CS| + 4) ≤
      (ε : ℝ) * (b : ℝ) := hNR b (by omega)
  have hFub : F b ≤ 3 * (b : ℝ) := by
    have hg := hG' 0 (Nat.zero_le b)
    push_cast at hg
    nlinarith only [hg, hGlog,
      mul_le_mul_of_nonneg_right (show (ε : ℝ) / 2 ≤ 1 by linarith) hbr.le]
  let P := F b
  have hbase : ∀ s : ℕ, a ≤ s → s ≤ b → P ≤ F s + ((b : ℝ) - s) :=
    fun s hs hs' => pinnedDistanceTeal_cap_baseline F hteal hs hs'
  have hparam : ∃ η : ℚ, 0 ≤ η ∧
      P - 4 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) ∧
      (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P) ∧
      oracleComplexity ∅ (stullParameterWord ε η) ≤ CP := by
    by_cases hlarge : 4 * (ε : ℝ) * (b : ℝ) ≤ P
    · obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hP P b hB hlarge hFub
      exact ⟨η, hη, hηl, Or.inr hηu, hηcost.trans (le_max_left _ _)⟩
    · refine ⟨0, le_rfl, ?_, Or.inl rfl, le_max_right CP₀ Czero⟩
      push_cast
      linarith only [lt_of_not_ge hlarge]
  obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hparam
  have hκb : 0 ≤ (ε : ℝ) * (b : ℝ) := mul_nonneg hε₀.le hbr.le
  let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
  have hη' : 0 ≤ (η : ℝ) := by exact_mod_cast hη
  have hcap := hC (η : ℝ) hη' b
  have hcap' : (advisedPrecisionComplexityNat 2 A y b σ : ℝ) ≤
      ((η : ℝ) + (ε : ℝ) / 2) * (b : ℝ) := by
    have hf := le_abs_self ((advisedPrecisionComplexityNat 2 A y b σ : ℝ) -
      min ((η : ℝ) * (b : ℝ)) (F b))
    have hu : |(advisedPrecisionComplexityNat 2 A y b σ : ℝ) -
      min ((η : ℝ) * (b : ℝ)) (F b)| ≤ CC * chordLog b + CC :=
      hcap.2 b le_rfl
    linarith only [hf, hu, hClog, min_le_left ((η : ℝ) * (b : ℝ)) (F b)]
  have hcomp := hNH a b ha hab.le hbC (le_trans (le_max_right _ _) (le_trans
    (le_max_left _ _) hR)) (η : ℝ) hη'
  have hsep : StullCircleSeparation A x y b a ε η σ := by
    rcases hηu with hzero | hmargin
    · subst η
      intro w hwy hnear hwcircle hdeep
      obtain ⟨s, _, _, _, hs⟩ := hcomp w hwy hnear hwcircle hdeep
      have hFs : 0 ≤ F s := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
      change 0 ≤ pinnedDistancePrecisionProfile A y s at hFs
      simp only [Rat.cast_zero, zero_mul, min_eq_right hFs, zero_add] at hs ⊢
      exact (min_le_right _ _).trans (by simpa only [σ, Rat.cast_zero] using hs)
    · apply stullCircleSeparation_of_capped_profile A x y a b ε η σ F P hbase
      · linarith only [hmargin, hκb]
      · exact hcomp
  have hword : (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) ≤ CP := by
    exact_mod_cast hηcost
  let budget := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (b : ℝ) + CL * chordLog b + CL
  have hbudget : 0 ≤ budget := by
    dsimp only [budget]; have := chordLog_nonneg b; positivity
  have hfirst : stullThreePrecisionComplexity B y (dist x y) b b a σ ≤
      (⌊budget⌋₊ : ENat) :=
    (hNL y η σ b a hη (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR))
      hab hcap' hsep).1
  have hMax : max 0 (F b - (η : ℝ) * (b : ℝ)) = F b - (η : ℝ) * (b : ℝ) := by
    apply max_eq_right
    rcases hηu with hzero | hmargin
    · subst η
      have hFb : 0 ≤ F b := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
      simpa using hFb
    · change (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ F b at hmargin
      linarith only [hmargin, hκb]
  have hlength : (σ.length : ℝ) ≤ F b - (η : ℝ) * (b : ℝ) + CC * chordLog b + CC := by
    have hl : (σ.length : ℝ) ≤ max 0 (F b - (η : ℝ) * (b : ℝ)) +
        CC * chordLog b + CC := hcap.1
    simpa only [hMax] using hl
  have hlength' : (σ.length : ℝ) ≤ 4 * (b : ℝ) := by
    nlinarith only [hlength, hFub, hClog, mul_nonneg hη' hbr.le,
      mul_le_mul_of_nonneg_right (show (ε : ℝ) / 2 ≤ 1 by linarith) hbr.le]
  have hlengthlog : Real.logb 2 ((σ.length : ℝ) + 1) ≤ 2 + chordLog b := by
    have hexp : (σ.length : ℝ) + 1 ≤ 4 * ((b : ℝ) + 2) := by linarith only [hlength']
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (σ.length : ℝ) + 1 by positivity) hexp
    rw [Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity : (b : ℝ) + 2 ≠ 0)] at hh
    have hfour : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hfour] at hh
    exact hh
  refine ⟨σ, ⌊budget⌋₊, hfirst, ?_⟩
  have hfloor : (⌊budget⌋₊ : ℝ) ≤ budget := Nat.floor_le hbudget
  have hcharge := hS σ
  change (⌊budget⌋₊ : ℝ) ≤ (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (b : ℝ) + CL * chordLog b + CL at hfloor
  change F b - 4 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) at hηl
  change (⌊budget⌋₊ : ℝ) + (oracleComplexity B σ : ℝ) ≤ δ * (b : ℝ)
  have hlogn : 0 ≤ chordLog b := chordLog_nonneg b
  nlinarith only [hfloor, hword, hcharge, hlengthlog, hlength, hClog, hηl,
    hκb, hRlog, le_abs_self CS, hlogn, hCC,
    mul_le_mul_of_nonneg_right (show 12 * (ε : ℝ) ≤ δ by linarith) hbr.le]

end

end Kolmogorov.PointToSet
