/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Lemma30

/-! # Rounded teal reconstruction: logarithmic profile deficits in Lemma 30 -/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

-- Separation from a common lower baseline for both teal profiles.
private theorem tealSeparation_of_baseline (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (ε : ℚ) (hε : 0 < ε)
    (hεκ : 4 * (ε : ℝ) ≤ σ - fs2408Kappa σ D) (hε2 : 4 * (ε : ℝ) ≤ σ / 2) :
    ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → 2 * a ≤ b + 1 → b ≤ C₀ * a → R ≤ b →
      σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - a) + μ * b ≤ fs2408Weight σ D * a →
      ∀ P : ℝ,
      (∀ s : ℕ, a ≤ s → s ≤ b → P ≤
        pinnedDistancePrecisionProfile A y s + σ * ((b : ℝ) - s)) →
      (∀ s : ℕ, a ≤ s → 2 * s ≤ b + 1 →
        P - σ * ((b : ℝ) - s) +
          fs2408Kappa σ D * ((b : ℝ) - 2 * s) ≤ pinnedDistancePrecisionProfile A y s) →
      ∀ η : ℚ, 0 ≤ η →
        (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P) →
        StullCircleSeparationSlope A x y b a σ ε η
          (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) := by
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  have hσD : σ < D := fs2408_sigma_lt_D hdim hDim
  obtain ⟨hκ0, -, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  have hα3 : fs2408Alpha σ D ≤ 1 + σ := min_le_right _ _
  obtain ⟨NL, hNL⟩ := fiedlerStull2408CapLong A x y hxy hσ hσ1 hc2 hc4 hdim hDim C₀ μ hμ
    ((ε : ℝ) / 2) (by positivity)
  obtain ⟨Cl, hCl, hloc⟩ :=
    pinnedDistance_localCompetitors A x y (pinnedDistanceSignedChordCoding_of_distinct A x y hxy)
  obtain ⟨C4, hC4c, R4, h4⟩ := hC4
  obtain ⟨NA, hNA⟩ := pinnedLemma31LogAbsorption_proved (C4 + Cl) (C4 + Cl) ((ε : ℝ) / 2)
    (by positivity) (by positivity) (by positivity)
  obtain ⟨Nb, hNb⟩ := exists_nat_gt (2 / (ε : ℝ))
  refine ⟨max NL (max R4 (max NA Nb)), ?_⟩
  intro a b ha hab ha2 hbC hR hmarg P hteal hG η hη hηu w hwy hnear hcircle hdeep
  let F := pinnedDistancePrecisionProfile A y
  have hNLb : NL ≤ b := le_trans (le_max_left _ _) hR
  have hR4b : R4 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hNAb : NA ≤ b :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR
  have hNbb : Nb ≤ b :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hεb : (1 : ℝ) / 2 ≤ (ε : ℝ) / 4 * b := by
    have h1 : 2 / (ε : ℝ) ≤ b := hNb.le.trans (by exact_mod_cast hNbb)
    rw [div_le_iff₀ hε₀] at h1
    linarith only [h1]
  have he : 0 ≤ (ε : ℝ) * b := mul_nonneg hε₀.le hbR
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hFnn : ∀ u, 0 ≤ F u := fun u => by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  set K := (advisedPrecisionComplexityNat 2 A w b
    (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ)
  set u := σ * ((b : ℝ) + Real.logb 2 (dist w y)) with hu
  have hm1 := min_le_left ((ε : ℝ) * b) (u - (ε : ℝ) * b)
  have hm2 := min_le_right ((ε : ℝ) * b) (u - (ε : ℝ) * b)
  change (η : ℝ) * (b : ℝ) + min ((ε : ℝ) * (b : ℝ)) (u - (ε : ℝ) * (b : ℝ)) ≤ K
  set a' := (b + 1) / 2 with ha'
  by_cases hdw : dist w y < stullRadius a'
  · -- Deep competitors: the signed-chord row at slope σ.
    have hI : ∀ v : ℕ, v ≤ b - a' → σ * (v : ℝ) -
        (C4 * Real.logb 2 ((b : ℝ) + 2) + C4) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedRadialDirection x y) y v b : ℝ) := by
      intro v hv
      have hvb : v ≤ b := hv.trans (Nat.sub_le _ _)
      have hrow := h4 v b hR4b hvb
      linarith only [hrow]
    obtain ⟨s, has, hsb, hds, hrow⟩ := hloc σ a' b _ η hσ.le hσ1 hη (by omega) (by omega) hI
      w hwy hdw hcircle hdeep
    change min (F s) ((η : ℝ) * (b : ℝ)) + u -
      (C4 * Real.logb 2 ((b : ℝ) + 2) + C4 + Cl * Real.logb 2 ((b : ℝ) + 2) + Cl) ≤ K at hrow
    have habs := hNA b hNAb
    have herr : C4 * Real.logb 2 ((b : ℝ) + 2) + C4 +
        Cl * Real.logb 2 ((b : ℝ) + 2) + Cl ≤ (ε : ℝ) / 2 * b := by
      linarith only [habs]
    have hts := hteal s (by omega) hsb
    change P ≤ F s + σ * ((b : ℝ) - s) at hts
    have hus : σ * ((b : ℝ) - s) ≤ u := by
      rw [hu]
      exact mul_le_mul_of_nonneg_left (by linarith only [hds]) hσ.le
    rcases le_total (F s) ((η : ℝ) * b) with hFs | hFs
    · rw [min_eq_left hFs] at hrow
      rcases hηu with h0 | hmarg'
      · subst h0
        have hsnn := hFnn s
        simp only [Rat.cast_zero, zero_mul] at hFs ⊢
        linarith only [hrow, herr, hsnn, hm2, he]
      · linarith only [hrow, herr, hts, hus, hmarg', hm1, he]
    · rw [min_eq_right hFs] at hrow
      linarith only [hrow, herr, hm2, he]
  · -- Shallow competitors: Theorem 11 and Lemma 29.
    push Not at hdw
    have hyw : y ≠ w := hwy.symm
    have hpos : 0 < dist w y := dist_pos.mpr hwy
    have hlogRadius (n : ℕ) : Real.logb 2 (dyadicRadius n) = -(n : ℝ) := by
      simp [dyadicRadius, Real.logb_pow, Real.logb_inv]
    have hrad (n : ℕ) : stullRadius n = dyadicRadius n := by
      simp [stullRadius, dyadicRadius, inv_pow]
    have hradius : stullRadius a ≤ (1 / 2 : ℝ) := by
      have : stullRadius a ≤ stullRadius 1 := by
        unfold stullRadius
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      simpa [stullRadius] using this
    have hsmall : dist y w < 1 := by
      rw [dist_comm]
      linarith only [hnear, hradius]
    have hrz : dyadicRadius b ≤ dist y w := by
      rw [dist_comm]
      have hb' : Real.logb 2 (dyadicRadius b) ≤ Real.logb 2 (dist w y) := by
        rw [hlogRadius]
        linarith only [hdeep]
      exact (Real.logb_le_logb (by norm_num) (dyadicRadius_pos b) hpos).mp hb'
    set t := pinnedChordDyadicPrecision y w hyw b hsmall hrz with ht_def
    obtain ⟨htlo, hthi⟩ := pinnedChordDyadicPrecision_log y w hyw b hsmall hrz
    rw [dist_comm] at htlo hthi
    change (t : ℝ) ≤ -Real.logb 2 (dist w y) at htlo
    have hta' : t ≤ a' := by
      have hm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by rw [hrad]; exact dyadicRadius_pos _) hdw
      rw [hrad, hlogRadius] at hm
      have : (t : ℝ) ≤ a' := by linarith only [htlo, hm]
      exact_mod_cast this
    have hat : a ≤ t := by
      have hm := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos
        (show dist w y < dyadicRadius a by rw [← hrad]; exact hnear)
      rw [hlogRadius] at hm
      have : (a : ℝ) < (t : ℝ) + 1 := by linarith only [hthi, hm]
      have : a < t + 1 := by exact_mod_cast this
      omega
    have h2t : 2 * t ≤ b + 1 := by omega
    have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
    have hmt : σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - t) + μ * b ≤
        fs2408Weight σ D * t := by
      have hc : 0 ≤ σ * (1 + σ - fs2408Alpha σ D) :=
        mul_nonneg hσ.le (sub_nonneg.mpr hα3)
      obtain ⟨hW0, -⟩ := fs2408_weight_pos hσ hσ1 hσD
      have hleft := mul_le_mul_of_nonneg_left (sub_le_sub_left hatR (b : ℝ)) hc
      have hright := mul_le_mul_of_nonneg_left hatR hW0.le
      exact (add_le_add hleft (le_refl (μ * (b : ℝ)))).trans (hmarg.trans hright)
    have hrow := hNL b hNLb w hyw hsmall hrz hcircle h2t
      (hbC.trans (Nat.mul_le_mul_left C₀ hat)) hmt (η : ℝ) hη'
    rw [← ht_def] at hrow
    change min ((η : ℝ) * (b : ℝ)) (F t) + σ * ((b : ℝ) - t) -
      fs2408Kappa σ D * ((b : ℝ) - 2 * t) - (ε : ℝ) / 2 * b ≤ K at hrow
    have hgt := hG t hat h2t
    change P - σ * ((b : ℝ) - t) + fs2408Kappa σ D * ((b : ℝ) - 2 * t) ≤ F t at hgt
    -- At the actual rounded precision, the gain covers the cap-row error
    -- and the separation loss simultaneously.
    have hgain : (ε : ℝ) * b ≤ σ * ((b : ℝ) - t) -
        fs2408Kappa σ D * ((b : ℝ) - 2 * t) - (ε : ℝ) / 2 * b := by
      have hrounded : 4 * (ε : ℝ) * b - 1 / 2 ≤ σ * ((b : ℝ) - t) -
          fs2408Kappa σ D * ((b : ℝ) - 2 * t) := by
        rcases le_total (σ - 2 * fs2408Kappa σ D) 0 with h | h
        · have hmul := mul_le_mul_of_nonneg_right hεκ hbR
          have ht' := mul_nonpos_of_nonpos_of_nonneg h
            (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)
          nlinarith only [hmul, ht']
        · have hround : (2 : ℝ) * t ≤ b + 1 := by exact_mod_cast h2t
          have hmul := mul_le_mul_of_nonneg_left hround h
          have hb' := mul_le_mul_of_nonneg_right hε2 hbR
          nlinarith only [hmul, hb', hκ0.le, hσ1]
      linarith only [hrounded, hεb, he]
    rcases le_total ((η : ℝ) * b) (F t) with hFt | hFt
    · rw [min_eq_left hFt] at hrow
      linarith only [hrow, hgain, hm1]
    · rw [min_eq_right hFt] at hrow
      rcases hηu with h0 | hmarg'
      · subst h0
        have htnn := hFnn t
        simp only [Rat.cast_zero, zero_mul] at hFt ⊢
        linarith only [hrow, hgain, htnn, hm1]
      · linarith only [hrow, hgt, hmarg', hm1, he]

/-- Fiedler–Stull (arXiv:2408.00889v2), Lemma 30: the charged-advice
reconstruction ingredient for (25), with rounded integer endpoints and
logarithmic profile deficits.

Fix an oracle `A`, distinct points `x, y`, and `0 < σ ≤ 1`. Assume the
fixed-pair direction information bounds (C2) at the pin and (C4) at the
target, expressed by `FiedlerStull2408C2` and `FiedlerStull2408C4`, and
the retention of the target's information relative to the pin (C3),
expressed by `PinnedConditionC4`. Assume also the pin dimension bounds
`σ < dim^A(x)` and `Dim^A(x) ≤ D`.

For fixed ratio bound `C₀`, positive chord margin coefficient `μ`, and
fixed nonnegative deficit coefficient `L`, consider integer endpoints
`1 ≤ a < b` with `2*a ≤ b+1` (the rounded half-endpoint constraint),
`b ≤ C₀*a`, and the displayed strict chord margin. Require the teal
profile inequality at every integer `a ≤ s ≤ b` and the enhanced teal
inequality at every integer `s ≥ a` with `2*s ≤ b+1`, each with the
common allowance `L * (log₂(b+2)+1)`. For every `δ > 0`, uniformly
over such intervals with sufficiently large `b`, there is advice
`τ` for which the three-precision reconstruction cost of `y` from
its distance to `x` and its precision-`a` approximation, relative to
`A ⊕ pointOracle x`, plus the complexity of that advice in the same
oracle, is at most `δ*b`. The full real-endpoint Lemma 30, including
its interval hypotheses and final complexity comparison, is not
established by this ingredient alone. -/
theorem fiedlerStull2408_teal_reconstruction_with_deficit
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y)
    (hc3 : PinnedConditionC4 A x y)
    (hc4 : FiedlerStull2408C4 A σ x y)
    (hdim : ENNReal.ofReal σ <
      (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
      ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (L : ℝ) (hL : 0 ≤ L) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℕ,
      1 ≤ a → a < b → 2*a ≤ b+1 → b ≤ C₀*a → R ≤ b →
      σ*(1+σ-fs2408Alpha σ D)*((b : ℝ)-a) + μ*b ≤
        fs2408Weight σ D*a →
      let F := pinnedDistancePrecisionProfile A y
      let H := L * (Real.logb 2 ((b : ℝ)+2)+1)
      (∀ s : ℕ, a ≤ s → s ≤ b →
        F b ≤ F s + σ*((b : ℝ)-s) + H) →
      (∀ s : ℕ, a ≤ s → 2*s ≤ b+1 →
        F b - σ*((b : ℝ)-s) + fs2408Kappa σ D*((b : ℝ)-2*s) ≤ F s + H) →
      ∃ (τ : BitString) (M : ℕ),
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y
          (dist x y) b b a τ ≤ (M : ENat) ∧
        (M : ℝ) + (oracleComplexity (oracleJoin A (pointOracle x)) τ : ℝ) ≤ δ*b := by
  intro δ hδ
  have hσD : σ < D := fs2408_sigma_lt_D hdim hDim
  obtain ⟨-, hκσ, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  obtain ⟨ε, hε₀, hε₁⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (min (δ * σ / 14) ((σ - fs2408Kappa σ D) / 4)) (σ / 8) by
      have : 0 < σ - fs2408Kappa σ D := sub_pos.mpr hκσ
      positivity)
  have hε : 0 < ε := by exact_mod_cast hε₀
  have hεδ : (ε : ℝ) < δ * σ / 14 :=
    hε₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεκ : 4 * (ε : ℝ) ≤ σ - fs2408Kappa σ D := by
    have hh := hε₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith only [hh]
  have hε2 : 4 * (ε : ℝ) ≤ σ / 2 := by
    have hh := hε₁.trans_le (min_le_right _ _)
    linarith only [hh]
  obtain ⟨C, hC, N, hRec⟩ := pinnedDistance_separation_reconstruction A x y ε hε
  obtain ⟨RS, hS⟩ := tealSeparation_of_baseline A x y hxy hσ hσ1 hc2 hc3 hc4 hdim hDim
    C₀ μ hμ ε hε hεκ hε2
  obtain ⟨NA, hNA⟩ := pinnedLemma31LogAbsorption_proved C C (δ * σ / 4) hC hC (by positivity)
  obtain ⟨NH, hNH⟩ := pinnedLemma31LogAbsorption_proved L L (δ / 4) hL hL (by positivity)
  refine ⟨max N (max RS (max NA NH)), ?_⟩
  intro a b ha hab ha2 hbC hR hmarg
  dsimp only
  intro hteal hG
  let F := pinnedDistancePrecisionProfile A y
  let H := L * (Real.logb 2 ((b : ℝ) + 2) + 1)
  let P := F b - H
  have hNb : N ≤ b := (le_max_left _ _).trans hR
  have hRSb : RS ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hNAb : NA ≤ b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hNHb : NH ≤ b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hlog : 0 ≤ Real.logb 2 ((b : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hbR])
  have hH0 : 0 ≤ H := mul_nonneg hL (by linarith only [hlog])
  have hPb : P ≤ F b := sub_le_self _ hH0
  have hbase (s : ℕ) (has : a ≤ s) (hsb : s ≤ b) :
      P ≤ F s + σ * ((b : ℝ) - s) := by
    have hh := hteal s has hsb
    change F b ≤ F s + σ * ((b : ℝ) - s) + H at hh
    dsimp only [P]
    linarith only [hh]
  have hbaseG (s : ℕ) (has : a ≤ s) (hsb : 2 * s ≤ b + 1) :
      P - σ * ((b : ℝ) - s) + fs2408Kappa σ D * ((b : ℝ) - 2 * s) ≤ F s := by
    have hh := hG s has hsb
    change F b - σ * ((b : ℝ) - s) + fs2408Kappa σ D * ((b : ℝ) - 2 * s) ≤ F s + H at hh
    dsimp only [P]
    linarith only [hh]
  obtain ⟨τ, M, hthree, hM⟩ := hRec σ a b P hσ hσ1 hab hNb hPb
    (hS a b ha hab ha2 hbC hRSb hmarg P hbase hbaseG)
  refine ⟨τ, M, hthree, hM.trans ?_⟩
  have habs := hNA b hNAb
  have hH : H ≤ δ / 4 * b := by
    have hh := hNH b hNHb
    dsimp only [H]
    linarith only [hh]
  have h1 : 7 * (ε : ℝ) * b / σ ≤ δ / 2 * b := by
    rw [div_le_iff₀ hσ]
    have hmul := mul_le_mul_of_nonneg_right hεδ.le hbR
    nlinarith only [hmul]
  have h2 : (C * Real.logb 2 ((b : ℝ) + 2) + C) / σ ≤ δ / 4 * b := by
    rw [div_le_iff₀ hσ]
    linarith only [habs]
  have hdiff : F b - P = H := by dsimp only [P]; ring
  change F b - P + 7 * (ε : ℝ) * b / σ +
      (C * Real.logb 2 ((b : ℝ) + 2) + C) / σ ≤ δ * b
  rw [hdiff]
  linarith only [hH, h1, h2]

end

end Kolmogorov.PointToSet
