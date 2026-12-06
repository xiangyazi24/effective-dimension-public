/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma31Chords
import EffectiveDimension.Distance.FiedlerStull2408Yellow
import EffectiveDimension.Projections.FiedlerStull2408Theorem11

/-!
# Fiedler–Stull (2408.00889), Lemma 30: competitor bounds on teal intervals

On a teal interval `[a, b]` of the §4.1 partition, a competitor `z` on the circle
through `y` around the pin `x` at chord depth `s` (`|y - z| ≈ 2^{-s}`) satisfies

  `K^{A,G}_b(z) ≥ min(η b, K^A_s(y)) + σ (b - s) - κ (b - 2 s) - ε b`,
  `κ = σ(α - σ)/α`, `α = min{D, 1 + σ}`,

for long chords (`2 s ≤ b + 1`): Lemma 29 and Theorem 11 for the projection of `x`
in the chord direction, with `t ≈ s` and `r = b - s`. The direction hypothesis of
Theorem 11 comes from (C2) at slope `σ` (`pinned28ChordPrefix_of_slope`), and the
retention of `y` from (C3) (`PinnedConditionC4` here).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- `α = min{D, 1 + σ}` of Fiedler–Stull (2408.00889), §4. -/
def fs2408Alpha (σ D : ℝ) : ℝ := min D (1 + σ)

/-- `κ = σ(α - σ)/α`, the loss rate of Theorem 11. -/
def fs2408Kappa (σ D : ℝ) : ℝ := σ * (fs2408Alpha σ D - σ) / fs2408Alpha σ D

/-- The coefficient `α + σ + σ² - σα` in the hypothesis of Theorem 11. -/
def fs2408Weight (σ D : ℝ) : ℝ :=
  fs2408Alpha σ D + σ + σ ^ 2 - σ * fs2408Alpha σ D

/-- Condition (C2) of Fiedler–Stull (2408.00889):
`K^{A,x}_r(e) ≥ σ r - O(log r)` for the direction `e = (y - x)/|y - x|`. -/
def FiedlerStull2408C2 (A : Set ℕ) (σ : ℝ) (x y : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
    σ * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
      (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
        (pinnedRadialDirection x y) (dyadicRadius r) : ℝ)

theorem fs2408_alpha_bounds {σ D : ℝ} (hσ1 : σ ≤ 1) (hσD : σ < D) :
    σ < fs2408Alpha σ D ∧ fs2408Alpha σ D ≤ 2 := by
  unfold fs2408Alpha
  exact ⟨lt_min hσD (by linarith), (min_le_right _ _).trans (by linarith)⟩

theorem fs2408_kappa_bounds {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D) :
    0 < fs2408Kappa σ D ∧ fs2408Kappa σ D < σ ∧
      σ - fs2408Kappa σ D = σ ^ 2 / fs2408Alpha σ D := by
  obtain ⟨h1, -⟩ := fs2408_alpha_bounds hσ1 hσD
  have hα : 0 < fs2408Alpha σ D := by linarith
  unfold fs2408Kappa
  refine ⟨by apply div_pos <;> nlinarith, ?_, ?_⟩
  · rw [div_lt_iff₀ hα]; nlinarith
  · field_simp; ring

theorem fs2408_weight_pos {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D) :
    0 < fs2408Weight σ D ∧ fs2408Weight σ D ≤ 4 := by
  obtain ⟨h1, h2⟩ := fs2408_alpha_bounds hσ1 hσD
  unfold fs2408Weight
  constructor <;> nlinarith

theorem fs2408_sigma_lt_D {A : Set ℕ} {x : PlanePoint} {σ D : ℝ}
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D) :
    σ < D := by
  have hdimle : (staticPointDimensions (euclideanPresentation 2) A x).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A x).2 := Filter.liminf_le_limsup
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp
    (lt_of_lt_of_le (lt_of_lt_of_le hdim hdimle) hDim)).1

/-- Long chords with an arbitrary cap height, from Theorem 11 (Fiedler–Stull,
2408.00889, proof of Lemma 30). -/
theorem fiedlerStull2408CapLong (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r + 1 →
        r ≤ C₀ * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        σ * (1 + σ - fs2408Alpha σ D) *
            ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) + μ * r ≤
          fs2408Weight σ D * (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ) →
        ∀ η : ℝ, 0 ≤ η →
          min (η * (r : ℝ))
              (pinned28PointK A y (pinnedChordDyadicPrecision y z hyz r hsmall hrz)) +
            σ * ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) -
            fs2408Kappa σ D *
              ((r : ℝ) - 2 * (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) -
              ε * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r
            (advisedCapAdvice 2 (by decide) A y η r) : ℝ) := by
  have hσD : σ < D := fs2408_sigma_lt_D hdim hDim
  obtain ⟨-, hκσ, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  obtain ⟨-, hW4⟩ := fs2408_weight_pos hσ hσ1 hσD
  obtain ⟨k, Cc, _, hdir⟩ := pinned28ChordPrefix_of_slope A x y hxy hσ1 hc2
  obtain ⟨Np, hNp⟩ := fiedlerStull2408_theorem11 A x hσ hσ1 hdim hDim (2 * C₀) Cc
    (ε := ε / 4) (by positivity)
  obtain ⟨cL, hcL, hL⟩ := pinnedLemma29_at_points A x y
  obtain ⟨cF, hF⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 3 (by decide) (by decide) A
  obtain ⟨cM, hcM, NM, hmix⟩ := pinned28AdvisedMixedNoninterference A x y hc4
  obtain ⟨p, hp, hprofile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  let E := cL + (cF : ℝ) + cM + p
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨NE, hNE⟩ := pinnedLemma31LogAbsorption_proved E E (ε / 4) hE hE (by positivity)
  obtain ⟨Nk, hNk⟩ := exists_nat_gt (((k : ℝ) + 2) * (8 / ε + 4 / μ))
  refine ⟨max (4 * (k + 2) * (C₀ + 1)) (max (2 * Np + 2) (max NM (max NE Nk))), ?_⟩
  intro r hr z hyz hsmall hrz heq hs2 hsC hmarg η hη
  let σa := advisedCapAdvice 2 (by decide) A y η r
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let T := s - (k + 2)
  let v := pinnedChordDirection y z
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hr1 : 4 * (k + 2) * (C₀ + 1) ≤ r := (le_max_left _ _).trans hr
  have hrNp : 2 * Np + 2 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrNM : NM ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hrNE : NE ≤ r := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr)))
  have hrNk : Nk ≤ r := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr)))
  change 2 * s ≤ r + 1 at hs2
  change r ≤ C₀ * s at hsC
  change σ * (1 + σ - fs2408Alpha σ D) * ((r : ℝ) - (s : ℝ)) + μ * r ≤
    fs2408Weight σ D * (s : ℝ) at hmarg
  have hks : 2 * (k + 2) ≤ s := by
    by_cases hs : 2 * (k + 2) ≤ s
    · exact hs
    have hmul : C₀ * s ≤ C₀ * (2 * (k + 2)) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_ge hs))
    have hsize : 4 * (k + 2) * (C₀ + 1) =
        2 * (C₀ * (2 * (k + 2))) + 4 * (k + 2) := by ring
    rw [hsize] at hr1
    omega
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hkr : ((k : ℝ) + 2) * (8 / ε + 4 / μ) ≤ r :=
    hNk.le.trans (by exact_mod_cast hrNk)
  have hk1 : (k : ℝ) + 2 ≤ ε / 8 * r := by
    have h1 : ((k : ℝ) + 2) * (8 / ε) ≤ r := by
      have hrest : 0 ≤ ((k : ℝ) + 2) * (4 / μ) := by positivity
      rw [mul_add] at hkr
      exact (le_add_of_nonneg_right hrest).trans hkr
    have he : ε / 8 * (((k : ℝ) + 2) * (8 / ε)) = (k : ℝ) + 2 := by field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hk2 : 4 * ((k : ℝ) + 2) ≤ μ * r := by
    have h1 : ((k : ℝ) + 2) * (4 / μ) ≤ r := by
      have hrest : 0 ≤ ((k : ℝ) + 2) * (8 / ε) := by positivity
      rw [mul_add] at hkr
      exact (le_add_of_nonneg_left hrest).trans hkr
    have he : μ * (((k : ℝ) + 2) * (4 / μ)) = 4 * ((k : ℝ) + 2) := by field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left h1 hμ.le
  have hRN : Np ≤ R := by dsimp [R]; omega
  have hTR : T < R := by dsimp [T, R]; omega
  have hRT : R ≤ (2 * C₀) * T := by
    have h1 : R ≤ C₀ * s := by dsimp [R]; omega
    have h2 : s ≤ 2 * T := by dsimp [T]; omega
    calc R ≤ C₀ * s := h1
      _ ≤ C₀ * (2 * T) := Nat.mul_le_mul_left _ h2
      _ = 2 * C₀ * T := by ring
  have hRr : (R : ℝ) = (r : ℝ) - (s : ℝ) := by
    dsimp [R]; push_cast [hsr]; ring
  have hTr : (T : ℝ) = (s : ℝ) - ((k : ℝ) + 2) := by
    dsimp [T]; push_cast [show k + 2 ≤ s by omega]; ring
  have hP11 : σ * (1 + σ - min D (1 + σ)) * (R : ℝ) ≤
      (min D (1 + σ) + σ + σ ^ 2 - σ * min D (1 + σ)) * (T : ℝ) := by
    change σ * (1 + σ - fs2408Alpha σ D) * (R : ℝ) ≤
      fs2408Weight σ D * (T : ℝ)
    have hcost : fs2408Weight σ D * ((k : ℝ) + 2) ≤ μ * r :=
      (mul_le_mul_of_nonneg_right hW4 (by positivity)).trans hk2
    rw [hRr, hTr, mul_sub (fs2408Weight σ D)]
    exact (le_sub_iff_add_le.mpr hmarg).trans
      (sub_le_sub_left hcost (fs2408Weight σ D * (s : ℝ)))
  have hRand : ∀ u : ℕ, u ≤ T →
      σ * (u : ℝ) - (Cc : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ) := by
    intro u hu
    exact hdir z hyz heq.symm r hsmall hrz u (by dsimp [T] at hu; omega)
  have hP := hNp R T v hRN hTR hRT hP11 (pinnedChordDirection_unit y z hyz) hRand
  let w := euclideanAppend (euclideanOne (projectionScalar v x)) v
  have hFσ : (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
      A x w R R σa : ℝ) ≤ stullProjectionConditionalInformation A x v R + (cF : ℝ) := by
    simp only [stullProjectionConditionalInformation, stullProjectionConditionPoint]
    exact_mod_cast hF σa x w R R
  have hL' : (advisedPrecisionComplexityNat 2 A y s σa : ℝ) +
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y R r σa : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r σa : ℝ) +
        (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
          A x w R R σa : ℝ) + pinned28Log cL r := by
    simpa only [pinned28Log, add_assoc] using hL z σa r hyz heq.symm hsmall hrz
  have hMix := hmix η hη R r hrNM (Nat.sub_le _ _)
  change pinned28PointK A x R - pinned28Log cM r ≤
    (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A x y R r σa : ℝ) at hMix
  have hProf := (abs_le.mp ((hprofile η hη r).2 s hsr)).1
  change -pinned28Log p r ≤ (advisedPrecisionComplexityNat 2 A y s σa : ℝ) -
    min (η * (r : ℝ)) (pinned28PointK A y s) at hProf
  have hErr := hNE r hrNE
  change pinned28Log E r ≤ ε / 4 * (r : ℝ) at hErr
  have hLogE : pinned28Log E r = pinned28Log cL r + pinned28Log (cF : ℝ) r +
      pinned28Log cM r + pinned28Log p r := by dsimp [E, pinned28Log]; ring
  rw [hLogE] at hErr
  have hcF : (cF : ℝ) ≤ pinned28Log (cF : ℝ) r := by
    have hq : 0 ≤ (cF : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _)
        (Real.logb_nonneg (by norm_num) (by linarith only [hrR]))
    unfold pinned28Log; linarith only [hq]
  have hRle : (R : ℝ) ≤ r := by
    rw [hRr]
    exact sub_le_self _ (Nat.cast_nonneg s)
  have hδR := mul_le_mul_of_nonneg_left hRle (show (0:ℝ) ≤ ε / 4 by positivity)
  have hPK : finiteFibrePointCost A x R = pinned28PointK A x R := rfl
  have hκdef : σ * (min D (1 + σ) - σ) / min D (1 + σ) = fs2408Kappa σ D := rfl
  rw [hPK, hκdef] at hP
  have hκk : fs2408Kappa σ D * ((R : ℝ) - T) ≤
      fs2408Kappa σ D * ((r : ℝ) - 2 * (s : ℝ)) + ((k : ℝ) + 2) := by
    rw [hRr, hTr]
    have hκ1 : fs2408Kappa σ D ≤ 1 := hκσ.le.trans hσ1
    have hcost : fs2408Kappa σ D * ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hκ1 (show 0 ≤ (k : ℝ) + 2 by positivity)
    calc
      _ = fs2408Kappa σ D * ((r : ℝ) - 2 * (s : ℝ)) +
          fs2408Kappa σ D * ((k : ℝ) + 2) := by ring
      _ ≤ _ := add_le_add_right hcost _
  change min (η * (r : ℝ)) (pinned28PointK A y s) + σ * ((r : ℝ) - (s : ℝ)) -
    fs2408Kappa σ D * ((r : ℝ) - 2 * (s : ℝ)) - ε * (r : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r σa : ℝ)
  have hsum : (advisedPrecisionComplexityNat 2 A y s σa : ℝ) + pinned28PointK A x R ≤
      (advisedPrecisionComplexityNat 2 A z r σa : ℝ) +
        stullProjectionConditionalInformation A x v R + (cF : ℝ) +
          pinned28Log cL r + pinned28Log cM r := by
    linarith only [hFσ, hL', hMix]
  have hσR : σ * (R : ℝ) = σ * ((r : ℝ) - (s : ℝ)) := by rw [hRr]
  linarith only [hsum, hP, hProf, hErr, hcF, hδR, hk1, hκk, hσR]

end

end Kolmogorov.PointToSet
