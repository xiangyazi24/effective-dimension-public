/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Theorem31
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Projections.FiedlerStullProposition38
import EffectiveDimension.Projections.LutzStullLemmaA2

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Theorem 39: near-regular pins

For a sufficiently near-regular pin `x` (`Dim^A x - dim^A x` small), the
repaired Proposition 38 supplies the projection hypothesis used in the long-chord
estimate instead of Theorem 11, without the extra loss term `κ`. The intermediate
chord and separation theorems assume this direction-uniform projection estimate;
they do not themselves require near-regularity.

One cap-advised reconstruction (Lemma 20) is performed on the integer interval
`[a, r]`, where `a = ⌊r / C₀⌋ + 1` (natural-number division followed by addition
of one). In the final theorem `C₀ ≥ 3`, and for sufficiently large `r` this gives
`1 ≤ a < r`, `2a ≤ r + 1`, and `r ≤ C₀ a`. The planar coarse-description
charge is at most `2a` plus a logarithmic error; the bound
`2a ≤ 2r / C₀ + 2` accounts for rounding. The additional two-bit charge is
absorbed into the constant term of the logarithmic error budget.

Under the stated versions of (C1)–(C4) and the pin dimension-gap hypothesis,
the resulting lower bound is `K^{A,x}_r(|x - y|) ≥ (σ - ξ) r` for all
sufficiently large `r`. The tolerance `γ > 0` depends only on the rational
slope `σ` and the positive final loss `ξ`; it is uniform in the pin dimension,
oracle and points. The eventual precision threshold may depend on those data
and their hypothesis witnesses.

Repairs:
* The far-chord estimate retains `min(η r, K^A_s(y))`. In the branch
  `K^A_s(y) ≤ η r`, the eventual lower bound `K^A_s(y) ≥ σ s` follows
  from `dim^A y > σ`. The separation estimate allows nonnegative rational
  caps that are zero or at most `σ - 4ε`; the printed `ηr - 2εr` bound
  does not give the separation premise of Lemma 20.
* Compared with the printed Theorem 39 (pp. 31–32), the final implication
  permits `σ = 1` and `dim^A x = σ`, and uses an arbitrary positive final
  loss `ξ` in place of the printed dimension loss `10ε/σ`. The strict
  intermediate slope `σ' > σ` is not required for this implication when
  (C4) is already assumed at slope `σ`; this does not derive (C4) from
  (C2) and (C3) at that slope.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- Long chords retain a bounded projection-to-direction scale ratio after
a fixed prefix loss, with a projection depth above the prescribed threshold.
Fiedler–Stull, proof of Theorem 39. -/
private theorem near_regular_chord_scales {r s k C₀ Np : ℕ}
    (hs2 : 2 * s ≤ r + 1) (hsC : r ≤ C₀ * s)
    (hr1 : 4 * (k + 2) * (C₀ + 1) ≤ r) (hrNp : 2 * Np + 2 ≤ r) :
    Np ≤ r - s ∧ r - s ≤ (2 * C₀) * (s - (k + 2)) := by
  have hks : 2 * (k + 2) ≤ s := by
    by_contra hbad
    push Not at hbad
    have hmul : C₀ * s ≤ C₀ * (2 * (k + 2)) := Nat.mul_le_mul_left _ hbad.le
    nlinarith
  have hRN : Np ≤ r - s := by omega
  have h1 : r - s ≤ C₀ * s := (Nat.sub_le r s).trans hsC
  have h2 : s ≤ 2 * (s - (k + 2)) := by omega
  refine ⟨hRN, ?_⟩
  calc r - s ≤ C₀ * s := h1
    _ ≤ C₀ * (2 * (s - (k + 2))) := Nat.mul_le_mul_left _ h2
    _ = 2 * C₀ * (s - (k + 2)) := by ring

/-- The direction prefix furnished by C2 permits Proposition 38 at the
complementary chord precision. Fiedler–Stull, proof of Theorem 39. -/
private theorem near_regular_chord_projection (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y)
    (C₀ : ℕ) (ε : ℝ)
    (h38 : ∀ Ddir : ℝ, 0 ≤ Ddir → ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r →
      r ≤ (2 * C₀) * t → ‖v‖ = 1 → FractionalDirectionProfile A x Ddir σ t v →
      stullProjectionConditionalInformation A x v r ≤
        pinnedDistancePrecisionProfile A x r - σ * (r : ℝ) + ε / 4 * (r : ℝ)) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r + 1 →
        r ≤ C₀ * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
        stullProjectionConditionalInformation A x (pinnedChordDirection y z) (r - s) ≤
          pinnedDistancePrecisionProfile A x (r - s) - σ * ((r - s : ℕ) : ℝ) +
            ε / 4 * ((r - s : ℕ) : ℝ) := by
  obtain ⟨k, Cc, _, hdir⟩ := pinned28ChordPrefix_of_slope A x y hxy hσ1 hc2
  obtain ⟨Np, hNp⟩ := h38 (Cc : ℝ) (Nat.cast_nonneg _)
  refine ⟨max (4 * (k + 2) * (C₀ + 1)) (2 * Np + 2), ?_⟩
  intro r hr z hyz hsmall hrz heq hs2 hsC
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let T := s - (k + 2)
  let v := pinnedChordDirection y z
  have hr1 : 4 * (k + 2) * (C₀ + 1) ≤ r := (le_max_left _ _).trans hr
  have hrNp : 2 * Np + 2 ≤ r := (le_max_right _ _).trans hr
  change 2 * s ≤ r + 1 at hs2
  change r ≤ C₀ * s at hsC
  obtain ⟨hRN, hRT⟩ := near_regular_chord_scales hs2 hsC hr1 hrNp
  have hRand : FractionalDirectionProfile A x (Cc : ℝ) σ T v := by
    intro u hu
    exact hdir z hyz heq.symm r hsmall hrz u (by dsimp [T] at hu; omega)
  exact hNp R T v hRN hRT (pinnedChordDirection_unit y z hyz) hRand

/-- The clipped long-chord bound from Lemma 29 and the proof of Theorem 39
(Fiedler–Stull, arXiv:2408.00889v2, pp. 31–32), conditional on the
projection estimate of Proposition 38.

For distinct `x, y`, assume `σ ≤ 1`, (C2), retention (C3), represented by
`PinnedConditionC4`, and `ε > 0`. The hypothesis `h38` says that for every
nonnegative direction log coefficient `Ddir` there is a precision threshold
uniform over all unit directions `v` and direction-prefix precisions `t`:
at all projection precisions `r ≥ R` with `r ≤ 2 C₀ t`, a
`FractionalDirectionProfile` at slope `σ` through precision `t` implies
`stullProjectionConditionalInformation A x v r ≤ K^A_r(x) - σ r + (ε/4) r`.

There is then a single threshold `N` such that, for every `r ≥ N`, every
exact-circle competitor `z ≠ y` with `2⁻ʳ ≤ dist y z < 1` and floor chord
depth `s = ⌊-log₂(dist y z)⌋` satisfying `2s ≤ r + 1` and `r ≤ C₀ s`,
and every real cap height `η ≥ 0`, the cap-advised complexity of `z` at
precision `r` is at least `min(η r, K^A_s(y)) + σ(r - s) - ε r`.

No pin dimension or near-regularity hypothesis is used here. For a positive
rational slope, appropriate near-regularity hypotheses on the pin are one
way to supply `h38` by the repaired Proposition 38. -/
theorem fiedlerStull2408CapLong38 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (C₀ : ℕ) (ε : ℝ) (hε : 0 < ε)
    (h38 : ∀ Ddir : ℝ, 0 ≤ Ddir → ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r →
      r ≤ (2 * C₀) * t → ‖v‖ = 1 → FractionalDirectionProfile A x Ddir σ t v →
      stullProjectionConditionalInformation A x v r ≤
        pinnedDistancePrecisionProfile A x r - σ * (r : ℝ) + ε / 4 * (r : ℝ)) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r + 1 →
        r ≤ C₀ * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        ∀ η : ℝ, 0 ≤ η →
          min (η * (r : ℝ))
              (pinned28PointK A y (pinnedChordDyadicPrecision y z hyz r hsmall hrz)) +
            σ * ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) -
              ε * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r
            (advisedCapAdvice 2 (by decide) A y η r) : ℝ) := by
  obtain ⟨NP, hProj⟩ := near_regular_chord_projection A x y hxy hσ1 hc2 C₀ ε h38
  obtain ⟨cL, hcL, hL⟩ := pinnedLemma29_at_points A x y
  obtain ⟨cF, hF⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 3 (by decide) (by decide) A
  obtain ⟨cM, hcM, NM, hmix⟩ := pinned28AdvisedMixedNoninterference A x y hc4
  obtain ⟨p, hp, hprofile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  let E := cL + (cF : ℝ) + cM + p
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨NE, hNE⟩ := pinnedLemma31LogAbsorption_proved E E (ε / 4) hE hE (by positivity)
  refine ⟨max NP (max NM NE), ?_⟩
  intro r hr z hyz hsmall hrz heq hs2 hsC η hη
  let σa := advisedCapAdvice 2 (by decide) A y η r
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let v := pinnedChordDirection y z
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hrNM : NM ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrNE : NE ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hRr : (R : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub hsr
  have hP := hProj r ((le_max_left _ _).trans hr) z hyz hsmall hrz heq hs2 hsC
  change stullProjectionConditionalInformation A x v R ≤
    pinnedDistancePrecisionProfile A x R - σ * (R : ℝ) + ε / 4 * (R : ℝ) at hP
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
  have hRle : (R : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r s
  have hδR := mul_le_mul_of_nonneg_left hRle (show (0:ℝ) ≤ ε / 4 by positivity)
  have hPK : pinnedDistancePrecisionProfile A x R = pinned28PointK A x R := rfl
  rw [hPK] at hP
  change min (η * (r : ℝ)) (pinned28PointK A y s) + σ * ((r : ℝ) - (s : ℝ)) -
    ε * (r : ℝ) ≤ (advisedPrecisionComplexityNat 2 A z r σa : ℝ)
  have hsum : (advisedPrecisionComplexityNat 2 A y s σa : ℝ) + pinned28PointK A x R ≤
      (advisedPrecisionComplexityNat 2 A z r σa : ℝ) +
        stullProjectionConditionalInformation A x v R + (cF : ℝ) +
          pinned28Log cL r + pinned28Log cM r := by
    linarith only [hFσ, hL', hMix]
  have hσR : σ * (R : ℝ) = σ * ((r : ℝ) - (s : ℝ)) := by rw [hRr]
  have hbalance : min (η * (r : ℝ)) (pinned28PointK A y s) + pinned28PointK A x R ≤
      (advisedPrecisionComplexityNat 2 A z r σa : ℝ) +
        stullProjectionConditionalInformation A x v R + ε / 4 * (r : ℝ) := by
    linarith only [hsum, hProf, hErr, hcF]
  have hprojection : stullProjectionConditionalInformation A x v R ≤
      pinned28PointK A x R - σ * ((r : ℝ) - (s : ℝ)) + ε / 4 * (r : ℝ) := by
    linarith only [hP, hδR, hσR]
  have hεr : 0 ≤ ε * (r : ℝ) := mul_nonneg hε.le hrR
  linarith only [hbalance, hprojection, hεr]

/-- Signed-chord reconstruction and C4 give the clipped competitor row
at the half-scale cutoff, with all logarithmic errors absorbed into half
the requested linear error. Fiedler–Stull, Lemma 20 and proof of Theorem 39. -/
private theorem near_regular_deep_chord_row (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hC4 : FiedlerStull2408C4 A σ x y) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (b : ℕ), 1 < b → N ≤ b →
      ∀ (η : ℚ), 0 ≤ η →
      ∀ (w : PlanePoint), w ≠ y → dist w y < stullRadius ((b + 1) / 2) →
        dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
        ∃ s : ℕ, (b + 1) / 2 ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
          min (pinnedDistancePrecisionProfile A y s) ((η : ℝ) * (b : ℝ)) +
            σ * ((b : ℝ) + Real.logb 2 (dist w y)) - (ε : ℝ) / 2 * b ≤
              (advisedPrecisionComplexityNat 2 A w b
                (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ) := by
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨Cl, hCl, hloc⟩ :=
    pinnedDistance_localCompetitors A x y (pinnedDistanceSignedChordCoding_of_distinct A x y hxy)
  obtain ⟨C4, hC4c, R4, h4⟩ := hC4
  obtain ⟨NA, hNA⟩ := pinnedLemma31LogAbsorption_proved (C4 + Cl) (C4 + Cl) ((ε : ℝ) / 2)
    (by positivity) (by positivity) (by positivity)
  refine ⟨max R4 NA, ?_⟩
  intro b hb hr η hη w hwy hdw hcircle hdeep
  have hR4b : R4 ≤ b := (le_max_left _ _).trans hr
  have hNAb : NA ≤ b := (le_max_right _ _).trans hr
  set a' := (b + 1) / 2 with ha'
  have hI : ∀ v : ℕ, v ≤ b - a' → σ * (v : ℝ) -
      (C4 * Real.logb 2 ((b : ℝ) + 2) + C4) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedRadialDirection x y) y v b : ℝ) := by
    intro v hv
    have := h4 v b hR4b (by omega)
    linarith
  obtain ⟨s, has, hsb, hds, hrow⟩ := hloc σ a' b _ η hσ.le hσ1 hη (by omega) (by omega) hI
    w hwy hdw hcircle hdeep
  change min (pinnedDistancePrecisionProfile A y s) ((η : ℝ) * (b : ℝ)) +
    σ * ((b : ℝ) + Real.logb 2 (dist w y)) -
      (C4 * Real.logb 2 ((b : ℝ) + 2) + C4 + Cl * Real.logb 2 ((b : ℝ) + 2) + Cl) ≤
    (advisedPrecisionComplexityNat 2 A w b
      (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ) at hrow
  have habs := hNA b hNAb
  refine ⟨s, has, hsb, hds, ?_⟩
  have hlog : C4 * Real.logb 2 ((b : ℝ) + 2) + C4 +
      Cl * Real.logb 2 ((b : ℝ) + 2) + Cl ≤ (ε : ℝ) / 2 * b := by
    linarith only [habs]
  linarith only [hrow, hlog]

/-- Chords outside the half-scale ball have a floor chord depth between
the left endpoint and the half-scale cutoff. Fiedler–Stull, proof of Theorem 39. -/
private theorem near_regular_shallow_chord_depth (y w : PlanePoint) (a b : ℕ)
    (ha : 1 ≤ a) (hwy : w ≠ y) (hnear : dist w y < stullRadius a)
    (hdw : stullRadius ((b + 1) / 2) ≤ dist w y)
    (hdeep : -Real.logb 2 (dist w y) ≤ (b : ℝ)) :
    ∃ (hsmall : dist y w < 1) (hrz : dyadicRadius b ≤ dist y w),
      let t := pinnedChordDyadicPrecision y w hwy.symm b hsmall hrz
      a ≤ t ∧ 2 * t ≤ b + 1 ∧ (t : ℝ) ≤ -Real.logb 2 (dist w y) := by
  set a' := (b + 1) / 2 with ha'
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
  have hsmall : dist y w < 1 := by rw [dist_comm]; linarith
  have hrz : dyadicRadius b ≤ dist y w := by
    rw [dist_comm]
    have hb' : Real.logb 2 (dyadicRadius b) ≤ Real.logb 2 (dist w y) := by
      rw [hlogRadius]; linarith
    exact (Real.logb_le_logb (by norm_num) (dyadicRadius_pos b) hpos).mp hb'
  set t := pinnedChordDyadicPrecision y w hyw b hsmall hrz with ht_def
  obtain ⟨htlo, hthi⟩ := pinnedChordDyadicPrecision_log y w hyw b hsmall hrz
  rw [dist_comm] at htlo hthi
  change (t : ℝ) ≤ -Real.logb 2 (dist w y) at htlo
  have hta' : t ≤ a' := by
    have hm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by rw [hrad]; exact dyadicRadius_pos _) hdw
    rw [hrad, hlogRadius] at hm
    have : (t : ℝ) ≤ a' := by linarith
    exact_mod_cast this
  have hat : a ≤ t := by
    have hm := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos
      (show dist w y < dyadicRadius a by rw [← hrad]; exact hnear)
    rw [hlogRadius] at hm
    have : (a : ℝ) < (t : ℝ) + 1 := by linarith
    have : a < t + 1 := by exact_mod_cast this
    omega
  have h2t : 2 * t ≤ b + 1 := by omega
  exact ⟨hsmall, hrz, hat, h2t, htlo⟩

/-- A clipped competitor row with half the error budget implies slope
separation when either the cap is zero or the cap has four error units of
slack below the unclipped baseline. Fiedler–Stull, Lemma 20 and Theorem 39. -/
private theorem near_regular_clipped_separation {f g u k E P K : ℝ}
    (hf : 0 ≤ f) (hE : 0 ≤ E) (hu : u ≤ g) (hP : P ≤ f + g)
    (hcap : k = 0 ∨ k + 4 * E ≤ P)
    (hrow : min f k + g - E / 2 ≤ K) :
    k + min E (u - E) ≤ K := by
  have h1 := min_le_left E (u - E)
  have h2 := min_le_right E (u - E)
  rcases le_total k f with h | h
  · rw [min_eq_right h] at hrow
    linarith only [hrow, hu, hE, h2]
  · rw [min_eq_left h] at hrow
    rcases hcap with hzero | hslack
    · linarith only [hrow, hzero, hf, hu, hE, h2]
    · linarith only [hrow, hP, hslack, hE, h1]

/-- The slope-`σ` exact-circle separation premise of Lemma 20 in the proof of
Theorem 39 (Fiedler–Stull, arXiv:2408.00889v2, pp. 31–32). Assume
distinct `x, y`, `0 < σ ≤ 1`, (C2), retention (C3) via `PinnedConditionC4`,
(C4) at slope `σ`, `dim^A y > σ`, and positive rational `ε`.

Assume also `h38`: for each nonnegative direction log coefficient `Ddir`,
there is a precision threshold `R` such that, uniformly over all unit
directions `v` and direction-prefix precisions `t`, whenever `r ≥ R`,
`r ≤ 2 C₀ t` and `FractionalDirectionProfile A x Ddir σ t v` holds,
`stullProjectionConditionalInformation A x v r ≤ K^A_r(x) - σ r + (ε/8) r`.
This projection estimate is assumed, not deduced here from pin dimensions.

A single eventual threshold for `b` works for every integer interval `[a, b]`
with `1 ≤ a < b`, `2a ≤ b + 1`, and `b ≤ C₀ a`, every rational cap
`η ≥ 0` with `η = 0` or `η ≤ σ - 4ε`, and all exact-circle competitors
in the separation domain. In particular, their cap-advised complexity at
precision `b` is at least
`η b + min(ε b, σ(b + log₂(dist w y)) - ε b)`.

Deep chords use (C4) and shallow chords use `fiedlerStull2408CapLong38`
with half the error budget. In the branch `K^A_s(y) ≤ η b`, the clipped
minimum equals the original profile `K^A_s(y)`, and its eventual lower
bound `K^A_s(y) ≥ σ s` supplies the unclipped baseline in both cases. -/
theorem fiedlerStull2408NearRegularSeparation (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdimy : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A y).1)
    (C₀ : ℕ) (ε : ℚ) (hε : 0 < ε)
    (h38 : ∀ Ddir : ℝ, 0 ≤ Ddir → ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r →
      r ≤ (2 * C₀) * t → ‖v‖ = 1 → FractionalDirectionProfile A x Ddir σ t v →
      stullProjectionConditionalInformation A x v r ≤
        pinnedDistancePrecisionProfile A x r - σ * (r : ℝ) + (ε : ℝ) / 2 / 4 * (r : ℝ)) :
    ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → 2 * a ≤ b + 1 → b ≤ C₀ * a → R ≤ b →
      ∀ η : ℚ, 0 ≤ η → (η = 0 ∨ (η : ℝ) ≤ σ - 4 * (ε : ℝ)) →
        StullCircleSeparationSlope A x y b a σ ε η
          (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) := by
  obtain ⟨NL, hNL⟩ := fiedlerStull2408CapLong38 A x y hxy hσ1 hc2 hc4 C₀
    ((ε : ℝ) / 2) (by positivity) h38
  obtain ⟨ND, hND⟩ := near_regular_deep_chord_row A x y hxy hσ hσ1 hC4 ε hε
  obtain ⟨Ny, hNy⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    hdimy
  refine ⟨max NL (max ND (C₀ * Ny)), ?_⟩
  intro a b ha hab ha2 hbC hR η hη hηu w hwy hnear hcircle hdeep
  let F := pinnedDistancePrecisionProfile A y
  have hNLb : NL ≤ b := (le_max_left _ _).trans hR
  have hNDb : ND ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hNyb : C₀ * Ny ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hC₀ : 0 < C₀ := by
    rcases Nat.eq_zero_or_pos C₀ with h | h
    · rw [h] at hbC; omega
    · exact h
  have hNya : Ny ≤ a := Nat.le_of_mul_le_mul_left (hNyb.trans hbC) hC₀
  have hFs : ∀ s : ℕ, a ≤ s → σ * (s : ℝ) ≤ F s := fun s hs => hNy s (hNya.trans hs)
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hFnn : ∀ u, 0 ≤ F u := fun u => by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  set E : ℝ := (ε : ℝ) * b with hEdef
  have hE : 0 ≤ E := mul_nonneg hε₀.le hbR
  set K := (advisedPrecisionComplexityNat 2 A w b
    (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ) with hK
  set u := σ * ((b : ℝ) + Real.logb 2 (dist w y)) with hu
  set k : ℝ := (η : ℝ) * b with hk
  have hcap : k = 0 ∨ k + 4 * E ≤ σ * (b : ℝ) := by
    rcases hηu with hzero | hle
    · left
      rw [hk, hzero, Rat.cast_zero, zero_mul]
    · right
      have h := mul_le_mul_of_nonneg_right hle hbR
      rw [hk, hEdef]
      linarith only [h]
  change k + min E (u - E) ≤ K
  by_cases hdw : dist w y < stullRadius ((b + 1) / 2)
  · obtain ⟨s, has, hsb, hds, hrow⟩ :=
      hND b (by omega) hNDb η hη w hwy hdw hcircle hdeep
    change min (F s) k + u - (ε : ℝ) / 2 * b ≤ K at hrow
    have hus : σ * ((b : ℝ) - s) ≤ u := by
      rw [hu]
      exact mul_le_mul_of_nonneg_left (by linarith only [hds]) hσ.le
    have hFs' := hFs s (by omega)
    have hbase : σ * (b : ℝ) ≤ F s + u := by linarith only [hus, hFs']
    have hrow' : min (F s) k + u - E / 2 ≤ K := by
      rw [hEdef]
      linarith only [hrow]
    exact near_regular_clipped_separation (hFnn s) hE le_rfl hbase hcap hrow'
  · obtain ⟨hsmall, hrz, hat, h2t, htlo⟩ :=
      near_regular_shallow_chord_depth y w a b ha hwy hnear (le_of_not_gt hdw) hdeep
    let t := pinnedChordDyadicPrecision y w hwy.symm b hsmall hrz
    change a ≤ t at hat
    change 2 * t ≤ b + 1 at h2t
    change (t : ℝ) ≤ -Real.logb 2 (dist w y) at htlo
    have hrow := hNL b hNLb w hwy.symm hsmall hrz hcircle h2t
      (hbC.trans (Nat.mul_le_mul_left C₀ hat)) (η : ℝ) hη'
    change min k (F t) + σ * ((b : ℝ) - t) - (ε : ℝ) / 2 * b ≤ K at hrow
    have hut : u ≤ σ * ((b : ℝ) - t) := by
      rw [hu]
      exact mul_le_mul_of_nonneg_left (by linarith only [htlo]) hσ.le
    have hFt := hFs t hat
    have hbase : σ * (b : ℝ) ≤ F t + σ * ((b : ℝ) - t) := by
      linarith only [hFt]
    have hrow' : min (F t) k + σ * ((b : ℝ) - t) - E / 2 ≤ K := by
      rw [min_comm (F t) k, hEdef]
      linarith only [hrow]
    exact near_regular_clipped_separation (hFnn t) hE hut hbase hcap hrow'

/-- Paying for a single slope-separation reconstruction, including the
coarse point description and advice, gives a bound on the conditional target
complexity. Fiedler–Stull, Lemma 20 and proof of Theorem 39. -/
private theorem near_regular_reconstruction_cost (A : Set ℕ) (x y : PlanePoint)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ε : ℚ) (hε : 0 < ε) :
    ∃ J : ℝ, 0 ≤ J ∧ ∃ N : ℕ, ∀ (a b : ℕ) (P : ℝ),
      a < b → N ≤ b → P ≤ pinnedDistancePrecisionProfile A y b →
      (∀ η : ℚ, 0 ≤ η →
        (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P) →
        StullCircleSeparationSlope A x y b a σ ε η
          (advisedCapAdvice 2 (by decide) A y (η : ℝ) b)) →
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) b b : ℝ) ≤
        pinnedDistancePrecisionProfile A y b - P + 7 * (ε : ℝ) * (b : ℝ) / σ +
          2 * (a : ℝ) + J * Real.logb 2 ((b : ℝ) + 2) + J := by
  obtain ⟨C, hC, N, hRec⟩ := pinnedDistance_separation_reconstruction A x y ε hε
  let B := oracleJoin A (pointOracle x)
  obtain ⟨cch, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  obtain ⟨c2s, h2s⟩ :=
    conditionalPrecisionComplexityNat_le_precisionComplexityNat_twoScale 2 1 (by decide)
      (by decide) B
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le B y
  set K0 := pinned28PointK B y 0 with hK0def
  have hK0 : 0 ≤ K0 := by rw [hK0def]; unfold pinned28PointK; positivity
  set J : ℝ := CG + C / σ + K0 + c2s + cch with hJdef
  have hJ : 0 ≤ J := by rw [hJdef]; positivity
  refine ⟨J, hJ, N, ?_⟩
  intro a b P hab hbN hPF hSep
  obtain ⟨τ, M, hdec, hM⟩ := hRec σ a b P hσ hσ1 hab hbN hPF hSep
  have hstep := hChain y (dist x y) a b b M τ le_rfl hdec
  set X : ℕ → ℝ := fun u => (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
    B y (euclideanOne (dist x y)) u b : ℝ) with hX
  have hstepR : X b ≤ X a + M + (oracleComplexity B τ : ℝ) + cch := by
    simp only [hX]; exact_mod_cast hstep
  have hXa : X a ≤ pinned28PointK B y a + c2s := by
    simp only [hX]; unfold pinned28PointK; exact_mod_cast h2s y (euclideanOne (dist x y)) a b
  have hga := hG 0 a (Nat.zero_le a)
  change pinned28PointK B y a - K0 ≤ 2 * ((a : ℝ) - ((0 : ℕ) : ℝ)) +
    CG * Real.logb 2 ((a : ℝ) + 2) + CG at hga
  push_cast at hga
  set L := Real.logb 2 ((b : ℝ) + 2) with hLdef
  have hL0 : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) b])
  have hlogab : Real.logb 2 ((a : ℝ) + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by have h : (a : ℝ) ≤ b := by exact_mod_cast hab.le
          linarith only [h])
  have hCGl := mul_le_mul_of_nonneg_left hlogab hCG
  have hCs : (C * L + C) / σ = C / σ * L + C / σ := by ring
  have hcoarse : X a ≤ K0 + 2 * (a : ℝ) + CG * L + CG + c2s := by
    linarith only [hXa, hga, hCGl]
  have hc2s : (0 : ℝ) ≤ c2s := Nat.cast_nonneg _
  have hcch : (0 : ℝ) ≤ cch := Nat.cast_nonneg _
  have hcoef : (CG + C / σ) * L ≤ J * L :=
    mul_le_mul_of_nonneg_right (by rw [hJdef]; linarith only [hK0, hc2s, hcch]) hL0
  change (M : ℝ) + (oracleComplexity B τ : ℝ) ≤
    pinnedDistancePrecisionProfile A y b - P + 7 * (ε : ℝ) * (b : ℝ) / σ +
      (C * L + C) / σ at hM
  rw [hCs] at hM
  change X b ≤ pinnedDistancePrecisionProfile A y b - P + 7 * (ε : ℝ) * (b : ℝ) / σ +
    2 * (a : ℝ) + J * L + J
  linarith only [hstepR, hcoarse, hM, hcoef, hJdef]

/-- **Fiedler–Stull (arXiv:2408.00889v2), Theorem 39 (pp. 31–32)**,
with repaired chord separation and an extension/reparameterization of
the printed implication. The printed theorem uses rational `0 < σ < 1`,
`dim^A(x) > σ' > σ`, and dimension loss `10ε/σ`.

Here the rational slope `σ = q` may satisfy `0 < σ ≤ 1`, and the final
loss `ξ` is an arbitrary positive real. There exists `γ > 0`, depending
only on `σ` and `ξ`, such that for every oracle `A`, distinct points
`x, y`, and pin dimension `d`, if (C1) holds in the form
`σ ≤ dim^A x = d` and `σ < dim^A y`, (C2), retention (C3)
(`PinnedConditionC4`), and (C4) hold at the stated parameters, and
`Dim^A x < d + γ`, then
`K^{A,x}_r(|x - y|) ≥ (σ - ξ) r` for all sufficiently large `r`.

The tolerance is chosen via the repaired Proposition 38 uniformly before
the pin dimension, oracle and points are fixed. The eventual precision
threshold may depend on them and their hypothesis witnesses. Both
`σ = 1` and `dim^A x = σ` are permitted. The strict intermediate
slope `σ' > σ` is unnecessary for this implication with (C4) already
assumed at slope `σ`; this does not establish (C4) from (C2) and (C3)
at the same slope. -/
theorem fiedlerStull2408Theorem39 (q : ℚ) (hq : 0 < q) (hq1 : (q : ℝ) ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x y : PlanePoint) (d : ℝ), x ≠ y →
      FiedlerStull2408C2 A q x y → PinnedConditionC4 A x y → FiedlerStull2408C4 A q x y →
      (q : ℝ) ≤ d →
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d + γ) →
      ENNReal.ofReal q < (staticPointDimensions (euclideanPresentation 2) A y).1 →
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        ((q : ℝ) - ξ) * (r : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 1)
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  set σ : ℝ := (q : ℝ) with hσdef
  have hσ : 0 < σ := by rw [hσdef]; exact_mod_cast hq
  obtain ⟨ε, hε₀, hε₁⟩ :=
    exists_rat_btwn (show (0 : ℝ) < ξ * σ / (4 * (σ + 7)) by positivity)
  have hε : 0 < ε := by exact_mod_cast hε₀
  have hεξ : (ε : ℝ) + 7 * ε / σ ≤ ξ / 4 := by
    have h1 : (ε : ℝ) * (4 * (σ + 7)) ≤ ξ * σ := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (σ + 7))).mp hε₁
      linarith
    rw [show (ε : ℝ) + 7 * ε / σ = ε * (σ + 7) / σ by field_simp, div_le_iff₀ hσ]
    nlinarith only [h1]
  obtain ⟨C₁, hC₁⟩ := exists_nat_gt (8 / ξ)
  set C₀ := C₁ + 3 with hC₀def
  have hC₀3 : 3 ≤ C₀ := by omega
  have hC₀pos : 0 < C₀ := by omega
  have hC₀ξ : 2 / (C₀ : ℝ) ≤ ξ / 4 := by
    have hC : 8 / ξ < (C₀ : ℝ) := by
      rw [hC₀def]; push_cast; linarith
    rw [div_lt_iff₀ hξ] at hC
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hC]
  obtain ⟨γ, hγ, h38⟩ := fiedlerStullProposition38 (2 * C₀) (by omega) q hq
    (ε := (ε : ℝ) / 2 / 4) (by positivity)
  refine ⟨γ, hγ, ?_⟩
  intro A x y d hxy hc2 hc4 hC4 hd hLow hUp hdimy
  obtain ⟨RS, hS⟩ := fiedlerStull2408NearRegularSeparation A x y hxy hσ hq1 hc2 hc4 hC4 hdimy
    C₀ ε hε (fun Ddir hD => h38 A x Ddir d hD hd hLow hUp)
  obtain ⟨J, hJ, N, hRec⟩ := near_regular_reconstruction_cost A x y hσ hq1 ε hε
  let B := oracleJoin A (pointOracle x)
  obtain ⟨Cr, hCr, Rret, hRet⟩ := hc4
  obtain ⟨cp, hcp, hPay⟩ :=
    precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide) B
  obtain ⟨Ny, hNy⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    hdimy
  set Ct : ℝ := J + Cr + cp + 2 with hCtdef
  obtain ⟨RL, hRL⟩ := eventually_logarithmic_precision_bound Ct (ξ / 4) (by positivity)
  refine ⟨max (max RS N) (max (max Rret Ny) (max RL 3)), ?_⟩
  intro b hb
  have hbRS : RS ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hbN : N ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbRet : Rret ≤ b := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hb
  have hbNy : Ny ≤ b := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hb
  have hbRL : RL ≤ b := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hb
  have hb3 : 3 ≤ b := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hb
  have hdiv : b / C₀ ≤ b / 3 := Nat.div_le_div_left hC₀3 (by norm_num)
  have hbC' := Nat.lt_mul_div_succ b hC₀pos
  have hmcast := Nat.cast_div_le (α := ℝ) (m := b) (n := C₀)
  generalize hm : b / C₀ = m at hdiv hbC' hmcast
  set a := m + 1 with ha_def
  have ha1 : 1 ≤ a := by omega
  have hab : a < b := by omega
  have ha2 : 2 * a ≤ b + 1 := by omega
  have hbC : b ≤ C₀ * a := hbC'.le
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let F := pinnedDistancePrecisionProfile A y
  have hFb : σ * b ≤ F b := hNy b hbNy
  set P : ℝ := (σ - ε) * b with hP
  have hεb : 0 ≤ (ε : ℝ) * b := by positivity
  have hPF : P ≤ F b := by rw [hP]; linarith only [hFb, hεb]
  have hcost := hRec a b P hab hbN hPF (fun η hη hηu =>
    hS a b ha1 hab ha2 hbC hbRS η hη (by
      rcases hηu with h0 | h
      · exact Or.inl h0
      · right
        have hh : (η : ℝ) * b ≤ (σ - 4 * ε) * b := by
          rw [hP] at h
          linarith only [h]
        exact le_of_mul_le_mul_right hh hbR))
  set X : ℝ := (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
    B y (euclideanOne (dist x y)) b b : ℝ) with hX
  set L := Real.logb 2 ((b : ℝ) + 2) with hLdef
  have hL0 : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) b])
  change X ≤ F b - P + 7 * (ε : ℝ) * (b : ℝ) / σ + 2 * (a : ℝ) + J * L + J at hcost
  rw [hP] at hcost
  have h7 : 7 * (ε : ℝ) * b / σ = (7 * (ε : ℝ) / σ) * b := by ring
  rw [h7] at hcost
  have hεξb := mul_le_mul_of_nonneg_right hεξ hbR.le
  have hcost' : X ≤ F b - σ * (b : ℝ) + ξ / 4 * b + 2 * (a : ℝ) + J * L + J := by
    linarith only [hcost, hεξb]
  have ha_le : (a : ℝ) ≤ (b : ℝ) / C₀ + 1 := by
    rw [ha_def]; push_cast; linarith only [hmcast]
  have h2a : 2 * (a : ℝ) ≤ ξ / 4 * b + 2 := by
    have h1 : 2 * ((b : ℝ) / C₀) = 2 / C₀ * b := by ring
    have h2 := mul_le_mul_of_nonneg_right hC₀ξ hbR.le
    linarith only [ha_le, h1, h2]
  have hret := hRet b hbRet
  have hpay := hPay y (euclideanOne (dist x y)) b b
  set Y := (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius b) : ℝ) with hY
  set Dcost := (precisionComplexityNat (euclideanPresentation 1) B
    (euclideanOne (dist x y)) (dyadicRadius b) : ℝ) with hDcost
  change F b ≤ Y + Cr * L + Cr at hret
  change Y ≤ Dcost + X + cp at hpay
  have hcancel : σ * (b : ℝ) ≤ Dcost + ξ / 4 * b + 2 * (a : ℝ) +
      (J + Cr) * L + (J + Cr + cp) := by
    linarith only [hret, hpay, hcost']
  have hLb := hRL b hbRL
  change Ct * L + Ct ≤ ξ / 4 * b at hLb
  have hcoef : (J + Cr) * L ≤ Ct * L :=
    mul_le_mul_of_nonneg_right (by rw [hCtdef]; linarith only [hcp]) hL0
  have hlogBudget : (J + Cr) * L + (J + Cr + cp + 2) ≤ ξ / 4 * b := by
    linarith only [hcoef, hLb, hCtdef]
  change (σ - ξ) * (b : ℝ) ≤ Dcost
  have hξb : 0 ≤ ξ * (b : ℝ) := mul_nonneg hξ.le hbR.le
  linarith only [hcancel, h2a, hlogBudget, hξb]

end

end Kolmogorov.PointToSet
