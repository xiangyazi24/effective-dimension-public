/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma42
import EffectiveDimension.Projections.FiedlerStullTheorem16

/-!
# Fiedler–Stull (2309.11701), Lemma 31: competitor bounds from Theorem 16

For the teal-interval argument of §4.3, this module proves a clipped, rounded
version of Lemma 31, equation (26), rather than the literal printed formula
for all circle competitors. Fix `x ≠ y`, C2, C4 and C5 (for the radial
direction determined by `x` and `y`), and pin dimension bounds
`1 < d ≤ dim^A(x) ≤ Dim^A(x) ≤ D ≤ 2`. Fix a natural scale-ratio
constant `C₀`, a margin `μ > 0`, and a positive rational error parameter `ε`.

For sufficiently large `b`, uniformly over natural endpoints `1 ≤ a ≤ b`
with `b ≤ C₀ a` and `d(2 - D)(b - a) + μ b ≤ 2 a`, and over nonnegative
cap heights `η`, consider distinct competitors `w ≠ y` satisfying
`dist x w = dist x y` and `2^{-b} ≤ dist w y < 2^{-a}`.
Writing `ℓ = -log₂(dist w y)`, the proof chooses the integer depth
`s = ⌈ℓ⌉`, with `a ≤ s ≤ b`, and obtains

  min(K^A_s(y), η b) + min((d b - (d + 1 - D) s)/D, b - ℓ) - ε b
    ≤ K^{A, σ}_b(w),

where `σ = advisedCapAdvice 2 (by decide) A y η b` is the cap advice.
The clipped profile and projection gain use the rounded integer `s`,
whereas the remaining-bit cap `b - ℓ` uses the actual real chord depth.

The proof first uses the integer chord precision `q = ⌊ℓ⌋`.
Short chords (`b ≤ 2 q`) use C5, as in Lemma 42; long chords
(`2 q ≤ b`) use Lemma 30 (Stull's Lemma 29) and Theorem 16 for the
projection of `x` in the chord direction. The fixed loss of `k` precision
units shortens the certified randomness prefix from depth `q` to `q - k`:
the direction randomness bound holds at every precision `u ≤ q - k`.
It is not a claim about a suffix of the direction's bits.

Theorem 16 is applied at projection precision `R = b - q` and randomness
depth `T = q - k`. Its condition (P2), `d(2 - D) R ≤ 2 T`, follows at
sufficiently large `b` from the positive left-endpoint margin
`d(2 - D)(b - a) + μ b ≤ 2 a` (Lemma 26). As printed, the paper uses
Theorem 16 without a bound on the ratio of these scales; the formalized
version requires `R ≤ C T`. The bound `b ≤ C₀ a` and
the fixed prefix-length loss give `R ≤ (2 C₀) T` for sufficiently large `b`.

`stullCircleSeparation_of_two_baselines` derives the circle separation
premise of the three-precision reconstruction from a competitor row with
profile `f`, gain `G`, cap height `η`, and advice `σ`, provided that for
every integer `s ∈ [a, b]` the baseline `P` satisfies
`P ≤ f s + (b - s)`, `P ≤ f s + G s`, and `G s ≥ 2 ε b`, and that
`P ≥ η b + 2 ε b`. Thus the two baseline inequalities associated with
(10)–(11) require both the gain and cap slack and the competitor row
in this application; the theorem does not assert sufficiency of the
baseline inequalities alone.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

private theorem lemma31_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r])

/-- The projection gain `(d b - (d + 1 - D) s)/D` at chord depth `s`,
from Fiedler–Stull, Theorem 16, in Lemma 31, equation (26). -/
def fiedlerStullTheorem16Gain (d D : ℝ) (b s : ℕ) : ℝ :=
  (d * (b : ℝ) - (d + 1 - D) * (s : ℝ)) / D

/-- The long-chord scale ratio and positive margin keep the projection scale
`r - s` admissible for Fiedler–Stull, Theorem 16 and Lemma 31, when a fixed
loss of `k` precision units shortens the available direction randomness
prefix from depth `s` to `s - k`. The randomness hypothesis used in the
application is certified at every precision `u ≤ s - k`, not on a suffix
of the direction's bits. The scale bounds also make `k ≤ ε r / 8`. -/
private theorem long_chord_projection_scales {r s k C₀ Np : ℕ} {d D μ ε : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hsr : s ≤ r)
    (hs2 : 2 * s ≤ r) (hsC : r ≤ C₀ * s)
    (hr1 : 4 * (k + 1) * (C₀ + 1) ≤ r) (hrNp : 2 * Np + 2 ≤ r)
    (hkr : (k : ℝ) * (8 / ε + 2 / μ) ≤ r)
    (hmarg : d * (2 - D) * ((r : ℝ) - (s : ℝ)) + μ * r ≤ 2 * (s : ℝ)) :
    Np ≤ r - s ∧ r - s ≤ (2 * C₀) * (s - k) ∧
      d * (2 - D) * ((r - s : ℕ) : ℝ) ≤ 2 * ((s - k : ℕ) : ℝ) ∧
      (k : ℝ) ≤ ε / 8 * r ∧ k ≤ s := by
  have hks : 2 * k ≤ s := by
    by_contra hbad
    push Not at hbad
    have hmul : C₀ * s ≤ C₀ * (2 * k) := Nat.mul_le_mul_left _ hbad.le
    nlinarith
  have hkle : k ≤ s := by omega
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) ≤ ε / 8 * r := by
    have h2 : 0 ≤ (k : ℝ) * (2 / μ) := by positivity
    have h1 : (k : ℝ) * (8 / ε) ≤ r := by nlinarith only [hkr, h2]
    have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ε / 8 by positivity)
    have heq : ε / 8 * ((k : ℝ) * (8 / ε)) = k := by field_simp
    rw [heq] at hm
    exact hm
  have hk2 : 2 * (k : ℝ) ≤ μ * r := by
    have h2 : 0 ≤ (k : ℝ) * (8 / ε) := by positivity
    have h1 : (k : ℝ) * (2 / μ) ≤ r := by nlinarith only [hkr, h2]
    have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ μ / 2 by positivity)
    have heq : μ / 2 * ((k : ℝ) * (2 / μ)) = k := by field_simp
    rw [heq] at hm
    linarith only [hm]
  have hRN : Np ≤ r - s := by omega
  have hRT : r - s ≤ (2 * C₀) * (s - k) := by
    have h1 : r - s ≤ C₀ * s := by omega
    have h2 : s ≤ 2 * (s - k) := by omega
    calc r - s ≤ C₀ * s := h1
      _ ≤ C₀ * (2 * (s - k)) := Nat.mul_le_mul_left _ h2
      _ = 2 * C₀ * (s - k) := by ring
  have hRr : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub hsr
  have hTr : ((s - k : ℕ) : ℝ) = (s : ℝ) - (k : ℝ) := Nat.cast_sub hkle
  have hP2 : d * (2 - D) * ((r - s : ℕ) : ℝ) ≤ 2 * ((s - k : ℕ) : ℝ) := by
    rw [hRr, hTr]
    linarith only [hmarg, hk2]
  exact ⟨hRN, hRT, hP2, hk1, hkle⟩

/-- The two alternatives of Fiedler–Stull, Theorem 16, give the capped gain
in Lemma 31, equation (26), with an additive loss of at most `k` due to
shortening the available direction randomness prefix from depth `s` to
`s - k`. The randomness bound used in the application is a prefix bound
at all precisions up to `s - k`. -/
private theorem chord_projection_max_le {d D P : ℝ} {r s k : ℕ}
    (hD0 : 0 < D) (hsr : s ≤ r) (hks : k ≤ s) :
    max ((D - 1) / D * (d * ((r - s : ℕ) : ℝ) - ((s - k : ℕ) : ℝ)) +
      P - d * ((r - s : ℕ) : ℝ)) (P - ((r - s : ℕ) : ℝ)) ≤
      P - min (fiedlerStullTheorem16Gain d D r s) ((r : ℝ) - s) + k := by
  have hRr : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub hsr
  have hTr : ((s - k : ℕ) : ℝ) = (s : ℝ) - (k : ℝ) := Nat.cast_sub hks
  have hX1 : (D - 1) / D * (d * ((r - s : ℕ) : ℝ) - ((s - k : ℕ) : ℝ)) +
      P - d * ((r - s : ℕ) : ℝ) =
      P - fiedlerStullTheorem16Gain d D r s + (D - 1) / D * k := by
    rw [hRr, hTr, fiedlerStullTheorem16Gain]
    field_simp [ne_of_gt hD0]
    ring
  have hq : (D - 1) / D ≤ 1 := by
    rw [div_le_one hD0]
    linarith
  have hcoef : (D - 1) / D * (k : ℝ) ≤ k := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) k)
  apply max_le
  · rw [hX1]
    linarith only [hcoef, min_le_left (fiedlerStullTheorem16Gain d D r s) ((r : ℝ) - s)]
  · rw [hRr]
    linarith only [Nat.cast_nonneg (α := ℝ) k,
      min_le_right (fiedlerStullTheorem16Gain d D r s) ((r : ℝ) - s)]

/-- Theorem 16 applied to the chord direction, with the shortened
randomness prefix, supplies the projection saving in Lemma 31 uniformly
over sufficiently fine long chords satisfying the ratio and margin. -/
private theorem long_chord_projection_bound (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D)
    (hdim : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r →
        r ≤ C₀ * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        d * (2 - D) * ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) +
            μ * (r : ℝ) ≤ 2 * (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ) →
        let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
        stullProjectionConditionalInformation A x (pinnedChordDirection y z) (r - s) ≤
          pinned28PointK A x (r - s) -
            min (fiedlerStullTheorem16Gain d D r s) ((r : ℝ) - (s : ℝ)) +
            (ε : ℝ) / 2 * (r : ℝ) := by
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  have hD0 : 0 < D := by linarith only [hd, hdD]
  obtain ⟨k, Cc, _, hdir⟩ := pinned28ChordPrefix_of_C2 A x y hxy hc2
  obtain ⟨Np, hNp⟩ := fiedlerStullTheorem16 (2 * C₀) hd hdD A x hdim hDim Cc (ε / 4)
    (by positivity)
  obtain ⟨Nk, hNk⟩ := exists_nat_gt ((k : ℝ) * (8 / (ε : ℝ) + 2 / μ))
  refine ⟨max (4 * (k + 1) * (C₀ + 1)) (max (2 * Np + 2) Nk), ?_⟩
  intro r hr z hyz hsmall hrz heq hs2 hsC hmarg
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let T := s - k
  let v := pinnedChordDirection y z
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hr1 : 4 * (k + 1) * (C₀ + 1) ≤ r := (le_max_left _ _).trans hr
  have hrNp : 2 * Np + 2 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrNk : Nk ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  change 2 * s ≤ r at hs2
  change r ≤ C₀ * s at hsC
  change d * (2 - D) * ((r : ℝ) - (s : ℝ)) + μ * (r : ℝ) ≤ 2 * (s : ℝ) at hmarg
  have hkr : (k : ℝ) * (8 / (ε : ℝ) + 2 / μ) ≤ r :=
    hNk.le.trans (by exact_mod_cast hrNk)
  obtain ⟨hRN, hRT, hP2, hk1, hks⟩ :=
    long_chord_projection_scales hμ hεr hsr hs2 hsC hr1 hrNp hkr hmarg
  have hRand : ∀ u : ℕ, u ≤ T →
      (u : ℝ) - (Cc : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ) := by
    intro u hu
    exact hdir z hyz heq.symm r hsmall hrz u hu
  have hP := hNp R T v hRN hRT hP2 (pinnedChordDirection_unit y z hyz) hRand
  have hPK : pinnedDistancePrecisionProfile A x R = pinned28PointK A x R := rfl
  push_cast at hP
  rw [hPK] at hP
  have hmax : max ((D - 1) / D * (d * (R : ℝ) - T) + pinned28PointK A x R - d * R)
      (pinned28PointK A x R - R) ≤
      pinned28PointK A x R - min (fiedlerStullTheorem16Gain d D r s) ((r : ℝ) - s) + k :=
    chord_projection_max_le hD0 hsr hks
  have hRle : (R : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r s
  have hδR := mul_le_mul_of_nonneg_left hRle (show (0 : ℝ) ≤ (ε : ℝ) / 4 by positivity)
  have hεR : 0 ≤ (ε : ℝ) * (r : ℝ) := mul_nonneg hεr.le (Nat.cast_nonneg r)
  change stullProjectionConditionalInformation A x v R ≤
    pinned28PointK A x R - min (fiedlerStullTheorem16Gain d D r s) ((r : ℝ) - s) +
      (ε : ℝ) / 2 * (r : ℝ)
  linarith only [hP, hmax, hδR, hk1, hεR]

/-- Lemma 30 (Stull's Lemma 29), C4, and the uniform cap profile give the
competitor information balance before inserting any projection estimate.
The logarithmic losses are absorbed uniformly in the cap height. -/
private theorem advised_chord_information_balance (A : Set ℕ) (x y : PlanePoint)
    (hc4 : PinnedConditionC4 A x y) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        ∀ η : ℝ, 0 ≤ η →
          let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
          min (η * (r : ℝ)) (pinned28PointK A y s) + pinned28PointK A x (r - s) ≤
            (advisedPrecisionComplexityNat 2 A z r
              (advisedCapAdvice 2 (by decide) A y η r) : ℝ) +
              stullProjectionConditionalInformation A x (pinnedChordDirection y z) (r - s) +
              δ * (r : ℝ) := by
  obtain ⟨cL, hcL, hL⟩ := pinnedLemma29_at_points A x y
  obtain ⟨cF, hF⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 3 (by decide) (by decide) A
  obtain ⟨cM, hcM, NM, hmix⟩ := pinned28AdvisedMixedNoninterference A x y hc4
  obtain ⟨p, hp, hprofile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  let E := cL + (cF : ℝ) + cM + p
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨NE, hNE⟩ := pinnedLemma31LogAbsorption_proved E E δ hE hE hδ
  refine ⟨max NM NE, ?_⟩
  intro r hr z hyz hsmall hrz heq η hη
  let σ := advisedCapAdvice 2 (by decide) A y η r
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let v := pinnedChordDirection y z
  let w := euclideanAppend (euclideanOne (projectionScalar v x)) v
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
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
  have hMix := hmix η hη R r ((le_max_left _ _).trans hr) (Nat.sub_le _ _)
  change pinned28PointK A x R - pinned28Log cM r ≤
    (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A x y R r σ : ℝ) at hMix
  have hProf := (abs_le.mp ((hprofile η hη r).2 s hsr)).1
  change -pinned28Log p r ≤ (advisedPrecisionComplexityNat 2 A y s σ : ℝ) -
    min (η * (r : ℝ)) (pinned28PointK A y s) at hProf
  have hErr := hNE r ((le_max_right _ _).trans hr)
  change pinned28Log E r ≤ δ * (r : ℝ) at hErr
  have hLogE : pinned28Log E r = pinned28Log cL r + pinned28Log (cF : ℝ) r +
      pinned28Log cM r + pinned28Log p r := by dsimp [E, pinned28Log]; ring
  rw [hLogE] at hErr
  have hcF : (cF : ℝ) ≤ pinned28Log (cF : ℝ) r := by
    have hq : 0 ≤ (cF : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _) (lemma31_log_nonneg r)
    unfold pinned28Log
    linarith only [hq]
  have hsum : (advisedPrecisionComplexityNat 2 A y s σ : ℝ) + pinned28PointK A x R ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
        stullProjectionConditionalInformation A x v R + (cF : ℝ) +
          pinned28Log cL r + pinned28Log cM r := by
    linarith only [hFσ, hL', hMix]
  change min (η * (r : ℝ)) (pinned28PointK A y s) + pinned28PointK A x R ≤
    (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
      stullProjectionConditionalInformation A x v R + δ * (r : ℝ)
  linarith only [hsum, hProf, hErr, hcF]

/-- Fiedler–Stull, Lemma 31, equation (26), long-chord estimate from
Theorem 16: for every nonnegative cap height, the clipped profile plus
the capped projection gain is a lower bound on advised competitor
complexity up to `ε r`, under C2, C4, the scale-ratio bound and the
positive endpoint margin. The short-chord case and interval rounding
are handled by the subsequent competitor theorem. -/
theorem fiedlerStullCapLongTheorem16 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D)
    (hdim : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r : ℕ), N ≤ r →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r →
        r ≤ C₀ * pinnedChordDyadicPrecision y z hyz r hsmall hrz →
        d * (2 - D) * ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) +
            μ * (r : ℝ) ≤ 2 * (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ) →
        ∀ η : ℝ, 0 ≤ η →
          min (η * (r : ℝ))
              (pinned28PointK A y (pinnedChordDyadicPrecision y z hyz r hsmall hrz)) +
            min (fiedlerStullTheorem16Gain d D r
                (pinnedChordDyadicPrecision y z hyz r hsmall hrz))
              ((r : ℝ) - (pinnedChordDyadicPrecision y z hyz r hsmall hrz : ℝ)) -
              (ε : ℝ) * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r
            (advisedCapAdvice 2 (by decide) A y η r) : ℝ) := by
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨NP, hP⟩ := long_chord_projection_bound A x y hxy hc2 hd hdD hdim hDim
    C₀ μ hμ ε hε
  obtain ⟨NC, hC⟩ := advised_chord_information_balance A x y hc4 ((ε : ℝ) / 2)
    (by positivity)
  refine ⟨max NP NC, ?_⟩
  intro r hr z hyz hsmall hrz heq hs2 hsC hmarg η hη
  have hproj := hP r ((le_max_left _ _).trans hr) z hyz hsmall hrz heq hs2 hsC hmarg
  have hbalance := hC r ((le_max_right _ _).trans hr) z hyz hsmall hrz heq η hη
  dsimp only at hproj hbalance
  linarith only [hproj, hbalance]

/-- A clipped, rounded version of Fiedler–Stull, Lemma 31, equation (26).
Under C2, C4 and C5, `x ≠ y`, the pin dimension bounds
`1 < d ≤ dim^A(x) ≤ Dim^A(x) ≤ D ≤ 2`, and for fixed `C₀`, `μ > 0`
and positive rational `ε`, the estimate holds for all sufficiently large
`b`, uniformly over intervals `1 ≤ a ≤ b` with `b ≤ C₀ a` and
`d(2 - D)(b - a) + μ b ≤ 2 a`, all nonnegative cap heights `η`, and
all distinct exact-circle competitors `w ≠ y` with `dist x w = dist x y`
and `2^{-b} ≤ dist w y < 2^{-a}`. For `ℓ = -log₂(dist w y)`, the proof
chooses the rounded integer depth `s = ⌈ℓ⌉` in `[a, b]`. The advised
precision-`b` complexity of `w` is bounded below by the profile at `s`
clipped at `η b`, plus the Theorem 16 gain at `s` capped at the actual
remaining depth `b - ℓ`, minus the error `ε b`. -/
theorem fiedlerStullLemma31Competitors (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdim : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (ε : ℚ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ C₀ * a → R ≤ b →
      d * (2 - D) * ((b : ℝ) - a) + μ * b ≤ 2 * a →
      ∀ η : ℝ, 0 ≤ η →
      ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
        dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
        ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
          min (pinnedDistancePrecisionProfile A y s) (η * (b : ℝ)) +
              min (fiedlerStullTheorem16Gain d D b s) ((b : ℝ) + Real.logb 2 (dist w y)) -
                (ε : ℝ) * (b : ℝ) ≤
            (advisedPrecisionComplexityNat 2 A w b
              (advisedCapAdvice 2 (by decide) A y η b) : ℝ) := by
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  have hD0 : 0 < D := by linarith
  obtain ⟨NS, hS⟩ := fiedlerStullCapShort A x y hxy hC5 ((ε : ℝ) / 2) (by positivity)
  obtain ⟨NL, hL⟩ := fiedlerStullCapLongTheorem16 A x y hxy hc2 hc4 hd hdD hdim hDim C₀ μ hμ
    (ε / 2) (by positivity)
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨NA, hNA⟩ := pinnedLemma31LogAbsorption_proved CG (CG + 2) ((ε : ℝ) / 2)
    hCG (by positivity) (by positivity)
  refine ⟨max (max NS NL) NA, ?_⟩
  intro a b ha hab hbC hR hmarg η hη w hwy hnear hcircle hdeep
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
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  have htsR : (t : ℝ) ≤ s := by exact_mod_cast hts
  -- the gain at `s`, capped by the remaining bits, is at most the chord gain at `t`
  have hgain : min (fiedlerStullTheorem16Gain d D b s) ((b : ℝ) + Real.logb 2 (dist w y)) ≤
      min (fiedlerStullTheorem16Gain d D b t) ((b : ℝ) - t) := by
    apply min_le_min
    · unfold fiedlerStullTheorem16Gain
      apply div_le_div_of_nonneg_right _ hD0.le
      nlinarith
    · linarith
  have hchord : min (η * (b : ℝ)) (pinned28PointK A y t) +
      min (fiedlerStullTheorem16Gain d D b s) ((b : ℝ) + Real.logb 2 (dist w y)) -
      (ε : ℝ) / 2 * (b : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A w b (advisedCapAdvice 2 (by decide) A y η b) : ℝ) := by
    rcases le_total b (2 * t) with hshort | hlong
    · have h := hS b (by omega) w hyw hsmall hrz hcirc hshort η hη
      have : min (fiedlerStullTheorem16Gain d D b s) ((b : ℝ) + Real.logb 2 (dist w y)) ≤
          (b : ℝ) - t := by
        have := min_le_right (fiedlerStullTheorem16Gain d D b s)
          ((b : ℝ) + Real.logb 2 (dist w y))
        linarith
      linarith
    · have hC : b ≤ C₀ * t := hbC.trans (Nat.mul_le_mul_left C₀ hat)
      have hmt : d * (2 - D) * ((b : ℝ) - t) + μ * b ≤ 2 * t := by
        have h2D : 0 ≤ d * (2 - D) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have h := hL b (by omega) w hyw hsmall hrz hcirc hlong hC hmt η hη
      push_cast at h
      linarith
  have hgrow : pinned28PointK A y s - pinned28PointK A y t ≤
      2 * ((s : ℝ) - (t : ℝ)) + CG * Real.logb 2 ((s : ℝ) + 2) + CG := hG t s hts
  have hst' : (s : ℝ) - (t : ℝ) ≤ 1 := by
    have : (s : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hst
    linarith
  have hlogsb : Real.logb 2 ((s : ℝ) + 2) ≤ Real.logb 2 ((b : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by have : (s : ℝ) ≤ b := by exact_mod_cast hsb
          linarith)
  have habs : CG * Real.logb 2 ((b : ℝ) + 2) + (CG + 2) ≤ (ε : ℝ) / 2 * (b : ℝ) :=
    hNA b (le_trans (le_max_right _ _) hR)
  refine ⟨s, has, hsb, hceil, ?_⟩
  have hFs : pinnedDistancePrecisionProfile A y s ≤
      pinned28PointK A y t + 2 + CG * Real.logb 2 ((b : ℝ) + 2) + CG := by
    change pinned28PointK A y s ≤ _
    nlinarith only [hgrow, hst', hlogsb, hCG]
  have hmin : min (pinnedDistancePrecisionProfile A y s) (η * (b : ℝ)) ≤
      min (η * (b : ℝ)) (pinned28PointK A y t) + 2 + CG * Real.logb 2 ((b : ℝ) + 2) + CG := by
    have hl : 0 ≤ CG * Real.logb 2 ((b : ℝ) + 2) := mul_nonneg hCG (lemma31_log_nonneg b)
    rcases le_total (η * (b : ℝ)) (pinned28PointK A y t) with h | h
    · rw [min_eq_left h]
      have := min_le_right (pinnedDistancePrecisionProfile A y s) (η * (b : ℝ))
      linarith
    · rw [min_eq_right h]
      have := min_le_left (pinnedDistancePrecisionProfile A y s) (η * (b : ℝ))
      linarith
  linarith only [hchord, hmin, habs]

/-- The circle separation premise from a clipped profile competitor row
with gain `G`, when for every integer `s ∈ [a, b]` the baseline `P`
satisfies `P ≤ f s + (b - s)`, `P ≤ f s + G s`, and `G s ≥ 2 ε b`,
and the cap slack `P ≥ η b + 2 ε b` holds. The competitor row must use
the same advice `σ` and the stated real-depth remaining-bit cap.
Fiedler–Stull, Lemma 31, equations (10)–(11) and (26), and Lemma 15. -/
theorem stullCircleSeparation_of_two_baselines
    (A : Set ℕ) (x y : PlanePoint) (a b : ℕ)
    (ε η : ℚ) (σ : BitString)
    (f G : ℕ → ℝ) (P : ℝ)
    (hbase1 : ∀ s : ℕ, a ≤ s → s ≤ b → P ≤ f s + ((b : ℝ) - (s : ℝ)))
    (hbase2 : ∀ s : ℕ, a ≤ s → s ≤ b → P ≤ f s + G s)
    (hGe : ∀ s : ℕ, a ≤ s → s ≤ b → 2 * (ε : ℝ) * (b : ℝ) ≤ G s)
    (hcap : (η : ℝ) * (b : ℝ) + 2 * (ε : ℝ) * (b : ℝ) ≤ P)
    (hComp : ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
      dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
      ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
      min (f s) ((η : ℝ) * (b : ℝ)) +
        min (G s) ((b : ℝ) + Real.logb 2 (dist w y)) -
          (ε : ℝ) * (b : ℝ) ≤ (advisedPrecisionComplexityNat 2 A w b σ : ℝ)) :
    StullCircleSeparation A x y b a ε η σ := by
  intro w hwy hwnear hwcircle hwlog
  obtain ⟨s, has, hsb, hround, hcomp⟩ := hComp w hwy hwnear hwcircle hwlog
  have hb1 := hbase1 s has hsb
  have hb2 := hbase2 s has hsb
  have hge := hGe s has hsb
  set k := (η : ℝ) * (b : ℝ)
  set e := (ε : ℝ) * (b : ℝ)
  set u := (b : ℝ) + Real.logb 2 (dist w y)
  set K := (advisedPrecisionComplexityNat 2 A w b σ : ℝ)
  change k + min e (u - e) ≤ K
  have hcap' : k + 2 * e ≤ P := by simpa only [k, e, mul_assoc] using hcap
  have hge' : 2 * e ≤ G s := by simpa only [e, mul_assoc] using hge
  have hu : (b : ℝ) - s ≤ u := by dsimp only [u]; linarith
  have h1 := min_le_left e (u - e)
  have h2 := min_le_right e (u - e)
  rcases le_total (f s) k with hsmall | hsmall
  · rw [min_eq_left hsmall] at hcomp
    rcases le_total (G s) u with hGu | hGu
    · rw [min_eq_left hGu] at hcomp; linarith
    · rw [min_eq_right hGu] at hcomp; linarith
  · rw [min_eq_right hsmall] at hcomp
    rcases le_total (G s) u with hGu | hGu
    · rw [min_eq_left hGu] at hcomp; linarith
    · rw [min_eq_right hGu] at hcomp; linarith

end

end Kolmogorov.PointToSet
