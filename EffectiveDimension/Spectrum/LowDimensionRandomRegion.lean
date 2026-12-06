/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.LowDimensionUpper
import EffectiveDimension.Spectrum.LowDimensionCopyRegion
import EffectiveDimension.Spectrum.SlopeRandomness
import EffectiveDimension.Line.LocalizedEnumerationTheorem
import EffectiveDimension.Line.LineSeparation
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Line.ConditionalDimension
import EffectiveDimension.Line.CompetingLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Random-region information estimates for planar lines

The estimates below isolate the uniform cap bound, the local random
prefix bound, and the algebraic combination of three information bounds
in the random region of the slope-insertion construction.

Stull (2022), Lemma 13, Section 4.2.
-/

namespace Kolmogorov.PointToSet

open Filter Kolmogorov
open scoped Topology ENNReal BigOperators Computability

/-- A rational, precision-dependent information rate made by weighting
the random-region rate and the previous-stage rate by the corresponding
lengths. Stull (2022), Lemma 13, the parameter η at (j,r). -/
def randomRegionRate (sq dq : ℚ) (m r : ℕ) : ℚ :=
  (sq * ((r : ℚ) - (m : ℚ)) + dq * (m : ℚ)) / (r : ℚ)

/-- The weighted rational cap rate is exactly the sum of the two
segment information budgets. Stull (2022), Lemma 13, equation (B1). -/
theorem randomRegionRate_mul_precision
    (sq dq : ℚ) (m r : ℕ) (hr : 0 < r) :
    (randomRegionRate sq dq m r : ℝ) * (r : ℝ) =
      (sq : ℝ) * ((r : ℝ) - (m : ℝ)) + (dq : ℝ) * (m : ℝ) := by
  have hne : (r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hr)
  unfold randomRegionRate
  push_cast
  field_simp [hne]

/-- For a sufficiently small positive tolerance γ, the rational
slope and parameter rates can be chosen once and for all with
information gaps strictly between γ/8 and γ/4.
Stull (2022), Lemma 13, rationalization of (B1). -/
theorem randomRegion_exists_rational_rates
    (s d γ : ℝ) (hγ : 0 < γ)
    (hγs : γ < 4 * s) (hγd : γ < 4 * d) :
    ∃ sq dq : ℚ,
      0 < (sq : ℝ) ∧ 0 < (dq : ℝ) ∧
      γ / 8 < s - (sq : ℝ) ∧ s - (sq : ℝ) < γ / 4 ∧
      γ / 8 < d - (dq : ℝ) ∧ d - (dq : ℝ) < γ / 4 := by
  have hsinterval : s - γ / 4 < s - γ / 8 := by
    linarith only [hγ]
  have hdinterval : d - γ / 4 < d - γ / 8 := by
    linarith only [hγ]
  obtain ⟨sq, hsqlo, hsqhi⟩ := exists_rat_btwn hsinterval
  obtain ⟨dq, hdqlo, hdqhi⟩ := exists_rat_btwn hdinterval
  refine ⟨sq, dq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hsqlo, hγs]
  · linarith only [hdqlo, hγd]
  · linarith only [hsqhi]
  · linarith only [hsqlo]
  · linarith only [hdqhi]
  · linarith only [hdqlo]

/-- When the requested tolerance is at least d+s, the
random-region lower bound follows immediately from nonnegativity
of precision complexity, without any enumeration argument.
Stull (2022), Lemma 13, large-tolerance case. -/
theorem randomRegion_lower_of_large_tolerance
    (a b d s γ : ℝ) (hγ : d + s ≤ γ)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1)) (J₀ : ℕ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ r : ℕ, h j < r → r ≤ slopeCopyCut s h (j + 1) →
        (d + s - γ) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b
              (slopeInsertedAbscissa a (y 0) s h J₀))
            (dyadicRadius r) : ℝ) := by
  refine ⟨0, ?_⟩
  intro j _ r _ _
  have hcoefficient : d + s - γ ≤ 0 := sub_nonpos.mpr hγ
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hnonpos : (d + s - γ) * (r : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefficient hr
  have hcost : 0 ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b (slopeInsertedAbscissa a (y 0) s h J₀))
        (dyadicRadius r) : ℝ) := Nat.cast_nonneg _
  exact hnonpos.trans hcost

/-- The precision-dependent information gap is bounded between
γ/8 and γ/4 when the two rational rates approximate their prescribed
real rates with those gaps, and the stage lies before the precision.
Stull (2022), Lemma 13, equation (B1). -/
theorem randomRegionRate_gap
    (s d γ : ℝ) (sq dq : ℚ) (m r : ℕ)
    (hm : 0 < m) (hmr : m ≤ r)
    (hsq : γ / 8 < s - (sq : ℝ) ∧ s - (sq : ℝ) < γ / 4)
    (hdq : γ / 8 < d - (dq : ℝ) ∧ d - (dq : ℝ) < γ / 4) :
    γ / 8 <
      (s * ((r : ℝ) - (m : ℝ)) + d * (m : ℝ)) / (r : ℝ) -
        (randomRegionRate sq dq m r : ℝ) ∧
      (s * ((r : ℝ) - (m : ℝ)) + d * (m : ℝ)) / (r : ℝ) -
        (randomRegionRate sq dq m r : ℝ) < γ / 4 := by
  have hr : 0 < r := lt_of_lt_of_le hm hmr
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlen : 0 ≤ (r : ℝ) - (m : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hmr)
  have hbudget :
      (((s * ((r : ℝ) - (m : ℝ)) + d * (m : ℝ)) / (r : ℝ)) -
        (randomRegionRate sq dq m r : ℝ)) * (r : ℝ) =
      (s - (sq : ℝ)) * ((r : ℝ) - (m : ℝ)) +
        (d - (dq : ℝ)) * (m : ℝ) := by
    rw [sub_mul, div_mul_cancel₀ _ hrpos.ne']
    rw [randomRegionRate_mul_precision sq dq m r hr]
    ring
  have hlo₁ := mul_le_mul_of_nonneg_right hsq.1.le hlen
  have hlo₂ := mul_lt_mul_of_pos_right hdq.1 hmpos
  have hhi₁ := mul_le_mul_of_nonneg_right hsq.2.le hlen
  have hhi₂ := mul_lt_mul_of_pos_right hdq.2 hmpos
  have hlo :
      (γ / 8) * (r : ℝ) <
        (s - (sq : ℝ)) * ((r : ℝ) - (m : ℝ)) +
          (d - (dq : ℝ)) * (m : ℝ) := by
    linarith only [hlo₁, hlo₂]
  have hhi :
      (s - (sq : ℝ)) * ((r : ℝ) - (m : ℝ)) +
          (d - (dq : ℝ)) * (m : ℝ) <
        (γ / 4) * (r : ℝ) := by
    linarith only [hhi₁, hhi₂]
  constructor
  · apply (mul_lt_mul_iff_of_pos_right hrpos).mp
    rw [hbudget]
    exact hlo
  · apply (mul_lt_mul_iff_of_pos_right hrpos).mp
    rw [hbudget]
    exact hhi

/-- The fixed separation tolerance and cap slack satisfy the exact
numerical ratio 4θ/δ₀ = γ/8. This corrects the slack calculation
in Stull (2022), Lemma 13. -/
theorem randomRegion_tolerance_ratio_eq
    (γ : ℝ) (hγ : 0 < γ) :
    4 * (γ ^ 2 / 512) / (γ / 16) = γ / 8 := by
  have hne : γ ≠ 0 := hγ.ne'
  field_simp [hne]
  ring

private theorem randomRegion_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hr]

/-- For the same cap advice at all precision levels, the advised
information at the selected precision is eventually below η+θ times
that precision, uniformly in the nonnegative cap level η.
Lutz–Stull (2020), Lemma 3.3; Stull (2022), Lemma 13, the
hypothesis of localized enumeration. -/
theorem randomRegion_cap_rate_upper_uniform
    (A : Set ℕ) (p : PlanePoint) (θ : ℝ) (hθ : 0 < θ) :
    ∃ R : ℕ, ∀ η : ℝ, 0 ≤ η →
      ∀ r : ℕ, R ≤ r →
      (advisedPrecisionComplexityNat 2 A p r
        (advisedCapAdvice 2 (by decide) A p η r) : ℝ) ≤
        (η + θ) * (r : ℝ) := by
  obtain ⟨C, _hC, hprofile⟩ :=
    advisedCapAdvice_profile_uniform 2 (by decide) A p
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound C θ hθ
  refine ⟨R, ?_⟩
  intro η hη r hr
  have hprofile_r := (hprofile η hη r).2 r le_rfl
  have habs := (abs_le.mp hprofile_r).2
  have hmin :
      min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2) A p
            (dyadicRadius r) : ℝ) ≤ η * (r : ℝ) :=
    min_le_left _ _
  have hlog := hR r hr
  linarith only [habs, hmin, hlog]

/-- The uniform cap profile supplies an information lower bound
at every coarse precision t≤r with a constant independent of η.
Lutz–Stull (2020), Lemma 3.3; Stull (2022), Lemma 13,
the parameter contribution to the separation estimate. -/
theorem randomRegion_cap_precision_lower_uniform
    (A : Set ℕ) (p : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ η : ℝ, 0 ≤ η → ∀ r t : ℕ, t ≤ r →
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) A p
          (dyadicRadius t) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A p t
          (advisedCapAdvice 2 (by decide) A p η r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hp⟩ :=
    advisedCapAdvice_profile_uniform 2 (by decide) A p
  refine ⟨C, hC, ?_⟩
  intro η hη r t htr
  have habs := (hp η hη r).2 t htr
  have hlo := (abs_le.mp habs).1
  linarith only [hlo]

/-- The local random prefix is preserved as advised conditional
abscissa information, with logarithmic cost at r and at the
CURRENT stage h_j, and never at h_(j+1).
Stull (2022), Lemma 13, estimate (B2). -/
theorem randomRegion_advised_abscissa_lower
    (a b d s : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hs : 0 < s ∧ s < d)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1)) (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η →
      ∀ j : ℕ, J₀ ≤ j →
      ∀ r t : ℕ,
        h j ≤ r → t ≤ r → t ≤ slopeCopyCut s h (j + 1) →
      s * (t : ℝ) -
        C * (Real.logb 2 ((r : ℝ) + 2) +
          Real.logb 2 ((h j : ℝ) + 2)) - C ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne (slopeInsertedAbscissa a (y 0) s h J₀))
        (lineParameters a b) t r
        (advisedCapAdvice 2 (by decide) ∅
          (lineParameters a b) η r) : ℝ) := by
  let p := lineParameters a b
  let x := slopeInsertedAbscissa a (y 0) s h J₀
  have hsOne : 0 < s ∧ s < 1 :=
    ⟨hs.1, lt_of_lt_of_le hs.2 hd.2⟩
  have hmono : StrictMono h := hStage.2.1
  have hgrowth : ∀ j, 2 ^ (h j) ≤ h (j + 1) := hStage.growth
  obtain ⟨C₀, hC₀, hlocal⟩ :=
    slopeInsertion_random_prefix_local
      (lineParameterOracle ∅ a b) a s y h J₀
      hsOne hRandom hmono hgrowth hCopy
  obtain ⟨C₁, c₁, hC₁, hc₁, hpoint⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) ∅ p
  obtain ⟨C₂, hC₂, hpres⟩ :=
    advisedCap_condition_preservation_uniform
      1 2 (by decide) (by decide) ∅ p
  let C : ℝ := C₀ + C₁ + c₁ + C₂ + 1
  have hC : 0 ≤ C := by dsimp only [C]; linarith only [hC₀, hC₁, hc₁, hC₂]
  refine ⟨C, hC, ?_⟩
  intro η hη j hj r t hhr htr htcut
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lj : ℝ := Real.logb 2 ((h j : ℝ) + 2)
  have hLr : 0 ≤ Lr := randomRegion_log_nonneg r
  have hLj : 0 ≤ Lj := randomRegion_log_nonneg (h j)
  have hloc :
      s * (t : ℝ) - C₀ * (Lr + Lj) - C₀ ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x)
        (dyadicRadius t) : ℝ) := by
    simpa only [x, Lr, Lj] using
      (hlocal j hj r t hhr htr htcut)
  have hpointCost :
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b) (euclideanOne x)
        (dyadicRadius t) : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r : ℝ) + C₁ * Lr + c₁ := by
    simpa only [lineParameterOracle, p, Lr] using
      (hpoint (euclideanOne x) t r htr)
  have hpresCost :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p t r
        (advisedCapAdvice 2 (by decide) ∅ p η r) : ℝ) +
      C₂ * Lr + C₂ := by
    simpa only [p, Lr] using
      (hpres η hη (euclideanOne x) t r)
  have hCoeffR : C₀ + C₁ + C₂ ≤ C := by
    dsimp only [C]
    linarith only [hc₁]
  have hCoeffJ : C₀ ≤ C := by
    dsimp only [C]
    linarith only [hC₁, hc₁, hC₂]
  have hConst : C₀ + c₁ + C₂ ≤ C := by
    dsimp only [C]
    linarith only [hC₁]
  have hrBound := mul_le_mul_of_nonneg_right hCoeffR hLr
  have hjBound := mul_le_mul_of_nonneg_right hCoeffJ hLj
  have hError :
      C₀ * (Lr + Lj) + C₀ + C₁ * Lr + c₁ + C₂ * Lr + C₂ ≤
      C * (Lr + Lj) + C := by
    calc
      _ = (C₀ + C₁ + C₂) * Lr + C₀ * Lj +
          (C₀ + c₁ + C₂) := by ring
      _ ≤ C * Lr + C * Lj + C :=
        add_le_add (add_le_add hrBound hjBound) hConst
      _ = C * (Lr + Lj) + C := by ring
  change
      s * (t : ℝ) - C * (Lr + Lj) - C ≤
        (advisedConditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) ∅
          (euclideanOne x) p t r
          (advisedCapAdvice 2 (by decide) ∅ p η r) : ℝ)
  linarith only [hloc, hpointCost, hpresCost, hError]

/-- Competing incident lines have at least the coarse capped parameter
information plus s times the annular precision gap, with only current
stage and current precision logarithmic overhead.
Stull (2022), Lemma 13, estimates (B2)–(B3). -/
theorem randomRegion_competing_line_lower
    (a b d s : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hs : 0 < s ∧ s < d)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1)) (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η →
      ∀ j : ℕ, J₀ ≤ j →
      ∀ r k : ℕ, h j ≤ k → k ≤ r →
        r ≤ slopeCopyCut s h (j + 1) →
      ∀ u v : ℝ,
        u * (slopeInsertedAbscissa a (y 0) s h J₀) + v =
          a * (slopeInsertedAbscissa a (y 0) s h J₀) + b →
        (u, v) ≠ (a, b) →
        dyadicRadius (k + 1) ≤
          dist (lineParameters a b) (lineParameters u v) →
        dist (lineParameters a b) (lineParameters u v) ≤
          dyadicRadius k →
        min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ) +
          s * ((r - k : ℕ) : ℝ) -
          C * (Real.logb 2 ((r : ℝ) + 2) +
            Real.logb 2 ((h j : ℝ) + 2)) - C ≤
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r
          (advisedCapAdvice 2 (by decide) ∅
            (lineParameters a b) η r) : ℝ) := by
  let p := lineParameters a b
  let x := slopeInsertedAbscissa a (y 0) s h J₀
  obtain ⟨C₀, hC₀, hlocal⟩ :=
    randomRegion_advised_abscissa_lower
      a b d s hd hs h y J₀ hStage hRandom hCopy
  obtain ⟨C₁, hC₁, hcap⟩ :=
    randomRegion_cap_precision_lower_uniform ∅ p
  obtain ⟨C₂, hsep⟩ :=
    lineAlternative_complexity_with_advice ∅ a b x
  let C : ℝ := C₀ + C₁ + |C₂| + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro η hη j hj r k hjk hkr hrCut u v hincident hne hdist hclose
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lj : ℝ := Real.logb 2 ((h j : ℝ) + 2)
  let σ : BitString := advisedCapAdvice 2 (by decide) ∅ p η r
  have hLr : 0 ≤ Lr := randomRegion_log_nonneg r
  have hLj : 0 ≤ Lj := randomRegion_log_nonneg (h j)
  have hhr : h j ≤ r := hjk.trans hkr
  have htCut : r - k ≤ slopeCopyCut s h (j + 1) :=
    (Nat.sub_le r k).trans hrCut
  have hB₂ :
      s * ((r - k : ℕ) : ℝ) - C₀ * (Lr + Lj) - C₀ ≤
        (advisedConditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) ∅
          (euclideanOne x) p (r - k) r σ : ℝ) := by
    simpa only [x, p, σ, Lr, Lj] using
      (hlocal η hη j hj r (r - k) hhr (Nat.sub_le r k) htCut)
  have hCap :
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅ p
          (dyadicRadius k) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅ p k σ : ℝ) +
        C₁ * Lr + C₁ := by
    simpa only [p, σ, Lr] using
      (hcap η hη r k hkr)
  have hSeparation :
      (advisedPrecisionComplexityNat 2 ∅ p k σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) ∅
          (euclideanOne x) p (r - k) r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r σ : ℝ) +
        C₂ * Lr + C₂ := by
    simpa only [p, x, Lr] using
      (hsep σ u v r k hincident hne hdist hclose hkr)
  have hCoeffR : C₀ + C₁ + C₂ ≤ C := by
    dsimp only [C]
    have hC₂ := le_abs_self C₂
    linarith only [hC₂]
  have hCoeffJ : C₀ ≤ C := by
    dsimp only [C]
    linarith only [hC₁, abs_nonneg C₂]
  have hConst : C₀ + C₁ + C₂ ≤ C := hCoeffR
  have hrBound := mul_le_mul_of_nonneg_right hCoeffR hLr
  have hjBound := mul_le_mul_of_nonneg_right hCoeffJ hLj
  have hError :
      C₀ * (Lr + Lj) + C₀ + C₁ * Lr + C₁ + C₂ * Lr + C₂ ≤
        C * (Lr + Lj) + C := by
    calc
      _ = (C₀ + C₁ + C₂) * Lr + C₀ * Lj +
          (C₀ + C₁ + C₂) := by ring
      _ ≤ C * Lr + C * Lj + C :=
        add_le_add (add_le_add hrBound hjBound) hConst
      _ = C * (Lr + Lj) + C := by ring
  change
      min (η * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅ p
          (dyadicRadius k) : ℝ) +
        s * ((r - k : ℕ) : ℝ) - C * (Lr + Lj) - C ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ)
  linarith only [hB₂, hCap, hSeparation, hError]

/-- The two cases in the competing-line separation calculation:
if the cap threshold precedes the ordinary parameter complexity the
slope information pays for separation; otherwise the ordinary
parameter lower bound and the random-region rate gap pay for it.
Stull (2022), Lemma 13, the arithmetic of (B3). -/
theorem randomRegion_min_separation
    (d s δ θ η ζ C E Pk Q : ℝ)
    (r m k : ℕ) (hmk : m ≤ k) (hkr : k ≤ r)
    (hδ : 0 ≤ δ) (hδs : δ ≤ s) (hsd : s ≤ d)
    (hζ : 0 ≤ ζ) (hC : 0 ≤ C)
    (hGap :
      (η + δ) * (r : ℝ) ≤
        s * ((r : ℝ) - (m : ℝ)) + d * (m : ℝ))
    (hBudget :
      E + ζ * (k : ℝ) + C ≤ θ * (r : ℝ))
    (hPlain :
      (d - ζ) * (k : ℝ) - C ≤ Pk)
    (hRaw :
      min (η * (r : ℝ)) Pk +
        s * ((r - k : ℕ) : ℝ) - E ≤ Q) :
    (η - θ) * (r : ℝ) +
      δ * ((r - k : ℕ) : ℝ) ≤ Q := by
  have hKnonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmkr : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
  have hrem : ((r - k : ℕ) : ℝ) =
      (r : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hkr]
  rw [hrem] at hRaw ⊢
  by_cases hfirst : η * (r : ℝ) ≤ Pk
  · rw [min_eq_left hfirst] at hRaw
    have hζcost : 0 ≤ ζ * (k : ℝ) + C :=
      add_nonneg (mul_nonneg hζ hKnonneg) hC
    have hE : E ≤ θ * (r : ℝ) := by
      linarith only [hBudget, hζcost]
    have hscost :
        δ * ((r : ℝ) - (k : ℝ)) ≤
          s * ((r : ℝ) - (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hδs (sub_nonneg.mpr hkrR)
    linarith only [hRaw, hE, hscost]
  · have hsecond : Pk ≤ η * (r : ℝ) :=
      (lt_of_not_ge hfirst).le
    rw [min_eq_right hsecond] at hRaw
    have hgain :
        0 ≤ (d - s) * ((k : ℝ) - (m : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hsd) (sub_nonneg.mpr hmkr)
    have hdeltak : 0 ≤ δ * (k : ℝ) :=
      mul_nonneg hδ hKnonneg
    have hidentity :
        d * (k : ℝ) + s * ((r : ℝ) - (k : ℝ)) =
        s * ((r : ℝ) - (m : ℝ)) + d * (m : ℝ) +
          (d - s) * ((k : ℝ) - (m : ℝ)) := by ring
    nlinarith only
      [hRaw, hPlain, hBudget, hGap, hgain, hdeltak, hidentity]

/-- The localized enumeration estimate at a coarse scale m≤r, with
the fixed tolerance δ₀=γ/16 and cap slack θ=γ²/512. Its constant
is uniform in η, the finite cap advice, and both precision levels.
Stull (2022), Lemma 13, estimate (B4). -/
theorem randomRegion_localized_triple_upper
    (a b x d s γ : ℝ) (hγ : 0 < γ)
    (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ,
      ∀ η : ℝ, 0 ≤ η →
      η + γ ^ 2 / 512 ≤ max d s + 1 →
      ∀ m r : ℕ, m ≤ r → R ≤ r →
      (∀ u v : ℝ, u * x + v = a * x + b →
        dyadicRadius r ≤
          dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) <
          dyadicRadius m →
        (η - γ ^ 2 / 512) * (r : ℝ) +
          (γ / 16) * ((r : ℝ) + Real.logb 2
            (dist (lineParameters u v)
              (lineParameters a b))) ≤
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r
          (advisedCapAdvice 2 (by decide) ∅
            (lineParameters a b) η r) : ℝ)) →
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r
        (advisedCapAdvice 2 (by decide) ∅
          (lineParameters a b) η r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b x) (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        (lineParameters a b) (linePoint a b x) m r : ℝ) +
      (γ / 8) * (r : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let θ : ℝ := γ ^ 2 / 512
  let δ : ℝ := γ / 16
  let M : ℝ := max d s + 1
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hM : 0 ≤ M := by
    dsimp only [M]
    have hmax : d ≤ max d s := le_max_left d s
    linarith only [hmax, hd]
  obtain ⟨C, hC, hlocal⟩ :=
    localized_line_enumeration_with_advice
      ∅ a b x δ M hδ hM
  obtain ⟨R, hcap⟩ :=
    randomRegion_cap_rate_upper_uniform
      ∅ (lineParameters a b) θ hθ
  refine ⟨C, hC, R, ?_⟩
  intro η hη hηM m r hmr hr hsep
  let σ : BitString := advisedCapAdvice 2 (by decide) ∅
    (lineParameters a b) η r
  have hcost :
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters a b) r σ : ℝ) ≤
        (η + θ) * (r : ℝ) := by
    simpa only [σ] using hcap η hη r hr
  have hsep' :
      ∀ u v : ℝ, u * x + v = a * x + b →
        dyadicRadius r ≤
          dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) <
          dyadicRadius m →
        (η - θ) * (r : ℝ) +
          δ * ((r : ℝ) + Real.logb 2
            (dist (lineParameters u v)
              (lineParameters a b))) ≤
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r σ : ℝ) := by
    simpa only [σ, θ, δ] using hsep
  have htriple :=
    hlocal σ r m η θ hmr hθ hη
      (show η + θ ≤ M by simpa only [θ, M] using hηM)
      hcost hsep'
  have hratio : 4 * θ / δ = γ / 8 := by
    simpa only [θ, δ] using
      randomRegion_tolerance_ratio_eq γ hγ
  rw [hratio] at htriple
  simpa only [σ] using htriple

/-- The final numerical implication of the localized-enumeration
bound, the midpoint conditional estimate, and the advised joint
information estimate. Stull (2022), Lemma 13, (B4)–(B7). -/
theorem randomRegion_three_information_bounds
    (d s γ : ℝ) (hd : d ≤ 1) (m r : ℕ) (hmr : m ≤ r)
    (P T Q E₁ E₂ : ℝ)
    (hEnumeration :
      T ≤ P + Q + (γ / 8) * (r : ℝ) + E₁)
    (hCondition : Q ≤ (γ / 8) * (r : ℝ))
    (hJoint :
      (1 + s) * (r : ℝ) - (1 - d) * (m : ℝ) -
        (γ / 4) * (r : ℝ) - E₂ ≤ T)
    (hError : E₁ + E₂ ≤ (γ / 2) * (r : ℝ)) :
    (d + s - γ) * (r : ℝ) ≤ P := by
  have hreal : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
  have hnonneg :
      0 ≤ (1 - d) * ((r : ℝ) - (m : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hreal)
  linarith only [hEnumeration, hCondition, hJoint, hError, hnonneg]

private theorem randomRegion_log_mono
    (m r : ℕ) (hmr : m ≤ r) :
    Real.logb 2 ((m : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hcast : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
  linarith only [hcast]

private theorem randomRegion_log_one_le (r : ℕ) :
    1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  have htwo : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hmono := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ (r : ℝ) + 2 by
      have hn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hn])
  linarith only [htwo, hmono]

private theorem randomRegion_cut_lower
    (s : ℝ) (h : ℕ → ℕ) (j : ℕ) :
    s * (h j : ℝ) - 1 < (slopeCopyCut s h j : ℝ) := by
  have hfloor : s * (h j : ℝ) <
      (⌊s * (h j : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  change s * (h j : ℝ) <
    (slopeCopyCut s h j : ℝ) + 1 at hfloor
  linarith only [hfloor]

private theorem randomRegion_cut_upper
    (s : ℝ) (hs : 0 ≤ s) (h : ℕ → ℕ) (j : ℕ) :
    (slopeCopyCut s h j : ℝ) ≤ s * (h j : ℝ) := by
  change (⌊s * (h j : ℝ)⌋₊ : ℝ) ≤ s * (h j : ℝ)
  exact Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg _))

private theorem randomRegion_stage_index
    (h : ℕ → ℕ) (hzero : h 0 = 1)
    (hmono : StrictMono h) (j : ℕ) :
    j + 1 ≤ h j := by
  induction j with
  | zero => simp [hzero]
  | succ j ih =>
      have hstep : h j < h (j + 1) :=
        hmono (Nat.lt_succ_self j)
      change j + 2 ≤ h (j + 1)
      omega

private theorem randomRegion_annulus_log
    (r k : ℕ) (hkr : k ≤ r)
    (D : ℝ) (hD : 0 < D)
    (hUpper : D ≤ dyadicRadius k) :
    (γ : ℝ) → 0 ≤ γ →
      γ * ((r : ℝ) + Real.logb 2 D) ≤
        γ * ((r - k : ℕ) : ℝ) := by
  intro γ hγ
  have hlogradius :
      Real.logb 2 (dyadicRadius k) = -(k : ℝ) := by
    change Real.logb 2 (((2 : ℝ)⁻¹) ^ k) = -(k : ℝ)
    rw [Real.logb_pow, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hlog :
      Real.logb 2 D ≤ -(k : ℝ) := by
    calc
      Real.logb 2 D ≤ Real.logb 2 (dyadicRadius k) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hD hUpper
      _ = -(k : ℝ) := hlogradius
  have hcast : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := by
    have hn : r - k + k = r := Nat.sub_add_cancel hkr
    have hh : ((r - k : ℕ) : ℝ) + (k : ℝ) = (r : ℝ) := by
      exact_mod_cast hn
    linarith only [hh]
  have hbase :
      (r : ℝ) + Real.logb 2 D ≤ ((r-k : ℕ) : ℝ) := by
    linarith only [hlog, hcast]
  exact mul_le_mul_of_nonneg_left hbase hγ

/-- The local random-prefix information produces an annular separation
premise with a single fixed tolerance and with constants independent of
the rational cap rate, the stage, the precision and the alternative line.
Stull (2022), Lemma 13, estimates (B2)–(B4). -/
theorem randomRegion_local_separation
    (a b d s γ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hs : 0 < s ∧ s < d) (hγ : 0 < γ)
    (hγs : γ < 4 * s)
    (sq dq : ℚ)
    (hsq : 0 < (sq : ℝ) ∧
      γ / 8 < s - (sq : ℝ) ∧ s - (sq : ℝ) < γ / 4)
    (hdq : 0 < (dq : ℝ) ∧
      γ / 8 < d - (dq : ℝ) ∧ d - (dq : ℝ) < γ / 4)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1))
    (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ R : ℕ, ∀ j : ℕ, J₀ ≤ j →
      ∀ r : ℕ, R ≤ r → h j < r →
        r ≤ slopeCopyCut s h (j + 1) →
      ∀ u v : ℝ,
        u * slopeInsertedAbscissa a (y 0) s h J₀ + v =
          a * slopeInsertedAbscissa a (y 0) s h J₀ + b →
        dyadicRadius r ≤
          dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) <
          dyadicRadius (h j) →
        ((randomRegionRate sq dq (h j) r : ℝ) - γ ^ 2 / 512) *
            (r : ℝ) +
          (γ / 16) * ((r : ℝ) +
            Real.logb 2
              (dist (lineParameters u v) (lineParameters a b))) ≤
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r
          (advisedCapAdvice 2 (by decide) ∅
            (lineParameters a b)
            (randomRegionRate sq dq (h j) r : ℝ) r) : ℝ) := by
  let δ : ℝ := γ / 16
  let θ : ℝ := γ ^ 2 / 512
  let ζ : ℝ := θ / 4
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδs : δ ≤ s := by
    dsimp only [δ]
    linarith only [hγs, hs.1]
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  obtain ⟨Ccomp, hCcomp, hComp⟩ :=
    randomRegion_competing_line_lower
      a b d s hd hs h y J₀ hStage hRandom hCopy
  obtain ⟨D, hParameter⟩ :=
    staticPointDimension_linear_lower
      2 ∅ (lineParameters a b) d hd.1.le hDim.ge ζ hζ
  let C : ℝ := 4 * Ccomp + |D| + 8
  have _hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound C (θ / 2)
      (by positivity)
  refine ⟨R, ?_⟩
  intro j hj r hrR hHrl hrc u v hIncident hDistLow hDistHigh
  let m : ℕ := h j
  let eta : ℝ := randomRegionRate sq dq m r
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lm : ℝ := Real.logb 2 ((m : ℝ) + 2)
  let distance : ℝ := dist (lineParameters u v) (lineParameters a b)
  let σ : BitString := advisedCapAdvice 2 (by decide) ∅
    (lineParameters a b) eta r
  have hmPos : 0 < m := by
    have hinit : h 0 ≤ h j :=
      hStage.2.1.monotone (Nat.zero_le j)
    rw [hStage.1] at hinit
    dsimp only [m]
    omega
  have hmr : m ≤ r := by dsimp only [m]; omega
  have hrPos : 0 < r := lt_of_lt_of_le hmPos hmr
  have hrReal : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPos
  have hmReal : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmPos
  have hmle : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
  have hRr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hLr : 0 ≤ Lr := randomRegion_log_nonneg r
  have hLm : 0 ≤ Lm := randomRegion_log_nonneg m
  have hLmLe : Lm ≤ Lr := randomRegion_log_mono m r hmr
  have hLone : 1 ≤ Lr := randomRegion_log_one_le r
  have hEtaMul :
      eta * (r : ℝ) =
        (sq : ℝ) * ((r : ℝ) - (m : ℝ)) +
          (dq : ℝ) * (m : ℝ) := by
    simpa only [eta] using
      randomRegionRate_mul_precision sq dq m r hrPos
  have hEta : 0 ≤ eta := by
    have hRemainder : 0 ≤ (r : ℝ) - (m : ℝ) :=
      sub_nonneg.mpr hmle
    have hsum :
        0 ≤ (sq : ℝ) * ((r : ℝ) - (m : ℝ)) +
          (dq : ℝ) * (m : ℝ) :=
      add_nonneg (mul_nonneg hsq.1.le hRemainder)
        (mul_nonneg hdq.1.le hmReal.le)
    nlinarith only [hEtaMul, hsum, hrReal]
  have hGapNum :=
    (randomRegionRate_gap s d γ sq dq m r hmPos hmr
      ⟨hsq.2.1, hsq.2.2⟩ ⟨hdq.2.1, hdq.2.2⟩).1
  have hAlpha :
      (eta + δ) * (r : ℝ) ≤
        s * ((r : ℝ) - (m : ℝ)) + d * (m : ℝ) := by
    have hgap : δ <
        (s * ((r : ℝ) - (m : ℝ)) + d * (m : ℝ)) / (r : ℝ) -
          eta := by
      dsimp only [δ]
      linarith only [hGapNum, hγ]
    have hscaled := mul_lt_mul_of_pos_right hgap hrReal
    have hdiv :
        ((s * ((r : ℝ) - (m : ℝ)) +
          d * (m : ℝ)) / (r : ℝ)) * (r : ℝ) =
        s * ((r : ℝ) - (m : ℝ)) + d * (m : ℝ) := by
      field_simp
    nlinarith only [hscaled, hdiv]
  have hDpos : 0 < distance := by
    dsimp only [distance]
    exact (dyadicRadius_pos r).trans_le hDistLow
  have hMone : dyadicRadius m < 1 := by
    have hrad : dyadicRadius m ≤ dyadicRadius 1 :=
      dyadicRadius_antitone hmPos
    have hOne : dyadicRadius 1 = (1 / 2 : ℝ) := by
      norm_num [dyadicRadius]
    linarith only [hrad, hOne]
  have hDone : distance < 1 := by
    dsimp only [distance]
    linarith only [hDistHigh, hMone]
  obtain ⟨k, hkr, hAnnLower, hAnnUpper⟩ :=
    exists_dyadicRadius_bracket distance r hDpos hDone hDistLow
  have hmk : m ≤ k := by
    by_contra hbad
    have hsmall : k + 1 ≤ m := by omega
    have hrad : dyadicRadius m ≤ dyadicRadius (k + 1) :=
      dyadicRadius_antitone hsmall
    have hd : dyadicRadius (k + 1) < distance := hAnnLower
    linarith only [hrad, hd, hDistHigh]
  have hNotEqual : (u, v) ≠ (a, b) := by
    intro heq
    have hu : u = a := congrArg Prod.fst heq
    have hv : v = b := congrArg Prod.snd heq
    have hzero : distance = 0 := by
      dsimp only [distance]
      rw [hu, hv, dist_self]
    linarith only [hDpos, hzero]
  let E : ℝ := Ccomp * (Lr + Lm) + Ccomp
  have hCompBound :
      min (eta * (r : ℝ))
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) +
        s * ((r - k : ℕ) : ℝ) - E ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) := by
    have hh := hComp eta hEta j hj r k
      (by simpa only [m] using hmk) hkr hrc u v
      hIncident hNotEqual
      (by simpa only [distance, dist_comm] using hAnnLower.le)
      (by simpa only [distance, dist_comm] using hAnnUpper)
    have hraw :
        min (eta * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius k) : ℝ) +
          s * ((r - k : ℕ) : ℝ) -
          Ccomp * (Lr + Lm) - Ccomp ≤
        (advisedPrecisionComplexityNat 2 ∅
          (lineParameters u v) r σ : ℝ) := by
      simpa only [eta, m, Lr, Lm, σ] using hh
    dsimp only [E]
    linarith only [hraw]
  have hEbound :
      E + |D| ≤ C * Lr + C := by
    have hcoeff : 2 * Ccomp ≤ C := by
      dsimp only [C]
      linarith only [hCcomp, abs_nonneg D]
    have hconstant : Ccomp + |D| ≤ C := by
      dsimp only [C]
      linarith only [hCcomp]
    have hscaled : 2 * Ccomp * Lr ≤ C * Lr :=
      mul_le_mul_of_nonneg_right hcoeff hLr
    have hLmScaled : Ccomp * Lm ≤ Ccomp * Lr :=
      mul_le_mul_of_nonneg_left hLmLe hCcomp
    have hsum : Ccomp * (Lr + Lm) ≤ 2 * Ccomp * Lr := by
      nlinarith only [hLmScaled]
    have hupper :
        2 * Ccomp * Lr + Ccomp + |D| ≤ C * Lr + C := by
      linarith only [hscaled, hconstant]
    dsimp only [E]
    linarith only [hsum, hupper]
  have hAbsorb : C * Lr + C ≤ (θ / 2) * (r : ℝ) := by
    simpa only [Lr] using hR r hrR
  have hζk :
      ζ * (k : ℝ) ≤ (θ / 4) * (r : ℝ) := by
    have hk : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
    have hmulk := mul_le_mul_of_nonneg_left hk hζ.le
    simpa only [ζ] using hmulk
  have hBudget :
      E + ζ * (k : ℝ) + |D| ≤ θ * (r : ℝ) := by
    have hθr : 0 ≤ θ * (r : ℝ) :=
      mul_nonneg hθ.le hRr
    have hthree :
        E + ζ * (k : ℝ) + |D| ≤
          (3 / 4 : ℝ) * (θ * (r : ℝ)) := by
      nlinarith only [hEbound, hAbsorb, hζk]
    nlinarith only [hthree, hθr]
  have hPlain :
      (d - ζ) * (k : ℝ) - |D| ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius k) : ℝ) := by
    have hh := hParameter k
    linarith only [hh, le_abs_self D]
  have hNumerical :
      (eta - θ) * (r : ℝ) +
        δ * ((r - k : ℕ) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ) := by
    exact randomRegion_min_separation d s δ θ eta ζ |D| E
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius k) : ℝ)
      (advisedPrecisionComplexityNat 2 ∅
        (lineParameters u v) r σ : ℝ)
      r m k hmk hkr hδ hδs hs.2.le hζ.le
      (abs_nonneg D) hAlpha hBudget hPlain hCompBound
  have hLogDistance :
      δ * ((r : ℝ) + Real.logb 2 distance) ≤
        δ * ((r - k : ℕ) : ℝ) :=
    randomRegion_annulus_log r k hkr
      distance hDpos hAnnUpper δ hδ
  change
    (eta - θ) * (r : ℝ) +
      δ * ((r : ℝ) + Real.logb 2 distance) ≤
    (advisedPrecisionComplexityNat 2 ∅
      (lineParameters u v) r σ : ℝ)
  exact (add_le_add le_rfl hLogDistance).trans hNumerical

/-- Uniform cap and random-abscissa information give a stage-local
lower bound for the complete parameter–abscissa triple in every
post-copy region. Stull (2022), Lemma 13, estimate (B6);
Lutz–Stull (2020), finite-advice point chain rule. -/
theorem randomRegion_joint_lower
    (a b d s : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hs : 0 < s ∧ s < d)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1))
    (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ η : ℝ, 0 ≤ η →
      ∀ j : ℕ, J₀ ≤ j →
      ∀ r : ℕ, h j ≤ r →
        r ≤ slopeCopyCut s h (j + 1) →
        η * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius r) : ℝ) →
      η * (r : ℝ) + (slopeCopyCut s h j : ℝ) +
        ((r : ℝ) - (h j : ℝ)) -
        C * (Real.logb 2 ((r : ℝ) + 2) +
          Real.logb 2 ((h j : ℝ) + 2)) - C ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b
          (slopeInsertedAbscissa a (y 0) s h J₀)) r
        (advisedCapAdvice 2 (by decide) ∅
          (lineParameters a b) η r) : ℝ) := by
  let x : ℝ := slopeInsertedAbscissa a (y 0) s h J₀
  let p : PlanePoint := lineParameters a b
  have hsOne : 0 < s ∧ s < 1 :=
    ⟨hs.1, hs.2.trans_le hd.2⟩
  obtain ⟨Cafter, hCafter, hAfter⟩ :=
    slopeInsertion_after_block_lower
      (lineParameterOracle ∅ a b) a s y h J₀
      hsOne hRandom hStage.2.1
      (fun j => hStage.growth j) hCopy
  obtain ⟨Coracle, cOracle, hCoracle, hcOracle, hOracle⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      1 2 (by decide) (by decide) ∅ p
  obtain ⟨Cpres, hCpres, hPres⟩ :=
    advisedCap_condition_preservation_uniform
      1 2 (by decide) (by decide) ∅ p
  obtain ⟨Ccap, hCcap, hCap⟩ :=
    advisedCapAdvice_profile_uniform 2 (by decide) ∅ p
  obtain ⟨Cchain, hChain⟩ :=
    euclideanPointChain_with_advice
      1 2 (by decide) (by decide) ∅ (euclideanOne x) p
  let C : ℝ :=
    8 + Cafter + Coracle + cOracle + Cpres + Ccap + |Cchain|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro η hη j hj r hhr hrCut hηr
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let Lh : ℝ := Real.logb 2 ((h j : ℝ) + 2)
  let σ : BitString := advisedCapAdvice 2 (by decide) ∅ p η r
  have hLr : 0 ≤ Lr := randomRegion_log_nonneg r
  have hLh : 0 ≤ Lh := randomRegion_log_nonneg (h j)
  have hAfterLower :
      (slopeCopyCut s h j : ℝ) + ((r : ℝ) - (h j : ℝ)) -
        Cafter * (Lr + Lh) - Cafter ≤
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius r) : ℝ) := by
    simpa only [x, Lr, Lh] using hAfter j hj r hhr hrCut
  have hOracleBound :
      (precisionComplexityNat (euclideanPresentation 1)
        (lineParameterOracle ∅ a b)
        (euclideanOne x) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r : ℝ) +
        Coracle * Lr + cOracle := by
    simpa only [lineParameterOracle, p, Lr] using
      hOracle (euclideanOne x) r r le_rfl
  have hPresBound :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r σ : ℝ) +
      Cpres * Lr + Cpres := by
    simpa only [p, σ, Lr] using hPres η hη (euclideanOne x) r r
  have hCapAt := (hCap η hη r).2 r le_rfl
  have hCapLower :
      η * (r : ℝ) ≤
        (advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) +
          Ccap * Lr + Ccap := by
    have hmin :
        min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation 2) ∅
            p (dyadicRadius r) : ℝ) = η * (r : ℝ) :=
      min_eq_left hηr
    rw [hmin] at hCapAt
    have hlo := (abs_le.mp hCapAt).1
    dsimp only [σ, Lr] at hlo ⊢
    linarith only [hlo]
  have hChainBound :
      (advisedPrecisionComplexityNat 2 ∅ p r σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p r r σ : ℝ) ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) +
        Cchain * Lr + Cchain := by
    simpa only [lineTriplePoint, p] using (hChain σ r).2
  have hCoeffR :
      Cafter + Coracle + Cpres + Ccap + Cchain ≤ C := by
    dsimp only [C]
    linarith only [hCafter, hCoracle, hcOracle, hCpres, hCcap,
      le_abs_self Cchain]
  have hCoeffH : Cafter ≤ C := by
    dsimp only [C]
    linarith only [hCoracle, hcOracle, hCpres, hCcap,
      abs_nonneg Cchain]
  have hConst :
      Cafter + cOracle + Cpres + Ccap + Cchain ≤ C := by
    dsimp only [C]
    linarith only [hCafter, hCoracle, hCpres, hCcap,
      le_abs_self Cchain, hcOracle]
  have hScaledR := mul_le_mul_of_nonneg_right hCoeffR hLr
  have hScaledH := mul_le_mul_of_nonneg_right hCoeffH hLh
  have hError :
      Cafter * (Lr + Lh) + Cafter + Coracle * Lr +
        cOracle + Cpres * Lr + Cpres + Ccap * Lr + Ccap +
        Cchain * Lr + Cchain ≤ C * (Lr + Lh) + C := by
    nlinarith only [hScaledR, hScaledH, hConst]
  change
    η * (r : ℝ) + (slopeCopyCut s h j : ℝ) +
      ((r : ℝ) - (h j : ℝ)) -
      C * (Lr + Lh) - C ≤
    (advisedPrecisionComplexityNat 3 ∅
      (lineTriplePoint a b x) r σ : ℝ)
  linarith only [hAfterLower, hOracleBound,
    hPresBound, hCapLower, hChainBound, hError]


private def randomRegion_jointRationalVector
    (q : Fin 3 → ℚ) : Fin 4 → ℚ :=
  fun j =>
    if j.val = 0 then q 1
    else if j.val = 1 then q 2
    else if j.val = 2 then q 0
    else q 1 * q 0 + q 2

private theorem randomRegion_jointRationalVector_computable :
    Computable randomRegion_jointRationalVector := by
  have h0 : Computable (fun q : Fin 3 → ℚ => q 0) :=
    Computable.fin_app.comp Computable.id (Computable.const (0 : Fin 3))
  have h1 : Computable (fun q : Fin 3 → ℚ => q 1) :=
    Computable.fin_app.comp Computable.id (Computable.const (1 : Fin 3))
  have h2 : Computable (fun q : Fin 3 → ℚ => q 2) :=
    Computable.fin_app.comp Computable.id (Computable.const (2 : Fin 3))
  have hproduct :
      Computable (fun q : Fin 3 → ℚ => q 1 * q 0 + q 2) := by
    have hmul := computable₂_ratMul.comp h1 h0
    have hadd := computable₂_ratAdd.comp hmul h2
    exact hadd
  apply computable_rational_coordinates
  intro j
  fin_cases j
  · simpa [randomRegion_jointRationalVector] using h1
  · simpa [randomRegion_jointRationalVector] using h2
  · simpa [randomRegion_jointRationalVector] using h0
  · simpa [randomRegion_jointRationalVector] using hproduct

private def randomRegion_jointRationalCode
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode 4
    (randomRegion_jointRationalVector
      (rationalEuclideanVectorDecode 3 z.1.1.1))

private theorem randomRegion_jointRationalCode_computable :
    Computable randomRegion_jointRationalCode := by
  have hfirst :
      Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hsecond :
      Computable (@Prod.fst (BitString × BitString) ℕ) :=
    Computable.fst
  have hthird :
      Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hcode :
      Computable (fun z : ((BitString × BitString) × ℕ) × ℕ =>
        z.1.1.1) :=
    hthird.comp (hsecond.comp hfirst)
  have hdecode := (rationalEuclideanVectorDecode_computable 3).comp hcode
  have hvector := randomRegion_jointRationalVector_computable.comp hdecode
  have h := (rationalEuclideanVectorCode_computable 4).comp hvector
  exact h

private theorem randomRegion_canonicalTriple_center
    (i : ℕ) :
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode 3
          (natBits (euclideanCanonicalIndex 3 i))) =
      (euclideanPresentation 3).ι i := by
  calc
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode 3
          (natBits (euclideanCanonicalIndex 3 i))) =
        (euclideanPresentation 3).ι (euclideanCanonicalIndex 3 i) := by
          rw [euclideanPresentation_center_rationalVector]
          have hm :
              decodeBits (natBits (euclideanCanonicalIndex 3 i)) =
                euclideanCanonicalIndex 3 i :=
            decodeBits_natBits _
          simp only [rationalEuclideanVectorDecode, hm]
          rfl
    _ = (euclideanPresentation 3).ι i :=
      euclideanCanonicalIndex_center 3 i

private theorem randomRegion_jointRational_geometry
    (a b x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (q : Fin 3 → ℚ) (r : ℕ)
    (hq : dist (rationalEuclideanPoint q)
      (lineTriplePoint a b x) < dyadicRadius r) :
    dist
      (rationalEuclideanPoint (randomRegion_jointRationalVector q))
      (euclideanAppend (lineParameters a b) (linePoint a b x)) ≤
      2 * (|a| + 4) * dyadicRadius r := by
  let ρ : ℝ := dyadicRadius r
  let ε : ℝ := (|a| + 4) * ρ
  have hρ : 0 ≤ ρ := (dyadicRadius_pos r).le
  have hρone : ρ ≤ 1 := by
    have hh := dyadicRadius_antitone (Nat.zero_le r)
    simpa [ρ, dyadicRadius] using hh
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have h0 :
      |(q 0 : ℝ) - x| ≤ ρ := by
    have hd := euclidean_coordinate_dist_le
      (rationalEuclideanPoint q) (lineTriplePoint a b x)
      (0 : Fin 3)
    have hc := hd.trans hq.le
    simpa only [ρ, rationalEuclideanPoint_apply,
      lineTriplePoint_zero, Real.dist_eq] using hc
  have h1 :
      |(q 1 : ℝ) - a| ≤ ρ := by
    have hd := euclidean_coordinate_dist_le
      (rationalEuclideanPoint q) (lineTriplePoint a b x)
      (1 : Fin 3)
    have hc := hd.trans hq.le
    simpa only [ρ, rationalEuclideanPoint_apply,
      lineTriplePoint_one, Real.dist_eq] using hc
  have h2 :
      |(q 2 : ℝ) - b| ≤ ρ := by
    have hd := euclidean_coordinate_dist_le
      (rationalEuclideanPoint q) (lineTriplePoint a b x)
      (2 : Fin 3)
    have hc := hd.trans hq.le
    simpa only [ρ, rationalEuclideanPoint_apply,
      lineTriplePoint_two, Real.dist_eq] using hc
  have hxabs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hq1abs : |(q 1 : ℝ)| ≤ |a| + 1 := by
    have htriangle :
        |(q 1 : ℝ)| ≤ |(q 1 : ℝ) - a| + |a| := by
      calc
        |(q 1 : ℝ)| = |((q 1 : ℝ) - a) + a| := by
          congr 1
          ring
        _ ≤ |(q 1 : ℝ) - a| + |a| := abs_add_le _ _
    linarith only [htriangle, h1, hρone]
  have hfirst :
      |((q 1 : ℝ) - a) * x| ≤ ρ := by
    rw [abs_mul]
    have hmul :=
      mul_le_mul_of_nonneg_left hxabs (abs_nonneg ((q 1 : ℝ) - a))
    have hprod :=
      mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [hmul, hprod]
  have hsecond :
      |(q 1 : ℝ) * ((q 0 : ℝ) - x)| ≤ (|a| + 1) * ρ := by
    rw [abs_mul]
    have hleft := mul_le_mul_of_nonneg_left h0 (abs_nonneg (q 1 : ℝ))
    have hright :=
      mul_le_mul_of_nonneg_right hq1abs hρ
    nlinarith only [hleft, hright]
  have hordinate :
      |(q 1 : ℝ) * (q 0 : ℝ) + (q 2 : ℝ) - (a * x + b)| ≤
        (|a| + 3) * ρ := by
    have heq :
        (q 1 : ℝ) * (q 0 : ℝ) + (q 2 : ℝ) - (a * x + b) =
          ((q 1 : ℝ) - a) * x +
          (q 1 : ℝ) * ((q 0 : ℝ) - x) +
          ((q 2 : ℝ) - b) := by ring
    rw [heq]
    have htri :=
      abs_add_le
        (((q 1 : ℝ) - a) * x +
          (q 1 : ℝ) * ((q 0 : ℝ) - x))
        ((q 2 : ℝ) - b)
    have htri' :=
      abs_add_le (((q 1 : ℝ) - a) * x)
        ((q 1 : ℝ) * ((q 0 : ℝ) - x))
    nlinarith only [htri, htri', hfirst, hsecond, h2]
  have hparamsZero :
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (0 : Fin 4) = a := by
    have hproj :=
      euclideanAppend_castAdd
        (lineParameters a b) (linePoint a b x) (0 : Fin 2)
    change
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (0 : Fin 4) = lineParameters a b (0 : Fin 2) at hproj
    exact hproj.trans (lineParameters_zero a b)
  have hparamsOne :
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (1 : Fin 4) = b := by
    have hproj :=
      euclideanAppend_castAdd
        (lineParameters a b) (linePoint a b x) (1 : Fin 2)
    change
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (1 : Fin 4) = lineParameters a b (1 : Fin 2) at hproj
    exact hproj.trans (lineParameters_one a b)
  have hpointZero :
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (2 : Fin 4) = x := by
    have hproj :=
      euclideanAppend_natAdd
        (lineParameters a b) (linePoint a b x) (0 : Fin 2)
    change
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (2 : Fin 4) = linePoint a b x (0 : Fin 2) at hproj
    exact hproj.trans (linePoint_zero a b x)
  have hpointOne :
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (3 : Fin 4) = a * x + b := by
    have hproj :=
      euclideanAppend_natAdd
        (lineParameters a b) (linePoint a b x) (1 : Fin 2)
    change
      (euclideanAppend (lineParameters a b) (linePoint a b x))
        (3 : Fin 4) = linePoint a b x (1 : Fin 2) at hproj
    exact hproj.trans (linePoint_one a b x)
  have hcoord (i : Fin 4) :
      dist
        ((randomRegion_jointRationalVector q i : ℚ) : ℝ)
        ((euclideanAppend (lineParameters a b) (linePoint a b x)) i) ≤
      ε := by
    fin_cases i
    · have hsmall : ρ ≤ ε := by
        dsimp only [ε]
        have hco : 1 ≤ |a| + 4 := by
          linarith only [abs_nonneg a]
        have hh := mul_le_mul_of_nonneg_right hco hρ
        simpa only [one_mul] using hh
      have hresult : |(q 1 : ℝ) - a| ≤ ε := h1.trans hsmall
      change
        dist (q 1 : ℝ)
          ((euclideanAppend (lineParameters a b) (linePoint a b x))
            (0 : Fin 4)) ≤ ε
      rw [hparamsZero, Real.dist_eq]
      exact hresult
    · have hsmall : ρ ≤ ε := by
        dsimp only [ε]
        have hco : 1 ≤ |a| + 4 := by
          linarith only [abs_nonneg a]
        have hh := mul_le_mul_of_nonneg_right hco hρ
        simpa only [one_mul] using hh
      have hresult : |(q 2 : ℝ) - b| ≤ ε := h2.trans hsmall
      change
        dist (q 2 : ℝ)
          ((euclideanAppend (lineParameters a b) (linePoint a b x))
            (1 : Fin 4)) ≤ ε
      rw [hparamsOne, Real.dist_eq]
      exact hresult
    · have hsmall : ρ ≤ ε := by
        dsimp only [ε]
        have hco : 1 ≤ |a| + 4 := by
          linarith only [abs_nonneg a]
        have hh := mul_le_mul_of_nonneg_right hco hρ
        simpa only [one_mul] using hh
      have hresult : |(q 0 : ℝ) - x| ≤ ε := h0.trans hsmall
      change
        dist (q 0 : ℝ)
          ((euclideanAppend (lineParameters a b) (linePoint a b x))
            (2 : Fin 4)) ≤ ε
      rw [hpointZero, Real.dist_eq]
      exact hresult
    · have hsmall : (|a| + 3) * ρ ≤ ε := by
        dsimp only [ε]
        have hco : |a| + 3 ≤ |a| + 4 := by
          linarith only [abs_nonneg a]
        exact mul_le_mul_of_nonneg_right hco hρ
      have hresult :
          |(q 1 : ℝ) * (q 0 : ℝ) + (q 2 : ℝ) -
            (a * x + b)| ≤ ε :=
        hordinate.trans hsmall
      have hcast :
          (((q 1 * q 0 + q 2 : ℚ) : ℝ)) =
            (q 1 : ℝ) * (q 0 : ℝ) + (q 2 : ℝ) := by
        push_cast
        ring
      change
        dist (((q 1 * q 0 + q 2 : ℚ) : ℝ))
          ((euclideanAppend (lineParameters a b) (linePoint a b x))
            (3 : Fin 4)) ≤ ε
      rw [hpointOne, Real.dist_eq, hcast]
      exact hresult
  rw [EuclideanSpace.dist_eq]
  simp only [rationalEuclideanPoint_apply]
  calc
    Real.sqrt
      (∑ i : Fin 4, dist
        ((randomRegion_jointRationalVector q i : ℚ) : ℝ)
        ((euclideanAppend (lineParameters a b) (linePoint a b x)) i) ^ 2)
        ≤ Real.sqrt (∑ _i : Fin 4, ε ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro i _
          nlinarith only [hcoord i, hε,
            (show 0 ≤ dist
              ((randomRegion_jointRationalVector q i : ℚ) : ℝ)
              ((euclideanAppend
                (lineParameters a b) (linePoint a b x)) i)
              from dist_nonneg)]
    _ = Real.sqrt ((4 : ℝ) * ε ^ 2) := by simp
    _ = (2 : ℝ) * ε := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        Real.sqrt_sq hε]
      norm_num
    _ = 2 * (|a| + 4) * dyadicRadius r := by
      dsimp only [ε, ρ]
      ring

/-- A finite-precision description of the line triple gives a
description of the joint parameter and line-point coordinates with
only logarithmic precision overhead. Lutz–Lutz (2018), Theorem 3,
and Stull (2022), Lemma 13, the incidence map used in (B5). -/
theorem randomRegion_parameterLinePoint_le_triple
    (a b x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend (lineParameters a b) (linePoint a b x))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius r) : ℝ) +
      C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ :=
    exists_dyadicRadius_lt
      (show 0 < (1 : ℝ) / (2 * (|a| + 4)) by positivity)
  have hfactor :
      2 * (|a| + 4) * dyadicRadius c < 1 := by
    have hpos : 0 < 2 * (|a| + 4) := by positivity
    have hh := (lt_div_iff₀ hpos).mp hc
    simpa only [mul_comm] using hh
  obtain ⟨Crec, hCrec, hReconstruct⟩ :=
    precisionComplexityNat_le_of_reconstruction
      ∅ 3 4 randomRegion_jointRationalCode
      randomRegion_jointRationalCode_computable 1
  obtain ⟨Cref, hCref, hRefine⟩ :=
    precisionComplexityNat_refine_const ∅ 3 c
  let C : ℝ := 10 + 4 * Crec + Cref
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r
  have hReconstructInput :
      ∀ i : ℕ,
        dist ((euclideanPresentation 3).ι i) (lineTriplePoint a b x) <
          dyadicRadius (r + c) →
        ∃ e < 1, ∃ q : Fin 4 → ℚ,
          randomRegion_jointRationalCode
            (((natBits (euclideanCanonicalIndex 3 i), []), 0), e) =
              rationalEuclideanVectorCode 4 q ∧
          dist (rationalEuclideanPoint q)
            (euclideanAppend (lineParameters a b) (linePoint a b x)) <
              dyadicRadius r := by
    intro i hi
    let z : Fin 3 → ℚ :=
      rationalEuclideanVectorDecode 3
        (natBits (euclideanCanonicalIndex 3 i))
    refine ⟨0, by decide, randomRegion_jointRationalVector z, rfl, ?_⟩
    have hcenter :
        rationalEuclideanPoint z = (euclideanPresentation 3).ι i :=
      randomRegion_canonicalTriple_center i
    have hz :
        dist (rationalEuclideanPoint z) (lineTriplePoint a b x) <
          dyadicRadius (r + c) := by
      simpa only [hcenter] using hi
    have hGeom :=
      randomRegion_jointRational_geometry a b x hx z (r + c) hz
    have hrad :
        dyadicRadius (r + c) = dyadicRadius r * dyadicRadius c := by
      simp [dyadicRadius, pow_add]
    have hbound :
        2 * (|a| + 4) * dyadicRadius (r + c) <
          dyadicRadius r := by
      rw [hrad]
      have hm := mul_lt_mul_of_pos_right hfactor (dyadicRadius_pos r)
      nlinarith only [hm]
    exact hGeom.trans_lt hbound
  have hCost := hReconstruct (lineTriplePoint a b x)
    (euclideanAppend (lineParameters a b) (linePoint a b x))
    ([] : BitString) 0 (r + c) r hReconstructInput
  have hzero : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hCodeRaw :
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend (lineParameters a b) (linePoint a b x))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius (r + c)) : ℝ) +
          Crec + Crec + Crec := by
    simpa [hzero] using hCost
  have hCode :
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend (lineParameters a b) (linePoint a b x))
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius (r + c)) : ℝ) +
      3 * Crec := by
    linarith only [hCodeRaw]
  have hRef :
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius (r + c)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius r) : ℝ) +
      Cref * Real.logb 2 ((r : ℝ) + 2) + Cref :=
    hRefine (lineTriplePoint a b x) r
  have hL := randomRegion_log_one_le r
  have hCoeff : Cref ≤ C := by
    dsimp only [C]
    linarith only [hCrec]
  have hConst : Cref + 3 * Crec ≤ C := by
    dsimp only [C]
    linarith only [hCrec]
  have hmult :=
    mul_le_mul_of_nonneg_right hCoeff (randomRegion_log_nonneg r)
  linarith only [hCode, hRef, hmult, hConst]


private theorem randomRegion_condition_precision_antitone
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (t r R : ℕ) (hrR : r ≤ R) :
    conditionalPrecisionComplexityNat m n hm hn A x y t R ≤
      conditionalPrecisionComplexityNat m n hm hn A x y t r := by
  unfold conditionalPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_
    (conditionalPrecisionComplexity_finite m n hm hn A x y t r)
  have hrad : dyadicRadius R ≤ dyadicRadius r :=
    dyadicRadius_antitone hrR
  unfold conditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact le_iSup_of_le j
    (le_iSup_of_le (lt_of_lt_of_le hj hrad) le_rfl)

/-- A mixed-precision description of the line parameters conditioned
on the point at precision r is small after the preceding copy block.
The output precision is h_j and the condition precision is r≥h_j.
Stull (2022), Lemmas 12–13, estimate (B5), and Lutz–Lutz (2018),
the two point chain rules. -/
theorem randomRegion_midpoint_conditional_small
    (a b d s γ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 < s ∧ s < d) (hγ : 0 < γ)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1))
    (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅
      (lineParameters a b) d h)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ r : ℕ, h j ≤ r →
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅
          (lineParameters a b)
          (linePoint a b
            (slopeInsertedAbscissa a (y 0) s h J₀))
          (h j) r : ℝ) ≤ (γ / 8) * (r : ℝ) := by
  let x : ℝ := slopeInsertedAbscissa a (y 0) s h J₀
  let p : PlanePoint := lineParameters a b
  let P : PlanePoint := linePoint a b x
  have hsOne : 0 < s ∧ s < 1 :=
    ⟨hs.1, hs.2.trans_le hd.2⟩
  have hunit : 0 ≤ x ∧ x ≤ 1 := by
    have hcan :=
      slopeInsertedBits_canonical_of_random
        (lineParameterOracle ∅ a b) a s y h J₀
        hRandom hStage.2.1 (fun j => hStage.growth j) hCopy
    have hupper :=
      binaryReal_prefix_strict_upper
        (slopeInsertedBits a (y 0) s h J₀) hcan 0
    have hlt : x < 1 := by
      change binaryReal (slopeInsertedBits a (y 0) s h J₀) < 1
      simpa [binaryPrefix, Kolmogorov.bitsValue,
        Kolmogorov.bitsNum] using hupper
    exact ⟨slopeInsertedAbscissa_nonneg a (y 0) s h J₀, hlt.le⟩
  obtain ⟨Cmap, hCmap, hMap⟩ :=
    randomRegion_parameterLinePoint_le_triple a b x hunit
  obtain ⟨Cx, hCx, hXupper⟩ :=
    slopeInsertion_abscissa_conditional_upper
      a b (y 0) s h J₀ hCopy
  obtain ⟨cForward, hForward⟩ :=
    euclideanPointChain
      1 2 (by decide) (by decide) ∅ (euclideanOne x) p
  obtain ⟨cReverse, hReverse⟩ :=
    euclideanPointChain
      2 2 (by decide) (by decide) ∅ p P
  obtain ⟨Jcopy, hCopyLower⟩ :=
    slopeInsertion_copyRegion_lower
      a b d s (γ / 16) hd hDim hs
      (by positivity) h y J₀ hStage hRandom hCopy
  let E : ℝ := 48 + Cmap + Cx + |cForward| + |cReverse|
  have _hE : 0 ≤ E := by dsimp only [E]; positivity
  have hEcoeff :
      36 + Cmap + Cx ≤ E := by
    dsimp only [E]
    linarith only [abs_nonneg cForward, abs_nonneg cReverse]
  have hEconst :
      Cmap + Cx + cForward + cReverse ≤ E := by
    dsimp only [E]
    linarith only [le_abs_self cForward, le_abs_self cReverse]
  obtain ⟨Rlog, hLog⟩ :=
    eventually_logarithmic_precision_bound
      E (γ / 32) (by positivity)
  obtain ⟨Jidx, hJidx⟩ :=
    exists_nat_gt (32 / γ)
  let J : ℕ := max J₀ (max Jcopy (max Rlog (Jidx + 1)))
  refine ⟨J, ?_⟩
  intro j hj r hHr
  have hjStart : J₀ ≤ j := (le_max_left _ _).trans hj
  have hjCopy : Jcopy ≤ j :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hjRlog : Rlog ≤ j :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hj))
  have hjIndex : Jidx + 1 ≤ j :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hj))
  have hjPos : 0 < j := by omega
  have hStageIndex :
      j + 1 ≤ h j :=
    randomRegion_stage_index h hStage.1 hStage.2.1 j
  have hHlog : Rlog ≤ h j := by omega
  have hIndexReal : (32 : ℝ) / γ < (j : ℝ) := by
    have hh : (Jidx : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (show Jidx ≤ j by omega)
    exact hJidx.trans_le hh
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hjPos
  have hIndexSmall : 1 / (j : ℝ) ≤ γ / 32 := by
    have hh := (div_lt_iff₀ hγ).mp hIndexReal
    have hne : (32 : ℝ) ≠ 0 := by norm_num
    have hpos : (0 : ℝ) < (32 : ℝ) := by norm_num
    apply (div_le_iff₀ hjR).2
    nlinarith only [hh, hpos, hγ]
  let H : ℕ := h j
  let L : ℝ := Real.logb 2 ((H : ℝ) + 2)
  have hL : 0 ≤ L := randomRegion_log_nonneg H
  have hHpos : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hHs : (H : ℝ) ≤ (r : ℝ) := by exact_mod_cast hHr
  have hUpper :
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅ (euclideanOne x) p H H : ℝ) ≤
      (slopeCopyCut s h j : ℝ) + Cx * L + Cx := by
    simpa only [p, x, H, L] using hXupper j hjStart
  have hParam :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        p (dyadicRadius H) : ℝ) ≤
        (d + 1 / (j : ℝ)) * (H : ℝ) := by
    simpa only [p, H] using (hStage.2.2 j hjPos).2.1
  have hcut : slopeCopyCut s h j < H := by
    simpa only [H] using (hCopy j hjStart).2
  have hPointLower :
      (d + s - γ / 16) * (H : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius H) : ℝ) := by
    simpa only [P, x, H] using
      hCopyLower j hjCopy H hcut (le_refl H)
  have hCutUpper :
      (slopeCopyCut s h j : ℝ) ≤ s * (H : ℝ) :=
    randomRegion_cut_upper s hs.1.le h j
  have hJointUpper :
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend p P) (dyadicRadius H) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius H) : ℝ) +
        Cmap * L + Cmap := by
    simpa only [p, P, L] using hMap H
  have hChainFirst :
      (precisionComplexityNat (euclideanPresentation 3) ∅
        (lineTriplePoint a b x) (dyadicRadius H) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        p (dyadicRadius H) : ℝ) +
      (conditionalPrecisionComplexityNat 1 2
        (by decide) (by decide) ∅
        (euclideanOne x) p H H : ℝ) +
        18 * L + cForward := by
    simpa only [lineTriplePoint, p, L] using (hForward H).1
  have hChainSecond :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius H) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H H : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 4) ∅
        (euclideanAppend p P) (dyadicRadius H) : ℝ) +
        18 * L + cReverse := by
    simpa only [L] using (hReverse H).2
  have hMidpoint :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H H : ℝ) ≤
      ((1 / (j : ℝ)) + γ / 16) * (H : ℝ) +
        (36 + Cmap + Cx) * L +
        (Cmap + Cx + cForward + cReverse) := by
    linarith only [hParam, hUpper, hCutUpper, hPointLower,
      hJointUpper, hChainFirst, hChainSecond]
  have hError :
      (36 + Cmap + Cx) * L +
        (Cmap + Cx + cForward + cReverse) ≤
      (γ / 32) * (H : ℝ) := by
    have hScaled := mul_le_mul_of_nonneg_right hEcoeff hL
    have hh : E * L + E ≤ (γ / 32) * (H : ℝ) :=
      hLog H hHlog
    linarith only [hScaled, hEconst, hh]
  have hIndexScaled :=
    mul_le_mul_of_nonneg_right hIndexSmall hHpos
  have hBound :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H H : ℝ) ≤
      (γ / 8) * (H : ℝ) := by
    linarith only [hMidpoint, hError, hIndexScaled]
  have hAntitone :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H r : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H H : ℝ) := by
    exact_mod_cast
      randomRegion_condition_precision_antitone
        2 2 (by decide) (by decide) ∅ p P H H r hHr
  have hRnonneg : (0 : ℝ) ≤ γ / 8 := by positivity
  have hRscaled := mul_le_mul_of_nonneg_left hHs hRnonneg
  change
    (conditionalPrecisionComplexityNat 2 2
      (by decide) (by decide) ∅ p P H r : ℝ) ≤
      (γ / 8) * (r : ℝ)
  linarith only [hAntitone, hBound, hRscaled]


/-- At every sufficiently late random-region precision the copied
parameter information and the random post-copy information pay for
the line point. The cap tolerance and enumeration slack are fixed
over the stage and precision; only the rational weighted cap level
depends on them. Stull (2022), Lemma 13, (B1)–(B7). -/
theorem slopeInsertion_randomRegion_lower
    (a b d s γ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 < s ∧ s < d) (hγ : 0 < γ)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1)) (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hRandom : IsRelativePrefixRandom
      (lineParameterOracle ∅ a b) y)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ r : ℕ, h j < r → r ≤ slopeCopyCut s h (j + 1) →
        (d + s - γ) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (slopeInsertedAbscissa a (y 0) s h J₀))
            (dyadicRadius r) : ℝ) := by
  by_cases hlarge : d + s ≤ γ
  · exact randomRegion_lower_of_large_tolerance
      a b d s γ hlarge h y J₀
  let ε : ℝ := min γ (min (s / 4) ((d - s) / 4))
  have hε : 0 < ε := by
    dsimp only [ε]
    apply lt_min hγ
    apply lt_min
    · linarith only [hs.1]
    · linarith only [hs.2]
  have hεγ : ε ≤ γ := min_le_left _ _
  have hεs : ε ≤ s / 4 :=
    (min_le_right γ _).trans (min_le_left _ _)
  have hεd : ε ≤ (d - s) / 4 :=
    (min_le_right γ _).trans (min_le_right _ _)
  have hεs4 : ε < 4 * s := by
    linarith only [hεs, hs.1]
  have hεd4 : ε < 4 * d := by
    linarith only [hεs, hs.2, hd.1]
  have hεOne : ε ≤ (1 : ℝ) / 4 := by
    linarith only [hεs, hs.2, hd.2]
  obtain ⟨sq, dq, hsq0, hdq0, hsqlo, hsqhi,
      hdqlo, hdqhi⟩ :=
    randomRegion_exists_rational_rates s d ε hε hεs4 hεd4
  let δ : ℝ := ε / 16
  let θ : ℝ := ε ^ 2 / 512
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθsmall : θ ≤ 1 := by
    have hε0 : 0 ≤ ε := hε.le
    have hsquared : ε ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 :=
      (sq_le_sq₀ hε0 (by norm_num)).mpr hεOne
    dsimp only [θ]
    nlinarith only [hsquared]
  have hsOne : 0 < s ∧ s < 1 :=
    ⟨hs.1, hs.2.trans_le hd.2⟩
  let x : ℝ := slopeInsertedAbscissa a (y 0) s h J₀
  let p : PlanePoint := lineParameters a b
  let P : PlanePoint := linePoint a b x
  obtain ⟨Rsep, hSeparation⟩ :=
    randomRegion_local_separation a b d s ε hd hs hε
      hεs4 sq dq ⟨hsq0, hsqlo, hsqhi⟩
      ⟨hdq0, hdqlo, hdqhi⟩ hDim h y J₀
      hStage hRandom hCopy
  obtain ⟨Cloc, hCloc, Rloc, hLocal⟩ :=
    randomRegion_localized_triple_upper
      a b x d s ε hε hd.1.le
  obtain ⟨Jmid, hMidpoint⟩ :=
    randomRegion_midpoint_conditional_small
      a b d s ε hd hDim hs hε h y J₀
      hStage hRandom hCopy
  obtain ⟨Cjoint, hCjoint, hJoint⟩ :=
    randomRegion_joint_lower
      a b d s hd hs h y J₀ hStage hRandom hCopy
  obtain ⟨D, hParameter⟩ :=
    staticPointDimension_linear_lower
      2 ∅ p d hd.1.le hDim.ge (ε / 16) hδ
  let E : ℝ := Cloc + 2 * Cjoint + 10
  have _hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨Rerror, hRerror⟩ :=
    eventually_logarithmic_precision_bound
      E (ε / 2) (by positivity)
  let F : ℝ := |D| + 1
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  obtain ⟨Rparam, hRparam⟩ :=
    eventually_logarithmic_precision_bound F δ hδ
  let R : ℕ := max Rsep (max Rloc (max Rparam Rerror))
  let J : ℕ := max J₀ (max Jmid R)
  refine ⟨J, ?_⟩
  intro j hj r hHrl hrCut
  have hjStart : J₀ ≤ j := (le_max_left _ _).trans hj
  have hjMid : Jmid ≤ j :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hjR : R ≤ j :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  have hStageIndex :
      j + 1 ≤ h j :=
    randomRegion_stage_index h hStage.1 hStage.2.1 j
  have hrR : R ≤ r := by omega
  have hrSep : Rsep ≤ r := (le_max_left _ _).trans hrR
  have hrLoc : Rloc ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hrR)
  have hrParam : Rparam ≤ r :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hrR))
  have hrError : Rerror ≤ r :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hrR))
  let H : ℕ := h j
  let q : ℕ := slopeCopyCut s h j
  let eta : ℝ := randomRegionRate sq dq H r
  let σ : BitString := advisedCapAdvice 2 (by decide) ∅ p eta r
  let Lr : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let LH : ℝ := Real.logb 2 ((H : ℝ) + 2)
  have hHpos : 0 < H := by
    dsimp only [H]
    omega
  have hHr : H ≤ r := by dsimp only [H]; omega
  have hrPos : 0 < r := lt_of_lt_of_le hHpos hHr
  have hrReal : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrPos
  have hHreal : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hHpos
  have hRr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hHrReal : (H : ℝ) ≤ (r : ℝ) := by exact_mod_cast hHr
  have hLr : 0 ≤ Lr := randomRegion_log_nonneg r
  have hLH : 0 ≤ LH := randomRegion_log_nonneg H
  have hLbound : LH ≤ Lr := randomRegion_log_mono H r hHr
  have hLone : 1 ≤ Lr := randomRegion_log_one_le r
  have hEtaMul :
      eta * (r : ℝ) =
      (sq : ℝ) * ((r : ℝ) - (H : ℝ)) +
      (dq : ℝ) * (H : ℝ) := by
    simpa only [eta] using
      randomRegionRate_mul_precision sq dq H r hrPos
  have hEta : 0 ≤ eta := by
    have hqrest : 0 ≤ (r : ℝ) - (H : ℝ) :=
      sub_nonneg.mpr hHrReal
    have hsum :=
      add_nonneg
        (mul_nonneg hsq0.le hqrest)
        (mul_nonneg hdq0.le hHreal.le)
    nlinarith only [hEtaMul, hsum, hrReal]
  have hsqD : (sq : ℝ) ≤ d - ε / 8 := by
    linarith only [hsqlo, hs.2]
  have hdqD : (dq : ℝ) ≤ d - ε / 8 := by
    linarith only [hdqlo]
  have hEtaCostBound :
      eta * (r : ℝ) ≤ (d - ε / 8) * (r : ℝ) := by
    have hqrest : 0 ≤ (r : ℝ) - (H : ℝ) :=
      sub_nonneg.mpr hHrReal
    have hmul1 := mul_le_mul_of_nonneg_right hsqD hqrest
    have hmul2 := mul_le_mul_of_nonneg_right hdqD hHreal.le
    nlinarith only [hEtaMul, hmul1, hmul2]
  have hParamCost :
      eta * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          p (dyadicRadius r) : ℝ) := by
    have hp := hParameter r
    have hsmall := hRparam r hrParam
    have hDle : D ≤ δ * (r : ℝ) := by
      have habs : D ≤ |D| := le_abs_self D
      have hFlog : |D| ≤ F * Lr + F := by
        have hDF : |D| ≤ F := by
          dsimp only [F]
          linarith
        have hmult : 0 ≤ F * Lr := mul_nonneg hF hLr
        linarith only [hDF, hmult]
      dsimp only [Lr] at hFlog
      linarith only [habs, hFlog, hsmall]
    dsimp only [δ] at hDle
    have hp' :
        (d - ε / 16) * (r : ℝ) - D ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            p (dyadicRadius r) : ℝ) := by
      simpa only [p] using hp
    linarith only [hp', hEtaCostBound, hDle]
  have hEtaRate :
      eta + θ ≤ max d s + 1 := by
    have hEtaD : eta ≤ d := by
      have hqrest : 0 ≤ (r : ℝ) - (H : ℝ) :=
        sub_nonneg.mpr hHrReal
      have hmul1 := mul_le_mul_of_nonneg_right
        (show (sq : ℝ) ≤ d by
          linarith only [hsqlo, hs.2, hε]) hqrest
      have hmul2 := mul_le_mul_of_nonneg_right
        (show (dq : ℝ) ≤ d by
          linarith only [hdqlo, hε]) hHreal.le
      have hprod : eta * (r : ℝ) ≤ d * (r : ℝ) := by
        nlinarith only [hEtaMul, hmul1, hmul2]
      exact (mul_le_mul_iff_of_pos_right hrReal).mp hprod
    have hmax : d ≤ max d s := le_max_left d s
    linarith only [hEtaD, hθsmall, hmax]
  have hLocalSeparation :
      ∀ u v : ℝ, u * x + v = a * x + b →
        dyadicRadius r ≤
          dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) <
          dyadicRadius H →
        (eta - θ) * (r : ℝ) +
          δ * ((r : ℝ) +
            Real.logb 2
              (dist (lineParameters u v) (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 ∅
            (lineParameters u v) r σ : ℝ) := by
    intro u v hinc hdistLow hdistHigh
    simpa only [eta, σ, x, H, δ, θ] using
      hSeparation j hjStart r hrSep hHrl hrCut
        u v hinc hdistLow hdistHigh
  have hEnumeration :
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        p P H r : ℝ) +
      (ε / 8) * (r : ℝ) +
      Cloc * Lr + Cloc := by
    simpa only [eta, σ, x, p, P, H, Lr] using
      hLocal eta hEta hEtaRate H r hHr hrLoc hLocalSeparation
  have hCondition :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H r : ℝ) ≤
      (ε / 8) * (r : ℝ) := by
    simpa only [p, P, x, H] using
      hMidpoint j hjMid r hHr
  have hJointRaw :
      eta * (r : ℝ) + (q : ℝ) +
        ((r : ℝ) - (H : ℝ)) -
        Cjoint * (Lr + LH) - Cjoint ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) := by
    simpa only [p, x, q, H, Lr, LH, σ] using
      hJoint eta hEta j hjStart r hHr hrCut hParamCost
  have hGapUpper :
      (s * ((r : ℝ) - (H : ℝ)) + d * (H : ℝ)) ≤
      eta * (r : ℝ) + (ε / 4) * (r : ℝ) := by
    have hgap :=
      (randomRegionRate_gap s d ε sq dq H r hHpos hHr
        ⟨hsqlo, hsqhi⟩ ⟨hdqlo, hdqhi⟩).2
    have hmult := mul_lt_mul_of_pos_right hgap hrReal
    have hdiv :
        ((s * ((r : ℝ) - (H : ℝ)) +
          d * (H : ℝ)) / (r : ℝ)) * (r : ℝ) =
        s * ((r : ℝ) - (H : ℝ)) + d * (H : ℝ) := by
      field_simp
    nlinarith only [hmult, hdiv]
  have hcut :
      s * (H : ℝ) - 1 < (q : ℝ) := by
    simpa only [H, q] using randomRegion_cut_lower s h j
  let E1 : ℝ := Cloc * Lr + Cloc
  let E2 : ℝ := 2 * Cjoint * Lr + Cjoint + 1
  have hJointWeighted :
      (1 + s) * (r : ℝ) -
        (1 - d) * (H : ℝ) -
        (ε / 4) * (r : ℝ) - E2 ≤
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) := by
    have hscaled :=
      mul_le_mul_of_nonneg_left hLbound hCjoint
    have heq :
        (s * ((r : ℝ) - (H : ℝ)) + d * (H : ℝ)) +
          s * (H : ℝ) + ((r : ℝ) - (H : ℝ)) =
        (1 + s) * (r : ℝ) - (1 - d) * (H : ℝ) := by ring
    dsimp only [E2]
    linarith only [hJointRaw, hGapUpper, hcut, hscaled, heq]
  have hError :
      E1 + E2 ≤ (ε / 2) * (r : ℝ) := by
    have hErrAt := hRerror r hrError
    have hEcoeff : Cloc + 2 * Cjoint ≤ E := by
      dsimp only [E]
      linarith only [hCloc, hCjoint]
    have hEconst : Cloc + Cjoint + 1 ≤ E := by
      dsimp only [E]
      linarith only [hCloc, hCjoint]
    have hscale := mul_le_mul_of_nonneg_right hEcoeff hLr
    dsimp only [E1, E2, Lr] at *
    linarith only [hErrAt, hscale, hEconst]
  have hEnumerationGrouped :
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius r) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H r : ℝ) +
      (ε / 8) * (r : ℝ) + E1 := by
    dsimp only [E1]
    linarith only [hEnumeration]
  have hPoint :=
    randomRegion_three_information_bounds
      d s ε hd.2 H r hHr
      (precisionComplexityNat (euclideanPresentation 2) ∅
        P (dyadicRadius r) : ℝ)
      (advisedPrecisionComplexityNat 3 ∅
        (lineTriplePoint a b x) r σ : ℝ)
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅ p P H r : ℝ)
      E1 E2
      hEnumerationGrouped
      hCondition hJointWeighted hError
  have hγscaled :
      (d + s - γ) * (r : ℝ) ≤
        (d + s - ε) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right
      (by linarith only [hεγ]) hRr
  dsimp only [P, x] at hPoint
  exact hγscaled.trans hPoint

end Kolmogorov.PointToSet
