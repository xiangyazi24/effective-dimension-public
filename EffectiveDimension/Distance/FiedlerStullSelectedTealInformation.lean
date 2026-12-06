/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullDistanceLemmas
import EffectiveDimension.Distance.FiedlerStullSelectedTealIntervals
import EffectiveDimension.Distance.FiedlerStullTheorem32Algebra

/-!
# Mixed information on selected teal intervals

Fiedler–Stull, arXiv:2309.11701v1, Lemmas 25–26 and 28, Observation 29.

The selected interval is defined by the actual greatest crossings.
Their geometry supplies the interval length and the lower endpoint ratio.
The two-scale information estimates compare the profile increment with
mixed conditional complexity at the ceiling precisions, uniformly in
the endpoints for a fixed oracle and point.

The lower rate is capped at one, with the tolerance outside the minimum.
At saturation the rate tends to one, rather than being asserted equal
to one at each finite precision.

The selected-interval predicate and the geometry of Lemmas 25–26
are imported from FiedlerStullSelectedTealIntervals, which owns the
canonical greatest-crossing construction.
-/

namespace Kolmogorov.PointToSet

open Set Filter
open scoped ENNReal Computability Topology
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- On intervals of length at least half their right endpoint, the
two-scale information error and both ceiling errors are sublinear in
the interval length. Fiedler–Stull (2309.11701), Lemma 28. -/
private theorem mixedPrecision_profile_error (A : Set ℕ) (y : PlanePoint) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
      0 ≤ a → a ≤ b / 2 →
      f b - f a - δ * (b - a) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) ∧
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) ≤ f b - f a + δ * (b - a) := by
  intro f δ hδ
  let F := pinnedDistancePrecisionProfile A y
  have hF : Monotone F := pinnedDistancePrecisionProfile_monotone A y
  obtain ⟨L, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨U, hU, hUpper⟩ :=
    precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨G, hG, hGrowth⟩ := stullPrecisionGrowth_le A y
  let C : ℝ := G + 2 + U + |L|
  obtain ⟨N, hN⟩ :=
    eventually_logarithmic_precision_bound C (δ / 4) (by positivity)
  refine ⟨max 1 (N : ℝ), ?_⟩
  intro a b hb ha hhalf
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb0 : 0 ≤ b := by linarith only [hb1]
  have hab : a ≤ b := by linarith only [hhalf, hb0]
  let t : ℕ := ⌈a⌉₊
  let r : ℕ := ⌈b⌉₊
  have htr : t ≤ r := Nat.ceil_mono hab
  have hrb : b ≤ (r : ℝ) := Nat.le_ceil b
  have hr' : (r : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0
  have hNr : N ≤ r := by
    have hh : (N : ℝ) ≤ (r : ℝ) :=
      ((le_max_right (1 : ℝ) (N : ℝ)).trans hb).trans hrb
    exact_mod_cast hh
  let l : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hl1 : 0 ≤ l + 1 := by linarith only [hl]
  have haRound := fiedlerStull_ceil_profile_error F hF G hG hGrowth ha htr
  have hbRound := fiedlerStull_ceil_profile_error F hF G hG hGrowth hb0
    (show ⌈b⌉₊ ≤ r from le_rfl)
  change F t - f a ≤ (G + 2) * (l + 1) at haRound
  change F r - f b ≤ (G + 2) * (l + 1) at hbRound
  have haMono : f a ≤ F t := rinterpolate_le_ceil hF ha
  have hbMono : f b ≤ F r := rinterpolate_le_ceil hF hb0
  let K : ℝ :=
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A y y r t : ℝ)
  have hLowerChain := hL y r t
  change F r ≤ F t + K + L at hLowerChain
  have hUpperChain := hUpper r t htr
  change F t + K ≤ F r + U * l + U at hUpperChain
  have hLog := hN r hNr
  change C * l + C ≤ (δ / 4) * (r : ℝ) at hLog
  have hsize : (r : ℝ) ≤ 4 * (b - a) := by
    linarith only [hr', hb1, hhalf]
  have hscale := mul_le_mul_of_nonneg_left hsize (show 0 ≤ δ / 4 by positivity)
  have hbudget : C * (l + 1) ≤ δ * (b - a) := by
    rw [mul_add, mul_one]
    linarith only [hLog, hscale]
  have hsplit : C * (l + 1) =
      (G + 2) * (l + 1) + U * (l + 1) + |L| * (l + 1) := by
    dsimp only [C]
    ring
  have hLbound : L ≤ |L| * (l + 1) := by
    linarith only [le_abs_self L, mul_nonneg (abs_nonneg L) hl]
  have hUpos : 0 ≤ U * (l + 1) := mul_nonneg hU hl1
  have hAbspos : 0 ≤ |L| * (l + 1) := mul_nonneg (abs_nonneg L) hl1
  have hLowError : (G + 2) * (l + 1) + L ≤ δ * (b - a) := by
    linarith only [hbudget, hsplit, hLbound, hUpos]
  have hUpError : (G + 2) * (l + 1) + U * l + U ≤ δ * (b - a) := by
    linarith only [hbudget, hsplit, hAbspos]
  change f b - f a - δ * (b - a) ≤ K ∧ K ≤ f b - f a + δ * (b - a)
  exact ⟨by linarith only [hLowerChain, hbMono, haRound, hLowError],
    by linarith only [hUpperChain, haMono, hbRound, hUpError]⟩

/-- The left endpoint of the selected interval is one of the two actual
greatest crossings, so its profile gain is the corresponding gain.
Fiedler–Stull (2309.11701), Section 4.3, (10)–(11). -/
private theorem selectedTeal_profile_increment {f : ℝ → ℝ} {d D a b : ℝ}
    (h : FS2309SelectedTeal f d D a b) :
    f b - f a = (d * b - (d + 1 - D) * a) / D ∨
      f b - f a = b - a := by
  obtain ⟨t, t', ht, ht', ha⟩ := h.2.2.2
  rcases le_total t' t with hle | hle
  · left
    rw [ha, max_eq_left hle]
    have heq : f b = f t + (d * b - (d + 1 - D) * t) / D := ht.1.2.2
    linarith only [heq]
  · right
    rw [ha, max_eq_right hle]
    have heq : f b = f t' + (b - t') := ht'.1.2.2
    linarith only [heq]

/-- Fiedler–Stull (2309.11701v1), Lemma 28, with the saturated rate
corrected to the minimum of one and the algebraic growth rate minus
the tolerance. For all sufficiently large right endpoints, uniformly
over the selected teal intervals, the mixed conditional cost at the
rounded precisions is at least this rate times the real interval length.
The finite equality at saturation is not asserted. -/
theorem fs2309_lemma28_eventual (A : Set ℕ) (y : PlanePoint)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (hlo : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hhi : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    let ρ := d*(2*D-d-1)/(D^2+D-D*d-1)
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
      FS2309SelectedTeal f d D a b →
      min 1 ρ - ε ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ)/(b-a) := by
  intro f ρ ε hε
  let c := fiedlerStullC d D
  have hc : 0 < c := fiedlerStullC_pos hd hdD
  have hc1 : c < 1 := fiedlerStullC_lt_one hd hdD
  have hDpos : 0 < D := by linarith only [hd, hdD]
  let g : ℝ → ℝ := fun κ => min 1 (fiedlerStullGrowth d D (c - κ))
  have hden : D * (1 - (c - 0)) ≠ 0 := by
    apply mul_ne_zero hDpos.ne'
    linarith only [hc1]
  have hGcont : ContinuousAt
      (fun κ : ℝ => fiedlerStullGrowth d D (c - κ)) 0 := by
    unfold fiedlerStullGrowth
    exact ContinuousAt.div
      (f := fun κ : ℝ => d - (d + 1 - D) * (c - κ))
      (g := fun κ : ℝ => D * (1 - (c - κ))) (by fun_prop) (by fun_prop) hden
  have hg : ContinuousAt g 0 := continuousAt_const.min hGcont
  have hg0 : g 0 = min 1 ρ := by
    simp only [g, c, ρ, sub_zero, fiedlerStullGrowth_C hd hdD]
  have hlt : g 0 - ε / 2 < g 0 := by linarith only [hε]
  have hpre : g ⁻¹' Ioi (g 0 - ε / 2) ∈ 𝓝 (0 : ℝ) :=
    hg (Ioi_mem_nhds hlt)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let κ := min (η / 2) (c / 2)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκc : κ ≤ c / 2 := min_le_right _ _
  have hκball : κ ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hκ]
    have hh : κ ≤ η / 2 := min_le_left _ _
    linarith only [hh, hη]
  have hrate : min 1 ρ - ε / 2 ≤ g κ := by
    have hh : g 0 - ε / 2 < g κ := hball hκball
    rw [hg0] at hh
    exact hh.le
  have ht0 : 0 ≤ c - κ := by linarith only [hκc, hc]
  have ht1 : c - κ < 1 := by linarith only [hκ, hc1]
  obtain ⟨Rgeom, hGeom⟩ := fs2309_lemma26 A y hd hdD hD hlo hhi κ hκ
  obtain ⟨Rinfo, hInfo⟩ := mixedPrecision_profile_error A y (ε / 2) (by positivity)
  refine ⟨max Rgeom Rinfo, ?_⟩
  intro a b hb hSel
  have ha : 0 ≤ a := hSel.1
  have hab : a < b := hSel.2.1
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hhalf := (fs2309_lemma25
    (continuous_rinterpolate (pinnedDistancePrecisionProfile A y))
    hd hdD hD hSel).1
  have hta : (c - κ) * b ≤ a :=
    (hGeom a b ((le_max_left _ _).trans hb) hSel).1
  have hraw : g κ * (b - a) ≤ f b - f a := by
    change min 1 (fiedlerStullGrowth d D (c - κ)) * (b - a) ≤ f b - f a
    rcases selectedTeal_profile_increment hSel with hcross | hcross
    · rw [hcross]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hlen.le).trans
        (fiedlerStull_lemma28_algebra hd hdD ht0 ht1 hta hab.le)
    · rw [hcross]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right
          (min_le_left (1 : ℝ) (fiedlerStullGrowth d D (c - κ))) hlen.le
  have hinfo := (hInfo a b ((le_max_right _ _).trans hb) ha hhalf).1
  have hrateLen := mul_le_mul_of_nonneg_right hrate hlen.le
  apply (le_div_iff₀ hlen).mpr
  linarith only [hrateLen, hraw, hinfo]

/-- Fiedler–Stull (2309.11701v1), Observation 29, in its corrected
eventual form: at the saturation threshold, the mixed conditional
information divided by the real interval length tends uniformly to
one on selected teal intervals for fixed point, oracle and parameters.
Exact equality at an individual finite interval is not claimed. -/
theorem fs2309_observation29_eventual (A : Set ℕ) (y : PlanePoint)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (hlo : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hhi : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D)
    (hsat : D ≤ ((3+Real.sqrt 5)*d-1-Real.sqrt 5)/2) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
      FS2309SelectedTeal f d D a b →
      |(conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
         A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ)/(b-a)-1| ≤ ε := by
  intro f ε hε
  obtain ⟨Rlow, hLow⟩ := fs2309_lemma28_eventual A y hd hdD hD hlo hhi ε hε
  obtain ⟨Rup, hUp⟩ := mixedPrecision_profile_error A y ε hε
  refine ⟨max Rlow Rup, ?_⟩
  intro a b hb hSel
  have ha : 0 ≤ a := hSel.1
  have hab : a < b := hSel.2.1
  have hlen : 0 < b - a := sub_pos.mpr hab
  obtain ⟨hhalf, hteal, -⟩ := fs2309_lemma25
    (continuous_rinterpolate (pinnedDistancePrecisionProfile A y))
    hd hdD hD hSel
  have hρ := fiedlerStull_observation29 hd hdD hsat
  have hlow := hLow a b ((le_max_left _ _).trans hb) hSel
  change min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)) - ε ≤
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) / (b - a) at hlow
  rw [min_eq_left hρ] at hlow
  have hendpoint := hteal (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  change f b - b ≤ f a - a at hendpoint
  have hinfo := (hUp a b ((le_max_right _ _).trans hb) ha hhalf).2
  have hratio :
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) / (b - a) ≤ 1 + ε := by
    apply (div_le_iff₀ hlen).mpr
    linarith only [hinfo, hendpoint]
  exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hratio]⟩

end

end Kolmogorov.PointToSet
