/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTarget
import EffectiveDimension.Distance.FiedlerStullHausdorffWitness

/-!
# Lemma 28 of Fiedler–Stull (2309.11701) with the pin conditions of Section 4

Section 4 of the paper assumes for the whole section that the points `x, y` satisfy

* (C1) `d_x, d_y > 1`;
* (C2) `K_r^{x,A}(e) = r - O(log r)` for all `r`;
* (C3) `K_r^{x,A,B}(y) ≥ K_r^A(y) - O(log r)` for large `r`;
* (C4) `K_r^A(e | y) = r - o(r)`,

where `e` is the unit direction of the pair, `d_x = dim^A(x)`, `d_y = dim^A(y)` and
`D_x = Dim^A(x)`, `D_y = Dim^A(y)`; Lemma 28 then uses `d = min {d_x, d_y}` and
`D = max {D_x, D_y}`. The statement `FS2309Lemma28SaturatedPinned` is Lemma 28 in this setting, in the
case of strict saturation `ρ - ε ≥ 1`. The pair is refuted once the marker targets of the
construction form a compact family with a Frostman measure of exponent above one and
almost-everywhere retention of the base oracle: the pins outside a set of dimension at most `1.41`
then satisfy (C1)–(C4) with a marker target as `y`.
-/

namespace Kolmogorov.PointToSet

open Set Kolmogorov Filter MeasureTheory
open scoped ENNReal NNReal
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- Fiedler–Stull (2309.11701), Lemma 28 as printed in its section context, in the case of strict
saturation `ρ - ε ≥ 1`. The oracles `A, B` and the points `x ≠ y` satisfy (C1)–(C4) of Section 4
(`PinnedConditionC1` for both points, `PinnedConditionC2`, retention against the joined oracle
`(A, x, B)` and `PinnedConditionC5`; the radial direction is that of the library, `(y - x)/|y - x|`).
The parameters are `d = min {d_x, d_y}` and `D = max {D_x, D_y}`, the actual dimensions. On every
sufficiently late selected teal interval `[a, b]` the ratio of the mixed conditional complexity
`K_{⌈b⌉,⌈a⌉}^A(y | y)` to `b - a` is at least `min 1 (ρ - ε)`. -/
def FS2309Lemma28SaturatedPinned : Prop :=
  ∀ (A B : Set ℕ) (x y : PlanePoint), x ≠ y →
    PinnedConditionC1 A x → PinnedConditionC1 A y →
    PinnedConditionC2 A x y →
    PinnedRetains A (oracleJoin (oracleJoin A (pointOracle x)) B) y →
    PinnedConditionC5 A (pinnedRadialDirection x y) y →
    ∀ d D : ℝ,
      d = min (staticPointDimensions (euclideanPresentation 2) A x).1.toReal
        (staticPointDimensions (euclideanPresentation 2) A y).1.toReal →
      D = max (staticPointDimensions (euclideanPresentation 2) A x).2.toReal
        (staticPointDimensions (euclideanPresentation 2) A y).2.toReal →
      let f := rinterpolate (pinnedDistancePrecisionProfile A y)
      let ρ := d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)
      ∀ ε : ℝ, 0 < ε → 1 ≤ ρ - ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
        FS2309SelectedTeal f d D a b →
        min 1 (ρ - ε) ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
            A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) / (b - a)

/-- A compact family of marker targets for the empty oracle carrying a Frostman measure of
exponent `s` with `1 < s ≤ 2` such that, for every extra oracle, almost every point of the measure
retains the empty base oracle. Fiedler–Stull (2309.11701), Lemma 28 and Lemma 39. -/
def MarkerStageFrostmanFamily : Prop :=
  ∃ (Y : Set PlanePoint) (s : ℝ≥0) (m : FrostmanMeasureWitness Y s),
    IsCompact Y ∧ 1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 ∧ (∀ y ∈ Y, MarkerStageTarget ∅ y) ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂m.measure, OracleRetention ∅ J y

/-- A compact family of marker targets for the empty oracle carrying a Frostman measure of
exponent `s` with `1 < s ≤ 2` that is absolutely continuous with respect to a finite measure
whose rational open-ball masses are lower semicomputable without oracle (a computable tree
measure of all candidate stages dominating the measure of the good stages). -/
def MarkerStageComputableFamily : Prop :=
  ∃ (Y : Set PlanePoint) (s : ℝ≥0) (m : FrostmanMeasureWitness Y s) (ν₀ : Measure PlanePoint),
    IsFiniteMeasure ν₀ ∧ IsCompact Y ∧ 1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 ∧
      (∀ y ∈ Y, MarkerStageTarget ∅ y) ∧ m.measure ≪ ν₀ ∧
      PinnedBallMeasureLowerSemicomputableIn ∅ ν₀

/-- Domination by a measure with lower semicomputable ball masses gives almost-everywhere
retention of the empty oracle against every extra oracle. -/
theorem MarkerStageComputableFamily.toFamily (h : MarkerStageComputableFamily) :
    MarkerStageFrostmanFamily := by
  obtain ⟨Y, s, m, ν₀, hfin, hY, hs1, hs2, hmark, hac, hcomp⟩ := h
  have := hfin
  exact ⟨Y, s, m, hY, hs1, hs2, hmark, fun J =>
    hac.ae_le (pinnedRetains_ae_of_ballMassLowerSemicomputable ν₀ ∅ J hcomp)⟩

/-- The lower and upper dimensions of a planar point are at most two. -/
private theorem planar_dimensions_le_two (A : Set ℕ) (x : PlanePoint) :
    (staticPointDimensions (euclideanPresentation 2) A x).1 ≤ 2 ∧
      (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ 2 := by
  have hu : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ (2 : ℝ≥0∞) :=
    euclidean_upper_relative_dimension_le_ambient 2 A x
  exact ⟨(euclidean_lower_relative_dimension_le_upper 2 A x).trans hu, hu⟩

/-- A marker-stage family gives a pair `(x, y)` with `y` a marker target, `dim^∅(x) > 1.41`, and
(C1)–(C4) of Section 4 for the empty oracles. Fiedler–Stull (2309.11701), Lemma 39 route. -/
theorem MarkerStageFrostmanFamily.exists_pair (h : MarkerStageFrostmanFamily) :
    ∃ x y : PlanePoint, x ≠ y ∧ MarkerStageTarget ∅ y ∧
      ENNReal.ofReal (141 / 100) <
        (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1 ∧
      PinnedConditionC2 ∅ x y ∧
      PinnedRetains ∅ (oracleJoin (oracleJoin ∅ (pointOracle x)) ∅) y ∧
      PinnedConditionC5 ∅ (pinnedRadialDirection x y) y := by
  obtain ⟨Y, s, m, hY, hs1, hs2, hmark, hret⟩ := h
  obtain ⟨G, hG, hw⟩ := fiedlerStull2309_lemma39_of_retainingFrostman hY hs1 hs2
    (by norm_num : (1 : ℝ) < 141 / 100) m ∅ hret
  have hGne : ∃ x : PlanePoint, x ∉ G := by
    by_contra hcon
    push Not at hcon
    have hu : G = Set.univ := Set.eq_univ_of_forall hcon
    have h2 : dimH (Set.univ : Set PlanePoint) = 2 := by
      rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
    rw [hu, h2] at hG
    have : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (141 / 100) := hG
    have h3 : ENNReal.ofReal (141 / 100) < 2 := by
      have := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2
        (by norm_num : (141 / 100 : ℝ) < 2)
      simpa using this
    exact absurd (this.trans_lt h3) (lt_irrefl _)
  obtain ⟨x, hx⟩ := hGne
  obtain ⟨y, hyY, hxy, hxD, -, hC2, hret', hC5⟩ := hw x hx ∅
  exact ⟨x, y, hxy, hmark y hyY, hxD, hC2, hret', hC5⟩

/-- Fiedler–Stull (2309.11701), Lemma 28 with the pin conditions of Section 4 fails at strict
saturation, provided the marker targets form a compact family with a Frostman measure of
exponent above one and almost-everywhere retention. -/
theorem not_FS2309Lemma28SaturatedPinned_of_family (h : MarkerStageFrostmanFamily) :
    ¬ FS2309Lemma28SaturatedPinned := by
  intro hL
  obtain ⟨x, y, hxy, hmark, hxD, hC2, hret, hC5⟩ := h.exists_pair
  have hone : (1 : ℝ≥0∞) < ENNReal.ofReal (141 / 100) := by
    have := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 141 / 100)).2
      (by norm_num : (1 : ℝ) < 141 / 100)
    simpa using this
  have hyD := hmark.lowerDimension
  have hC1x : PinnedConditionC1 ∅ x := hone.trans hxD
  have hC1y : PinnedConditionC1 ∅ y := hone.trans_le hyD
  obtain ⟨hxl2, hxu2⟩ := planar_dimensions_le_two (∅ : Set ℕ) x
  obtain ⟨hyl2, hyu2⟩ := planar_dimensions_le_two (∅ : Set ℕ) y
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hxl : (141 / 100 : ℝ) ≤
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top h2top hxl2)).1 hxD.le
  have hyl : (141 / 100 : ℝ) ≤
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).1.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top h2top hyl2)).1 hyD
  have hxl' : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1.toReal ≤ 2 := by
    have := ENNReal.toReal_mono h2top hxl2
    simpa using this
  have hyl' : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).1.toReal ≤ 2 := by
    have := ENNReal.toReal_mono h2top hyl2
    simpa using this
  have hxu' : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).2.toReal ≤ 2 := by
    have := ENNReal.toReal_mono h2top hxu2
    simpa using this
  have hyu' : (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).2.toReal = 2 := by
    rw [hmark.upperDimension]
    simp
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1.toReal
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).1.toReal := ⟨_, rfl⟩
  have hD : (2 : ℝ) = max
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).2.toReal
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).2.toReal := by
    rw [hyu']
    exact (max_eq_right hxu').symm
  have hd1 : 141 / 100 ≤ d := by rw [hd]; exact le_min hxl hyl
  have hd2 : d ≤ 2 := by rw [hd]; exact (min_le_left _ _).trans hxl'
  have h' := hL ∅ ∅ x y hxy hC1x hC1y hC2 hret hC5 d 2 hd hD
  have hρ : 1 < d * (2 * 2 - d - 1) / (2 ^ 2 + 2 - 2 * d - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hd2)]
  obtain ⟨R, hR⟩ := h' ((d * (2 * 2 - d - 1) / (2 ^ 2 + 2 - 2 * d - 1) - 1) / 2) (by linarith)
    (by linarith)
  obtain ⟨a, b, hRb, hsel, hlt⟩ := hmark.selected_violation hd1 hd2 R
  have hratio := hR a b hRb hsel
  have hmin : min 1 (d * (2 * 2 - d - 1) / (2 ^ 2 + 2 - 2 * d - 1) -
      (d * (2 * 2 - d - 1) / (2 ^ 2 + 2 - 2 * d - 1) - 1) / 2) = 1 :=
    min_eq_left (by linarith)
  rw [hmin, Nat.ceil_natCast] at hratio
  have hpos : (0 : ℝ) < (b : ℝ) - a :=
    lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have := (le_div_iff₀ hpos).mp hratio
  linarith

/-- Fiedler–Stull (2309.11701), Lemma 28 with the pin conditions of Section 4 fails at strict
saturation, provided the marker targets carry a Frostman measure of exponent above one dominated
by a measure with lower semicomputable ball masses. -/
theorem not_FS2309Lemma28SaturatedPinned_of_computableFamily
    (h : MarkerStageComputableFamily) : ¬ FS2309Lemma28SaturatedPinned :=
  not_FS2309Lemma28SaturatedPinned_of_family h.toFamily

end

end Kolmogorov.PointToSet
