/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408TealChords

/-!
# Fiedler–Stull (2408.00889), Lemma 30: paid-advice reconstruction component on integer teal intervals

Fix an oracle `A`, distinct plane points `x, y`, and real parameters `0 < σ ≤ 1`
and `D` with `σ < dim^A(x)` and `Dim^A(x) ≤ D`. Assume the paper's
(C2), (C3) and (C4), respectively `FiedlerStull2408C2 A σ x y`,
`PinnedConditionC4 A x y` and `FiedlerStull2408C4 A σ x y`: for the fixed
direction `e = (y - x)/|y - x|`, the lower bound on `K^{A,x}_r(e)`, retention
of `K^A_r(y)` after joining the pin, and the mixed-precision lower bound on
`K^A_{t,r}(e | y)` for `t ≤ r`, with their stated logarithmic errors.

Write `F(s) = K^A_s(y)` at natural precisions,
`α = min(D, 1 + σ)`, `κ = σ(α - σ)/α`,
`S = σ(1 + σ - α)`, and `W = α + σ + σ² - σα`.
Fix a natural ratio bound `C₀` and a real margin `μ > 0`.
The interval hypotheses are `a, b : ℕ`, `1 ≤ a < b`, `2a ≤ b + 1`,
`b ≤ C₀ a`, and `S(b - a) + μ b ≤ W a`, together with the integer
suffix inequalities:

* `F b ≤ F s + σ (b - s)` for every integer `s` with `a ≤ s ≤ b`;
* `F b - σ (b - s) + κ (b - 2s) ≤ F s` for every integer `s`
  with `a ≤ s` and `2s ≤ b + 1`.

The second inequality is the enhanced suffix lower bound motivated by the
last-crossing equality (17) in §4.1. It is assumed here exactly at integer
precisions, not deduced from that equality. The paper uses a derived suffix
estimate with a small linear error (see (19) and the proof of Lemma 30).
The natural-scale hypotheses are assumed directly, including the rounded
midpoint `⌈b/2⌉`; they do not assert selection by the paper's real partition
or establish the exact integer estimate from the paper's error-bearing one.

The fixed positive margin is the slack form of Theorem 11's ratio condition.
For the separate partition application of Lemma 27, one also needs the
lower and upper profile strips for `y`, not just the dimension bounds on `x`.
In the paper `D = max(Dim^A(x), Dim^A(y))` and the lower dimension bound
on `y` is strict; the repository's selected-integer application needs only
`σ ≤ dim^A(y)` and `Dim^A(y) ≤ D` to obtain those strips.
In `FiedlerStull2408Theorem31Algebra`, `fs2408_lemma27_algebra` is a real
algebraic implication: the strips at `a` and `b`, together with the enhanced
suffix inequality at `a`, give `a ≥ (c - ξ)b` for sufficiently large `b`,
where `c = κ/(D - σ + 2κ)` and `ξ > 0` is arbitrary. The separate theorem
`fiedlerStull2408_lemma27_selected` in `FiedlerStull2408SelectedTeal`
applies that implication to selected integer teal steps using the dimension
bounds on `y`. Neither theorem is invoked in the reconstruction below.
The strict algebraic gap `cmin = S/(W + S) < c` (`fs2408Cmin_lt_C`)
permits choosing `ξ > 0` with `2ξ ≤ c - cmin`. Then `a ≥ (c - ξ)b`
implies the margin with `μ = (W + S)ξ > 0` by `fs2408_margin`.
Since `c - ξ > 0`, it also allows a fixed natural ratio bound `C₀`
with `1/(c - ξ) ≤ C₀`. Here the margin and bounded ratio are premises;
the additional dimension assumptions on `y` concern only this separate
partition application and are not premises of the reconstruction theorem.

For each real `δ > 0`, the export `fiedlerStull2408Lemma30` gives a common
threshold `R` before the interval endpoints are chosen. For every admissible
interval with `R ≤ b`, there exist a finite advice word `ω` and a natural
description bound `M` such that, writing `B = A ⊕ pointOracle x`,

* `stullThreePrecisionComplexity B y (dist x y) b b a ω ≤ M`;
* `M + K^B(ω) ≤ δ b`.

The first complexity is conditioned on the finite advice `ω` as well as
the distance at precision `b` and the target at precision `a`; the second
inequality pays for the advice separately. This is the integer-interval,
paid-advice reconstruction form of (25), not an unadvised three-precision
term with an extra advice charge.

Deep competitors (`|y - z| < 2^{-⌈b/2⌉}`) use (C4) through signed-chord
coding; shallow ones use `fiedlerStull2408CapLong` (Theorem 11 and Lemma 29).
The reconstruction uses slope-σ Lemma 20 with the cap advice of Lemma 9,
via `pinnedDistance_separation_reconstruction`. Neither the correspondence
with real selected teal intervals nor the concluding mixed-distance
inequality of Lemma 30 is asserted in this module.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- Fiedler–Stull (2408.00889), Lemmas 9 and 20: cap-advice reconstruction
from slope-`τ` separation at the admissible rational cap heights, for a baseline
`P ≤ K_b(y)`. For fixed positive rational `ε`, the combined reconstruction and
advice cost is at most `K_b(y) - P + 7 ε b / τ + C (log₂(b+2)+1) / τ`,
uniformly at the stated scales and slopes. -/
theorem pinnedDistance_separation_reconstruction (A : Set ℕ) (x y : PlanePoint) :
    ∀ ε : ℚ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (τ : ℝ) (a b : ℕ) (P : ℝ),
      0 < τ → τ ≤ 1 → a < b → N ≤ b →
      P ≤ pinnedDistancePrecisionProfile A y b →
      (∀ η : ℚ, 0 ≤ η →
        (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P) →
        StullCircleSeparationSlope A x y b a τ ε η
          (advisedCapAdvice 2 (by decide) A y (η : ℝ) b)) →
      ∃ (σ : BitString) (M : ℕ),
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) b b a σ ≤
          (M : ENat) ∧
        (M : ℝ) + (oracleComplexity (oracleJoin A (pointOracle x)) σ : ℝ) ≤
          pinnedDistancePrecisionProfile A y b - P + 7 * (ε : ℝ) * (b : ℝ) / τ +
            (C * Real.logb 2 ((b : ℝ) + 2) + C) / τ := by
  intro ε hε
  let F := pinnedDistancePrecisionProfile A y
  let B := oracleJoin A (pointOracle x)
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨CC, hCC, hC⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨CL, hCL, hL⟩ := stull_pinnedLemma12_slope A x
  obtain ⟨CS, hS⟩ := oracleComplexity_le_length_add_log B
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨CP₀, hP⟩ := interval_cap_parameter ε hε
  let Czero := oracleComplexity ∅ (stullParameterWord ε (0 : ℚ))
  let CP := max CP₀ Czero
  obtain ⟨NL, hNL⟩ := hL ε hε
  have hF₀ : 0 ≤ F 0 := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  obtain ⟨NG, hNG⟩ := pinnedLemma31LogAbsorption_proved (CG + CC) (CG + F 0 + CC + 1) 1
    (by positivity) (by positivity) one_pos
  obtain ⟨NC, hNC⟩ := pinnedLemma31LogAbsorption_proved CC CC ((ε : ℝ) / 2)
    hCC hCC (by positivity)
  let Cfin : ℝ := CL + CC + 2 + (CP : ℝ) + 4 + |CS|
  refine ⟨Cfin, by positivity, max NL (max NG NC), ?_⟩
  intro τ a b P hτ hτ1 hab hN hPb hsepH
  have hNLb : NL ≤ b := le_trans (le_max_left _ _) hN
  have hNGb : NG ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNCb : NC ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hB : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hB
  let L := Real.logb 2 ((b : ℝ) + 2)
  have hL0 : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hGlog : (CG + CC) * L + (CG + F 0 + CC + 1) ≤ 1 * (b : ℝ) := hNG b hNGb
  have hClog : CC * L + CC ≤ (ε : ℝ) / 2 * (b : ℝ) := hNC b hNCb
  have hg := hG 0 b (Nat.zero_le b)
  change F b - F 0 ≤ 2 * ((b : ℝ) - ((0 : ℕ) : ℝ)) + CG * L + CG at hg
  push_cast at hg
  have hFb0 : 0 ≤ F b := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  have hFub : F b ≤ 3 * (b : ℝ) := by nlinarith only [hg, hGlog, hL0, hCC]
  have hparam : ∃ η : ℚ, 0 ≤ η ∧
      P - 4 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) ∧
      (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P) ∧
      oracleComplexity ∅ (stullParameterWord ε η) ≤ CP := by
    by_cases hlarge : 4 * (ε : ℝ) * (b : ℝ) ≤ P
    · obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hP P b hB hlarge (hPb.trans hFub)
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
      min ((η : ℝ) * (b : ℝ)) (F b)| ≤ CC * L + CC := hcap.2 b le_rfl
    nlinarith only [hf, hu, hClog, min_le_left ((η : ℝ) * (b : ℝ)) (F b)]
  have hsep : StullCircleSeparationSlope A x y b a τ ε η σ := hsepH η hη hηu
  have hword : (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) ≤ CP := by
    exact_mod_cast hηcost
  let budget := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (b : ℝ) / τ + (CL * L + CL) / τ
  have hbudget : 0 ≤ budget := by dsimp only [budget]; positivity
  have hfirst : stullThreePrecisionComplexity B y (dist x y) b b a σ ≤
      (⌊budget⌋₊ : ENat) := (hNL τ y η σ b a hτ hτ1 hη hNLb hab hcap' hsep).1
  have hMax : max 0 (F b - (η : ℝ) * (b : ℝ)) = F b - (η : ℝ) * (b : ℝ) := by
    apply max_eq_right
    rcases hηu with hzero | hmargin
    · subst η
      simpa using hFb0
    · linarith only [hPb, hmargin, hκb]
  have hlength : (σ.length : ℝ) ≤ F b - (η : ℝ) * (b : ℝ) + CC * L + CC := by
    have hl : (σ.length : ℝ) ≤ max 0 (F b - (η : ℝ) * (b : ℝ)) + CC * L + CC := hcap.1
    simpa only [hMax] using hl
  have hlength' : (σ.length : ℝ) + 1 ≤ 4 * ((b : ℝ) + 2) := by
    have hηb : 0 ≤ (η : ℝ) * (b : ℝ) := mul_nonneg hη' hbr.le
    nlinarith only [hlength, hFub, hGlog, hηb, hL0, hCG, hF₀]
  have hlengthlog : Real.logb 2 ((σ.length : ℝ) + 1) ≤ 2 + L := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (σ.length : ℝ) + 1 by positivity) hlength'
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
  change (⌊budget⌋₊ : ℝ) + (oracleComplexity B σ : ℝ) ≤
    F b - P + 7 * (ε : ℝ) * (b : ℝ) / τ + (Cfin * L + Cfin) / τ
  let Rr : ℝ := CC + 2 + (CP : ℝ) + 4 + |CS|
  have hCP0 : (0 : ℝ) ≤ CP := Nat.cast_nonneg _
  have hRr0 : 0 ≤ Rr := by dsimp only [Rr]; positivity
  have hRrL : 0 ≤ Rr * L + Rr := by positivity
  have hdiv1 : Rr * L + Rr ≤ (Rr * L + Rr) / τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hRrL hτ1)
  have h4 : 0 ≤ 4 * (ε : ℝ) * (b : ℝ) := by positivity
  have hdiv2 : 4 * (ε : ℝ) * (b : ℝ) ≤ 4 * (ε : ℝ) * (b : ℝ) / τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right h4 hτ1)
  have hsplit : 7 * (ε : ℝ) * (b : ℝ) / τ =
      3 * (ε : ℝ) * (b : ℝ) / τ + 4 * (ε : ℝ) * (b : ℝ) / τ := by ring
  have hsplit2 : (Cfin * L + Cfin) / τ = (CL * L + CL) / τ + (Rr * L + Rr) / τ := by
    rw [← add_div]; congr 1; dsimp only [Cfin, Rr]; ring
  have hextra : 0 ≤ ((CP : ℝ) + 4 + |CS|) * L := mul_nonneg (by positivity) hL0
  have hRrexp : Rr * L = (CC + 2) * L + ((CP : ℝ) + 4 + |CS|) * L := by dsimp only [Rr]; ring
  dsimp only [budget] at hfloor
  linarith only [hfloor, hword, hcharge, hlengthlog, hlength, hηl, hdiv1, hdiv2, hsplit,
    hsplit2, hextra, hRrexp, le_abs_self CS, hL0]

private theorem fs2408_shallow_gain {σ κ b t ε : ℝ} (hκ : 0 ≤ κ) (hσκ : 4 * ε ≤ σ - κ)
    (hσ2 : 4 * ε ≤ σ / 2) (hσ1 : σ ≤ 1) (hb : 0 ≤ b) (ht : 0 ≤ t) (h2t : 2 * t ≤ b + 1) :
    4 * ε * b - 1 / 2 ≤ σ * (b - t) - κ * (b - 2 * t) := by
  rcases le_total (σ - 2 * κ) 0 with h | h
  · nlinarith
  · nlinarith

-- The cap case split is independent of the geometric source of the gain.
private theorem teal_separation_of_row {P f H u g E K : ℝ}
    (hE : 0 ≤ E) (hf : 0 ≤ f) (hcap : H = 0 ∨ H + 3 * E ≤ P)
    (hprofile : P ≤ f + g)
    (hrow : min f H + g - E / 2 ≤ K)
    (hgain : min E (u - E) ≤ g - E / 2) :
    H + min E (u - E) ≤ K := by
  rcases le_total f H with h | h
  · rw [min_eq_left h] at hrow
    rcases hcap with hz | hm
    · linarith only [hz, hf, hrow, hgain]
    · linarith only [hm, hprofile, hrow, hE, min_le_left E (u - E)]
  · rw [min_eq_right h] at hrow
    linarith only [hrow, hgain]

-- Deep chords use the ceiling of the real depth and the local signed-chord
-- estimate. The threshold is uniform over intervals, competitors and caps.
private theorem teal_deep_competitor_separation (A : Set ℕ) (x y : PlanePoint)
    (hxy : x ≠ y) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hC4 : FiedlerStull2408C4 A σ x y) (ε : ℚ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ a b : ℕ, 2 * a ≤ b + 1 → R ≤ b →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y s + σ * ((b : ℝ) - s)) →
      ∀ η : ℚ, 0 ≤ η →
        (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤
          pinnedDistancePrecisionProfile A y b) →
        ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius ((b + 1) / 2) →
          dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
          (η : ℝ) * (b : ℝ) + min ((ε : ℝ) * (b : ℝ))
            (σ * ((b : ℝ) + Real.logb 2 (dist w y)) - (ε : ℝ) * (b : ℝ)) ≤
            (advisedPrecisionComplexityNat 2 A w b
              (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ) := by
  obtain ⟨Cl, hCl, hloc⟩ :=
    pinnedDistance_localCompetitors A x y (pinnedDistanceSignedChordCoding_of_distinct A x y hxy)
  obtain ⟨C4, hC4c, R4, h4⟩ := hC4
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨NA, hNA⟩ := pinnedLemma31LogAbsorption_proved (C4 + Cl) (C4 + Cl) ((ε : ℝ) / 2)
    (add_nonneg hC4c hCl) (add_nonneg hC4c hCl) (by positivity)
  refine ⟨max R4 NA, ?_⟩
  intro a b ha2 hR hteal η hη hηu w hwy hdw hcircle hdeep
  have hR4b : R4 ≤ b := (le_max_left _ _).trans hR
  have hNAb : NA ≤ b := (le_max_right _ _).trans hR
  let a' : ℕ := (b + 1) / 2
  have ha' : a ≤ a' := by dsimp only [a']; omega
  have ha'b : a' ≤ b := by dsimp only [a']; omega
  have hb2 : b ≤ 2 * a' := by dsimp only [a']; omega
  let L : ℝ := Real.logb 2 ((b : ℝ) + 2)
  have hI : ∀ v : ℕ, v ≤ b - a' → σ * (v : ℝ) - (C4 * L + C4) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedRadialDirection x y) y v b : ℝ) := by
    intro v hv
    have hvb : v ≤ b := hv.trans (Nat.sub_le _ _)
    have hv4 := h4 v b hR4b hvb
    change σ * (v : ℝ) - C4 * L - C4 ≤ _ at hv4
    linarith only [hv4]
  obtain ⟨s, has, hsb, hds, hrow⟩ :=
    hloc σ a' b (C4 * L + C4) η hσ.le hσ1 hη ha'b hb2 hI w hwy hdw hcircle hdeep
  let F := pinnedDistancePrecisionProfile A y
  let K : ℝ := (advisedPrecisionComplexityNat 2 A w b
    (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ)
  let u : ℝ := σ * ((b : ℝ) + Real.logb 2 (dist w y))
  change min (F s) ((η : ℝ) * (b : ℝ)) + u -
    (C4 * L + C4 + Cl * L + Cl) ≤ K at hrow
  have habs : (C4 + Cl) * L + (C4 + Cl) ≤ (ε : ℝ) / 2 * (b : ℝ) := hNA b hNAb
  have hrow' : min (F s) ((η : ℝ) * (b : ℝ)) + u -
      ((ε : ℝ) * (b : ℝ)) / 2 ≤ K := by
    linarith only [hrow, habs]
  have hts : F b ≤ F s + σ * ((b : ℝ) - s) :=
    hteal s (ha'.trans has) hsb
  have hus : σ * ((b : ℝ) - s) ≤ u :=
    mul_le_mul_of_nonneg_left (by linarith only [hds]) hσ.le
  have hprofile : F b ≤ F s + u := by linarith only [hts, hus]
  have hf : 0 ≤ F s := by dsimp only [F, pinnedDistancePrecisionProfile]; positivity
  have hE : 0 ≤ (ε : ℝ) * (b : ℝ) := mul_nonneg hε₀.le (Nat.cast_nonneg b)
  have hcap : (η : ℝ) * (b : ℝ) = 0 ∨
      (η : ℝ) * (b : ℝ) + 3 * ((ε : ℝ) * (b : ℝ)) ≤ F b := by
    rcases hηu with hz | hm
    · left
      simp only [hz, Rat.cast_zero, zero_mul]
    · right
      change (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ F b at hm
      linarith only [hm]
  have hgain : min ((ε : ℝ) * (b : ℝ)) (u - (ε : ℝ) * (b : ℝ)) ≤
      u - ((ε : ℝ) * (b : ℝ)) / 2 := by
    linarith only [min_le_right ((ε : ℝ) * (b : ℝ)) (u - (ε : ℝ) * (b : ℝ)), hE]
  exact teal_separation_of_row hE hf hcap hprofile hrow' hgain

-- The shallow half of the split lies in the floor-depth domain of
-- the long-chord lemma. The radius comparisons are ordinary dyadic ones.
private theorem teal_shallow_chord_scale (y w : PlanePoint) (hyw : y ≠ w)
    (a b : ℕ) (ha : 1 ≤ a)
    (hnear : dist w y < stullRadius a)
    (hshallow : stullRadius ((b + 1) / 2) ≤ dist w y) :
    ∃ (hsmall : dist y w < 1) (hrz : dyadicRadius b ≤ dist y w),
      a ≤ pinnedChordDyadicPrecision y w hyw b hsmall hrz ∧
      2 * pinnedChordDyadicPrecision y w hyw b hsmall hrz ≤ b + 1 := by
  have hrad (n : ℕ) : stullRadius n = dyadicRadius n := by
    simp [stullRadius, dyadicRadius, inv_pow]
  have hnear' : dist y w < dyadicRadius a := by
    rw [dist_comm]
    simpa only [hrad] using hnear
  have hsh : dyadicRadius ((b + 1) / 2) ≤ dist y w := by
    rw [dist_comm]
    simpa only [hrad] using hshallow
  have hda : dyadicRadius a ≤ dyadicRadius 1 := dyadicRadius_antitone ha
  have hd1 : dyadicRadius 1 = 1 / 2 := by norm_num [dyadicRadius]
  have hsmall : dist y w < 1 := by linarith only [hnear', hda, hd1]
  have hmidb : (b + 1) / 2 ≤ b := by omega
  have hrz : dyadicRadius b ≤ dist y w :=
    (dyadicRadius_antitone hmidb).trans hsh
  let t := pinnedChordDyadicPrecision y w hyw b hsmall hrz
  obtain ⟨htlo, hthi⟩ := pinnedChordDyadicPrecision_log y w hyw b hsmall hrz
  change (t : ℝ) ≤ -Real.logb 2 (dist y w) at htlo
  change -Real.logb 2 (dist y w) < (t : ℝ) + 1 at hthi
  have hpos : 0 < dist y w := dist_pos.mpr hyw
  have hla := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos hnear'
  have hls := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (dyadicRadius_pos ((b + 1) / 2)) hsh
  have hatR : (a : ℝ) < (t : ℝ) + 1 := by
    linarith only [hla, hthi, neg_logb_dyadicRadius a]
  have hat' : a < t + 1 := by exact_mod_cast hatR
  have htmR : (t : ℝ) ≤ (((b + 1) / 2 : ℕ) : ℝ) := by
    linarith only [htlo, hls, neg_logb_dyadicRadius ((b + 1) / 2)]
  have htm : t ≤ (b + 1) / 2 := by exact_mod_cast htmR
  exact ⟨hsmall, hrz, by omega, by omega⟩

-- Transfer the interval's margin to a later floor-depth index.
private theorem teal_margin_at_depth {σ D μ : ℝ} {a b t : ℕ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D) (hat : a ≤ t)
    (hmarg : σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - a) + μ * b ≤
      fs2408Weight σ D * a) :
    σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - t) + μ * b ≤
      fs2408Weight σ D * t := by
  have hα : fs2408Alpha σ D ≤ 1 + σ := min_le_right _ _
  have hc : 0 ≤ σ * (1 + σ - fs2408Alpha σ D) :=
    mul_nonneg hσ.le (sub_nonneg.mpr hα)
  have hW0 := (fs2408_weight_pos hσ hσ1 hσD).1
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  calc
    σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - t) + μ * b ≤
        σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - a) + μ * b :=
      add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hatR (b : ℝ)) hc)
        (μ * (b : ℝ))
    _ ≤ fs2408Weight σ D * a := hmarg
    _ ≤ fs2408Weight σ D * t := mul_le_mul_of_nonneg_left hatR hW0.le

-- Long chords use the floor of the real depth and the assumed exact
-- integer suffix lower bound motivated by (17).
private theorem teal_shallow_competitor_separation (A : Set ℕ) (x y : PlanePoint)
    (hxy : x ≠ y) {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (ε : ℚ) (hε : 0 < ε)
    (hεκ : 4 * (ε : ℝ) ≤ σ - fs2408Kappa σ D) (hε2 : 4 * (ε : ℝ) ≤ σ / 2) :
    ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → b ≤ C₀ * a → R ≤ b →
      σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - a) + μ * b ≤ fs2408Weight σ D * a →
      (∀ s : ℕ, a ≤ s → 2 * s ≤ b + 1 →
        pinnedDistancePrecisionProfile A y b - σ * ((b : ℝ) - s) +
          fs2408Kappa σ D * ((b : ℝ) - 2 * s) ≤ pinnedDistancePrecisionProfile A y s) →
      ∀ η : ℚ, 0 ≤ η →
        (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤
          pinnedDistancePrecisionProfile A y b) →
        ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
          dist x w = dist x y → stullRadius ((b + 1) / 2) ≤ dist w y →
          (η : ℝ) * (b : ℝ) + min ((ε : ℝ) * (b : ℝ))
            (σ * ((b : ℝ) + Real.logb 2 (dist w y)) - (ε : ℝ) * (b : ℝ)) ≤
            (advisedPrecisionComplexityNat 2 A w b
              (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ) := by
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  have hσD : σ < D := fs2408_sigma_lt_D hdim hDim
  have hκ0 := (fs2408_kappa_bounds hσ hσ1 hσD).1
  obtain ⟨NL, hNL⟩ := fiedlerStull2408CapLong A x y hxy hσ hσ1 hc2 hc4 hdim hDim C₀ μ hμ
    ((ε : ℝ) / 2) (by positivity)
  obtain ⟨Nb, hNb⟩ := exists_nat_gt (2 / (ε : ℝ))
  refine ⟨max NL Nb, ?_⟩
  intro a b ha hbC hR hmarg hG η hη hηu w hwy hnear hcircle hshallow
  have hNLb : NL ≤ b := (le_max_left _ _).trans hR
  have hNbb : Nb ≤ b := (le_max_right _ _).trans hR
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hεb : (1 : ℝ) / 2 ≤ (ε : ℝ) / 4 * b := by
    have h1 : 2 / (ε : ℝ) ≤ b := hNb.le.trans (by exact_mod_cast hNbb)
    rw [div_le_iff₀ hε₀] at h1
    linarith only [h1]
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hyw : y ≠ w := hwy.symm
  obtain ⟨hsmall, hrz, hat, h2t⟩ :=
    teal_shallow_chord_scale y w hyw a b ha hnear hshallow
  let t := pinnedChordDyadicPrecision y w hyw b hsmall hrz
  change a ≤ t at hat
  change 2 * t ≤ b + 1 at h2t
  have hmt := teal_margin_at_depth hσ hσ1 hσD hat hmarg
  have hrow := hNL b hNLb w hyw hsmall hrz hcircle h2t
    (hbC.trans (Nat.mul_le_mul_left C₀ hat)) hmt (η : ℝ) hη'
  let F := pinnedDistancePrecisionProfile A y
  let K : ℝ := (advisedPrecisionComplexityNat 2 A w b
    (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) : ℝ)
  let u : ℝ := σ * ((b : ℝ) + Real.logb 2 (dist w y))
  let g : ℝ := σ * ((b : ℝ) - t) - fs2408Kappa σ D * ((b : ℝ) - 2 * t)
  change min ((η : ℝ) * (b : ℝ)) (F t) + σ * ((b : ℝ) - t) -
    fs2408Kappa σ D * ((b : ℝ) - 2 * t) - (ε : ℝ) / 2 * b ≤ K at hrow
  have hrow' : min (F t) ((η : ℝ) * (b : ℝ)) + g -
      ((ε : ℝ) * (b : ℝ)) / 2 ≤ K := by
    rw [min_comm (F t) ((η : ℝ) * (b : ℝ))]
    dsimp only [g]
    linarith only [hrow]
  have hgt : F b - σ * ((b : ℝ) - t) + fs2408Kappa σ D * ((b : ℝ) - 2 * t) ≤ F t :=
    hG t hat h2t
  have hprofile : F b ≤ F t + g := by
    dsimp only [g]
    linarith only [hgt]
  have hg : 4 * (ε : ℝ) * (b : ℝ) - 1 / 2 ≤ g :=
    fs2408_shallow_gain hκ0.le hεκ hε2 hσ1 hbR (Nat.cast_nonneg t)
      (by exact_mod_cast h2t : (2 : ℝ) * t ≤ b + 1)
  have hf : 0 ≤ F t := by dsimp only [F, pinnedDistancePrecisionProfile]; positivity
  have hE : 0 ≤ (ε : ℝ) * (b : ℝ) := mul_nonneg hε₀.le hbR
  have hcap : (η : ℝ) * (b : ℝ) = 0 ∨
      (η : ℝ) * (b : ℝ) + 3 * ((ε : ℝ) * (b : ℝ)) ≤ F b := by
    rcases hηu with hz | hm
    · left
      simp only [hz, Rat.cast_zero, zero_mul]
    · right
      change (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ F b at hm
      linarith only [hm]
  have hgain : min ((ε : ℝ) * (b : ℝ)) (u - (ε : ℝ) * (b : ℝ)) ≤
      g - ((ε : ℝ) * (b : ℝ)) / 2 := by
    linarith only [hg, hεb, hE, min_le_left ((ε : ℝ) * (b : ℝ)) (u - (ε : ℝ) * (b : ℝ))]
  exact teal_separation_of_row hE hf hcap hprofile hrow' hgain

/-- The slope-`σ` separation premise on an integer teal interval (Fiedler–Stull,
2408.00889, proof of Lemma 30), under (C2), the two conditional-information
hypotheses, the dimension bounds, the interval ratio and positive margin, the
stated exact integer suffix inequalities and the smallness restrictions on `ε`.
The threshold is uniform over the admissible endpoints, cap heights and
exact-circle competitors. -/
theorem fiedlerStull2408TealSeparation (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (ε : ℚ) (hε : 0 < ε)
    (hεκ : 4 * (ε : ℝ) ≤ σ - fs2408Kappa σ D) (hε2 : 4 * (ε : ℝ) ≤ σ / 2) :
    ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → 2 * a ≤ b + 1 → b ≤ C₀ * a → R ≤ b →
      σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - a) + μ * b ≤ fs2408Weight σ D * a →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y s + σ * ((b : ℝ) - s)) →
      (∀ s : ℕ, a ≤ s → 2 * s ≤ b + 1 →
        pinnedDistancePrecisionProfile A y b - σ * ((b : ℝ) - s) +
          fs2408Kappa σ D * ((b : ℝ) - 2 * s) ≤ pinnedDistancePrecisionProfile A y s) →
      ∀ η : ℚ, 0 ≤ η →
        (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤
          pinnedDistancePrecisionProfile A y b) →
        StullCircleSeparationSlope A x y b a σ ε η
          (advisedCapAdvice 2 (by decide) A y (η : ℝ) b) := by
  obtain ⟨RD, hD⟩ := teal_deep_competitor_separation A x y hxy hσ hσ1 hC4 ε hε
  obtain ⟨RS, hS⟩ := teal_shallow_competitor_separation A x y hxy hσ hσ1 hc2 hc4
    hdim hDim C₀ μ hμ ε hε hεκ hε2
  refine ⟨max RD RS, ?_⟩
  intro a b ha _ ha2 hbC hR hmarg hteal hG η hη hηu w hwy hnear hcircle hdeep
  have hRD : RD ≤ b := (le_max_left _ _).trans hR
  have hRS : RS ≤ b := (le_max_right _ _).trans hR
  by_cases hdw : dist w y < stullRadius ((b + 1) / 2)
  · exact hD a b ha2 hRD hteal η hη hηu w hwy hdw hcircle hdeep
  · exact hS a b ha hbC hRS hmarg hG η hη hηu w hwy hnear hcircle (le_of_not_gt hdw)

/-- **Fiedler–Stull (2408.00889), Lemma 30, paid finite-advice reconstruction
component (cf. (25))**: under the stated direction, conditional-information and
dimension hypotheses, an integer teal interval `[a, b]` with the ratio bound
and positive margin admits a three-precision description conditioned on a
finite advice word `τ`, with description bound `M` and combined cost
`M + K^{A,x}(τ) ≤ δ b`. The enhanced suffix lower inequality motivated by
the last-crossing equality (17) is assumed exactly at the indicated integer
precisions; the paper uses a derived estimate with a small linear error
(see (19) and the proof of Lemma 30). For each positive `δ`, the threshold is
uniform over all admissible endpoints. This is not the full printed Lemma 30:
it does not establish the existence of such intervals, derive the exact
integer hypotheses from the paper's real partition, or prove the concluding
mixed-distance inequality. -/
theorem fiedlerStull2408Lemma30 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → 2 * a ≤ b + 1 →
      b ≤ C₀ * a → R ≤ b →
      σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - a) + μ * b ≤ fs2408Weight σ D * a →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y s + σ * ((b : ℝ) - s)) →
      (∀ s : ℕ, a ≤ s → 2 * s ≤ b + 1 →
        pinnedDistancePrecisionProfile A y b - σ * ((b : ℝ) - s) +
          fs2408Kappa σ D * ((b : ℝ) - 2 * s) ≤ pinnedDistancePrecisionProfile A y s) →
      ∃ (τ : BitString) (M : ℕ),
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          b b a τ ≤ (M : ENat) ∧
        (M : ℝ) + (oracleComplexity (oracleJoin A (pointOracle x)) τ : ℝ) ≤ δ * (b : ℝ) := by
  intro δ hδ
  have hσD : σ < D := fs2408_sigma_lt_D hdim hDim
  obtain ⟨hκ0, hκσ, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  obtain ⟨ε, hε₀, hε₁⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (min (δ * σ / 14) ((σ - fs2408Kappa σ D) / 4)) (σ / 8) by
      have : 0 < σ - fs2408Kappa σ D := by linarith
      positivity)
  have hε : 0 < ε := by exact_mod_cast hε₀
  have hεδ : (ε : ℝ) < δ * σ / 14 :=
    hε₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεκ : 4 * (ε : ℝ) ≤ σ - fs2408Kappa σ D := by
    have := hε₁.trans_le ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hε2 : 4 * (ε : ℝ) ≤ σ / 2 := by
    have := hε₁.trans_le (min_le_right _ _); linarith
  obtain ⟨C, hC, N, hRec⟩ := pinnedDistance_separation_reconstruction A x y ε hε
  obtain ⟨RS, hS⟩ := fiedlerStull2408TealSeparation A x y hxy hσ hσ1 hc2 hc4 hC4 hdim hDim
    C₀ μ hμ ε hε hεκ hε2
  obtain ⟨NA, hNA⟩ := pinnedLemma31LogAbsorption_proved C C (δ * σ / 2) hC hC (by positivity)
  refine ⟨max N (max RS NA), ?_⟩
  intro a b ha hab ha2 hbC hR hmarg hteal hG
  have hNb : N ≤ b := le_trans (le_max_left _ _) hR
  have hRSb : RS ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hNAb : NA ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  obtain ⟨τ, M, hthree, hM⟩ := hRec σ a b (pinnedDistancePrecisionProfile A y b) hσ hσ1 hab hNb
    le_rfl (fun η hη hηu => hS a b ha hab ha2 hbC hRSb hmarg hteal hG η hη hηu)
  refine ⟨τ, M, hthree, hM.trans ?_⟩
  have habs := hNA b hNAb
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : 7 * (ε : ℝ) * b / σ ≤ δ / 2 * b := by
    rw [div_le_iff₀ hσ]; nlinarith
  have h2 : (C * Real.logb 2 ((b : ℝ) + 2) + C) / σ ≤ δ / 2 * b := by
    rw [div_le_iff₀ hσ]; nlinarith
  linarith

end

end Kolmogorov.PointToSet
