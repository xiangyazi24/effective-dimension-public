/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Lemma30
import EffectiveDimension.Distance.FiedlerStull2408Partition
import EffectiveDimension.Distance.FiedlerStull2408SelectedTeal
import EffectiveDimension.Distance.FiedlerStull2408Theorem31Algebra
import EffectiveDimension.Distance.FiedlerStullTheorem32

/-!
# Fiedler–Stull (2408.00889), Theorem 31

Let `0 < σ ≤ 1`, `σ < dim^A x`, `σ ≤ dim^A y`, `Dim^A x, Dim^A y ≤ D`, and assume
(C2) the direction `e = (y - x)/|y - x|` satisfies
`K^{A,x}_r(e) ≥ σ r - O(log(r+2))` for every natural `r`
(`FiedlerStull2408C2`),
(C3) `K^{A,x}_r(y) ≥ K^A_r(y) - O(log(r+2))` for all sufficiently large
natural `r` (`PinnedConditionC4`), and
(C4) `K^A_{t,r}(e | y) ≥ σ t - O(log(r+2))` for all natural `0 ≤ t ≤ r`
at sufficiently large `r` (`FiedlerStull2408C4`). Each logarithmic loss
has its own constant, which may depend on the fixed oracle, points and
slope but not on the precisions; the predicates use losses of the form
`C log₂(r+2) + C` with `C ≥ 0`. The thresholds in (C3) and (C4) are
likewise fixed before the precisions, and the latter is uniform in `t`.
Then

  K^{A,x}_r(|x - y|) ≥ (β(g(c)) - ε) r   for all large `r`,

with `α = min{D, 1 + σ}`, `κ = σ(α - σ)/α`, `c = κ/(D - σ + 2κ)`,
`g(c) = σ²(D + α - 2σ)/(αD - σ²)` and `β(ρ) = σ - (σ - ρ)/(1 + σ - ρ)`;
`fs2408Bound_closed` puts `β(g(c))` in the printed form.

The proof sums over the integer σ partition (`fiedlerStull2408_partition_sum`).
Write `F(u) = K^A_u(y)`. Yellow pieces `[a, b]` have `b ≤ 2a`, not necessarily
`b = 2a` (`fiedlerStull2408YellowReconstruction`). A selected teal piece has
`a ≤ ⌈b/2⌉` (in Lean, `a ≤ (b + 1) / 2` in natural numbers); both teal
conditions hold throughout the terminal suffix `[a, b]`, with failure at
`a - 1` if `a > 0` (`FS2408PartitionTealStep`, Lemma 30).
For sufficiently large right endpoints, Lemma 27 with positive slack `ξ`
gives `a ≥ (c - ξ) b`. The restriction `2ξ ≤ c - cmin` supplies a positive
margin above the threshold `cmin` of Theorem 11. For every `δ > 0`, the
selected integer step satisfies

`F(b) - F(a) ≥ g(c - ξ)(b - a) - δ b`

at sufficiently large `b`, by Lemma 28 and the absorbed one-step rounding
loss. The reconstruction cost on teal pieces is at most `δ b` after advice
and concatenation costs. The summation absorbs the coarse scales and the
arbitrarily small linear losses. Finally `ξ → 0` by continuity
(`fs2408_bound_continuousAt`).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal
open Filter

noncomputable section

/-- On a sufficiently large σ-yellow piece `[a, b]` with `a < b ≤ 2a`,
write `F(u) = K^A_u(y)` and `X(u) = K^{A,x}_{u,r}(y | |x-y|)` at fixed
outer distance precision `r ≥ b`. The conditional increment `X(b)-X(a)`
is bounded both by `F(b)-F(a)-σ(b-a)+δ b` and by `(b-a)+δ b`.
The first is the yellow-interval reconstruction of Fiedler–Stull
(2408.00889v2), Lemma 21, underlying Lemmas 23 and 25 (p. 21);
the second comes from the covering estimate of Lemma 22. Both bounds
include the cost of concatenation and empty advice. These are conditional
profile increments, not the literal distance-growth statement of Lemma 25.
The scale threshold is uniform in the outer precision and the piece. -/
private theorem fs2408_yellow_partition_step (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC4 : FiedlerStull2408C4 A σ x y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ r a b : ℕ, L ≤ 2 * b → b ≤ r → a < b → b ≤ 2 * a →
      let F := pinnedDistancePrecisionProfile A y
      let X : ℕ → ℝ := fun u =>
        (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) u r : ℝ)
      (∀ s : ℕ, a ≤ s → s ≤ b → F a - σ * a ≤ F s - σ * s) →
      X b ≤ X a + (F b - F a) - σ * ((b : ℝ) - a) + δ * b ∧
        X b ≤ X a + ((b : ℝ) - a) + δ * b := by
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  obtain ⟨RY, hY⟩ := fiedlerStull2408YellowReconstruction A x y hxy hσ hσ1 hC4
    (δ / 2) (by positivity)
  obtain ⟨cch, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  let cE : ℝ := (oracleComplexity B [] : ℝ)
  obtain ⟨N, hN⟩ := pinnedLemma31LogAbsorption_proved 0 (cE + cch) (δ / 2)
    le_rfl (by positivity) (by positivity)
  let T := max RY N
  refine ⟨4 * T, ?_⟩
  intro r a b hb hbr hab hba
  dsimp only
  intro hφ
  let X : ℕ → ℝ := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  have hRY : RY ≤ T := le_max_left _ _
  have hNN : N ≤ T := le_max_right _ _
  have hRYa : RY ≤ a := by omega
  have hNb : N ≤ b := by omega
  have hyel : PinnedSigmaYellow σ F a b :=
    ⟨hab.le, fun s hs hs' => by have := hφ s hs hs'; linarith⟩
  obtain ⟨M, hdec, hM1, hM2⟩ := hY a b hab.le hba hRYa hyel
  have hstep := hChain y (dist x y) a b r M [] hbr hdec
  have hstepR : X b ≤ X a + M + cE + cch := by
    dsimp only [X, cE]
    exact_mod_cast hstep
  have habs := hN b hNb
  simp only [zero_mul, zero_add] at habs
  change (M : ℝ) ≤ (F b - σ * b) - (F a - σ * a) + δ / 2 * b at hM1
  change X b ≤ X a + (F b - F a) - σ * ((b : ℝ) - a) + δ * b ∧
    X b ≤ X a + ((b : ℝ) - a) + δ * b
  exact ⟨by linarith only [hstepR, hM1, habs], by linarith only [hstepR, hM2, habs]⟩

/-- Discrete profile-increment ingredient of the integer analogue of
Fiedler–Stull (2408.00889v2), Lemma 28, equation (21). For natural endpoints
`1 ≤ a ≤ (b+1)/2`, a slack ratio `0 ≤ c ≤ 1/2` with `c b ≤ a`, and failure
of the teal condition at `a - 1`, the predecessor-jump bound
`F(a) - F(a-1) + 1 ≤ δ b` gives
`F(b) - F(a) ≥ fs2408Growth σ D c * (b-a) - δ b`.
Here `c` can be the reduced ratio `fs2408C σ D - ξ` used by the caller.
This is an integer-profile estimate with explicit rounding loss, not the
printed lemma's normalized mixed-precision self-conditional complexity
bound on the selected real teal interval. -/
private theorem fs2408_selected_teal_growth (F : ℕ → ℝ) {σ D c δ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ (b + 1) / 2) (hca : c * (b : ℝ) ≤ a)
    (hprev : a = 0 ∨ ¬ FS2408TealCondition F σ (fs2408Kappa σ D) b (a - 1))
    (hjump : F a - F (a - 1) + 1 ≤ δ * b) :
    fs2408Growth σ D c * ((b : ℝ) - a) - δ * b ≤ F b - F a := by
  obtain ⟨hκ0, hκσ, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha1]; simp
  have h2ab : 2 * a ≤ b + 1 := by omega
  have h2abR : 2 * (a : ℝ) ≤ b + 1 := by exact_mod_cast h2ab
  rcases hprev with h0 | hnot
  · omega
  · have hlt : F (a - 1) < F b - σ * ((b : ℝ) - ((a : ℝ) - 1)) +
        fs2408Kappa σ D * ((b : ℝ) - 2 * ((a : ℝ) - 1)) := by
      by_contra hc'
      push Not at hc'
      apply hnot
      refine ⟨?_, fun _ => ?_⟩
      · rw [hcast]
        have hκ : 0 ≤ fs2408Kappa σ D * ((b : ℝ) - 2 * ((a : ℝ) - 1)) :=
          mul_nonneg hκ0.le (by linarith only [h2abR])
        linarith only [hc', hκ]
      · rw [hcast]
        exact hc'
    have h28 := fs2408_lemma28_algebra hσ hσ1 hσD hc0 hc hca
    nlinarith only [h28, hjump, hlt, hκσ, hσ1]

/-- A logarithmic precision growth estimate controls the one-step jump
at the start of a teal piece in the proof of Fiedler–Stull, Lemma 28. -/
private theorem fs2408_teal_profile_jump (F : ℕ → ℝ) {a b : ℕ} {C δ : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hg : F a - F (a - 1) ≤ 2 * ((a : ℝ) - ((a - 1 : ℕ) : ℝ)) +
      C * Real.logb 2 ((a : ℝ) + 2) + C)
    (habs : C * Real.logb 2 ((b : ℝ) + 2) + (C + 3) ≤ δ * b) :
    F a - F (a - 1) + 1 ≤ δ * b := by
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha]; simp
  rw [hcast] at hg
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlog : Real.logb 2 ((a : ℝ) + 2) ≤ Real.logb 2 ((b : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [habR])
  have hmul := mul_le_mul_of_nonneg_left hlog hC
  linarith only [hg, habs, hmul]

/-- Integer teal partition step in the proof of Fiedler–Stull
(2408.00889v2), Theorem 31, using Lemmas 27, 28 and 30. Write
`F(u) = K^A_u(y)` and `X(u) = K^{A,x}_{u,r}(y | |x-y|)` at one fixed outer
distance precision `r ≥ b`. For each `δ > 0` there is a threshold `L`,
independent of `r, a, b`, such that every selected integer teal step
`[a,b]` with `L ≤ 2b` satisfies both
`X(b) - X(a) ≤ δ b` and
`F(b) - F(a) ≥ g(c - ξ) (b-a) - δ b`, where `c = fs2408C σ D` and the
slack satisfies `0 < ξ` and `2ξ ≤ c - fs2408Cmin σ D`.
The first bound already includes advice and concatenation costs; the
second includes the predecessor-jump loss. These are profile increments,
not an advice-word witness or a three-precision description bound. -/
private theorem fs2408_teal_partition_step (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdimx : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal σ ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D)
    {ξ : ℝ} (hξ : 0 < ξ) (hξgap : 2 * ξ ≤ fs2408C σ D - fs2408Cmin σ D)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ r a b : ℕ, L ≤ 2 * b → b ≤ r →
      FS2408PartitionTealStep
        (FS2408TealCondition (pinnedDistancePrecisionProfile A y) σ (fs2408Kappa σ D)) a b →
      let F := pinnedDistancePrecisionProfile A y
      let X : ℕ → ℝ := fun u =>
        (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) u r : ℝ)
      X b ≤ X a + δ * b ∧
        fs2408Growth σ D (fs2408C σ D - ξ) * ((b : ℝ) - a) - δ * b ≤ F b - F a := by
  have hσD : σ < D := fs2408_sigma_lt_D hdimx hDimx
  obtain ⟨hcmin0, -⟩ := fs2408Cmin_lt_C hσ hσ1 hσD
  obtain ⟨-, hchalf⟩ := fs2408C_bounds hσ hσ1 hσD
  let cs := fs2408C σ D - ξ
  have hcsge : fs2408Cmin σ D + ξ ≤ cs := by dsimp only [cs]; linarith only [hξgap]
  have hcs0 : 0 < cs := by linarith only [hcsge, hcmin0, hξ]
  have hcs_half : cs ≤ 1 / 2 := by dsimp only [cs]; linarith only [hchalf, hξ]
  obtain ⟨hW, -⟩ := fs2408_weight_pos hσ hσ1 hσD
  have hs1 := fs2408_slope_nonneg (D := D) hσ
  let μ := (fs2408Weight σ D + fs2408Slope σ D) * ξ
  have hμ : 0 < μ := mul_pos (by linarith only [hW, hs1]) hξ
  let C₀ : ℕ := ⌈1 / cs⌉₊
  have hC₀ : 1 / cs ≤ (C₀ : ℝ) := Nat.le_ceil _
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  obtain ⟨R27, h27Selected⟩ :=
    fiedlerStull2408_lemma27_selected A y hσ hσ1 hσD hdimy hDimy ξ hξ
  obtain ⟨RT, hT⟩ := fiedlerStull2408Lemma30 A x y hxy hσ hσ1 hc2 hc4 hC4 hdimx hDimx
    C₀ μ hμ (δ / 2) (by positivity)
  obtain ⟨cch, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  let cE : ℝ := (oracleComplexity B [] : ℝ)
  obtain ⟨N₁, hN₁⟩ := pinnedLemma31LogAbsorption_proved CG (CG + 3) δ hCG
    (by positivity) hδ
  obtain ⟨N₂, hN₂⟩ := pinnedLemma31LogAbsorption_proved 0 (cE + cch) (δ / 2) le_rfl
    (by positivity) (by positivity)
  let T₀ : ℕ := max RT (max R27 (max N₁ (max N₂ (⌈2 / cs⌉₊ + 2))))
  refine ⟨max 4 (4 * T₀), ?_⟩
  intro r a b hb hbr hsel
  dsimp only
  let X : ℕ → ℝ := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  have hT₀ : T₀ ≤ b := by
    have := le_max_right 4 (4 * T₀)
    omega
  have hb2 : 2 ≤ b := by
    have := le_max_left 4 (4 * T₀)
    omega
  change max RT (max R27 (max N₁ (max N₂ (⌈2 / cs⌉₊ + 2)))) ≤ b at hT₀
  simp only [max_le_iff] at hT₀
  obtain ⟨hRT, hR27b, hN1, hN2, hceil⟩ := hT₀
  have hcsb : 2 ≤ cs * (b : ℝ) := by
    have hc : 2 / cs ≤ (b : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / cs⌉₊ ≤ b))
    rw [div_le_iff₀ hcs0] at hc
    linarith only [hc]
  have h27a : cs * (b : ℝ) ≤ a := h27Selected a b hR27b hsel
  obtain ⟨ha2, hGs, hprev⟩ := hsel
  have ha1 : 1 ≤ a := by
    have h : (1 : ℝ) ≤ a := by linarith only [hcsb, h27a]
    exact_mod_cast h
  have hab : a < b := by omega
  have h2ab : 2 * a ≤ b + 1 := by omega
  have hbC : b ≤ C₀ * a := by
    have h1 : (b : ℝ) ≤ (C₀ : ℝ) * a := by
      have h : (b : ℝ) = 1 / cs * (cs * b) := by field_simp
      calc (b : ℝ) = 1 / cs * (cs * b) := h
        _ ≤ (C₀ : ℝ) * a := mul_le_mul hC₀ h27a (by positivity) (by positivity)
    exact_mod_cast h1
  have hmarg : σ * (1 + σ - fs2408Alpha σ D) * ((b : ℝ) - a) + μ * b ≤
      fs2408Weight σ D * a :=
    fs2408_margin hσ hσ1 hσD hcsge (Nat.cast_nonneg b) h27a
  obtain ⟨τ, M, hdec, hM⟩ := hT a b ha1 hab h2ab hbC hRT hmarg
    (fun s h1 h2 => (hGs s h1 h2).1) (fun s h1 h2 => (hGs s h1 (by omega)).2 h2)
  have hstep := hChain y (dist x y) a b r M τ hbr hdec
  have hstepR : X b ≤ X a + M + (oracleComplexity B τ : ℝ) + cch := by
    dsimp only [X]
    exact_mod_cast hstep
  have habs := hN₂ b hN2
  simp only [zero_mul, zero_add] at habs
  have hcE : 0 ≤ cE := Nat.cast_nonneg _
  change X b ≤ X a + δ * b ∧
    fs2408Growth σ D cs * ((b : ℝ) - a) - δ * b ≤ F b - F a
  refine ⟨by linarith only [hstepR, hM, habs, hcE], ?_⟩
  have hjump : F a - F (a - 1) + 1 ≤ δ * b :=
    fs2408_teal_profile_jump F ha1 hab.le hCG (hG (a - 1) a (Nat.sub_le a 1))
      (hN₁ b hN1)
  exact fs2408_selected_teal_growth F hσ hσ1 hσD hcs0.le hcs_half ha1 ha2 h27a hprev hjump

/-- The partition invariant of Fiedler–Stull (2408.00889), §4.2,
for the conditional profile of the target given the pinned distance.
All coarse scales are absorbed into two constants independent of `r`. -/
private theorem fs2408_conditional_partition (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdimx : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal σ ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D)
    {ξ : ℝ} (hξ : 0 < ξ) (hξgap : 2 * ξ ≤ fs2408C σ D - fs2408Cmin σ D)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ L Dc : ℕ, ∀ r : ℕ,
      SigmaPartitionInvariant
        (fun u => (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) u r : ℝ))
        (pinnedDistancePrecisionProfile A y) σ δ
        (fs2408Growth σ D (fs2408C σ D - ξ)) Dc L r := by
  have hσD : σ < D := fs2408_sigma_lt_D hdimx hDimx
  obtain ⟨hκ0, -, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  obtain ⟨hcmin0, -⟩ := fs2408Cmin_lt_C hσ hσ1 hσD
  obtain ⟨-, hchalf⟩ := fs2408C_bounds hσ hσ1 hσD
  let cs := fs2408C σ D - ξ
  have hcs0 : 0 ≤ cs := by dsimp only [cs]; linarith only [hξgap, hξ, hcmin0]
  have hcs_half : cs ≤ 1 / 2 := by dsimp only [cs]; linarith only [hchalf, hξ]
  let ρ := fs2408Growth σ D cs
  obtain ⟨-, hρσ⟩ := fs2408Growth_bounds hσ hσ1 hσD hcs0 hcs_half
  have hρ1 : ρ ≤ 1 := hρσ.trans hσ1
  obtain ⟨LY, hY⟩ := fs2408_yellow_partition_step A x y hxy hσ hσ1 hC4 δ hδ
  obtain ⟨LT, hT⟩ := fs2408_teal_partition_step A x y hxy hσ hσ1 hc2 hc4 hC4
    hdimx hDimx hdimy hDimy hξ hξgap δ hδ
  let L : ℕ := max 4 (max LY LT)
  have hL4 : 4 ≤ L := le_max_left _ _
  have hLY : LY ≤ L := (le_max_left LY LT).trans (le_max_right 4 (max LY LT))
  have hLT : LT ≤ L := (le_max_right LY LT).trans (le_max_right 4 (max LY LT))
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  have hFnn : ∀ u, 0 ≤ F u := fun u => by
    dsimp [F, pinnedDistancePrecisionProfile]; positivity
  obtain ⟨Dc, hDc⟩ := pinnedDistance_conditional_bounded_scales B y (dist x y) L
  refine ⟨L, Dc, ?_⟩
  intro r
  let X : ℕ → ℝ := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  let Gp : ℕ → ℕ → Prop := FS2408TealCondition F σ (fs2408Kappa σ D)
  change SigmaPartitionInvariant X F σ δ ρ Dc L r
  refine fiedlerStull2408_partition_sum X F Gp r L σ δ ρ Dc L hδ.le hL4
    ?_ ?_ ?_ ?_ r le_rfl
  · intro u hu
    refine ⟨by dsimp only [X]; exact_mod_cast hDc u r hu, ?_⟩
    have huL : (u : ℝ) ≤ L := by exact_mod_cast hu
    have hρu : ρ * (u : ℝ) ≤ u := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg (α := ℝ) u)
    linarith only [huL, hρu, hFnn u]
  · intro b _ _ hstrict
    exact fs2408_teal_condition_half F σ (fs2408Kappa σ D) hκ0.le b hstrict
  · intro a b hb hbr hab hba hφ
    exact hY r a b (hLY.trans hb) hbr hab hba hφ
  · intro a b hb hbr ha2 hGs hprev
    exact hT r a b (hLT.trans hb) hbr ⟨ha2, hGs, hprev⟩

/-- Retention of the target's complexity (C3) and the finite-precision
chain inequality convert the conditional profile into a lower bound on
the complexity of the distance, uniformly at large precisions.
Fiedler–Stull (2408.00889), proof of Theorem 31. -/
private theorem fs2408_distance_of_conditional (A : Set ℕ) (x y : PlanePoint)
    (hc4 : PinnedConditionC4 A x y) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      pinnedDistancePrecisionProfile A y r -
        (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) -
        δ * r ≤
      (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  obtain ⟨C4, hC4', Rretain, hRetain⟩ := hc4
  obtain ⟨cp, hcp, hPay⟩ :=
    precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide) B
  obtain ⟨Rlog, hLog⟩ :=
    eventually_logarithmic_precision_bound (C4 + cp) δ hδ
  refine ⟨max Rretain Rlog, ?_⟩
  intro r hr
  let X : ℕ → ℝ := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  have hretain := hRetain r ((le_max_left _ _).trans hr)
  have hlog := hLog r ((le_max_right _ _).trans hr)
  have hpay := hPay y (euclideanOne (dist x y)) r r
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  have hextra : 0 ≤ cp * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hcp hl
  set K := (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
    (euclideanOne (dist x y)) (dyadicRadius r) : ℝ)
  change F r - X r - δ * r ≤ K
  dsimp only [X, B, F] at hpay ⊢
  dsimp only [pinnedDistancePrecisionProfile] at hretain ⊢
  linarith only [hretain, hlog, hpay, hextra]

/-- Optimise the two lower bounds furnished by the partition invariant
and the lower profile strip. The chosen error budgets absorb the
coarse-scale constants and the linear losses in Theorem 31. -/
private theorem fs2408_distance_rate_of_partition (F X : ℕ → ℝ) (r L Dc : ℕ)
    {σ ρ ε γ c₀ K : ℝ} (hρ0 : 0 ≤ ρ) (hρσ : ρ ≤ σ) (hε : 0 < ε)
    (hc₀ : 0 ≤ c₀)
    (hInv : SigmaPartitionInvariant X F σ (ε / 400) ρ Dc L r)
    (hKX : F r - X r - ε / 8 * r ≤ K)
    (hFr : (σ - γ) * (r : ℝ) - c₀ ≤ F r)
    (hconst : (Dc : ℝ) + L + c₀ ≤ ε / 8 * r)
    (hγr : γ * (r : ℝ) ≤ ε / 8 * r) :
    (fs2408Beta σ ρ - ε) * r ≤ K := by
  obtain ⟨L', Y, -, -, hY1, hY2, hXr⟩ := hInv
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hεr : 0 ≤ ε * (r : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg r)
  have hfirst : σ * L' + ρ * ((r : ℝ) - L') - ε * r ≤ K := by
    nlinarith only [hY1, hY2, hKX, hconst, hc₀, hεr]
  have hsecond : σ * r - L' - ε * r ≤ K := by
    nlinarith only [hXr, hKX, hFr, hconst, hγr, hL0, hεr]
  have hopt := fs2408Beta_le_max (L := L') (r := (r : ℝ)) hρ0 hρσ
  rw [sub_mul]
  rcases le_total (σ * L' + ρ * ((r : ℝ) - L')) (σ * r - L') with h | h
  · rw [max_eq_right h] at hopt
    linarith only [hopt, hsecond]
  · rw [max_eq_left h] at hopt
    linarith only [hopt, hfirst]

/-- Fiedler–Stull (2408.00889v2), Theorem 31, with the slack `ξ` of Lemma 27.
Under the same pointwise hypotheses as `fiedlerStull2408Theorem31` (distinct
`x, y`, fixed oracle `A`, `0 < σ ≤ 1`, `σ < dim^A x`, `σ ≤ dim^A y`,
`Dim^A x, Dim^A y ≤ D`, and conditions (C2), (C3), (C4)), fix
`0 < ξ ≤ (c - cmin)/2`, where `c = fs2408C σ D` and
`cmin = fs2408Cmin σ D`. This range preserves a positive margin for the
projection estimate of Theorem 11. For every `ε > 0` there is `R : ℕ`
such that for every natural `r ≥ R`,
`K^{A,x}_r(|x - y|) ≥ (β(g(c - ξ)) - ε) r` at dyadic radius `2⁻ʳ`.
The subsequent theorem removes the slack by continuity. -/
theorem fiedlerStull2408_theorem31_slack (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdimx : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal σ ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D)
    {ξ : ℝ} (hξ : 0 < ξ) (hξgap : 2 * ξ ≤ fs2408C σ D - fs2408Cmin σ D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (fs2408Beta σ (fs2408Growth σ D (fs2408C σ D - ξ)) - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  have hσD : σ < D := fs2408_sigma_lt_D hdimx hDimx
  obtain ⟨hcmin0, -⟩ := fs2408Cmin_lt_C hσ hσ1 hσD
  obtain ⟨-, hchalf⟩ := fs2408C_bounds hσ hσ1 hσD
  let cs := fs2408C σ D - ξ
  have hcs0 : 0 ≤ cs := by dsimp only [cs]; linarith only [hξgap, hξ, hcmin0]
  have hcs_half : cs ≤ 1 / 2 := by dsimp only [cs]; linarith only [hchalf, hξ]
  let ρ := fs2408Growth σ D cs
  obtain ⟨hρ0, hρσ⟩ := fs2408Growth_bounds hσ hσ1 hσD hcs0 hcs_half
  let δ : ℝ := ε / 400
  have hδ : 0 < δ := by positivity
  obtain ⟨L, Dc, hPart⟩ := fs2408_conditional_partition A x y hxy hσ hσ1 hc2 hc4 hC4
    hdimx hDimx hdimy hDimy hξ hξgap δ hδ
  set γ := min (ε / 8) (σ / 2) with hγdef
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hγε : γ ≤ ε / 8 := min_le_left _ _
  have hγσ : γ < σ := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hσ])
  obtain ⟨c₀, hc₀, hstrip⟩ := fiedlerStull_profile_strips A y hγ hγσ hσD.le hdimy hDimy
  obtain ⟨Rpay, hPay⟩ := fs2408_distance_of_conditional A x y hc4 (ε / 8) (by positivity)
  obtain ⟨S, hS⟩ := exists_nat_gt (((Dc : ℝ) + L + c₀) / (ε / 8))
  refine ⟨max (S + 1) Rpay, ?_⟩
  intro r hr
  have hrS : (S : ℝ) ≤ r := by exact_mod_cast (show S ≤ r by omega)
  have hconst : (Dc : ℝ) + L + c₀ ≤ ε / 8 * r := by
    have h := (div_lt_iff₀ (show (0 : ℝ) < ε / 8 by positivity)).mp (hS.trans_le hrS)
    linarith only [h]
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let X : ℕ → ℝ := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  have hInv : SigmaPartitionInvariant X F σ (ε / 400) ρ Dc L r := hPart r
  have hγr : γ * (r : ℝ) ≤ ε / 8 * r :=
    mul_le_mul_of_nonneg_right hγε (Nat.cast_nonneg r)
  change (fs2408Beta σ ρ - ε) * r ≤ _
  exact fs2408_distance_rate_of_partition F X r L Dc hρ0.le hρσ hε hc₀ hInv
    (hPay r ((le_max_right _ _).trans hr)) (hstrip r).1 hconst hγr

/-- **Fiedler–Stull (2408.00889v2), Theorem 31, eventual finite-precision form.**
For fixed distinct points `x, y`, oracle `A`, `0 < σ ≤ 1`, `σ < dim^A x`,
`σ ≤ dim^A y` and `Dim^A x, Dim^A y ≤ D`, assume (C2), (C3)
(`PinnedConditionC4`) and (C4) of the paper. For every `ε > 0` there is
`R : ℕ` such that for every natural `r ≥ R`, at radius `2⁻ʳ`,

  K^{A,x}_r(|x - y|) ≥ (β(g(c)) - ε) r,

where `fs2408Bound σ D = β(g(c))`; `fs2408Bound_closed` gives the printed formula
`σ (1 - (αD - σ(D + α - σ))/((σ + 1)(αD - σ²) - σ²(α + D - 2σ)))`.

The printed theorem is a lower effective-dimension statement for `0 < σ < 1`,
both lower dimensions strictly greater than `σ`, and `D` equal to their
maximum upper dimension. This form extends that parameter domain to `σ = 1`,
equality in the target's lower dimension, and any common upper bound `D`.
The strict pin lower bound is retained. The reconstruction lemmas accept
`σ ≤ 1`, the target profile strips use slopes strictly below `σ` with
arbitrarily small loss, and the upper strips and projection estimates need
only the common upper bound. The slack argument and continuity therefore
establish the displayed bound on this extended domain. -/
theorem fiedlerStull2408Theorem31 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc4 : PinnedConditionC4 A x y)
    (hC4 : FiedlerStull2408C4 A σ x y)
    (hdimx : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal σ ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (fs2408Bound σ D - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  have hσD : σ < D := fs2408_sigma_lt_D hdimx hDimx
  let f : ℝ → ℝ := fun ξ => fs2408Beta σ (fs2408Growth σ D (fs2408C σ D - ξ))
  have hcont : ContinuousAt f 0 := fs2408_bound_continuousAt hσ hσ1 hσD
  have hf0 : f 0 = fs2408Bound σ D := by
    simp only [f, sub_zero, fs2408Growth_C hσ hσ1 hσD, fs2408Bound]
  have hlt : f 0 - ε / 2 < f 0 := by linarith
  have hpre : f ⁻¹' Set.Ioi (f 0 - ε / 2) ∈ nhds (0 : ℝ) := hcont (Ioi_mem_nhds hlt)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hgap : 0 < fs2408C σ D - fs2408Cmin σ D := by
    have := (fs2408Cmin_lt_C hσ hσ1 hσD).2; linarith
  set ξ := min (η / 2) ((fs2408C σ D - fs2408Cmin σ D) / 2) with hξdef
  have hξ : 0 < ξ := lt_min (by positivity) (by positivity)
  have hξgap : 2 * ξ ≤ fs2408C σ D - fs2408Cmin σ D := by
    have := min_le_right (η / 2) ((fs2408C σ D - fs2408Cmin σ D) / 2); linarith
  have hξball : ξ ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ]
    have := min_le_left (η / 2) ((fs2408C σ D - fs2408Cmin σ D) / 2); linarith
  have hfξ : f 0 - ε / 2 < f ξ := hball hξball
  obtain ⟨R, hR⟩ := fiedlerStull2408_theorem31_slack A x y hxy hσ hσ1 hc2 hc4 hC4 hdimx hDimx
    hdimy hDimy hξ hξgap (ε / 2) (by positivity)
  refine ⟨R, fun r hr => ?_⟩
  have h := hR r hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [← hf0]
  have hcoef : f 0 - ε ≤ f ξ - ε / 2 := by linarith
  exact (mul_le_mul_of_nonneg_right hcoef hr0).trans h

end

end Kolmogorov.PointToSet
