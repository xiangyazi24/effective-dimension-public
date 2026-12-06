/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma31
import EffectiveDimension.Distance.FiedlerStullTealPartition
import EffectiveDimension.Distance.FiedlerStullTheorem32Algebra
import EffectiveDimension.Distance.FiedlerStullTheorem43
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Projections.ConditionalOracleSimulation
import EffectiveDimension.Projections.RadialOracleRetention

/-!
# Fiedler–Stull (2309.11701), Theorem 32, corrected form

Let `1 < d ≤ dim^A x, dim^A y` and `Dim^A x, Dim^A y ≤ D ≤ 2`, with `d, D`
any common lower and upper bounds satisfying these inequalities. For the
fixed direction `e = (y - x)/|y - x|`, assume the repository's `PinnedConditionC2`
(the paper's (C2), the two-sided estimate `K^{A,x}_r(e) = r + O(log₂(r+2)+1)`:
there exists one real `C ≥ 0`, chosen for the fixed `A, x, y` before `r`, such
that `|K^{A,x}_r(e) - r| ≤ C log₂(r+2) + C` for every natural precision `r`,
including zero; this is not literal algorithmic randomness), `PinnedConditionC4`
(pin-only retention `K^A_r(y) ≤ K^{A,x}_r(y) + O(log r)` eventually), and
`PinnedConditionC5 A e y` (the paper's (C4), the two-sided finite-condition
mixed-precision estimate `K^A_{r,r}(e | y) = r + o(r)`: for every real
`ε > 0` there exists a natural threshold `R` such that for every natural
`r ≥ R`, `|K^A_{r,r}(e | y) - r| ≤ ε r`. Both the output direction and the
condition point are at precision `r`; the oracle is `A`, not the point-oracle
join with `y`). The printed Theorem 32 already includes
an additional oracle `B` in (C3): `K^A_r(y) ≤ K^{A,x,B}_r(y) + O(log r)`.
Repository C4 is its pin-only specialization (empty additional oracle,
up to fixed simulation costs), and follows from the printed (C3) by
oracle monotonicity. The corrected pin-only bound is

  `dim^{A,x} |x - y| ≥ β(min{1, ρ})`,
  `ρ = d(2D - d - 1)/(D² + D - Dd - 1)`.

The export `fiedlerStullTheorem32` states the corresponding eventual
precision-complexity inequality. The export `fiedlerStull_theorem32_pair_oracle`
supplies the general two-bound estimate relative to a Turing extension `Z`
of `(A,x)` that retains `y`, in particular for `Z = (A,x,B)` as in the
printed (C3). Write `β(q) = (d(1 - q) + q)/(2 - q)`;
for the admissible capped rate `q = min(1, ρ)` it is the minimum over the
yellow length `0 ≤ L ≤ r` of `max{d r - L, L + q(r - L)}/r` for `r > 0`
(the paper's (28)–(29)). The closed expression (29) applies in the
unsaturated regime; the capped rate is used throughout.

The proof uses an integer terminal-suffix construction corresponding to §4.3
(`fiedlerStull_tealPartition_sum`). Yellow pieces `[a, b]` have at most
doubling ratio `b ≤ 2a` (Stull, Corollary 25). When the no-yellow-suffix
guard holds, the teal selector takes the least integer `a` such that both
suffix inequalities motivated by (10)–(11) hold at every integer `s ∈ [a,b]`;
either `a = 0` or one inequality fails at `a - 1`. It is not a claim about
exact crossings of the paper's continuous interpolation. Teal reconstruction
uses Lemma 31 via Theorem 16.

With `F(u) = K^A_u(y)`, `c = fiedlerStullC d D`, and
`g(t) = fiedlerStullGrowth d D t`, the endpoint ratio from Lemma 26 is
`a ≥ (c - κ)b` for sufficiently large `b`, for the stated positive slack `κ`
within the projection-ratio gap. The local teal profile estimate, for each
positive error parameter `δ` and sufficiently large `b`, is

  `F(b) - F(a) ≥ min(1, g(c - κ)) * (b - a) - δ * b`.

The cap and linear error are essential to the stated discrete estimate.
The partition sum and the all-yellow suffix bound absorb the linear errors;
then `κ → 0` by continuity (`fiedlerStull_bound_continuousAt`).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open Filter

noncomputable section

/-- Fiedler–Stull (2309.11701), Lemma 26 and Theorem 32: two-sided linear
strips for the profile of `y`, valid at every precision. -/
theorem fiedlerStull_profile_strips (A : Set ℕ) (y : PlanePoint) {d D γ : ℝ}
    (hγ : 0 < γ) (hγd : γ < d) (hdD : d ≤ D)
    (hdim : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ u : ℕ,
      (d - γ) * (u : ℝ) - c₀ ≤ pinnedDistancePrecisionProfile A y u ∧
      pinnedDistancePrecisionProfile A y u ≤ (D + γ) * (u : ℝ) + c₀ := by
  have hd0 : 0 < d := lt_trans hγ hγd
  have hlt : ENNReal.ofReal (d - γ) < (staticPointDimensions (euclideanPresentation 2) A y).1 :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hd0).mpr (by linarith)) hdim
  obtain ⟨N₁, hN₁⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    hlt
  have hup : (staticPointDimensions (euclideanPresentation 2) A y).2 <
      ENNReal.ofReal (D + γ) := by
    refine lt_of_le_of_lt hDim ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (precisionDyadic_eventually_le_of_upperDimension_lt (euclideanPresentation 2) A y hup)
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  have hF0 : 0 ≤ pinnedDistancePrecisionProfile A y 0 := by
    unfold pinnedDistancePrecisionProfile; positivity
  have hlogN : 0 ≤ Real.logb 2 ((N₂ : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N₂])
  let c₀ : ℝ := d * N₁ + (pinnedDistancePrecisionProfile A y 0 + 2 * N₂ +
    CG * Real.logb 2 ((N₂ : ℝ) + 2) + CG)
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  refine ⟨c₀, hc₀, fun u => ⟨?_, ?_⟩⟩
  · have hFu : 0 ≤ pinnedDistancePrecisionProfile A y u := by
      unfold pinnedDistancePrecisionProfile; positivity
    rcases le_or_gt N₁ u with hu | hu
    · have := hN₁ u hu
      change (d - γ) * (u : ℝ) ≤ pinnedDistancePrecisionProfile A y u at this
      linarith
    · have huR : (u : ℝ) ≤ N₁ := by exact_mod_cast hu.le
      have : (d - γ) * (u : ℝ) ≤ d * N₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) u]
      have : 0 ≤ pinnedDistancePrecisionProfile A y 0 + 2 * N₂ +
          CG * Real.logb 2 ((N₂ : ℝ) + 2) + CG := by positivity
      dsimp only [c₀]; linarith
  · have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    rcases le_or_gt N₂ u with hu | hu
    · have := hN₂ u hu
      change pinnedDistancePrecisionProfile A y u ≤ (D + γ) * (u : ℝ) at this
      linarith
    · have hg := hG 0 u (Nat.zero_le u)
      change pinnedDistancePrecisionProfile A y u - pinnedDistancePrecisionProfile A y 0 ≤ _
        at hg
      have huR : (u : ℝ) ≤ N₂ := by exact_mod_cast hu.le
      have hlog : Real.logb 2 ((u : ℝ) + 2) ≤ Real.logb 2 ((N₂ : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left hlog hCG
      have hDu : 0 ≤ (D + γ) * (u : ℝ) := mul_nonneg (by linarith) hu0
      dsimp only [c₀]
      have : 0 ≤ d * (N₁ : ℝ) := by positivity
      linarith

-- The conditional profile abbreviates the existing mixed-precision complexity.
private abbrev fs32ConditionalProfile (B : Set ℕ) (y : PlanePoint) (z : ℝ)
    (r u : ℕ) : ℝ :=
  (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
    B y (euclideanOne z) u r : ℝ)

-- The endpoint ratio from Lemma 26 uses the two strips for y.
private theorem fs32_teal_endpoint_ratio (A : Set ℕ) (y : PlanePoint)
    {d D κ : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hκ : 0 < κ)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∃ R : ℕ, ∀ a b : ℕ, R ≤ b →
      pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y a + fiedlerStullTheorem16Gain d D b a →
      (fiedlerStullC d D - κ) * (b : ℝ) ≤ a := by
  obtain ⟨γ₀, hγ₀, h26⟩ := fiedlerStull_lemma26_algebra hd hdD hκ
  let γ := min γ₀ (d / 2)
  have hγ : 0 < γ := lt_min hγ₀ (by linarith only [hd])
  have hγγ₀ : γ ≤ γ₀ := min_le_left _ _
  have hγd : γ < d := (min_le_right _ _).trans_lt (by linarith only [hd])
  obtain ⟨c₀, hc₀, hstrip⟩ := fiedlerStull_profile_strips A y hγ hγd hdD hdimy hDimy
  obtain ⟨B₀, hB₀⟩ := h26 c₀ hc₀
  refine ⟨⌈B₀⌉₊, ?_⟩
  intro a b hb hcond
  have hbR : B₀ ≤ (b : ℝ) := (Nat.le_ceil B₀).trans (by exact_mod_cast hb)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hFa := (hstrip a).2
  have hFb := (hstrip b).1
  have h1 := mul_le_mul_of_nonneg_right
    (add_le_add_left hγγ₀ D) ha0
  have h2 := mul_le_mul_of_nonneg_right
    (sub_le_sub_left hγγ₀ d) hb0
  exact hB₀ a b _ _ ha0 hbR (by linarith only [hFa, h1])
    (by linarith only [hFb, h2]) hcond

/-- Fiedler–Stull (2309.11701), Lemma 26 and Lemma 31: transfer the endpoint
ratio and the gap inequality to the displayed scalar margin inequality.
The coefficient `μ = (2 + d * (2 - D)) * κ` is positive when the caller
additionally assumes `0 < κ`; this helper itself does not assume that. -/
private theorem fs32_teal_margin {d D κ : ℝ} (hd : 1 < d) (hD2 : D ≤ 2)
    (hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D)
    {a b : ℕ} (hratio : (fiedlerStullC d D - κ) * (b : ℝ) ≤ a) :
    d * (2 - D) * ((b : ℝ) - a) + ((2 + d * (2 - D)) * κ) * b ≤ 2 * a := by
  have h2D : 0 ≤ d * (2 - D) :=
    mul_nonneg (by linarith only [hd]) (sub_nonneg.mpr hD2)
  have hden : 0 < 2 + d * (2 - D) := by linarith only [h2D]
  have hc₂eq : (2 + d * (2 - D)) * fiedlerStullC2 d D = d * (2 - D) := by
    rw [fiedlerStullC2, mul_comm, div_mul_cancel₀ _ hden.ne']
  have h3 : fiedlerStullC2 d D + κ ≤ fiedlerStullC d D - κ := by
    linarith only [hκgap]
  have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) b)
  have h5 := mul_le_mul_of_nonneg_left (h4.trans hratio) hden.le
  have h6 : (2 + d * (2 - D)) * ((fiedlerStullC2 d D + κ) * (b : ℝ)) =
      d * (2 - D) * b + ((2 + d * (2 - D)) * κ) * b := by
    linear_combination (b : ℝ) * hc₂eq
  rw [h6] at h5
  linarith only [h5]

/-- Integer-profile ingredient of Fiedler–Stull (2309.11701), Lemma 28
(cf. (15)): failure of at least one terminal-suffix inequality at the
predecessor `a - 1`, together with `t * b ≤ a` and the jump allowance
`F(a) - F(a - 1) ≤ δ * b`, gives the capped increment estimate
`F(b) - F(a) ≥ min(1, g(t)) * (b - a) - δ * b`, where
`g(t) = fiedlerStullGrowth d D t`. This is an unnormalized discrete profile
estimate, not the printed normalized mixed-precision self-conditional
complexity statement of Lemma 28. -/
private theorem fs32_teal_growth (F : ℕ → ℝ) {d D t δ : ℝ} {a b : ℕ}
    (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (ha : 1 ≤ a) (hab : a ≤ b)
    (hratio : t * (b : ℝ) ≤ a) (hjump : F a - F (a - 1) ≤ δ * b)
    (hprev : ¬ (F b ≤ F (a - 1) + ((b : ℝ) - ((a - 1 : ℕ) : ℝ)) ∧
      F b ≤ F (a - 1) + fiedlerStullTheorem16Gain d D b (a - 1))) :
    min 1 (fiedlerStullGrowth d D t) * ((b : ℝ) - a) - δ * b ≤ F b - F a := by
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha]; simp
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hba : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr habR
  rcases not_and_or.mp hprev with h1 | h2
  · have hρba := mul_le_mul_of_nonneg_right
      (min_le_left 1 (fiedlerStullGrowth d D t)) hba
    have hstrict := lt_of_not_ge h1
    rw [hcast] at hstrict
    linarith only [hρba, hjump, hstrict]
  · have hanti := fiedlerStull_gain_antitone (b := (b : ℝ)) hd hdD hD2
      (show ((a - 1 : ℕ) : ℝ) ≤ a by rw [hcast]; linarith)
    have h28 := fiedlerStull_lemma28_algebra hd hdD ht0 ht1 hratio habR
    have hρle := mul_le_mul_of_nonneg_right
      (min_le_right 1 (fiedlerStullGrowth d D t)) hba
    have hstrict := lt_of_not_ge h2
    unfold fiedlerStullTheorem16Gain at hstrict
    linarith only [hanti, h28, hρle, hjump, hstrict]

-- Yellow reconstruction and the ordinary profile growth bound.
private theorem fs32_yellow_step (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hD3 : PinnedDistanceD3 A x y) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ r a b : ℕ, R ≤ b → b ≤ r → a < b → b ≤ 2 * a →
      (∀ s, a ≤ s → s ≤ b →
        pinnedDistancePrecisionProfile A y a - a ≤ pinnedDistancePrecisionProfile A y s - s) →
      fs32ConditionalProfile (oracleJoin A (pointOracle x)) y (dist x y) r b ≤
        fs32ConditionalProfile (oracleJoin A (pointOracle x)) y (dist x y) r a +
          (pinnedDistancePrecisionProfile A y b - pinnedDistancePrecisionProfile A y a) -
          ((b : ℝ) - a) + δ * b ∧
      pinnedDistancePrecisionProfile A y b - pinnedDistancePrecisionProfile A y a ≤
        2 * ((b : ℝ) - a) + δ * b := by
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let X := fs32ConditionalProfile B y (dist x y)
  obtain ⟨RY, hY⟩ := fiedlerStullYellowReconstruction A x y hxy hD3 (δ / 2) (by positivity)
  obtain ⟨cch, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  let cE : ℝ := (oracleComplexity B [] : ℝ)
  obtain ⟨N₁, hN₁⟩ := pinnedLemma31LogAbsorption_proved CG (CG + 2) δ hCG
    (by positivity) hδ
  obtain ⟨N₂, hN₂⟩ := pinnedLemma31LogAbsorption_proved 0 (cE + cch) (δ / 2) le_rfl
    (by positivity) (by positivity)
  refine ⟨max RY (max N₁ N₂), ?_⟩
  intro r a b hb hbr hab hba hφ
  have hRY : RY ≤ b := le_of_max_le_left hb
  have hN1 : N₁ ≤ b := le_of_max_le_left (le_of_max_le_right hb)
  have hN2 : N₂ ≤ b := le_of_max_le_right (le_of_max_le_right hb)
  have hyel : PinnedDistanceYellowInterval F a b :=
    ⟨hab.le, fun s hs hs' => by have := hφ s hs hs'; linarith only [this]⟩
  obtain ⟨M, hdec, hM⟩ := hY a b hab.le hba hRY hyel
  have hstep := hChain y (dist x y) a b r M [] hbr hdec
  have hstepR : X r b ≤ X r a + M + cE + cch := by
    dsimp only [X, fs32ConditionalProfile, cE]
    exact_mod_cast hstep
  have habs := hN₂ b hN2
  simp only [zero_mul, zero_add] at habs
  have habs1 := hN₁ b hN1
  have hg := hG a b hab.le
  change F b - F a ≤ 2 * ((b : ℝ) - a) + CG * Real.logb 2 ((b : ℝ) + 2) + CG at hg
  change (M : ℝ) ≤ (F b - b) - (F a - a) + δ / 2 * b at hM
  change X r b ≤ X r a + (F b - F a) - ((b : ℝ) - a) + δ * b ∧
    F b - F a ≤ 2 * ((b : ℝ) - a) + δ * b
  exact ⟨by linarith only [hstepR, habs, hM], by linarith only [hg, habs1]⟩

-- Uniform control of the single integer step at the left endpoint.
private theorem fs32_profile_predecessor (A : Set ℕ) (y : PlanePoint)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ a b : ℕ, R ≤ b → 1 ≤ a → a ≤ b →
      pinnedDistancePrecisionProfile A y a - pinnedDistancePrecisionProfile A y (a - 1) ≤ δ * b := by
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨N, hN⟩ := pinnedLemma31LogAbsorption_proved CG (CG + 2) δ hCG
    (by positivity) hδ
  refine ⟨N, ?_⟩
  intro a b hb ha hab
  have hg := hG (a - 1) a (Nat.sub_le a 1)
  change pinnedDistancePrecisionProfile A y a - pinnedDistancePrecisionProfile A y (a - 1) ≤
    2 * ((a : ℝ) - ((a - 1 : ℕ) : ℝ)) + CG * Real.logb 2 ((a : ℝ) + 2) + CG at hg
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha]; simp
  rw [hcast] at hg
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlog : Real.logb 2 ((a : ℝ) + 2) ≤ Real.logb 2 ((b : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [habR])
  have hmul := mul_le_mul_of_nonneg_left hlog hCG
  have habs := hN b hb
  linarith only [hg, hmul, habs]

-- Uniform scale and margin estimates for selected teal intervals.
private theorem fs32_teal_scales (A : Set ℕ) (y : PlanePoint) {d D κ : ℝ}
    (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2) (hκ : 0 < κ)
    (hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∃ R : ℕ, ∀ a b : ℕ, R ≤ b →
      pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y a + fiedlerStullTheorem16Gain d D b a →
      2 ≤ a ∧ 2 ≤ b ∧ (fiedlerStullC d D - κ) * (b : ℝ) ≤ a ∧
      b ≤ ⌈1 / (fiedlerStullC d D - κ)⌉₊ * a ∧
      d * (2 - D) * ((b : ℝ) - a) + ((2 + d * (2 - D)) * κ) * b ≤ 2 * a := by
  let t := fiedlerStullC d D - κ
  have hc₂0 := fiedlerStullC2_nonneg hd hD2
  have ht0 : 0 < t := by
    dsimp only [t]
    linarith only [hc₂0, hκgap, hκ]
  obtain ⟨R, hR⟩ := fs32_teal_endpoint_ratio A y hd hdD hκ hdimy hDimy
  refine ⟨max R (max ⌈2 / t⌉₊ 2), ?_⟩
  intro a b hb hcond
  have hRb : R ≤ b := le_of_max_le_left hb
  have hNb : ⌈2 / t⌉₊ ≤ b := le_of_max_le_left (le_of_max_le_right hb)
  have hb2 : 2 ≤ b := le_of_max_le_right (le_of_max_le_right hb)
  have hr : t * (b : ℝ) ≤ a := hR a b hRb hcond
  have htb : 2 ≤ t * (b : ℝ) := by
    have hc : 2 / t ≤ (b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNb)
    have hh := (div_le_iff₀ ht0).mp hc
    rwa [mul_comm] at hh
  have ha2 : 2 ≤ a := by
    exact_mod_cast (htb.trans hr)
  have hbC : b ≤ ⌈1 / t⌉₊ * a := by
    have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hC : 1 / t ≤ (⌈1 / t⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (b : ℝ) ≤ (⌈1 / t⌉₊ : ℝ) * a := by
      calc
        (b : ℝ) = 1 / t * (t * b) := by field_simp [ht0.ne']
        _ ≤ 1 / t * a := mul_le_mul_of_nonneg_left hr (by positivity)
        _ ≤ (⌈1 / t⌉₊ : ℝ) * a := mul_le_mul_of_nonneg_right hC haR
    exact_mod_cast h1
  exact ⟨ha2, hb2, hr, hbC, fs32_teal_margin hd hD2 hκgap hr⟩

-- The reconstruction half of a teal step uses Lemma 31 and pays its advice.
private theorem fs32_teal_reconstruction (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (C₀ : ℕ) (μ : ℝ) (hμ : 0 < μ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ r a b : ℕ, R ≤ b → b ≤ r → 1 ≤ a → a < b → b ≤ C₀ * a →
      d * (2 - D) * ((b : ℝ) - a) + μ * b ≤ 2 * a →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y s + ((b : ℝ) - s) ∧
        pinnedDistancePrecisionProfile A y b ≤
          pinnedDistancePrecisionProfile A y s + fiedlerStullTheorem16Gain d D b s) →
      fs32ConditionalProfile (oracleJoin A (pointOracle x)) y (dist x y) r b ≤
        fs32ConditionalProfile (oracleJoin A (pointOracle x)) y (dist x y) r a + δ * b := by
  let B := oracleJoin A (pointOracle x)
  let X := fs32ConditionalProfile B y (dist x y)
  obtain ⟨RT, hT⟩ := fiedlerStullLemma31 A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx C₀ μ hμ
    (δ / 2) (by positivity)
  obtain ⟨cch, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  obtain ⟨N, hN⟩ := pinnedLemma31LogAbsorption_proved 0 (cch : ℝ) (δ / 2) le_rfl
    (Nat.cast_nonneg _) (by positivity)
  refine ⟨max RT N, ?_⟩
  intro r a b hb hbr ha hab hbC hmarg hGs
  obtain ⟨σ, M, hdec, hM⟩ := hT a b ha hab hbC (le_of_max_le_left hb) hmarg
    (fun s hs hs' => (hGs s hs hs').1) (fun s hs hs' => (hGs s hs hs').2)
  have hstep := hChain y (dist x y) a b r M σ hbr hdec
  have hstepR : X r b ≤ X r a + M + (oracleComplexity B σ : ℝ) + cch := by
    dsimp only [X, fs32ConditionalProfile]
    exact_mod_cast hstep
  have habs := hN b (le_of_max_le_right hb)
  simp only [zero_mul, zero_add] at habs
  change X r b ≤ X r a + δ * b
  linarith only [hstepR, hM, habs]

-- Combine the two halves of the selected teal step.
private theorem fs32_teal_step (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D)
    {κ : ℝ} (hκ : 0 < κ) (hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ r a b : ℕ, R ≤ b → b ≤ r → a ≤ (b + 1) / 2 →
      (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y s + ((b : ℝ) - s) ∧
        pinnedDistancePrecisionProfile A y b ≤
          pinnedDistancePrecisionProfile A y s + fiedlerStullTheorem16Gain d D b s) →
      (a = 0 ∨ ¬ (pinnedDistancePrecisionProfile A y b ≤
        pinnedDistancePrecisionProfile A y (a - 1) + ((b : ℝ) - ((a - 1 : ℕ) : ℝ)) ∧
        pinnedDistancePrecisionProfile A y b ≤ pinnedDistancePrecisionProfile A y (a - 1) +
          fiedlerStullTheorem16Gain d D b (a - 1))) →
      fs32ConditionalProfile (oracleJoin A (pointOracle x)) y (dist x y) r b ≤
        fs32ConditionalProfile (oracleJoin A (pointOracle x)) y (dist x y) r a + δ * b ∧
      min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)) * ((b : ℝ) - a) - δ * b ≤
        pinnedDistancePrecisionProfile A y b - pinnedDistancePrecisionProfile A y a := by
  let t := fiedlerStullC d D - κ
  have hc₂0 := fiedlerStullC2_nonneg hd hD2
  have hc1 := fiedlerStullC_lt_one hd hdD
  have ht0 : 0 < t := by dsimp only [t]; linarith only [hc₂0, hκgap, hκ]
  have ht1 : t < 1 := by dsimp only [t]; linarith only [hc1, hκ]
  let C₀ : ℕ := ⌈1 / t⌉₊
  let μ := (2 + d * (2 - D)) * κ
  have h2D : 0 ≤ d * (2 - D) :=
    mul_nonneg (by linarith only [hd]) (sub_nonneg.mpr hD2)
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  obtain ⟨RS, hS⟩ := fs32_teal_scales A y hd hdD hD2 hκ hκgap hdimy hDimy
  obtain ⟨RT, hT⟩ := fs32_teal_reconstruction A x y hxy hc2 hc4 hC5 hd hdD hD2
    hdimx hDimx C₀ μ hμ δ hδ
  obtain ⟨RJ, hJ⟩ := fs32_profile_predecessor A y δ hδ
  refine ⟨max RS (max RT RJ), ?_⟩
  intro r a b hb hbr ha2 hGs hprev
  have hab₀ : a ≤ b := by omega
  obtain ⟨ha2', hb2, hratio, hbC, hmarg⟩ :=
    hS a b (le_of_max_le_left hb) (hGs a le_rfl hab₀).2
  have ha1 : 1 ≤ a := by omega
  have hab : a < b := by omega
  refine ⟨hT r a b (le_of_max_le_left (le_of_max_le_right hb)) hbr ha1 hab hbC hmarg hGs, ?_⟩
  have hjump := hJ a b (le_of_max_le_right (le_of_max_le_right hb)) ha1 hab.le
  rcases hprev with hz | hn
  · omega
  · exact fs32_teal_growth (pinnedDistancePrecisionProfile A y) hd hdD hD2
      ht0.le ht1 ha1 hab.le hratio hjump hn

/-- Integer ingredient of Fiedler–Stull (2309.11701), Lemma 25:
under the no-yellow-suffix guard `hstrict`, namely `F(b) - b < F(u) - u`
for every integer `⌈b/2⌉ ≤ u < b`, both teal suffix inequalities hold for
all integers `s` in the rounded upper half `⌈b/2⌉ ≤ s ≤ b`.
The claim does not apply to an arbitrary half interval without this guard. -/
private theorem fs32_half_condition (F : ℕ → ℝ) {d D : ℝ} (hd : 1 < d)
    (hdD : d ≤ D) (b : ℕ)
    (hstrict : ∀ u, (b + 1) / 2 ≤ u → u < b → F b - b < F u - u) :
    ∀ s, (b + 1) / 2 ≤ s → s ≤ b →
      F b ≤ F s + ((b : ℝ) - s) ∧ F b ≤ F s + fiedlerStullTheorem16Gain d D b s := by
  intro s hs hsb
  have h2s : (b : ℝ) ≤ 2 * s := by
    have : b ≤ 2 * s := by omega
    exact_mod_cast this
  have hsbR : (s : ℝ) ≤ b := by exact_mod_cast hsb
  have hP1 : F b ≤ F s + ((b : ℝ) - s) := by
    rcases eq_or_lt_of_le hsb with h | h
    · subst s; simp
    · linarith only [hstrict s hs h]
  refine ⟨hP1, ?_⟩
  have hgain := fiedlerStull_lemma25_algebra hd hdD h2s hsbR
  unfold fiedlerStullTheorem16Gain
  linarith only [hP1, hgain]

/-- Fiedler–Stull (2309.11701), the conditional-profile pair underlying (28)
and its all-yellow extension in §4.5: combine the partition invariant up to
`r₁` with the all-yellow suffix `[r₁,r]`. Under the stated budget, one shared
witness `0 ≤ L' ≤ r₁` makes both `(r-r₁)+F(r₁)-L'-ε*r` and
`(r-r₁)+L'+ρ*(r₁-L')-ε*r` lower bounds for `F(r)-X(r)`.
This abstract prefix/suffix estimate does not assume maximality of `r₁` or
specialize the rates as in the later equation (35) in the proof of Lemma 35. -/
private theorem fs32_partition_pair (X F : ℕ → ℝ) {d D δ ρ Dc Λ ε : ℝ}
    {r L r₁ : ℕ} (hd : 1 < d) (hdD : d ≤ D) (hδ : 0 ≤ δ) (hL : 4 ≤ L)
    (hbase : ∀ u, u ≤ L → X u ≤ Dc ∧ ρ * u - Λ ≤ F u)
    (hY : ∀ a b, L ≤ 2 * b → b ≤ r → a < b → b ≤ 2 * a →
      (∀ s, a ≤ s → s ≤ b → F a - a ≤ F s - s) →
      X b ≤ X a + (F b - F a) - ((b : ℝ) - a) + δ * b ∧
      F b - F a ≤ 2 * ((b : ℝ) - a) + δ * b)
    (hT : ∀ a b, L ≤ 2 * b → b ≤ r → a ≤ (b + 1) / 2 →
      (∀ s, a ≤ s → s ≤ b →
        F b ≤ F s + ((b : ℝ) - s) ∧ F b ≤ F s + fiedlerStullTheorem16Gain d D b s) →
      (a = 0 ∨ ¬ (F b ≤ F (a - 1) + ((b : ℝ) - ((a - 1 : ℕ) : ℝ)) ∧
        F b ≤ F (a - 1) + fiedlerStullTheorem16Gain d D b (a - 1))) →
      X b ≤ X a + δ * b ∧ ρ * ((b : ℝ) - a) - δ * b ≤ F b - F a)
    (hLr₁ : L ≤ r₁) (hr₁r : r₁ ≤ r) (hall : FiedlerStullAllYellow F r₁ r)
    (hΛ : 0 ≤ Λ) (hbudget : Dc + Λ + 45 * δ * (r : ℝ) ≤ ε * r) :
    ∃ L' : ℝ, 0 ≤ L' ∧ L' ≤ r₁ ∧
      ((r : ℝ) - r₁) + F r₁ - L' - ε * r ≤ F r - X r ∧
      ((r : ℝ) - r₁) + L' + ρ * ((r₁ : ℝ) - L') - ε * r ≤ F r - X r := by
  let G : ℕ → ℕ → Prop := fun b s =>
    F b ≤ F s + ((b : ℝ) - s) ∧ F b ≤ F s + fiedlerStullTheorem16Gain d D b s
  have hsum := fiedlerStull_tealPartition_sum X F G r L δ ρ Dc Λ hδ hL hbase
    (fun b _ _ hstrict => fs32_half_condition F hd hdD b hstrict) hY hT r₁ hr₁r
  obtain ⟨L', Y, hL'0, hL'r, hY1, hY2, hXr⟩ := hsum
  have hchain := fiedlerStull_allYellow_sum X F L r δ hδ
    (fun a b ha hab hbr hb2 hφ => (hY a b (by omega) hbr hab hb2 hφ).1)
    hLr₁ (by omega) hall le_rfl
  have hr₁R : (r₁ : ℝ) ≤ r := by exact_mod_cast hr₁r
  have hδr₁ := mul_le_mul_of_nonneg_left hr₁R hδ
  refine ⟨L', hL'0, hL'r, ?_, ?_⟩
  · linarith only [hY1, hXr, hchain, hδr₁, hbudget, hΛ]
  · linarith only [hY2, hXr, hchain, hδr₁, hbudget]

/-- Fiedler–Stull (2309.11701), the conditional form of the two estimates
underlying (28) in Theorem 32, extended over an all-yellow suffix as in §4.5.
For each `ε > 0` there is a common threshold `R` such that if `R ≤ r₁ ≤ r`
and `FiedlerStullAllYellow F r₁ r` holds for `F(u) = K^A_u(y)`, there is a
single shared yellow-length witness `0 ≤ L' ≤ r₁` for which
`K^A_r(y) - K^{A,x}_{r,r}(y | |x - y|)` is at least both
`(r - r₁) + K^A_{r₁}(y) - L' - ε*r` and
`(r - r₁) + L' + ρ*(r₁ - L') - ε*r`, where the capped slack rate is
`ρ = min(1, fiedlerStullGrowth d D (fiedlerStullC d D - κ))`.
`fiedlerStull_theorem32_pair_oracle` transfers these bounds to the distance
under Turing domination and retention. Equation (35) in Lemma 35's proof
is a later specialization with maximality and special rates, not this
literal conditional statement. -/
theorem fiedlerStull_theorem32_pair_conditional (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D)
    {κ : ℝ} (hκ : 0 < κ) (hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r₁ r : ℕ, R ≤ r₁ → r₁ ≤ r →
      FiedlerStullAllYellow (pinnedDistancePrecisionProfile A y) r₁ r →
      ∃ L' : ℝ, 0 ≤ L' ∧ L' ≤ r₁ ∧
      ((r : ℝ) - r₁) + pinnedDistancePrecisionProfile A y r₁ - L' - ε * r ≤
        pinnedDistancePrecisionProfile A y r -
          (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
            (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ∧
      ((r : ℝ) - r₁) + L' + min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)) *
          ((r₁ : ℝ) - L') - ε * r ≤
        pinnedDistancePrecisionProfile A y r -
          (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
            (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) := by

  intro ε hε
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let X := fs32ConditionalProfile B y (dist x y)
  let δ : ℝ := ε / 400
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let ρ := min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  obtain ⟨RY, hY⟩ := fs32_yellow_step A x y hxy hC5.neg δ hδ
  obtain ⟨RT, hT⟩ := fs32_teal_step A x y hxy hc2 hc4 hC5 hd hdD hD2
    hdimx hDimx hdimy hDimy hκ hκgap δ hδ
  let L : ℕ := max 4 (2 * max RY RT)
  have hL4 : 4 ≤ L := le_max_left _ _
  have hlarge : ∀ b, L ≤ 2 * b → RY ≤ b ∧ RT ≤ b := by
    intro b hb
    have hbig : 2 * max RY RT ≤ 2 * b := (le_max_right 4 (2 * max RY RT)).trans hb
    have hmax : max RY RT ≤ b := by omega
    exact ⟨le_of_max_le_left hmax, le_of_max_le_right hmax⟩
  obtain ⟨Dc, hDc⟩ := pinnedDistance_conditional_bounded_scales B y (dist x y) L
  obtain ⟨S, hS⟩ := exists_nat_gt (((Dc : ℝ) + L) / (ε / 8))
  refine ⟨max S L, ?_⟩
  intro r₁ r hr hr₁r hall
  have hLr₁ : L ≤ r₁ := le_of_max_le_right hr
  have hrS : (S : ℝ) ≤ r := by
    exact_mod_cast ((le_of_max_le_left hr).trans hr₁r)
  have hconst : (Dc : ℝ) + L ≤ ε / 8 * r := by
    have hh := (div_lt_iff₀ (show (0 : ℝ) < ε / 8 by positivity)).mp (hS.trans_le hrS)
    linarith only [hh]
  have hδr : δ * (r : ℝ) = ε / 400 * r := rfl
  have hεr : 0 ≤ ε * (r : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg r)
  have hbudget : (Dc : ℝ) + L + 45 * δ * (r : ℝ) ≤ ε * r := by
    linarith only [hconst, hδr, hεr]
  have hbase : ∀ u, u ≤ L → X r u ≤ Dc ∧ ρ * u - (L : ℝ) ≤ F u := by
    intro u hu
    have hXu : X r u ≤ Dc := by
      dsimp only [X, fs32ConditionalProfile]
      exact_mod_cast hDc u r hu
    have huL : (u : ℝ) ≤ L := by exact_mod_cast hu
    have hρu := mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg (α := ℝ) u)
    have hFu : 0 ≤ F u := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
    exact ⟨hXu, by linarith only [huL, hρu, hFu]⟩
  exact fs32_partition_pair (X r) F hd hdD hδ.le hL4 hbase
    (fun a b hb hbr hab hba hφ => hY r a b (hlarge b hb).1 hbr hab hba hφ)
    (fun a b hb hbr ha2 hGs hprev => hT r a b (hlarge b hb).2 hbr ha2 hGs hprev)
    hLr₁ hr₁r hall (Nat.cast_nonneg L) hbudget

/-- Compatibility spelling of `OracleRetention A Z y` from
`EffectiveDimension.Projections.RadialOracleRetention`: eventually
`K^A_r(y) ≤ K^Z_r(y) + O(log r)`. This is definitionally the same predicate;
the existing `OracleRetention` API (including `OracleRetention.mono_right`)
can be used directly by definitional equality. The original definition body
is retained for the public contract. In Fiedler–Stull (2309.11701), the
printed Theorem 32, condition (C3), already uses `Z = (A, x, B)` including
the additional oracle `B`, as does §4.5. Repository `PinnedConditionC4`
is the pin-only specialization `Z = A ⊕ pointOracle x` (empty additional
oracle, up to fixed simulation costs). Retention against `(A,x,B)` implies
pin-only retention by `OracleRetention.mono_right`, since the pin oracle
is Turing-reducible to the larger join. -/
def PinnedRetains (A Z : Set ℕ) (y : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) Z y (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C

/-- Fiedler–Stull (2309.11701), Theorem 32, condition (C3), pin-only
specialization: retention by the joined pin oracle `(A,x)` is exactly the
repository's `PinnedConditionC4`. The printed (C3) uses `(A,x,B)` with an
additional oracle `B`; the pin-only condition follows from it by
`OracleRetention.mono_right`. -/
theorem pinnedRetains_iff_conditionC4 (A : Set ℕ) (x y : PlanePoint) :
    PinnedRetains A (oracleJoin A (pointOracle x)) y ↔ PinnedConditionC4 A x y := Iff.rfl

/-- Fiedler–Stull (2309.11701), the two bounds underlying (28) of Theorem 32
and the all-yellow extension used in §4.5, for any oracle `Z` Turing-computing
`(A,x)` and retaining `y` relative to `A`. With the stated pointwise hypotheses,
for each `ε > 0` a threshold `R` works for all `R ≤ r₁ ≤ r` with an all-yellow
suffix `[r₁,r]`. The same witness `0 ≤ L' ≤ r₁` gives the two lower bounds
`(r-r₁) + K^A_{r₁}(y) - L' - ε*r` and
`(r-r₁) + L' + ρ*(r₁-L') - ε*r` on `K^Z_r(|x-y|)`, with
`ρ = min(1, fiedlerStullGrowth d D (fiedlerStullC d D - κ))`.
Turing simulation gives `K^Z_{r,r}(y | |x-y|) ≤ K^{A,x}_{r,r}(y | |x-y|) + O(1)`,
with a fixed simulation constant independent of precision, not exact
monotonicity. By the condition-addition inequality and oracle retention,
`K^Z_r(|x-y|) ≥ K^A_r(y) - K^{A,x}_{r,r}(y | |x-y|) - O(log r)`;
the fixed simulation and composition costs are absorbed in the error.
This general pair supports Lemma 35, but (35) additionally specializes the
rates and the choice of the prefix endpoint. -/
theorem fiedlerStull_theorem32_pair_oracle (A Z : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z)
    (hZ : PinnedRetains A Z y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D)
    {κ : ℝ} (hκ : 0 < κ) (hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r₁ r : ℕ, R ≤ r₁ → r₁ ≤ r →
      FiedlerStullAllYellow (pinnedDistancePrecisionProfile A y) r₁ r →
      ∃ L' : ℝ, 0 ≤ L' ∧ L' ≤ r₁ ∧
      ((r : ℝ) - r₁) + pinnedDistancePrecisionProfile A y r₁ - L' - ε * r ≤
        (precisionComplexityNat (euclideanPresentation 1) Z
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) ∧
      ((r : ℝ) - r₁) + L' + min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)) *
          ((r₁ : ℝ) - L') - ε * r ≤
        (precisionComplexityNat (euclideanPresentation 1) Z
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := fiedlerStull_theorem32_pair_conditional A x y hxy hc2 hc4 hC5 hd hdD hD2
    hdimx hDimx hdimy hDimy hκ hκgap (ε / 2) (by positivity)
  obtain ⟨CZ, hCZ, RZ, hRZ⟩ := (show OracleRetention A Z y from hZ)
  obtain ⟨cp, hcp, hPay⟩ :=
    precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide) Z
  obtain ⟨cm, hMono⟩ := conditionalPrecisionComplexityNat_mono_oracle _ _ hAZ
  obtain ⟨Rlog, hLog⟩ := eventually_logarithmic_precision_bound (CZ + cp + cm) (ε / 2) (by positivity)
  refine ⟨max R₁ (max RZ Rlog), fun r₁ r hr hr₁r hall => ?_⟩
  obtain ⟨L', hL'0, hL'r, h1, h2⟩ := hR₁ r₁ r (le_of_max_le_left hr) hr₁r hall
  have hrr : max RZ Rlog ≤ r := (le_of_max_le_right hr).trans hr₁r
  have hret := hRZ r ((le_max_left _ _).trans hrr)
  have hlog := hLog r ((le_max_right _ _).trans hrr)
  have hpay := hPay y (euclideanOne (dist x y)) r r
  have hmono := hMono 2 1 (by decide) (by decide) r r y (euclideanOne (dist x y))
  have hmonoR : (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide) Z y
      (euclideanOne (dist x y)) r r : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) + cm := by
    exact_mod_cast hmono
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hextra : 0 ≤ (cp + cm) * Real.logb 2 ((r : ℝ) + 2) :=
    mul_nonneg (by positivity) hl
  have hcm : (0 : ℝ) ≤ cm := Nat.cast_nonneg cm
  have hεr : 0 ≤ ε * (r : ℝ) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    positivity
  dsimp only [pinnedDistancePrecisionProfile] at h1 h2 ⊢
  refine ⟨L', hL'0, hL'r, ?_, ?_⟩
  · linarith
  · linarith

/-- Fiedler–Stull (2309.11701), Theorem 32, the general pair underlying (28)
and its all-yellow extension in §4.5: for each `ε > 0` there is a threshold
`R` such that whenever `R ≤ r₁ ≤ r` and `[r₁,r]` is all yellow for the
profile of `y`, a shared witness `0 ≤ L' ≤ r₁` makes both
`(r-r₁) + K^A_{r₁}(y) - L' - ε*r` and
`(r-r₁) + L' + ρ*(r₁-L') - ε*r` lower bounds for `K^{A,x}_r(|x-y|)`, with
`ρ = min(1, fiedlerStullGrowth d D (fiedlerStullC d D - κ))`.
Both bounds concern complexity at precision `r`, not a separate inequality
for the increment of distance complexity between `r₁` and `r`.
Taking `r₁ = r` gives the general two-bound estimate underlying (28).
Equation (35) in the proof of Lemma 35 is a later specialized application
with a maximal-precision choice and particular rates. -/
theorem fiedlerStull_theorem32_pair (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D)
    {κ : ℝ} (hκ : 0 < κ) (hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r₁ r : ℕ, R ≤ r₁ → r₁ ≤ r →
      FiedlerStullAllYellow (pinnedDistancePrecisionProfile A y) r₁ r →
      ∃ L' : ℝ, 0 ≤ L' ∧ L' ≤ r₁ ∧
      ((r : ℝ) - r₁) + pinnedDistancePrecisionProfile A y r₁ - L' - ε * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) ∧
      ((r : ℝ) - r₁) + L' + min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)) *
          ((r₁ : ℝ) - L') - ε * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) :=
  fiedlerStull_theorem32_pair_oracle A (oracleJoin A (pointOracle x)) x y hxy
    TuringReducible.rfl hc4 hc2 hc4 hC5 hd hdD hD2 hdimx hDimx hdimy hDimy hκ hκgap

/-- Theorem 32 with the slack `κ` of Lemma 26, from `fiedlerStull_theorem32_pair`
and the optimisation over the yellow length. -/
theorem fiedlerStull_theorem32_slack (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D)
    {κ : ℝ} (hκ : 0 < κ) (hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (fiedlerStullBeta d (min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))) - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  obtain ⟨R₁, h₁⟩ := fiedlerStull_theorem32_pair A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx
    hdimy hDimy hκ hκgap (ε / 2) (by positivity)
  set ε' := min (ε / 2) (1 / 2) with hε'def
  have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'ε : ε' ≤ ε / 2 := min_le_left _ _
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨R₂, h₂⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    (b := d - ε') (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hdimy)
  refine ⟨max R₁ R₂, fun r hr => ?_⟩
  obtain ⟨L', -, -, hK1, hK2⟩ := h₁ r r (le_of_max_le_left hr) le_rfl .refl
  simp only [sub_self, zero_add] at hK1 hK2
  have hF := h₂ r (le_of_max_le_right hr)
  have hρ1 := min_le_left 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))
  have hopt := fiedlerStull_beta_le_max (d := d) (L := L') (r := (r : ℝ)) hρ1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold pinnedDistancePrecisionProfile at hK1
  rw [sub_mul]
  rcases le_total ((d : ℝ) * r - L') (L' + min 1 (fiedlerStullGrowth d D
    (fiedlerStullC d D - κ)) * ((r : ℝ) - L')) with h | h
  · rw [max_eq_right h] at hopt; nlinarith
  · rw [max_eq_left h] at hopt; nlinarith

/-- **Fiedler–Stull (2309.11701), Theorem 32, corrected eventual form.**
Under the stated direction-information and retention conditions and with
`1 < d ≤ dim^A x, dim^A y` and `Dim^A x, Dim^A y ≤ D ≤ 2`, for every `ε > 0`
there is `R` such that for all natural precisions `r ≥ R`,

  `K^{A,x}_r(|x-y|) ≥ (β(min(1, ρ)) - ε) * r`,

where `ρ = d(2D - d - 1)/(D² + D - Dd - 1)` and
`β(q) = (d(1 - q) + q)/(2 - q)`. The parameters `d,D` may be arbitrary
common lower and upper dimension bounds, not necessarily the exact extrema.
The displayed rational bound in the printed Theorem 32 has the wrong
denominator and lacks saturation. In the unsaturated regime `ρ < 1`,
`fiedlerStullBeta_closed` gives the corrected equation (29), whose denominator
is `2D² + (2 - 4d)D + d² + d - 2`. In the saturated regime `ρ ≥ 1`, the
capped coefficient is `β(1) = 1`. In particular, `fiedlerStull_observation29`
gives saturation when `D ≤ ((3 + √5)d - 1 - √5)/2`. -/
theorem fiedlerStullTheorem32 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (fiedlerStullBeta d (min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1))) - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  let f : ℝ → ℝ := fun κ =>
    fiedlerStullBeta d (min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)))
  have hcont : ContinuousAt f 0 := fiedlerStull_bound_continuousAt hd hdD
  have hf0 : f 0 = fiedlerStullBeta d (min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1))) := by
    simp only [f, sub_zero, fiedlerStullGrowth_C hd hdD]
  have hlt : f 0 - ε / 2 < f 0 := by linarith
  have hpre : f ⁻¹' Set.Ioi (f 0 - ε / 2) ∈ nhds (0 : ℝ) := hcont (Ioi_mem_nhds hlt)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hgap : 0 < fiedlerStullC d D - fiedlerStullC2 d D := by
    have := fiedlerStullC2_lt_C hd hdD hD2; linarith
  set κ := min (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκgap : 2 * κ ≤ fiedlerStullC d D - fiedlerStullC2 d D := by
    have := min_le_right (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2); linarith
  have hκball : κ ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hκ]
    have := min_le_left (η / 2) ((fiedlerStullC d D - fiedlerStullC2 d D) / 2); linarith
  have hfκ : f 0 - ε / 2 < f κ := hball hκball
  obtain ⟨R, hR⟩ := fiedlerStull_theorem32_slack A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx
    hdimy hDimy hκ hκgap (ε / 2) (by positivity)
  refine ⟨R, fun r hr => ?_⟩
  have h := hR r hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [← hf0]
  have hcoef : f 0 - ε ≤ f κ - ε / 2 := by linarith
  exact (mul_le_mul_of_nonneg_right hcoef hr0).trans h

/-- Fiedler–Stull (2309.11701), Theorem 32, (28)–(29): if `d ≤ 2` and
`ρ ≤ ρ' ≤ 1`, then `β(ρ) ≤ β(ρ')`. Monotonicity here is restricted to
the real domain `(-∞,1]`; this is not a global monotonicity statement across
the vanishing denominator at `ρ = 2`. -/
theorem fiedlerStullBeta_mono {d ρ ρ' : ℝ} (hd2 : d ≤ 2) (hρ : ρ ≤ ρ') (hρ' : ρ' ≤ 1) :
    fiedlerStullBeta d ρ ≤ fiedlerStullBeta d ρ' := by
  unfold fiedlerStullBeta
  have h1 : 0 < 2 - ρ := by linarith
  have h2 : 0 < 2 - ρ' := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr hd2)]

/-- The algebra of Corollary 33 (`D = 2`), with the cap `min {1, ·}`. -/
theorem fiedlerStull_corollary33_algebra {d : ℝ} (hd : 1 < d) (hd2 : d ≤ 2) :
    min 1 (d * (d - 4) / (d - 5)) ≤
      fiedlerStullBeta d (min 1 (d * (2 * 2 - d - 1) / (2 ^ 2 + 2 - 2 * d - 1))) := by
  have hQ : 0 < (2 : ℝ) ^ 2 + 2 - 2 * d - 1 := by nlinarith
  rcases le_or_gt 1 (d * (2 * 2 - d - 1) / (2 ^ 2 + 2 - 2 * d - 1)) with h | h
  · rw [min_eq_left h, fiedlerStullBeta_one]; exact min_le_left _ _
  · rw [min_eq_right h.le]
    refine (min_le_right _ _).trans (le_of_eq ?_)
    have hd2' : d < 2 := by
      by_contra hc
      have : d = 2 := le_antisymm hd2 (not_lt.mp hc)
      subst this; norm_num at h
    have e : (2 : ℝ) ^ 2 + 2 - 2 * d - 1 = 5 - 2 * d := by ring
    rw [e] at h ⊢
    have h52 : (5 : ℝ) - 2 * d ≠ 0 := by intro h'; linarith
    have h5 : d - 5 ≠ 0 := by intro h'; linarith
    have h2ρ : 2 - d * (2 * 2 - d - 1) / (5 - 2 * d) ≠ 0 := by linarith
    unfold fiedlerStullBeta
    rw [div_eq_div_iff h5 h2ρ]
    have hq : d * (2 * 2 - d - 1) / (5 - 2 * d) * (5 - 2 * d) = d * (2 * 2 - d - 1) :=
      div_mul_cancel₀ _ h52
    linear_combination hq

/-- The algebra of Corollary 34: the bound is at least its value `(D + 1)/(2D)`
at `d = 1`. -/
theorem fiedlerStull_corollary34_algebra {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2) :
    (D + 1) / (2 * D) ≤
      fiedlerStullBeta d (min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1))) := by
  have hD : 0 < D := by linarith
  have hQ : 0 < D ^ 2 + D - D * d - 1 := by nlinarith
  have hρ₁ : 2 / (D + 1) ≤ d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) := by
    rw [div_le_div_iff₀ (by linarith) hQ]
    have hfac : d * (2 * D - d - 1) * (D + 1) - 2 * (D ^ 2 + D - D * d - 1) =
        (d - 1) * (2 * D ^ 2 + 2 * D - 2 - (D + 1) * d) := by ring
    have : 0 ≤ (d - 1) * (2 * D ^ 2 + 2 * D - 2 - (D + 1) * d) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hρ₁1 : 2 / (D + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hmono := fiedlerStullBeta_mono (d := d) (hdD.trans hD2) (le_min hρ₁1 hρ₁)
    (min_le_left _ _)
  refine le_trans ?_ hmono
  unfold fiedlerStullBeta
  have h2 : 0 < 2 - 2 / (D + 1) := by
    have : 2 / (D + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  rw [div_le_div_iff₀ (by positivity) h2]
  have h1 : 0 ≤ 1 - 2 / (D + 1) := by linarith
  have hval : (2 - 2 / (D + 1)) * (D + 1) = 2 * D := by field_simp; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) h1]

/-- **Fiedler–Stull, Theorem 32, second part** (with Observation 29): if
`D ≤ ((3 + √5)d - 1 - √5)/2`, then `K^{A,x}_r(|x - y|) ≥ (1 - ε) r` for large `r`. -/
theorem fiedlerStullTheorem32_eq_one (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hD : D ≤ ((3 + Real.sqrt 5) * d - 1 - Real.sqrt 5) / 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (1 - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  have h := fiedlerStullTheorem32 A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx hdimy hDimy
  rwa [min_eq_left (fiedlerStull_observation29 hd hdD hD), fiedlerStullBeta_one] at h

/-- `ofReal d ≤ dim^A x` forces `d ≤ 2` in the plane. -/
private theorem fiedlerStull_le_two_of_dim {A : Set ℕ} {x : PlanePoint} {d : ℝ}
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1) :
    d ≤ 2 := by
  have h1 := euclidean_lower_relative_dimension_le_upper 2 A x
  have h2 := euclidean_upper_relative_dimension_le_ambient 2 A x
  have h : ENNReal.ofReal d ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]; exact hdimx.trans (h1.trans (by exact_mod_cast h2))
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h

/-- `Dim^A x ≤ 2` in the plane. -/
private theorem fiedlerStull_Dim_le_two (A : Set ℕ) (x : PlanePoint) :
    (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal 2 := by
  rw [ENNReal.ofReal_ofNat]
  exact_mod_cast euclidean_upper_relative_dimension_le_ambient 2 A x

/-- **Fiedler–Stull, Corollary 33**, with `min {1, ·}`: Theorem 32 at `D = 2`. -/
theorem fiedlerStullCorollary33 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d : ℝ} (hd : 1 < d)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (min 1 (d * (d - 4) / (d - 5)) - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  have hd2 := fiedlerStull_le_two_of_dim hdimx
  intro ε hε
  obtain ⟨R, hR⟩ := fiedlerStullTheorem32 A x y hxy hc2 hc4 hC5 hd hd2 le_rfl hdimx
    (fiedlerStull_Dim_le_two A x) hdimy (fiedlerStull_Dim_le_two A y) ε hε
  refine ⟨R, fun r hr => le_trans ?_ (hR r hr)⟩
  have := fiedlerStull_corollary33_algebra hd hd2
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg r)

/-- **Fiedler–Stull (2309.11701), Corollary 34**, eventual precision form:
under the stated pointwise direction-information, retention and dimension
hypotheses, for each `ε > 0` there exists `R` such that every natural
precision `r ≥ R` satisfies `K^{A,x}_r(|x-y|) ≥ ((D + 1)/(2D) - ε) * r`. -/
theorem fiedlerStullCorollary34 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ((D + 1) / (2 * D) - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  obtain ⟨R, hR⟩ := fiedlerStullTheorem32 A x y hxy hc2 hc4 hC5 hd hdD hD2 hdimx hDimx hdimy
    hDimy ε hε
  refine ⟨R, fun r hr => le_trans ?_ (hR r hr)⟩
  have := fiedlerStull_corollary34_algebra hd hdD hD2
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg r)

end

end Kolmogorov.PointToSet
