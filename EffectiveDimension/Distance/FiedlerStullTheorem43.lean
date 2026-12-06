/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma42
import EffectiveDimension.Distance.FiedlerStullGreenPartition
import EffectiveDimension.Distance.StullPinnedLemmas23and24
import EffectiveDimension.Distance.PinnedDistancePartitionInformation
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Projections.FiedlerStullRegularProjection

/-!
# Fiedler–Stull (2309.11701), Theorem 43

If the pin `x` is nearly regular (`Dim^A x - dim^A x < γ`, with `dim^A x > 1`),
`dim^A y > d_y > 1`, the direction `e = (y - x)/|y - x|` is random relative to
`(A, x)` (C2), joining `x` does not lower the complexity of `y` (C4), and
`K^A_r(e | y) = r - o(r)` (C5), then `dim^{A,x} |x - y| = 1`.

The lower bound `K^{A,x}_r(|x - y|) ≥ r - εr` comes from
`K^{A,x}_{r,r}(y | |x - y|) ≤ K^A_r(y) - r + εr`, which sums
* yellow pieces of ratio two (Stull, Corollary 25, which uses only D3), and
* long green pieces (Fiedler–Stull, Lemma 42, `fiedlerStullTealReconstruction`),

over the greedy partition of `FiedlerStullGreenPartition`. The projection
estimate (Proposition 40) is `fiedlerStullRegularProjection`, at the scale
ratio given by Lemma 41. The threshold `γ` depends only on lower bounds for
`dim^A x` and `d_y`, as in the paper.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- The yellow pieces: Stull's Corollary 25 (from D3 alone) and the
symmetry of information bound `K_{b,a}(y | y) ≤ K_b(y) - K_a(y) + O(log b)`. -/
theorem fiedlerStullYellowReconstruction (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hD3 : PinnedDistanceD3 A x y) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℕ, a ≤ b → b ≤ 2 * a → R ≤ b →
      PinnedDistanceYellowInterval (pinnedDistancePrecisionProfile A y) a b →
      ∃ M : ℕ,
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          b b a [] ≤ (M : ENat) ∧
        (M : ℝ) ≤ (pinnedDistancePrecisionProfile A y b - b) -
          (pinnedDistancePrecisionProfile A y a - a) + δ * (b : ℝ) := by
  intro δ hδ
  obtain ⟨ε, hε₀, hε₁⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
  have hε : 0 < ε := by exact_mod_cast hε₀
  obtain ⟨R₀, h25⟩ := stull_pinned_corollary25_of_D3 A x y hxy hD3 ε hε
  obtain ⟨cU, _hcU, hU⟩ := precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨R₁, hR₁⟩ := eventually_logarithmic_precision_bound cU (δ / 2) (by positivity)
  refine ⟨max R₀ R₁, ?_⟩
  intro a b hab hba hR hY
  have hdec := (h25 a b hab hba (le_trans (le_max_left _ _) hR)).1 hY
  set arg : ℝ := (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y b a : ℝ) -
    ((b : ℝ) - a) + (ε : ℝ) * b with harg
  refine ⟨⌊arg⌋₊, hdec, ?_⟩
  have hu := hU b a hab
  have hlog := hR₁ b (le_trans (le_max_right _ _) hR)
  have hyb := hY.2 b hab le_rfl
  unfold pinnedDistancePrecisionProfile at hyb ⊢
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  by_cases hneg : arg < 0
  · rw [Nat.floor_of_nonpos hneg.le]
    push_cast
    nlinarith
  · push Not at hneg
    have hfl := Nat.floor_le hneg
    nlinarith

/-- `K^{A,x}_{r,r}(y | |x - y|) ≤ K^A_r(y) - r + ζ r` eventually: the summation
in Fiedler–Stull, Theorem 43. -/
theorem fiedlerStull_conditional_full (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    (C₀ : ℕ) (hProj : FiedlerStullProjectionRow A x C₀) (θ : ℝ) (hθ : 0 < θ)
    (hC₀ : 2 ≤ θ * C₀)
    (hlowF : ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      (1 + 2 * θ) * (u : ℝ) ≤ pinnedDistancePrecisionProfile A y u) :
    ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ≤
        pinnedDistancePrecisionProfile A y r - r + ζ * (r : ℝ) := by
  intro ζ hζ
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let φ : ℕ → ℝ := fun u => F u - u
  let δ : ℝ := min (ζ / 100) (θ / 2)
  have hδ : 0 < δ := by positivity
  have hδζ : δ ≤ ζ / 100 := min_le_left _ _
  have hδθ : 2 * δ ≤ θ := by have := min_le_right (ζ / 100) (θ / 2); linarith
  have hD3 : PinnedDistanceD3 A x y := hC5.neg
  obtain ⟨RY, hY⟩ := fiedlerStullYellowReconstruction A x y hxy hD3 (δ / 2) (by positivity)
  obtain ⟨RT, hT⟩ := fiedlerStullTealReconstruction A x y hxy hc2 hc4 hC5 C₀ hProj
    (δ / 2) (by positivity)
  obtain ⟨c, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨Nlow, hNlow⟩ := hlowF
  have hF₀ : 0 ≤ F 0 := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  have hFnn : ∀ u, 0 ≤ F u := fun u => by
    dsimp [F, pinnedDistancePrecisionProfile]; positivity
  let cE : ℝ := (oracleComplexity B [] : ℝ)
  obtain ⟨N₁, hN₁⟩ := pinnedLemma31LogAbsorption_proved CG (CG + F 0 + 1) δ hCG
    (by positivity) hδ
  obtain ⟨N₂, hN₂⟩ := pinnedLemma31LogAbsorption_proved 0 (cE + c) (δ / 2) le_rfl
    (by positivity) (by positivity)
  let L : ℕ := max 4 (2 * max (max RY RT) (max (max N₁ N₂) Nlow))
  have hL4 : 4 ≤ L := le_max_left _ _
  have hLb : ∀ b, L ≤ 2 * b → max (max RY RT) (max (max N₁ N₂) Nlow) ≤ b := by
    intro b hb
    have := le_max_right 4 (2 * max (max RY RT) (max (max N₁ N₂) Nlow))
    omega
  obtain ⟨D, hD⟩ := pinnedDistance_conditional_bounded_scales B y (dist x y) L
  obtain ⟨S, hS⟩ := exists_nat_gt (((D : ℝ) + L) / (ζ / 2))
  refine ⟨S + 1, ?_⟩
  intro r hr
  let X : ℕ → ℝ := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  have hsum := fiedlerStull_greenPartition_sum X φ r L C₀ δ θ D L hδ.le hθ hδθ hC₀ hL4
    (fun u hu => by dsimp only [X]; exact_mod_cast hD u r hu)
    (by
      intro u
      dsimp only [φ]
      by_cases hu : Nlow ≤ u
      · have := hNlow u hu
        have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
        have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith
      · have hul : u ≤ L := by
          have := le_max_right 4 (2 * max (max RY RT) (max (max N₁ N₂) Nlow))
          have := le_max_right (max N₁ N₂) Nlow
          have := le_max_right (max RY RT) (max (max N₁ N₂) Nlow)
          omega
        have : (u : ℝ) ≤ L := by exact_mod_cast hul
        linarith [hFnn u])
    (by
      intro u hu
      have hNu : Nlow ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hLb u hu)
      have := hNlow u hNu
      have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      dsimp only [φ]
      nlinarith)
    (by
      intro u m hm hum
      have hN : N₁ ≤ m :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          (hLb m hm)
      have habs := hN₁ m hN
      have hg := hG 0 u (Nat.zero_le u)
      have hlogu : Real.logb 2 ((u : ℝ) + 2) ≤ Real.logb 2 ((m : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by have : (u : ℝ) ≤ m := by exact_mod_cast hum
              linarith)
      have hcl : CG * Real.logb 2 ((u : ℝ) + 2) ≤ CG * Real.logb 2 ((m : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hlogu hCG
      dsimp only [φ, F]
      change pinned28PointK A y u - pinned28PointK A y 0 ≤ _ at hg
      change pinned28PointK A y u - u ≤ u + δ * m
      push_cast at hg
      have h0 : pinned28PointK A y 0 = F 0 := rfl
      linarith)
    (by
      intro u m hm hum
      have hN : N₁ ≤ m :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          (hLb m hm)
      have habs := hN₁ m hN
      have hg := hG u (u + 1) (Nat.le_succ u)
      have hlogu : Real.logb 2 (((u + 1 : ℕ) : ℝ) + 2) ≤ Real.logb 2 ((m : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by have : ((u + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hum
              linarith)
      have hcl := mul_le_mul_of_nonneg_left hlogu hCG
      dsimp only [φ, F]
      change pinned28PointK A y (u + 1) - ((u + 1 : ℕ) : ℝ) ≤
        pinned28PointK A y u - u + δ * m
      push_cast at hg hcl ⊢
      linarith)
    (by
      intro a b hb hbr ha hab hba hφ
      have hbig := hLb b hb
      have hRY : RY ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
      have hN2 : N₂ ≤ b :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          hbig
      have hyel : PinnedDistanceYellowInterval F a b :=
        ⟨hab.le, fun s hs hs' => by have := hφ s hs hs'; dsimp only [φ] at this; linarith⟩
      obtain ⟨M, hdec, hM⟩ := hY a b hab.le hba hRY hyel
      have hstep := hChain y (dist x y) a b r M [] hbr hdec
      have hstepR : X b ≤ X a + M + cE + c := by
        dsimp only [X, cE]
        exact_mod_cast hstep
      have habs := hN₂ b hN2
      simp only [zero_mul, zero_add] at habs
      dsimp only [φ]
      change (M : ℝ) ≤ (F b - b) - (F a - a) + δ / 2 * b at hM
      linarith)
    (by
      intro a b hb hbr ha hab hba hφ
      have hbig := hLb b hb
      have hRT : RT ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
      have hN2 : N₂ ≤ b :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          hbig
      have hteal : PinnedDistanceTealInterval F a b :=
        ⟨hab.le, fun s hs hs' => by have := hφ s hs hs'; dsimp only [φ] at this; linarith⟩
      obtain ⟨σ, M, hdec, hM⟩ := hT a b ha hab hba hRT hteal
      have hstep := hChain y (dist x y) a b r M σ hbr hdec
      have hstepR : X b ≤ X a + M + (oracleComplexity B σ : ℝ) + c := by
        dsimp only [X]
        exact_mod_cast hstep
      have habs := hN₂ b hN2
      simp only [zero_mul, zero_add] at habs
      have hcE : 0 ≤ cE := Nat.cast_nonneg _
      linarith)
    r le_rfl
  have hrS : (S : ℝ) ≤ r := by exact_mod_cast (show S ≤ r by omega)
  have hconst : (D : ℝ) + L ≤ ζ / 2 * r := by
    have := (div_lt_iff₀ (show (0 : ℝ) < ζ / 2 by positivity)).mp (hS.trans_le hrS)
    linarith
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  change X r ≤ F r - r + ζ * r
  dsimp only [φ] at hsum
  nlinarith

/-- **Fiedler–Stull (2309.11701), Theorem 43.** There is `γ > 0`, depending
only on lower bounds `d₀ > 1` for `dim^A x` and `d_y > 1` for `dim^A y`, such
that if `Dim^A x - dim^A x < γ` and C2, C4 and C5 hold, then
`K^{A,x}_r(|x - y|) ≥ r - εr` for all large `r`, i.e. `dim^{A,x}|x - y| = 1`. -/
theorem fiedlerStullTheorem43 {d₀ dy : ℝ} (hd₀ : 1 < d₀) (hdy : 1 < dy) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x y : PlanePoint) (d : ℝ), x ≠ y → d₀ ≤ d →
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d + γ) →
      PinnedConditionC3 dy A y → PinnedConditionC2 A x y → PinnedConditionC4 A x y →
      PinnedConditionC5 A (pinnedRadialDirection x y) y →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (r : ℝ) - ε * r ≤
          (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
            (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  let θ : ℝ := (dy - 1) / 4
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let C₀ : ℕ := ⌈2 / θ⌉₊
  have hC₀ : 2 ≤ θ * C₀ := by
    have h := Nat.le_ceil (2 / θ)
    rw [div_le_iff₀ hθ] at h
    linarith
  obtain ⟨γ, hγ, hReg⟩ := fiedlerStullRegularProjection (2 * C₀) hd₀
  refine ⟨γ, hγ, ?_⟩
  intro A x y d hxy hd hdim hDim hc3 hc2 hc4 hc5 ε hε
  have hProj : FiedlerStullProjectionRow A x C₀ := hReg A x d hd hdim hDim
  have hlowF : ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      (1 + 2 * θ) * (u : ℝ) ≤ pinnedDistancePrecisionProfile A y u := by
    have hb : ENNReal.ofReal (1 + 2 * θ) < (staticPointDimensions (euclideanPresentation 2) A y).1 := by
      refine lt_of_lt_of_le ?_ hc3
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      dsimp [θ]
      linarith
    obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
      hb
    exact ⟨N, fun u hu => hN u hu⟩
  obtain ⟨Rc, hRc⟩ := fiedlerStull_conditional_full A x y hxy hc2 hc4 hc5 C₀ hProj θ hθ hC₀
    hlowF (ε / 2) (by positivity)
  obtain ⟨C, hC, Rretain, hRetain⟩ := hc4
  let B := oracleJoin A (pointOracle x)
  obtain ⟨c, hc, hPay⟩ :=
    precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide) B
  obtain ⟨Rlog, hLog⟩ :=
    eventually_logarithmic_precision_bound (C + c) (ε / 2) (by positivity)
  refine ⟨max Rc (max Rretain Rlog), ?_⟩
  intro r hr
  have hcond := hRc r (by omega)
  have hretain := hRetain r (by omega)
  have hlog := hLog r (by omega)
  have hpay := hPay y (euclideanOne (dist x y)) r r
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hextra : 0 ≤ c * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hc hl
  dsimp only [B] at hpay
  dsimp only [pinnedDistancePrecisionProfile] at hcond
  linarith only [hcond, hretain, hlog, hpay, hextra]

end

end Kolmogorov.PointToSet
