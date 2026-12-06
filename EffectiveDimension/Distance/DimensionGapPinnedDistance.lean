/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.SingleLossTealReconstruction
import EffectiveDimension.Distance.UnitIncrementPinnedDistance

/-!
# Fiedler–Stull (2309.11701), Theorem 43, with no margin above pin dimension one

Printed Theorem 43 asks only for a small gap `Dim^A x - dim^A x`; its proof
uses `dim^A x > d_x > 1`, and the tolerance it produces vanishes as
`d_x ↓ 1`. Here the pin has lower dimension `d ≥ 1` and upper dimension below
`d + γ`, with no margin, and the conclusion is the Lipschitz bound

  `dim^{A,x} |x - y| ≥ 1 - c γ`,   `c` depending only on `d_y`.

At `γ ↓ 0` this is the regular-pin case. The loss `c γ` is the loss of the
projection estimate (Proposition 40) for a profile whose unit-rate drawdown is
linear with slope just above `γ`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal

noncomputable section

/-- `K^{A,x}_{r,r}(y | |x - y|) ≤ K^A_r(y) - r + ζ r` eventually, for every
`ζ > 2400 ε`: the summation in Fiedler–Stull, Theorem 43, with the projection
saving known at the single loss `ε / 4`. -/
theorem fiedlerStull_conditional_of_rowAt (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    (C₀ : ℕ) (ε : ℚ) (hε : 0 < ε) (hεs : (ε : ℝ) < 1 / 16)
    (hProj : FiedlerStullProjectionRowAt A x C₀ (ε / 2 / 2)) (θ : ℝ) (hθ : 0 < θ)
    (hεθ : 48 * (ε : ℝ) < θ) (hC₀ : 2 ≤ θ * C₀)
    (hlowF : ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      (1 + 2 * θ) * (u : ℝ) ≤ pinnedDistancePrecisionProfile A y u) :
    ∀ ζ : ℝ, 2400 * (ε : ℝ) < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ≤
        pinnedDistancePrecisionProfile A y r - r + ζ * (r : ℝ) := by
  intro ζ hζε
  have hε₀ : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hζ : 0 < ζ := by linarith only [hζε, hε₀]
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let φ : ℕ → ℝ := fun u => F u - u
  let δ : ℝ := min (ζ / 100) (θ / 2)
  have hδ : 0 < δ := by positivity
  have h24 : 24 * (ε : ℝ) < δ := lt_min (by linarith only [hζε]) (by linarith only [hεθ])
  have hδζ : δ ≤ ζ / 100 := min_le_left _ _
  have hδθ : 2 * δ ≤ θ := by have := min_le_right (ζ / 100) (θ / 2); linarith
  have hD3 : PinnedDistanceD3 A x y := hC5.neg
  obtain ⟨RY, hY⟩ := fiedlerStullYellowReconstruction A x y hxy hD3 (δ / 2) (by positivity)
  obtain ⟨RT, hT⟩ := fiedlerStullTealReconstruction_of_rowAt A x y hxy hc2 hc4 hC5 C₀
    ε hε hεs hProj (δ / 2) (by linarith only [h24])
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

/-- **Fiedler–Stull (2309.11701), Theorem 43, Lipschitz form at every pin
dimension at least one.** There is `c`, depending only on `d_y > 1`, such that
if `dim^A x = d ≥ 1`, `Dim^A x < d + γ`, `dim^A y ≥ d_y`, and (C2)–(C4) hold
(direction random relative to the pin, retention of `y` against the pin and an
extra oracle, conditional direction of unit rate), then
`dim^{A,x} |x - y| ≥ 1 - c γ`. No strict margin `d > 1` is assumed. -/
theorem fiedlerStullDistance_lower_of_dimensionGap {dy : ℝ} (hdy : 1 < dy) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A B : Set ℕ) (x y : PlanePoint) (d γ : ℝ), x ≠ y → 1 ≤ d → 0 ≤ γ →
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d + γ) →
      PinnedConditionC3 dy A y → PinnedConditionC2 A x y →
      OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y →
      PinnedConditionC5 A (pinnedRadialDirection x y) y →
      ENNReal.ofReal (1 - c * γ) ≤
        (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y))).1 := by
  let β : ℝ := (dy - 1) / 4
  have hβ : 0 < β := by dsimp [β]; linarith
  let C₀ : ℕ := ⌈2 / β⌉₊
  have hC₀ : 2 ≤ β * C₀ := by
    have hceil := Nat.le_ceil (2 / β)
    rw [div_le_iff₀ hβ] at hceil
    linarith
  have hCpos : 0 < C₀ := by
    by_contra! hb
    rw [Nat.eq_zero_of_le_zero hb] at hC₀
    norm_num at hC₀
  have hCr : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hCpos
  have hCr0 : (0 : ℝ) < (C₀ : ℝ) := by linarith only [hCr]
  refine ⟨400000 * (C₀ : ℝ) * (1 + 1 / β), by positivity, ?_⟩
  intro A B x y d γ hxy hd hγ hlo hup hy hc2 hret hc5
  let J := oracleJoin A (pointOracle x)
  let w := euclideanOne (dist x y)
  change ENNReal.ofReal (1 - 400000 * (C₀ : ℝ) * (1 + 1 / β) * γ) ≤
    (staticPointDimensions (euclideanPresentation 1) J w).1
  by_cases htriv : 1 ≤ 400000 * (C₀ : ℝ) * (1 + 1 / β) * γ
  · rw [ENNReal.ofReal_of_nonpos (by linarith only [htriv])]
    exact bot_le
  push Not at htriv
  -- `g = C₀ γ` is small against `1` and against `β`.
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ, g = (C₀ : ℝ) * γ := ⟨_, rfl⟩
  have hg : 0 ≤ g := by rw [hg_def]; positivity
  have hcg : 400000 * (C₀ : ℝ) * (1 + 1 / β) * γ = 400000 * g + 400000 * g / β := by
    rw [hg_def]; ring
  have hgβ0 : 0 ≤ 400000 * g / β := by positivity
  have hg1 : 400000 * g < 1 := by linarith only [htriv, hcg, hgβ0]
  have hgβ : 400000 * g < β := by
    have h : 400000 * g / β < 1 := by linarith only [htriv, hcg, hg]
    exact (div_lt_one hβ).mp h
  have hc4 : PinnedConditionC4 A x y := OracleRetention.mono_right (oracle_joins J B) hret
  have hb : ENNReal.ofReal (1 + 2 * β) <
      (staticPointDimensions (euclideanPresentation 2) A y).1 := by
    apply lt_of_lt_of_le _ hy
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < dy)]
    dsimp [β]; linarith
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y hb
  obtain ⟨C, hCnn, S, hS⟩ := hc4
  obtain ⟨c', _, hchain⟩ :=
    precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide) J
  apply pinnedDyadicLowerDimension_of_eventual
  intro ε' hε'
  -- The loss of the projection row.
  obtain ⟨τ, hτ, hτε, hτβ, hτ1⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε' / 4800 ∧ τ ≤ β / 100 ∧ τ ≤ 1 / 100 :=
    ⟨min (ε' / 4800) (min (β / 100) (1 / 100)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, hεlow, hεtop⟩ := exists_rat_btwn (show 112 * g < 112 * g + τ by linarith only [hτ])
  have hε₀ : (0 : ℝ) < (ε : ℝ) := lt_of_le_of_lt (by positivity) hεlow
  have hε : 0 < ε := by exact_mod_cast hε₀
  have hεs : (ε : ℝ) < 1 / 16 := by linarith only [hεtop, hg1, hτ1]
  have hεβ : 48 * (ε : ℝ) < β := by linarith only [hεtop, hgβ, hτβ, hβ, hg]
  -- A drawdown slope strictly between `γ` and `ε / (112 C₀)`.
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = (ε : ℝ) / (112 * (C₀ : ℝ)) := ⟨_, rfl⟩
  have hκC : 112 * ((C₀ : ℝ) * κ) = (ε : ℝ) := by
    have hinv : (112 * (C₀ : ℝ)) * (112 * (C₀ : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    rw [hκ_def, div_eq_mul_inv]
    linear_combination (ε : ℝ) * hinv
  have hγκ : γ < κ := by
    have h : (C₀ : ℝ) * γ < (C₀ : ℝ) * κ := by linarith only [hκC, hεlow, hg_def]
    exact lt_of_mul_lt_mul_left h hCr0.le
  have hκ1 : κ ≤ (C₀ : ℝ) * κ := by
    have hκ0 : 0 ≤ κ := hγ.trans hγκ.le
    nlinarith only [hκ0, hCr]
  have hx : BoundedDrawdownProfile A x ((γ + κ) / 2) :=
    boundedDrawdownProfile_of_dimensionGap A x hd hγ (by linarith only [hγκ]) hlo hup
  have hRow : FiedlerStullProjectionRowAt A x C₀ (ε / 2 / 2) := by
    refine hx.projectionRowAt hCpos (by linarith only [hγ, hγκ])
      (by linarith only [hγκ, hκ1, hκC, hεs]) ?_
    have hmul : (C₀ : ℝ) * γ < (C₀ : ℝ) * κ := mul_lt_mul_of_pos_left hγκ hCr0
    push_cast
    linarith only [hmul, hκC]
  have hζ : 2400 * (ε : ℝ) < 2400 * (ε : ℝ) + ε' / 4 := by linarith only [hε']
  obtain ⟨R₁, hR₁⟩ := fiedlerStull_conditional_of_rowAt A x y hxy hc2
    ⟨C, hCnn, S, hS⟩ hc5 C₀ ε hε hεs hRow β hβ hεβ hC₀ ⟨N, hN⟩ _ hζ
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    (projectionScale_log_error_eventually C (C + c') (show 0 < ε' / 4 by positivity))
  refine ⟨max S (max R₁ R₂), fun r hr => ?_⟩
  have h₁ := hR₁ r (by omega)
  have h₂ := hR₂ r (by omega)
  have hs := hS r (by omega)
  have hp := hchain y w r r
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hloss : (2400 * (ε : ℝ) + ε' / 4) * (r : ℝ) ≤
      (400000 * g + 400000 * g / β + 3 * ε' / 4) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hεtop, hτε, hg, hgβ0]) hr0
  rw [hcg]
  dsimp only [w, J, pinnedDistancePrecisionProfile] at h₁ hp ⊢
  linarith only [h₁, h₂, hs, hp, hloss]

end

end Kolmogorov.PointToSet
