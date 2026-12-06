/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UnitIncrementProjection

/-!
# Projection saving for a pin with linearly bounded drawdown

Fiedler–Stull (2309.11701), Proposition 40, asks for the projection saving
`K_R(x | p_v x, v) ≤ K_R(x) - R + δ R` at every loss `δ > 0`. If the
unit-rate profile `K_n(x) - n` never falls more than `θ q` below an earlier
value, the balanced-block argument still gives the saving, at every loss
above `28 C₀ θ`. A pin of lower dimension `d ≥ 1` whose upper dimension is
below `d + γ` has drawdown `θ` for every `θ > γ`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal

/-- The unit-rate profile of the pin has drawdown at most `θ q`: eventually
in `q`, every increment up to `q` is at least its length minus `θ q`. -/
def BoundedDrawdownProfile (A : Set ℕ) (x : PlanePoint) (θ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ p : ℕ, p ≤ q →
    (q : ℝ) - p - θ * q ≤ pinnedDistancePrecisionProfile A x q -
      pinnedDistancePrecisionProfile A x p

/-- Fiedler–Stull, Proposition 40, at scale ratio `2 C₀` and at the single
loss `δ`. -/
def FiedlerStullProjectionRowAt (A : Set ℕ) (x : PlanePoint) (C₀ : ℕ) (δ : ℚ) : Prop :=
  ∀ Cdir : ℕ, ∃ N : ℕ, ∀ (R T : ℕ) (v : PlanePoint),
    N ≤ R → T ≤ R → R ≤ (2 * C₀) * T → ‖v‖ = 1 →
    (∀ u : ℕ, u ≤ T →
      (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ)) →
    stullProjectionConditionalInformation A x v R ≤
      pinnedDistancePrecisionProfile A x R - (R : ℝ) + (δ : ℝ) * (R : ℝ)

/-- A pin of lower dimension `d ≥ 1` and upper dimension below `d + γ` has
drawdown `θ` for every `θ > γ`. This is the profile hypothesis available in
Fiedler–Stull Theorem 43 without a strict margin above one. -/
theorem boundedDrawdownProfile_of_dimensionGap (A : Set ℕ) (x : PlanePoint) {d γ θ : ℝ}
    (hd : 1 ≤ d) (hγ : 0 ≤ γ) (hγθ : γ < θ)
    (hlo : (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d)
    (hup : (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d + γ)) :
    BoundedDrawdownProfile A x θ := by
  obtain ⟨η, hη, hηθ⟩ : ∃ η : ℝ, 0 < η ∧ γ + 2 * η = θ :=
    ⟨(θ - γ) / 2, by linarith, by ring⟩
  have hdpos : 0 < d := by linarith
  have hl : ENNReal.ofReal ((d + (γ - η) / 2) - (γ + η) / 2) <
      (staticPointDimensions (euclideanPresentation 2) A x).1 := by
    rw [hlo, show (d + (γ - η) / 2) - (γ + η) / 2 = d - η by ring]
    exact (ENNReal.ofReal_lt_ofReal_iff hdpos).mpr (by linarith)
  have hu : (staticPointDimensions (euclideanPresentation 2) A x).2 <
      ENNReal.ofReal ((d + (γ - η) / 2) + (γ + η) / 2) := by
    rw [show (d + (γ - η) / 2) + (γ + η) / 2 = d + γ by ring]
    exact hup
  obtain ⟨N, hN⟩ := fiedlerStull_eventually_nearLinearStrip A x hl hu
  obtain ⟨M, hM⟩ := exists_nat_gt (pinnedDistancePrecisionProfile A x N / η)
  refine ⟨max N M, ?_⟩
  intro q hq p hp
  have hqN := (le_max_left N M).trans hq
  have hqM : (M : ℝ) ≤ q := by exact_mod_cast (le_max_right N M).trans hq
  have hpr : (p : ℝ) ≤ q := by exact_mod_cast hp
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hθq : θ * (q : ℝ) = γ * q + 2 * η * q := by rw [← hηθ]; ring
  have hlq : (d - η) * (q : ℝ) ≤ pinnedDistancePrecisionProfile A x q := by
    have h := (hN q hqN).1
    rwa [show (d + (γ - η) / 2) - (γ + η) / 2 = d - η by ring] at h
  by_cases hNp : N ≤ p
  · have hup' : pinnedDistancePrecisionProfile A x p ≤ (d + γ) * (p : ℝ) := by
      have h := (hN p hNp).2
      rwa [show (d + (γ - η) / 2) + (γ + η) / 2 = d + γ by ring] at h
    have t₁ : 0 ≤ (d - 1) * ((q : ℝ) - p) :=
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hpr)
    have t₂ : 0 ≤ γ * ((q : ℝ) - p) := mul_nonneg hγ (sub_nonneg.mpr hpr)
    have t₃ : 0 ≤ η * (q : ℝ) := mul_nonneg hη.le hq0
    linarith only [hlq, hup', t₁, t₂, t₃, hθq]
  · have hm := pinnedDistancePrecisionProfile_monotone A x (le_of_not_ge hNp)
    have hcost := (div_lt_iff₀ hη).mp hM
    have t₁ : 0 ≤ (d - 1) * (q : ℝ) := mul_nonneg (sub_nonneg.mpr hd) hq0
    have t₂ : 0 ≤ γ * (q : ℝ) := mul_nonneg hγ hq0
    have t₃ : (M : ℝ) * η ≤ (q : ℝ) * η := mul_le_mul_of_nonneg_right hqM hη.le
    linarith only [hlq, hm, hcost, t₁, t₂, t₃, hθq, hp0]

/-- Finite-window projection saving at one loss for a pin with drawdown `θ₀`:
the balanced blocks of the estimate are approximately yellow with tolerance
just above `θ₀`, so every loss above `28 C₀ θ₀` is reached. -/
theorem BoundedDrawdownProfile.projectionRowAt {A : Set ℕ} {x : PlanePoint} {θ₀ : ℝ}
    (h : BoundedDrawdownProfile A x θ₀) {C₀ : ℕ} (hC₀ : 0 < C₀) {δ : ℚ}
    (hθ₀ : 0 ≤ θ₀) (hθ₀small : θ₀ < 1 / 8) (hδ : 28 * (C₀ : ℝ) * θ₀ < (δ : ℝ)) :
    FiedlerStullProjectionRowAt A x C₀ δ := by
  intro Cdir
  let C := 2 * C₀
  let m := 2 * C
  have hC : 0 < C := by dsimp [C]; omega
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hmC : (m : ℝ) = 4 * (C₀ : ℝ) := by dsimp [m, C]; push_cast; ring
  have hlt : θ₀ < min (1 / 8) ((δ : ℝ) / (7 * (m : ℝ))) := by
    refine lt_min hθ₀small ?_
    rw [lt_div_iff₀ (by positivity)]
    rw [hmC]
    linarith only [hδ]
  obtain ⟨θ, hθlow, hθtop⟩ := exists_rat_btwn hlt
  have hθ : (0 : ℝ) < (θ : ℝ) := lt_of_le_of_lt hθ₀ hθlow
  have hθq : 0 < θ := by exact_mod_cast hθ
  have hθsmall := hθtop.trans_le (min_le_left _ _)
  have hbudget := (lt_div_iff₀ (show 0 < 7 * (m : ℝ) by positivity)).mp
    (hθtop.trans_le (min_le_right _ _))
  obtain ⟨J, hJ, N, hLocal⟩ := fiedlerStull_fractionalYellowBound A x (Cdir : ℝ)
    (by positivity) 1 θ (by decide) hθq
  obtain ⟨N', hU₀⟩ := h
  have hU : ∀ q : ℕ, N' ≤ q → ∀ p : ℕ, p ≤ q →
      (q : ℝ) - p - (θ : ℝ) * q ≤ pinnedDistancePrecisionProfile A x q -
        pinnedDistancePrecisionProfile A x p := by
    intro q hq p hp
    have h₀ := hU₀ q hq p hp
    have hmul := mul_le_mul_of_nonneg_right hθlow.le (Nat.cast_nonneg (α := ℝ) q)
    linarith only [h₀, hmul]
  let a := max (N + 1) N'
  have ha₀ : N' ≤ a := le_max_right _ _
  have ha₁ : N + 1 ≤ a := le_max_left _ _
  obtain ⟨F, _, hSum⟩ := fiedlerStull_projection_sumBlocks A m J hJ
  obtain ⟨L, hL⟩ := eventually_atTop.mp (projectionScale_log_error_eventually F
    (F + (a : ℝ)) (show 0 < (δ : ℝ) - (m : ℝ) * (7 * (θ : ℝ)) by linarith only [hbudget]))
  refine ⟨max L (2 * (a + 2 * C)), ?_⟩
  intro r t v hr _ hrt hv hRand
  have hlarge := (le_max_right L (2 * (a + 2 * C))).trans hr
  obtain ⟨hp₀, hpm, hp⟩ := fiedlerStullBlockEndpoint_spec a r C t hC hlarge hrt
  let p := fiedlerStullBlockEndpoint a r m
  have hprof : FractionalDirectionProfile A x (Cdir : ℝ) (1 : ℝ) t v := by
    intro u hu
    simpa only [one_mul] using hRand u hu
  have hF₀ : 0 ≤ pinnedDistancePrecisionProfile A x 0 := Nat.cast_nonneg _
  have heach (j : ℕ) (hj : j < m) :
      stullProjectionCanonicalLocalInformation A x v (p (j + 1)) (p j) ≤
        pinnedDistancePrecisionProfile A x (p (j + 1)) -
          pinnedDistancePrecisionProfile A x (p j) -
        1 * ((p (j + 1) : ℝ) - (p j : ℝ)) + (7 * (θ : ℝ)) * (r : ℝ) +
          J * Real.logb 2 ((r : ℝ) + 2) + J := by
    obtain ⟨haj, hjq, hqr, hwidth, _⟩ := hp j hj
    change a ≤ p j at haj
    change p j < p (j + 1) at hjq
    change p (j + 1) ≤ r at hqr
    have hjN := ha₀.trans haj
    have hj₁ : 0 < p j := by omega
    have hqpos : 0 < (p (j + 1) : ℝ) := by exact_mod_cast hj₁.trans hjq
    have hjq' : (p j : ℝ) ≤ p (j + 1) := by exact_mod_cast hjq.le
    have hpr := hU (p j) hjN 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, sub_zero] at hpr
    have hcap : 0 < pinnedDistancePrecisionProfile A x (p j) +
        ((p (j + 1) : ℝ) - (p j : ℝ)) - 3 * (θ : ℝ) * (p (j + 1) : ℝ) := by
      nlinarith only [hpr, hF₀, mul_le_mul_of_nonneg_left hjq' hθ.le,
        mul_pos (show (0 : ℝ) < 1 - 4 * (θ : ℝ) by linarith only [hθsmall]) hqpos]
    have hg (u : ℕ) (hju : p j ≤ u) (huq : u ≤ p (j + 1)) :
        (u : ℝ) - p j - (θ : ℝ) * (p (j + 1) : ℝ) ≤
        pinnedDistancePrecisionProfile A x u - pinnedDistancePrecisionProfile A x (p j) := by
      have hq' : (u : ℝ) ≤ p (j + 1) := by exact_mod_cast huq
      linarith only [hU u (hjN.trans hju) (p j) hju, mul_le_mul_of_nonneg_left hq' hθ.le]
    have hloc := hLocal (p j) (p (j + 1)) t v (by omega) hj₁ hjq hwidth hv
      (by simpa only [Rat.cast_one] using hprof)
      (by simpa only [Rat.cast_one, one_mul] using hcap)
      (by simpa only [Rat.cast_one, one_mul] using hg)
    norm_num only [Rat.cast_one, one_mul, div_one] at hloc
    have hqr' : (p (j + 1) : ℝ) ≤ r := by exact_mod_cast hqr
    linarith only [hloc, mul_le_mul_of_nonneg_left hqr' (show 0 ≤ 7 * (θ : ℝ) by positivity),
      mul_le_mul_of_nonneg_left (stullLocal_log_mono (p (j + 1)) r hqr) hJ]
  have hS := hSum x v m a r p 1 ((7 * (θ : ℝ)) * (r : ℝ)) le_rfl (by omega) hp₀ hpm
    (fun j hj => (hp j hj).2.2.1) heach
  have hErr := hL r ((le_max_left _ _).trans hr)
  linarith only [hS, hErr]

end Kolmogorov.PointToSet
