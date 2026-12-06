/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullRegularProjection
import EffectiveDimension.Distance.ProfilePartitionTheorem16

/-!
# Fiedler–Stull (2309.11701), Theorem 16

For a point `x` with `1 < d ≤ dim^A(x) ≤ Dim^A(x) ≤ D` and a direction `e`
random up to precision `t`,

  K^A_r(x | p_e x, e) ≤ max{(D-1)/D · (d r - t) + K^A_r(x) - d r, K^A_r(x) - r} + ε r

for all large `r`, provided `d(2-D) r ≤ 2t` (P2) and `r ≤ C t`.

The extra hypothesis `r ≤ C t` is necessary: without it the statement is false
when `D = 2`. Lemma 31, the only use of the theorem, has `t = s` and
`r = rᵢ - s` with `s` a fixed fraction of `rᵢ`, so `r ≤ C t` holds there.

The proof partitions `[0, r]` with `theorem16_excess_bound` (the three cases
`S = 0`, `S ≥ 2`, `S = 1` of the paper), rounds the partition to integer
endpoints with `stullPrecisionPartition_round_excess`, and sums Stull's local
rows (`StullBootstrapRows.localSummation`). The parameters `d`, `D` are moved
by `γ` to get eventual linear bounds; that costs `2γ r`.
-/

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal Topology

/-- Lowering `d` and raising `D` by `γ` raises the first bound by at most `2γ r`. -/
private theorem theorem16_bound_shift {d D γ r t K : ℝ} (hd : 1 < d) (hdD : d ≤ D)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (D + γ - 1) / (D + γ) * ((d - γ) * r - t) + K - (d - γ) * r ≤
      (D - 1) / D * (d * r - t) + K - d * r + 2 * γ * r := by
  have hD : 0 < D := by linarith
  have hD' : 0 < D + γ := by linarith
  have e1 : (D + γ - 1) / (D + γ) * ((d - γ) * r - t) - (d - γ) * r =
      -((d - γ) / (D + γ)) * r - t + t / (D + γ) := by
    field_simp
    ring
  have e2 : (D - 1) / D * (d * r - t) - d * r = -(d / D) * r - t + t / D := by
    field_simp
    ring
  have h1 : t / (D + γ) ≤ t / D := div_le_div_of_nonneg_left ht hD (by linarith)
  have h2 : d / D - 2 * γ ≤ (d - γ) / (D + γ) := by
    rw [le_div_iff₀ hD']
    have hw : d / D * D = d := div_mul_cancel₀ d hD.ne'
    have hw1 : d / D ≤ 1 := (div_le_one hD).mpr hdD
    nlinarith [mul_le_mul_of_nonneg_left hw1 hγ, mul_nonneg hγ hγ,
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ D by linarith) hγ]
  have h3 := mul_le_mul_of_nonneg_right h2 hr
  linarith

/-- `max` form of `theorem16_bound_shift`. -/
private theorem theorem16_max_shift {d D γ r t K : ℝ} (hd : 1 < d) (hdD : d ≤ D)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    max ((D + γ - 1) / (D + γ) * ((d - γ) * r - t) + K - (d - γ) * r) (K - r) ≤
      max ((D - 1) / D * (d * r - t) + K - d * r) (K - r) + 2 * γ * r := by
  have h := theorem16_bound_shift (K := K) hd hdD hγ hr ht
  have h0 : 0 ≤ 2 * γ * r := by positivity
  apply max_le
  · exact h.trans (by linarith [le_max_left ((D - 1) / D * (d * r - t) + K - d * r) (K - r)])
  · linarith [le_max_right ((D - 1) / D * (d * r - t) + K - d * r) (K - r)]

/-- Extend strict dimension bounds to a linear strip at every natural precision. -/
private theorem theorem16_profile_strip (A : Set ℕ) (x : PlanePoint)
    {d D : ℝ} (hdD : d ≤ D) (hDpos : 0 < D)
    (hLower : ENNReal.ofReal d <
      (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hUpper : (staticPointDimensions (euclideanPresentation 2) A x).2 <
      ENNReal.ofReal D) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      (∀ u : ℕ, ((stullPrecisionIntegerProfile A x).value u : ℝ) ≤ D * u + c₀) ∧
      (∀ u : ℕ, d * u - c₀ ≤ ((stullPrecisionIntegerProfile A x).value u : ℝ)) := by
  obtain ⟨L, hL⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A x
    hLower
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (precisionDyadic_eventually_le_of_upperDimension_lt (euclideanPresentation 2) A x hUpper)
  let a₀ := max L U
  obtain ⟨c₀, hc₀def⟩ : ∃ c : ℝ, c = D * (a₀ : ℝ) := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c₀ := by rw [hc₀def]; exact mul_nonneg hDpos.le (Nat.cast_nonneg _)
  let P := stullPrecisionIntegerProfile A x
  have hPmono : ∀ {u w : ℕ}, u ≤ w → (P.value u : ℝ) ≤ P.value w :=
    fun h => by exact_mod_cast P.mono h
  have hup : ∀ u : ℕ, (P.value u : ℝ) ≤ D * u + c₀ := by
    intro u
    rcases le_or_gt a₀ u with hu | hu
    · have := hU u ((le_max_right _ _).trans hu)
      change (P.value u : ℝ) ≤ _ at this
      linarith only [this, hc₀]
    · have h1 := hPmono hu.le
      have h2 := hU a₀ (le_max_right _ _)
      change (P.value a₀ : ℝ) ≤ _ at h2
      have : 0 ≤ D * (u : ℝ) := by positivity
      linarith only [h1, h2, this, hc₀def]
  have hlo : ∀ u : ℕ, d * u - c₀ ≤ (P.value u : ℝ) := by
    intro u
    rcases le_or_gt a₀ u with hu | hu
    · have := hL u ((le_max_left _ _).trans hu)
      change _ ≤ (P.value u : ℝ) at this
      linarith only [this, hc₀]
    · have hua : (u : ℝ) ≤ a₀ := by exact_mod_cast hu.le
      have h1 : d * (u : ℝ) ≤ D * (a₀ : ℝ) :=
        mul_le_mul hdD hua (Nat.cast_nonneg _) hDpos.le
      have h2 : (0 : ℝ) ≤ P.value u := Nat.cast_nonneg _
      linarith only [h1, h2, hc₀def]
  exact ⟨c₀, hc₀, hup, hlo⟩

/-- Theorem 16's real excess estimate, after rounding to natural precision intervals. -/
private theorem theorem16_rounded_excess
    (A : Set ℕ) (x : PlanePoint) (C M : ℕ)
    (hC : 2 ≤ C) (hM : 2 * (8 * C + 4) + 1 ≤ M)
    {d D c₀ c' : ℝ} {s₀ r t : ℕ}
    (ht1 : 1 ≤ t) (hs₀t : s₀ ≤ t) (hrCt : r ≤ C * t)
    (hs₀ : ∀ y : ℝ, (s₀ : ℝ) ≤ y →
      interpolate (stullPrecisionIntegerProfile A x).value 0 <
        interpolate (stullPrecisionIntegerProfile A x).value y - y)
    (hc' : 0 ≤ c') (hc₀ : 0 ≤ c₀) (hd : 1 < d) (hdD : d ≤ D)
    (hslope : ∀ i j : ℕ, i ≤ j → j ≤ r →
      ((stullPrecisionIntegerProfile A x).value j : ℝ) -
        (stullPrecisionIntegerProfile A x).value i ≤ 2 * ((j : ℝ) - i) + c')
    (hup : ∀ u : ℕ, ((stullPrecisionIntegerProfile A x).value u : ℝ) ≤ D * u + c₀)
    (hlo : ∀ u : ℕ, d * u - c₀ ≤ ((stullPrecisionIntegerProfile A x).value u : ℝ))
    (hP2 : d * (2 - D) * r ≤ 2 * t) :
    ∃ Q : StullPrecisionPartition r t M, ∃ colors : ℕ → StullBootstrapColor,
      StullRoundingIntervalColors A x Q colors 0 ∧
      (Q.toBootstrap (stullPrecisionAffineProfile A x) colors).badExcess ≤
        max ((D - 1) / D * (d * r - t) + pinnedDistancePrecisionProfile A x r - d * r)
          (pinnedDistancePrecisionProfile A x r - r) +
        s₀ + 2 * c₀ + 2 * D + ((8 * C + 4 : ℕ) : ℝ) * (4 * c' + 10) := by
  let P := stullPrecisionIntegerProfile A x
  have hPv : ∀ u : ℕ, (P.value u : ℝ) = pinnedDistancePrecisionProfile A x u := fun _ => rfl
  have hlenR : (r : ℝ) ≤ (C : ℝ) * (t : ℝ) := by exact_mod_cast hrCt
  obtain ⟨n, hn, p, hp⟩ := theorem16_excess_bound P (t := (t : ℝ)) (s := (s₀ : ℝ))
    (c' := c') (c₀ := c₀) (d := d) (D := D) (r := r) C hC
    (by exact_mod_cast ht1) (by exact_mod_cast hs₀t) (Nat.cast_nonneg _) hlenR
    (fun y hy => hs₀ y hy) hc' hc₀ hd hdD hslope (fun u _ => hup u) (fun u _ => hlo u) hP2
  have hnM : 2 * n + 1 ≤ M := by omega
  have hκ1 : (1 : ℝ) ≤ 2 + c' := by linarith only [hc']
  have hstep : ∀ i, i < r → (P.value (i+1) : ℝ) - P.value i ≤ 2 + c' := by
    intro i hi
    have := hslope i (i+1) (Nat.le_succ i) hi
    push_cast at this
    linarith only [this]
  obtain ⟨Q, colors, hcolors, hbad⟩ :=
    stullPrecisionPartition_round_excess A x P 0 (2 + c') hκ1 hPv hnM ht1 hstep p
  have hnR : (n : ℝ) ≤ ((8 * C + 4 : ℕ) : ℝ) := by exact_mod_cast hn
  have hnBudget : (n : ℝ) * (4 * c' + 10) ≤
      ((8 * C + 4 : ℕ) : ℝ) * (4 * c' + 10) :=
    mul_le_mul_of_nonneg_right hnR (by linarith only [hc'])
  rw [hPv r] at hp
  refine ⟨Q, colors, hcolors, ?_⟩
  have hsplit : (n : ℝ) * (c' + 4) + 3 * (2 + c') * n =
      (n : ℝ) * (4 * c' + 10) := by ring
  linarith only [hbad, hp, hnBudget, hsplit]

/-- Stull's local projection rows summed over a rounded partition with zero green excess. -/
private theorem theorem16_rounded_summation
    (A : Set ℕ) (x : PlanePoint) (M Cd : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ cRows : ℝ, 0 ≤ cRows ∧ ∃ N : ℕ,
      ∀ (r t : ℕ) (Q : StullPrecisionPartition r t M)
        (colors : ℕ → StullBootstrapColor) (v : PlanePoint),
        N ≤ r → t ≤ r → r ≤ Cd * t →
        StullRoundingIntervalColors A x Q colors 0 → ‖v‖ = 1 →
        StullDirectionRandom A x Cd t v →
        stullProjectionConditionalInformation A x v r ≤
          (Q.toBootstrap (stullPrecisionAffineProfile A x) colors).badExcess +
          7 * (M : ℝ) * θ * (r : ℝ) +
          cRows * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨cChain, hChain, NChain, hSum⟩ :=
    stullBootstrap_chain_of_summation_random A x M Cd θ hθ
      (stullProjection_canonicalLocalRow_random A x M Cd θ hθ
        (stullDirectional_yellow_local A x M Cd θ hθ)
        (stullDirectional_teal_local A x M Cd θ hθ))
  obtain ⟨cSelf, hSelf, hSelfAt⟩ := stullBootstrap_self A x
  obtain ⟨cGrowth, _, hGrowthAt⟩ := stullBootstrap_growth A x
  refine ⟨(M : ℝ) * cSelf + cChain,
    add_nonneg (mul_nonneg (Nat.cast_nonneg M) hSelf) hChain, NChain, ?_⟩
  intro r t Q colors v hChainAt htr hrCd hcolors hv hRandom'
  let lg := Real.logb 2 ((r : ℝ) + 2)
  have hlg : 0 ≤ lg :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  let F := stullPrecisionAffineProfile A x
  let B := Q.toBootstrap F colors
  let H := stullProjectionConditionalInformation A x v r
  let ell := lg + 1
  have hell : 1 ≤ ell := by linarith only [hlg]
  have hell0 : 0 ≤ ell := by linarith only [hell]
  have hη : 0 ≤ cSelf * ell := mul_nonneg hSelf hell0
  let η := cSelf * ell
  let κ := cGrowth * ell
  let χ := 7 * (M : ℝ) * θ * (r : ℝ) + cChain * ell
  let lc := stullRoundedLocalColor colors
  have hLc : StullPrecisionIntervalColors A x Q lc := by
    apply stullRoundedLocalColor_admissible A x Q colors
    · intro i hi hn
      rcases h : colors i with _ | _ | _
      · exact (hcolors i hi).1 h
      · exact (hn h).elim
      · exact ((hcolors i hi).2.2 h).1
    · intro i hi ht
      exact (hcolors i hi).2.1 ht
  have R : StullBootstrapRows B H (η + 0) κ 0 χ :=
    stullBootstrapRows_of_rounded_colors A x Q colors H η κ 0 χ le_rfl
      (by
        convert hSum r t Q lc hChainAt htr hrCd hLc v hv hRandom' using 1
        dsimp [χ, ell, lg]
        ring)
      (fun i hi => by
        convert hSelfAt r t M Q lc i hi using 1
        dsimp [η, ell, lg]
        ring)
      (fun i hi => by
        convert hGrowthAt r t M Q colors i hi using 1
        dsimp [κ, ell, lg]
        ring)
      (fun i hi hc => by
        simpa only [StullBootstrapPartition.increment, StullBootstrapPartition.length,
          StullPrecisionPartition.toBootstrap, F, B,
          stullPrecisionAffineProfile_nat] using (hcolors i hi).2.2 hc |>.2)
  have H₀ := R.localSummation
  have hcount : (B.count : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show B.count ≤ M from Q.count_le)
  have hηBudget := mul_le_mul_of_nonneg_right hcount hη
  have hLocal : H ≤ B.badExcess + (B.count : ℝ) * η + χ := by
    simpa only [add_zero] using H₀
  change H ≤ B.badExcess + 7 * (M : ℝ) * θ * (r : ℝ) +
    ((M : ℝ) * cSelf + cChain) * ell
  have hsum : (M : ℝ) * η + χ =
      7 * (M : ℝ) * θ * (r : ℝ) + ((M : ℝ) * cSelf + cChain) * ell := by
    dsimp only [η, χ]
    ring
  linarith only [hLocal, hηBudget, hsum]

/-- Logarithmic rounding and summation losses for the chosen precision budget. -/
private theorem theorem16_logarithmic_loss
    {s c₀ D n Cg cRows lg : ℝ}
    (hs : 0 ≤ s) (hc₀ : 0 ≤ c₀) (hD : 0 ≤ D) (hn : 0 ≤ n) (hlg : 0 ≤ lg) :
    s + 2 * c₀ + 2 * D + n * (4 * (Cg * lg + Cg) + 10) +
        cRows * (lg + 1) ≤
      (s + 2 * c₀ + 2 * D + 10 * n + 4 * n * Cg + cRows) * (lg + 1) := by
  have hbase : 0 ≤ s + 2 * c₀ + 2 * D + 10 * n := by
    linarith only [hs, hc₀, hD, hn]
  nlinarith only [mul_nonneg hbase hlg]

/-- Theorem 16 with `t ≤ r`. -/
private theorem fiedlerStullTheorem16_core (C : ℕ) {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D)
    (A : Set ℕ) (x : PlanePoint)
    (hdim : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (Cdir : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r t : ℕ) (v : PlanePoint),
      N ≤ r → t ≤ r → r ≤ C * t → d * (2 - D) * r ≤ 2 * t → ‖v‖ = 1 →
      (∀ u : ℕ, u ≤ t →
        (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ)) →
      stullProjectionConditionalInformation A x v r ≤
        max ((D - 1) / D * (d * r - t) + pinnedDistancePrecisionProfile A x r - d * r)
          (pinnedDistancePrecisionProfile A x r - r) + (ε : ℝ) * r := by
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  let C' := max C 2
  have hC' : 2 ≤ C' := Nat.le_max_right _ _
  have hCC' : C ≤ C' := Nat.le_max_left _ _
  let n₀ := 8 * C' + 4
  let M := 2 * n₀ + 1
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = min ((d - 1) / 2) ((ε : ℝ) / 4) := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; exact lt_min (by linarith) (by linarith)
  have hγd : γ ≤ (d - 1) / 2 := by rw [hγdef]; exact min_le_left _ _
  have hγε : γ ≤ (ε : ℝ) / 4 := by rw [hγdef]; exact min_le_right _ _
  have hd' : 1 < d - γ := by linarith
  have hdD' : d - γ ≤ D + γ := by linarith
  have hdpos : 0 < d := by linarith
  have hD'pos : 0 < D + γ := by linarith
  -- eventual linear bounds
  have hLower : ENNReal.ofReal (d - γ) <
      (staticPointDimensions (euclideanPresentation 2) A x).1 :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hdpos).mpr (by linarith)) hdim
  have hUpper : (staticPointDimensions (euclideanPresentation 2) A x).2 <
      ENNReal.ofReal (D + γ) :=
    lt_of_le_of_lt hDim ((ENNReal.ofReal_lt_ofReal_iff hD'pos).mpr (by linarith))
  have hDim1 : (1 : ℝ≥0∞) < (staticPointDimensions (euclideanPresentation 2) A x).1 :=
    lt_of_lt_of_le (ENNReal.one_lt_ofReal.mpr hd) hdim
  obtain ⟨c₀, hc₀, hup, hlo⟩ :=
    theorem16_profile_strip A x hdD' hD'pos hLower hUpper
  let P := stullPrecisionIntegerProfile A x
  have hPv : ∀ u : ℕ, (P.value u : ℝ) = pinnedDistancePrecisionProfile A x u := fun _ => rfl
  -- growth and rows
  obtain ⟨Cg, hCg, hGrow⟩ := stullPrecisionGrowth_le A x
  obtain ⟨_, _, s₀, hs₀, _⟩ := stullPrecisionIntegerProfile_growth_of_dimension_gt A x hDim1
  let Cd := max C' Cdir
  have hC'd : C' ≤ Cd := Nat.le_max_left _ _
  have hdird : Cdir ≤ Cd := Nat.le_max_right _ _
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (ε : ℝ) / (28 * (M : ℝ)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; exact div_pos hεR (by linarith only [hMR])
  have hθBudget : 7 * (M : ℝ) * θ = (ε : ℝ) / 4 := by
    rw [hθdef]; field_simp; ring
  obtain ⟨cRows, _, NChain, hSum⟩ := theorem16_rounded_summation A x M Cd θ hθ
  let Dtot : ℝ := (s₀ : ℝ) + 2 * c₀ + 2 * (D + γ) +
    10 * (n₀ : ℝ) + 4 * (n₀ : ℝ) * Cg + cRows
  obtain ⟨NLog, hLogAt⟩ :=
    eventually_logarithmic_precision_bound Dtot ((ε : ℝ) / 4) (by positivity)
  let N := max (max NChain NLog) (max (C' * s₀) 1)
  refine ⟨N, ?_⟩
  intro r t v hr htr hrCt hP2 hv hRandom
  have hChainAt : NChain ≤ r :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans hr)
  have hLogThreshold : NLog ≤ r :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans hr)
  have hsr : C' * s₀ ≤ r :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hr)
  have hr1 : 1 ≤ r := (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hr)
  have hrCt' : r ≤ C' * t := hrCt.trans (Nat.mul_le_mul_right t hCC')
  have hrCd : r ≤ Cd * t := hrCt'.trans (Nat.mul_le_mul_right t hC'd)
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at hrCt'; omega
    · exact h
  have hs₀t : s₀ ≤ t := Nat.le_of_mul_le_mul_left (hsr.trans hrCt') (by omega)
  have hRandom' : StullDirectionRandom A x Cd t v := by
    intro u hu
    have hLogNonneg : 0 ≤ Real.logb 2 ((u : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) u])
    have hcast : (Cdir : ℝ) ≤ (Cd : ℝ) := by exact_mod_cast hdird
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hcast hLogNonneg) _).trans
      (hRandom u hu)
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  let lg := Real.logb 2 ((r : ℝ) + 2)
  have hlg : 0 ≤ lg :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨c', hc'def⟩ : ∃ c : ℝ, c = Cg * lg + Cg := ⟨_, rfl⟩
  have hc' : 0 ≤ c' := by rw [hc'def]; exact add_nonneg (mul_nonneg hCg hlg) hCg
  have hslope : ∀ i j : ℕ, i ≤ j → j ≤ r →
      (P.value j : ℝ) - P.value i ≤ 2 * ((j : ℝ) - i) + c' := by
    intro i j hij hjr
    have h := hGrow i j hij
    have hlog : Real.logb 2 ((j : ℝ) + 2) ≤ lg := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have : (j : ℝ) ≤ r := by exact_mod_cast hjr
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog hCg
    rw [hPv, hPv, hc'def]
    linarith only [h, hmul]
  have hP2' : (d - γ) * (2 - (D + γ)) * r ≤ 2 * t := by
    rcases le_or_gt 0 (2 - (D + γ)) with h | h
    · have h1 : (d - γ) * (2 - (D + γ)) ≤ d * (2 - D) :=
        mul_le_mul (by linarith only [hγ]) (by linarith only [hγ]) h hdpos.le
      exact (mul_le_mul_of_nonneg_right h1 hrR).trans hP2
    · have h1 : (d - γ) * (2 - (D + γ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hd']) h.le
      linarith only [mul_nonpos_of_nonpos_of_nonneg h1 hrR, htR]
  obtain ⟨Q, colors, hcolors, hbad⟩ :=
    theorem16_rounded_excess A x C' M hC' le_rfl ht1 hs₀t hrCt'
      hs₀ hc' hc₀ hd' hdD' hslope hup hlo hP2'
  have hlocal := hSum r t Q colors v hChainAt htr hrCd hcolors hv hRandom'
  let ell := lg + 1
  have hBudget : Dtot * ell ≤ (ε : ℝ) / 4 * (r : ℝ) := by
    convert hLogAt r hLogThreshold using 1
    dsimp [ell, lg]
    ring
  have hE : (s₀ : ℝ) + 2 * c₀ + 2 * (D + γ) + (n₀ : ℝ) * (4 * c' + 10) +
      cRows * ell ≤ Dtot * ell := by
    rw [hc'def]
    exact theorem16_logarithmic_loss (Nat.cast_nonneg s₀) hc₀ hD'pos.le
      (Nat.cast_nonneg n₀) hlg
  have hmax := theorem16_max_shift (K := pinnedDistancePrecisionProfile A x r)
    hd hdD hγ.le hrR htR
  have hγr : 2 * γ * (r : ℝ) ≤ (ε : ℝ) / 2 * r :=
    mul_le_mul_of_nonneg_right (by linarith only [hγε]) hrR
  have hlocal' : stullProjectionConditionalInformation A x v r ≤
      (Q.toBootstrap (stullPrecisionAffineProfile A x) colors).badExcess +
        (ε : ℝ) / 4 * (r : ℝ) + cRows * ell := by
    rw [hθBudget] at hlocal
    exact hlocal
  change (Q.toBootstrap (stullPrecisionAffineProfile A x) colors).badExcess ≤
    max ((D + γ - 1) / (D + γ) * ((d - γ) * r - t) +
        pinnedDistancePrecisionProfile A x r - (d - γ) * r)
      (pinnedDistancePrecisionProfile A x r - r) +
      s₀ + 2 * c₀ + 2 * (D + γ) + (n₀ : ℝ) * (4 * c' + 10) at hbad
  linarith only [hbad, hlocal', hmax, hγr, hBudget, hE]

/-- **Fiedler–Stull (2309.11701), Theorem 16**, with the added hypothesis `r ≤ C t`. For a point with `1 < d ≤ dim^A(x) ≤ Dim^A(x) ≤ D`, a direction
random up to precision `t` and `d(2-D) r ≤ 2t`, the projection estimate holds
for all large `r`. -/
theorem fiedlerStullTheorem16 (C : ℕ) {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D)
    (A : Set ℕ) (x : PlanePoint)
    (hdim : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (Cdir : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r t : ℕ) (v : PlanePoint),
      N ≤ r → r ≤ C * t → d * (2 - D) * r ≤ 2 * t → ‖v‖ = 1 →
      (∀ u : ℕ, u ≤ t →
        (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ)) →
      stullProjectionConditionalInformation A x v r ≤
        max ((D - 1) / D * (d * r - t) + pinnedDistancePrecisionProfile A x r - d * r)
          (pinnedDistancePrecisionProfile A x r - r) + (ε : ℝ) * r := by
  obtain ⟨N, hN⟩ := fiedlerStullTheorem16_core (max C 1) hd hdD A x hdim hDim Cdir ε hε
  refine ⟨N, ?_⟩
  intro r t v hr hrCt hP2 hv hRandom
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hDpos : 0 < D := by linarith
  rcases le_total t r with htr | hrt
  · exact hN r t v hr htr (hrCt.trans (Nat.mul_le_mul_right t (Nat.le_max_left _ _)))
      hP2 hv hRandom
  · -- for `t ≥ r` the case `t = r` gives the optimal bound `K_r - r`
    have hP2r : d * (2 - D) * r ≤ 2 * r := by
      have : d * (2 - D) ≤ 2 := by
        rcases le_or_gt 0 (2 - D) with h | h
        · nlinarith
        · nlinarith
      nlinarith
    have h := hN r r v hr le_rfl (Nat.le_mul_of_pos_left r (lt_of_lt_of_le Nat.one_pos (Nat.le_max_right C 1))) hP2r hv (fun u hu => hRandom u (hu.trans hrt))
    have hA : (D - 1) / D * (d * r - r) + pinnedDistancePrecisionProfile A x r - d * r ≤
        pinnedDistancePrecisionProfile A x r - r := by
      have hq : (D - 1) / D ≤ 1 := by
        rw [div_le_one hDpos]; linarith
      have hq0 : 0 ≤ (D - 1) / D := div_nonneg (by linarith) hDpos.le
      have hdr : 0 ≤ (d - 1) * (r : ℝ) := mul_nonneg (by linarith) hrR
      nlinarith [mul_le_mul_of_nonneg_right hq hdr]
    rw [max_eq_right hA] at h
    have hm := le_max_right
      ((D - 1) / D * (d * r - t) + pinnedDistancePrecisionProfile A x r - d * r)
      (pinnedDistancePrecisionProfile A x r - r)
    linarith

end Kolmogorov.PointToSet
