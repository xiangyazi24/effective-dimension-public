/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformProjectionIntegerDichotomy
import EffectiveDimension.Projections.FiedlerStullNearLinearProjection

/-!
# Fiedler–Stull (2309.11701), Proposition 40

For a nearly regular point x of dimension d > 1, the projection estimate holds
with the optimal saving `r`:

  K^A_r(x | p_e x, e) ≤ K^A_r(x) - r + δ r,

whenever `r ≤ C t` and `e` is random up to precision `t`. The regularity
tolerance `γ` depends only on `C` and a lower bound `d₀ > 1` for the
dimension; it does not depend on `δ`. This independence is what the paper's
Theorem 43 needs.

The proof runs Stull's rounded red/green/blue dichotomy
(`stullIntegerProjectionDichotomy`). Near-regularity bounds the length of
every green piece by `(2γ r + O(log r))/(d - 1 - γ)`, so the green branch of
the dichotomy is impossible, and the no-sequence branch gives the bound.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Topology

private theorem regularProjection_affineProfile_monotone (A : Set ℕ) (x : PlanePoint) :
    Monotone (stullPrecisionAffineProfile A x) := by
  intro u v huv
  let a := ⌊u⌋₊
  let b := ⌊v⌋₊
  let F := pinnedDistancePrecisionProfile A x
  have h := pinnedDistancePrecisionProfile_monotone A x
  change F a + (u - (a : ℝ)) * (F (a+1) - F a) ≤
    F b + (v - (b : ℝ)) * (F (b+1) - F b)
  have ha : 0 ≤ F (a+1) - F a := sub_nonneg.mpr (h (Nat.le_succ a))
  have hb : 0 ≤ F (b+1) - F b := sub_nonneg.mpr (h (Nat.le_succ b))
  rcases eq_or_lt_of_le (Nat.floor_mono huv : a ≤ b) with heq | hlt
  · change a = b at heq
    rw [heq] at ha ⊢
    linarith only [mul_le_mul_of_nonneg_right (sub_le_sub_right huv (b : ℝ)) ha]
  · have hlo : (b : ℝ) ≤ v := by
      have hbp : b ≠ 0 := by omega
      exact (Nat.le_floor_iff' (a := v) hbp).mp le_rfl
    have hhi : u - (a : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one u]
    have hLeft := mul_le_mul_of_nonneg_right hhi ha
    have hRight := mul_nonneg (sub_nonneg.mpr hlo) hb
    have hMiddle : F (a+1) ≤ F b := h (by omega)
    linarith

private theorem regularProjection_affineProfile_zero (A : Set ℕ) (x : PlanePoint) :
    0 ≤ stullPrecisionAffineProfile A x 0 := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, stullPrecisionAffineProfile_nat]
  simpa only [Nat.cast_zero, pinnedDistancePrecisionProfile] using
    (Nat.cast_nonneg (α := ℝ) (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius 0)))

/-- A two-sided linear strip for the profile bounds the total length of the
green pieces of a rounded partition: each green piece has increment within
`E` of its length, which a profile of slope `d > 1 + γ` cannot sustain for
long. -/
theorem stullRounding_greenLength_le_of_strip
    (A : Set ℕ) (x : PlanePoint) {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor) {E d γ c g : ℝ}
    (hcolors : StullRoundingIntervalColors A x P colors E)
    (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hE : 0 ≤ E) (hgap : g ≤ d - 1 - γ)
    (hup : ∀ u : ℕ, pinnedDistancePrecisionProfile A x u ≤ (d+γ)*(u:ℝ) + c)
    (hlo : ∀ u : ℕ, (d-γ)*(u:ℝ) - c ≤ pinnedDistancePrecisionProfile A x u) :
    g * (P.toBootstrap (stullPrecisionAffineProfile A x) colors).greenLength ≤
      (M:ℝ) * (2*γ*(r:ℝ) + 2*c + E) := by
  set Q := P.toBootstrap (stullPrecisionAffineProfile A x) colors
  have hB : 0 ≤ 2*γ*(r:ℝ) + 2*c + E := by positivity
  have hpiece : ∀ i ∈ Finset.range P.pieces,
      g * Q.greenPart i ≤ 2*γ*(r:ℝ) + 2*c + E := by
    intro i hi
    have hi' : i < P.pieces := Finset.mem_range.mp hi
    by_cases hgr : colors i = .green
    · have hpart : Q.greenPart i =
          (P.endpoint (i+1) : ℝ) - (P.endpoint i : ℝ) := by
        simp [Q, StullBootstrapPartition.greenPart, StullBootstrapPartition.length,
          StullPrecisionPartition.toBootstrap, hgr]
      rw [hpart]
      have hab := (abs_le.mp ((hcolors i hi').2.2 hgr).2).2
      have hstrict : P.endpoint i < P.endpoint (i+1) := P.strict i hi'
      have hL : (0:ℝ) ≤ (P.endpoint (i+1) : ℝ) - (P.endpoint i : ℝ) := by
        have : (P.endpoint i : ℝ) < (P.endpoint (i+1) : ℝ) := by exact_mod_cast hstrict
        linarith
      have har : (P.endpoint i : ℝ) ≤ r := by exact_mod_cast P.upper i hi'.le
      have h1 := hup (P.endpoint i)
      have h2 := hlo (P.endpoint (i+1))
      have hgL := mul_le_mul_of_nonneg_right hgap hL
      have hγa := mul_le_mul_of_nonneg_left har hγ
      nlinarith
    · have hpart : Q.greenPart i = 0 := by
        simp [Q, StullBootstrapPartition.greenPart, StullPrecisionPartition.toBootstrap, hgr]
      rw [hpart, mul_zero]
      exact hB
  have hsum : g * Q.greenLength ≤ (P.pieces : ℝ) * (2*γ*(r:ℝ) + 2*c + E) := by
    have := Finset.sum_le_sum hpiece
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    rw [StullBootstrapPartition.greenLength, Finset.mul_sum]
    exact this
  have hcount : (P.pieces : ℝ) ≤ (M : ℝ) := by exact_mod_cast P.count_le
  exact hsum.trans (mul_le_mul_of_nonneg_right hcount hB)

/-- **Fiedler–Stull (2309.11701), Proposition 40**, with a regularity tolerance
`γ` depending only on `C` and `d₀`. For every nearly regular point of dimension
`d ≥ d₀ > 1`, the projection saving is `r - δ r` for every `δ > 0`. -/
theorem fiedlerStullRegularProjection (C : ℕ) {d₀ : ℝ} (hd₀ : 1 < d₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x : PlanePoint) (d : ℝ), d₀ ≤ d →
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d + γ) →
      ∀ (Cdir : ℕ) (δ : ℚ), 0 < δ → ∃ N : ℕ, ∀ (r t : ℕ) (v : PlanePoint),
        N ≤ r → t ≤ r → r ≤ C * t → ‖v‖ = 1 →
        (∀ u : ℕ, u ≤ t →
          (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
            (precisionComplexityNat (euclideanPresentation 2)
              (oracleJoin A (pointOracle x)) v (dyadicRadius u) : ℝ)) →
        stullProjectionConditionalInformation A x v r ≤
          pinnedDistancePrecisionProfile A x r - (r : ℝ) + (δ : ℝ) * (r : ℝ) := by
  let C' := max C 2
  let M := 2 * (6 * C' + 2) + 1
  let g : ℝ := (d₀ - 1) / 2
  have hg : 0 < g := by dsimp [g]; linarith
  have hC' : 2 ≤ C' := Nat.le_max_right _ _
  have hCC' : C ≤ C' := Nat.le_max_left _ _
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by dsimp [M]; omega)
  have hC'R : (0 : ℝ) < (C' : ℝ) := by exact_mod_cast (show 0 < C' by omega)
  let γ : ℝ := g / (4 * (M : ℝ) * (C' : ℝ))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγg : γ ≤ g := by
    dsimp [γ]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
    have h2 : (1 : ℝ) ≤ (C' : ℝ) := by exact_mod_cast (show 1 ≤ C' by omega)
    have h3 : (1 : ℝ) ≤ 4 * (M : ℝ) * (C' : ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hg.le]
  have hγMC : 2 * (M : ℝ) * γ = g / (2 * (C' : ℝ)) := by
    dsimp [γ]; field_simp; ring
  refine ⟨γ, hγ, ?_⟩
  intro A x d hd hdim hDimUp Cdir δ hδ
  let Cd := max C' Cdir
  have hC'd : C' ≤ Cd := Nat.le_max_left _ _
  have hdird : Cdir ≤ Cd := Nat.le_max_right _ _
  have hdpos : 0 < d := by linarith
  have hγd : γ ≤ d := by
    have : g ≤ d := by dsimp [g]; linarith
    linarith
  have hDim : (1 : ℝ≥0∞) < (staticPointDimensions (euclideanPresentation 2) A x).1 := by
    rw [hdim]; exact ENNReal.one_lt_ofReal.mpr (by linarith)
  -- the strip
  have hLower : ENNReal.ofReal (d - γ) <
      (staticPointDimensions (euclideanPresentation 2) A x).1 := by
    rw [hdim]; exact (ENNReal.ofReal_lt_ofReal_iff hdpos).mpr (by linarith only [hγ])
  obtain ⟨a₀, hstrip⟩ := fiedlerStull_eventually_nearLinearStrip A x
    (d := d) (γ := γ) hLower hDimUp
  let c : ℝ := (d + γ) * (a₀ : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hProfNonneg : ∀ u : ℕ, 0 ≤ pinnedDistancePrecisionProfile A x u := fun u => by
    simp only [pinnedDistancePrecisionProfile]; exact Nat.cast_nonneg _
  have hup : ∀ u : ℕ, pinnedDistancePrecisionProfile A x u ≤ (d+γ)*(u:ℝ) + c := by
    intro u
    rcases le_or_gt a₀ u with hu | hu
    · have := (hstrip u hu).2
      linarith
    · have hmono := pinnedDistancePrecisionProfile_monotone A x hu.le
      have := (hstrip a₀ le_rfl).2
      have : 0 ≤ (d+γ)*(u:ℝ) := by positivity
      linarith
  have hlo : ∀ u : ℕ, (d-γ)*(u:ℝ) - c ≤ pinnedDistancePrecisionProfile A x u := by
    intro u
    rcases le_or_gt a₀ u with hu | hu
    · have := (hstrip u hu).1
      have : 0 ≤ c := hc
      linarith
    · have hua : (u:ℝ) ≤ a₀ := by exact_mod_cast hu.le
      have h1 : (d-γ)*(u:ℝ) ≤ (d-γ)*(a₀:ℝ) :=
        mul_le_mul_of_nonneg_left hua (by linarith)
      have h2 : (d-γ)*(a₀:ℝ) ≤ c := by
        dsimp [c]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith [hProfNonneg u]
  have hgap : g ≤ d - 1 - γ := by dsimp [g] at hγg ⊢; linarith
  -- Stull's machinery
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  let θ : ℝ := (δ : ℝ) / (14 * (M : ℝ))
  have hθ : 0 < θ := div_pos hδR (by positivity)
  have hθBudget : 7 * (M : ℝ) * θ = (δ : ℝ) / 2 := by
    dsimp [θ]; field_simp; ring
  obtain ⟨K, hK, hSplitAtDim⟩ := stullIntegerProjectionDichotomy A x hDim
  obtain ⟨S, L, hS, hL, NSplit, hPartition⟩ := hSplitAtDim C' hC'
  obtain ⟨cChain, hChain, NChain, hSum⟩ :=
    stullBootstrap_chain_of_summation_random A x M Cd θ hθ
      (stullProjection_canonicalLocalRow_random A x M Cd θ hθ
        (stullDirectional_yellow_local A x M Cd θ hθ)
        (stullDirectional_teal_local A x M Cd θ hθ))
  obtain ⟨cSelf, hSelf, hSelfAt⟩ := stullBootstrap_self A x
  obtain ⟨cGrowth, hGrowth, hGrowthAt⟩ := stullBootstrap_growth A x
  let D : ℝ := (M : ℝ) * (cSelf + cGrowth + 2 * K) + cChain + S + L
  have _hD : 0 ≤ D := by positivity
  obtain ⟨NLog, hLogAt⟩ :=
    eventually_logarithmic_precision_bound D ((δ : ℝ) / 2) (by positivity)
  -- budget excluding the green branch
  let D₂ : ℝ := g * L + 2 * (M : ℝ) * c + (M : ℝ) * K
  have _hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  obtain ⟨NGreen, hGreenAt⟩ :=
    eventually_logarithmic_precision_bound D₂ (g / (4 * (C' : ℝ))) (by positivity)
  let N := max (max NSplit NChain) (max (max NLog NGreen) 1)
  refine ⟨N, ?_⟩
  intro r t v hr htr hrCt hv hRandom
  have hSplitAt : NSplit ≤ r :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans hr)
  have hChainAt : NChain ≤ r :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans hr)
  have hLogThreshold : NLog ≤ r :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hr))
  have hGreenThreshold : NGreen ≤ r :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hr))
  have hr1 : 1 ≤ r := (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hr)
  have hrCt' : r ≤ C' * t := hrCt.trans (Nat.mul_le_mul_right t hCC')
  have hrCd : r ≤ Cd * t := hrCt'.trans (Nat.mul_le_mul_right t hC'd)
  have hRandom' : StullDirectionRandom A x Cd t v := by
    intro u hu
    have hLogNonneg : 0 ≤ Real.logb 2 ((u : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) u])
    have hcast : (Cdir : ℝ) ≤ (Cd : ℝ) := by exact_mod_cast hdird
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hcast hLogNonneg) _).trans
      (hRandom u hu)
  obtain ⟨P, colors, hcolors, hbranches⟩ := hPartition r t hSplitAt htr hrCt'
  let F := stullPrecisionAffineProfile A x
  let Q := P.toBootstrap F colors
  let H := stullProjectionConditionalInformation A x v r
  let ell := Real.logb 2 ((r : ℝ) + 2) + 1
  have hell : 1 ≤ ell := by
    dsimp [ell]
    have hh : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
    linarith
  have hell0 : 0 ≤ ell := by linarith
  -- the green branch is impossible
  have hsmall : Q.nonYellowLength ≤ S := by
    rcases hbranches with hsmall | hgreen
    · exact hsmall
    · exfalso
      have hEnn : 0 ≤ K * ell := mul_nonneg hK hell0
      have hG := stullRounding_greenLength_le_of_strip A x P colors hcolors
        hγ.le hc hEnn hgap hup hlo
      change g * Q.greenLength ≤ _ at hG
      have hgt : g * ((t:ℝ) - L) ≤ g * Q.greenLength :=
        mul_le_mul_of_nonneg_left hgreen hg.le
      have hrt : (r:ℝ) ≤ (C':ℝ) * t := by exact_mod_cast hrCt'
      have ht' : (r:ℝ) / (C':ℝ) ≤ t := by rw [div_le_iff₀ hC'R]; linarith
      have hgt' : g * ((r:ℝ)/(C':ℝ)) ≤ g * t := mul_le_mul_of_nonneg_left ht' hg.le
      have hGreenLog := hGreenAt r hGreenThreshold
      have hexpand : (M:ℝ) * (2*γ*(r:ℝ) + 2*c + K*ell) =
          (g / (2 * (C':ℝ))) * r + (2*(M:ℝ)*c + (M:ℝ)*K*ell) := by
        rw [show (M:ℝ) * (2*γ*(r:ℝ) + 2*c + K*ell) =
          (2*(M:ℝ)*γ) * r + (2*(M:ℝ)*c + (M:ℝ)*K*ell) by ring, hγMC]
      have hsplitR : g * ((r:ℝ)/(C':ℝ)) = 2 * ((g / (2 * (C':ℝ))) * r) := by
        field_simp
      have hquarter : g / (4 * (C':ℝ)) * r = (1/2) * ((g / (2 * (C':ℝ))) * r) := by
        field_simp; ring
      have hpos : 0 < (g / (2 * (C':ℝ))) * r := by
        have : (0:ℝ) < r := by exact_mod_cast hr1
        positivity
      have hlg : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
      have hextra : 0 ≤ (g * L + 2 * (M:ℝ) * c) * Real.logb 2 ((r : ℝ) + 2) := by positivity
      have hD₂e : D₂ * Real.logb 2 ((r : ℝ) + 2) + D₂ =
          (g * L + 2 * (M:ℝ) * c) * Real.logb 2 ((r : ℝ) + 2) +
            (g * L + 2 * (M:ℝ) * c + (M:ℝ) * K * ell) := by
        dsimp [D₂, ell]; ring
      nlinarith
  have hη : 0 ≤ cSelf * ell := mul_nonneg hSelf hell0
  have hκ : 0 ≤ cGrowth * ell := mul_nonneg hGrowth hell0
  have hγ' : 0 ≤ K * ell := mul_nonneg hK hell0
  let η := cSelf * ell
  let γK := K * ell
  let κ := cGrowth * ell
  let χ := 7 * (M : ℝ) * θ * (r : ℝ) + cChain * ell
  let lc := stullRoundedLocalColor colors
  have hLc : StullPrecisionIntervalColors A x P lc := by
    apply stullRoundedLocalColor_admissible A x P colors
    · intro i hi hn
      rcases h : colors i with _ | _ | _
      · exact (hcolors i hi).1 h
      · exact (hn h).elim
      · exact ((hcolors i hi).2.2 h).1
    · intro i hi ht
      exact (hcolors i hi).2.1 ht
  have R : StullBootstrapRows Q H (η + γK) κ γK χ :=
    stullBootstrapRows_of_rounded_colors A x P colors H η κ γK χ hγ'
      (by
        convert hSum r t P lc hChainAt htr hrCd hLc v hv hRandom' using 1
        dsimp [χ, ell]
        ring)
      (fun i hi => by
        convert hSelfAt r t M P lc i hi using 1
        dsimp [η, ell]
        ring)
      (fun i hi => by
        convert hGrowthAt r t M P colors i hi using 1
        dsimp [κ, ell]
        ring)
      (fun i hi hc => by
        simpa only [StullBootstrapPartition.increment, StullBootstrapPartition.length,
          StullPrecisionPartition.toBootstrap, F, Q, γK, ell,
          stullPrecisionAffineProfile_nat] using (hcolors i hi).2.2 hc |>.2)
  have hF : Monotone F := regularProjection_affineProfile_monotone A x
  have hF0 : 0 ≤ F 0 := regularProjection_affineProfile_zero A x
  have hcount : (Q.count : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show Q.count ≤ M from P.count_le)
  have hBudget : D * ell ≤ (δ : ℝ) / 2 * (r : ℝ) := by
    convert hLogAt r hLogThreshold using 1
    dsimp [ell]
    ring
  have hηBudget := mul_le_mul_of_nonneg_right hcount hη
  have hγBudget := mul_le_mul_of_nonneg_right hcount hγ'
  have hSbudget : S ≤ S * ell := by
    simpa using mul_le_mul_of_nonneg_left hell hS
  have hLbudget : 0 ≤ L * ell := mul_nonneg hL hell0
  have hκ0 : 0 ≤ (M : ℝ) * κ := mul_nonneg hM.le hκ
  have hγ0 : 0 ≤ (M : ℝ) * γK := mul_nonneg hM.le hγ'
  have hE : S + (M : ℝ) * η + 2 * (M : ℝ) * γK + cChain * ell ≤ D * ell := by
    have hd : D * ell =
        (M : ℝ) * η + (M : ℝ) * κ + 2 * (M : ℝ) * γK + cChain * ell + S * ell + L * ell := by
      dsimp [D, η, κ, γK]
      ring
    rw [hd]
    linarith only [hSbudget, hLbudget, hκ0, hγ0]
  have hχ : χ = (δ : ℝ) / 2 * (r : ℝ) + cChain * ell := by
    dsimp only [χ]
    rw [hθBudget]
  have hGoal : H ≤ F (r : ℝ) - (r : ℝ) + (δ : ℝ) * r := by
    have H₀ := R.noSequenceBound hF hF0 hγ' S hsmall
    linarith only [H₀, hE, hBudget, hηBudget, hγBudget, hχ]
  simpa only [H, F, stullPrecisionAffineProfile_nat] using hGoal

end Kolmogorov.PointToSet
