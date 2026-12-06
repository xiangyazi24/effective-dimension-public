/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma31
import EffectiveDimension.Projections.UniformDirectionalYellow
import EffectiveDimension.Projections.UniformDirectionalTeal
import EffectiveDimension.Projections.UniformBootstrapPremises
import EffectiveDimension.Projections.UniformProjectionGrowth
import EffectiveDimension.Projections.UniformRoundingMixed
import EffectiveDimension.Projections.UniformProjectionMixedRows
import EffectiveDimension.Projections.UniformProjectionMixedDichotomy

/-!
# The direction-uniform projection estimate from an integer dichotomy

Every local row uses an exact integer yellow or teal interval condition.
Mixed rounding treats green as an independent accounting mark on an exact
yellow interval, with a logarithmic excess budget and bounded length loss.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Topology

private theorem affineProfile_monotone (A : Set ℕ) (x : PlanePoint) :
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

private theorem affineProfile_zero_nonnegative (A : Set ℕ) (x : PlanePoint) :
    0 ≤ stullPrecisionAffineProfile A x 0 := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, stullPrecisionAffineProfile_nat]
  simpa only [Nat.cast_zero, pinnedDistancePrecisionProfile] using
    (Nat.cast_nonneg (α := ℝ) (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius 0)))

/-- The integer-precision dichotomy suffices for the direction-uniform
projection bound, with the threshold chosen before the direction. -/
theorem stullProjectionUniform_of_mixedSplit
    (A : Set ℕ) (x : PlanePoint)
    (hSplit : (1 : ℝ≥0∞) <
      (staticPointDimensions (euclideanPresentation 2) A x).1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ C : ℕ, 2 ≤ C →
        ∃ S L : ℝ, 0 ≤ S ∧ 0 ≤ L ∧
          ∃ N : ℕ, ∀ r t : ℕ, N ≤ r → t ≤ r → r ≤ C * t →
            ∃ P : StullPrecisionPartition r t (2 * (6 * C + 2) + 1),
              ∃ colors : ℕ → StullBootstrapColor,
                StullRoundingIntervalColors A x P colors
                  (K * (Real.logb 2 ((r : ℝ) + 2) + 1)) ∧
                ((P.toBootstrap (stullPrecisionAffineProfile A x) colors).nonYellowLength ≤ S ∨
                  (t : ℝ) - L ≤
                    (P.toBootstrap (stullPrecisionAffineProfile A x) colors).greenLength)) :
    StullProjectionUniform A x := by
  intro hDim δ C hδ _hC
  let C' := max C 2
  let M := 2 * (6 * C' + 2) + 1
  have hC' : 2 ≤ C' := Nat.le_max_right _ _
  have hCC' : C ≤ C' := Nat.le_max_left _ _
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by dsimp [M]; omega)
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  let θ : ℝ := (δ : ℝ) / (14 * (M : ℝ))
  have hθ : 0 < θ := div_pos hδR (by positivity)
  have hθBudget : 7 * (M : ℝ) * θ = (δ : ℝ) / 2 := by
    dsimp [θ]
    field_simp
    ring
  obtain ⟨K, hK, hSplitAtDim⟩ := hSplit hDim
  obtain ⟨S, L, hS, hL, NSplit, hPartition⟩ := hSplitAtDim C' hC'
  obtain ⟨cChain, hChain, NChain, hSum⟩ :=
    stullBootstrap_chain_of_summation_random A x M C' θ hθ
      (stullProjection_canonicalLocalRow_random A x M C' θ hθ
        (stullDirectional_yellow_local A x M C' θ hθ)
        (stullDirectional_teal_local A x M C' θ hθ))
  obtain ⟨cSelf, hSelf, hSelfAt⟩ := stullBootstrap_self A x
  obtain ⟨cGrowth, hGrowth, hGrowthAt⟩ := stullBootstrap_growth A x
  obtain ⟨b, hb, NProfile, _, hProfile⟩ :=
    stullPrecisionIntegerProfile_growth_of_dimension_gt A x hDim
  let D : ℝ := (M : ℝ) * (cSelf + cGrowth + 2 * K) + cChain + S + L
  have _hD : 0 ≤ D := by positivity
  obtain ⟨NLog, hLogAt⟩ :=
    eventually_logarithmic_precision_bound D ((δ : ℝ) / 2) (by positivity)
  let N := max (max NSplit NChain) (max NProfile NLog)
  refine ⟨N, ?_⟩
  intro r t v hr htr hrCt hv hRandom
  have hSplitAt : NSplit ≤ r :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans hr)
  have hChainAt : NChain ≤ r :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans hr)
  have hProfAt : NProfile ≤ r :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hr)
  have hLogThreshold : NLog ≤ r :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hr)
  have hrCt' : r ≤ C' * t := hrCt.trans (Nat.mul_le_mul_right t hCC')
  have hRandom' : StullDirectionRandom A x C' t v := by
    intro u hu
    have hLogNonneg : 0 ≤ Real.logb 2 ((u : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) u])
    have hcast : (C : ℝ) ≤ (C' : ℝ) := by exact_mod_cast hCC'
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
  let η := cSelf * ell
  let γ := K * ell
  let κ := cGrowth * ell
  let χ := 7 * (M : ℝ) * θ * (r : ℝ) + cChain * ell
  have hη : 0 ≤ η := mul_nonneg hSelf hell0
  have hκ : 0 ≤ κ := mul_nonneg hGrowth hell0
  have hγ : 0 ≤ γ := mul_nonneg hK hell0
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
  have R : StullBootstrapRows Q H (η + γ) κ γ χ :=
    stullBootstrapRows_of_rounded_colors A x P colors H η κ γ χ hγ
      (by
        convert hSum r t P lc hChainAt htr hrCt' hLc v hv hRandom' using 1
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
          StullPrecisionPartition.toBootstrap, F, Q, γ, ell,
          stullPrecisionAffineProfile_nat] using (hcolors i hi).2.2 hc |>.2)
  have hF : Monotone F := affineProfile_monotone A x
  have hF0 : 0 ≤ F 0 := affineProfile_zero_nonnegative A x
  have hcount : (Q.count : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show Q.count ≤ M from P.count_le)
  have hrF : (r : ℝ) ≤ F (r : ℝ) := by
    have hbR : 1 ≤ (b : ℝ) := by exact_mod_cast hb.le
    have hLower := (mul_le_mul_of_nonneg_right hbR (Nat.cast_nonneg r)).trans
      (hProfile r hProfAt)
    simpa only [one_mul, F, stullPrecisionAffineProfile_nat,
      pinnedDistancePrecisionProfile, stullPrecisionIntegerProfile] using hLower
  have hBudget : D * ell ≤ (δ : ℝ) / 2 * (r : ℝ) := by
    convert hLogAt r hLogThreshold using 1
    dsimp [ell]
    ring
  have hηBudget := mul_le_mul_of_nonneg_right hcount hη
  have hγBudget := mul_le_mul_of_nonneg_right hcount hγ
  have hκBudget := mul_le_mul_of_nonneg_right hcount hκ
  have hSbudget : S ≤ S * ell := by
    simpa using mul_le_mul_of_nonneg_left hell hS
  have hLbudget : L ≤ L * ell := by
    simpa using mul_le_mul_of_nonneg_left hell hL
  have htR : (t : ℝ) ≤ r := by exact_mod_cast htr
  have hγ0 : 0 ≤ (M : ℝ) * γ := mul_nonneg hM.le hγ
  have hη0 : 0 ≤ (M : ℝ) * η := mul_nonneg hM.le hη
  have hκ0 : 0 ≤ (M : ℝ) * κ := mul_nonneg hM.le hκ
  have hE : S + L + (M : ℝ) * η + (M : ℝ) * κ + 2 * (M : ℝ) * γ + cChain * ell ≤ D * ell := by
    have hd : D * ell =
        (M : ℝ) * η + (M : ℝ) * κ + 2 * (M : ℝ) * γ + cChain * ell + S * ell + L * ell := by
      dsimp [D, η, κ, γ]
      ring
    rw [hd]
    linarith only [hSbudget, hLbudget]
  have hχ : χ = (δ : ℝ) / 2 * (r : ℝ) + cChain * ell := by
    dsimp only [χ]
    rw [hθBudget]
  have hGoal : H ≤ F (r : ℝ) - ((r : ℝ) + t) / 2 + (δ : ℝ) * r := by
    rcases hbranches with hsmall | hgreen
    · have H₀ := R.noSequenceBound hF hF0 hγ S hsmall
      linarith only [H₀, hE, hBudget, hηBudget, hγBudget, hκ0, hL, htR, hχ]
    · have H₀ := R.eliminateBadLength hF hF0 hκ hγ
      linarith only [H₀, hgreen, hrF, hE, hBudget, hηBudget, hκBudget,
        hκ0, hγBudget, hγ0, hη0, hL, hS, hχ]
  simpa only [H, F, stullPrecisionAffineProfile_nat,
    pinnedDistancePrecisionProfile, stullProjectionConditionalInformation,
    stullProjectionConditionPoint] using hGoal

/-- Stull's Theorem 13, in the direction-uniform form. The precision
threshold is chosen before the direction and uses no extra partition premise. -/
theorem stullProjectionUniform (A : Set ℕ) (x : PlanePoint) :
    StullProjectionUniform A x :=
  stullProjectionUniform_of_mixedSplit A x (stullIntegerProjectionDichotomy A x)

/-- The native directional projection premise holds at every oracle and point. -/
theorem stullProjectionUniform_allPoints (A : Set ℕ) (x : PlanePoint) :
    StullProjectionUniform A x :=
  stullProjectionUniform A x

end Kolmogorov.PointToSet
