/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakLemmaNine
import EffectiveDimension.Projections.UniformLocalEstimates

/-!
# The logarithmic coefficient in pinned recovery

Fiedler–Stull, arXiv:2309.11701, Lemma 15 and arXiv:2408.00889, Lemma 20.
The cap is formed in the source oracle `B`. Only the *recovery program*
is simulated in the oracle of the two conditional complexities. All
machine-dependent costs are additive before division by the circle slope.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability
open EffectiveDimension.StullLemma12 (rationalPoint)

private theorem recovery_empty_le (O : Set ℕ) : charOracle (∅ : Set ℕ) ≤ᵀ charOracle O := by
  change PartrecIn {charOracle O} (charOracle (∅ : Set ℕ))
  exact (ComputableIn.const (0 : ℕ)).partrecIn.of_eq (fun _ => by simp [charOracle])

private theorem recovery_radius (r : ℕ) : stullRadius r = dyadicRadius r := by
  simp [stullRadius, dyadicRadius, inv_pow]

private theorem recovery_scalar_dist (k : ℕ) (d : ℝ) :
    dist ((euclideanPresentation 1).ι k) (euclideanOne d) =
      |(stullRationalCenter 1 k 0 : ℝ) - d| := by
  rw [stullRationalCenter_ι, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg,
    Real.dist_eq]
  rfl

/-- Lift the ordinary precision seed in its own oracle. The decoder cap is computable
from the parameter word and `r`, even though no shortest centre is computably selected. -/
private theorem recovery_seed_cap (B : Set ℕ) :
    ∃ k : ℕ, ∀ (ε η : ℚ) (r : ℕ) (y : PlanePoint), 0 ≤ ε → 0 ≤ η →
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) ≤
        ((η : ℝ) + (ε : ℝ)/2) * r →
      ∃ fine : StullRatPoint, dist (rationalPoint fine) y < stullRadius (r+12) ∧
        oraclePrefixComplexityNat B (stullVectorCode 2 fine) [] ≤
          stullRecoveryCap k (stullParameterWord ε η, r) := by
  obtain ⟨c, _, hlift⟩ := stull_refine_short_center B
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  let k := ⌈c⌉₊ + a
  refine ⟨k, ?_⟩
  intro ε η r y hε hη hy
  obtain ⟨q, hq, hmin⟩ := stull_initialCenter_attained B y r []
  obtain ⟨p, hp, hcost⟩ := hlift y r [] q hq
  rw [← hmin] at hcost
  have hadv : (advisedPrecisionComplexityNat 2 B y r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) + a := by
    exact_mod_cast ha [] y r
  have hk : c + a ≤ (k : ℝ) := by
    simpa only [k, Nat.cast_add, add_comm] using add_le_add_right (Nat.le_ceil c) (a : ℝ)
  have hcap := (stullRecoveryCap_bounds k r ![ε, η] (by simpa) (by simpa)).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcap
  refine ⟨p, hp, ?_⟩
  exact_mod_cast (show (oraclePrefixComplexityNat B (stullVectorCode 2 p) [] : ℝ) ≤
    (stullRecoveryCap k (stullParameterWord ε η, r) : ℝ) by
      unfold stullParameterWord
      linarith only [hcost, hadv, hy, hk, hcap])

/-- The explicit first-hit budget, before using `log r → ∞`. In particular no
oracle-dependent constant multiplies `log r`. -/
private theorem recovery_cost_at_cap (B O : Set ℕ) (x : PlanePoint)
    (hBO : charOracle (oracleJoin B (pointOracle x)) ≤ᵀ charOracle O) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε η : ℚ) (r t : ℕ) (y : PlanePoint) (σ : ℝ),
      0 < ε → 0 ≤ η → t < r → 0 < σ →
      let L := Real.logb 2 ((r : ℝ) + 2)
      let H := 2 * L + k + 3
      H < (ε : ℝ) * r / 2 →
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) ≤
        ((η : ℝ) + (ε : ℝ)/2) * r →
      Cholak.LemmaNineSeparation B x y r t σ ε η →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
          (euclideanOne (dist x y)) y r t : ℝ) + (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
          (3 * (ε : ℝ) * r + 2 * H) / σ + 8 * L + C := by
  let J := oracleJoin B (pointOracle x)
  obtain ⟨k, hseed⟩ := recovery_seed_cap B
  obtain ⟨c, hc, hrec⟩ := stull_recovery_distance_of_slope B x
    (stullRecoveryCap k) (stullRecoveryCap_computable k)
  obtain ⟨p₀, hpar⟩ := oraclePrefixComplexityNat_mono_oracle_conditional ∅ J (recovery_empty_le J)
  obtain ⟨m, hsim⟩ := oraclePrefixComplexityNat_mono_oracle_conditional J O hBO
  obtain ⟨d, hd, hchain⟩ := stull_prefix_conditional_chain O
  obtain ⟨a, ha⟩ := ordinaryConditional_le_emptyAdvice 2 2 (by decide) (by decide) O
  obtain ⟨b, hb⟩ := advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
    1 2 (by decide) (by decide) O
  let D : ℝ := c + p₀ + m + d
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨k, D + a + b, by positivity, ?_⟩
  intro ε η r t y σ hε hη ht hσ L H hH hy hsep
  let θ := stullParameterWord ε η
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hH₀ : 0 ≤ H := by dsimp only [H]; positivity
  have hupper := (stullRecoveryCap_bounds k r ![ε, η] (by simpa using hε.le) (by simpa)).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hupper
  have hcap : (stullRecoveryCap k (θ, r) : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2)*r + H := by
    dsimp only [θ, stullParameterWord, H, L]
    linarith only [hupper]
  obtain ⟨fine, hfine, hf⟩ := hseed ε η r y hε.le hη hy
  have hs : StullCircleSeparationSlope B x y r t σ ε η [] := by
    intro z hz hloc hcircle hscale
    rw [recovery_radius] at hloc
    exact (hsep z hz hloc hcircle hscale).trans (by exact_mod_cast
      precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 B z r)
  have hθ : (oracleComplexity J θ : ℝ) ≤ (oracleComplexity ∅ θ : ℝ) + p₀ := by
    exact_mod_cast hpar θ []
  let K := advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
    (euclideanOne (dist x y)) y r t []
  let cost := (K : ℝ) + (oracleComplexity ∅ θ : ℝ) + (3*(ε : ℝ)*r + 2*H)/σ + 8*L + D
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hky : advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t [] ≤
      ⌊cost⌋₊ := by
    apply advisedConditionalPrecisionComplexityNat_le_of_centers
    intro j hj
    obtain ⟨i, hi, hiK⟩ := advisedConditionalPrecisionComplexityNat_output_at_condition
      1 2 (by decide) (by decide) O (euclideanOne (dist x y)) y r t [] j hj
    let q := stullRationalCenter 2 j
    let v := stullRationalCenter 1 i
    have hq : dist (rationalPoint q) y < stullRadius t := by
      simpa only [recovery_radius, stullRationalCenter_ι, rationalPoint, q] using hj
    have hv : |(v 0 : ℝ) - dist x y| < stullRadius r := by
      simpa only [recovery_radius, recovery_scalar_dist, v] using hi
    obtain ⟨p, hp, hlen⟩ := hrec θ [] y r t σ ε η H q v fine hσ ht hε'.le hH₀ hH hcap hf
      hfine hq hv hs
    refine ⟨decodeBits (stullVectorCode 2 p), ?_, ?_⟩
    · rw [stullRationalCenter_explicit_ι, ← recovery_radius]
      exact hp
    · rw [stullRationalCenter_explicit_code, stullRationalCenter_code 2 j]
      apply Nat.le_floor
      let w := stullVectorCode 2 p
      let u := stullVectorCode 2 q
      let z := stullVectorCode 1 v
      let ctx := pairCode (pairCode z u) []
      have hsim' : (oraclePrefixComplexityNat O w ctx : ℝ) ≤
          (oraclePrefixComplexityNat J w ctx : ℝ) + m := by exact_mod_cast hsim w ctx
      have hiK' : (oraclePrefixComplexityNat O z (pairCode u []) : ℝ) ≤ (K : ℝ) := by
        rw [stullRationalCenter_code, stullRationalCenter_code] at hiK
        exact_mod_cast hiK
      change (oraclePrefixComplexityNat J w ctx : ℝ) ≤
        (oracleComplexity J θ : ℝ) + (3*(ε : ℝ)*r + 2*H)/σ + 8*L + c at hlen
      change (oraclePrefixComplexityNat O w (pairCode u []) : ℝ) ≤ _
      have hstep := hchain w u z []
      change _ ≤ _ + (oraclePrefixComplexityNat O w ctx : ℝ) + d at hstep
      dsimp only [cost, D]
      linarith only [hstep, hiK', hsim', hlen, hθ]
  have hsum := (ha y y r t).trans (Nat.add_le_add_right hky a)
  have hsum' : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
      (⌊cost⌋₊ : ℝ) + a := by exact_mod_cast hsum
  have hb' : (K : ℝ) ≤ (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
      (euclideanOne (dist x y)) y r t : ℝ) + b := by exact_mod_cast hb [] (euclideanOne (dist x y)) y r t
  have hfloor := Nat.floor_le hcost
  dsimp only [cost] at hfloor
  change _ ≤ _ + (oracleComplexity ∅ θ : ℝ) + _ + _ + _
  linarith only [hsum', hfloor, hb']

/-- Fiedler–Stull 2408.00889 Lemma 20 with an explicit asymptotic logarithmic charge;
`B` is the oracle of the hypotheses. Any oracle `O` computing `(B,x)` can be used on
*both* sides of the conclusion. The threshold precedes the slope, target and cap level. -/
theorem pinnedRecovery_logarithmic_cost (B O : Set ℕ) (x : PlanePoint)
    (hBO : charOracle (oracleJoin B (pointOracle x)) ≤ᵀ charOracle O) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (σ : ℝ) (y : PlanePoint) (η : ℚ) (t : ℕ),
      0 < σ → σ ≤ 1 → 0 ≤ η → t < r →
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius r) : ℝ) ≤
        ((η : ℝ) + (ε : ℝ)/2) * r →
      Cholak.LemmaNineSeparation B x y r t σ ε η →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
          (euclideanOne (dist x y)) y r t : ℝ) + 3 * (ε : ℝ) * r / σ +
          (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) + 13 * Real.logb 2 (r : ℝ) / σ := by
  obtain ⟨k, C, hC, hrec⟩ := recovery_cost_at_cap B O x hBO
  obtain ⟨N, -, hN⟩ := fibreFirstHit_annular_error_threshold (k + 3) ε (by exact_mod_cast hε)
  have htend : Tendsto (fun r : ℕ => Real.logb 2 (r : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ),
    htend.eventually_ge_atTop (18 + 2*(k : ℝ) + C)] with r hr hr₂ hrC
  intro σ y η t hσ hσ₁ hη ht hy hs
  let L := Real.logb 2 ((r : ℝ) + 2)
  let H := 2 * L + k + 3
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hk : 2 ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hH : H < (ε : ℝ) * r / 2 := by
    have h := hN r hr
    change ((k : ℝ) + 3) * L + _ < _ at h
    dsimp only [H]
    linarith only [h, mul_le_mul_of_nonneg_right hk hL]
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr₂
  have hL' : L ≤ Real.logb 2 (r : ℝ) + 1 := by
    calc L ≤ Real.logb 2 ((r : ℝ)*2) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
         _ = _ := by rw [Real.logb_mul (by linarith) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have hnum : 2*H + (8*L+C)*σ ≤ 13 * Real.logb 2 (r : ℝ) := by
    have hmul := mul_le_of_le_one_right (show 0 ≤ 8*L+C by positivity) hσ₁
    dsimp only [H]
    linarith only [hrC, hL', hmul]
  have hover : 2*H/σ + (8*L+C) ≤ 13 * Real.logb 2 (r : ℝ) / σ := by
    simpa only [add_div, mul_div_cancel_right₀ _ hσ.ne'] using
      (div_le_div_iff_of_pos_right hσ).mpr hnum
  have h := hrec ε η r t y σ hε hη ht hσ hH hy hs
  change _ ≤ _ + _ + (3*(ε : ℝ)*r + 2*H)/σ + 8*L + C at h
  rw [add_div] at h
  linarith only [h, hover]

/-- Fiedler–Stull 2309.11701 Lemma 15: ordinary seed and circle bounds, and an
asymptotic coefficient `13` independent of `A`, `x` and `ε`. It is the onset
of the bound, not its coefficient, that depends on these fixed parameters. -/
theorem fs2309_lemma15_logarithmic (A : Set ℕ) (x : PlanePoint) (ε : ℚ) (hε : 0 < ε) :
    let O := oracleJoin A (pointOracle x)
    ∀ᶠ r : ℕ in atTop, ∀ (y : PlanePoint) (η : ℚ) (t : ℕ), 0 < η → t < r →
      (precisionComplexityNat (euclideanPresentation 2) ∅ y (dyadicRadius r) : ℝ) ≤
        ((η : ℝ) + (ε : ℝ)/2) * r →
      Cholak.LemmaNineSeparation ∅ x y r t 1 ε η →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) O y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) O
          (euclideanOne (dist x y)) y r t : ℝ) + 3 * (ε : ℝ) * r +
          (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) + 13 * Real.logb 2 (r : ℝ) := by
  let O := oracleJoin A (pointOracle x)
  have hO := oracle_joins_least ∅ (pointOracle x) O (recovery_empty_le O) (oracle_joins_right A _)
  filter_upwards [pinnedRecovery_logarithmic_cost ∅ O x hO ε hε] with r hr
  intro y η t hη ht hy hs
  simpa only [div_one] using hr 1 y η t one_pos le_rfl hη.le ht hy hs

end Kolmogorov.PointToSet
