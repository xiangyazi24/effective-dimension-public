/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryCap
import EffectiveDimension.Distance.PinnedRecoveryComposition
import EffectiveDimension.Projections.ConditionalOracleSimulation

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open Filter Asymptotics
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

/-- Canonical unrelativized parameter word of the two rational numbers. -/
def stullParameterWord (ε η : ℚ) : BitString :=
  stullVectorCode 2 ![ε,η]

private theorem stull_empty_reducible (A : Set ℕ) :
    TuringReducible (charOracle (∅ : Set ℕ)) (charOracle A) := by
  change PartrecIn {charOracle A} (charOracle (∅ : Set ℕ))
  exact (ComputableIn.const (0 : ℕ)).partrecIn.of_eq (fun _ => by simp [charOracle])

private theorem stull_logarithmic_threshold (C ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      2 * Real.logb 2 ((r : ℝ)+2) + C + 3 < ε * (r : ℝ) / 2 := by
  have hlog : Real.logb (2 : ℝ) =o[atTop] id := Real.isLittleO_logb_id_atTop
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((isLittleO_iff.mp hlog)
    (show 0 < ε/8 by positivity))
  let N : ℕ := max 2 (max ⌈R⌉₊ ⌈(max (C+5) 0)/(ε/8)⌉₊)
  refine ⟨N,?_⟩
  intro r hr
  have hr2 : (2 : ℝ) ≤ r := by
    exact_mod_cast (le_trans (le_max_left _ _) hr : 2 ≤ r)
  have hRN : ⌈R⌉₊ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hRR : R ≤ (r : ℝ) := Nat.ceil_le.mp hRN
  have hreg := hR (r:ℝ) hRR
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (show (0:ℝ) ≤ r by positivity)] at hreg
  have hsmall : Real.logb 2 (r:ℝ) ≤ ε/8 * (r:ℝ) :=
    (le_abs_self _).trans hreg
  have hmax : (max (C+5) 0)/(ε/8) ≤ (r : ℝ) := Nat.ceil_le.mp
    (show ⌈(max (C+5) 0)/(ε/8)⌉₊ ≤ r from
      (le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hb := (div_le_iff₀ (show 0 < ε/8 by positivity)).mp hmax
  have hC : C+5 ≤ ε/8 * (r : ℝ) := by
    rw [mul_comm]
    exact (le_max_left _ _).trans hb
  have hcomp := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
    (by positivity : 0 < (r : ℝ)+2)
    (show (r : ℝ)+2 ≤ 2*(r : ℝ) by linarith)
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (r : ℝ) ≠ 0),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)] at hcomp
  have hpos : 0 < ε * (r : ℝ) := mul_pos hε (by linarith)
  linarith only [hsmall,hC,hcomp,hpos]

/-- Competitor lower bound with the exact open neighborhood, circle, and
allowed separation endpoint of the finite-condition recovery theorem. -/
def StullCircleSeparation (A : Set ℕ) (x y : Plane) (r t : ℕ)
    (ε η : ℚ) (σ : BitString) : Prop :=
  ∀ z : Plane, z ≠ y → dist z y < stullRadius t →
    dist x z = dist x y → -Real.logb 2 (dist z y) ≤ (r : ℝ) →
    (η : ℝ) * (r : ℝ) + min ((ε : ℝ) * (r : ℝ))
      ((r : ℝ) + Real.logb 2 (dist z y) - (ε : ℝ) * (r : ℝ)) ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ)

/-- Slope-`τ` competitor lower bound: the expensive branch is
`τ (r + log₂ |z - y|) - ε r` (Fiedler–Stull, 2408.00889, Lemma 20). -/
def StullCircleSeparationSlope (A : Set ℕ) (x y : Plane) (r t : ℕ) (τ : ℝ)
    (ε η : ℚ) (σ : BitString) : Prop :=
  ∀ z : Plane, z ≠ y → dist z y < stullRadius t →
    dist x z = dist x y → -Real.logb 2 (dist z y) ≤ (r : ℝ) →
    (η : ℝ) * (r : ℝ) + min ((ε : ℝ) * (r : ℝ))
      (τ * ((r : ℝ) + Real.logb 2 (dist z y)) - (ε : ℝ) * (r : ℝ)) ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ)

/-- Slope-`τ` sharp recovery bound at arbitrary rational condition centers
(Fiedler–Stull, 2408.00889, Lemma 20). The constant and the threshold do
not depend on `τ ∈ (0,1]`. -/
theorem stull_recovery_bound_at_centers_slope (A : Set ℕ) (x : Plane) :
    let B := oracleJoin A (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
      ∀ (τ : ℝ) (y : Plane) (η : ℚ) (σ : BitString) (r t : ℕ), 0 < τ → τ ≤ 1 →
        0 ≤ η → N ≤ r → t < r →
        (advisedPrecisionComplexityNat 2 A y r σ : ℝ) ≤
          ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) →
        StullCircleSeparationSlope A x y r t τ ε η σ →
        ∀ (q : StullRatPoint) (v : Fin 1 → ℚ),
          dist (rationalPoint q) y < stullRadius t →
          |(v 0 : ℝ) - dist x y| < stullRadius r →
          ∃ p : StullRatPoint, dist (rationalPoint p) y < stullRadius r ∧
            (oraclePrefixComplexityNat B (stullVectorCode 2 p)
              (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,σ)) : ℝ) ≤
              (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
                3*(ε : ℝ)*(r : ℝ)/τ + (C*Real.logb 2 ((r : ℝ)+2) + C)/τ := by
  let B := oracleJoin A (pointOracle x)
  obtain ⟨cLift,hLift₀,hLift⟩ := stull_refine_short_center A
  let cCap := ⌈cLift⌉₊
  obtain ⟨cPrep,hPrep₀,hPrep⟩ :=
    stull_recovery_distance_of_slope A x (stullRecoveryCap cCap)
      (stullRecoveryCap_computable cCap)
  obtain ⟨cO,hO⟩ := oraclePrefixComplexityNat_mono_oracle_conditional (∅ : Set ℕ) B
    (stull_empty_reducible B)
  let C := cPrep + (cO : ℝ) + 2*(cCap : ℝ) + 18
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁ : 12 ≤ C := by
    dsimp [C]
    have : 0 ≤ (cO : ℝ) := by positivity
    have : 0 ≤ (cCap : ℝ) := by positivity
    linarith
  refine ⟨C,hC,?_⟩
  intro ε hε
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨N,hN⟩ := stull_logarithmic_threshold (cCap : ℝ) ε hε'
  refine ⟨N,?_⟩
  intro τ y η σ r t hτ hτ1 hη hr ht hI hS q v hq hv
  let θ := stullParameterWord ε η
  let uCap := stullRecoveryCap cCap (θ,r)
  let overhead := 2*Real.logb 2 ((r : ℝ)+2) + (cCap : ℝ)+3
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hO₀ : 0 ≤ overhead := by dsimp [overhead]; positivity
  obtain ⟨hCapLow,hCapHigh⟩ := stullRecoveryCap_bounds cCap r ![ε,η]
    (by simpa using hε.le) (by simpa using hη)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hCapLow hCapHigh
  change ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) +
    2*Real.logb 2 ((r : ℝ)+2) + cCap ≤ (uCap : ℝ) at hCapLow
  change (uCap : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) +
    2*Real.logb 2 ((r : ℝ)+2) + cCap + 3 at hCapHigh
  have hcap : (uCap : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2)*(r : ℝ) + overhead := by
    dsimp only [overhead]
    linarith only [hCapHigh]
  obtain ⟨q₀,hq₀,hmin⟩ := stull_initialCenter_attained A y r σ
  obtain ⟨fine,hfine,hfine'⟩ := hLift y r σ q₀ hq₀
  rw [← hmin] at hfine'
  have hcost : oraclePrefixComplexityNat A (stullVectorCode 2 fine) σ ≤ uCap := by
    have hh := Nat.le_ceil cLift
    exact_mod_cast (show (oraclePrefixComplexityNat A (stullVectorCode 2 fine) σ : ℝ) ≤
      (uCap : ℝ) by linarith only [hfine',hI,hCapLow,hh])
  have hOsmall : overhead < (ε : ℝ)*(r : ℝ)/2 := hN r hr
  obtain ⟨p,hp,hK⟩ := hPrep θ σ y r t τ ε η overhead q v fine hτ ht hε'.le hO₀ hOsmall
    hcap hcost hfine hq hv hS
  have hΘ : (oracleComplexity B θ : ℝ) ≤ (oracleComplexity ∅ θ : ℝ) + cO := by
    exact_mod_cast hO θ []
  have hBudget := mul_le_mul_of_nonneg_right hC₁ hlog
  have hrest₀ : 0 ≤ 8*Real.logb 2 ((r : ℝ)+2) + cPrep + (cO : ℝ) := by positivity
  have hrest : 8*Real.logb 2 ((r : ℝ)+2) + cPrep + (cO : ℝ) ≤
      (8*Real.logb 2 ((r : ℝ)+2) + cPrep + (cO : ℝ))/τ :=
    (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hrest₀ hτ1)
  have hsum : (3*(ε : ℝ)*(r : ℝ) + 2*overhead)/τ +
      (8*Real.logb 2 ((r : ℝ)+2) + cPrep + (cO : ℝ))/τ ≤
      3*(ε : ℝ)*(r : ℝ)/τ + (C*Real.logb 2 ((r : ℝ)+2) + C)/τ := by
    rw [← add_div, ← add_div]
    apply (div_le_div_iff_of_pos_right hτ).mpr
    dsimp [overhead]
    dsimp [C] at hBudget ⊢
    have : 0 ≤ (cO : ℝ) := by positivity
    have : 0 ≤ (cCap : ℝ) := by positivity
    linarith only [hBudget, hPrep₀, this, hlog]
  refine ⟨p,hp,?_⟩
  change _ ≤ (oracleComplexity ∅ θ : ℝ) + _ + _
  linarith only [hK,hΘ,hrest,hsum]

/-- The fully instantiated sharp bound at arbitrary rational condition
centers. The constant precedes the parameters, advice and centers, and
the precision threshold does not depend on the cap level or advice. -/
theorem stull_recovery_bound_at_centers (A : Set ℕ) (x : Plane) :
    let B := oracleJoin A (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
      ∀ (y : Plane) (η : ℚ) (σ : BitString) (r t : ℕ), 0 ≤ η → N ≤ r → t < r →
        (advisedPrecisionComplexityNat 2 A y r σ : ℝ) ≤
          ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) →
        StullCircleSeparation A x y r t ε η σ →
        ∀ (q : StullRatPoint) (v : Fin 1 → ℚ),
          dist (rationalPoint q) y < stullRadius t →
          |(v 0 : ℝ) - dist x y| < stullRadius r →
          ∃ p : StullRatPoint, dist (rationalPoint p) y < stullRadius r ∧
            (oraclePrefixComplexityNat B (stullVectorCode 2 p)
              (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,σ)) : ℝ) ≤
              (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
                3*(ε : ℝ)*(r : ℝ) + C*Real.logb 2 ((r : ℝ)+2) + C := by
  let B := oracleJoin A (pointOracle x)
  obtain ⟨cLift,hLift₀,hLift⟩ := stull_refine_short_center A
  let cCap := ⌈cLift⌉₊
  obtain ⟨cPrep,hPrep₀,hPrep⟩ :=
    stull_recovery_distance A x (stullRecoveryCap cCap) (stullRecoveryCap_computable cCap)
  obtain ⟨cO,hO⟩ := oraclePrefixComplexityNat_mono_oracle_conditional (∅ : Set ℕ) B
    (stull_empty_reducible B)
  let C := cPrep + (cO : ℝ) + 2*(cCap : ℝ) + 18
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁ : 12 ≤ C := by
    dsimp [C]
    have : 0 ≤ (cO : ℝ) := by positivity
    have : 0 ≤ (cCap : ℝ) := by positivity
    linarith
  refine ⟨C,hC,?_⟩
  intro ε hε
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨N,hN⟩ := stull_logarithmic_threshold (cCap : ℝ) ε hε'
  refine ⟨N,?_⟩
  intro y η σ r t hη hr ht hI hS q v hq hv
  let θ := stullParameterWord ε η
  let uCap := stullRecoveryCap cCap (θ,r)
  let overhead := 2*Real.logb 2 ((r : ℝ)+2) + (cCap : ℝ)+3
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hO₀ : 0 ≤ overhead := by dsimp [overhead]; positivity
  obtain ⟨hCapLow,hCapHigh⟩ := stullRecoveryCap_bounds cCap r ![ε,η]
    (by simpa using hε.le) (by simpa using hη)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hCapLow hCapHigh
  change ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) +
    2*Real.logb 2 ((r : ℝ)+2) + cCap ≤ (uCap : ℝ) at hCapLow
  change (uCap : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) +
    2*Real.logb 2 ((r : ℝ)+2) + cCap + 3 at hCapHigh
  have hcap : (uCap : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2)*(r : ℝ) + overhead := by
    dsimp only [overhead]
    linarith only [hCapHigh]
  obtain ⟨q₀,hq₀,hmin⟩ := stull_initialCenter_attained A y r σ
  obtain ⟨fine,hfine,hfine'⟩ := hLift y r σ q₀ hq₀
  rw [← hmin] at hfine'
  have hcost : oraclePrefixComplexityNat A (stullVectorCode 2 fine) σ ≤ uCap := by
    have hh := Nat.le_ceil cLift
    exact_mod_cast (show (oraclePrefixComplexityNat A (stullVectorCode 2 fine) σ : ℝ) ≤
      (uCap : ℝ) by linarith only [hfine',hI,hCapLow,hh])
  have hOsmall : overhead < (ε : ℝ)*(r : ℝ)/2 := hN r hr
  obtain ⟨p,hp,hK⟩ := hPrep θ σ y r t ε η overhead q v fine ht hε'.le hO₀ hOsmall
    hcap hcost hfine hq hv hS
  have hΘ : (oracleComplexity B θ : ℝ) ≤ (oracleComplexity ∅ θ : ℝ) + cO := by
    exact_mod_cast hO θ []
  have hBudget := mul_le_mul_of_nonneg_right hC₁ hlog
  refine ⟨p,hp,?_⟩
  change _ ≤ (oracleComplexity ∅ θ : ℝ) + _ + _ + _
  dsimp [overhead] at hK
  dsimp [C] at hBudget ⊢
  linarith only [hK,hΘ,hBudget]

end Kolmogorov.PointToSet
