/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceConditionalChain
import EffectiveDimension.Projections.ConditionalOracleSimulation
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.Projections.UniformLocalEstimates
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import Mathlib.Tactic

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

noncomputable section

private theorem stull_empty_oracle_reducible (A : Set ℕ) :
    TuringReducible (charOracle (∅ : Set ℕ)) (charOracle A) := by
  change PartrecIn {charOracle A} (charOracle (∅ : Set ℕ))
  exact (ComputableIn.const (0 : ℕ)).partrecIn.of_eq (fun _ => by simp [charOracle])

private theorem stullRadius_toDyadic (r : ℕ) :
    stullRadius r = dyadicRadius r := by
  simp [stullRadius,dyadicRadius,inv_pow]

/-- Ordinary seed information can be used in the recovery cap after paying
the fixed empty-oracle advice overhead. The geometric decoder still runs
with the pin oracle. Fiedler–Stull, arXiv:2309.11701v1, Lemma 15. -/
private theorem stull_recovery_bound_at_centers_ordinary (A : Set ℕ) (x : Plane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
      ∀ (y : Plane) (η : ℚ) (r t : ℕ),
        0 ≤ η → N ≤ r → t < r →
        (precisionComplexityNat (euclideanPresentation 2) ∅ y
          (dyadicRadius r) : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) →
        StullCircleSeparation ∅ x y r t ε η [] →
        ∀ (q : StullRatPoint) (v : Fin 1 → ℚ),
          dist (rationalPoint q) y < stullRadius t →
          |(v 0 : ℝ) - dist x y| < stullRadius r →
          ∃ p : StullRatPoint, dist (rationalPoint p) y < stullRadius r ∧
            (oraclePrefixComplexityNat (oracleJoin A (pointOracle x))
              (stullVectorCode 2 p)
              (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,[])) : ℝ) ≤
              (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
                3*(ε : ℝ)*(r : ℝ) + C*Real.logb 2 ((r : ℝ)+2) + C := by
  let B₀ := oracleJoin (∅ : Set ℕ) (pointOracle x)
  let B := oracleJoin A (pointOracle x)
  obtain ⟨cLift,hLift₀,hLift⟩ := stull_refine_short_center (∅ : Set ℕ)
  let cCap := ⌈cLift⌉₊
  obtain ⟨cAdvice,hAdvice⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 (∅ : Set ℕ)
  let cCapTotal := cCap + cAdvice
  obtain ⟨cPrep,hPrep₀,hPrep⟩ :=
    stull_recovery_distance (∅ : Set ℕ) x
      (stullRecoveryCap cCapTotal) (stullRecoveryCap_computable cCapTotal)
  obtain ⟨cO,hO⟩ :=
    oraclePrefixComplexityNat_mono_oracle_conditional (∅ : Set ℕ) B₀
      (stull_empty_oracle_reducible B₀)
  have hB₀B : charOracle B₀ ≤ᵀ charOracle B :=
    oracle_joins_least (∅ : Set ℕ) (pointOracle x) B
      (stull_empty_oracle_reducible B) (oracle_joins_right A (pointOracle x))
  obtain ⟨cSim,hSim⟩ :=
    oraclePrefixComplexityNat_mono_oracle_conditional B₀ B hB₀B
  let C := (cPrep : ℝ) + (cO : ℝ) + (cSim : ℝ) +
    2*(cCapTotal : ℝ) + 18
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁ : 12 ≤ C := by
    dsimp [C]
    have hp : 0 ≤ (cPrep : ℝ) := by positivity
    have ho : 0 ≤ (cO : ℝ) := by positivity
    have hs : 0 ≤ (cSim : ℝ) := by positivity
    have hc : 0 ≤ (cCapTotal : ℝ) := by positivity
    linarith
  refine ⟨C,hC,?_⟩
  intro ε hε
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  let D : ℝ := max 2 ((cCapTotal : ℝ) + 3)
  obtain ⟨N,_,hN⟩ := fibreFirstHit_annular_error_threshold D (ε : ℝ) hε'
  refine ⟨N,?_⟩
  intro y η r t hη hr ht hI hS q v hq hv
  let θ := stullParameterWord ε η
  let uCap := stullRecoveryCap cCapTotal (θ,r)
  let overhead := 2*Real.logb 2 ((r : ℝ)+2) + (cCapTotal : ℝ)+3
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hO₀ : 0 ≤ overhead := by dsimp [overhead]; positivity
  obtain ⟨hCapLow,hCapHigh⟩ := stullRecoveryCap_bounds cCapTotal r ![ε,η]
    (by simpa using hε.le) (by simpa using hη)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hCapLow hCapHigh
  change ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) +
    2*Real.logb 2 ((r : ℝ)+2) + (cCapTotal : ℝ) ≤ (uCap : ℝ) at hCapLow
  change (uCap : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) +
    2*Real.logb 2 ((r : ℝ)+2) + (cCapTotal : ℝ) + 3 at hCapHigh
  have hcap : (uCap : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2)*(r : ℝ) + overhead := by
    dsimp only [overhead]
    linarith only [hCapHigh]
  have hAdvNat := hAdvice [] y r
  have hAdvReal :
      (advisedPrecisionComplexityNat 2 (∅ : Set ℕ) y r [] : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ y
          (dyadicRadius r) : ℝ) + (cAdvice : ℝ) := by
    exact_mod_cast hAdvNat
  have hAdvBound :
      (advisedPrecisionComplexityNat 2 (∅ : Set ℕ) y r [] : ℝ) ≤
        ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) + (cAdvice : ℝ) := by
    linarith only [hAdvReal,hI]
  obtain ⟨q₀,hq₀,hmin⟩ := stull_initialCenter_attained (∅ : Set ℕ) y r []
  obtain ⟨fine,hfine,hfine'⟩ := hLift y r [] q₀ hq₀
  rw [← hmin] at hfine'
  have hCeil : (cLift : ℝ) ≤ (cCap : ℝ) := Nat.le_ceil cLift
  have hCapTotalCast : (cCapTotal : ℝ) = (cCap : ℝ) + (cAdvice : ℝ) := by
    simp only [cCapTotal, Nat.cast_add]
  rw [hCapTotalCast] at hCapLow
  have hcostReal :
      (oraclePrefixComplexityNat (∅ : Set ℕ) (stullVectorCode 2 fine) [] : ℝ) ≤
        (uCap : ℝ) := by
    linarith only [hfine',hAdvBound,hCapLow,hCeil]
  have hcost :
      oraclePrefixComplexityNat (∅ : Set ℕ) (stullVectorCode 2 fine) [] ≤ uCap := by
    exact_mod_cast hcostReal
  have hD₂ : (2 : ℝ) ≤ D := le_max_left _ _
  have hDcap : (cCapTotal : ℝ) + 3 ≤ D := le_max_right _ _
  have hDlog := mul_le_mul_of_nonneg_right hD₂ hlog
  have hOverhead : overhead ≤ D * Real.logb 2 ((r : ℝ)+2) + D := by
    dsimp only [overhead]
    linarith only [hDlog,hDcap]
  have hOsmall : overhead < (ε : ℝ)*(r : ℝ)/2 := by
    have hStrict := hOverhead.trans_lt (hN r hr)
    linarith only [hStrict]
  obtain ⟨p,hp,hK⟩ := hPrep θ [] y r t ε η overhead q v fine ht hε'.le
    hO₀ hOsmall hcap hcost hfine hq hv hS
  have hTheta :
      (oracleComplexity B₀ θ : ℝ) ≤ (oracleComplexity (∅ : Set ℕ) θ : ℝ) +
        (cO : ℝ) := by
    exact_mod_cast hO θ []
  have hSim' :
      (oraclePrefixComplexityNat B (stullVectorCode 2 p)
        (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,[])) : ℝ) ≤
      (oraclePrefixComplexityNat B₀ (stullVectorCode 2 p)
        (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,[])) : ℝ) +
        (cSim : ℝ) := by
    exact_mod_cast hSim (stullVectorCode 2 p)
      (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,[]))
  have hSum : 2*overhead + 8*Real.logb 2 ((r : ℝ)+2) +
      (cPrep : ℝ) + (cO : ℝ) + (cSim : ℝ) ≤
      C*Real.logb 2 ((r : ℝ)+2) + C := by
    have hmul : 0 ≤ (C-12) * Real.logb 2 ((r : ℝ)+2) :=
      mul_nonneg (by linarith [hC₁]) hlog
    have hconst :
        (cPrep : ℝ) + (cO : ℝ) + (cSim : ℝ) +
          2*(cCapTotal : ℝ) + 6 ≤ C := by
      dsimp [C]
      linarith
    dsimp [overhead]
    linarith
  refine ⟨p,hp,?_⟩
  change (oraclePrefixComplexityNat B (stullVectorCode 2 p)
        (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,[])) : ℝ) ≤ _
  linarith only [hK,hTheta,hSim',hSum]

/-- The ordinary seed and competitor hypotheses give the eventual
three-precision recovery estimate. The scalar-to-plane chain is run under
the full pin oracle, not under the ordinary enumeration oracle. -/
private theorem stull_pinnedLemma12_ordinary (A : Set ℕ) (x : Plane) :
    let B := oracleJoin A (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
      ∀ (y : Plane) (η : ℚ) (r t : ℕ),
        0 ≤ η → N ≤ r → t < r →
        (precisionComplexityNat (euclideanPresentation 2) ∅ y
          (dyadicRadius r) : ℝ) ≤ ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) →
        StullCircleSeparation ∅ x y r t ε η [] →
        let θ := stullParameterWord ε η
        let budget := (oracleComplexity ∅ θ : ℝ) +
          3*(ε : ℝ)*(r : ℝ) +
          C*Real.logb 2 ((r : ℝ)+2) + C
        stullThreePrecisionComplexity B y (dist x y) r r t [] ≤
            (⌊budget⌋₊ : ENat) ∧
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
            B y y r t : ℝ) ≤
          (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            B (stullScalarPoint (dist x y)) y r t : ℝ) + budget := by
  let B := oracleJoin A (pointOracle x)
  obtain ⟨C₀,hC₀,hRecover⟩ := stull_recovery_bound_at_centers_ordinary A x
  obtain ⟨cChain,hChain₀,hChain⟩ := stull_prefix_conditional_chain B
  obtain ⟨cDecode,hDecode⟩ := oracle_condition_map_le B decodeFirst decodeFirst_computable
  have hPairEmpty : Computable (fun q : BitString => pairCode q ([] : BitString)) :=
    pairCode_computable.comp
      ((Computable.id : Computable (fun q : BitString => q)).pair (Computable.const []))
  obtain ⟨cEncode,hEncode⟩ := oracle_condition_map_le B
    (fun q : BitString => pairCode q []) hPairEmpty
  let extra := cChain + (cDecode : ℝ) + (cEncode : ℝ)
  have hExtra : 0 ≤ extra := by
    dsimp only [extra]
    exact add_nonneg (add_nonneg hChain₀ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  let C := C₀ + extra
  have hC : 0 ≤ C := add_nonneg hC₀ hExtra
  refine ⟨C,hC,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hRecover ε hε
  refine ⟨N,?_⟩
  intro y η r t hη hr ht hI hS
  let θ := stullParameterWord ε η
  let budget₀ := (oracleComplexity (∅ : Set ℕ) θ : ℝ) +
    3*(ε : ℝ)*(r : ℝ) + C₀*Real.logb 2 ((r : ℝ)+2) + C₀
  let budget := (oracleComplexity (∅ : Set ℕ) θ : ℝ) +
    3*(ε : ℝ)*(r : ℝ) + C*Real.logb 2 ((r : ℝ)+2) + C
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hBudget₀ : 0 ≤ budget₀ := by dsimp [budget₀]; positivity
  have hBudget : 0 ≤ budget := by dsimp [budget]; positivity
  have hBudgetGap : budget₀ + extra ≤ budget := by
    calc
      budget₀ + extra ≤ budget₀ + extra + extra * Real.logb 2 ((r : ℝ)+2) :=
        le_add_of_nonneg_right (mul_nonneg hExtra hlog)
      _ = budget := by
        dsimp only [budget₀,budget,C]
        ring
  have hThree₀ :
      stullThreePrecisionComplexity B y (dist x y) r r t [] ≤
        (⌊budget₀⌋₊ : ENat) := by
    unfold stullThreePrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => iSup_le fun k => iSup_le fun hk => ?_
    let q := stullRationalCenter 2 j
    let v := stullRationalCenter 1 k
    have hq : dist (rationalPoint q) y < stullRadius t := by
      rw [stullRadius_toDyadic]
      simpa only [stullRationalCenter_ι,rationalPoint,q] using hj
    have hv : |(v 0 : ℝ) - dist x y| < stullRadius r := by
      rw [stullRadius_toDyadic]
      have hCenter : (euclideanPresentation 1).ι k =
          euclideanOne (v 0 : ℝ) := by
        rw [stullRationalCenter_ι]
        apply PiLp.ext
        intro j'
        have hj' : j' = 0 := Fin.eq_zero j'
        subst j'
        rfl
      have hk' : dist ((euclideanPresentation 1).ι k)
          (euclideanOne (dist x y)) < dyadicRadius r := hk
      rw [hCenter, euclideanOne_dist, Real.dist_eq] at hk'
      exact hk'
    obtain ⟨p,hp,hpK⟩ := hN y η r t hη hr ht hI hS q v hq hv
    refine iInf_le_of_le (decodeBits (stullVectorCode 2 p)) ?_
    refine iInf_le_of_le ?_ ?_
    · rw [stullRationalCenter_explicit_ι,← stullRadius_toDyadic]
      exact hp
    · rw [stullRationalCenter_explicit_code,stullRationalCenter_code 1 k,
        stullRationalCenter_code 2 j]
      exact ENat.natCast_le_natCast.mpr (Nat.le_floor hpK)
  have hThree :
      stullThreePrecisionComplexity B y (dist x y) r r t [] ≤
        (⌊budget⌋₊ : ENat) := by
    have hle : budget₀ ≤ budget :=
      (le_add_of_nonneg_right hExtra).trans hBudgetGap
    have hfloor : ⌊budget₀⌋₊ ≤ ⌊budget⌋₊ := Nat.floor_mono hle
    exact hThree₀.trans (by exact_mod_cast hfloor)
  have hY : conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      B y y r t ≤
      conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
        B (stullScalarPoint (dist x y)) y r t + ⌊budget⌋₊ := by
    apply conditionalPrecisionComplexityNat_le_of_approximants
      2 2 (by decide) (by decide) B y y r t
    intro j hj
    obtain ⟨k,hk,hkK⟩ := conditionalPrecisionComplexityNat_output_at_approximation
      1 2 (by decide) (by decide) B (stullScalarPoint (dist x y)) y r t j hj
    obtain ⟨i,hi,hiK⟩ :=
      stullThreePrecisionComplexity_output_at_approximations
        B y (dist x y) r r t (⌊budget₀⌋₊) [] hThree₀ j k hj hk
    let ci := natBits (euclideanCanonicalIndex 2 i)
    let cj := natBits (euclideanCanonicalIndex 2 j)
    let ck := natBits (euclideanCanonicalIndex 1 k)
    refine ⟨i,hi,?_⟩
    change oraclePrefixComplexityNat B ci cj ≤
      conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
        B (stullScalarPoint (dist x y)) y r t + ⌊budget⌋₊
    change oraclePrefixComplexityNat B ck cj ≤
      conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
        B (stullScalarPoint (dist x y)) y r t at hkK
    change oraclePrefixComplexityNat B ci
      (pairCode (pairCode ck cj) []) ≤ ⌊budget₀⌋₊ at hiK
    have hDecodeNat := hDecode ck (pairCode cj [])
    simp only [decodeFirst_pairCode] at hDecodeNat
    have hEncodeNat := hEncode ci cj
    have hChain := hChain ci cj ck []
    have hDecodeReal :
        (oraclePrefixComplexityNat B ck (pairCode cj []) : ℝ) ≤
          (oraclePrefixComplexityNat B ck cj : ℝ) + (cDecode : ℝ) := by
      exact_mod_cast hDecodeNat
    have hEncodeReal :
        (oraclePrefixComplexityNat B ci cj : ℝ) ≤
          (oraclePrefixComplexityNat B ci (pairCode cj []) : ℝ) + (cEncode : ℝ) := by
      exact_mod_cast hEncodeNat
    have hChainReal :
        (oraclePrefixComplexityNat B ci (pairCode cj []) : ℝ) ≤
          (oraclePrefixComplexityNat B ck (pairCode cj []) : ℝ) +
            (oraclePrefixComplexityNat B ci (pairCode (pairCode ck cj) []) : ℝ) +
              cChain := hChain
    have hScalarReal :
        (oraclePrefixComplexityNat B ck cj : ℝ) ≤
          (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            B (stullScalarPoint (dist x y)) y r t : ℝ) := by
      exact_mod_cast hkK
    have hPlanarReal :
        (oraclePrefixComplexityNat B ci (pairCode (pairCode ck cj) []) : ℝ) ≤
          budget₀ := by
      have hNat :
          oraclePrefixComplexityNat B ci (pairCode (pairCode ck cj) []) ≤
            ⌊budget₀⌋₊ := hiK
      have hcast : (oraclePrefixComplexityNat B ci
          (pairCode (pairCode ck cj) []) : ℝ) ≤ (⌊budget₀⌋₊ : ℝ) := by
        exact_mod_cast hNat
      exact hcast.trans (Nat.floor_le hBudget₀)
    have hIndexReal :
        (oraclePrefixComplexityNat B ci cj : ℝ) ≤
          (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            B (stullScalarPoint (dist x y)) y r t : ℝ) + budget := by
      calc
        _ ≤ (oraclePrefixComplexityNat B ck cj : ℝ) + budget₀ + extra := by
          dsimp only [extra]
          linarith only [hEncodeReal,hChainReal,hDecodeReal,hPlanarReal]
        _ ≤ _ := by linarith only [hBudgetGap,hScalarReal]
    have hIndexNat :
        oraclePrefixComplexityNat B ci cj ≤
          conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            B (stullScalarPoint (dist x y)) y r t + ⌊budget⌋₊ := by
      by_contra hbad
      have hbad' :
          conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
              B (stullScalarPoint (dist x y)) y r t + ⌊budget⌋₊ + 1 ≤
            oraclePrefixComplexityNat B ci cj := by omega
      have hbadReal :
          (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
              B (stullScalarPoint (dist x y)) y r t : ℝ) +
            (⌊budget⌋₊ : ℝ) + 1 ≤
              (oraclePrefixComplexityNat B ci cj : ℝ) := by
        exact_mod_cast hbad'
      have hfloor : budget < (⌊budget⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one budget
      linarith only [hIndexReal,hbadReal,hfloor]
    exact hIndexNat
  have hYReal :
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        B y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
          B (stullScalarPoint (dist x y)) y r t : ℝ) + budget := by
    have hcast : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        B y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
          B (stullScalarPoint (dist x y)) y r t : ℝ) + (⌊budget⌋₊ : ℝ) := by
      exact_mod_cast hY
    have hfloor : (⌊budget⌋₊ : ℝ) ≤ budget := Nat.floor_le hBudget
    linarith only [hcast,hfloor]
  change stullThreePrecisionComplexity B y (dist x y) r r t [] ≤
      (⌊budget⌋₊ : ENat) ∧
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      B y y r t : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
        B (stullScalarPoint (dist x y)) y r t : ℝ) + budget
  exact ⟨hThree,hYReal⟩

/-- The ordinary-premise eventual form of Fiedler–Stull Lemma 15. The
ordinary seed and competitor complexities suffice for every fixed pin
oracle after an eventual logarithmic-overhead threshold. The literal
all-scale version is not established. Fiedler–Stull, arXiv:2309.11701v1,
Lemma 15. -/
theorem fs2309_lemma15_ordinary_eventual (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
      ∀ (y : PlanePoint) (η : ℚ) (r t : ℕ),
        0 < η → N ≤ r → t < r →
        (precisionComplexityNat (euclideanPresentation 2) ∅ y
          (dyadicRadius r) : ℝ) ≤ ((η : ℝ)+(ε : ℝ)/2)*r →
        (∀ w : PlanePoint, w ≠ y → dist w y < dyadicRadius t →
          dist x w = dist x y → dyadicRadius r ≤ dist w y →
          (η : ℝ)*r + min ((ε : ℝ)*r)
            ((r : ℝ) + Real.logb 2 (dist w y) - (ε : ℝ)*r) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅ w
            (dyadicRadius r) : ℝ)) →
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) (euclideanOne (dist x y)) y r t : ℝ) +
        3*(ε : ℝ)*r + (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
          C * Real.logb 2 ((r : ℝ)+2) + C := by
  obtain ⟨C,hC,h⟩ := stull_pinnedLemma12_ordinary A x
  refine ⟨C,hC,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,?_⟩
  intro y η r t hη hr ht hI hCompetitors
  have hSeparation : StullCircleSeparation (∅ : Set ℕ) x y r t ε η [] := by
    intro w hwy hwt hcircle hlog
    have hdpos : 0 < dist w y := dist_pos.mpr hwy
    have hlog' : -(r : ℝ) ≤ Real.logb 2 (dist w y) := by
      linarith
    have hpow :
        (2 : ℝ) ^ (-(r : ℝ)) ≤ dist w y :=
      (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hdpos).mp hlog'
    have hdist : dyadicRadius r ≤ dist w y := by
      simpa [dyadicRadius,Real.rpow_neg,Real.rpow_natCast,inv_pow] using hpow
    have hwt' : dist w y < dyadicRadius t := by
      simpa [stullRadius_toDyadic] using hwt
    have hLower := hCompetitors w hwy hwt' hcircle hdist
    have hCanonical := precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 ∅ w r
    have hCanonicalReal :
        (precisionComplexityNat (euclideanPresentation 2) ∅ w
          (dyadicRadius r) : ℝ) ≤
          (advisedPrecisionComplexityNat 2 ∅ w r [] : ℝ) := by
      exact_mod_cast hCanonical
    exact hLower.trans hCanonicalReal
  have h' := hN y η r t (le_of_lt hη) hr ht hI hSeparation
  simpa only [stullScalarPoint, euclideanOne, add_assoc, add_comm, add_left_comm] using h'.2

end

end Kolmogorov.PointToSet
