/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryBound
import EffectiveDimension.Euclidean.ConditionalOutputMap

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

/-- A scalar as a point in the one-coordinate Euclidean presentation. -/
noncomputable def stullScalarPoint (d : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => d)

private theorem stullScalarCenter_dist (i : ℕ) (d : ℝ) :
    dist ((euclideanPresentation 1).ι i) (stullScalarPoint d) =
      |(stullRationalCenter 1 i 0 : ℝ) - d| := by
  rw [stullRationalCenter_ι]
  have hs :
      dist (WithLp.toLp 2 (fun j => (stullRationalCenter 1 i j : ℝ)))
              (stullScalarPoint d) ^ 2 = ((stullRationalCenter 1 i 0 : ℝ) - d)^2 := by
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_one]
    simp [stullScalarPoint,Real.dist_eq,sq_abs]
  nlinarith only [hs, dist_nonneg (x := WithLp.toLp 2 (fun j => (stullRationalCenter 1 i j : ℝ)))
    (y := stullScalarPoint d), abs_nonneg ((stullRationalCenter 1 i 0 : ℝ)-d),
    sq_abs ((stullRationalCenter 1 i 0 : ℝ)-d)]

private theorem stullRadius_toDyadic (r : ℕ) : stullRadius r = dyadicRadius r := by
  simp [stullRadius,dyadicRadius,inv_pow]

/-- Three precisions with independent open balls for the scalar and
spatial conditions, and one given finite advice string. The condition
is the pair of rational codes, paired in turn with advice. -/
noncomputable def stullThreePrecisionComplexity
    (B : Set ℕ) (y : Plane) (d : ℝ) (rOut rScalar t : ℕ) (σ : BitString) : ENat :=
  ⨆ j : ℕ, ⨆ (_hj : dist ((euclideanPresentation 2).ι j) y < dyadicRadius t),
    ⨆ k : ℕ, ⨆ (_hk : dist ((euclideanPresentation 1).ι k) (stullScalarPoint d) <
        dyadicRadius rScalar),
      ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation 2).ι i) y < dyadicRadius rOut),
        (oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i))
          (pairCode (pairCode (natBits (euclideanCanonicalIndex 1 k))
            (natBits (euclideanCanonicalIndex 2 j))) σ) : ENat)

/-- Finite-condition slope-`τ` Stull Lemma 12, i.e. Fiedler–Stull
(2408.00889), Lemma 20: with separation slope `τ ∈ (0,1]` the recovery
costs `3 ε r / τ` plus logarithmic terms divided by `τ`. -/
theorem stull_pinnedLemma12_slope (A : Set ℕ) (x : Plane) :
    let B := oracleJoin A (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
      ∀ (τ : ℝ) (y : Plane) (η : ℚ) (σ : BitString) (r t : ℕ), 0 < τ → τ ≤ 1 →
        0 ≤ η → N ≤ r → t < r →
        (advisedPrecisionComplexityNat 2 A y r σ : ℝ) ≤
          ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) →
        StullCircleSeparationSlope A x y r t τ ε η σ →
        let budget := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
          3*(ε : ℝ)*(r : ℝ)/τ + (C*Real.logb 2 ((r : ℝ)+2) + C)/τ
        stullThreePrecisionComplexity B y (dist x y) r r t σ ≤ (⌊budget⌋₊ : ENat) ∧
        (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          B y y r t σ : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            B (stullScalarPoint (dist x y)) y r t σ : ℝ) + budget := by
  let B := oracleJoin A (pointOracle x)
  obtain ⟨C,hC,hRecover⟩ := stull_recovery_bound_at_centers_slope A x
  obtain ⟨c,hc,hChain⟩ := stull_prefix_conditional_chain B
  let C' := C+c
  refine ⟨C',by positivity,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hRecover ε hε
  refine ⟨N,?_⟩
  intro τ y η σ r t hτ hτ1 hη hN' ht hK hS
  let budget := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3*(ε : ℝ)*(r : ℝ)/τ + (C'*Real.logb 2 ((r : ℝ)+2) + C')/τ
  let budget₀ := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3*(ε : ℝ)*(r : ℝ)/τ + (C*Real.logb 2 ((r : ℝ)+2) + C)/τ
  let Kdist := advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
    B (stullScalarPoint (dist x y)) y r t σ
  let Ky := advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y r t σ
  change stullThreePrecisionComplexity B y (dist x y) r r t σ ≤ (⌊budget⌋₊ : ENat) ∧
    (Ky : ℝ) ≤ (Kdist : ℝ) + budget
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hbud : budget₀+c ≤ budget := by
    dsimp [budget,budget₀,C']
    have h1 : c*Real.logb 2 ((r : ℝ)+2) + c ≤ (c*Real.logb 2 ((r : ℝ)+2) + c)/τ :=
      (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right (by positivity) hτ1)
    have h2 : ((C+c)*Real.logb 2 ((r : ℝ)+2) + (C+c))/τ =
        (C*Real.logb 2 ((r : ℝ)+2) + C)/τ + (c*Real.logb 2 ((r : ℝ)+2) + c)/τ := by
      rw [← add_div]; congr 1; ring
    have h3 := mul_nonneg hc hlog
    linarith
  have hbud' : budget₀ ≤ budget := by linarith
  have hε' : 0 ≤ (ε : ℝ) := by exact_mod_cast hε.le
  have hbud₀ : 0 ≤ budget := by dsimp [budget]; positivity
  have hcenters (j k : ℕ)
      (hj : dist ((euclideanPresentation 2).ι j) y < dyadicRadius t)
      (hk : dist ((euclideanPresentation 1).ι k) (stullScalarPoint (dist x y)) < dyadicRadius r) :
      ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) y < dyadicRadius r ∧
        (oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 i))
          (pairCode (pairCode (natBits (euclideanCanonicalIndex 1 k))
            (natBits (euclideanCanonicalIndex 2 j))) σ) : ℝ) ≤ budget₀ := by
    let q := stullRationalCenter 2 j
    let v := stullRationalCenter 1 k
    have hq : dist (rationalPoint q) y < stullRadius t := by
      rw [stullRadius_toDyadic]
      simpa only [stullRationalCenter_ι,rationalPoint,q] using hj
    have hv : |(v 0 : ℝ)-dist x y| < stullRadius r := by
      rw [stullRadius_toDyadic]
      simpa only [stullScalarCenter_dist,v] using hk
    obtain ⟨p,hp,hpK⟩ := hN τ y η σ r t hτ hτ1 hη hN' ht hK hS q v hq hv
    refine ⟨decodeBits (stullVectorCode 2 p), ?_, ?_⟩
    · rw [stullRationalCenter_explicit_ι,← stullRadius_toDyadic]
      exact hp
    · rw [stullRationalCenter_explicit_code,stullRationalCenter_code 1 k,stullRationalCenter_code 2 j]
      exact hpK
  constructor
  · unfold stullThreePrecisionComplexity
    refine iSup_le (fun j => iSup_le fun hj => iSup_le fun k => iSup_le fun hk => ?_)
    obtain ⟨i,hi,hiK⟩ := hcenters j k hj hk
    refine iInf_le_of_le i (iInf_le_of_le hi ?_)
    exact ENat.natCast_le_natCast.mpr (Nat.le_floor (hiK.trans hbud'))
  · have hy : Ky ≤ Kdist+⌊budget⌋₊ := by
      apply advisedConditionalPrecisionComplexityNat_le_of_centers
      intro j hj
      obtain ⟨k,hk,hkK⟩ :=
        advisedConditionalPrecisionComplexityNat_output_at_condition 1 2 (by decide) (by decide)
          B (stullScalarPoint (dist x y)) y r t σ j hj
      obtain ⟨i,hi,hiK⟩ := hcenters j k hj hk
      refine ⟨i,hi,?_⟩
      rw [add_comm Kdist, ← Nat.floor_add_natCast hbud₀]
      apply Nat.le_floor
      have hcost := hChain (natBits (euclideanCanonicalIndex 2 i))
        (natBits (euclideanCanonicalIndex 2 j)) (natBits (euclideanCanonicalIndex 1 k)) σ
      have hkK' : (oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 1 k))
          (pairCode (natBits (euclideanCanonicalIndex 2 j)) σ) : ℝ) ≤ (Kdist : ℝ) := by
        exact_mod_cast hkK
      linarith
    have hcast : (Ky : ℝ) ≤ (Kdist : ℝ) + (⌊budget⌋₊ : ℝ) := by
      exact_mod_cast hy
    exact hcast.trans (add_le_add le_rfl (Nat.floor_le hbud₀))

/-- Finite-condition Stull Lemma 12. The first conjunct bounds the
three-precision max-min with the paid distance still in the condition.
The second conjunct charges the distance-query complexity under the
same oracle and advice before recovering the planar point. -/
theorem stull_pinnedLemma12 (A : Set ℕ) (x : Plane) :
    let B := oracleJoin A (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
      ∀ (y : Plane) (η : ℚ) (σ : BitString) (r t : ℕ), 0 ≤ η → N ≤ r → t < r →
        (advisedPrecisionComplexityNat 2 A y r σ : ℝ) ≤
          ((η : ℝ) + (ε : ℝ)/2) * (r : ℝ) →
        StullCircleSeparation A x y r t ε η σ →
        let budget := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
          3*(ε : ℝ)*(r : ℝ) + C*Real.logb 2 ((r : ℝ)+2) + C
        stullThreePrecisionComplexity B y (dist x y) r r t σ ≤ (⌊budget⌋₊ : ENat) ∧
        (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          B y y r t σ : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
            B (stullScalarPoint (dist x y)) y r t σ : ℝ) + budget := by
  obtain ⟨C,hC,h⟩ := stull_pinnedLemma12_slope A x
  refine ⟨C,hC,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun y η σ r t hη hr ht hK hS => ?_⟩
  have h' := hN 1 y η σ r t one_pos le_rfl hη hr ht hK
    (fun z h1 h2 h3 h4 => by simpa only [one_mul] using hS z h1 h2 h3 h4)
  have e : (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
      3*(ε : ℝ)*(r : ℝ)/1 + (C*Real.logb 2 ((r : ℝ)+2) + C)/1 =
      (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
      3*(ε : ℝ)*(r : ℝ) + C*Real.logb 2 ((r : ℝ)+2) + C := by ring
  dsimp only at h' ⊢
  rw [e] at h'
  exact h'

end Kolmogorov.PointToSet
