/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29Advice
import EffectiveDimension.Distance.PinnedLemma29Remark
import EffectiveDimension.Line.LineEnumerationBound

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

private theorem chordIndexCenter (d : ℕ) (k : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode d (natBits k)) =
      (euclideanPresentation d).ι k := by
  apply PiLp.ext
  intro j
  simp [rationalEuclideanPoint_apply, euclideanPresentation, rationalEuclideanVectorDecode,
    natBits, decodeBits_natBits]
  rfl

private theorem chordIndexCode (d : ℕ) (k : ℕ) :
    rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d (natBits k)) =
      natBits (euclideanCanonicalIndex d k) := by
  simp [rationalEuclideanVectorCode, rationalEuclideanVectorDecode,
    euclideanCanonicalIndex, natBits, decodeBits_natBits]
  rfl

private theorem correctedTriple_canonical (q : Fin 3 → ℚ) (p a : ℕ) :
    let w := rationalConditionalNearbyCode 3 (rationalEuclideanVectorCode 3 q) p a
    natBits (euclideanCanonicalIndex 3 (decodeBits w)) = w ∧ natBits (decodeBits w) = w := by
  intro w
  let v : Fin 3 → ℚ := fun j =>
    rationalEuclideanVectorDecode 3
      (rationalCoarseGridCode 3 (rationalEuclideanVectorCode 3 q) p) j +
    rationalEuclideanVectorDecode 3 (natBits a) j * ((2 : ℚ) ^ (p + 0))⁻¹
  have hv : w = rationalEuclideanVectorCode 3 v := rfl
  rw [hv]
  simp [rationalEuclideanVectorCode, euclideanCanonicalIndex, natBits, decodeBits_natBits]

private theorem chordSecondContext_at_centres
    (A : Set ℕ) (B : ℕ) (R : ℝ)
    (hGrid : ∀ (u : EuclideanSpace ℝ (Fin 3)) (q : Fin 3 → ℚ) (s : ℕ),
      dist (rationalEuclideanPoint q) u ≤ (65 + 32 * R) * dyadicRadius s →
      ∃ a : ℕ, a < B ∧
        dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 3
          (rationalConditionalNearbyCode 3 (rationalEuclideanVectorCode 3 q) (s + 3) a))) u <
          dyadicRadius s)
    (C : ℝ)
    (hCost : ∀ (r s a : ℕ) (active sign : Bool),
      s ≤ r → a < B →
      (oracleComplexity A (pinnedChordAdvice r s a active sign) : ℝ) ≤
        8 * Real.logb 2 ((r : ℝ) + 2) + C)
    (x y z : PlanePoint) (hyz : y ≠ z) (heq : dist x y = dist x z)
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (r : ℕ) (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z)
    (σ : BitString) :
    let s := r - pinnedChordDyadicPrecision y z hyz r hsmall hr
    let u := euclideanAppend
      (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
      (pinnedChordDirection y z)
    ∀ j l : ℕ,
      dist ((euclideanPresentation 2).ι j) y < dyadicRadius r →
      dist ((euclideanPresentation 2).ι l) z < dyadicRadius r →
      ∃ τ : BitString, oracleComplexity A τ ≤ ⌈8 * Real.logb 2 ((r : ℝ) + 2) + C⌉₊ ∧
        ∃ k : ℕ, dist ((euclideanPresentation 3).ι k) u < dyadicRadius s ∧
          pinnedChordSecondContext (pairCode (pairCode
            (pairCode (natBits (euclideanCanonicalIndex 2 j)) σ)
            (natBits (euclideanCanonicalIndex 2 l))) τ) =
            pairCode (natBits (euclideanCanonicalIndex 3 k)) σ := by
  intro s u j l hj hl
  let qy := rationalEuclideanVectorDecode 2 (natBits j)
  let qz := rationalEuclideanVectorDecode 2 (natBits l)
  let ctx := pairCode (rationalEuclideanVectorCode 2 qy) (rationalEuclideanVectorCode 2 qz)
  have hyq : dist (rationalEuclideanPoint qy) y < dyadicRadius r := by
    rw [chordIndexCenter]
    exact hj
  have hzq : dist (rationalEuclideanPoint qz) z < dyadicRadius r := by
    rw [chordIndexCenter]
    exact hl
  obtain ⟨active, sign, hC⟩ := pinnedChordJointCandidate_dist x y z hyz heq
    R hR hx hy hz r hsmall hr qy qz hyq hzq
  let q := pinnedChordJointCandidate r ctx active sign
  obtain ⟨a, ha, hdist⟩ := hGrid u q s hC
  let w := rationalConditionalNearbyCode 3 (rationalEuclideanVectorCode 3 q) (s + 3) a
  let k := decodeBits w
  have hcanon := correctedTriple_canonical q (s + 3) a
  have hk : dist ((euclideanPresentation 3).ι k) u < dyadicRadius s := by
    have hrep := chordIndexCenter 3 k
    rw [hcanon.2] at hrep
    rw [← hrep]
    exact hdist
  have hNat : oracleComplexity A (pinnedChordAdvice r s a active sign) ≤
      ⌈8 * Real.logb 2 ((r : ℝ) + 2) + C⌉₊ := by
    have hh := hCost r s a active sign (by dsimp only [s]; omega) ha
    exact_mod_cast hh.trans (Nat.le_ceil _)
  refine ⟨pinnedChordAdvice r s a active sign, hNat, k, hk, ?_⟩
  rw [pinnedChordSecondContext_apply, ← chordIndexCode 2 j, ← chordIndexCode 2 l, hcanon.1]

private theorem chordComplexity_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  exact Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)

/-- A bounded-region form of the chord inequality. The coefficient
is chosen before the points, auxiliary advice and precision. -/
theorem pinnedLemma29_bounded (A : Set ℕ) : PinnedLemma29BoundedEstimate A := by
  obtain ⟨c, hc⟩ := advisedConditionalPrecisionComplexityNat_two_stage
    2 2 2 3 (by decide) (by decide) (by decide) (by decide) A
    pinnedChordSecondContext pinnedChordSecondContext_computable
  intro R
  obtain ⟨B, _, hGrid⟩ := rationalTripleNearbyCode_exists_strict (65 + 32 * (R : ℝ))
  obtain ⟨C, hC, hCost⟩ := pinnedChordAdvice_cost A B
  let K : ℝ := 9 + C + (c : ℝ)
  refine ⟨K, by positivity, ?_⟩
  intro x y z σ r hyz heq hsmall hr hx hy hz
  let s := r - pinnedChordDyadicPrecision y z hyz r hsmall hr
  let u := euclideanAppend
    (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
    (pinnedChordDirection y z)
  let L := Real.logb 2 ((r : ℝ) + 2)
  let T := ⌈8 * L + C⌉₊
  have hT := chordSecondContext_at_centres A B (R : ℝ) hGrid C hCost
    x y z hyz heq (Nat.cast_nonneg R) hx hy hz r hsmall hr σ
  have hNat := hc x y z u s r r s T σ hT
  have hReal :
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y s r σ : ℝ)
      ≤ (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A z y r r σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x u s s σ : ℝ) +
        (T : ℝ) + (c : ℝ) := by exact_mod_cast hNat
  have hL : 0 ≤ L := chordComplexity_log_nonneg r
  have hCeil : (T : ℝ) ≤ 8 * L + C + 1 :=
    (Nat.ceil_lt_add_one (add_nonneg (mul_nonneg (by norm_num) hL) hC)).le
  have hSlack : 8 * L + C + 1 + (c : ℝ) ≤ K * L + K := by
    have ht := mul_nonneg (show 0 ≤ 1 + C + (c : ℝ) by positivity) hL
    dsimp only [K]
    nlinarith only [ht]
  change (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y s r σ : ℝ)
      ≤ (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A z y r r σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x u s s σ : ℝ) +
        K * L + K
  linarith only [hReal, hCeil, hSlack]

theorem pinnedLemma29_boundedCircle (A : Set ℕ) : PinnedLemma29BoundedCircleEstimate A :=
  pinnedLemma29_boundedCircle_of_bounded A (pinnedLemma29_bounded A)

theorem pinnedLemma29_at_points (A : Set ℕ) (x y : PlanePoint) :
    PinnedLemma29CircleEstimateAtPoints A x y :=
  pinnedLemma29_circle_of_bounded A (pinnedLemma29_bounded A) x y


end

end Kolmogorov.PointToSet
