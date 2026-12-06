/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.AdvisedFibreLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform planar projection-fibre rank

The accepted-centre enumeration of Lutz–Stull (2018), Lemma 8,
has a logarithmic rank coefficient depending only on the base oracle,
the distinguished point, and the coarse enclosure. The same coefficient
works for every unit projection direction. The finite cap word remains
a condition string of the fixed oracle-prefix machine.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability RealInnerProductSpace

/-- The first component of an incidence-search query is the rational
direction, scalar, and precision record.
Lutz–Stull (2018), Lemma 8, incidence-query encoding. -/
private theorem projectionIncidenceSearchWord_fibreQuery
    (q₀ e₀ : Fin 2 → ℚ) (t η ε : ℚ) (r : ℕ) :
    decodeFirst (projectionIncidenceSearchWord q₀ e₀ t η ε r) =
      pairCode (rationalEuclideanVectorCode 2 e₀)
        (pairCode (rationalEuclideanVectorCode 1 (fun _ => t))
          (natBits r)) := by
  simp only [projectionIncidenceSearchWord, decodeFirst_pairCode]
  rfl

/-- For every unit direction, an accepted rational incidence centre
is close to a point on its exact projection fibre, and every annulus
containing that point has rank cost at most the asymmetric slack
εr plus one common logarithmic term. The coefficient is chosen
before the direction, precision, approximate scalar, output, and
competing fibre point. Lutz–Stull (2018), Lemma 8;
Lutz–Stull (2021), Lemma 3.1 and Observation 3.2. -/
theorem advisedFibre_rank_bound_uniform
    (B A : Set ℕ) (z : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (η ε δ : ℝ) (hη : 0 ≤ η)
    (hηdim :
      ENNReal.ofReal η <
        (staticPointDimensions (euclideanPresentation 2) B z).1)
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (e : PlanePoint), ‖e‖ = 1 →
      ∀ (r : ℕ) (t : ℚ) (y : BitString),
        4 ≤ r →
        |(t : ℝ) - projectionScalar e z| < dyadicRadius r →
        AdvisedFibreCondition B e z η ε δ r
          (advisedCapAdvice 2 (by norm_num) B z η r) →
        y ∈ projectionIncidenceFirstHit B A e q₀ M
          (advisedCapAdvice 2 (by norm_num) B z η r)
          (projectionIncidenceSearchWord
            q₀ (projectionDirectionApprox e r) t 0 0 r)
          (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r)) →
        ∃ w : PlanePoint,
          projectionScalar e w = projectionScalar e z ∧
          ‖w - rationalEuclideanPoint
            (rationalEuclideanVectorDecode 2 y)‖ ≤
              (3 * (M : ℝ)) * dyadicRadius r ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ r →
            dyadicRadius k ≤ dist z w →
            dist z w < dyadicRadius (k - 1) →
            δ * ((r - k : ℕ) : ℝ) ≤
              ε * (r : ℝ) +
                C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Ccap, hCcap, hJoint⟩ :=
    advisedCapAdvice_joint_bounds 2 2
      (by norm_num) (by norm_num) B z
  have _hM0 : 0 ≤ (M : ℝ) := by
    have hnorm := norm_nonneg (rationalEuclideanPoint q₀)
    linarith
  obtain ⟨cNear, hNear⟩ :=
    advisedPrecisionComplexityNat_le_nearby_rationalCode
      2 (by norm_num) B (3 * (M : ℝ))
  have hCanonicalComputable :
      Computable (fun s : BitString =>
        rationalEuclideanVectorCode 2
          (rationalEuclideanVectorDecode 2 s)) := by
    have h := (rationalEuclideanVectorCode_computable 2).comp
      (rationalEuclideanVectorDecode_computable 2)
    exact h.of_eq fun _ => rfl
  obtain ⟨cCanonical, hCanonical⟩ :=
    oracle_output_map_le B
      (fun s : BitString =>
        rationalEuclideanVectorCode 2
          (rationalEuclideanVectorDecode 2 s))
      hCanonicalComputable
  refine ⟨Ccap + |cNear| + (cCanonical : ℝ) + 1, ?_, ?_⟩
  · positivity
  · intro e he r t y hr hscalar hFibre hy
    have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    have hcap :
        (advisedPrecisionComplexityNat 2 B z r
          (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          η * (r : ℝ) + Ccap * Real.logb 2 ((r : ℝ) + 2) + Ccap := by
      exact (hJoint η hη hηdim r).2.1
    obtain ⟨hsoundTest, hsoundBudget⟩ :=
      projectionIncidenceFirstHit_sound
        B A e q₀ M
        (advisedCapAdvice 2 (by norm_num) B z η r)
        (projectionIncidenceSearchWord
          q₀ (projectionDirectionApprox e r) t 0 0 r)
        (advisedPrecisionComplexityNat 2 B z r
          (advisedCapAdvice 2 (by norm_num) B z η r))
        y hy
    obtain ⟨w, hproj, hdist⟩ :=
      projectionIncidence_exact_fibre
        q₀ (projectionDirectionApprox e r) M t e z r
        he hM (projectionDirectionApprox_dist e r) hscalar y
        (by
          change projectionIncidenceCoreTest q₀ M
            (decodeFirst
              (projectionIncidenceSearchWord
                q₀ (projectionDirectionApprox e r) t 0 0 r)) y = true
            at hsoundTest
          rw [projectionIncidenceSearchWord_fibreQuery
            q₀ (projectionDirectionApprox e r) t 0 0 r] at hsoundTest
          exact hsoundTest)
    have hdist' :
        dist (rationalEuclideanPoint
          (rationalEuclideanVectorDecode 2 y)) w ≤
            (3 * (M : ℝ)) * dyadicRadius r := by
      simpa only [dist_eq_norm, norm_sub_rev] using hdist
    have hCanonicalNat :
        oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (rationalEuclideanVectorDecode 2 y))
            (advisedCapAdvice 2 (by norm_num) B z η r) ≤
          oraclePrefixComplexityNat B y
            (advisedCapAdvice 2 (by norm_num) B z η r) +
            cCanonical := by
      exact hCanonical y
        (advisedCapAdvice 2 (by norm_num) B z η r)
    have hCanonicalBudget :
        oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (rationalEuclideanVectorDecode 2 y))
            (advisedCapAdvice 2 (by norm_num) B z η r) ≤
          advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) +
            cCanonical := by
      calc
        _ ≤ oraclePrefixComplexityNat B y
            (advisedCapAdvice 2 (by norm_num) B z η r) +
              cCanonical := hCanonicalNat
        _ ≤ advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) +
              cCanonical :=
          Nat.add_le_add hsoundBudget le_rfl
    have hCanonicalBudgetReal :
        (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (rationalEuclideanVectorDecode 2 y))
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) := by
      exact_mod_cast hCanonicalBudget
    have hNearCost :=
      hNear (advisedCapAdvice 2 (by norm_num) B z η r)
        w (rationalEuclideanVectorDecode 2 y) r hdist'
    have hNearSlack :
        cNear * Real.logb 2 ((r : ℝ) + 2) + cNear ≤
          |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self cNear) hL)
        (le_abs_self cNear)
    have hPointCost :
        (advisedPrecisionComplexityNat 2 B w r
          (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| := by
      calc
        _ ≤ (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2
              (rationalEuclideanVectorDecode 2 y))
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            cNear * Real.logb 2 ((r : ℝ) + 2) + cNear := hNearCost
        _ ≤ (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) +
            cNear * Real.logb 2 ((r : ℝ) + 2) + cNear := by
          exact add_le_add
            (add_le_add hCanonicalBudgetReal le_rfl) le_rfl
        _ ≤ (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| := by
          calc
            ((advisedPrecisionComplexityNat 2 B z r
              (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
                (cCanonical : ℝ) +
                cNear * Real.logb 2 ((r : ℝ) + 2)) + cNear =
              ((advisedPrecisionComplexityNat 2 B z r
                (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
                  (cCanonical : ℝ)) +
                (cNear * Real.logb 2 ((r : ℝ) + 2) + cNear) := by ring
            _ ≤
              ((advisedPrecisionComplexityNat 2 B z r
                (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
                  (cCanonical : ℝ)) +
                (|cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear|) :=
              add_le_add le_rfl hNearSlack
            _ = (advisedPrecisionComplexityNat 2 B z r
                (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
                  (cCanonical : ℝ) +
                  |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| := by ring
    have hCapPointCost :
        (advisedPrecisionComplexityNat 2 B w r
          (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          η * (r : ℝ) +
            Ccap * Real.logb 2 ((r : ℝ) + 2) + Ccap +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| := by
      calc
        _ ≤ (advisedPrecisionComplexityNat 2 B z r
            (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| :=
          hPointCost
        _ ≤ _ := by
          have h := add_le_add hcap
            (le_rfl :
              (cCanonical : ℝ) +
                |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| ≤
              (cCanonical : ℝ) +
                |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear|)
          simpa [add_assoc] using h
    have hCoeff :
        Ccap + |cNear| ≤
          Ccap + |cNear| + (cCanonical : ℝ) + 1 := by
      linarith
    have hConst :
        Ccap + |cNear| + (cCanonical : ℝ) ≤
          Ccap + |cNear| + (cCanonical : ℝ) + 1 := by
      linarith
    have hScale :
        (Ccap + |cNear|) * Real.logb 2 ((r : ℝ) + 2) +
          (Ccap + |cNear| + (cCanonical : ℝ)) ≤
        (Ccap + |cNear| + (cCanonical : ℝ) + 1) *
            Real.logb 2 ((r : ℝ) + 2) +
          (Ccap + |cNear| + (cCanonical : ℝ) + 1) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hCoeff hL) hConst
    have hUpper :
        (advisedPrecisionComplexityNat 2 B w r
          (advisedCapAdvice 2 (by norm_num) B z η r) : ℝ) ≤
          η * (r : ℝ) +
            (Ccap + |cNear| + (cCanonical : ℝ) + 1) *
              Real.logb 2 ((r : ℝ) + 2) +
            (Ccap + |cNear| + (cCanonical : ℝ) + 1) := by
      calc
        _ ≤ η * (r : ℝ) +
            Ccap * Real.logb 2 ((r : ℝ) + 2) + Ccap +
            (cCanonical : ℝ) +
            |cNear| * Real.logb 2 ((r : ℝ) + 2) + |cNear| :=
          hCapPointCost
        _ = η * (r : ℝ) +
            (Ccap + |cNear|) * Real.logb 2 ((r : ℝ) + 2) +
            (Ccap + |cNear| + (cCanonical : ℝ)) := by ring
        _ ≤ _ := by
          simpa only [add_assoc] using
            (add_le_add le_rfl hScale)
    refine ⟨w, hproj, hdist, ?_⟩
    intro k hk0 hkr hlo hhi
    have hLower := hFibre k hk0 hkr w hlo hhi hproj
    have hRank :
        δ * ((r - k : ℕ) : ℝ) ≤
          ε * (r : ℝ) +
            (Ccap + |cNear| + (cCanonical : ℝ) + 1) *
              Real.logb 2 ((r : ℝ) + 2) +
            (Ccap + |cNear| + (cCanonical : ℝ) + 1) := by
      linarith only [hLower, hUpper]
    exact hRank

end Kolmogorov.PointToSet
