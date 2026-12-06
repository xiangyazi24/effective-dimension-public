/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One coefficient for threshold cap advice

The profile, condition-center recovery, and conditional-information
preservation conclusions of Lutz–Stull (2020), Lemma 3.3 and
Observation 3.4, hold with a single logarithmic coefficient.

The advice is a condition string and is never copied literally into
a decoding program. The coefficient is chosen after the oracle and
the fixed geometric points, but before the threshold, precision
indices, condition-center index, or observed output point.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- The threshold advice of Lutz–Stull (2020), Lemma 3.3 and
Observation 3.4, admits one common logarithmic coefficient for
its length, the cap at full precision, every coarser precision
profile, condition-center recoverability, and preservation of
mixed-precision conditional information.

The coefficient depends only on the two ambient dimensions, the
fixed oracle B, and the conditioned point z. It is chosen before
η, r, k, j, t, and y. The hypothesis placing η below the
effective dimension is the intended projection regime; the three
underlying estimates actually hold for every nonnegative η. -/
theorem advisedCapAdvice_joint_bounds
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (B : Set ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η →
        ENNReal.ofReal η <
          (staticPointDimensions (euclideanPresentation n) B z).1 →
        ∀ r : ℕ,
          ((advisedCapAdvice n hn B z η r).length : ℝ) ≤
            max 0
              ((precisionComplexityNat (euclideanPresentation n) B z
                (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
              C * Real.logb 2 ((r : ℝ) + 2) + C ∧
          (advisedPrecisionComplexityNat n B z r
            (advisedCapAdvice n hn B z η r) : ℝ) ≤
              η * (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C ∧
          (∀ k : ℕ, k ≤ r →
            |(advisedPrecisionComplexityNat n B z k
                (advisedCapAdvice n hn B z η r) : ℝ) -
              min (η * (r : ℝ))
                (precisionComplexityNat (euclideanPresentation n) B z
                  (dyadicRadius k) : ℝ)| ≤
                C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
          (∀ j : ℕ,
            dist ((euclideanPresentation n).ι j) z < dyadicRadius r →
              (oraclePrefixComplexityNat B
                (advisedCapAdvice n hn B z η r)
                (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
                  C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
          (∀ (y : EuclideanSpace ℝ (Fin m)) (t : ℕ),
            (conditionalPrecisionComplexityNat
              m n hm hn B y z t r : ℝ) ≤
                (advisedConditionalPrecisionComplexityNat
                  m n hm hn B y z t r
                  (advisedCapAdvice n hn B z η r) : ℝ) +
                  C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨Cp, hCp0, hProfile⟩ :=
    advisedCapAdvice_profile_uniform n hn B z
  obtain ⟨Cr, hCr0, hRecover⟩ :=
    advisedCapAdvice_recoverable_uniform n hn B z
  obtain ⟨Cc, hCc0, hPreserve⟩ :=
    advisedCap_condition_preservation_uniform m n hm hn B z
  let C : ℝ := Cp + Cr + Cc
  have hC0 : 0 ≤ C := by
    dsimp [C]
    linarith only [hCp0, hCr0, hCc0]
  have hCpC : Cp ≤ C := by
    dsimp [C]
    linarith only [hCr0, hCc0]
  have hCrC : Cr ≤ C := by
    dsimp [C]
    linarith only [hCp0, hCc0]
  have hCcC : Cc ≤ C := by
    dsimp [C]
    linarith only [hCp0, hCr0]
  refine ⟨C, hC0, ?_⟩
  intro η hη _hηdim r
  let σ : BitString := advisedCapAdvice n hn B z η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hEnlarge (d : ℝ) (hd : d ≤ C) :
      d * L + d ≤ C * L + C :=
    add_le_add (mul_le_mul_of_nonneg_right hd hL) hd
  have hErrorProfile : Cp * L + Cp ≤ C * L + C :=
    hEnlarge Cp hCpC
  have hErrorRecover : Cr * L + Cr ≤ C * L + C :=
    hEnlarge Cr hCrC
  have hErrorPreserve : Cc * L + Cc ≤ C * L + C :=
    hEnlarge Cc hCcC
  have hLength :
      (σ.length : ℝ) ≤
        max 0
          ((precisionComplexityNat (euclideanPresentation n) B z
            (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
            Cp * L + Cp := by
    simpa only [σ, L] using (hProfile η hη r).1
  have hLengthBound :
      (σ.length : ℝ) ≤
        max 0
          ((precisionComplexityNat (euclideanPresentation n) B z
            (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
            C * L + C := by
    linarith only [hLength, hErrorProfile]
  have hCoarse (k : ℕ) (hk : k ≤ r) :
      |(advisedPrecisionComplexityNat n B z k σ : ℝ) -
        min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation n) B z
            (dyadicRadius k) : ℝ)| ≤ C * L + C := by
    have hp :
        |(advisedPrecisionComplexityNat n B z k σ : ℝ) -
          min (η * (r : ℝ))
            (precisionComplexityNat (euclideanPresentation n) B z
              (dyadicRadius k) : ℝ)| ≤ Cp * L + Cp := by
      simpa only [σ, L] using (hProfile η hη r).2 k hk
    exact hp.trans hErrorProfile
  have hCap :
      (advisedPrecisionComplexityNat n B z r σ : ℝ) ≤
        η * (r : ℝ) + C * L + C := by
    have hR := hCoarse r le_rfl
    have habs := le_abs_self
      ((advisedPrecisionComplexityNat n B z r σ : ℝ) -
        min (η * (r : ℝ))
          (precisionComplexityNat (euclideanPresentation n) B z
            (dyadicRadius r) : ℝ))
    have hmin := min_le_left (η * (r : ℝ))
      (precisionComplexityNat (euclideanPresentation n) B z
        (dyadicRadius r) : ℝ)
    linarith only [hR, habs, hmin]
  constructor
  · simpa only [σ, L] using hLengthBound
  constructor
  · simpa only [σ, L] using hCap
  constructor
  · intro k hk
    simpa only [σ, L] using hCoarse k hk
  constructor
  · intro j hj
    have hRecoverBound :
        (oraclePrefixComplexityNat B σ
          (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
            Cr * L + Cr := by
      simpa only [σ, L] using hRecover η hη r j hj
    have hResult := hRecoverBound.trans hErrorRecover
    simpa only [σ, L] using hResult
  · intro y t
    have hPreservation :
        (conditionalPrecisionComplexityNat
          m n hm hn B y z t r : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat
            m n hm hn B y z t r σ : ℝ) + Cc * L + Cc := by
      simpa only [σ, L] using hPreserve η hη y t r
    have hResult :
        (conditionalPrecisionComplexityNat
          m n hm hn B y z t r : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat
            m n hm hn B y z t r σ : ℝ) + C * L + C := by
      linarith only [hPreservation, hErrorPreserve]
    simpa only [σ, L] using hResult

end Kolmogorov.PointToSet
