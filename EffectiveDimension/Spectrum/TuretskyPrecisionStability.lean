/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.CoarseRefinement
import EffectiveDimension.Spectrum.TuretskyBalanceSequence
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Precision complexity at nearby points

For Turetsky's connectedness theorem, cited as Theorem 1 in Stull,
arXiv:2102.00134. Reconstructing an approximation of a nearby point costs
a finite displacement and a description of the scale.
-/

namespace Kolmogorov.PointToSet

theorem turetskyPrecisionStability (n : ℕ) (hn : 0 < n) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ TuretskyPrecisionStability n 1 Cs := by
  obtain ⟨cRef, hRef⟩ := advisedPrecisionComplexityNat_le_coarse_rationalCode
    n hn ∅ 3
  obtain ⟨cCan, hCan⟩ := euclideanPrecisionComplexity_canonical_attained ∅ n
  let Cs : ℝ := |cRef| + (cCan : ℝ)
  have hCs : 0 ≤ Cs := add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  refine ⟨Cs, hCs, ?_⟩
  have hOneSided (p q : EuclideanSpace ℝ (Fin n)) (r : ℕ)
      (hnear : dist p q ≤ 2 * dyadicRadius r) :
      (turetskyPrecision p r : ℝ) ≤ (turetskyPrecision q r : ℝ) + Cs * turetskyLog r := by
    obtain ⟨i, hi, hcost⟩ := hCan q r
    let out := rationalEuclideanVectorDecode n (natBits i)
    have hbits : decodeBits (natBits i) = i := decodeBits_natBits i
    have hout : rationalEuclideanPoint out = (euclideanPresentation n).ι i := by
      unfold out rationalEuclideanVectorDecode
      rw [hbits]
      rfl
    have hcode :
        rationalEuclideanVectorCode n out = natBits (euclideanCanonicalIndex n i) := by
      unfold out rationalEuclideanVectorDecode rationalEuclideanVectorCode euclideanCanonicalIndex
      rw [hbits]
      rfl
    have hball : dist (rationalEuclideanPoint out) p ≤ 3 * dyadicRadius r := by
      rw [hout]
      have htri := dist_triangle ((euclideanPresentation n).ι i) q p
      rw [dist_comm q p] at htri
      linarith only [htri, hi, hnear]
    have hcodeK :
        (oraclePrefixComplexityNat ∅ (rationalEuclideanVectorCode n out) [] : ℝ) ≤
          (turetskyPrecision q r : ℝ) + cCan := by
      rw [hcode]
      exact_mod_cast hcost
    have href := hRef [] p out r r le_rfl hball
    have hbase :
        (turetskyPrecision p r : ℝ) ≤ (advisedPrecisionComplexityNat n ∅ p r [] : ℝ) := by
      exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n ∅ p r
    have hlog := turetskyLog_one_le r
    have herror : cRef * Real.logb 2 ((r : ℝ) + 2) + cRef + (cCan : ℝ) ≤
        Cs * turetskyLog r := by
      have h := mul_le_mul_of_nonneg_right (le_abs_self cRef)
        ((by norm_num : 0 ≤ (1 : ℝ)).trans hlog)
      have hc := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) cCan)
      dsimp only [Cs]
      unfold turetskyLog at h hc ⊢
      nlinarith only [h, hc]
    simp only [sub_self, mul_zero, add_zero] at href
    linarith only [hbase, href, hcodeK, herror]
  intro p q r hpq
  have hpq' : dist p q ≤ 2 * dyadicRadius r := by simpa only [mul_one] using hpq
  have hqp : dist q p ≤ 2 * dyadicRadius r := by rwa [dist_comm]
  have h₁ := hOneSided p q r hpq'
  have h₂ := hOneSided q p r hqp
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂]

end Kolmogorov.PointToSet
