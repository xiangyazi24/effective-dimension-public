/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.RationalEnumerationMixture
import EffectiveDimension.OuterMeasure.AtomicGlobalOptimal
import EffectiveDimension.OuterMeasure.PaperFormLocalDimension
import EffectiveDimension.OuterMeasure.DyadicScaleLoss

/-! # Global and local optimality with explicit losses

Lutz--Lutz, Algorithmically Optimal Outer Measures,
Theorem 3.7 and Corollaries 4.6 and 4.9.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Kolmogorov
open scoped ENNReal Topology BigOperators

/-- The program-sum semimeasure of an optimal prefix decompressor
is a universal lower semicomputable semimeasure.
Lutz--Lutz, Theorem 3.7. -/
theorem optimalPrefix_apriori_isUniversalSemimeasure
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    IsUniversalSemimeasure (fun w => aprioriMeasure U w []) := by
  refine ⟨aprioriMeasure_empty_isLowerSemicomputableSemimeasure U
    hU.isPrefixDecompressor, ?_⟩
  intro m hm
  obtain ⟨c,hc⟩ := lowerSemicomputableSemimeasure_le_prefixComplexityWeight hm hU
  refine ⟨(2 : ℝ≥0∞)⁻¹ ^ c, ENNReal.pow_pos (by norm_num) _, ?_⟩
  intro w
  exact (hc w).trans (complexityWeight_KP_le_aprioriMeasure U w [])

/-- The atomic outer measure obtained from the actual program-sum
semimeasure is globally optimal. Lutz--Lutz, Theorem 3.7. -/
theorem aprioriRationalOuterMeasure_globallyOptimal (n : ℕ)
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    IsGloballyOptimal
      (rationalAtomicOuterMeasure (fun q : Fin n → ℚ =>
        aprioriMeasure U (rationalEuclideanVectorCode n q) [])) :=
  rationalAtomicOuterMeasure_globallyOptimal
    (optimalPrefix_apriori_isUniversalSemimeasure U hU)

/-- Addition preserves a sublinear exponent loss. -/
theorem IsSubexponentialLoss.add {a b : ℕ → ℝ}
    (ha : IsSubexponentialLoss a) (hb : IsSubexponentialLoss b) :
    IsSubexponentialLoss (fun r => a r + b r) := by
  unfold IsSubexponentialLoss at *
  simpa only [add_div, zero_add] using ha.add hb

private theorem explicitLossWeight_add (a b : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(a+b))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-a)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-b)) := by
  rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_mul (by positivity)]

private theorem explicitLossWeight_nat (d : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) =
      (2 : ℝ≥0∞)⁻¹ ^ d := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
  rw [ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- Transitivity of cube domination with explicit sublinear losses. -/
theorem CubeDominatesByLoss.trans {n : ℕ}
    {μ ν ξ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμν : CubeDominatesByLoss μ ν) (hνξ : CubeDominatesByLoss ν ξ) :
    CubeDominatesByLoss μ ξ := by
  obtain ⟨a,ha,h₁⟩ := hμν
  obtain ⟨b,hb,h₂⟩ := hνξ
  refine ⟨fun r => a r + b r, ha.add hb, ?_⟩
  intro r m
  rw [explicitLossWeight_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h₂ r m) zero_le).trans (h₁ r m)

/-- Transitivity of ball domination with explicit sublinear losses. -/
theorem BallDominatesByLoss.trans {n : ℕ}
    {μ ν ξ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμν : BallDominatesByLoss μ ν) (hνξ : BallDominatesByLoss ν ξ) :
    BallDominatesByLoss μ ξ := by
  obtain ⟨a,ha,h₁⟩ := hμν
  obtain ⟨b,hb,h₂⟩ := hνξ
  refine ⟨fun r => a r + b r, ha.add hb, ?_⟩
  intro r x
  rw [explicitLossWeight_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h₂ r x) zero_le).trans (h₁ r x)

/-- Local optimality with the positive subexponential factors of the paper:
each comparison has one real exponent loss on all scales and addresses. -/
def IsLocallyOptimalByLoss {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  StronglyFiniteOuterMeasure μ ∧ LowerSemicomputableOuterMeasureRat μ ∧
    ∀ ν : OuterMeasure (EuclideanSpace ℝ (Fin n)),
      StronglyFiniteOuterMeasure ν →
      LowerSemicomputableOuterMeasureRat ν →
      CubeDominatesByLoss μ ν

/-- The explicit loss condition implies the eventual factor condition. -/
theorem IsLocallyOptimalByLoss.toLocallyOptimalRat {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsLocallyOptimalByLoss μ) : IsLocallyOptimalRat μ :=
  ⟨hμ.1,hμ.2.1,fun ν hs hl => cubeDominatesRat_of_loss
    (hμ.2.2 ν hs hl)⟩

/-- The prefix complexity outer measure is locally optimal with
explicit sublinear exponent losses. Lutz--Lutz, Theorem 4.5. -/
theorem prefixComplexityOuterMeasure_locallyOptimalByLoss {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    IsLocallyOptimalByLoss (prefixComplexityOuterMeasure (n := n) U) := by
  have h := prefixComplexityOuterMeasure_locallyOptimal (n := n) U hU
  exact ⟨h.1,h.2.1,prefixComplexityOuterMeasure_locallyOptimal_paperForm U hU⟩

/-- The characterization by cube domination, retaining a positive
factor even at every finite initial scale. Lutz--Lutz, Corollary 4.6. -/
theorem locallyOptimalByLoss_iff_cubeDomination {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (hlsc : LowerSemicomputableOuterMeasureRat μ) :
    IsLocallyOptimalByLoss μ ↔
      CubeDominatesByLoss μ (prefixComplexityOuterMeasure U) := by
  have hκ := prefixComplexityOuterMeasure_locallyOptimalByLoss (n := n) U hU
  constructor
  · intro h
    exact h.2.2 _ hκ.1 hκ.2.1
  · intro h
    exact ⟨hμ,hlsc,fun ν hs hl => h.trans (hκ.2.2 ν hs hl)⟩

/-- The explicit exponent form of the first equivalence in
Corollary 4.9. -/
theorem locallyOptimalByLoss_iff_ballDomination {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (hlsc : LowerSemicomputableOuterMeasureRat μ) :
    IsLocallyOptimalByLoss μ ↔
      BallDominatesByLoss μ (prefixComplexityOuterMeasure U) := by
  exact (locallyOptimalByLoss_iff_cubeDomination U hU μ hμ hlsc).trans
    (prefixComplexityOuterMeasure_ballCubeDomination_iff U hU μ).symm

private theorem explicitBall_weight_add (a b : ENat) :
    complexityWeight (a + b) = complexityWeight a * complexityWeight b := by
  induction a using ENat.recTopCoe with
  | top => rw [top_add, complexityWeight_top, zero_mul]
  | coe k =>
    induction b using ENat.recTopCoe with
    | top => rw [add_top, complexityWeight_top, mul_zero]
    | coe m =>
      rw [← Nat.cast_add, complexityWeight_coe, complexityWeight_coe,
        complexityWeight_coe, pow_add]

private theorem explicitBall_weight_le_of_complexity {n : ℕ} (U : Map)
    {S T : Set (EuclideanSpace ℝ (Fin n))} {r c : ℕ}
    (h : rationalSetComplexity U T ≤
      rationalSetComplexity U S + KPPlain U (natBits r) + c) :
    ((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r)) *
      prefixComplexityOuterMeasure U S ≤ prefixComplexityOuterMeasure U T := by
  change _ * _ * rationalSetWeight U S ≤ rationalSetWeight U T
  rw [rationalSetWeight_eq_complexityWeight, rationalSetWeight_eq_complexityWeight]
  have hm := complexityWeight_le_of_le h
  rw [complexityWeight_add_nat, explicitBall_weight_add] at hm
  exact (by convert hm using 1; ac_rfl)

/-- The quantitative cube-to-ball comparison with arbitrary weights.
No asymptotic hypothesis is needed for this finite-cover estimate. -/
theorem prefixComplexityOuterMeasure_ballDomination_weighted
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (ν : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (b : ℕ → ℝ≥0∞)
    (hdom : ∀ r m, b r * ν (dyadicCube r m) ≤
      prefixComplexityOuterMeasure U (dyadicCube r m)) :
    ∃ c : ℕ, ∀ r : ℕ, ∀ x : EuclideanSpace ℝ (Fin n),
      (((3 : ℕ)^n : ℕ) : ℝ≥0∞)⁻¹ *
        ((((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))) * b r) *
        ν (Metric.ball x (1 / (2 : ℝ)^r)) ≤
          prefixComplexityOuterMeasure U (Metric.ball x (1 / (2 : ℝ)^r)) := by
  classical
  obtain ⟨c, hc⟩ :=
    rationalSetComplexity_ball_le_dyadicCube_add_scale n 0 U hU
  let d : ℕ → ℝ≥0∞ := fun r =>
    ((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))
  let D : ℝ≥0∞ := ↑((3 : ℕ)^n)
  have hD0 : D ≠ 0 := by simp [D]
  have hDt : D ≠ ⊤ := by simp [D]
  refine ⟨c, ?_⟩
  intro r x
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball x (1 / (2 : ℝ)^r)
  let S : Finset (Fin n → ℤ) := dyadicCubeNearbyAddresses r x 1
  have hcover : B ⊆ ⋃ m ∈ S, dyadicCube r m ∩ B := by
    intro y hy
    have hyc := ball_subset_iUnion_dyadicCubeNearbyAddresses r 0 x hy
    simp only [Nat.add_zero, pow_zero, Set.mem_iUnion] at hyc
    obtain ⟨m, hm, hym⟩ := hyc
    exact Set.mem_iUnion.mpr
      ⟨m, Set.mem_iUnion.mpr ⟨hm, ⟨hym, hy⟩⟩⟩
  have hνbound : ν B ≤ ∑ m ∈ S, ν (dyadicCube r m ∩ B) :=
    (ν.mono hcover).trans
      (measure_biUnion_finset_le (μ := ν) S
        (fun m => dyadicCube r m ∩ B))
  have hpiece (m : Fin n → ℤ) :
      (d r * b r) * ν (dyadicCube r m ∩ B) ≤
        prefixComplexityOuterMeasure U B := by
    by_cases he : (dyadicCube r m ∩ B).Nonempty
    · have hcomplex :
          rationalSetComplexity U B ≤
            rationalSetComplexity U (dyadicCube r m) +
              KPPlain U (natBits r) + c := by
        simpa only [Nat.add_zero] using
          hc r m x (by simpa only [Nat.add_zero] using he)
      have hweight :
          d r * prefixComplexityOuterMeasure U (dyadicCube r m) ≤
            prefixComplexityOuterMeasure U B := by
        simpa only [d] using explicitBall_weight_le_of_complexity U hcomplex
      calc
        (d r * b r) * ν (dyadicCube r m ∩ B) =
            d r * (b r * ν (dyadicCube r m ∩ B)) := by ac_rfl
        _ ≤ d r * (b r * ν (dyadicCube r m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (ν.mono Set.inter_subset_left)
              (zero_le : (0 : ℝ≥0∞) ≤ b r))
            (zero_le : (0 : ℝ≥0∞) ≤ d r)
        _ ≤ d r * prefixComplexityOuterMeasure U (dyadicCube r m) :=
          mul_le_mul_of_nonneg_left (hdom r m)
            (zero_le : (0 : ℝ≥0∞) ≤ d r)
        _ ≤ prefixComplexityOuterMeasure U B := hweight
    · have hempty : dyadicCube r m ∩ B = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp he
      simp only [hempty, measure_empty, mul_zero]
      exact zero_le
  have hcard : (S.card : ℝ≥0∞) = D := by
    simp [S, D, card_dyadicCubeNearbyAddresses]
  have hsum :
      (d r * b r) * ν B ≤ D * prefixComplexityOuterMeasure U B := by
    calc
      (d r * b r) * ν B ≤
          (d r * b r) * (∑ m ∈ S, ν (dyadicCube r m ∩ B)) :=
        mul_le_mul_of_nonneg_left hνbound
          (zero_le : (0 : ℝ≥0∞) ≤ d r * b r)
      _ = ∑ m ∈ S, (d r * b r) * ν (dyadicCube r m ∩ B) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ S, prefixComplexityOuterMeasure U B :=
        Finset.sum_le_sum (fun m _ => hpiece m)
      _ = D * prefixComplexityOuterMeasure U B := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
  calc
    (D⁻¹ * (d r * b r)) * ν B =
        D⁻¹ * ((d r * b r) * ν B) := by ac_rfl
    _ ≤ D⁻¹ * (D * prefixComplexityOuterMeasure U B) :=
      mul_le_mul_of_nonneg_left hsum
        (zero_le : (0 : ℝ≥0∞) ≤ D⁻¹)
    _ = prefixComplexityOuterMeasure U B :=
      ENNReal.inv_mul_cancel_left hD0 hDt

/-- The complexity outer measure dominates every strongly finite
lower semicomputable outer measure on balls with an explicit loss.
Lutz--Lutz, Theorem 4.5 and Corollary 4.9. -/
theorem prefixComplexityOuterMeasure_ballDominatesByLoss {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (ν : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hν : StronglyFiniteOuterMeasure ν)
    (hlsc : LowerSemicomputableOuterMeasureRat ν) :
    BallDominatesByLoss (prefixComplexityOuterMeasure U) ν := by
  obtain ⟨a,ha,hcube⟩ :=
    prefixComplexityOuterMeasure_locallyOptimal_paperForm U hU ν hν hlsc
  let b : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal ((2 : ℝ) ^ (-a r))
  obtain ⟨c,hc⟩ := prefixComplexityOuterMeasure_ballDomination_weighted
    U hU ν b hcube
  let K (r : ℕ) : ℝ := ((KPPlain U (natBits r)).toNat : ℝ)
  have hK : IsSubexponentialLoss (fun r => K r + (c : ℝ)) :=
    dyadicScaleLoss_prefix_tendsto_zero U hU c
  refine ⟨fun r => (a r + (K r + (c : ℝ))) + ((2*n : ℕ) : ℝ),
    (ha.add hK).add_const _, ?_⟩
  intro r x
  have hKcoe : ((KPPlain U (natBits r)).toNat : ENat) =
      KPPlain U (natBits r) :=
    ENat.natCast_toNat (KPPlain_ne_top_of_optimal U hU (natBits r))
  have hpow : ENNReal.ofReal ((2 : ℝ) ^ (-K r)) =
      complexityWeight (KPPlain U (natBits r)) := by
    calc
      _ = (2 : ℝ≥0∞)⁻¹ ^ (KPPlain U (natBits r)).toNat :=
        explicitLossWeight_nat _
      _ = _ := by rw [← complexityWeight_coe, hKcoe]
  have hf : ENNReal.ofReal ((2 : ℝ) ^
      (-((a r + (K r + (c : ℝ))) + ((2*n : ℕ) : ℝ)))) =
      (2 : ℝ≥0∞)⁻¹ ^ (2*n) *
        ((((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))) * b r) := by
    simp only [explicitLossWeight_add, hpow, explicitLossWeight_nat, b]
    ac_rfl
  have hD : (((3 : ℕ)^n : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^(2*n) := by
    rw [Nat.cast_pow, pow_mul]
    norm_num only [Nat.cast_ofNat]
    gcongr
    norm_num
  have hsmall : (2 : ℝ≥0∞)⁻¹ ^ (2*n) ≤
      (((3 : ℕ)^n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_pow]
    exact ENNReal.inv_le_inv.mpr hD
  rw [hf]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall zero_le) zero_le).trans (hc r x)

/-- The second equivalence in Corollary 4.9, with an explicit positive
subexponential factor at every scale. -/
theorem locallyOptimalByLoss_iff_ballDomination_all {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (hlsc : LowerSemicomputableOuterMeasureRat μ) :
    IsLocallyOptimalByLoss μ ↔
      ∀ ν : OuterMeasure (EuclideanSpace ℝ (Fin n)),
        StronglyFiniteOuterMeasure ν →
        LowerSemicomputableOuterMeasureRat ν →
        BallDominatesByLoss μ ν := by
  constructor
  · intro h ν hs hl
    have hμκ := (locallyOptimalByLoss_iff_ballDomination U hU μ hμ hlsc).1 h
    exact hμκ.trans (prefixComplexityOuterMeasure_ballDominatesByLoss U hU ν hs hl)
  · intro h
    have hκ := prefixComplexityOuterMeasure_locallyOptimalByLoss (n := n) U hU
    exact (locallyOptimalByLoss_iff_ballDomination U hU μ hμ hlsc).2
      (h _ hκ.1 hκ.2.1)

/-- Global optimality implies local optimality with a constant
exponent loss. -/
theorem IsGloballyOptimal.isLocallyOptimalByLoss {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsGloballyOptimal μ) : IsLocallyOptimalByLoss μ := by
  refine ⟨hμ.1,lowerSemicomputableOuterMeasureRat_of_dyadic hμ.2.1,?_⟩
  intro ν hν hlsc
  obtain ⟨C,hC,hdom⟩ := hμ.2.2 ν hν
    (lowerSemicomputableOuterMeasure_of_rat hlsc)
  obtain ⟨d,hd⟩ := ENNReal.exists_inv_two_pow_lt (ne_of_gt hC)
  refine ⟨fun _ => (d : ℝ), ?_, ?_⟩
  · unfold IsSubexponentialLoss
    simpa only [div_eq_mul_inv,mul_zero] using
      tendsto_inv_atTop_nhds_zero_nat.const_mul (d : ℝ)
  · intro r m
    rw [explicitLossWeight_nat]
    exact (mul_le_mul_of_nonneg_right hd.le zero_le).trans (hdom (dyadicCube r m))

/-- The enumerated mixture is locally optimal in the explicit sense. -/
theorem rationalEnumerationMixture_locallyOptimalByLoss (n : ℕ) :
    IsLocallyOptimalByLoss (rationalEnumerationMixture n) :=
  (rationalEnumerationMixture_globallyOptimal n).isLocallyOptimalByLoss

/-- Both dimension identities hold for the explicit-loss local class.
Lutz--Lutz, Theorem 4.10. -/
theorem locallyOptimalByLoss_dimensions_eq {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : IsLocallyOptimalByLoss μ) (x : EuclideanSpace ℝ (Fin n)) :
    (liminf (outerMeasureBallLogRate (localBallMass μ x)) atTop =
      ((staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) x).1).toReal) ∧
    (limsup (outerMeasureBallLogRate (localBallMass μ x)) atTop =
      ((staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) x).2).toReal) :=
  ⟨locallyOptimal_localDimension_eq U hU μ hμ.toLocallyOptimalRat x,
    locallyOptimal_upperLocalDimension_eq U hU μ hμ.toLocallyOptimalRat x⟩

end Kolmogorov.PointToSet
