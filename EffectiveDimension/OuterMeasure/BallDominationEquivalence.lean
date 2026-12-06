/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.PrefixComplexityLocalOptimality
import EffectiveDimension.OuterMeasure.DyadicBallComplexity
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Domination on dyadic balls and local optimality

Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Lemma 4.8
and Corollary 4.9.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped ENNReal

/-- Domination on all dyadic balls by one subexponential factor chosen
before the scale and center.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Corollary 4.9. -/
def BallDominatesRat {n : ℕ}
    (μ ν : OuterMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ b : ℕ → ℝ≥0∞, IsSubexponentialFactor b ∧
    ∀ r : ℕ, ∀ x : EuclideanSpace ℝ (Fin n),
      b r * ν (Metric.ball x (1 / (2 : ℝ) ^ r)) ≤
        μ (Metric.ball x (1 / (2 : ℝ) ^ r))

/-- A fixed increase of precision preserves a subexponential factor.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Lemma 4.8. -/
theorem IsSubexponentialFactor.shift_add {b : ℕ → ℝ≥0∞}
    (hb : IsSubexponentialFactor b) (d : ℕ) :
    IsSubexponentialFactor (fun r => b (r + d)) := by
  intro k hk
  obtain ⟨N, hN⟩ := hb (2 * k) (by omega)
  refine ⟨max N d, fun r hr => ?_⟩
  have hNr : N ≤ r := (le_max_left N d).trans hr
  have hdr : (d : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (le_max_right N d).trans hr
  have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * k by omega)
  have hratio :
      ((r + d : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ≤
        (r : ℝ) / (k : ℝ) := by
    apply (div_le_div_iff₀ hden hkreal).2
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdr) hkreal.le]
  calc
    ENNReal.ofReal ((2 : ℝ) ^ (-((r : ℝ) / (k : ℝ)))) ≤
        ENNReal.ofReal
          ((2 : ℝ) ^ (-(((r + d : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)))) :=
      ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hratio))
    _ ≤ b (r + d) := hN (r + d) (by omega)

/-- Cube domination is transitive by multiplication of its factors.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Corollary 4.6. -/
theorem CubeDominatesRat.trans {n : ℕ}
    {μ ν ξ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμν : CubeDominatesRat μ ν) (hνξ : CubeDominatesRat ν ξ) :
    CubeDominatesRat μ ξ := by
  obtain ⟨b, hb, h₁⟩ := hμν
  obtain ⟨c, hc, h₂⟩ := hνξ
  refine ⟨fun r => b r * c r, hb.mul hc, ?_⟩
  intro r m
  calc
    (b r * c r) * ξ (dyadicCube r m) =
        b r * (c r * ξ (dyadicCube r m)) := by rw [mul_assoc]
    _ ≤ b r * ν (dyadicCube r m) :=
      mul_le_mul_of_nonneg_left (h₂ r m) (zero_le : (0 : ℝ≥0∞) ≤ b r)
    _ ≤ μ (dyadicCube r m) := h₁ r m

/-- Ball domination is transitive by multiplication of its factors.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Corollary 4.9. -/
theorem BallDominatesRat.trans {n : ℕ}
    {μ ν ξ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμν : BallDominatesRat μ ν) (hνξ : BallDominatesRat ν ξ) :
    BallDominatesRat μ ξ := by
  obtain ⟨b, hb, h₁⟩ := hμν
  obtain ⟨c, hc, h₂⟩ := hνξ
  refine ⟨fun r => b r * c r, hb.mul hc, ?_⟩
  intro r x
  calc
    (b r * c r) * ξ (Metric.ball x (1 / (2 : ℝ)^r)) =
        b r * (c r * ξ (Metric.ball x (1 / (2 : ℝ)^r))) := by
      rw [mul_assoc]
    _ ≤ b r * ν (Metric.ball x (1 / (2 : ℝ)^r)) :=
      mul_le_mul_of_nonneg_left (h₂ r x) (zero_le : (0 : ℝ≥0∞) ≤ b r)
    _ ≤ μ (Metric.ball x (1 / (2 : ℝ)^r)) := h₁ r x

/-- For any outer measure, domination of the prefix complexity outer measure
on dyadic cubes is equivalent to domination on dyadic balls.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Lemma 4.8. -/
theorem cubeDominatesRat_prefixComplexity_iff_ballDominatesRat
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) :
    CubeDominatesRat μ (prefixComplexityOuterMeasure U) ↔
      BallDominatesRat μ (prefixComplexityOuterMeasure U) := by
  constructor
  · rintro ⟨b, hb, hdom⟩
    obtain ⟨k, c, hc⟩ :=
      prefixComplexityOuterMeasure_ball_domination_of_cube U hU μ b hdom
    refine ⟨fun r => b (r + k) *
      (((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))),
      (hb.shift_add k).mul (prefixComplexity_weight_subexponential U hU c), ?_⟩
    exact hc
  · rintro ⟨b, hb, hdom⟩
    obtain ⟨c, hc⟩ :=
      prefixComplexityOuterMeasure_cube_domination_of_ball U hU μ b hdom
    refine ⟨fun r => b (r + 1) *
      (((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))),
      (hb.shift_add 1).mul (prefixComplexity_weight_subexponential U hU c), ?_⟩
    exact hc

private theorem ballDomination_weight_add (a b : ENat) :
    complexityWeight (a + b) = complexityWeight a * complexityWeight b := by
  induction a using ENat.recTopCoe with
  | top => rw [top_add, complexityWeight_top, zero_mul]
  | coe k =>
    induction b using ENat.recTopCoe with
    | top => rw [add_top, complexityWeight_top, mul_zero]
    | coe m =>
      rw [← Nat.cast_add, complexityWeight_coe, complexityWeight_coe,
        complexityWeight_coe, pow_add]

private theorem ballDomination_weight_le_of_complexity {n : ℕ} (U : Map)
    {S T : Set (EuclideanSpace ℝ (Fin n))} {r c : ℕ}
    (h : rationalSetComplexity U T ≤
      rationalSetComplexity U S + KPPlain U (natBits r) + c) :
    ((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r)) *
      prefixComplexityOuterMeasure U S ≤ prefixComplexityOuterMeasure U T := by
  change _ * _ * rationalSetWeight U S ≤ rationalSetWeight U T
  rw [rationalSetWeight_eq_complexityWeight, rationalSetWeight_eq_complexityWeight]
  have hm := complexityWeight_le_of_le h
  rw [complexityWeight_add_nat, ballDomination_weight_add] at hm
  exact (by convert hm using 1; ac_rfl)

/-- Cube domination by the prefix complexity outer measure implies ball
domination, using at most three cubes per coordinate at each scale.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Lemma 4.7
and Corollary 4.9. -/
theorem prefixComplexityOuterMeasure_ballDomination_of_cubeDomination
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (ν : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hν : CubeDominatesRat (prefixComplexityOuterMeasure U) ν) :
    BallDominatesRat (prefixComplexityOuterMeasure U) ν := by
  classical
  obtain ⟨b, hb, hdom⟩ := hν
  obtain ⟨c, hc⟩ :=
    rationalSetComplexity_ball_le_dyadicCube_add_scale n 0 U hU
  let d : ℕ → ℝ≥0∞ := fun r =>
    ((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))
  let D : ℝ≥0∞ := ↑((3 : ℕ)^n)
  have hD0 : D ≠ 0 := by simp [D]
  have hDt : D ≠ ⊤ := by simp [D]
  have hd : IsSubexponentialFactor d :=
    prefixComplexity_weight_subexponential U hU c
  refine ⟨fun r => D⁻¹ * (d r * b r),
    subexponentialFactor_const_mul (hd.mul hb)
      (ENNReal.inv_pos.mpr hDt), ?_⟩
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
        simpa only [d] using ballDomination_weight_le_of_complexity U hcomplex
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

/-- The prefix complexity outer measure dominates every strongly finite
rational lower semicomputable outer measure on dyadic balls.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Theorem 4.5
and Corollary 4.9. -/
theorem prefixComplexityOuterMeasure_ballDominatesRat
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (ν : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hν : StronglyFiniteOuterMeasure ν)
    (hνlsc : LowerSemicomputableOuterMeasureRat ν) :
    BallDominatesRat (prefixComplexityOuterMeasure U) ν := by
  exact prefixComplexityOuterMeasure_ballDomination_of_cubeDomination U hU ν
    ((prefixComplexityOuterMeasure_locallyOptimal U hU).2.2 ν hν hνlsc)

/-- For a locally optimal reference measure, domination on dyadic cubes
is equivalent to domination on dyadic balls. The reference premise holds
for the prefix complexity outer measure by Theorem 4.5.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Lemma 4.8
and Corollary 4.9. -/
theorem cubeDominatesRat_iff_ballDominatesRat_of_locallyOptimal
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ ν : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hν : IsLocallyOptimalRat ν) :
    CubeDominatesRat μ ν ↔ BallDominatesRat μ ν := by
  have hκ := prefixComplexityOuterMeasure_locallyOptimal (n := n) U hU
  have hνκ : CubeDominatesRat ν (prefixComplexityOuterMeasure U) :=
    hν.2.2 _ hκ.1 hκ.2.1
  have hκν : CubeDominatesRat (prefixComplexityOuterMeasure U) ν :=
    hκ.2.2 _ hν.1 hν.2.1
  have hνκball : BallDominatesRat ν (prefixComplexityOuterMeasure U) :=
    (cubeDominatesRat_prefixComplexity_iff_ballDominatesRat U hU ν).1 hνκ
  have hκνball : BallDominatesRat (prefixComplexityOuterMeasure U) ν :=
    prefixComplexityOuterMeasure_ballDominatesRat U hU ν hν.1 hν.2.1
  constructor
  · intro h
    exact
      ((cubeDominatesRat_prefixComplexity_iff_ballDominatesRat U hU μ).1
        (h.trans hνκ)).trans hκνball
  · intro h
    exact
      ((cubeDominatesRat_prefixComplexity_iff_ballDominatesRat U hU μ).2
        (h.trans hνκball)).trans hκν

/-- Among strongly finite rational lower semicomputable outer measures,
local optimality is equivalent to ball domination of the prefix complexity
outer measure.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Corollary 4.9. -/
theorem locallyOptimal_iff_ballDomination
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (hμlsc : LowerSemicomputableOuterMeasureRat μ) :
    IsLocallyOptimalRat μ ↔
      BallDominatesRat μ (prefixComplexityOuterMeasure U) := by
  exact
    (locallyOptimal_iff_cubeDomination μ (prefixComplexityOuterMeasure U)
      hμ hμlsc (prefixComplexityOuterMeasure_locallyOptimal U hU)).trans
      (cubeDominatesRat_prefixComplexity_iff_ballDominatesRat U hU μ)

/-- A locally optimal outer measure dominates every strongly finite
rational lower semicomputable outer measure on dyadic balls.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Corollary 4.9. -/
theorem IsLocallyOptimalRat.ballDominatesRat
    {n : ℕ} {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsLocallyOptimalRat μ) (U : Map)
    (hU : IsOptimalPrefixConditional U) :
    ∀ ν : OuterMeasure (EuclideanSpace ℝ (Fin n)),
      StronglyFiniteOuterMeasure ν →
      LowerSemicomputableOuterMeasureRat ν → BallDominatesRat μ ν := by
  intro ν hν hνlsc
  have hμκ :=
    (locallyOptimal_iff_ballDomination U hU μ hμ.1 hμ.2.1).1 hμ
  exact hμκ.trans
    (prefixComplexityOuterMeasure_ballDominatesRat U hU ν hν hνlsc)

/-- Local optimality is equivalent to ball domination of every strongly
finite rational lower semicomputable outer measure.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Corollary 4.9. -/
theorem locallyOptimal_iff_ballDomination_all
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (hμlsc : LowerSemicomputableOuterMeasureRat μ) :
    IsLocallyOptimalRat μ ↔
      ∀ ν : OuterMeasure (EuclideanSpace ℝ (Fin n)),
        StronglyFiniteOuterMeasure ν →
        LowerSemicomputableOuterMeasureRat ν → BallDominatesRat μ ν := by
  constructor
  · intro h
    exact h.ballDominatesRat U hU
  · intro h
    have hκ := prefixComplexityOuterMeasure_locallyOptimal (n := n) U hU
    exact (locallyOptimal_iff_ballDomination U hU μ hμ hμlsc).2
      (h (prefixComplexityOuterMeasure U) hκ.1 hκ.2.1)

end Kolmogorov.PointToSet
