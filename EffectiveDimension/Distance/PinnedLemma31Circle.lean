/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedAngularRefinement
import EffectiveDimension.Distance.PinnedLemma31Elementary
import EffectiveDimension.Distance.PinnedTheorem28Bootstrap

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

private theorem unitCircle_coarseGrid (e : PlanePoint) (he : ‖e‖ = 1) :
    ∃ q : Fin 2 → Fin 3, realDyadicGrid e 0 = fun j => ((q j).val : ℚ) - 1 := by
  have hcoord (j : Fin 2) : |e j| ≤ 1 := by
    simpa [Real.dist_eq, dist_zero_right, he] using euclidean_coordinate_dist_le e 0 j
  have hfloor (j : Fin 2) : -1 ≤ ⌊e j⌋ ∧ ⌊e j⌋ ≤ 1 := by
    obtain ⟨hl, hh⟩ := abs_le.mp (hcoord j)
    constructor
    · apply Int.le_floor.mpr
      simpa only [Int.cast_neg, Int.cast_one] using hl
    · have h := Int.floor_le (e j)
      have hp : (⌊e j⌋ : ℝ) ≤ (1 : ℝ) := h.trans hh
      exact_mod_cast hp
  have hto (j : Fin 2) : ((⌊e j⌋ + 1).toNat : ℤ) = ⌊e j⌋ + 1 :=
    Int.toNat_of_nonneg (by have h := (hfloor j).1; omega)
  let q (j : Fin 2) : Fin 3 := ⟨(⌊e j⌋ + 1).toNat, by have h := hfloor j; omega⟩
  refine ⟨q, ?_⟩
  funext j
  have hcast : ((q j).val : ℚ) = (⌊e j⌋ : ℚ) + 1 := by
    exact_mod_cast hto j
  simp [realDyadicGrid, realDyadicFloor, hcast]

private theorem unitCircle_coarseComplexity (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : PlanePoint, ‖e‖ = 1 →
      pinned28PointK A e 0 ≤ C := by
  obtain ⟨c, hc⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  let F (q : Fin 2 → Fin 3) : ℕ :=
    oracleComplexity A (rationalEuclideanVectorCode 2 (fun j => ((q j).val : ℚ) - 1))
  let M := (Finset.univ : Finset (Fin 2 → Fin 3)).sup F
  refine ⟨(M : ℝ) + 4 + |c|, by positivity, ?_⟩
  intro e he
  obtain ⟨q, hq⟩ := unitCircle_coarseGrid e he
  have h := (hc e 0).1
  rw [hq] at h
  have hlog : Real.logb 2 (↑(0 : ℕ) + 2) = 1 := by
    simpa only [Nat.cast_zero, zero_add] using Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  rw [hlog] at h
  have hM : F q ≤ M := Finset.le_sup (f := F) (Finset.mem_univ q)
  have hM' : (F q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  change pinned28PointK A e 0 ≤ (F q : ℝ) + 4 * 1 + c at h
  linarith only [h, hM', le_abs_self c]

private theorem unitCircle_coarseCondition (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e y : PlanePoint) (r : ℕ), ‖e‖ = 1 →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y 0 r : ℝ) ≤ C := by
  obtain ⟨b, hb, hB⟩ := unitCircle_coarseComplexity A
  obtain ⟨c, hC⟩ := euclideanPrecisionComplexity_canonical_attained A 2
  obtain ⟨a, hA⟩ := oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  refine ⟨b + c + a, by positivity, ?_⟩
  intro e y r he
  obtain ⟨i, hi, hk⟩ := hC e 0
  let U := natBits (euclideanCanonicalIndex 2 i)
  let M := oracleComplexity A U + a
  have hR :=
    conditionalPrecisionComplexityNat_le_of_approximants
      2 2 (by decide) (by decide) A e y 0 r M
      (fun j _ => ⟨i, hi, hA U (natBits (euclideanCanonicalIndex 2 j))⟩)
  have hk' : (oracleComplexity A U : ℝ) ≤ pinned28PointK A e 0 + (c : ℝ) := by
    change oracleNatComplexity A (euclideanCanonicalIndex 2 i) ≤ _ at hk
    change (oracleNatComplexity A (euclideanCanonicalIndex 2 i) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius 0) : ℝ) + (c : ℝ)
    exact_mod_cast hk
  have hR' : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y 0 r : ℝ) ≤
      (oracleComplexity A U : ℝ) + (a : ℝ) := by exact_mod_cast hR
  linarith only [hR', hk', hB e he]

/-- The accepted angular refinement yields a one-bit unit-circle
description rate. The bound is uniform in the direction and precision.
A fixed rational condition at zero is stripped at a constant cost. -/
theorem pinnedUnitCirclePrecisionBound_uniform (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : PlanePoint) (r : ℕ), ‖e‖ = 1 →
      pinned28PointK A e r ≤ (r : ℝ) + pinned28Log C r := by
  obtain ⟨b, hb, hB⟩ := unitCircle_coarseCondition A
  obtain ⟨a, ha, hA⟩ := pinnedAngularRefinement A
  obtain ⟨g, hg⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv
    2 2 (by decide) (by decide) A
  obtain ⟨p, hp⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  let Z := rationalEuclideanVectorCode 2 (0 : Fin 2 → ℚ)
  obtain ⟨c, hc⟩ := oracle_condition_map_le A (fun _ : BitString => Z) (Computable.const Z)
  let C : ℝ := 12 + a + b + |g| + |p| + c
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro e r he
  let L := Real.logb 2 ((r : ℝ) + 2)
  let E := rationalEuclideanVectorCode 2 (realDyadicGrid e r)
  have hZ : realDyadicGrid (0 : PlanePoint) r = 0 := by
    funext j
    simp [realDyadicGrid, realDyadicFloor]
  have hg' := (hg e 0 r).2
  rw [hZ] at hg'
  change (oraclePrefixComplexityNat A E Z : ℝ) ≤
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e 0 r r : ℝ) +
      8 * L + g at hg'
  have hp' := (hp e r).1
  change pinned28PointK A e r ≤ (oracleComplexity A E : ℝ) + 4 * L + p at hp'
  have hc' : (oracleComplexity A E : ℝ) ≤
      (oraclePrefixComplexityNat A E Z : ℝ) + (c : ℝ) := by exact_mod_cast hc E []
  have ha' := hA e 0 0 r (Nat.zero_le _) he
  simp only [Nat.sub_zero] at ha'
  have hLn : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  have hdom : (a + 12) * L ≤ C * L := by
    apply mul_le_mul_of_nonneg_right _ hLn
    dsimp [C]
    linarith only [hb, abs_nonneg g, abs_nonneg p, Nat.cast_nonneg (α := ℝ) c]
  change pinned28PointK A e r ≤ (r : ℝ) + (C * L + C)
  dsimp only [C] at hdom ⊢
  linarith only [ha', hB e 0 r he, hg', hp', hc', hdom,
    le_abs_self g, le_abs_self p]

/-- The quantitative upper half of the C5 estimate for every unit
direction, now with no extra circle-coding hypothesis. -/
theorem pinnedUnitCirclePrecisionBound (A : Set ℕ) (e : PlanePoint) :
    PinnedUnitCirclePrecisionBound A e := by
  intro he
  obtain ⟨C, hC, h⟩ := pinnedUnitCirclePrecisionBound_uniform A
  refine ⟨C, hC, fun r => ?_⟩
  simpa only [pinned28PointK, pinned28Log, add_assoc] using h e r he

/-- Lemma 31 supplies C5 from C1--C4 and the native uniform
projection row. All remaining finite estimates are proved. -/
theorem pinned28Lemma31_of_projection
    {d : ℝ} {A : Set ℕ} {x y : PlanePoint}
    (h : PinnedConditionsC1C4 d A x y)
    (h13 : StullProjectionUniform A x) :
    PinnedConditions d A x y :=
  pinned28Lemma31_of_elementary h h13 (pinnedRadialQuarterTurnRandomness A x y)
    (pinnedUnitCirclePrecisionBound A (pinnedRadialDirection x y))
    pinnedLemma31LogAbsorption_proved

end

end Kolmogorov.PointToSet
