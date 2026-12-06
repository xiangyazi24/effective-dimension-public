/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullFullDimensionPairs
import EffectiveDimension.Distance.FiedlerStullDistanceLemmas

/-!
# A finite-scale counterexample to Fiedler–Stull, Lemma 22

For arXiv:2309.11701, the interval [1,2] can be wholly teal even
for a pair satisfying the full-dimensional information hypotheses.
The non-teal sum is then empty. At epsilon = 1/4, the proposed
all-scale upper bound is 1/2, but an optimal prefix machine has
no zero-length descriptions in any conditional context.
The eventual version of Lemma 22 is not contradicted.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal BigOperators
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

-- Minimize over precisely the indices used by the unconditional profile.
-- In particular, no canonicality restriction is imposed on these indices.
private theorem leastComplexityCenter (A : Set ℕ) :
    ∃ i : ℕ, ∀ j : ℕ, oracleNatComplexity A i ≤ oracleNatComplexity A j := by
  classical
  let P : ℕ → Prop := fun k => ∃ i : ℕ, oracleNatComplexity A i = k
  have hP : ∃ k : ℕ, P k := ⟨oracleNatComplexity A 0, 0, rfl⟩
  obtain ⟨i, hi⟩ : P (Nat.find hP) := Nat.find_spec hP
  refine ⟨i, fun j => ?_⟩
  rw [hi]
  exact Nat.find_min' hP ⟨j, rfl⟩

-- An admissible globally cheapest center attains the precision infimum.
private theorem profile_eq_at_leastCenter (A : Set ℕ) (i : ℕ)
    (hmin : ∀ j : ℕ, oracleNatComplexity A i ≤ oracleNatComplexity A j)
    (y : PlanePoint) (r : ℕ)
    (hy : dist ((euclideanPresentation 2).ι i) y < dyadicRadius r) :
    pinnedDistancePrecisionProfile A y r = (oracleNatComplexity A i : ℝ) := by
  have hupper :
      precisionComplexity (euclideanPresentation 2) A y (dyadicRadius r) ≤
        (oracleNatComplexity A i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hy le_rfl)
  obtain ⟨j, -, hj⟩ :=
    staticPointDimensions_attained (euclideanPresentation 2) A y
      (dyadicRadius r) (dyadicRadius_pos r)
  have hlower : (oracleNatComplexity A i : ENat) ≤
      precisionComplexity (euclideanPresentation 2) A y (dyadicRadius r) := by
    rw [hj]
    exact_mod_cast hmin j
  have heq := le_antisymm hupper hlower
  simp [pinnedDistancePrecisionProfile, precisionComplexityNat, heq]

-- The fixed optimal machine cannot halt on an empty program:
-- it must also be able to produce a different word in the same context.
private theorem oraclePrefixComplexity_one_le (A : Set ℕ) (w c : BitString) :
    1 ≤ oraclePrefixComplexityNat A w c := by
  classical
  by_contra h
  have hz : oraclePrefixComplexityNat A w c = 0 := by omega
  obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top
    (exists_optimalOraclePrefix_finite A w c)
  change (p.length : ENat) = oraclePrefixComplexity A w c at hlen
  rw [← oraclePrefixComplexity_coe, hz] at hlen
  have hpzero : p.length = 0 := by exact_mod_cast hlen
  have hpempty : p = [] := List.length_eq_zero_iff.mp hpzero
  subst p
  let v : BitString := if w = [] then [true] else []
  have hv : v ≠ w := by
    by_cases hw : w = []
    · simp [v, hw]
    · simp [v, hw, Ne.symm hw]
  obtain ⟨q, hq, -⟩ := exists_program_of_KP_ne_top
    (exists_optimalOraclePrefix_finite A v c)
  have hqempty : ([] : BitString) = q :=
    IsPrefixMachine.eq_of_prefix (exists_optimalOraclePrefix_spec A).2.1
      hp hq (by exact ⟨q, rfl⟩)
  subst q
  exact hv (Part.mem_unique hq hp)

-- Both extrema in the conditional precision definition are attained.
-- Consequently their value inherits the one-bit lower bound.
private theorem conditionalPrecision_one_le (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n))
    (r s : ℕ) :
    1 ≤ conditionalPrecisionComplexityNat m n hm hn A y z r s := by
  obtain ⟨j, -, i, -, heq⟩ :=
    conditionalPrecisionComplexity_max_attained m n hm hn A y z r s
  rw [heq, oracleConditionalIndexComplexity]
  exact oraclePrefixComplexity_one_le A
    (natBits (euclideanCanonicalIndex m i))
    (natBits (euclideanCanonicalIndex n j))

-- The affine interpolation of equal neighboring values is constant.
private theorem flatCell_teal (F : ℕ → ℝ) (h : F 1 = F 2) :
    Teal (rinterpolate F) 1 2 := by
  have hflat (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) 2) :
      rinterpolate F s = F 1 := by
    have hs' : s ∈ Set.Icc ((1 : ℤ) : ℝ) (((1 : ℤ) : ℝ) + 1) := by
      simpa only [Int.cast_one, one_add_one_eq_two] using hs
    have he : rinterpolate F s = F 1 + (s - 1) * (F 2 - F 1) := by
      convert rinterpolate_cell F (1 : ℤ) hs' using 1
      norm_num
    rw [he, ← h, sub_self, mul_zero, add_zero]
  intro s hs
  rw [hflat 2 (by norm_num [Set.mem_Icc]), hflat s hs]
  linarith only [hs.2]

-- The exact good-partition premises of the existing Lemma 22 export
-- at k = 1, r = 2. There is no index for the two-interval condition.
open Classical in
private theorem singletonTealPartition (f : ℝ → ℝ) (hteal : Teal f 1 2) :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ a 1 = 2 ∧ Monotone a ∧
      (∀ i < 1, Yellow f (a i) (a (i + 1)) ∨ Teal f (a i) (a (i + 1))) ∧
      (∀ i < 1, a (i + 1) ≤ 2 * a i) ∧
      (∀ i, i + 2 ≤ 1 → 2 * a i < a (i + 2)) ∧
      (Finset.range 1).filter (fun i => ¬ Teal f (a i) (a (i + 1))) = ∅ := by
  let a : ℕ → ℝ := fun i => (i : ℝ) + 1
  refine ⟨a, by norm_num [a], by norm_num [a], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp only [a]
    linarith only [hij']
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    right
    convert hteal using 1 <;> norm_num [a]
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    norm_num [a]
  · intro i hi
    omega
  · have hzero : Teal f (a 0) (a (0 + 1)) := by
      convert hteal using 1 <;> norm_num [a]
    simp [Finset.range_one, hzero]

/-- Fiedler–Stull (arXiv:2309.11701), Lemma 22: the unrestricted
finite-endpoint estimate fails for a genuine full-dimensional pin
and target satisfying the direction and retention hypotheses
(with the additional oracle empty). At right endpoint 2, the
single interval [1,2] is teal, its non-teal contribution is zero,
and the conditional reconstruction complexity exceeds
epsilon times the right endpoint for epsilon = 1/4. This refutes
the all-scale reading, not the sufficiently-large-endpoint version. -/
theorem fs2309_lemma22_counterexample :
    ∃ (A : Set ℕ) (x y : PlanePoint),
      FS2309FullPair A x y ∧
      Teal (rinterpolate (pinnedDistancePrecisionProfile A y)) 1 2 ∧
      (1/2 : ℝ) <
        (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) 2 2 : ℝ) := by
  classical
  obtain ⟨A, x, hball⟩ := fs2309_fullPair_every_ball
  obtain ⟨i, hmin⟩ := leastComplexityCenter A
  obtain ⟨y, hy, hpair⟩ := hball ((euclideanPresentation 2).ι i)
    (dyadicRadius 2) (dyadicRadius_pos 2)
  have hy2 : dist ((euclideanPresentation 2).ι i) y < dyadicRadius 2 := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hy
  have hy1 : dist ((euclideanPresentation 2).ι i) y < dyadicRadius 1 :=
    hy2.trans_le (dyadicRadius_antitone (by decide : 1 ≤ 2))
  have h1 := profile_eq_at_leastCenter A i hmin y 1 hy1
  have h2 := profile_eq_at_leastCenter A i hmin y 2 hy2
  let f := rinterpolate (pinnedDistancePrecisionProfile A y)
  have hteal : Teal f 1 2 :=
    flatCell_teal (pinnedDistancePrecisionProfile A y) (h1.trans h2.symm)
  obtain ⟨a, -, -, -, -, -, -, hbad⟩ := singletonTealPartition f hteal
  have hsum :
      ∑ i ∈ (Finset.range 1).filter (fun i => ¬ Teal f (a i) (a (i + 1))),
        ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y
          ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)) = 0 := by
    rw [hbad, Finset.sum_empty]
  have hnat := conditionalPrecision_one_le 2 1 (by decide) (by decide)
    (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) 2 2
  have hreal : (1 : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) 2 2 : ℝ) := by
    exact_mod_cast hnat
  refine ⟨A, x, y, hpair, hteal, ?_⟩
  calc
    (1/2 : ℝ) = (1/4 : ℝ) * 2 +
        ∑ i ∈ (Finset.range 1).filter (fun i => ¬ Teal f (a i) (a (i + 1))),
          ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y
            ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)) := by
      rw [hsum]
      norm_num
    _ < _ := by
      rw [hsum]
      linarith only [hreal]

end

end Kolmogorov.PointToSet
