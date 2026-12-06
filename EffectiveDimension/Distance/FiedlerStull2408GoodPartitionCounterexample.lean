/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStull2408ProjectionPartition
import EffectiveDimension.Line.Basic

/-!
# A finite-scale counterexample to Fiedler–Stull Lemma 23

Fiedler–Stull (arXiv:2408.00889v2), Lemma 23, p. 19.
Even after binding the interval indices correctly, the unqualified
finite-scale inequality fails. A rational center of globally least
description cost has a constant precision profile. Its scaled profile
is teal on the single interval [1,2], so the partition charge vanishes.
However, every conditional complexity for the chosen optimal prefix
machine is at least one.

This counterexample concerns the unqualified finite statement, not
the eventual estimate with a direction hypothesis in
`fiedlerStull2408_lemma23`.
-/

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal BigOperators

noncomputable section

/-- Every output of the actual optimal oracle prefix machine has
positive conditional program length, at every finite condition. -/
private theorem oracle_prefix_one_le (A : Set ℕ) (z w : BitString) :
    1 ≤ oraclePrefixComplexityNat A z w := by
  obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top
    (exists_optimalOraclePrefix_finite A z w)
  have hcast : (p.length : ENat) =
      (oraclePrefixComplexityNat A z w : ENat) := by
    calc
      (p.length : ENat) = oraclePrefixComplexity A z w := hlen
      _ = (oraclePrefixComplexityNat A z w : ENat) :=
        (oraclePrefixComplexity_coe A z w).symm
  have hlenNat : p.length = oraclePrefixComplexityNat A z w :=
    ENat.natCast_inj.mp hcast
  by_contra h
  have hzero : p.length = 0 := by omega
  have hnil : p = [] := by
    cases p with
    | nil => rfl
    | cons a l => simp at hzero
  subst p
  -- Another output must also have a producing program at this same condition.
  obtain ⟨q, hq, -⟩ := exists_program_of_KP_ne_top
    (exists_optimalOraclePrefix_finite A (true :: z) w)
  have hpre : ([] : BitString) <+: q := ⟨q, rfl⟩
  have hqnil : ([] : BitString) = q :=
    IsPrefixMachine.eq_of_prefix (exists_optimalOraclePrefix_spec A).2.1
      hp hq hpre
  rw [← hqnil] at hq
  have heq : z = true :: z := Part.mem_unique hp hq
  have hlength := congrArg List.length heq
  simp only [List.length_cons] at hlength
  omega

/-- The attained max-min complexity inherits the one-bit lower bound.
Attainment here includes finiteness, so no infinite value is passed
through its natural shadow. -/
private theorem planar_scalar_conditional_one_le (A : Set ℕ)
    (y : PlanePoint) (v : EuclideanSpace ℝ (Fin 1)) (r t : ℕ) :
    (1 : ℝ) ≤ (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      A y v r t : ℝ) := by
  obtain ⟨j, -, i, -, hK⟩ :=
    conditionalPrecisionComplexity_max_attained
      2 1 (by decide) (by decide) A y v r t
  have hpos : 1 ≤ oracleConditionalIndexComplexity A
      (euclideanCanonicalIndex 2 i) (euclideanCanonicalIndex 1 j) :=
    oracle_prefix_one_le A _ _
  rw [hK]
  exact_mod_cast hpos

/-- A center attaining the global minimum unconditional index cost
has precisely that precision cost at every dyadic radius. The lower
bound ranges over all indices of the actual Euclidean presentation. -/
private theorem exists_constant_precision_profile :
    ∃ (y : PlanePoint) (k : ℕ), ∀ r : ℕ,
      pinnedDistancePrecisionProfile (∅ : Set ℕ) y r = (k : ℝ) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ i : ℕ, oracleNatComplexity (∅ : Set ℕ) i = k
  have hP : ∃ k, P k := ⟨oracleNatComplexity ∅ 0, 0, rfl⟩
  let k : ℕ := Nat.find hP
  obtain ⟨i, hi⟩ := Nat.find_spec hP
  have hi' : oracleNatComplexity (∅ : Set ℕ) i = k := hi
  let y : PlanePoint := (euclideanPresentation 2).ι i
  have hmin (j : ℕ) : k ≤ oracleNatComplexity (∅ : Set ℕ) j :=
    Nat.find_min' hP ⟨j, rfl⟩
  refine ⟨y, k, fun r => ?_⟩
  have hnear : dist ((euclideanPresentation 2).ι i) y < dyadicRadius r := by
    change dist y y < dyadicRadius r
    rw [dist_self]
    exact dyadicRadius_pos r
  have hK : precisionComplexity (euclideanPresentation 2)
      (∅ : Set ℕ) y (dyadicRadius r) = (k : ENat) := by
    unfold precisionComplexity
    apply le_antisymm
    · refine (iInf_le_of_le i (iInf_le_of_le hnear le_rfl)).trans ?_
      rw [hi']
    · refine le_iInf₂ fun j _ => ?_
      exact ENat.natCast_le_natCast.mpr (hmin j)
  simp only [pinnedDistancePrecisionProfile, precisionComplexityNat,
    hK, ENat.toNat_natCast]

/-- Constant integer precision profiles interpolate to constant real
profiles, so the rescaled interval [1,2] is teal. -/
private theorem constant_profile_teal (y : PlanePoint) (k : ℕ)
    (hk : ∀ r : ℕ, pinnedDistancePrecisionProfile (∅ : Set ℕ) y r = (k : ℝ)) :
    Teal (fun s =>
      rinterpolate (pinnedDistancePrecisionProfile (∅ : Set ℕ) y) s /
        (1 / 2 : ℝ)) 1 2 := by
  have hflat (s : ℝ) :
      rinterpolate (pinnedDistancePrecisionProfile (∅ : Set ℕ) y) s = (k : ℝ) := by
    simp only [rinterpolate, hk, sub_self, mul_zero, add_zero]
  intro s hs
  change rinterpolate (pinnedDistancePrecisionProfile ∅ y) 2 / (1 / 2 : ℝ) - 2 ≤
    rinterpolate (pinnedDistancePrecisionProfile ∅ y) s / (1 / 2 : ℝ) - s
  rw [hflat 2, hflat s]
  linarith only [hs.2]

/-- Fiedler–Stull (arXiv:2408.00889v2), Lemma 23, fails as an
unqualified finite-scale indexed inequality. At radius precision two,
a single teal interval from one to two has zero charge. For
sigma = 1/2 and epsilon = 1/4 the asserted upper bound is 1/2,
whereas the actual conditional precision complexity is at least one.
This witness does not assert the later global direction condition. -/
theorem fiedlerStull2408_lemma23_finite_counterexample :
    ∃ x y : PlanePoint, x ≠ y ∧
      let A : Set ℕ := ∅
      let σ : ℝ := 1 / 2
      let g := fun s =>
        rinterpolate (pinnedDistancePrecisionProfile A y) s / σ
      ∃ p : ℕ → ℝ,
        p 0 = 1 ∧ p 1 = 2 ∧
        (∀ i < 1, 1 ≤ p i ∧ p i ≤ p (i+1) ∧
          p (i+1) ≤ 2 ∧ p (i+1) ≤ 2 * p i ∧
          Teal g (p i) (p (i+1))) ∧
        (∀ i, i+2 ≤ 1 → 2 * p i ≤ p (i+2)) ∧
        (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y
          (euclideanOne (dist x y)) 2 2 : ℝ) >
          (1/4 : ℝ) * 2 +
          ∑ i ∈ Finset.range 1,
            fiedlerStull2408PartitionCharge A y σ (p i) (p (i+1)) := by
  classical
  obtain ⟨y, k, hk⟩ := exists_constant_precision_profile
  let x : PlanePoint := y + lineParameters 1 0
  have hxy : x ≠ y := by
    intro h
    have he : y + lineParameters 1 0 = y + 0 := by
      simpa only [x, add_zero] using h
    have hz : lineParameters 1 0 = (0 : PlanePoint) := add_left_cancel he
    have hcoord := congrArg (fun z : PlanePoint => z (0 : Fin 2)) hz
    simp at hcoord
  let g : ℝ → ℝ := fun s =>
    rinterpolate (pinnedDistancePrecisionProfile (∅ : Set ℕ) y) s / (1 / 2 : ℝ)
  have ht : Teal g 1 2 := constant_profile_teal y k hk
  let p : ℕ → ℝ := fun i => if i = 0 then 1 else 2
  have hp0 : p 0 = 1 := by simp [p]
  have hp1 : p 1 = 2 := by simp [p]
  refine ⟨x, y, hxy, ?_⟩
  dsimp only
  refine ⟨p, hp0, hp1, ?_, ?_, ?_⟩
  · intro i hi
    have hz : i = 0 := by omega
    subst i
    change 1 ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ 2 ∧
      p 1 ≤ 2 * p 0 ∧ Teal g (p 0) (p 1)
    rw [hp0, hp1]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, ht⟩
  · intro i hi
    omega
  · have hcharge : fiedlerStull2408PartitionCharge (∅ : Set ℕ) y
        (1 / 2) 1 2 = 0 := by
      unfold fiedlerStull2408PartitionCharge
      exact ite_eq_left ht
    have hsum : (∑ i ∈ Finset.range 1,
        fiedlerStull2408PartitionCharge (∅ : Set ℕ) y (1 / 2)
          (p i) (p (i+1))) = 0 := by
      rw [Finset.sum_range_one]
      change fiedlerStull2408PartitionCharge (∅ : Set ℕ) y
        (1 / 2) (p 0) (p 1) = 0
      rw [hp0, hp1, hcharge]
    rw [hsum]
    have hK := planar_scalar_conditional_one_le
      (oracleJoin (∅ : Set ℕ) (pointOracle x)) y
      (euclideanOne (dist x y)) 2 2
    linarith only [hK]

end

end Kolmogorov.PointToSet
