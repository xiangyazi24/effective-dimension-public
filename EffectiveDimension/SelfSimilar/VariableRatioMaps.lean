/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioIFS
import EffectiveDimension.Euclidean.PointChainGrid
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maps and coding for variable-ratio similarity systems

A finite family of onto similarities induces exact product-ratio
contraction on finite words. The maximum generator ratio bounds all
tails, making the finite-prefix images of an address a Cauchy sequence.
Its limit is the variable-ratio coding point.

J. H. Lutz and E. Mayordomo, *Dimensions of Points in Self-Similar
Fractals*, SIAM Journal on Computing 38 (2008), Sections 3–4.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology BigOperators

/-- The Euclidean space used for variable-ratio self-similar systems.
Lutz–Mayordomo (2008), Sections 3–4. -/
abbrev VariableRatioSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n)

/-- A family of onto similarities whose individual ratios are
recorded by a variable-ratio system.
Lutz–Mayordomo (2008), Sections 3–4. -/
structure VariableRatioIFS (n k : ℕ) where
  ratios : VariableRatioSystem k
  step : Fin k → VariableRatioSpace n → VariableRatioSpace n
  step_dist : ∀ i x y,
    dist (step i x) (step i y) = ratios.ratio i * dist x y
  step_surjective : ∀ i, Function.Surjective (step i)

/-- Each generator similarity is injective because its ratio is
strictly positive. Lutz–Mayordomo (2008), Section 3. -/
theorem VariableRatioIFS.step_injective {n k : ℕ}
    (S : VariableRatioIFS n k) (i : Fin k) :
    Function.Injective (S.step i) := by
  intro x y hxy
  have h := S.step_dist i x y
  rw [hxy, dist_self] at h
  have hzero : dist x y = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left
      (S.ratios.ratio_pos i).ne'
  exact dist_eq_zero.mp hzero

/-- The finite composition associated with a symbolic word.
The first letter acts last, as in the paper's composition convention.
Lutz–Mayordomo (2008), Section 3. -/
def variableRatioWordMap {n k : ℕ}
    (S : VariableRatioIFS n k)
    (w : List (Fin k)) (x : VariableRatioSpace n) :
    VariableRatioSpace n :=
  variableWordMap S.step w x

/-- The empty word acts as the identity map.
Lutz–Mayordomo (2008), Section 3. -/
@[simp] theorem variableRatioWordMap_nil {n k : ℕ}
    (S : VariableRatioIFS n k) (x : VariableRatioSpace n) :
    variableRatioWordMap S [] x = x := rfl

/-- The first symbol of a word acts after the map of its tail.
Lutz–Mayordomo (2008), Section 3. -/
@[simp] theorem variableRatioWordMap_cons {n k : ℕ}
    (S : VariableRatioIFS n k) (i : Fin k)
    (w : List (Fin k)) (x : VariableRatioSpace n) :
    variableRatioWordMap S (i :: w) x =
      S.step i (variableRatioWordMap S w x) := rfl

/-- Word maps compose according to concatenation of symbolic words.
Lutz–Mayordomo (2008), Section 3. -/
theorem variableRatioWordMap_append {n k : ℕ}
    (S : VariableRatioIFS n k)
    (u v : List (Fin k)) (x : VariableRatioSpace n) :
    variableRatioWordMap S (u ++ v) x =
      variableRatioWordMap S u (variableRatioWordMap S v x) := by
  induction u with
  | nil =>
      simp [variableRatioWordMap, variableWordMap]
  | cons i u ih =>
      simp only [List.cons_append, variableRatioWordMap_cons]
      rw [ih]

/-- A variable-ratio word map contracts by the product of its
individual symbol ratios.
Lutz–Mayordomo (2008), Section 3. -/
theorem variableRatioWordMap_dist {n k : ℕ}
    (S : VariableRatioIFS n k)
    (w : List (Fin k)) (x y : VariableRatioSpace n) :
    dist (variableRatioWordMap S w x)
      (variableRatioWordMap S w y) =
        variableWordRatio S.ratios w * dist x y := by
  exact variableWordMap_dist S.ratios S.step S.step_dist w x y

/-- Every finite word map is injective.
Lutz–Mayordomo (2008), Section 3. -/
theorem variableRatioWordMap_injective {n k : ℕ}
    (S : VariableRatioIFS n k) (w : List (Fin k)) :
    Function.Injective (variableRatioWordMap S w) := by
  intro x y hxy
  have hd := variableRatioWordMap_dist S w x y
  rw [hxy, dist_self] at hd
  have hzero : dist x y = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left
      (variableWordRatio_pos S.ratios w).ne'
  exact dist_eq_zero.mp hzero

/-- Every finite word map is onto Euclidean space.
Lutz–Mayordomo (2008), Section 3. -/
theorem variableRatioWordMap_surjective {n k : ℕ}
    (S : VariableRatioIFS n k) (w : List (Fin k)) :
    Function.Surjective (variableRatioWordMap S w) := by
  induction w with
  | nil =>
      intro z
      exact ⟨z, rfl⟩
  | cons i w ih =>
      intro z
      obtain ⟨y, hy⟩ := S.step_surjective i z
      obtain ⟨x, hx⟩ := ih y
      exact ⟨x, by
        simpa only [variableRatioWordMap_cons, hx] using hy⟩

/-- A bound for the displacement of every finite word image of the
origin. It uses only the finitely many generator displacements and
the maximum contraction ratio.
Lutz–Mayordomo (2008), coding-limit construction. -/
noncomputable def VariableRatioIFS.invariantRadius {n k : ℕ}
    (S : VariableRatioIFS n k) : ℝ :=
  (∑ i : Fin k, dist (S.step i 0) 0) /
    (1 - S.ratios.maxRatio)

/-- The invariant radius is nonnegative.
Lutz–Mayordomo (2008), coding-limit construction. -/
theorem VariableRatioIFS.invariantRadius_nonneg {n k : ℕ}
    (S : VariableRatioIFS n k) :
    0 ≤ S.invariantRadius := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun i hi => dist_nonneg
  · linarith [S.ratios.maxRatio_lt_one]

/-- Each generator preserves the closed ball about the origin with
radius given by the invariant-radius bound.
Lutz–Mayordomo (2008), coding-limit construction. -/
theorem VariableRatioIFS.step_invariantRadius {n k : ℕ}
    (S : VariableRatioIFS n k) (i : Fin k)
    (x : VariableRatioSpace n)
    (hx : dist x 0 ≤ S.invariantRadius) :
    dist (S.step i x) 0 ≤ S.invariantRadius := by
  have hden : 1 - S.ratios.maxRatio ≠ 0 :=
    ne_of_gt (sub_pos.mpr S.ratios.maxRatio_lt_one)
  have hrad :
      (1 - S.ratios.maxRatio) * S.invariantRadius =
        ∑ j : Fin k, dist (S.step j 0) 0 := by
    unfold VariableRatioIFS.invariantRadius
    field_simp [hden]
  have hK : dist (S.step i 0) 0 ≤
      ∑ j : Fin k, dist (S.step j 0) 0 :=
    Finset.single_le_sum (f := fun j : Fin k => dist (S.step j 0) 0)
      (fun j _ => dist_nonneg) (Finset.mem_univ i)
  have hstep :
      dist (S.step i x) 0 ≤
        S.ratios.ratio i * dist x 0 + dist (S.step i 0) 0 := by
    calc
      dist (S.step i x) 0 ≤
          dist (S.step i x) (S.step i 0) +
            dist (S.step i 0) 0 :=
        dist_triangle _ _ _
      _ = S.ratios.ratio i * dist x 0 +
            dist (S.step i 0) 0 := by
        rw [S.step_dist]
  have hmul :
      S.ratios.ratio i * dist x 0 ≤
        S.ratios.maxRatio * S.invariantRadius :=
    mul_le_mul (S.ratios.ratio_le_maxRatio i) hx
      dist_nonneg S.ratios.maxRatio_pos.le
  calc
    dist (S.step i x) 0 ≤
        S.ratios.ratio i * dist x 0 +
          dist (S.step i 0) 0 := hstep
    _ ≤ S.ratios.maxRatio * S.invariantRadius +
          ∑ j : Fin k, dist (S.step j 0) 0 :=
      add_le_add hmul hK
    _ ≤ S.invariantRadius := by
      nlinarith [hrad]

/-- Every finite word map preserves the invariant-radius bound.
Lutz–Mayordomo (2008), coding-limit construction. -/
theorem VariableRatioIFS.wordMap_invariantRadius {n k : ℕ}
    (S : VariableRatioIFS n k) (w : List (Fin k))
    (x : VariableRatioSpace n)
    (hx : dist x 0 ≤ S.invariantRadius) :
    dist (variableRatioWordMap S w x) 0 ≤ S.invariantRadius := by
  induction w with
  | nil =>
      simpa only [variableRatioWordMap_nil] using hx
  | cons i w ih =>
      simpa only [variableRatioWordMap_cons] using
        S.step_invariantRadius i
          (variableRatioWordMap S w x) ih

/-- Powers of the maximum contraction ratio tend to zero.
Lutz–Mayordomo (2008), contraction estimate. -/
theorem VariableRatioSystem.maxRatio_pow_tendsto_zero {k : ℕ}
    (S : VariableRatioSystem k) :
    Tendsto (fun m : ℕ => S.maxRatio ^ m) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · exact S.maxRatio_pos.le
  · exact S.maxRatio_lt_one

/-- A prefix of an address extends to every longer finite prefix.
Lutz–Mayordomo (2008), symbolic coding. -/
private theorem variableRatioPrefix_extension {k : ℕ}
    (T : ℕ → Fin k) {m p : ℕ} (hmp : m ≤ p) :
    ∃ v : List (Fin k),
      kAryPrefix T p = kAryPrefix T m ++ v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmp
  refine ⟨(List.range j).map (fun l => T (m + l)), ?_⟩
  simp [kAryPrefix, List.range_add, List.map_append,
    List.map_map, Function.comp_def]

/-- The distance between two prefix approximants is bounded by the
maximum contraction ratio raised to the shorter prefix length.
Lutz–Mayordomo (2008), coding-limit construction. -/
theorem VariableRatioIFS.prefix_approximation_distance {n k : ℕ}
    (S : VariableRatioIFS n k) (T : ℕ → Fin k)
    {m p : ℕ} (hmp : m ≤ p) :
    dist (variableRatioWordMap S (kAryPrefix T m) 0)
      (variableRatioWordMap S (kAryPrefix T p) 0) ≤
        S.invariantRadius * S.ratios.maxRatio ^ m := by
  obtain ⟨v, hv⟩ := variableRatioPrefix_extension T hmp
  have htail :
      dist (variableRatioWordMap S v 0) 0 ≤ S.invariantRadius :=
    S.wordMap_invariantRadius v 0 (by
      simpa using S.invariantRadius_nonneg)
  have htail' :
      dist 0 (variableRatioWordMap S v 0) ≤ S.invariantRadius := by
    simpa only [dist_comm] using htail
  have hratio :
      variableWordRatio S.ratios (kAryPrefix T m) ≤
        S.ratios.maxRatio ^ m := by
    simpa only [kAryPrefix_length] using
      (variableWordRatio_bounds S.ratios (kAryPrefix T m)).2
  calc
    dist (variableRatioWordMap S (kAryPrefix T m) 0)
        (variableRatioWordMap S (kAryPrefix T p) 0) =
        variableWordRatio S.ratios (kAryPrefix T m) *
          dist 0 (variableRatioWordMap S v 0) := by
            rw [hv, variableRatioWordMap_append,
              variableRatioWordMap_dist]
    _ ≤ S.ratios.maxRatio ^ m * S.invariantRadius :=
      mul_le_mul hratio htail' dist_nonneg
        (pow_nonneg S.ratios.maxRatio_pos.le m)
    _ = S.invariantRadius * S.ratios.maxRatio ^ m := by ring

/-- The finite-prefix images of an address form a Cauchy sequence.
Lutz–Mayordomo (2008), coding-limit construction. -/
theorem VariableRatioIFS.prefix_approximations_cauchy {n k : ℕ}
    (S : VariableRatioIFS n k) (T : ℕ → Fin k) :
    CauchySeq (fun m : ℕ =>
      variableRatioWordMap S (kAryPrefix T m) 0) := by
  let f : ℕ → VariableRatioSpace n :=
    fun m => variableRatioWordMap S (kAryPrefix T m) 0
  let bound : ℕ → ℝ :=
    fun m => S.invariantRadius * S.ratios.maxRatio ^ m
  have ht : Tendsto bound atTop (𝓝 0) := by
    dsimp only [bound]
    simpa only [mul_zero] using S.ratios.maxRatio_pow_tendsto_zero.const_mul
      S.invariantRadius
  have hb : ∀ m p : ℕ, m ≤ p → dist (f m) (f p) ≤ bound m := by
    intro m p hmp
    exact S.prefix_approximation_distance T hmp
  exact cauchySeq_of_le_tendsto_0' bound hb ht

/-- The point coded by an infinite address is the limit of its
finite word-map approximants, with base point zero.
Lutz–Mayordomo (2008), Theorem 4.6, symbolic coding. -/
@[irreducible]
noncomputable def variableCodingMap {n k : ℕ}
    (S : VariableRatioIFS n k) (T : ℕ → Fin k) :
    VariableRatioSpace n :=
  limUnder atTop
    (fun m : ℕ => variableRatioWordMap S (kAryPrefix T m) 0)

/-- The variable-ratio coding point is the limit of its
finite-prefix approximants.
Lutz–Mayordomo (2008), Theorem 4.6, symbolic coding. -/
private theorem variableCodingMap_eq_limUnder {n k : ℕ}
    (S : VariableRatioIFS n k) (T : ℕ → Fin k) :
    variableCodingMap S T =
      limUnder atTop
        (fun m : ℕ => variableRatioWordMap S (kAryPrefix T m) 0) := by
  unfold variableCodingMap
  congr

/-- The finite-prefix approximants converge to the variable-ratio
coding point.
Lutz–Mayordomo (2008), Theorem 4.6, symbolic coding. -/
theorem VariableRatioIFS.tendsto_codingMap {n k : ℕ}
    (S : VariableRatioIFS n k) (T : ℕ → Fin k) :
    Tendsto
      (fun m : ℕ => variableRatioWordMap S (kAryPrefix T m) 0)
      atTop (𝓝 (variableCodingMap S T)) := by
  rw [variableCodingMap_eq_limUnder]
  exact (S.prefix_approximations_cauchy T).tendsto_limUnder

/-- Coding is independent of the base point: finite word images of
any fixed point converge to the same address point.
Lutz–Mayordomo (2008), contraction geometry. -/
theorem VariableRatioIFS.tendsto_codingMap_of_base {n k : ℕ}
    (S : VariableRatioIFS n k) (T : ℕ → Fin k)
    (x : VariableRatioSpace n) :
    Tendsto
      (fun m : ℕ => variableRatioWordMap S (kAryPrefix T m) x)
      atTop (𝓝 (variableCodingMap S T)) := by
  have hdiff :
      Tendsto
        (fun m : ℕ =>
          dist (variableRatioWordMap S (kAryPrefix T m) x)
            (variableRatioWordMap S (kAryPrefix T m) 0))
        atTop (𝓝 0) := by
    have hupper :
        ∀ m : ℕ,
          dist (variableRatioWordMap S (kAryPrefix T m) x)
            (variableRatioWordMap S (kAryPrefix T m) 0) ≤
              S.ratios.maxRatio ^ m * dist x 0 := by
      intro m
      rw [variableRatioWordMap_dist]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [kAryPrefix_length] using
          (variableWordRatio_bounds S.ratios (kAryPrefix T m)).2)
        dist_nonneg
    exact squeeze_zero (fun m => dist_nonneg) hupper
      (by simpa only [zero_mul] using
        S.ratios.maxRatio_pow_tendsto_zero.mul_const (dist x 0))
  have hmain :
      Tendsto
        (fun m : ℕ =>
          dist (variableRatioWordMap S (kAryPrefix T m) 0)
            (variableCodingMap S T))
        atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero).mp (S.tendsto_codingMap T)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun m => dist_nonneg)
    (fun m => dist_triangle _ _ _) (by simpa only [add_zero] using hdiff.add hmain)

end Kolmogorov.PointToSet
