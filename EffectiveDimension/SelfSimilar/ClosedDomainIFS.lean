/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioMaps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated similarities on a nonempty closed Euclidean domain

A closed-domain iterated function system has a nonempty closed domain
inside a positive-dimensional Euclidean space and at least two strict
contraction ratios. Its generators are similarities of the domain
subtype into itself; no extension outside the domain and no surjectivity
onto the domain are assumed.

Finite-prefix images of a chosen domain point form a Cauchy sequence.
The resulting coding map is independent of the chosen point, has an
explicit prefix-agreement modulus, and is continuous on the compact
space of infinite addresses. Its range is therefore compact and closed
and satisfies the usual finite-union invariance equation.

For an unbounded domain, the raw nested sets obtained by applying a
word map to the entire domain need not have singleton intersection.
The geometrically valid nested-image theorem uses the canonical
invariant closed ball supplied by the contraction estimate.

J. H. Lutz and E. Mayordomo, *Dimensions of Points in Self-Similar
Fractals*, Section 5, closed-domain iterated function systems.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped Topology BigOperators NNReal

noncomputable section

/-- Infinite addresses over the `k` symbols of a closed-domain
iterated function system. Lutz--Mayordomo, Section 5. -/
abbrev ClosedDomainAddress (k : ℕ) := ℕ → Fin k

/-- An iterated function system on a nonempty closed Euclidean domain.
The maps are functions on the domain subtype, so the structure does not
postulate a global Euclidean extension. The positive ambient dimension
and the two-symbol lower bound record the hypotheses of the paper;
the latter is contained in `ratios.card_ge_two`.
Lutz--Mayordomo, Section 5, definition of an IFS. -/
structure ClosedDomainIFS (n k : ℕ) where
  /-- The paper works in a Euclidean space of positive dimension. -/
  dimension_pos : 0 < n
  /-- The finite family of ratios, including `2 ≤ k` and `0 < c_i < 1`. -/
  ratios : VariableRatioSystem k
  /-- The closed domain of the generators. -/
  domain : Set (VariableRatioSpace n)
  /-- Closedness supplies completeness of the domain subtype. -/
  domain_closed : IsClosed domain
  /-- The finite-prefix construction starts from a point of the domain. -/
  domain_nonempty : domain.Nonempty
  /-- Each generator maps the domain into itself. -/
  step : Fin k → domain → domain
  /-- Each generator scales all domain distances by its recorded ratio. -/
  step_dist : ∀ i x y,
    dist (step i x) (step i y) = ratios.ratio i * dist x y

/-- A chosen point of the nonempty closed domain. Its choice does not
affect the coding map. Lutz--Mayordomo, Section 5, finite-prefix limits. -/
noncomputable def ClosedDomainIFS.basePoint {n k : ℕ}
    (S : ClosedDomainIFS n k) : S.domain :=
  ⟨Classical.choose S.domain_nonempty,
    Classical.choose_spec S.domain_nonempty⟩

/-- The finite composition associated with a symbolic word. The first
letter acts last, matching the composition convention used by the
existing variable-ratio development. Lutz--Mayordomo, Section 5. -/
def ClosedDomainIFS.wordMap {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k))
    (x : S.domain) : S.domain :=
  variableWordMap S.step w x

/-- The empty word acts as the identity on the closed domain. -/
@[simp] theorem ClosedDomainIFS.wordMap_nil {n k : ℕ}
    (S : ClosedDomainIFS n k) (x : S.domain) :
    S.wordMap [] x = x := rfl

/-- A leading symbol acts after the word map of the remaining symbols. -/
@[simp] theorem ClosedDomainIFS.wordMap_cons {n k : ℕ}
    (S : ClosedDomainIFS n k) (i : Fin k)
    (w : List (Fin k)) (x : S.domain) :
    S.wordMap (i :: w) x = S.step i (S.wordMap w x) := rfl

/-- Closed-domain word maps compose according to concatenation. -/
theorem ClosedDomainIFS.wordMap_append {n k : ℕ}
    (S : ClosedDomainIFS n k) (u v : List (Fin k))
    (x : S.domain) :
    S.wordMap (u ++ v) x = S.wordMap u (S.wordMap v x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
      simp only [List.cons_append, ClosedDomainIFS.wordMap_cons]
      rw [ih]

/-- A finite closed-domain word map scales distances by the product
of its symbol ratios. Lutz--Mayordomo, Section 5. -/
theorem ClosedDomainIFS.wordMap_dist {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k))
    (x y : S.domain) :
    dist (S.wordMap w x) (S.wordMap w y) =
      variableWordRatio S.ratios w * dist x y := by
  exact variableWordMap_dist S.ratios S.step S.step_dist w x y

/-- Every finite closed-domain word map is injective. -/
theorem ClosedDomainIFS.wordMap_injective {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k)) :
    Function.Injective (S.wordMap w) := by
  intro x y hxy
  have hd := S.wordMap_dist w x y
  rw [hxy, dist_self] at hd
  have hzero : dist x y = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left
      (variableWordRatio_pos S.ratios w).ne'
  exact dist_eq_zero.mp hzero

/-- Every finite word map is Lipschitz with its exact similarity ratio. -/
theorem ClosedDomainIFS.wordMap_lipschitz {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k)) :
    LipschitzWith
      ⟨variableWordRatio S.ratios w,
        (variableWordRatio_pos S.ratios w).le⟩
      (S.wordMap w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (S.wordMap w x) (S.wordMap w y) ≤
    variableWordRatio S.ratios w * dist x y
  exact (S.wordMap_dist w x y).le

/-- Every finite word map, and in particular every generator, is continuous. -/
theorem ClosedDomainIFS.wordMap_continuous {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k)) :
    Continuous (S.wordMap w) :=
  (S.wordMap_lipschitz w).continuous

/-- Each generator is continuous on the closed domain. -/
theorem ClosedDomainIFS.step_continuous {n k : ℕ}
    (S : ClosedDomainIFS n k) (i : Fin k) :
    Continuous (S.step i) := by
  have h : S.wordMap ([i] : List (Fin k)) = S.step i := by
    funext x
    rfl
  rw [← h]
  exact S.wordMap_continuous ([i] : List (Fin k))

/-- A radius about the chosen domain point that is preserved by every
generator. It is finite even when the closed domain is unbounded.
Lutz--Mayordomo, Section 5, contraction bound. -/
noncomputable def ClosedDomainIFS.invariantRadius {n k : ℕ}
    (S : ClosedDomainIFS n k) : ℝ :=
  (∑ i : Fin k, dist (S.step i S.basePoint) S.basePoint) /
    (1 - S.ratios.maxRatio)

/-- The invariant radius is nonnegative. -/
theorem ClosedDomainIFS.invariantRadius_nonneg {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    0 ≤ S.invariantRadius := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun i hi => dist_nonneg
  · linarith [S.ratios.maxRatio_lt_one]

/-- Every generator preserves the closed invariant ball around the
chosen domain point. -/
theorem ClosedDomainIFS.step_invariantRadius {n k : ℕ}
    (S : ClosedDomainIFS n k) (i : Fin k) (x : S.domain)
    (hx : dist x S.basePoint ≤ S.invariantRadius) :
    dist (S.step i x) S.basePoint ≤ S.invariantRadius := by
  have hden : 1 - S.ratios.maxRatio ≠ 0 :=
    ne_of_gt (sub_pos.mpr S.ratios.maxRatio_lt_one)
  have hrad :
      (1 - S.ratios.maxRatio) * S.invariantRadius =
        ∑ j : Fin k, dist (S.step j S.basePoint) S.basePoint := by
    unfold ClosedDomainIFS.invariantRadius
    field_simp [hden]
  have hsingle : dist (S.step i S.basePoint) S.basePoint ≤
      ∑ j : Fin k, dist (S.step j S.basePoint) S.basePoint :=
    Finset.single_le_sum
      (f := fun j : Fin k => dist (S.step j S.basePoint) S.basePoint)
      (fun j _ => dist_nonneg) (Finset.mem_univ i)
  have htriangle :
      dist (S.step i x) S.basePoint ≤
        S.ratios.ratio i * dist x S.basePoint +
          dist (S.step i S.basePoint) S.basePoint := by
    calc
      dist (S.step i x) S.basePoint ≤
          dist (S.step i x) (S.step i S.basePoint) +
            dist (S.step i S.basePoint) S.basePoint :=
        dist_triangle _ _ _
      _ = _ := by rw [S.step_dist]
  have hmul :
      S.ratios.ratio i * dist x S.basePoint ≤
        S.ratios.maxRatio * S.invariantRadius :=
    mul_le_mul (S.ratios.ratio_le_maxRatio i) hx
      dist_nonneg S.ratios.maxRatio_pos.le
  calc
    dist (S.step i x) S.basePoint ≤
        S.ratios.ratio i * dist x S.basePoint +
          dist (S.step i S.basePoint) S.basePoint := htriangle
    _ ≤ S.ratios.maxRatio * S.invariantRadius +
          ∑ j : Fin k, dist (S.step j S.basePoint) S.basePoint :=
      add_le_add hmul hsingle
    _ ≤ S.invariantRadius := by nlinarith [hrad]

/-- Every finite word map preserves the invariant-radius bound. -/
theorem ClosedDomainIFS.wordMap_invariantRadius {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k))
    (x : S.domain) (hx : dist x S.basePoint ≤ S.invariantRadius) :
    dist (S.wordMap w x) S.basePoint ≤ S.invariantRadius := by
  induction w with
  | nil => simpa only [ClosedDomainIFS.wordMap_nil] using hx
  | cons i w ih =>
      simpa only [ClosedDomainIFS.wordMap_cons] using
        S.step_invariantRadius i (S.wordMap w x) ih

private theorem closedDomainPrefix_extension {k : ℕ}
    (T : ClosedDomainAddress k) {m p : ℕ} (hmp : m ≤ p) :
    ∃ v : List (Fin k), kAryPrefix T p = kAryPrefix T m ++ v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmp
  refine ⟨(List.range j).map (fun l => T (m + l)), ?_⟩
  simp [kAryPrefix, List.range_add, List.map_append,
    List.map_map, Function.comp_def]

/-- The distance between two finite-prefix approximants is bounded by
the maximum ratio raised to the shorter prefix length. -/
theorem ClosedDomainIFS.prefix_approximation_distance {n k : ℕ}
    (S : ClosedDomainIFS n k) (T : ClosedDomainAddress k)
    {m p : ℕ} (hmp : m ≤ p) :
    dist (S.wordMap (kAryPrefix T m) S.basePoint)
      (S.wordMap (kAryPrefix T p) S.basePoint) ≤
        S.invariantRadius * S.ratios.maxRatio ^ m := by
  obtain ⟨v, hv⟩ := closedDomainPrefix_extension T hmp
  have htail :
      dist (S.wordMap v S.basePoint) S.basePoint ≤
        S.invariantRadius :=
    S.wordMap_invariantRadius v S.basePoint
      (by simpa using S.invariantRadius_nonneg)
  have hratio :
      variableWordRatio S.ratios (kAryPrefix T m) ≤
        S.ratios.maxRatio ^ m := by
    simpa only [kAryPrefix_length] using
      (variableWordRatio_bounds S.ratios (kAryPrefix T m)).2
  calc
    dist (S.wordMap (kAryPrefix T m) S.basePoint)
        (S.wordMap (kAryPrefix T p) S.basePoint) =
      variableWordRatio S.ratios (kAryPrefix T m) *
        dist S.basePoint (S.wordMap v S.basePoint) := by
      rw [hv, S.wordMap_append, S.wordMap_dist]
    _ ≤ S.ratios.maxRatio ^ m * S.invariantRadius :=
      mul_le_mul hratio (by simpa only [dist_comm] using htail)
        dist_nonneg (pow_nonneg S.ratios.maxRatio_pos.le m)
    _ = S.invariantRadius * S.ratios.maxRatio ^ m := by ring

/-- Finite-prefix approximants form a Cauchy sequence in the complete
closed-domain subtype. -/
theorem ClosedDomainIFS.prefix_approximations_cauchy {n k : ℕ}
    (S : ClosedDomainIFS n k) (T : ClosedDomainAddress k) :
    CauchySeq (fun m => S.wordMap (kAryPrefix T m) S.basePoint) := by
  let bound : ℕ → ℝ :=
    fun m => S.invariantRadius * S.ratios.maxRatio ^ m
  have ht : Tendsto bound atTop (𝓝 0) := by
    dsimp only [bound]
    simpa only [mul_zero] using
      S.ratios.maxRatio_pow_tendsto_zero.const_mul S.invariantRadius
  exact cauchySeq_of_le_tendsto_0' bound
    (fun m p hmp => S.prefix_approximation_distance T hmp) ht

/-- The point of the closed domain coded by an infinite address.
Existence uses completeness of the closed domain subtype.
Lutz--Mayordomo, Section 5, coding map. -/
@[irreducible]
noncomputable def ClosedDomainIFS.codingMap {n k : ℕ}
    (S : ClosedDomainIFS n k) (T : ClosedDomainAddress k) : S.domain :=
  letI : Nonempty S.domain := ⟨S.basePoint⟩
  letI : CompleteSpace S.domain := S.domain_closed.completeSpace_coe
  limUnder atTop (fun m => S.wordMap (kAryPrefix T m) S.basePoint)

/-- The finite-prefix approximants converge to the closed-domain coding point. -/
theorem ClosedDomainIFS.tendsto_codingMap {n k : ℕ}
    (S : ClosedDomainIFS n k) (T : ClosedDomainAddress k) :
    Tendsto (fun m => S.wordMap (kAryPrefix T m) S.basePoint)
      atTop (𝓝 (S.codingMap T)) := by
  let : Nonempty S.domain := ⟨S.basePoint⟩
  let : CompleteSpace S.domain := S.domain_closed.completeSpace_coe
  unfold ClosedDomainIFS.codingMap
  exact (S.prefix_approximations_cauchy T).tendsto_limUnder

/-- The coding point is independent of the chosen starting point in
the closed domain. Lutz--Mayordomo, Section 5. -/
theorem ClosedDomainIFS.tendsto_codingMap_of_base {n k : ℕ}
    (S : ClosedDomainIFS n k) (T : ClosedDomainAddress k)
    (x : S.domain) :
    Tendsto (fun m => S.wordMap (kAryPrefix T m) x)
      atTop (𝓝 (S.codingMap T)) := by
  have hdiff :
      Tendsto (fun m =>
        dist (S.wordMap (kAryPrefix T m) x)
          (S.wordMap (kAryPrefix T m) S.basePoint))
        atTop (𝓝 0) := by
    have hupper : ∀ m,
        dist (S.wordMap (kAryPrefix T m) x)
          (S.wordMap (kAryPrefix T m) S.basePoint) ≤
        S.ratios.maxRatio ^ m * dist x S.basePoint := by
      intro m
      rw [S.wordMap_dist]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [kAryPrefix_length] using
          (variableWordRatio_bounds S.ratios (kAryPrefix T m)).2)
        dist_nonneg
    have hpow :
        Tendsto (fun m : ℕ => S.ratios.maxRatio ^ m)
          atTop (𝓝 0) :=
      S.ratios.maxRatio_pow_tendsto_zero
    have hscaled :
        Tendsto (fun m : ℕ =>
          S.ratios.maxRatio ^ m * dist x S.basePoint)
          atTop (𝓝 0) := by
      simpa only [zero_mul] using
        hpow.mul_const (dist x S.basePoint)
    exact squeeze_zero (fun m => dist_nonneg) hupper hscaled
  have hmain :
      Tendsto (fun m =>
        dist (S.wordMap (kAryPrefix T m) S.basePoint)
          (S.codingMap T)) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero).mp (S.tendsto_codingMap T)
  rw [tendsto_iff_dist_tendsto_zero]
  have hsum :
      Tendsto (fun m =>
        dist (S.wordMap (kAryPrefix T m) x)
            (S.wordMap (kAryPrefix T m) S.basePoint) +
          dist (S.wordMap (kAryPrefix T m) S.basePoint)
            (S.codingMap T)) atTop (𝓝 0) := by
    simpa only [zero_add] using hdiff.add hmain
  exact squeeze_zero (fun m => dist_nonneg)
    (fun m => dist_triangle _ _ _) hsum

/-- A finite prefix approximant is within the geometric tail bound of
the coded point. -/
theorem ClosedDomainIFS.prefix_approximation_coding_distance
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (T : ClosedDomainAddress k) (m : ℕ) :
    dist (S.wordMap (kAryPrefix T m) S.basePoint) (S.codingMap T) ≤
      S.invariantRadius * S.ratios.maxRatio ^ m := by
  have hdist :
      Tendsto (fun p =>
        dist (S.wordMap (kAryPrefix T m) S.basePoint)
          (S.wordMap (kAryPrefix T p) S.basePoint)) atTop
        (𝓝 (dist (S.wordMap (kAryPrefix T m) S.basePoint)
          (S.codingMap T))) :=
    tendsto_const_nhds.dist (S.tendsto_codingMap T)
  exact le_of_tendsto hdist
    (eventually_atTop.2 ⟨m, fun p hp =>
      S.prefix_approximation_distance T hp⟩)

private theorem kAryPrefix_eq_of_agree {k m : ℕ}
    {T U : ClosedDomainAddress k}
    (h : ∀ i < m, T i = U i) :
    kAryPrefix T m = kAryPrefix U m := by
  apply List.ext_getElem
  · simp
  · intro i hiT hiU
    have hi : i < m := by
      simpa only [kAryPrefix_length] using hiT
    simp only [kAryPrefix, List.getElem_map, List.getElem_range]
    exact h i hi

/-- Agreement on the first `m` symbols gives the explicit geometric
prefix modulus for the coding map. Lutz--Mayordomo, Section 5. -/
theorem ClosedDomainIFS.codingMap_dist_le_of_agree {n k : ℕ}
    (S : ClosedDomainIFS n k)
    (T U : ClosedDomainAddress k) (m : ℕ)
    (h : ∀ i < m, T i = U i) :
    dist (S.codingMap T) (S.codingMap U) ≤
      2 * S.invariantRadius * S.ratios.maxRatio ^ m := by
  have hp : kAryPrefix T m = kAryPrefix U m :=
    kAryPrefix_eq_of_agree h
  have hT := S.prefix_approximation_coding_distance T m
  have hU := S.prefix_approximation_coding_distance U m
  calc
    dist (S.codingMap T) (S.codingMap U) ≤
        dist (S.codingMap T)
          (S.wordMap (kAryPrefix T m) S.basePoint) +
        dist (S.wordMap (kAryPrefix T m) S.basePoint)
          (S.codingMap U) := dist_triangle _ _ _
    _ = dist (S.wordMap (kAryPrefix T m) S.basePoint)
          (S.codingMap T) +
        dist (S.wordMap (kAryPrefix U m) S.basePoint)
          (S.codingMap U) := by rw [dist_comm, hp]
    _ ≤ S.invariantRadius * S.ratios.maxRatio ^ m +
        S.invariantRadius * S.ratios.maxRatio ^ m := add_le_add hT hU
    _ = 2 * S.invariantRadius * S.ratios.maxRatio ^ m := by ring

/-- The closed-domain coding map is continuous for the product topology
on infinite addresses. The proof uses the explicit finite-prefix modulus. -/
theorem ClosedDomainIFS.codingMap_continuous {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    Continuous S.codingMap := by
  apply continuous_iff_continuousAt.2
  intro T
  rw [Metric.continuousAt_iff']
  intro ε hε
  have ht : Tendsto (fun m : ℕ =>
      2 * S.invariantRadius * S.ratios.maxRatio ^ m)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      S.ratios.maxRatio_pow_tendsto_zero.const_mul
        (2 * S.invariantRadius)
  obtain ⟨m, hm⟩ :=
    (ht.eventually (Iio_mem_nhds hε)).exists
  have hCylinder :
      {U : ClosedDomainAddress k | ∀ i < m, U i = T i} ∈ 𝓝 T := by
    rw [nhds_pi, Filter.mem_pi]
    refine ⟨Set.Iio m, Set.finite_Iio m,
      fun i => ({T i} : Set (Fin k)), ?_, ?_⟩
    · intro i
      simp
    · intro U hU i hi
      simpa using hU i hi
  filter_upwards [hCylinder] with U hU
  exact lt_of_le_of_lt
    (S.codingMap_dist_le_of_agree U T m
      (fun i hi => hU i hi)) hm

/-- The attractor as the range of the coding map into the closed domain.
Lutz--Mayordomo, Section 5, equation defining `F(S)`. -/
def closedDomainAttractor {n k : ℕ}
    (S : ClosedDomainIFS n k) : Set S.domain :=
  Set.range S.codingMap

/-- The closed-domain attractor is compact although the domain itself
need not be compact. -/
theorem closedDomainAttractor_compact {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    IsCompact (closedDomainAttractor S) :=
  isCompact_range S.codingMap_continuous

/-- The closed-domain attractor is closed in the domain. -/
theorem closedDomainAttractor_closed {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    IsClosed (closedDomainAttractor S) :=
  (closedDomainAttractor_compact S).isClosed

private def ClosedDomainIFS.firstSymbol {n k : ℕ}
    (S : ClosedDomainIFS n k) : Fin k :=
  ⟨0, lt_of_lt_of_le (by decide) S.ratios.card_ge_two⟩

/-- The attractor is nonempty. -/
theorem closedDomainAttractor_nonempty {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    (closedDomainAttractor S).Nonempty := by
  let T : ClosedDomainAddress k := fun _ => S.firstSymbol
  exact ⟨S.codingMap T, T, rfl⟩

private def prependClosedDomainAddress {k : ℕ}
    (i : Fin k) (T : ClosedDomainAddress k) : ClosedDomainAddress k
  | 0 => i
  | m + 1 => T m

private theorem kAryPrefix_prependClosedDomainAddress {k : ℕ}
    (i : Fin k) (T : ClosedDomainAddress k) (m : ℕ) :
    kAryPrefix (prependClosedDomainAddress i T) (m + 1) =
      i :: kAryPrefix T m := by
  apply List.ext_getElem
  · simp
  · intro p hp hq
    cases p <;> simp [kAryPrefix, prependClosedDomainAddress]

/-- Prepending a symbol to an address applies the corresponding
generator to its coding point. -/
theorem ClosedDomainIFS.codingMap_prepend {n k : ℕ}
    (S : ClosedDomainIFS n k) (i : Fin k)
    (T : ClosedDomainAddress k) :
    S.codingMap (prependClosedDomainAddress i T) =
      S.step i (S.codingMap T) := by
  have hnext : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_succ m) tendsto_id
  have hleft :=
    (S.tendsto_codingMap (prependClosedDomainAddress i T)).comp hnext
  have hleft' :
      Tendsto (fun m => S.step i
        (S.wordMap (kAryPrefix T m) S.basePoint)) atTop
        (𝓝 (S.codingMap (prependClosedDomainAddress i T))) := by
    simpa only [Function.comp_def,
      kAryPrefix_prependClosedDomainAddress,
      ClosedDomainIFS.wordMap_cons] using hleft
  have hright :=
    ((S.step_continuous i).tendsto (S.codingMap T)).comp
      (S.tendsto_codingMap T)
  exact tendsto_nhds_unique hleft' hright

/-- The attractor is the union of its first-level generator images. -/
theorem closedDomainAttractor_invariant {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    closedDomainAttractor S =
      ⋃ i : Fin k, S.step i '' closedDomainAttractor S := by
  ext z
  constructor
  · rintro ⟨T, rfl⟩
    let U : ClosedDomainAddress k := fun m => T (m + 1)
    have hT : T = prependClosedDomainAddress (T 0) U := by
      funext m
      cases m <;> rfl
    rw [hT, S.codingMap_prepend]
    exact Set.mem_iUnion.2
      ⟨T 0, ⟨S.codingMap U, ⟨U, rfl⟩, rfl⟩⟩
  · intro hz
    obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
    rcases hx with ⟨T, rfl⟩
    exact ⟨prependClosedDomainAddress i T,
      S.codingMap_prepend i T⟩

/-- The ambient Euclidean realization of the closed-domain coding map. -/
def ClosedDomainIFS.ambientCodingMap {n k : ℕ}
    (S : ClosedDomainIFS n k)
    (T : ClosedDomainAddress k) : VariableRatioSpace n :=
  S.codingMap T

/-- The attractor viewed as a subset of the ambient Euclidean space. -/
def closedDomainAttractorAmbient {n k : ℕ}
    (S : ClosedDomainIFS n k) : Set (VariableRatioSpace n) :=
  Set.range S.ambientCodingMap

/-- The ambient coding map is continuous. -/
theorem ClosedDomainIFS.ambientCodingMap_continuous {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    Continuous S.ambientCodingMap :=
  continuous_subtype_val.comp S.codingMap_continuous

/-- The ambient attractor is compact. -/
theorem closedDomainAttractorAmbient_compact {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    IsCompact (closedDomainAttractorAmbient S) :=
  isCompact_range S.ambientCodingMap_continuous

/-- The ambient attractor is closed. -/
theorem closedDomainAttractorAmbient_closed {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    IsClosed (closedDomainAttractorAmbient S) :=
  (closedDomainAttractorAmbient_compact S).isClosed

/-- The ambient attractor is nonempty. -/
theorem closedDomainAttractorAmbient_nonempty {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    (closedDomainAttractorAmbient S).Nonempty := by
  obtain ⟨x, hx⟩ := closedDomainAttractor_nonempty S
  rcases hx with ⟨T, rfl⟩
  exact ⟨S.ambientCodingMap T, T, rfl⟩

/-- The ambient invariance equation, stated without extending a generator
outside its closed domain. -/
theorem closedDomainAttractorAmbient_invariant {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    closedDomainAttractorAmbient S =
      ⋃ i : Fin k,
        Set.range (fun T : ClosedDomainAddress k =>
          ((S.step i (S.codingMap T) : S.domain) : VariableRatioSpace n)) := by
  ext z
  constructor
  · rintro ⟨T, rfl⟩
    let U : ClosedDomainAddress k := fun m => T (m + 1)
    have hT : T = prependClosedDomainAddress (T 0) U := by
      funext m
      cases m <;> rfl
    rw [hT, ClosedDomainIFS.ambientCodingMap,
      S.codingMap_prepend]
    exact Set.mem_iUnion.2 ⟨T 0, ⟨U, rfl⟩⟩
  · intro hz
    obtain ⟨i, T, rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨prependClosedDomainAddress i T, by
      rw [ClosedDomainIFS.ambientCodingMap, S.codingMap_prepend]⟩

/-- The canonical invariant closed ball used for valid nested-image
statements on a possibly unbounded domain. -/
def ClosedDomainIFS.invariantBall {n k : ℕ}
    (S : ClosedDomainIFS n k) : Set S.domain :=
  Metric.closedBall S.basePoint S.invariantRadius

/-- A bounded prefix cylinder is the image of the invariant ball under
a finite word map. These replace raw images of the whole unbounded domain. -/
def ClosedDomainIFS.invariantCylinder {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k)) : Set S.domain :=
  S.wordMap w '' S.invariantBall

/-- The chosen base point belongs to the invariant ball. -/
theorem ClosedDomainIFS.basePoint_mem_invariantBall {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    S.basePoint ∈ S.invariantBall := by
  change dist S.basePoint S.basePoint ≤ S.invariantRadius
  simpa using S.invariantRadius_nonneg

/-- Every word map sends the invariant ball into itself. -/
theorem ClosedDomainIFS.wordMap_mapsTo_invariantBall {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k)) :
    Set.MapsTo (S.wordMap w) S.invariantBall S.invariantBall := by
  intro x hx
  change dist (S.wordMap w x) S.basePoint ≤ S.invariantRadius
  exact S.wordMap_invariantRadius w x hx

/-- Bounded prefix cylinders are nested under word extension. -/
theorem ClosedDomainIFS.invariantCylinder_prefix_subset {n k : ℕ}
    (S : ClosedDomainIFS n k) {u v : List (Fin k)}
    (h : u <+: v) :
    S.invariantCylinder v ⊆ S.invariantCylinder u := by
  have hu : u = v.take u.length :=
    (List.prefix_iff_eq_take).mp h
  have hv : v = u ++ v.drop u.length := by
    calc
      v = v.take u.length ++ v.drop u.length :=
        (List.take_append_drop u.length v).symm
      _ = u ++ v.drop u.length := by rw [← hu]
  rintro z ⟨x, hx, rfl⟩
  refine ⟨S.wordMap (v.drop u.length) x,
    S.wordMap_mapsTo_invariantBall (v.drop u.length) hx, ?_⟩
  calc
    S.wordMap u (S.wordMap (v.drop u.length) x) =
        S.wordMap (u ++ v.drop u.length) x :=
      (S.wordMap_append u (v.drop u.length) x).symm
    _ = S.wordMap v x := by rw [← hv]

/-- Every bounded prefix cylinder is compact. -/
theorem ClosedDomainIFS.invariantCylinder_compact {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k)) :
    IsCompact (S.invariantCylinder w) := by
  let : ProperSpace S.domain := ProperSpace.of_isClosed S.domain_closed
  exact (isCompact_closedBall S.basePoint S.invariantRadius).image
    (S.wordMap_continuous w)

/-- The coding point belongs to every bounded prefix cylinder determined
by its address. -/
theorem ClosedDomainIFS.codingMap_mem_invariantCylinder {n k : ℕ}
    (S : ClosedDomainIFS n k) (T : ClosedDomainAddress k) (m : ℕ) :
    S.codingMap T ∈ S.invariantCylinder (kAryPrefix T m) := by
  apply (S.invariantCylinder_compact (kAryPrefix T m)).isClosed.mem_of_tendsto
    (S.tendsto_codingMap T)
  filter_upwards [eventually_ge_atTop m] with p hp
  obtain ⟨v, hv⟩ := closedDomainPrefix_extension T hp
  refine ⟨S.wordMap v S.basePoint, ?_, ?_⟩
  · exact S.wordMap_mapsTo_invariantBall v S.basePoint_mem_invariantBall
  · rw [hv, S.wordMap_append]

/-- The diameter estimate for a bounded prefix cylinder. -/
theorem ClosedDomainIFS.invariantCylinder_distance {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k))
    {x y : S.domain}
    (hx : x ∈ S.invariantCylinder w)
    (hy : y ∈ S.invariantCylinder w) :
    dist x y ≤
      2 * S.invariantRadius * S.ratios.maxRatio ^ w.length := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  change dist a S.basePoint ≤ S.invariantRadius at ha
  change dist b S.basePoint ≤ S.invariantRadius at hb
  have hab : dist a b ≤ 2 * S.invariantRadius := by
    calc
      dist a b ≤ dist a S.basePoint + dist S.basePoint b :=
        dist_triangle _ _ _
      _ ≤ S.invariantRadius + S.invariantRadius :=
        add_le_add ha (by simpa only [dist_comm] using hb)
      _ = 2 * S.invariantRadius := by ring
  have hratio := (variableWordRatio_bounds S.ratios w).2
  rw [S.wordMap_dist]
  calc
    variableWordRatio S.ratios w * dist a b ≤
        variableWordRatio S.ratios w * (2 * S.invariantRadius) :=
      mul_le_mul_of_nonneg_left hab
        (variableWordRatio_pos S.ratios w).le
    _ ≤ S.ratios.maxRatio ^ w.length * (2 * S.invariantRadius) :=
      mul_le_mul_of_nonneg_right hratio
        (mul_nonneg (by norm_num) S.invariantRadius_nonneg)
    _ = 2 * S.invariantRadius * S.ratios.maxRatio ^ w.length := by ring

/-- The coding point is the unique point in all bounded nested prefix
cylinders. This is the valid nested-image formulation for a closed,
possibly unbounded domain. -/
theorem ClosedDomainIFS.codingMap_unique_in_invariantCylinders
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (T : ClosedDomainAddress k) (x : S.domain)
    (hx : ∀ m, x ∈ S.invariantCylinder (kAryPrefix T m)) :
    x = S.codingMap T := by
  have hle : ∀ m : ℕ,
      dist x (S.codingMap T) ≤
        2 * S.invariantRadius * S.ratios.maxRatio ^ m := by
    intro m
    simpa only [kAryPrefix_length] using
      S.invariantCylinder_distance (kAryPrefix T m)
        (hx m) (S.codingMap_mem_invariantCylinder T m)
  have ht : Tendsto (fun m : ℕ =>
      2 * S.invariantRadius * S.ratios.maxRatio ^ m)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      S.ratios.maxRatio_pow_tendsto_zero.const_mul
        (2 * S.invariantRadius)
  have hz : dist x (S.codingMap T) ≤ 0 :=
    ge_of_tendsto' ht hle
  exact dist_eq_zero.mp (le_antisymm hz dist_nonneg)

/-- A global variable-ratio similarity system restricts to a
closed-domain system on the whole Euclidean space. No surjectivity field
is used in the closed-domain construction. -/
def VariableRatioIFS.toClosedDomainIFS {n k : ℕ}
    (S : VariableRatioIFS n k) (hn : 0 < n) : ClosedDomainIFS n k where
  dimension_pos := hn
  ratios := S.ratios
  domain := Set.univ
  domain_closed := isClosed_univ
  domain_nonempty := ⟨0, Set.mem_univ 0⟩
  step i x := ⟨S.step i x.1, Set.mem_univ _⟩
  step_dist := by
    intro i x y
    simpa only [Subtype.dist_eq] using S.step_dist i x.1 y.1

/-- Finite word maps for a global system agree with the coercions of
the corresponding whole-domain word maps. -/
@[simp] theorem VariableRatioIFS.toClosedDomainIFS_wordMap {n k : ℕ}
    (S : VariableRatioIFS n k) (hn : 0 < n)
    (w : List (Fin k))
    (x : (S.toClosedDomainIFS hn).domain) :
    ((S.toClosedDomainIFS hn).wordMap w x : VariableRatioSpace n) =
      variableRatioWordMap S w x.1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      change S.step i
          (((S.toClosedDomainIFS hn).wordMap w x :
            (S.toClosedDomainIFS hn).domain) : VariableRatioSpace n) =
        S.step i (variableRatioWordMap S w x.1)
      rw [ih]

/-- The existing global coding map is exactly the ambient coding map
of its whole-space closed-domain specialization. This is the
faithfulness statement relating the two interfaces. -/
theorem VariableRatioIFS.variableCodingMap_eq_closedDomainCodingMap
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n)
    (T : ClosedDomainAddress k) :
    variableCodingMap S T =
      ((S.toClosedDomainIFS hn).codingMap T : VariableRatioSpace n) := by
  let C := S.toClosedDomainIFS hn
  have hclosed :
      Tendsto (fun m =>
        ((C.wordMap (kAryPrefix T m) C.basePoint : C.domain) :
          VariableRatioSpace n)) atTop
        (𝓝 ((C.codingMap T : C.domain) : VariableRatioSpace n)) :=
    (continuous_subtype_val.tendsto _).comp
      (C.tendsto_codingMap T)
  have hclosed' :
      Tendsto (fun m =>
        variableRatioWordMap S (kAryPrefix T m)
          (C.basePoint : VariableRatioSpace n)) atTop
        (𝓝 ((C.codingMap T : C.domain) : VariableRatioSpace n)) := by
    simpa only [C, VariableRatioIFS.toClosedDomainIFS_wordMap] using hclosed
  have hglobal :=
    S.tendsto_codingMap_of_base T (C.basePoint : VariableRatioSpace n)
  exact tendsto_nhds_unique hglobal hclosed'

/-- The ambient attractor of a global system agrees with the ambient
attractor of its whole-space closed-domain specialization. -/
theorem VariableRatioIFS.range_variableCodingMap_eq_closedDomainAttractor
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n) :
    Set.range (variableCodingMap S) =
      closedDomainAttractorAmbient (S.toClosedDomainIFS hn) := by
  ext x
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T, by
      rw [ClosedDomainIFS.ambientCodingMap,
        ← S.variableCodingMap_eq_closedDomainCodingMap hn T]⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T, by
      rw [ClosedDomainIFS.ambientCodingMap,
        S.variableCodingMap_eq_closedDomainCodingMap hn T]⟩

end

end Kolmogorov.PointToSet
