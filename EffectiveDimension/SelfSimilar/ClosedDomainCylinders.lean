/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import EffectiveDimension.SelfSimilar.ScaledIsometryOnBall
import EffectiveDimension.SelfSimilar.ClosedDomainIFS
import EffectiveDimension.SelfSimilar.VariableRatioCylinders
import EffectiveDimension.SelfSimilar.VariableRatioRelativeIdentities

/-!
# Closed-domain cylinders and point-dimension rates

The open set condition uses a bounded nonempty ambient-open subset of
the closed domain. Word cylinders are nested, have their exact
similarity diameters, and are disjoint for incomparable words.
The coding limit belongs to every prefix-cylinder closure.

Two explicit stopping-word complexity comparisons imply both relative
point-dimension identities. The limit argument uses the ratio system
and does not require surjectivity of the closed-domain generators.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar
Fractals, Sections 5 and 6, Theorem 6.6, equations (6.10) and (6.11).
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped ENNReal Topology

noncomputable section

/-- The ambient image under a generator evaluated only on domain points.
Lutz--Mayordomo, Section 5, closed-domain similarities. -/
def closedDomainGeneratorImage {n k : ℕ}
    (S : ClosedDomainIFS n k) (i : Fin k)
    (G : Set (VariableRatioSpace n)) : Set (VariableRatioSpace n) :=
  (fun x : S.domain => (S.step i x : VariableRatioSpace n)) ''
    {x : S.domain | (x : VariableRatioSpace n) ∈ G}

/-- The open set condition with a bounded nonempty ambient-open witness
contained in the closed domain. Lutz--Mayordomo, Section 5. -/
structure ClosedDomainOSC {n k : ℕ}
    (S : ClosedDomainIFS n k) (G : Set (VariableRatioSpace n)) : Prop where
  /-- The witness is nonempty. Lutz--Mayordomo, Section 5. -/
  nonemptyG : G.Nonempty
  /-- Openness is in the ambient space. Lutz--Mayordomo, Section 5. -/
  openG : IsOpen G
  /-- The witness is bounded. Lutz--Mayordomo, Section 5. -/
  boundedG : Bornology.IsBounded G
  /-- The witness lies in the domain. Lutz--Mayordomo, Section 5. -/
  domainG : G ⊆ S.domain
  /-- Every generator preserves the witness. Lutz--Mayordomo, Section 5. -/
  stableG : ∀ i, closedDomainGeneratorImage S i G ⊆ G
  /-- Distinct generator images are disjoint. Lutz--Mayordomo, Section 5. -/
  disjointG : ∀ i j, i ≠ j →
    Disjoint (closedDomainGeneratorImage S i G)
      (closedDomainGeneratorImage S j G)

/-- Ambient generator images agree for the whole-space interpretation.
Lutz--Mayordomo, Section 5, open set condition. -/
@[simp] theorem VariableRatioIFS.closedDomainGeneratorImage_eq
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n)
    (i : Fin k) (G : Set (VariableRatioSpace n)) :
    closedDomainGeneratorImage (S.toClosedDomainIFS hn) i G =
      S.step i '' G := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x.1, hx, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, Set.mem_univ x⟩, hx, hxy⟩

/-- The closed-domain open set condition specializes to the global one.
Lutz--Mayordomo, Section 5, open set condition. -/
theorem VariableRatioIFS.closedDomainOSC_iff
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n)
    (G : Set (VariableRatioSpace n)) :
    ClosedDomainOSC (S.toClosedDomainIFS hn) G ↔ VariableRatioOSC S G := by
  constructor
  · intro h
    refine ⟨h.nonemptyG, h.openG, h.boundedG, ?_, ?_⟩
    · intro i
      simpa only [VariableRatioIFS.closedDomainGeneratorImage_eq] using
        h.stableG i
    · intro i j hij
      simpa only [VariableRatioIFS.closedDomainGeneratorImage_eq] using
        h.disjointG i j hij
  · intro h
    refine ⟨h.nonemptyG, h.openG, h.boundedG, ?_, ?_, ?_⟩
    · intro x hx
      exact Set.mem_univ x
    · intro i
      simpa only [VariableRatioIFS.closedDomainGeneratorImage_eq] using
        h.stableG i
    · intro i j hij
      simpa only [VariableRatioIFS.closedDomainGeneratorImage_eq] using
        h.disjointG i j hij

/-- The positive Moran-root predicate is unchanged on the whole space.
Lutz--Mayordomo, Section 5, similarity dimension. -/
theorem VariableRatioIFS.closedDomain_similarityDimension_iff
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n) (d : ℝ) :
    IsSimilarityDimension (S.toClosedDomainIFS hn).ratios d ↔
      IsSimilarityDimension S.ratios d := by
  rfl

/-- A generator is injective because its contraction ratio is positive.
Lutz--Mayordomo, Section 5, similarities. -/
theorem ClosedDomainIFS.step_injective {n k : ℕ}
    (S : ClosedDomainIFS n k) (i : Fin k) :
    Function.Injective (S.step i) := by
  exact S.wordMap_injective ([i] : List (Fin k))

/-- Images of domain balls lie in the corresponding scaled domain balls.
Lutz--Mayordomo, Section 5, similarity estimates. -/
theorem ClosedDomainIFS.wordMap_ball_subset {n k : ℕ}
    (S : ClosedDomainIFS n k) (w : List (Fin k))
    (x : S.domain) (r : ℝ) :
    S.wordMap w '' Metric.ball x r ⊆
      Metric.ball (S.wordMap w x) (variableWordRatio S.ratios w * r) := by
  rintro y ⟨z, hz, rfl⟩
  rw [Metric.mem_ball, S.wordMap_dist]
  exact mul_lt_mul_of_pos_left (Metric.mem_ball.mp hz)
    (variableWordRatio_pos S.ratios w)

/-- Word images of the domain are nested under extension of the word.
Lutz--Mayordomo, Section 5, closed-domain cylinders. -/
theorem ClosedDomainIFS.wordMap_range_prefix_subset {n k : ℕ}
    (S : ClosedDomainIFS n k) {u v : List (Fin k)} (h : u <+: v) :
    Set.range (S.wordMap v) ⊆ Set.range (S.wordMap u) := by
  have hu : u = v.take u.length := (List.prefix_iff_eq_take).mp h
  have hv : v = u ++ v.drop u.length := by
    calc
      v = v.take u.length ++ v.drop u.length :=
        (List.take_append_drop u.length v).symm
      _ = u ++ v.drop u.length := by rw [← hu]
  rintro z ⟨x, rfl⟩
  refine ⟨S.wordMap (v.drop u.length) x, ?_⟩
  calc
    S.wordMap u (S.wordMap (v.drop u.length) x) =
        S.wordMap (u ++ v.drop u.length) x :=
      (S.wordMap_append u (v.drop u.length) x).symm
    _ = S.wordMap v x := by rw [← hv]

/-- A coding point belongs to every full-domain prefix image.
Lutz--Mayordomo, Section 5, coding by contraction limits. -/
theorem ClosedDomainIFS.codingMap_mem_wordMap_range {n k : ℕ}
    (S : ClosedDomainIFS n k) (T : ClosedDomainAddress k) (m : ℕ) :
    S.codingMap T ∈ Set.range (S.wordMap (kAryPrefix T m)) := by
  obtain ⟨x, hx, hmap⟩ := S.codingMap_mem_invariantCylinder T m
  exact ⟨x, hmap⟩

/-- A bounded invariant cylinder has diameter at most twice the invariant
radius times its exact word ratio. Lutz--Mayordomo, Section 5. -/
theorem ClosedDomainIFS.invariantCylinder_distance_wordRatio
    {n k : ℕ} (S : ClosedDomainIFS n k) (w : List (Fin k))
    {x y : S.domain}
    (hx : x ∈ S.invariantCylinder w) (hy : y ∈ S.invariantCylinder w) :
    dist x y ≤ 2 * S.invariantRadius * variableWordRatio S.ratios w := by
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
  rw [S.wordMap_dist]
  calc
    variableWordRatio S.ratios w * dist a b ≤
        variableWordRatio S.ratios w * (2 * S.invariantRadius) :=
      mul_le_mul_of_nonneg_left hab (variableWordRatio_pos S.ratios w).le
    _ = 2 * S.invariantRadius * variableWordRatio S.ratios w := by ring

/-- The prefix approximation error is bounded by the invariant radius
times the exact word ratio. Lutz--Mayordomo, Section 5. -/
theorem ClosedDomainIFS.prefix_approximation_coding_distance_wordRatio
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (T : ClosedDomainAddress k) (m : ℕ) :
    dist (S.wordMap (kAryPrefix T m) S.basePoint) (S.codingMap T) ≤
      S.invariantRadius * variableWordRatio S.ratios (kAryPrefix T m) := by
  obtain ⟨x, hx, hmap⟩ := S.codingMap_mem_invariantCylinder T m
  change dist x S.basePoint ≤ S.invariantRadius at hx
  rw [← hmap, S.wordMap_dist]
  calc
    variableWordRatio S.ratios (kAryPrefix T m) * dist S.basePoint x ≤
        variableWordRatio S.ratios (kAryPrefix T m) * S.invariantRadius :=
      mul_le_mul_of_nonneg_left
        (by simpa only [dist_comm] using hx)
        (variableWordRatio_pos S.ratios (kAryPrefix T m)).le
    _ = S.invariantRadius * variableWordRatio S.ratios (kAryPrefix T m) := by
      ring

/-- Codes agreeing on a finite word have coding points at distance
bounded by its exact contraction ratio. Lutz--Mayordomo, Section 5. -/
theorem ClosedDomainIFS.codingMap_dist_le_wordRatio_of_prefix_eq
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (T U : ClosedDomainAddress k) (m : ℕ)
    (h : kAryPrefix T m = kAryPrefix U m) :
    dist (S.codingMap T) (S.codingMap U) ≤
      2 * S.invariantRadius * variableWordRatio S.ratios (kAryPrefix T m) := by
  have hT := S.prefix_approximation_coding_distance_wordRatio T m
  have hU := S.prefix_approximation_coding_distance_wordRatio U m
  rw [← h] at hU
  calc
    dist (S.codingMap T) (S.codingMap U) ≤
        dist (S.codingMap T) (S.wordMap (kAryPrefix T m) S.basePoint) +
        dist (S.wordMap (kAryPrefix T m) S.basePoint) (S.codingMap U) :=
      dist_triangle _ _ _
    _ ≤ S.invariantRadius * variableWordRatio S.ratios (kAryPrefix T m) +
        S.invariantRadius * variableWordRatio S.ratios (kAryPrefix T m) :=
      add_le_add (by simpa only [dist_comm] using hT) hU
    _ = 2 * S.invariantRadius * variableWordRatio S.ratios (kAryPrefix T m) := by
      ring

/-- The ambient cylinder obtained by applying a word to the OSC witness.
Lutz--Mayordomo, Section 5, cylinders of closed-domain systems. -/
def closedDomainCylinder {n k : ℕ}
    (S : ClosedDomainIFS n k) (G : Set (VariableRatioSpace n))
    (w : List (Fin k)) : Set (VariableRatioSpace n) :=
  (fun x : S.domain => (S.wordMap w x : VariableRatioSpace n)) ''
    {x : S.domain | (x : VariableRatioSpace n) ∈ G}

/-- Whole-space closed-domain cylinders agree with global cylinders.
Lutz--Mayordomo, Section 5, word images. -/
@[simp] theorem VariableRatioIFS.closedDomainCylinder_eq
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n)
    (G : Set (VariableRatioSpace n)) (w : List (Fin k)) :
    closedDomainCylinder (S.toClosedDomainIFS hn) G w =
      variableCylinder S G w := by
  ext z
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x.1, hx, by
      simpa only [VariableRatioIFS.toClosedDomainIFS_wordMap] using hxy⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨⟨x, Set.mem_univ x⟩, hx, ?_⟩
    simpa only [VariableRatioIFS.toClosedDomainIFS_wordMap] using hxy

/-- Every finite word preserves the open set witness.
Lutz--Mayordomo, Section 5, cylinder induction. -/
theorem ClosedDomainOSC.wordMap_stable {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (w : List (Fin k)) :
    closedDomainCylinder S G w ⊆ G := by
  induction w with
  | nil =>
      rintro z ⟨x, hx, rfl⟩
      simpa only [Set.mem_ofPred_eq, ClosedDomainIFS.wordMap_nil] using hx
  | cons i w ih =>
      rintro z ⟨x, hx, rfl⟩
      change (S.step i (S.wordMap w x) : VariableRatioSpace n) ∈ G
      exact hOSC.stableG i
        ⟨S.wordMap w x, ih ⟨x, hx, rfl⟩, rfl⟩

/-- Extending a word gives a subset of its prefix cylinder.
Lutz--Mayordomo, Section 5, nested cylinders. -/
theorem ClosedDomainOSC.cylinder_prefix_subset {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) {u v : List (Fin k)}
    (h : u <+: v) :
    closedDomainCylinder S G v ⊆ closedDomainCylinder S G u := by
  have hu : u = v.take u.length := (List.prefix_iff_eq_take).mp h
  have hv : v = u ++ v.drop u.length := by
    calc
      v = v.take u.length ++ v.drop u.length :=
        (List.take_append_drop u.length v).symm
      _ = u ++ v.drop u.length := by rw [← hu]
  rintro z ⟨x, hx, rfl⟩
  refine ⟨S.wordMap (v.drop u.length) x, ?_, ?_⟩
  · exact hOSC.wordMap_stable (v.drop u.length) ⟨x, hx, rfl⟩
  · exact congrArg (fun y : S.domain => (y : VariableRatioSpace n))
      ((S.wordMap_append u (v.drop u.length) x).symm.trans
        (congrArg (fun a => S.wordMap a x) hv.symm))

/-- Cylinders of prefix-incomparable words are disjoint.
Lutz--Mayordomo, Section 5 and Lemma 6.3. -/
theorem ClosedDomainOSC.cylinder_disjoint_of_incomparable
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (w v : List (Fin k))
    (hwv : ¬ w <+: v) (hvw : ¬ v <+: w) :
    Disjoint (closedDomainCylinder S G w)
      (closedDomainCylinder S G v) := by
  induction w generalizing v with
  | nil => exact False.elim (hwv (by simp))
  | cons i w ih =>
      cases v with
      | nil => exact False.elim (hvw (by simp))
      | cons j v =>
          by_cases hij : i = j
          · subst j
            have hwv' : ¬ w <+: v := by
              intro h
              exact hwv (by
                rw [List.prefix_iff_eq_take] at h ⊢
                simpa using congrArg (fun t => i :: t) h)
            have hvw' : ¬ v <+: w := by
              intro h
              exact hvw (by
                rw [List.prefix_iff_eq_take] at h ⊢
                simpa using congrArg (fun t => i :: t) h)
            apply Set.disjoint_left.mpr
            rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
            have heqD :
                S.step i (S.wordMap w x) = S.step i (S.wordMap v y) := by
              apply Subtype.ext
              simpa only [ClosedDomainIFS.wordMap_cons] using heq.symm
            have htail : S.wordMap w x = S.wordMap v y :=
              S.step_injective i heqD
            exact (Set.disjoint_left.mp (ih v hwv' hvw'))
              ⟨x, hx, rfl⟩
              ⟨y, hy, congrArg
                (fun a : S.domain => (a : VariableRatioSpace n)) htail.symm⟩
          · apply Set.disjoint_left.mpr
            rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
            have hleft :
                (S.step i (S.wordMap w x) : VariableRatioSpace n) ∈
                  closedDomainGeneratorImage S i G :=
              ⟨S.wordMap w x, hOSC.wordMap_stable w ⟨x, hx, rfl⟩, rfl⟩
            have hright :
                (S.step j (S.wordMap v y) : VariableRatioSpace n) ∈
                  closedDomainGeneratorImage S j G :=
              ⟨S.wordMap v y, hOSC.wordMap_stable v ⟨y, hy, rfl⟩, rfl⟩
            have hstep :
                (S.step i (S.wordMap w x) : VariableRatioSpace n) =
                  (S.step j (S.wordMap v y) : VariableRatioSpace n) := by
              simpa only [ClosedDomainIFS.wordMap_cons] using heq.symm
            exact (Set.disjoint_left.mp (hOSC.disjointG i j hij))
              hleft (by rw [hstep]; exact hright)

/-- Distances in a cylinder are bounded by the word ratio times the
witness diameter. Lutz--Mayordomo, Theorem 6.6, cylinder estimates. -/
theorem ClosedDomainOSC.cylinder_distance {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (w : List (Fin k))
    (x y : VariableRatioSpace n)
    (hx : x ∈ closedDomainCylinder S G w)
    (hy : y ∈ closedDomainCylinder S G w) :
    dist x y ≤ variableWordRatio S.ratios w * Metric.diam G := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  change dist (S.wordMap w a) (S.wordMap w b) ≤ _
  rw [S.wordMap_dist]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem'
      (Metric.isBounded_iff_ediam_ne_top.mp hOSC.boundedG) ha hb)
    (variableWordRatio_pos S.ratios w).le

/-- Every OSC cylinder is bounded by inclusion in the witness.
Lutz--Mayordomo, Section 5, invariant open set. -/
theorem ClosedDomainOSC.cylinder_bounded {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (w : List (Fin k)) :
    Bornology.IsBounded (closedDomainCylinder S G w) :=
  hOSC.boundedG.subset (hOSC.wordMap_stable w)

/-- Cylinder diameter scales by the exact product of the word ratios.
Lutz--Mayordomo, Theorem 6.6, estimate preceding equation (6.12). -/
theorem ClosedDomainOSC.cylinder_diam {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (w : List (Fin k)) :
    Metric.diam (closedDomainCylinder S G w) =
      variableWordRatio S.ratios w * Metric.diam G := by
  have hratio := variableWordRatio_pos S.ratios w
  have hfinite :=
    Metric.isBounded_iff_ediam_ne_top.mp (hOSC.cylinder_bounded w)
  have hupper :
      Metric.diam (closedDomainCylinder S G w) ≤
        variableWordRatio S.ratios w * Metric.diam G := by
    apply Metric.diam_le_of_forall_dist_le
      (mul_nonneg hratio.le Metric.diam_nonneg)
    intro x hx y hy
    exact hOSC.cylinder_distance w x y hx hy
  have hGdiam :
      Metric.diam G ≤
        Metric.diam (closedDomainCylinder S G w) /
          variableWordRatio S.ratios w := by
    apply Metric.diam_le_of_forall_dist_le
      (div_nonneg Metric.diam_nonneg hratio.le)
    intro x hx y hy
    have hxy :
        dist (S.wordMap w ⟨x, hOSC.domainG hx⟩)
          (S.wordMap w ⟨y, hOSC.domainG hy⟩) ≤
            Metric.diam (closedDomainCylinder S G w) :=
      Metric.dist_le_diam_of_mem' hfinite
        ⟨⟨x, hOSC.domainG hx⟩, hx, rfl⟩
        ⟨⟨y, hOSC.domainG hy⟩, hy, rfl⟩
    rw [S.wordMap_dist] at hxy
    have hxyAmbient :
        variableWordRatio S.ratios w * dist x y ≤
          Metric.diam (closedDomainCylinder S G w) := by
      simpa only [Subtype.dist_eq] using hxy
    exact (le_div_iff₀ hratio).2 (by
      simpa only [mul_comm] using hxyAmbient)
  apply le_antisymm hupper
  simpa only [mul_comm] using (le_div_iff₀ hratio).mp hGdiam

private theorem closedDomainCylinder_prefix_extension {k : ℕ}
    (T : ClosedDomainAddress k) {m p : ℕ} (hmp : m ≤ p) :
    ∃ v : List (Fin k), kAryPrefix T p = kAryPrefix T m ++ v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmp
  refine ⟨(List.range j).map (fun l => T (m + l)), ?_⟩
  simp [kAryPrefix, List.range_add, List.map_append,
    List.map_map, Function.comp_def]

/-- The coding point lies in every prefix-cylinder closure, using a
starting point in the domain. Lutz--Mayordomo, Sections 5 and 6. -/
theorem ClosedDomainOSC.codingMap_mem_closure_cylinder {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (T : ClosedDomainAddress k) (m : ℕ) :
    S.ambientCodingMap T ∈
      closure (closedDomainCylinder S G (kAryPrefix T m)) := by
  obtain ⟨x, hx⟩ := hOSC.nonemptyG
  have hxD : x ∈ S.domain := hOSC.domainG hx
  have hevent :
      ∀ᶠ p : ℕ in atTop,
        (S.wordMap (kAryPrefix T p) ⟨x, hxD⟩ : VariableRatioSpace n) ∈
          closure (closedDomainCylinder S G (kAryPrefix T m)) := by
    filter_upwards [eventually_ge_atTop m] with p hp
    obtain ⟨v, hv⟩ := closedDomainCylinder_prefix_extension T hp
    apply subset_closure
    refine ⟨S.wordMap v ⟨x, hxD⟩, ?_, ?_⟩
    · exact hOSC.wordMap_stable v ⟨⟨x, hxD⟩, hx, rfl⟩
    · rw [hv, S.wordMap_append]
  have hlimit :
      Tendsto
        (fun p => (S.wordMap (kAryPrefix T p) ⟨x, hxD⟩ :
          VariableRatioSpace n)) atTop (𝓝 (S.ambientCodingMap T)) :=
    (continuous_subtype_val.tendsto (S.codingMap T)).comp
      (S.tendsto_codingMap_of_base T ⟨x, hxD⟩)
  exact isClosed_closure.mem_of_tendsto hlimit hevent

/-- A cylinder closure lies in the closed ball about any cylinder point
with the word-ratio diameter bound. Lutz--Mayordomo, Sections 5 and 6. -/
theorem ClosedDomainOSC.closure_cylinder_subset_closedBall
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (w : List (Fin k))
    (q : VariableRatioSpace n) (hq : q ∈ closedDomainCylinder S G w) :
    closure (closedDomainCylinder S G w) ⊆
      Metric.closedBall q
        (variableWordRatio S.ratios w * Metric.diam G) := by
  apply closure_minimal
  · intro z hz
    exact Metric.mem_closedBall.mpr
      (hOSC.cylinder_distance w z q hz hq)
  · exact Metric.isClosed_closedBall

/-- The nested closures of bounded OSC cylinders contain at most one
point. Lutz--Mayordomo, Section 5, coding by shrinking cylinders. -/
theorem ClosedDomainOSC.nested_closure_unique
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (T : ClosedDomainAddress k)
    {x y : VariableRatioSpace n}
    (hx : ∀ m,
      x ∈ closure (closedDomainCylinder S G (kAryPrefix T m)))
    (hy : ∀ m,
      y ∈ closure (closedDomainCylinder S G (kAryPrefix T m))) :
    x = y := by
  obtain ⟨z, hz⟩ := hOSC.nonemptyG
  have hzD : z ∈ S.domain := hOSC.domainG hz
  have hanchor (m : ℕ) :
      (S.wordMap (kAryPrefix T m) ⟨z, hzD⟩ : VariableRatioSpace n) ∈
        closedDomainCylinder S G (kAryPrefix T m) :=
    ⟨⟨z, hzD⟩, hz, rfl⟩
  have hclosure (m : ℕ) :
      closure (closedDomainCylinder S G (kAryPrefix T m)) ⊆
        Metric.closedBall
          (S.wordMap (kAryPrefix T m) ⟨z, hzD⟩ : VariableRatioSpace n)
          (variableWordRatio S.ratios (kAryPrefix T m) * Metric.diam G) :=
    hOSC.closure_cylinder_subset_closedBall (kAryPrefix T m)
      (S.wordMap (kAryPrefix T m) ⟨z, hzD⟩ : VariableRatioSpace n)
      (hanchor m)
  have hbound (m : ℕ) :
      dist x y ≤ 2 * (S.ratios.maxRatio ^ m * Metric.diam G) := by
    have hxball := Metric.mem_closedBall.mp (hclosure m (hx m))
    have hyball := Metric.mem_closedBall.mp (hclosure m (hy m))
    have hyball' :
        dist (S.wordMap (kAryPrefix T m) ⟨z, hzD⟩ : VariableRatioSpace n)
          y ≤ variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G := by
      simpa only [dist_comm] using hyball
    have hratio :
        variableWordRatio S.ratios (kAryPrefix T m) ≤
          S.ratios.maxRatio ^ m := by
      simpa only [kAryPrefix_length] using
        (variableWordRatio_bounds S.ratios (kAryPrefix T m)).2
    have hscaled :
        variableWordRatio S.ratios (kAryPrefix T m) * Metric.diam G ≤
          S.ratios.maxRatio ^ m * Metric.diam G :=
      mul_le_mul_of_nonneg_right hratio Metric.diam_nonneg
    have htriangle :=
      dist_triangle x
        (S.wordMap (kAryPrefix T m) ⟨z, hzD⟩ : VariableRatioSpace n) y
    linarith only [hxball, hyball', hscaled, htriangle]
  have hlimit :
      Tendsto (fun m : ℕ =>
        2 * (S.ratios.maxRatio ^ m * Metric.diam G)) atTop (𝓝 0) := by
    have h := S.ratios.maxRatio_pow_tendsto_zero.mul_const
      (2 * Metric.diam G)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hzero : dist x y ≤ 0 := ge_of_tendsto' hlimit hbound
  exact dist_eq_zero.mp (le_antisymm hzero dist_nonneg)

/-- The ambient coding point is the unique point in all bounded
prefix-cylinder closures. Lutz--Mayordomo, Section 5. -/
theorem ClosedDomainOSC.existsUnique_codingMap_in_closure
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (T : ClosedDomainAddress k) :
    ∃! x : VariableRatioSpace n,
      ∀ m, x ∈ closure (closedDomainCylinder S G (kAryPrefix T m)) := by
  refine ⟨S.ambientCodingMap T,
    hOSC.codingMap_mem_closure_cylinder T, ?_⟩
  intro x hx
  exact hOSC.nested_closure_unique T hx
    (hOSC.codingMap_mem_closure_cylinder T)

/-- A domain word map sends an ambient interior ball onto a set
containing the correspondingly scaled ambient ball.
Lutz--Mayordomo, Lemma 6.4 and Theorem 6.6. -/
theorem ClosedDomainOSC.cylinder_inner_ball {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (q : S.domain) (r : ℝ)
    (hball : Metric.ball (q : VariableRatioSpace n) r ⊆ G)
    (w : List (Fin k)) :
    Metric.ball (S.wordMap w q : VariableRatioSpace n)
      (r * variableWordRatio S.ratios w) ⊆
        closedDomainCylinder S G w := by
  have hscaled := scaledIsometry_ball_image
    (fun x : S.domain => (S.wordMap w x : VariableRatioSpace n))
    (variableWordRatio_pos S.ratios w)
    (fun x y => by
      simpa only [Subtype.dist_eq] using S.wordMap_dist w x y)
    q r (hball.trans hOSC.domainG)
  intro z hz
  have hz' : z ∈ Metric.ball
      (S.wordMap w q : VariableRatioSpace n)
      (variableWordRatio S.ratios w * r) := by
    simpa only [mul_comm] using hz
  obtain ⟨x, hx, heq⟩ := hscaled hz'
  change (x : VariableRatioSpace n) ∈
    Metric.ball (q : VariableRatioSpace n) r at hx
  exact ⟨x, hball hx, heq⟩

/-- An accurate rational hub carries a half-radius ball contained in
its closed-domain word cylinder.
Lutz--Mayordomo, Lemma 6.4 and Theorem 6.6. -/
theorem ClosedDomainOSC.hub_ball_subset_cylinder {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w)
    (w : List (Fin k)) :
    Metric.ball (rationalEuclideanPoint (hub w))
      ((((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w) ⊆
        closedDomainCylinder S G w := by
  intro z hz
  apply hOSC.cylinder_inner_ball q ((2 : ℝ)⁻¹ ^ l) hball w
  apply Metric.mem_ball.mpr
  have hzdist := Metric.mem_ball.mp hz
  have hh := hhub w
  have htriangle := dist_triangle z
    (rationalEuclideanPoint (hub w))
    (S.wordMap w q : VariableRatioSpace n)
  have hdouble :
      (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w +
      (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w =
        ((2 : ℝ)⁻¹ ^ l) * variableWordRatio S.ratios w := by ring
  linarith only [hzdist, hh, htriangle, hdouble]

private def closedDomainPointPrecision {n k : ℕ}
    (S : ClosedDomainIFS n k) (O : Set ℕ)
    (T : KarySequence k) (r : ℕ) : ℝ :=
  (precisionComplexityNat (euclideanPresentation n) O
    (S.ambientCodingMap T) (dyadicRadius r) : ℝ)

private def closedDomainStoppingComplexity {k : ℕ}
    (R : VariableRatioSystem k) (O : Set ℕ)
    (A : VariableRatioApproximation R)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (T : KarySequence k) (r : ℕ) : ℝ :=
  (kAryWordComplexity k O
    (canonicalApproxPrefix R A m₀ hm₀ r T) : ℝ)

private def closedDomainStoppingInformation {k : ℕ}
    (R : VariableRatioSystem k)
    (A : VariableRatioApproximation R)
    (d : ℝ) (hd : IsSimilarityDimension R d)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (T : KarySequence k) (r : ℕ) : ℝ :=
  billingsleyInformation (similarityBillingsleyProbability R d hd)
    (canonicalApproxPrefix R A m₀ hm₀ r T)

/-- Two stopping-word complexity comparisons imply the lower and upper
point-dimension identities for a closed-domain coding point. The
comparisons are explicit hypotheses, together with computability of
the similarity probabilities.
Lutz--Mayordomo, Theorem 6.6, equations (6.10) and (6.11). -/
theorem closedDomainCoding_pointDimensions_eq_of_stopping_comparisons
    {n k : ℕ} (S : ClosedDomainIFS n k) (O : Set ℕ)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    (l : ℕ) (C : ℝ) (T : KarySequence k)
    (hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i))
    (hupper : ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation n) O
        (S.ambientCodingMap T) (dyadicRadius r) : ℝ) ≤
      (kAryWordComplexity k O
        (canonicalApproxPrefix S.ratios A m₀ hm₀.1 (r + l) T) : ℝ) +
          C + 2 * Real.logb 2 ((r : ℝ) + 1))
    (hlower : ∀ r : ℕ,
      (kAryWordComplexity k O
        (canonicalApproxPrefix S.ratios A m₀ hm₀.1 (r + l) T) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) O
        (S.ambientCodingMap T) (dyadicRadius r) : ℝ) +
          C + 2 * Real.logb 2 ((r : ℝ) + 1)) :
    (staticPointDimensions (euclideanPresentation n) O
      (S.ambientCodingMap T)).1 =
        ENNReal.ofReal d * billingsleyDimension
          (similarityBillingsleyProbability S.ratios d hd) O T ∧
    (staticPointDimensions (euclideanPresentation n) O
      (S.ambientCodingMap T)).2 =
        ENNReal.ofReal d * billingsleyStrongDimension
          (similarityBillingsleyProbability S.ratios d hd) O T := by
  have hshift := rate_shift_log_liminf_limsup
    (closedDomainPointPrecision S O T)
    (closedDomainStoppingComplexity S.ratios O A m₀ hm₀.1 T)
    l C hupper hlower
  have hband : ∀ r : ℕ,
      (r : ℝ) * d <
          closedDomainStoppingInformation S.ratios A d hd m₀ hm₀.1 T r ∧
      closedDomainStoppingInformation S.ratios A d hd m₀ hm₀.1 T r <
          (r : ℝ) * d + α := by
    intro r
    simpa only [closedDomainStoppingInformation,
      similarityBillingsleyProbability_information_eq] using
      variableCanonicalPrefix_information_band
        S.ratios A d α hd m₀ hm₀ r T
        (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T)
        (canonicalApproxPrefix_isCanonical S.ratios A m₀ hm₀.1 r T)
  have hnormalize := rate_band_liminf_limsup
    (closedDomainStoppingComplexity S.ratios O A m₀ hm₀.1 T)
    (closedDomainStoppingInformation S.ratios A d hd m₀ hm₀.1 T)
    d α hd.1 hband
  have hdyadic :
      (fun r : ℕ => normalizedPrecisionComplexity
        (euclideanPresentation n) O (S.ambientCodingMap T) (dyadicRadius r))
        =ᶠ[atTop]
      (fun r : ℕ => ENNReal.ofReal
        (closedDomainPointPrecision S O T r / (r : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    simpa only [closedDomainPointPrecision, normalizedPrecisionComplexity,
      dyadicRadius, one_div] using
      dyadic_normalized_eq
        (precisionComplexityNat (euclideanPresentation n) O
          (S.ambientCodingMap T) (dyadicRadius r)) r (by omega)
  have hdims := staticPointDimensions_dyadic
    (euclideanPresentation n) O (S.ambientCodingMap T)
  have hmain := And.intro
    ((hdims.1.trans (Filter.liminf_congr hdyadic)).trans
      (hshift.1.trans hnormalize.1))
    ((hdims.2.trans (Filter.limsup_congr hdyadic)).trans
      (hshift.2.trans hnormalize.2))
  have hstopLower := variableRatioCanonicalPrefix_liminf_transfer
    O S.ratios A d α hd m₀ hm₀ T
  have hstopUpper := variableRatioCanonicalPrefix_limsup_transfer
    O S.ratios A d α hd m₀ hm₀ T
  have hrate :
      (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (kAryPrefix T m))) =ᶠ[atTop]
      billingsleyComplexityRate
        (similarityBillingsleyProbability S.ratios d hd) O T := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (billingsleyComplexityRate_eq_ofReal_div
      (similarityBillingsleyProbability S.ratios d hd)
      S.ratios.card_ge_two O T m (by omega)).symm
  constructor
  · calc
      (staticPointDimensions (euclideanPresentation n) O
          (S.ambientCodingMap T)).1 =
        ENNReal.ofReal d * liminf (fun r : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop := by
              simpa only [closedDomainStoppingComplexity,
                closedDomainStoppingInformation] using hmain.1
      _ = ENNReal.ofReal d * liminf (fun m : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (kAryPrefix T m))) atTop := by
              rw [hstopLower]
      _ = ENNReal.ofReal d * billingsleyLowerComplexityRate
          (similarityBillingsleyProbability S.ratios d hd) O T :=
            congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal d * z)
              (Filter.liminf_congr hrate)
      _ = ENNReal.ofReal d * billingsleyDimension
          (similarityBillingsleyProbability S.ratios d hd) O T := by
            rw [billingsleyDimension_eq_lowerComplexityRate
              (similarityBillingsleyProbability S.ratios d hd)
              S.ratios.card_ge_two O T hπc]
  · calc
      (staticPointDimensions (euclideanPresentation n) O
          (S.ambientCodingMap T)).2 =
        ENNReal.ofReal d * limsup (fun r : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop := by
              simpa only [closedDomainStoppingComplexity,
                closedDomainStoppingInformation] using hmain.2
      _ = ENNReal.ofReal d * limsup (fun m : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (kAryPrefix T m))) atTop := by
              rw [hstopUpper]
      _ = ENNReal.ofReal d * billingsleyUpperComplexityRate
          (similarityBillingsleyProbability S.ratios d hd) O T :=
            congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal d * z)
              (Filter.limsup_congr hrate)
      _ = ENNReal.ofReal d * billingsleyStrongDimension
          (similarityBillingsleyProbability S.ratios d hd) O T := by
            rw [billingsleyStrongDimension_eq_upperComplexityRate
              (similarityBillingsleyProbability S.ratios d hd)
              S.ratios.card_ge_two O T hπc]

/-- The lower point-dimension identity for the whole-space
closed-domain interpretation of a represented similarity system.
Lutz--Mayordomo, Theorem 6.6, equation (6.10). -/
theorem VariableRatioIFS.closedDomainCoding_pointDimension_eq
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n)
    (O : Set ℕ) (hS : VariableRatioRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC (S.toClosedDomainIFS hn) G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
      (((S.toClosedDomainIFS hn).codingMap T :
        (S.toClosedDomainIFS hn).domain) : VariableRatioSpace n)).1 =
      ENNReal.ofReal d * billingsleyDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  rw [← S.variableCodingMap_eq_closedDomainCodingMap hn T]
  exact variableRatioCoding_pointDimension_eq_representedIFS_relative
    hn O S hS ((S.closedDomainOSC_iff hn G).mp hOSC) d hd T

/-- The strong point-dimension identity for the whole-space
closed-domain interpretation of a represented similarity system.
Lutz--Mayordomo, Theorem 6.6, equation (6.11). -/
theorem VariableRatioIFS.closedDomainCoding_strongPointDimension_eq
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n)
    (O : Set ℕ) (hS : VariableRatioRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC (S.toClosedDomainIFS hn) G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
      (((S.toClosedDomainIFS hn).codingMap T :
        (S.toClosedDomainIFS hn).domain) : VariableRatioSpace n)).2 =
      ENNReal.ofReal d * billingsleyStrongDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  rw [← S.variableCodingMap_eq_closedDomainCodingMap hn T]
  exact variableRatioCoding_strongPointDimension_eq_representedIFS_relative
    hn O S hS ((S.closedDomainOSC_iff hn G).mp hOSC) d hd T

end

end Kolmogorov.PointToSet
