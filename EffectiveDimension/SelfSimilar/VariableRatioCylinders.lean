/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioMaps
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open cylinders and geometry for variable-ratio similarities

An open set condition witness is preserved by every word map.
Its cylinders have diameter equal to the word contraction ratio
times the diameter of the witness, contain correspondingly scaled
rational interior balls, and are disjoint whenever their words are
incomparable under the prefix relation. The coding point belongs to
the closure of each prefix cylinder and is the unique point in the
intersection of those closures.

J. H. Lutz and E. Mayordomo, *Dimensions of Points in Self-Similar
Fractals*, SIAM Journal on Computing 38 (2008), Sections 3–4 and
Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped Topology BigOperators

/-- The open set condition for a variable-ratio system.
The witness is open and bounded, is preserved by every generator,
and has pairwise disjoint first-level images.
Lutz–Mayordomo (2008), Section 3. -/
structure VariableRatioOSC {n k : ℕ}
    (S : VariableRatioIFS n k)
    (G : Set (VariableRatioSpace n)) : Prop where
  nonemptyG : G.Nonempty
  openG : IsOpen G
  boundedG : Bornology.IsBounded G
  stableG : ∀ i, S.step i '' G ⊆ G
  disjointG : ∀ i j, i ≠ j →
    Disjoint (S.step i '' G) (S.step j '' G)

/-- The image of the OSC witness under a finite word map.
Lutz–Mayordomo (2008), Section 4. -/
def variableCylinder {n k : ℕ}
    (S : VariableRatioIFS n k)
    (G : Set (VariableRatioSpace n))
    (w : List (Fin k)) : Set (VariableRatioSpace n) :=
  variableRatioWordMap S w '' G

/-- Every word image of the OSC witness remains inside the witness.
Lutz–Mayordomo (2008), open-cylinder induction. -/
theorem VariableRatioOSC.wordMap_stable {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G)
    (w : List (Fin k)) :
    variableRatioWordMap S w '' G ⊆ G := by
  induction w with
  | nil =>
      rintro z ⟨x, hx, rfl⟩
      simpa only [variableRatioWordMap_nil] using hx
  | cons i w ih =>
      rintro z ⟨x, hx, rfl⟩
      change S.step i (variableRatioWordMap S w x) ∈ G
      exact hOSC.stableG i
        ⟨variableRatioWordMap S w x, ih ⟨x, hx, rfl⟩, rfl⟩

/-- A prefix cylinder contains every cylinder whose word extends it.
Lutz–Mayordomo (2008), Section 4, nested-cylinder construction. -/
theorem VariableRatioOSC.cylinder_prefix_subset {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G)
    {u v : List (Fin k)} (h : u <+: v) :
    variableCylinder S G v ⊆ variableCylinder S G u := by
  have htake : u = v.take u.length :=
    (List.prefix_iff_eq_take).mp h
  have hv : v = u ++ v.drop u.length := by
    calc
      v = v.take u.length ++ v.drop u.length :=
        (List.take_append_drop u.length v).symm
      _ = u ++ v.drop u.length := by rw [← htake]
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  refine ⟨variableRatioWordMap S (v.drop u.length) x, ?_, ?_⟩
  · exact hOSC.wordMap_stable (v.drop u.length) ⟨x, hx, rfl⟩
  · calc
      variableRatioWordMap S u
          (variableRatioWordMap S (v.drop u.length) x) =
        variableRatioWordMap S (u ++ v.drop u.length) x :=
          (variableRatioWordMap_append S u (v.drop u.length) x).symm
      _ = variableRatioWordMap S v x := by rw [← hv]

/-- Prefix-incomparable words have disjoint open OSC cylinders.
Closures of these cylinders need not be disjoint.
Lutz–Mayordomo (2008), Section 3, open set condition. -/
theorem VariableRatioOSC.cylinder_disjoint_of_incomparable
    {n k : ℕ} {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G)
    (w v : List (Fin k))
    (hwv : ¬ w <+: v) (hvw : ¬ v <+: w) :
    Disjoint (variableCylinder S G w)
      (variableCylinder S G v) := by
  induction w generalizing v with
  | nil =>
      exact False.elim (hwv (by simp))
  | cons i w ih =>
      cases v with
      | nil =>
          exact False.elim (hvw (by simp))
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
            have htail : variableRatioWordMap S w x =
                variableRatioWordMap S v y := by
              apply S.step_injective i
              simpa only [variableRatioWordMap_cons] using heq.symm
            exact (Set.disjoint_left.mp (ih v hwv' hvw'))
              ⟨x, hx, rfl⟩ ⟨y, hy, htail.symm⟩
          · apply Set.disjoint_left.mpr
            rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
            have htailw : variableRatioWordMap S w x ∈ G :=
              hOSC.wordMap_stable w ⟨x, hx, rfl⟩
            have htailv : variableRatioWordMap S v y ∈ G :=
              hOSC.wordMap_stable v ⟨y, hy, rfl⟩
            have hleft :
                S.step i (variableRatioWordMap S w x) ∈
                  S.step i '' G :=
              ⟨variableRatioWordMap S w x, htailw, rfl⟩
            have hright :
                S.step j (variableRatioWordMap S v y) ∈
                  S.step j '' G :=
              ⟨variableRatioWordMap S v y, htailv, rfl⟩
            have hstep :
                S.step i (variableRatioWordMap S w x) =
                  S.step j (variableRatioWordMap S v y) := by
              simpa only [variableRatioWordMap_cons] using heq.symm
            exact (Set.disjoint_left.mp (hOSC.disjointG i j hij))
              hleft (by rw [hstep]; exact hright)

/-- A word cylinder is bounded whenever the OSC witness is bounded.
Lutz–Mayordomo (2008), Section 4, cylinder geometry. -/
private theorem variableRatioWordMap_image_bounded {n k : ℕ}
    (S : VariableRatioIFS n k) (G : Set (VariableRatioSpace n))
    (w : List (Fin k)) (hG : Bornology.IsBounded G) :
    Bornology.IsBounded (variableRatioWordMap S w '' G) := by
  have hGfinite : Metric.ediam G ≠ ⊤ :=
    Metric.isBounded_iff_ediam_ne_top.mp hG
  have hEd :
      Metric.ediam (variableRatioWordMap S w '' G) ≤
        ENNReal.ofReal
          (variableWordRatio S.ratios w * Metric.diam G) :=
    Metric.ediam_le_of_forall_dist_le (C :=
      variableWordRatio S.ratios w * Metric.diam G) (by
        intro x hx y hy
        rcases hx with ⟨x, hx, rfl⟩
        rcases hy with ⟨y, hy, rfl⟩
        rw [variableRatioWordMap_dist]
        exact mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem' hGfinite hx hy)
          (variableWordRatio_pos S.ratios w).le)
  exact Metric.isBounded_iff_ediam_ne_top.mpr
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEd)

/-- A similarity image has diameter equal to its contraction ratio
times the original diameter.
Lutz–Mayordomo (2008), Section 4, cylinder geometry. -/
private theorem variableRatioWordMap_image_diam {n k : ℕ}
    (S : VariableRatioIFS n k) (G : Set (VariableRatioSpace n))
    (w : List (Fin k)) (hG : Bornology.IsBounded G) :
    Metric.diam (variableRatioWordMap S w '' G) =
      variableWordRatio S.ratios w * Metric.diam G := by
  have hratio : 0 < variableWordRatio S.ratios w :=
    variableWordRatio_pos S.ratios w
  have hGfinite : Metric.ediam G ≠ ⊤ :=
    Metric.isBounded_iff_ediam_ne_top.mp hG
  have hImageBounded :=
    variableRatioWordMap_image_bounded S G w hG
  have hImageFinite :
      Metric.ediam (variableRatioWordMap S w '' G) ≠ ⊤ :=
    Metric.isBounded_iff_ediam_ne_top.mp hImageBounded
  have hupper :
      Metric.diam (variableRatioWordMap S w '' G) ≤
        variableWordRatio S.ratios w * Metric.diam G := by
    apply Metric.diam_le_of_forall_dist_le
      (mul_nonneg hratio.le Metric.diam_nonneg)
    intro z hz z' hz'
    rcases hz with ⟨x, hx, rfl⟩
    rcases hz' with ⟨y, hy, rfl⟩
    rw [variableRatioWordMap_dist]
    exact mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem' hGfinite hx hy) hratio.le
  have hGdiam :
      Metric.diam G ≤
        Metric.diam (variableRatioWordMap S w '' G) /
          variableWordRatio S.ratios w := by
    apply Metric.diam_le_of_forall_dist_le
      (div_nonneg Metric.diam_nonneg hratio.le)
    intro x hx y hy
    have hxy :
        dist (variableRatioWordMap S w x)
          (variableRatioWordMap S w y) ≤
            Metric.diam (variableRatioWordMap S w '' G) :=
      Metric.dist_le_diam_of_mem' hImageFinite
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [variableRatioWordMap_dist] at hxy
    exact (le_div_iff₀ hratio).2 (by
      simpa [mul_comm] using hxy)
  have hlower :
      variableWordRatio S.ratios w * Metric.diam G ≤
        Metric.diam (variableRatioWordMap S w '' G) := by
    calc
      variableWordRatio S.ratios w * Metric.diam G ≤
          variableWordRatio S.ratios w *
            (Metric.diam (variableRatioWordMap S w '' G) /
              variableWordRatio S.ratios w) :=
        mul_le_mul_of_nonneg_left hGdiam hratio.le
      _ = Metric.diam (variableRatioWordMap S w '' G) := by
        field_simp [hratio.ne']
  exact le_antisymm hupper hlower

/-- The diameter of an open OSC cylinder is its word ratio times
the diameter of the OSC witness.
Lutz–Mayordomo (2008), Section 4, cylinder geometry. -/
theorem VariableRatioOSC.cylinder_diam {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G) (w : List (Fin k)) :
    Metric.diam (variableCylinder S G w) =
      variableWordRatio S.ratios w * Metric.diam G := by
  simpa [variableCylinder] using
    variableRatioWordMap_image_diam S G w hOSC.boundedG

/-- Distances between points in one open OSC cylinder are bounded by
its exact similarity ratio times the diameter of the witness.
Lutz–Mayordomo (2008), Section 4, cylinder geometry. -/
theorem VariableRatioOSC.cylinder_distance {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : VariableRatioOSC S G)
    (w : List (Fin k))
    (x y : VariableRatioSpace n)
    (hx : x ∈ variableCylinder S G w)
    (hy : y ∈ variableCylinder S G w) :
    dist x y ≤
      variableWordRatio S.ratios w * Metric.diam G := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [variableRatioWordMap_dist]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem'
      (Metric.isBounded_iff_ediam_ne_top.mp hOSC.boundedG) ha hb)
    (variableWordRatio_pos S.ratios w).le

/-- A rational point and a dyadic ball inside the OSC witness.
The ball radius is fixed independently of the symbolic word.
Lutz–Mayordomo (2008), Lemma 4.4 and Theorem 4.6. -/
structure VariableRatioOSCGeometry {n k : ℕ}
    (S : VariableRatioIFS n k)
    (G : Set (VariableRatioSpace n)) where
  q₀ : Fin n → ℚ
  l : ℕ
  inner_ball :
    Metric.ball (rationalEuclideanPoint q₀) ((2 : ℝ)⁻¹ ^ l) ⊆ G

/-- Every open OSC cylinder contains a ball whose radius is the
fixed dyadic radius multiplied by the word contraction ratio.
Lutz–Mayordomo (2008), Lemma 4.4 and Theorem 4.6. -/
theorem VariableRatioOSCGeometry.cylinder_inner_ball {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (w : List (Fin k)) :
    Metric.ball
      (variableRatioWordMap S w (rationalEuclideanPoint g.q₀))
      (((2 : ℝ)⁻¹ ^ g.l) * variableWordRatio S.ratios w) ⊆
        variableCylinder S G w := by
  intro z hz
  obtain ⟨x, rfl⟩ := variableRatioWordMap_surjective S w z
  have hratio : 0 < variableWordRatio S.ratios w :=
    variableWordRatio_pos S.ratios w
  have hball := Metric.mem_ball.mp hz
  have hdist :
      dist (variableRatioWordMap S w x)
        (variableRatioWordMap S w (rationalEuclideanPoint g.q₀)) <
          ((2 : ℝ)⁻¹ ^ g.l) * variableWordRatio S.ratios w := by
    simpa only [dist_comm] using hball
  have hscaled :
      variableWordRatio S.ratios w *
          dist x (rationalEuclideanPoint g.q₀) <
        variableWordRatio S.ratios w * ((2 : ℝ)⁻¹ ^ g.l) := by
    calc
      variableWordRatio S.ratios w *
          dist x (rationalEuclideanPoint g.q₀) =
        dist (variableRatioWordMap S w x)
          (variableRatioWordMap S w (rationalEuclideanPoint g.q₀)) :=
        (variableRatioWordMap_dist S w x
          (rationalEuclideanPoint g.q₀)).symm
      _ < ((2 : ℝ)⁻¹ ^ g.l) * variableWordRatio S.ratios w :=
        hdist
      _ = variableWordRatio S.ratios w *
          ((2 : ℝ)⁻¹ ^ g.l) := by ring
  have hscaled' :
      dist x (rationalEuclideanPoint g.q₀) *
          variableWordRatio S.ratios w <
        (2 : ℝ)⁻¹ ^ g.l * variableWordRatio S.ratios w := by
    calc
      dist x (rationalEuclideanPoint g.q₀) *
          variableWordRatio S.ratios w =
        variableWordRatio S.ratios w *
          dist x (rationalEuclideanPoint g.q₀) := by ring
      _ < variableWordRatio S.ratios w * ((2 : ℝ)⁻¹ ^ g.l) :=
        hscaled
      _ = (2 : ℝ)⁻¹ ^ g.l * variableWordRatio S.ratios w := by ring
  have hxball :
      dist x (rationalEuclideanPoint g.q₀) <
        (2 : ℝ)⁻¹ ^ g.l := by
    by_contra hnot
    have hle : (2 : ℝ)⁻¹ ^ g.l ≤
        dist x (rationalEuclideanPoint g.q₀) := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hmul :=
        mul_lt_mul_of_pos_right hlt hratio
      linarith
    · rw [← heq] at hscaled'
      exact (lt_irrefl _) hscaled'
  exact ⟨x, g.inner_ball (Metric.mem_ball.mpr hxball), rfl⟩

/-- A finite-prefix cylinder is nested inside every cylinder whose
word is a prefix of that finite prefix.
Lutz–Mayordomo (2008), Section 4, coding addresses. -/
private theorem variableRatioPrefix_extension_cylinders {k : ℕ}
    (T : ℕ → Fin k) {m p : ℕ} (hmp : m ≤ p) :
    ∃ v : List (Fin k),
      kAryPrefix T p = kAryPrefix T m ++ v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmp
  refine ⟨(List.range j).map (fun l => T (m + l)), ?_⟩
  simp [kAryPrefix, List.range_add, List.map_append,
    List.map_map, Function.comp_def]

/-- The coding point belongs to the closure of every open cylinder
specified by one of its finite prefixes.
Lutz–Mayordomo (2008), Theorem 4.6, OSC cylinder closure. -/
theorem VariableRatioOSCGeometry.codingMap_mem_closure_cylinder
    {n k : ℕ} {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (hOSC : VariableRatioOSC S G)
    (T : ℕ → Fin k) (m : ℕ) :
    variableCodingMap S T ∈
      closure (variableCylinder S G (kAryPrefix T m)) := by
  have ha : 0 < (2 : ℝ)⁻¹ ^ g.l := by positivity
  have hbase :
      rationalEuclideanPoint g.q₀ ∈ G :=
    g.inner_ball
      (Metric.mem_ball.mpr (by simpa only [dist_self] using ha))
  have hevent :
      ∀ᶠ p : ℕ in atTop,
        variableRatioWordMap S (kAryPrefix T p)
            (rationalEuclideanPoint g.q₀) ∈
          closure (variableCylinder S G (kAryPrefix T m)) := by
    filter_upwards [eventually_ge_atTop m] with p hp
    obtain ⟨v, hv⟩ :=
      variableRatioPrefix_extension_cylinders T hp
    have htail :
        variableRatioWordMap S v (rationalEuclideanPoint g.q₀) ∈ G :=
      hOSC.wordMap_stable v
        ⟨rationalEuclideanPoint g.q₀, hbase, rfl⟩
    apply subset_closure
    refine ⟨variableRatioWordMap S v (rationalEuclideanPoint g.q₀),
      htail, ?_⟩
    symm
    calc
      variableRatioWordMap S (kAryPrefix T p)
          (rationalEuclideanPoint g.q₀) =
        variableRatioWordMap S (kAryPrefix T m ++ v)
          (rationalEuclideanPoint g.q₀) := by rw [hv]
      _ = variableRatioWordMap S (kAryPrefix T m)
            (variableRatioWordMap S v (rationalEuclideanPoint g.q₀)) :=
        variableRatioWordMap_append S (kAryPrefix T m) v
          (rationalEuclideanPoint g.q₀)
  exact isClosed_closure.mem_of_tendsto
    (S.tendsto_codingMap_of_base T (rationalEuclideanPoint g.q₀))
    hevent

/-- The nested closures of the OSC cylinders contain at most one
point, because their diameters tend to zero at the maximum ratio.
Lutz–Mayordomo (2008), Theorem 4.6, symbolic coding. -/
private def variablePrefixCylinder {n k : ℕ}
    (S : VariableRatioIFS n k)
    (G : Set (VariableRatioSpace n))
    (T : ℕ → Fin k) (m : ℕ) :
    Set (VariableRatioSpace n) :=
  variableCylinder S G (kAryPrefix T m)

/-- The nested closures of the OSC cylinders contain at most one
point, because their diameters tend to zero at the maximum ratio.
Lutz–Mayordomo (2008), Theorem 4.6, symbolic coding. -/
private theorem VariableRatioOSCGeometry.nested_closure_unique
    {n k : ℕ} {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (hOSC : VariableRatioOSC S G)
    (T : ℕ → Fin k)
    {x y : VariableRatioSpace n}
    (hx : ∀ m, x ∈
      closure (variablePrefixCylinder S G T m))
    (hy : ∀ m, y ∈
      closure (variablePrefixCylinder S G T m)) :
    x = y := by
  have ha : 0 < (2 : ℝ)⁻¹ ^ g.l := by positivity
  have hbase :
      rationalEuclideanPoint g.q₀ ∈ G :=
    g.inner_ball
      (Metric.mem_ball.mpr (by simpa only [dist_self] using ha))
  have hanchor (m : ℕ) :
      variableRatioWordMap S (kAryPrefix T m)
          (rationalEuclideanPoint g.q₀) ∈
        variableCylinder S G (kAryPrefix T m) :=
    ⟨rationalEuclideanPoint g.q₀, hbase, rfl⟩
  have hclosure (m : ℕ) :
      closure (variablePrefixCylinder S G T m) ⊆
        Metric.closedBall
          (variableRatioWordMap S (kAryPrefix T m)
            (rationalEuclideanPoint g.q₀))
          (variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G) := by
    apply closure_minimal
    · intro z hz
      have hzCylinder :
          z ∈ variableCylinder S G (kAryPrefix T m) := by
        change z ∈ variableCylinder S G (kAryPrefix T m) at hz
        exact hz
      have hdist :
          dist z
              (variableRatioWordMap S (kAryPrefix T m)
                (rationalEuclideanPoint g.q₀)) ≤
            variableWordRatio S.ratios (kAryPrefix T m) *
              Metric.diam G :=
        hOSC.cylinder_distance (kAryPrefix T m) z
          (variableRatioWordMap S (kAryPrefix T m)
            (rationalEuclideanPoint g.q₀))
          hzCylinder (hanchor m)
      exact Metric.mem_closedBall.mpr hdist
    · exact Metric.isClosed_closedBall
  have hbound (m : ℕ) :
      dist x y ≤
        2 * (S.ratios.maxRatio ^ m * Metric.diam G) := by
    have hratio :
        variableWordRatio S.ratios (kAryPrefix T m) ≤
          S.ratios.maxRatio ^ m := by
      simpa only [kAryPrefix_length] using
        (variableWordRatio_bounds S.ratios (kAryPrefix T m)).2
    let anchor : VariableRatioSpace n :=
      variableRatioWordMap S (kAryPrefix T m)
        (rationalEuclideanPoint g.q₀)
    have hxClosed :
        x ∈ Metric.closedBall anchor
          (variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G) := by
      have h :
          x ∈ Metric.closedBall
            (variableRatioWordMap S (kAryPrefix T m)
              (rationalEuclideanPoint g.q₀))
            (variableWordRatio S.ratios (kAryPrefix T m) *
              Metric.diam G) :=
        hclosure m (hx m)
      simpa only [anchor] using h
    have hyClosed :
        y ∈ Metric.closedBall anchor
          (variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G) := by
      have h :
          y ∈ Metric.closedBall
            (variableRatioWordMap S (kAryPrefix T m)
              (rationalEuclideanPoint g.q₀))
            (variableWordRatio S.ratios (kAryPrefix T m) *
              Metric.diam G) :=
        hclosure m (hy m)
      simpa only [anchor] using h
    have hxball :
        dist x anchor ≤
          variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G :=
      Metric.mem_closedBall.mp hxClosed
    have hyball :
        dist anchor y ≤
          variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G := by
      have h := Metric.mem_closedBall.mp hyClosed
      simpa only [dist_comm] using h
    calc
      dist x y ≤ dist x anchor + dist anchor y :=
        dist_triangle _ _ _
      _ ≤
          variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G +
          variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G :=
        add_le_add hxball hyball
      _ = 2 *
          (variableWordRatio S.ratios (kAryPrefix T m) *
            Metric.diam G) := by ring
      _ ≤ 2 * (S.ratios.maxRatio ^ m * Metric.diam G) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hratio Metric.diam_nonneg)
          (by norm_num)
  have hupper :
      Tendsto
        (fun m : ℕ =>
          2 * (S.ratios.maxRatio ^ m * Metric.diam G))
        atTop (𝓝 0) := by
    have h := S.ratios.maxRatio_pow_tendsto_zero.mul_const
      (2 * Metric.diam G)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hzero : Tendsto (fun _ : ℕ => dist x y) atTop (𝓝 0) :=
    squeeze_zero (fun m => dist_nonneg) hbound hupper
  have hconst :
      Tendsto (fun _ : ℕ => dist x y) atTop (𝓝 (dist x y)) :=
    tendsto_const_nhds
  exact dist_eq_zero.mp (tendsto_nhds_unique hconst hzero)

/-- Every address determines the unique point in the intersection of
the closures of its finite-prefix OSC cylinders.
Lutz–Mayordomo (2008), Theorem 4.6, symbolic coding. -/
theorem VariableRatioOSCGeometry.existsUnique_codingMap_in_closure
    {n k : ℕ} {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (hOSC : VariableRatioOSC S G)
    (T : ℕ → Fin k) :
    ∃! x : VariableRatioSpace n,
      ∀ m, x ∈
        closure (variableCylinder S G (kAryPrefix T m)) := by
  refine ⟨variableCodingMap S T,
    g.codingMap_mem_closure_cylinder hOSC T, ?_⟩
  intro x hx
  have hx' : ∀ m, x ∈ closure (variablePrefixCylinder S G T m) := by
    intro m
    simpa only [variablePrefixCylinder] using hx m
  have hy' : ∀ m,
      variableCodingMap S T ∈
        closure (variablePrefixCylinder S G T m) := by
    intro m
    simpa only [variablePrefixCylinder] using
      g.codingMap_mem_closure_cylinder hOSC T m
  exact g.nested_closure_unique hOSC T hx' hy'

end Kolmogorov.PointToSet

