/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangFurstenbergGraph
import EffectiveDimension.Projections.RadialLineCharts
import EffectiveDimension.Line.Intersection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Families of lines in the plane

Ren–Wang, *Furstenberg sets estimate in the plane* (arXiv:2308.08819v3), Section 1: the
dimension of a family `ℒ` of lines is its Hausdorff dimension in the space `A(2,1)` of affine lines.

A line is `{z | e₀ z₀ + e₁ z₁ = r}` with a unit normal `(e₀, e₁)`. The parameters `(e₀, e₁, r)`
form a double cover of `A(2,1)`, which is a local isometry up to bi-Lipschitz constants, so the
dimension of `ℒ` is the dimension of its parameter set `lineFamilyParameters ℒ` in `ℝ × ℝ × ℝ`.

Every nonvertical line is a graph `z₁ = -m z₀ + b`, and the parameters `(e₀, e₁, r)` are a smooth
function of `(m, b)`. Smooth maps do not raise Hausdorff dimension, so a family of lines of
dimension at least `t` has either graph parameters of dimension at least `t` or vertical lines
`z₀ = c` whose abscissas have dimension at least `t`. The vertical case is reduced to the graph case
by interchanging the coordinates.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- An affine line of the plane, with a unit normal `(e₀, e₁)` and offset `r`. -/
def IsPlaneLine (ℓ : Set PlanePoint) : Prop :=
  ∃ e₀ e₁ r : ℝ, e₀ ^ 2 + e₁ ^ 2 = 1 ∧ ℓ = {z : PlanePoint | e₀ * z 0 + e₁ * z 1 = r}

/-- The unit-normal parameters `(e₀, e₁, r)` of a family of lines: the double cover of `A(2,1)`
used to measure the Hausdorff dimension of the family. -/
def lineFamilyParameters (L : Set (Set PlanePoint)) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2.1 ^ 2 = 1 ∧
    {z : PlanePoint | q.1 * z 0 + q.2.1 * z 1 = q.2.2} ∈ L}

/-- The graph parameters `(m, b)` of the lines `z₁ = -m z₀ + b` of a family. -/
def graphLineParameters (L : Set (Set PlanePoint)) : Set PlanePoint :=
  {q | {z : PlanePoint | z 1 = -(q 0) * z 0 + q 1} ∈ L}

/-- The abscissas `c` of the vertical lines `z₀ = c` of a family. -/
def verticalLineParameters (L : Set (Set PlanePoint)) : Set ℝ :=
  {c | {z : PlanePoint | z 0 = c} ∈ L}

/-- The unit-normal parameters of the graph line with parameters `q = (m, b)`, with the sign
`σ = ±1` of the second normal coordinate. -/
private def graphChartMap (σ : ℝ) (q : PlanePoint) : ℝ × ℝ × ℝ :=
  (σ * q 0 / Real.sqrt (1 + q 0 ^ 2), σ / Real.sqrt (1 + q 0 ^ 2),
    σ * q 1 / Real.sqrt (1 + q 0 ^ 2))

/-- The unit-normal parameters of the vertical line `z₀ = c`. -/
private def verticalChartMap (σ c : ℝ) : ℝ × ℝ × ℝ := (σ, 0, σ * c)

private theorem contDiff_plane_coordinate (i : Fin 2) :
    ContDiff ℝ 1 (fun q : PlanePoint => q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem contDiff_graphChartMap (σ : ℝ) : ContDiff ℝ 1 (graphChartMap σ) := by
  have h0 := contDiff_plane_coordinate 0
  have h1 := contDiff_plane_coordinate 1
  have hs : ContDiff ℝ 1 (fun q : PlanePoint => Real.sqrt (1 + q 0 ^ 2)) :=
    (contDiff_const.add (h0.pow 2)).sqrt (fun q => (by positivity : (1 : ℝ) + q 0 ^ 2 ≠ 0))
  have hne : ∀ q : PlanePoint, Real.sqrt (1 + q 0 ^ 2) ≠ 0 := fun q => by positivity
  have hA : ContDiff ℝ 1 (fun q : PlanePoint => σ * q 0 / Real.sqrt (1 + q 0 ^ 2)) :=
    (contDiff_const.mul h0).div hs hne
  have hB : ContDiff ℝ 1 (fun q : PlanePoint => σ / Real.sqrt (1 + q 0 ^ 2)) :=
    contDiff_const.div hs hne
  have hC : ContDiff ℝ 1 (fun q : PlanePoint => σ * q 1 / Real.sqrt (1 + q 0 ^ 2)) :=
    (contDiff_const.mul h1).div hs hne
  exact hA.prodMk (hB.prodMk hC)

private theorem contDiff_verticalChartMap (σ : ℝ) : ContDiff ℝ 1 (verticalChartMap σ) := by
  have h : ContDiff ℝ 1 (fun c : ℝ => σ * c) := contDiff_const.mul contDiff_id
  exact contDiff_const.prodMk (contDiff_const.prodMk h)

private theorem dimH_graphChartMap_image_le (σ : ℝ) (P : Set PlanePoint) :
    dimH (graphChartMap σ '' P) ≤ dimH P :=
  DifferentiableOn.dimH_image_le
    (((contDiff_graphChartMap σ).differentiable one_ne_zero).differentiableOn (s := P))

private theorem dimH_verticalChartMap_image_le (σ : ℝ) (V : Set ℝ) :
    dimH (verticalChartMap σ '' V) ≤ dimH V :=
  DifferentiableOn.dimH_image_le
    (((contDiff_verticalChartMap σ).differentiable one_ne_zero).differentiableOn (s := V))

/-- The unit-normal parameters of a nonvertical line are the image of its graph parameters. -/
private theorem graphChartMap_eq {e₀ e₁ r : ℝ} (hn : e₀ ^ 2 + e₁ ^ 2 = 1) (h1 : e₁ ≠ 0)
    (σ : ℝ) (hσ : σ = e₁ / |e₁|) :
    graphChartMap σ (lineParameters (e₀ / e₁) (r / e₁)) = (e₀, e₁, r) := by
  have hpos : 0 < |e₁| := abs_pos.mpr h1
  have hne : |e₁| ≠ 0 := hpos.ne'
  have hsq : Real.sqrt (1 + (e₀ / e₁) ^ 2) = 1 / |e₁| := by
    have h1m : 1 + (e₀ / e₁) ^ 2 = (1 / |e₁|) ^ 2 := by
      simp only [div_pow, one_pow, sq_abs]
      field_simp
      linarith
    rw [h1m]
    exact Real.sqrt_sq (by positivity)
  subst hσ
  unfold graphChartMap
  rw [lineParameters_zero, lineParameters_one, hsq]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

private theorem lineFamilyParameters_subset (L : Set (Set PlanePoint)) :
    lineFamilyParameters L ⊆
      (graphChartMap (1 : ℝ) '' graphLineParameters L ∪
        graphChartMap (-1 : ℝ) '' graphLineParameters L) ∪
      (verticalChartMap (1 : ℝ) '' verticalLineParameters L ∪
        verticalChartMap (-1 : ℝ) '' verticalLineParameters L) := by
  intro q hq
  obtain ⟨e₀, e₁, r⟩ := q
  have hq' : e₀ ^ 2 + e₁ ^ 2 = 1 ∧ {z : PlanePoint | e₀ * z 0 + e₁ * z 1 = r} ∈ L := hq
  obtain ⟨hn, hL⟩ := hq'
  by_cases h1 : e₁ = 0
  · subst h1
    have hfac : (e₀ - 1) * (e₀ + 1) = 0 := by nlinarith [hn]
    refine Set.mem_union_right _ ?_
    rcases mul_eq_zero.mp hfac with h | h
    · have he : e₀ = 1 := by linarith
      subst he
      refine Set.mem_union_left _ ⟨r, ?_, ?_⟩
      · have hmem : {z : PlanePoint | z 0 = r} ∈ L := by
          convert hL using 1
          ext z
          simp
        exact hmem
      · simp [verticalChartMap]
    · have he : e₀ = -1 := by linarith
      subst he
      refine Set.mem_union_right _ ⟨-r, ?_, ?_⟩
      · have hmem : {z : PlanePoint | z 0 = -r} ∈ L := by
          convert hL using 1
          ext z
          simp only [Set.mem_ofPred_eq]
          constructor <;> intro h <;> linarith
        exact hmem
      · simp [verticalChartMap]
  · refine Set.mem_union_left _ ?_
    have hq0 : lineParameters (e₀ / e₁) (r / e₁) ∈ graphLineParameters L := by
      show {z : PlanePoint | z 1 = -(lineParameters (e₀ / e₁) (r / e₁) 0) * z 0 +
        lineParameters (e₀ / e₁) (r / e₁) 1} ∈ L
      have hset : {z : PlanePoint | z 1 = -(lineParameters (e₀ / e₁) (r / e₁) 0) * z 0 +
          lineParameters (e₀ / e₁) (r / e₁) 1} = {z : PlanePoint | e₀ * z 0 + e₁ * z 1 = r} := by
        ext z
        simp only [Set.mem_ofPred_eq, lineParameters_zero, lineParameters_one]
        constructor
        · intro h
          field_simp at h
          linarith
        · intro h
          field_simp
          linarith
      rw [hset]
      exact hL
    rcases lt_or_gt_of_ne h1 with hneg | hpos
    · refine Set.mem_union_right _ ⟨_, hq0, graphChartMap_eq hn h1 (-1) ?_⟩
      rw [abs_of_neg hneg, div_neg, div_self h1]
    · refine Set.mem_union_left _ ⟨_, hq0, graphChartMap_eq hn h1 1 ?_⟩
      rw [abs_of_pos hpos, div_self h1]

/-- A family of lines has dimension at most the larger of the dimensions of its graph parameters
and of its vertical abscissas. -/
theorem dimH_lineFamilyParameters_le (L : Set (Set PlanePoint)) :
    dimH (lineFamilyParameters L) ≤
      max (dimH (graphLineParameters L)) (dimH (verticalLineParameters L)) := by
  refine (dimH_mono (lineFamilyParameters_subset L)).trans ?_
  simp only [dimH_union]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact (dimH_graphChartMap_image_le _ _).trans (le_max_left _ _)
  · exact (dimH_graphChartMap_image_le _ _).trans (le_max_left _ _)
  · exact (dimH_verticalChartMap_image_le _ _).trans (le_max_right _ _)
  · exact (dimH_verticalChartMap_image_le _ _).trans (le_max_right _ _)

/-- A family of lines of dimension at least `t` has graph parameters of dimension at least `t`
or vertical abscissas of dimension at least `t`. -/
theorem graph_or_vertical_of_dimH_lineFamily {L : Set (Set PlanePoint)} {t : ℝ}
    (h : ENNReal.ofReal t ≤ dimH (lineFamilyParameters L)) :
    ENNReal.ofReal t ≤ dimH (graphLineParameters L) ∨
      ENNReal.ofReal t ≤ dimH (verticalLineParameters L) :=
  le_max_iff.mp (h.trans (dimH_lineFamilyParameters_le L))

/-- Ren–Wang, Theorem 1.1, for vertical lines `z₀ = c`: interchange the coordinates, which turns
them into the graph lines `z₁ = c`. -/
theorem renWang_vertical_dimH_lower {F : Set PlanePoint} {V : Set ℝ} {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hV : ENNReal.ofReal t ≤ dimH V)
    (hF : ∀ c ∈ V, ENNReal.ofReal s ≤ dimH (F ∩ {z : PlanePoint | z 0 = c})) :
    ENNReal.ofReal (s + phi t s) ≤ dimH F := by
  have hiso : Isometry (fun c : ℝ => lineParameters 0 c) := by
    refine Isometry.of_dist_eq fun c c' => ?_
    have h := lineParameters_dist_sq 0 c 0 c'
    have h2 : dist (lineParameters 0 c) (lineParameters 0 c') ^ 2 = dist c c' ^ 2 := by
      rw [h, Real.dist_eq, sq_abs]
      ring
    exact le_antisymm ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h2.le)
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h2.ge)
  have hsw : Isometry (radialChartPoint true) :=
    Isometry.of_dist_eq fun x y => radialChartPoint_dist true y x
  have hP : ENNReal.ofReal t ≤ dimH ((fun c : ℝ => lineParameters 0 c) '' V) := by
    rw [hiso.dimH_image]
    exact hV
  have hsec : ∀ q ∈ (fun c : ℝ => lineParameters 0 c) '' V, ENNReal.ofReal s ≤
      dimH (radialChartPoint true '' F ∩
        {z : PlanePoint | z 1 = -(q 0) * z 0 + q 1}) := by
    rintro _ ⟨c, hc, rfl⟩
    have hsub : radialChartPoint true '' (F ∩ {z : PlanePoint | z 0 = c}) ⊆
        radialChartPoint true '' F ∩ {z : PlanePoint |
          z 1 = -(lineParameters 0 c 0) * z 0 + lineParameters 0 c 1} := by
      rintro _ ⟨w, ⟨hwF, hw0⟩, rfl⟩
      refine ⟨⟨w, hwF, rfl⟩, ?_⟩
      have hw : w 0 = c := hw0
      simp [radialChartPoint, hw]
    calc ENNReal.ofReal s ≤ dimH (F ∩ {z : PlanePoint | z 0 = c}) := hF c hc
      _ = dimH (radialChartPoint true '' (F ∩ {z : PlanePoint | z 0 = c})) :=
        (hsw.dimH_image _).symm
      _ ≤ _ := dimH_mono hsub
  have h := renWang_graph_dimH_lower hs ht hP hsec
  rwa [hsw.dimH_image] at h

end

end Kolmogorov.PointToSet
