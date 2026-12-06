/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffCovers
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Hausdorff dimension sublevels of compact scalar projections

Csörnyei–Stull, *Improved bounds for radial projections in the plane*
(arXiv:2508.18228), Theorem 1.4. For a compact target, the exceptional
directions form a Borel set. Finite open cover containment persists under
small changes of direction, and rational exponents detect strict sublevels.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem finiteIdealRealCover_of_dimH_lt (F : Set ℝ) (hF : IsCompact F) (s : ℝ)
    (hs : dimH F < ENNReal.ofReal s) (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Finset (ℕ × ℕ), IsIdealDyadicCover realPresentation F M (↑C : Set (ℕ × ℕ)) ∧
      idealDyadicCoverCost s (↑C : Set (ℕ × ℕ)) < ENNReal.ofReal ε := by
  classical
  obtain ⟨E, hE, hcost⟩ := hausdorffDyadicIdealCover realPresentation F s hs M ε hε
  let U (a : E) := Metric.ball (realPresentation.ι a.val.1) (dyadicRadius a.val.2)
  have hsub : F ⊆ ⋃ a : E, U a := by
    intro x hx
    obtain ⟨a, ha, hball⟩ := Set.mem_iUnion₂.mp (hE.2 hx)
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hball⟩
  obtain ⟨T, hT⟩ := hF.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hsub
  let C := T.image Subtype.val
  have hCE : (↑C : Set (ℕ × ℕ)) ⊆ E := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact b.property
  refine ⟨C, ⟨fun a ha => hE.1 a (hCE ha), ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨a, ha, hball⟩ := Set.mem_iUnion₂.mp (hT hx)
    exact Set.mem_iUnion₂.mpr ⟨a.val, Finset.mem_image_of_mem _ ha, hball⟩
  · let incl (a : (↑C : Set (ℕ × ℕ))) : E := ⟨a.val, hCE a.property⟩
    have hinj : Function.Injective incl := fun _ _ h =>
      Subtype.ext (congrArg (fun a : E => a.val) h)
    refine lt_of_le_of_lt ?_ hcost
    unfold idealDyadicCoverCost
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun a : E => (2 : ℝ≥0∞) ^ (-s * (a.val.2 : ℝ)))

private theorem isOpen_setOf_compact_image_subset
    {A B X : Type*} [MetricSpace A] [MetricSpace B] [TopologicalSpace X]
    {K : Set B} (hK : IsCompact K) {f : A × B → X} (hf : Continuous f)
    {U : Set X} (hU : IsOpen U) : IsOpen {a | (fun z => f (a, z)) '' K ⊆ U} := by
  classical
  rw [Metric.isOpen_iff]
  intro a ha
  change (fun z => f (a, z)) '' K ⊆ U at ha
  have hlocal : ∀ z : K, ∃ r > 0, Metric.ball (a, z.val) r ⊆ f ⁻¹' U := by
    intro z
    exact Metric.isOpen_iff.mp (hU.preimage hf) (a, z.val)
      (ha (Set.mem_image_of_mem _ z.property))
  choose r hr hball using hlocal
  have hcover : K ⊆ ⋃ z : K, Metric.ball z.val (r z) := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩)⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover
    (fun z : K => Metric.ball z.val (r z)) (fun _ => Metric.isOpen_ball) hcover
  let V : Set A := ⋂ z : (↑T : Set K), Metric.ball a (r z.val)
  have hV : IsOpen V := isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have haV : a ∈ V := Set.mem_iInter.mpr fun z => Metric.mem_ball_self (hr z.val)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV a haV
  refine ⟨δ, hδ, ?_⟩
  intro a' ha' x hx
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hwT, hwz⟩ := Set.mem_iUnion₂.mp (hT hz)
  have ha'V : a' ∈ V := hδV ha'
  have ha'w := Set.mem_iInter.mp ha'V (⟨w, hwT⟩ : (↑T : Set K))
  apply hball w
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨Metric.mem_ball.mp ha'w, Metric.mem_ball.mp hwz⟩

private noncomputable def compactProjectionCover (K : Set Plane) (s : ℝ) (M : ℕ)
    (ε : ℚ) : Set Plane :=
  ⋃ C : {C : Finset (ℕ × ℕ) //
      (∀ a ∈ C, M ≤ a.2) ∧
        idealDyadicCoverCost s (↑C : Set (ℕ × ℕ)) < ENNReal.ofReal (ε : ℝ)},
    {e | (fun z => inner ℝ e z) '' K ⊆
      ⋃ a ∈ (↑C.val : Set (ℕ × ℕ)),
        Metric.ball (realPresentation.ι a.1) (dyadicRadius a.2)}

private theorem isOpen_compactProjectionCover {K : Set Plane} (hK : IsCompact K)
    (s : ℝ) (M : ℕ) (ε : ℚ) : IsOpen (compactProjectionCover K s M ε) := by
  unfold compactProjectionCover
  refine isOpen_iUnion fun C => ?_
  let U : Set ℝ := ⋃ a ∈ (↑C.val : Set (ℕ × ℕ)),
    Metric.ball (realPresentation.ι a.1) (dyadicRadius a.2)
  have hU : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hf : Continuous (fun p : Plane × Plane => inner ℝ p.1 p.2) :=
    continuous_fst.inner continuous_snd
  exact isOpen_setOf_compact_image_subset (A := Plane) (B := Plane) (X := ℝ)
    (f := fun p : Plane × Plane => inner ℝ p.1 p.2) hK hf hU

/-- For a compact target, the strict Hausdorff dimension sublevel of the
scalar projection is Borel. Csörnyei–Stull, Theorem 1.4. -/
theorem measurableSet_compact_projection_dimH_lt {K : Set Plane}
    (hK : IsCompact K) (u : ℝ≥0∞) :
    MeasurableSet {e : Plane | dimH ((fun z : Plane => inner ℝ e z) '' K) < u} := by
  let Q := {q : ℚ // 0 ≤ q ∧ ENNReal.ofReal (q : ℝ) < u}
  let R := {ε : ℚ // 0 < ε}
  let S : Set Plane := ⋃ q : Q, ⋂ M : ℕ, ⋂ ε : R,
    compactProjectionCover K (q.val : ℝ) M ε.val
  have hS : MeasurableSet S := MeasurableSet.iUnion fun q : Q =>
    MeasurableSet.iInter fun M : ℕ => MeasurableSet.iInter fun ε : R =>
      (isOpen_compactProjectionCover hK (q.val : ℝ) M ε.val).measurableSet
  suffices {e : Plane | dimH ((fun z : Plane => inner ℝ e z) '' K) < u} = S by
    rwa [this]
  ext e
  simp only [Set.mem_ofPred_eq, S, Set.mem_iUnion, Set.mem_iInter]
  let F := (fun z : Plane => inner ℝ e z) '' K
  change dimH F < u ↔ _
  constructor
  · intro he
    obtain ⟨q, hq0, hq, hqu⟩ := ENNReal.lt_iff_exists_rat_btwn.mp he
    have hF : IsCompact F := hK.image (continuous_const.inner continuous_id)
    refine ⟨⟨q, hq0, hqu⟩, fun M ε => ?_⟩
    obtain ⟨C, hcover, hcost⟩ := finiteIdealRealCover_of_dimH_lt F hF (q : ℝ)
      hq M (ε.val : ℝ) (by exact_mod_cast ε.property)
    rw [compactProjectionCover]
    exact Set.mem_iUnion.mpr ⟨⟨C, hcover.1, hcost⟩, hcover.2⟩
  · rintro ⟨q, hq⟩
    have hq0 : 0 ≤ (q.val : ℝ) := by exact_mod_cast q.property.1
    refine (hausdorffDyadicIdealCover_converse realPresentation F
      (q.val : ℝ) hq0 ?_).trans_lt q.property.2
    intro M ε hε
    obtain ⟨ε', hε'₀, hε'⟩ := exists_rat_btwn hε
    have hpos : 0 < ε' := by exact_mod_cast hε'₀
    have h := hq M ⟨ε', hpos⟩
    rw [compactProjectionCover] at h
    obtain ⟨C, hC⟩ := Set.mem_iUnion.mp h
    exact ⟨(↑C.val : Set (ℕ × ℕ)), ⟨C.property.1, hC⟩,
      C.property.2.trans_le (ENNReal.ofReal_le_ofReal hε'.le)⟩

end Kolmogorov.PointToSet
