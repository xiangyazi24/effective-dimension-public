/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanFrostmanLimit
import EffectiveDimension.Line.Basic

/-!
# A probability measure on the limit set of a weighted nested tree

A finite-level weighted tree in the plane: level `d` is a finite set of nodes, each node has a
parent in level `d - 1`, a centre, a radius, and a weight; the weights of the children of a node
add up to the weight of the node, the closed balls of the children lie in the closed ball of the
parent, and the weights of level zero add up to one. Then there is a probability measure `μ`
supported on the intersection of the level unions, and for every open set `G` and every level `d`
its mass is at most the total weight of the level-`d` nodes whose ball meets `G`. The measure is
a weak limit of the finite atomic measures `∑ wt v δ_(cen v)` of the levels.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical

noncomputable section

/-- The data of a weighted tree in the plane. -/
structure WeightedTree (α : Type*) where
  /-- The nodes of each level. -/
  V : ℕ → Finset α
  /-- The parent of a node. -/
  par : α → α
  /-- The centre of a node. -/
  cen : α → PlanePoint
  /-- The radius of a node. -/
  rad : α → ℝ
  /-- The weight of a node. -/
  wt : α → ℝ≥0∞

namespace WeightedTree

variable {α : Type*} (T : WeightedTree α)

/-- The closed ball of a node. -/
def ball (v : α) : Set PlanePoint := closedBall (T.cen v) (T.rad v)

/-- The union of the balls of the nodes of level `d`. -/
def level (d : ℕ) : Set PlanePoint := ⋃ v ∈ T.V d, T.ball v

/-- The intersection of the level unions. -/
def limitSet : Set PlanePoint := ⋂ d, T.level d

/-- A weighted tree: parents lie one level up, weights are conserved, the radii are
nonnegative, balls are nested, and level zero has weight one. -/
structure Valid : Prop where
  /-- The weights of level zero add up to one. -/
  mass_zero : ∑ v ∈ T.V 0, T.wt v = 1
  /-- Parents of nodes of level `d + 1` lie in level `d`. -/
  par_mem : ∀ d, ∀ v ∈ T.V (d + 1), T.par v ∈ T.V d
  /-- The weights of the children of a node add up to the weight of the node. -/
  flow : ∀ d, ∀ u ∈ T.V d, ∑ v ∈ (T.V (d + 1)).filter (fun v => T.par v = u), T.wt v = T.wt u
  /-- Radii are nonnegative. -/
  rad_nonneg : ∀ d, ∀ v ∈ T.V d, 0 ≤ T.rad v
  /-- The ball of a child lies in the ball of its parent. -/
  nested : ∀ d, ∀ v ∈ T.V (d + 1), T.ball v ⊆ T.ball (T.par v)

variable {T}

theorem Valid.iter_mem (h : T.Valid) (k : ℕ) : ∀ d, ∀ v ∈ T.V (d + k), T.par^[k] v ∈ T.V d := by
  induction k with
  | zero => intro d v hv; simpa using hv
  | succ k ih =>
    intro d v hv
    rw [Function.iterate_succ_apply]
    exact ih d _ (h.par_mem (d + k) v hv)

theorem Valid.ball_subset (h : T.Valid) (k : ℕ) :
    ∀ d, ∀ v ∈ T.V (d + k), T.ball v ⊆ T.ball (T.par^[k] v) := by
  induction k with
  | zero => intro d v hv; simp
  | succ k ih =>
    intro d v hv
    rw [Function.iterate_succ_apply]
    exact (h.nested (d + k) v hv).trans (ih d _ (h.par_mem (d + k) v hv))

theorem Valid.mem_ball_self (h : T.Valid) {d : ℕ} {v : α} (hv : v ∈ T.V d) :
    T.cen v ∈ T.ball v :=
  mem_closedBall_self (h.rad_nonneg d v hv)

/-- The weight of the descendants of a node at a later level is the weight of the node. -/
theorem Valid.sum_fiber (h : T.Valid) (k : ℕ) : ∀ d, ∀ u ∈ T.V d,
    ∑ v ∈ (T.V (d + k)).filter (fun v => T.par^[k] v = u), T.wt v = T.wt u := by
  induction k with
  | zero =>
    intro d u hu
    have : (T.V (d + 0)).filter (fun v => T.par^[0] v = u) = {u} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Function.iterate_zero, id_eq, Nat.add_zero]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hu, rfl⟩
    rw [this, Finset.sum_singleton]
  | succ k ih =>
    intro d u hu
    have hmaps : ∀ v ∈ (T.V (d + (k + 1))).filter (fun v => T.par^[k + 1] v = u),
        T.par v ∈ (T.V (d + k)).filter (fun w => T.par^[k] w = u) := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨h.par_mem (d + k) v hv.1, ?_⟩
      rw [Function.iterate_succ_apply] at hv
      exact hv.2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [← ih d u hu]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_filter] at hw
    have : ((T.V (d + (k + 1))).filter (fun v => T.par^[k + 1] v = u)).filter
        (fun v => T.par v = w) = (T.V (d + k + 1)).filter (fun v => T.par v = w) := by
      ext v
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [Function.iterate_succ_apply]
      constructor
      · exact fun h' => ⟨h'.1.1, h'.2⟩
      · rintro ⟨hv, rfl⟩
        exact ⟨⟨hv, hw.2⟩, rfl⟩
    rw [this]
    exact h.flow (d + k) w hw.1

/-- Every level has total weight one. -/
theorem Valid.sum_level (h : T.Valid) : ∀ d, ∑ v ∈ T.V d, T.wt v = 1 := by
  intro d
  induction d with
  | zero => exact h.mass_zero
  | succ d ih =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := T.par) (t := T.V d) (h.par_mem d)]
    rw [← ih]
    exact Finset.sum_congr rfl fun u hu => h.flow d u hu

/-- The finite atomic measure of level `d`: the weight of each node placed at its centre. -/
def atoms (T : WeightedTree α) (d : ℕ) : Measure PlanePoint :=
  ∑ v ∈ T.V d, T.wt v • Measure.dirac (T.cen v)

theorem atoms_apply (T : WeightedTree α) (d : ℕ) (S : Set PlanePoint) :
    T.atoms d S = ∑ v ∈ T.V d, T.wt v * S.indicator 1 (T.cen v) := by
  simp [atoms, Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply]

theorem Valid.atoms_univ (h : T.Valid) (d : ℕ) : T.atoms d univ = 1 := by
  rw [atoms_apply]
  simpa using h.sum_level d

theorem Valid.atoms_open_le (h : T.Valid) {d N : ℕ} (hd : d ≤ N) (G : Set PlanePoint) :
    T.atoms N G ≤ ∑ u ∈ (T.V d).filter (fun u => (T.ball u ∩ G).Nonempty), T.wt u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [atoms_apply, ← Finset.sum_fiberwise_of_maps_to (h.iter_mem k d), Finset.sum_filter]
  refine Finset.sum_le_sum fun u hu => ?_
  split_ifs with hne
  · calc ∑ v ∈ (T.V (d + k)).filter (fun v => T.par^[k] v = u), T.wt v * G.indicator 1 (T.cen v)
        ≤ ∑ v ∈ (T.V (d + k)).filter (fun v => T.par^[k] v = u), T.wt v :=
          Finset.sum_le_sum fun v _ => by
            by_cases hv : T.cen v ∈ G <;> simp [hv]
      _ = T.wt u := h.sum_fiber k d u hu
  · refine le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
    rw [Finset.mem_filter] at hv
    have hnot : T.cen v ∉ G := by
      intro hG
      apply hne
      refine ⟨T.cen v, ?_, hG⟩
      have := h.ball_subset k d v hv.1 (h.mem_ball_self hv.1)
      rwa [hv.2] at this
    simp [hnot]

theorem Valid.atoms_level (h : T.Valid) {d N : ℕ} (hd : d ≤ N) : T.atoms N (T.level d) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [atoms_apply]
  have : ∀ v ∈ T.V (d + k), (T.level d).indicator (1 : PlanePoint → ℝ≥0∞) (T.cen v) = 1 := by
    intro v hv
    have hmem : T.cen v ∈ T.level d := by
      refine mem_iUnion₂.mpr ⟨T.par^[k] v, h.iter_mem k d v hv, ?_⟩
      exact h.ball_subset k d v hv (h.mem_ball_self hv)
    simp [hmem]
  rw [Finset.sum_congr rfl fun v hv => by rw [this v hv, mul_one]]
  exact h.sum_level (d + k)

theorem isClosed_level (T : WeightedTree α) (d : ℕ) : IsClosed (T.level d) :=
  isClosed_biUnion_finset fun _ _ => isClosed_closedBall

theorem isCompact_level (T : WeightedTree α) (d : ℕ) : IsCompact (T.level d) :=
  (T.V d).finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

/-- A weighted nested tree carries a probability measure supported on each level union and
bounded on open sets by the weights of the nodes whose balls meet them. -/
theorem Valid.exists_measure (h : T.Valid) :
    ∃ μ : Measure PlanePoint, IsProbabilityMeasure μ ∧ (∀ d, μ (T.level d)ᶜ = 0) ∧
      ∀ d, ∀ G : Set PlanePoint, IsOpen G →
        μ G ≤ ∑ u ∈ (T.V d).filter (fun u => (T.ball u ∩ G).Nonempty), T.wt u := by
  have hprob : ∀ d, IsProbabilityMeasure (T.atoms d) := fun d => ⟨h.atoms_univ d⟩
  let μP : ℕ → ProbabilityMeasure PlanePoint := fun d => ⟨T.atoms d, hprob d⟩
  have hK := T.isCompact_level 0
  have hμ : ∀ n, T.atoms n (T.level 0)ᶜ = 0 := fun n =>
    (prob_compl_eq_zero_iff (T.isClosed_level 0).measurableSet).mpr (h.atoms_level (Nat.zero_le n))
  have hc := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ : ℕ => T.level 0) (u := fun _ : ℕ => (0 : ℝ≥0)) tendsto_const_nhds
    (fun _ => hK) (Or.inr monotone_const)
  have hmem : ∀ n : ℕ, μP n ∈ {ν : ProbabilityMeasure PlanePoint |
      ∀ _ : ℕ, ν (T.level 0)ᶜ ≤ (0 : ℝ≥0)} := by
    intro n k
    simp [μP, hμ n]
  obtain ⟨ν, -, hνlim⟩ := hc.exists_mapClusterPt_of_frequently (l := atTop)
    (Frequently.of_forall hmem)
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hνlim
  refine ⟨(ν : Measure PlanePoint), inferInstance, fun d => ?_, fun d G hG => ?_⟩
  · have hcl := T.isClosed_level d
    have hlim' := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hcl
    have hev : ∀ᶠ n in (U : Filter ℕ), (μP n : Measure PlanePoint) (T.level d) = 1 :=
      ((eventually_ge_atTop d).mono fun N hN => h.atoms_level hN).filter_mono hU
    have hlimsup : (U : Filter ℕ).limsup (fun n => (μP n : Measure PlanePoint) (T.level d)) = 1 := by
      rw [Filter.limsup_congr hev]
      exact Filter.limsup_const 1
    rw [hlimsup] at hlim'
    exact (prob_compl_eq_zero_iff hcl.measurableSet).mpr (le_antisymm prob_le_one hlim')
  · have hbound : ∀ᶠ n in atTop, (μP n : Measure PlanePoint) G ≤
        ∑ u ∈ (T.V d).filter (fun u => (T.ball u ∩ G).Nonempty), T.wt u :=
      (eventually_ge_atTop d).mono fun N hN => h.atoms_open_le hN G
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG).trans
      (Filter.liminf_le_of_frequently_le' (hbound.filter_mono hU).frequently)

end WeightedTree

end

end Kolmogorov.PointToSet
