/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRadialMeasure

namespace Kolmogorov.PointToSet

open Set MeasureTheory Filter
open scoped ENNReal NNReal

/-- Restrictions to disjoint closed balls preserve all almost-everywhere
properties of the specified Frostman measure (Fiedler–Stull,
arXiv:2309.11701, Lemma 39). -/
theorem FrostmanMeasureWitness.exists_disjoint_restrictions
    {K : Set PlanePoint} {t : ℝ≥0} (m : FrostmanMeasureWitness K t) (hK : IsCompact K) :
    ∃ m₀ m₁ : FrostmanMeasureWitness K t,
      IsCompact m₀.measure.support ∧ IsCompact m₁.measure.support ∧
      m₀.measure ≪ m.measure ∧ m₁.measure ≪ m.measure ∧
      Disjoint m₀.measure.support m₁.measure.support := by
  let μ := m.measure
  have hμ : μ ≠ 0 := m.nonzero
  obtain ⟨x, hx⟩ := Measure.nonempty_support hμ
  have hxy : ∃ y ∈ μ.support, x ≠ y := by
    by_contra! hn
    have hs : μ.support ⊆ {x} := by
      intro y hy
      exact Set.mem_singleton_iff.mpr (hn y hy).symm
    have hm : μ μ.support = 0 :=
      le_antisymm ((measure_mono hs).trans_eq (m.growth.measure_singleton_eq_zero x)) bot_le
    have ht : μ Set.univ = 0 := by
      rw [← Set.union_compl_self μ.support,
        measure_union disjoint_compl_right Measure.isClosed_support.measurableSet.compl,
        hm, Measure.measure_compl_support, add_zero]
    exact hμ (Measure.measure_univ_eq_zero.mp ht)
  obtain ⟨y, hy, hne⟩ := hxy
  let r := dist x y / 3
  have hr : 0 < r := div_pos (dist_pos.mpr hne) (by norm_num)
  have hsK : μ.support ⊆ K := Measure.support_subset_of_isClosed hK.isClosed
    (by exact mem_ae_iff.mpr m.supported)
  let cut (c : PlanePoint) : Measure PlanePoint := μ.restrict (Metric.closedBall c r)
  let _ : IsFiniteMeasure μ := m.finite
  have hcut (c : PlanePoint) (hc : c ∈ μ.support) : cut c ≠ 0 := by
    have hball := (Measure.mem_support_iff_forall (μ := μ) c).mp hc _ (Metric.ball_mem_nhds _ hr)
    have hh : 0 < μ (Metric.closedBall c r) := hball.trans_le (measure_mono Metric.ball_subset_closedBall)
    intro hz
    exact (ne_of_gt hh) ((Measure.restrict_eq_zero.mp hz))
  have hsrc (c : PlanePoint) : (cut c).support ⊆ Metric.closedBall c r ∩ K := by
    intro z hz
    have hh := Measure.support_restrict_subset hz
    exact ⟨by simpa only [Metric.isClosed_closedBall.closure_eq] using hh.1, hsK hh.2⟩
  let M (c : PlanePoint) (hc : c ∈ μ.support) : FrostmanMeasureWitness K t :=
    { measure := cut c
      finite := inferInstance
      nonzero := hcut c hc
      supported := le_antisymm
        ((Measure.restrict_le_self (s := Metric.closedBall c r)) Kᶜ |>.trans_eq m.supported) bot_le
      constant := m.constant
      growth :=
        { exponent_pos := m.growth.exponent_pos
          constant_pos := m.growth.constant_pos
          bound := fun z ρ hρ =>
            ((Measure.restrict_le_self (s := Metric.closedBall c r)) (Metric.ball z ρ)).trans
              (m.growth.bound z ρ hρ) } }
  have hcpt (c : PlanePoint) : IsCompact (cut c).support :=
    hK.of_isClosed_subset Measure.isClosed_support (fun _ hz => (hsrc c hz).2)
  refine ⟨M x hx, M y hy, hcpt x, hcpt y, Measure.restrict_le_self.absolutelyContinuous,
    Measure.restrict_le_self.absolutelyContinuous, Set.disjoint_left.mpr ?_⟩
  intro z hz₀ hz₁
  have hz₀' := Metric.mem_closedBall.mp (hsrc x hz₀).1
  have hz₁' := Metric.mem_closedBall.mp (hsrc y hz₁).1
  have ht := dist_triangle x z y
  rw [dist_comm x z] at ht
  have hp := dist_pos.mpr hne
  dsimp only [r] at hz₀' hz₁'
  linarith only [hz₀', hz₁', ht, hp]

/-- A compact Frostman source supports two finite nonzero restrictions
whose supports are disjoint. This removes Orponen's exclusion of the
support without adding that support to the exceptional pin set. -/
theorem pinnedFrostman_disjoint_supports
    {K : Set PlanePoint} {t : ℝ≥0} (hK : IsCompact K)
    (h : FrostmanMeasureExists K t) :
    ∃ m₀ m₁ : FrostmanMeasureWitness K t,
      IsCompact m₀.measure.support ∧ IsCompact m₁.measure.support ∧
      Disjoint m₀.measure.support m₁.measure.support := by
  obtain ⟨m⟩ := h
  obtain ⟨m₀, m₁, hc₀, hc₁, _, _, hd⟩ := m.exists_disjoint_restrictions hK
  exact ⟨m₀, m₁, hc₀, hc₁, hd⟩

end Kolmogorov.PointToSet
