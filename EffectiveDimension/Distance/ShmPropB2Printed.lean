/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmPlateGeometry
import EffectiveDimension.Distance.ShmPlateSelection
import EffectiveDimension.Distance.ShmPlateCompact
import EffectiveDimension.Distance.ShmPlateScales

/-! # Shmerkin, Proposition B.2 in arbitrary dimension -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

private abbrev PlateIndex (d k : ℕ) :=
  ShmPoint d × {U : Submodule ℝ (ShmPoint d) // Module.finrank ℝ U = k}

private def plateAt {d k : ℕ} (r : ℝ) (i : PlateIndex d k) :=
  shmPlate i.1 i.2.1 r

private theorem plateAt_mono {d k : ℕ} (i : PlateIndex d k) {r s : ℝ} (hrs : r ≤ s) :
    plateAt r i ⊆ plateAt s i := by
  rintro z ⟨⟨u, hu, hz⟩, hzB⟩
  exact ⟨⟨u, hu, hz.trans_le hrs⟩, hzB⟩

/-- The literal compact-support conclusion of Shmerkin, Proposition B.2. -/
def ShmB2Conclusion {d : ℕ} (k : ℕ) (μ ν : Measure (ShmPoint d))
    (κ α η δ : ℝ) : Prop :=
  ∃ (E : Set (ShmPoint d)) (P : ShmPoint d → Set (ShmPoint d)),
    E ⊆ μ.support ∧ IsCompact E ∧ μ Eᶜ ≤ ENNReal.ofReal (δ ^ (κ * α / 2)) ∧
    IsCompact {z : ShmPoint d × ShmPoint d | z.1 ∈ E ∧ z.2 ∈ ν.support \ P z.1} ∧
    (∀ x ∈ E, P x = ∅ ∨ ∃ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)), Module.finrank ℝ U = k ∧
      x ∈ shmPlate p U (δ ^ (η / 2)) ∧ P x = shmPlate p U (δ ^ (η / 2))) ∧
    ∀ x ∈ E, ∀ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)), Module.finrank ℝ U = k → x ∈ shmPlate p U δ →
      (shmPlate p U δ ∩ (ν.support \ P x)).Nonempty →
      ν (shmPlate p U δ) ≤ ENNReal.ofReal (δ ^ η)

private theorem support_subset_ball {d : ℕ} {m : Measure (ShmPoint d)}
    (hm : m (closedBall 0 1)ᶜ = 0) : m.support ⊆ closedBall 0 1 :=
  Measure.support_subset_of_isClosed isClosed_closedBall (mem_ae_iff.mpr hm)

private theorem compact_support_ball {d : ℕ} {m : Measure (ShmPoint d)}
    (hm : m (closedBall 0 1)ᶜ = 0) : IsCompact m.support :=
  (isCompact_closedBall 0 1).of_isClosed_subset Measure.isClosed_support (support_subset_ball hm)

open Classical in
private theorem measure_bad_pairs {d k : ℕ} {μ : Measure (ShmPoint d)}
    (F : Finset (PlateIndex d k)) (r a K b : ℝ) (ha : 0 < a) (hK : 0 ≤ K)
    (hF : (F.card : ℝ) * a ≤ 2)
    (hpair : ∀ i ∈ F, ∀ j ∈ F, ¬ shmGapLE i.2.1 j.2.1 a →
      μ (plateAt r i ∩ plateAt r j) ≤ ENNReal.ofReal K)
    (hbound : (2 / a) ^ 2 * K ≤ b) :
    μ (⋃ i ∈ F, ⋃ j ∈ F.filter (fun j => ¬ shmGapLE i.2.1 j.2.1 a),
      plateAt r i ∩ plateAt r j) ≤ ENNReal.ofReal b := by
  classical
  have hcard : (F.card : ℝ) ≤ 2 / a := (le_div_iff₀ ha).2 hF
  calc
    _ ≤ ∑ i ∈ F, μ (⋃ j ∈ F.filter (fun j => ¬ shmGapLE i.2.1 j.2.1 a),
        plateAt r i ∩ plateAt r j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ F, ∑ j ∈ F.filter (fun j => ¬ shmGapLE i.2.1 j.2.1 a),
        μ (plateAt r i ∩ plateAt r j) :=
      Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ F, ∑ _j ∈ F, ENNReal.ofReal K := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact (Finset.sum_le_sum fun j hj =>
        hpair i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    _ = ENNReal.ofReal ((F.card : ℝ) * ((F.card : ℝ) * K)) := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 / a) ^ 2 * K) := by
      apply ENNReal.ofReal_le_ofReal
      have hc0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
      have : (F.card : ℝ) * F.card ≤ (2 / a) * (2 / a) :=
        mul_le_mul hcard hcard hc0 (by positivity)
      nlinarith
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

private theorem shmB2_all_light {d k : ℕ} {μ ν : Measure (ShmPoint d)}
    (hμB : μ (closedBall 0 1)ᶜ = 0) (hνB : ν (closedBall 0 1)ᶜ = 0)
    {κ α η δ : ℝ}
    (hlight : ∀ i : PlateIndex d k, ν (plateAt δ i) ≤ ENNReal.ofReal (δ ^ η)) :
    ShmB2Conclusion k μ ν κ α η δ := by
  refine ⟨μ.support, fun _ => ∅, Subset.rfl, compact_support_ball hμB, ?_, ?_, ?_, ?_⟩
  · rw [Measure.measure_compl_support]; exact bot_le
  · change IsCompact (μ.support ×ˢ (ν.support \ (∅ : Set (ShmPoint d))))
    rw [sdiff_empty]
    exact (compact_support_ball hμB).prod (compact_support_ball hνB)
  · exact fun _ _ => Or.inl rfl
  · intro x hx p U hU _ _
    exact hlight (p, ⟨U, hU⟩)

open Classical in
private theorem shmB2_of_cover {d k : ℕ} {μ ν : Measure (ShmPoint d)}
    [IsProbabilityMeasure μ] {κ α η δ r : ℝ}
    (hνB : ν (closedBall 0 1)ᶜ = 0) (hδ : 0 < δ)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hwidth : 3 * r + 4 * δ ^ η ≤ δ ^ (η / 2))
    (F : Finset (PlateIndex d k))
    (hcover : ∀ i : PlateIndex d k, ENNReal.ofReal (δ ^ η) < ν (plateAt δ i) →
      ∃ j ∈ F, plateAt δ i ⊆ plateAt r j)
    (hbad : μ (⋃ i ∈ F, ⋃ j ∈ F.filter (fun j => ¬ shmGapLE i.2.1 j.2.1 (δ ^ η)),
      plateAt r i ∩ plateAt r j) ≤ ENNReal.ofReal (δ ^ (κ * α / 2) / 2)) :
    ShmB2Conclusion k μ ν κ α η δ := by
  classical
  let B : Set (ShmPoint d) := ⋃ i ∈ F, ⋃ j ∈ F.filter (fun j =>
    ¬ shmGapLE i.2.1 j.2.1 (δ ^ η)), plateAt r i ∩ plateAt r j
  let G := μ.support \ B
  have hT : ∀ i : PlateIndex d k, MeasurableSet (plateAt r i) :=
    fun i => measurableSet_shmPlate i.1 i.2.1 r
  have hBm : MeasurableSet B := Finset.measurableSet_biUnion _ fun i _ =>
    Finset.measurableSet_biUnion _ fun j _ => (hT i).inter (hT j)
  have hG : MeasurableSet G := Measure.isClosed_support.measurableSet.diff hBm
  have hGmass : μ Gᶜ ≤ ENNReal.ofReal (δ ^ (κ * α / 2) / 2) := by
    have hs : Gᶜ ⊆ μ.supportᶜ ∪ B := by
      intro x hx
      by_cases hxS : x ∈ μ.support
      · right; by_contra hxB; exact hx ⟨hxS,hxB⟩
      · exact Or.inl hxS
    exact (measure_mono hs).trans ((measure_union_le _ _).trans (by
      rw [Measure.measure_compl_support, zero_add]; exact hbad))
  obtain ⟨E, hEc, hEG, hEm, hEp⟩ := shm_compact_partition μ hG
    (plateAt r) hT F (ε := δ ^ (κ * α / 2) / 2) (by positivity)
  let J : ShmPoint d → Finset (PlateIndex d k) := fun x => F.filter (fun j => x ∈ plateAt r j)
  have hJ : ∀ x, J x ⊆ F ∧ ∀ i ∈ F, x ∈ plateAt r i ↔ i ∈ J x := by
    intro x
    refine ⟨Finset.filter_subset _ _, fun i hi => ?_⟩
    simp [J, hi]
  let Q : Finset (PlateIndex d k) → Set (ShmPoint d) := fun j =>
    if hj : j.Nonempty then
      shmPlaneTube (Classical.choose hj).1 (Classical.choose hj).2.1 (δ ^ (η / 2))
    else ∅
  have hQ : ∀ j, IsOpen (Q j) := by
    intro j
    unfold Q
    split_ifs
    · exact isOpen_shmPlaneTube _ _ _
    · exact isOpen_empty
  let P : ShmPoint d → Set (ShmPoint d) := fun x => Q (J x) ∩ closedBall 0 1
  have hEs : E ⊆ μ.support := hEG.trans sdiff_subset
  refine ⟨E, P, hEs, hEc, ?_, ?_, ?_, ?_⟩
  · calc
      μ Eᶜ ≤ μ Gᶜ + ENNReal.ofReal (δ ^ (κ * α / 2) / 2) := hEm
      _ ≤ ENNReal.ofReal (δ ^ (κ * α / 2) / 2) +
          ENNReal.ofReal (δ ^ (κ * α / 2) / 2) := add_le_add hGmass le_rfl
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · have heq : {z : ShmPoint d × ShmPoint d | z.1 ∈ E ∧ z.2 ∈ ν.support \ P z.1} =
        {z : ShmPoint d × ShmPoint d | z.1 ∈ E ∧ z.2 ∈ ν.support \ Q (J z.1)} := by
      ext z
      constructor
      · rintro ⟨hzE,hzS,hzP⟩
        exact ⟨hzE,hzS,fun h => hzP ⟨h,support_subset_ball hνB hzS⟩⟩
      · rintro ⟨hzE,hzS,hzQ⟩
        exact ⟨hzE,hzS,fun h => hzQ h.1⟩
    rw [heq]
    exact shm_compact_pattern_relation (plateAt r) F hEp J hJ Q hQ (compact_support_ball hνB)
  · intro x hx
    by_cases h : (J x).Nonempty
    · right
      let j := Classical.choose h
      have hj := Classical.choose_spec h
      have hjF := (hJ x).1 hj
      have hxj := ((hJ x).2 j hjF).2 hj
      refine ⟨j.1, j.2.1, j.2.2, plateAt_mono j (by linarith [Real.rpow_nonneg hδ.le η]) hxj, ?_⟩
      simp [P, Q, h, shmPlate, j]
    · left
      simp [P, Q, h]
  · intro x hx p U hU hxW hmeet
    by_contra hlight
    have hheavy := lt_of_not_ge hlight
    let i : PlateIndex d k := (p, ⟨U,hU⟩)
    obtain ⟨j,hjF,hsub⟩ := hcover i hheavy
    have hxj : x ∈ plateAt r j := hsub hxW
    have hjJ : j ∈ J x := ((hJ x).2 j hjF).1 hxj
    have hne : (J x).Nonempty := ⟨j,hjJ⟩
    let l := Classical.choose hne
    have hlJ : l ∈ J x := Classical.choose_spec hne
    have hlF := (hJ x).1 hlJ
    have hxl := ((hJ x).2 l hlF).2 hlJ
    have hgap : shmGapLE j.2.1 l.2.1 (δ ^ η) := by
      by_contra hn
      exact (hEG hx).2 (mem_iUnion₂.mpr ⟨j,hjF,mem_iUnion₂.mpr
        ⟨l, Finset.mem_filter.mpr ⟨hlF,hn⟩,hxj,hxl⟩⟩)
    have hsub' : plateAt r j ⊆ P x := by
      have htrans := shmPlate_transfer hr hr1 (Real.rpow_nonneg hδ.le η) hgap
        (show (plateAt r j ∩ plateAt r l).Nonempty from ⟨x,hxj,hxl⟩)
      have hp : P x = plateAt (δ ^ (η / 2)) l := by
        simp [P,Q,hne,plateAt,shmPlate,l]
      rw [hp]
      exact htrans.trans (plateAt_mono l hwidth)
    obtain ⟨y,hyW,_,hyP⟩ := hmeet
    exact hyP (hsub' (hsub hyW))

/-- Shmerkin, Proposition B.2, in arbitrary dimension: the single-scale
hypothesis suffices for literal containment and a compact retained relation.
The threshold depends only on the exponents; the scale cutoff is uniform
over measures satisfying the prescribed bounds. -/
theorem shm_prop_B2_printed {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (d k : ℕ), 1 ≤ k → k < d →
      ∀ (η Cμ Cν : ℝ), η ≤ η₀ → 0 < Cμ → 0 < Cν →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          ∀ (μ ν : Measure (ShmPoint d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
            μ (closedBall 0 1)ᶜ = 0 → ν (closedBall 0 1)ᶜ = 0 →
            (∀ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)), Module.finrank ℝ U = k - 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
              μ (shmPlaneTube p U r) ≤ ENNReal.ofReal (Cμ * r ^ α)) →
            (∀ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)), Module.finrank ℝ U = k - 1 →
              ν (shmPlaneTube p U δ) ≤ ENNReal.ofReal (Cν * δ ^ κ)) →
            ShmB2Conclusion k μ ν κ α η δ := by
  classical
  refine ⟨shmPlateEta κ α, shmPlateEta_pos hκ hα, ?_⟩
  intro d k hk _ η Cμ Cν hηs hCμ hCν
  have hk0 : 0 < k := by omega
  by_cases hη : 0 < η
  · obtain ⟨D,hD,hinter,hsingle⟩ := exists_shmPlate_cover_constant d
    by_cases hκ1 : κ ≤ 1
    · obtain ⟨δ₀,hδ₀,hnum⟩ := shm_plate_scales hα hκ hκ1 hη hηs hD hCμ hCν
      refine ⟨δ₀,hδ₀,fun δ hδ hδle μ ν _ _ _ hνB hμ hν => ?_⟩
      obtain ⟨hδ1, ha0,ha1,ht0,ht1,hr0,hr1,hwidth,hta,hbad⟩ := hnum δ hδ hδle
      let a := δ ^ η
      let t := 4 * D * Cν * δ ^ (κ - 2 * η)
      let r := 3 * δ + 4 * t
      obtain ⟨F,hF,_,hmax⟩ := shm_exists_heavy_family ν (plateAt (d:=d) (k:=k) δ)
        (fun i => measurableSet_shmPlate i.1 i.2.1 δ) ha0 ha1
      have hcover : ∀ i : PlateIndex d k, ENNReal.ofReal a < ν (plateAt δ i) →
          ∃ j ∈ F, plateAt δ i ⊆ plateAt r j := by
        intro i hi
        obtain ⟨j,hj,hbig⟩ := hmax i hi.le
        have hz : (plateAt δ i ∩ plateAt δ j).Nonempty :=
          nonempty_of_measure_ne_zero (ne_of_gt (bot_le.trans_lt hbig))
        have hgap : shmGapLE i.2.1 j.2.1 t := by
          by_contra hn
          have hle := hinter k ν (Cν * δ ^ κ) δ t hk0 (by positivity)
            hδ ht0 ht1 hν i.1 j.1 i.2.1 j.2.1 i.2.2 hn
          have heq : D / t * (Cν * δ ^ κ) = a ^ 2 / 4 := by
            have hta' : t * a ^ 2 = 4 * D * (Cν * δ ^ κ) := hta
            have ht0' : 0 < t := ht0
            rw [div_mul_eq_mul_div, div_eq_iff ht0'.ne']
            nlinarith only [hta']
          rw [heq] at hle
          exact (not_lt_of_ge hle) hbig
        exact ⟨j,hj,shmPlate_transfer hδ hδ1 ht0.le hgap hz⟩
      have hpair : ∀ i ∈ F, ∀ j ∈ F, ¬ shmGapLE i.2.1 j.2.1 a →
          μ (plateAt r i ∩ plateAt r j) ≤ ENNReal.ofReal (D/a*(Cμ*r^α)) := by
        intro i _ j _ hn
        exact hinter k μ (Cμ*r^α) r a hk0 (by positivity) hr0 ha0 ha1
          (fun p U hU => hμ p U hU r hr0 hr1) i.1 j.1 i.2.1 j.2.1 i.2.2 hn
      exact shmB2_of_cover hνB hδ hr0 hr1 hwidth F hcover
        (measure_bad_pairs F r a (D/a*(Cμ*r^α)) _ ha0 (by positivity) hF hpair hbad)
    · obtain ⟨δ₀,hδ₀,hnum⟩ :=
        shm_plate_scales_high (not_le.mp hκ1) hη hηs hD hCν
      refine ⟨δ₀,hδ₀,fun δ hδ hδle μ ν _ _ hμB hνB _ hν => ?_⟩
      obtain ⟨hδ1,hnum'⟩ := hnum δ hδ hδle
      apply shmB2_all_light hμB hνB
      intro i
      exact (hsingle k ν (Cν * δ ^ κ) δ hk0 (by positivity) hδ hδ1 hν i.1 i.2.1 i.2.2).trans
        (ENNReal.ofReal_le_ofReal hnum')
  · refine ⟨1,one_pos,fun δ hδ hδ1 μ ν _ _ hμB hνB _ _ => ?_⟩
    apply shmB2_all_light hμB hνB
    intro i
    have hone : 1 ≤ δ ^ η := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (not_lt.mp hη)
    calc
      _ ≤ ν univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hone

end Kolmogorov.PointToSet
