/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWLemma28MeasureSelection
import EffectiveDimension.Distance.ShmTubeGeom
import EffectiveDimension.Projections.RadialFibreDeletion

/-!
# Measured dyadic cells and weighted pairs

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. A probability
measure assigning equal mass to occupied dyadic cells gives a uniform
weight on representatives. The conditional mass of the relation in
each pair of occupied cells gives its finite weight.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Finset
open scoped ENNReal

noncomputable section

/-- The occupied half-open cells of a set and a probability law that
assigns them equal mass. The mass of a cell may be spread over it. -/
structure RadialMeasuredCells (n : ℕ) (P : Set PlanePoint) (μ : Measure PlanePoint) where
  labels : Finset DyadicCellAddress
  nonempty : labels.Nonempty
  covers : ∀ x ∈ P, dyadicPointLabel n x ∈ labels
  meets : ∀ Q ∈ labels, ∃ x ∈ P, x ∈ dyadicPointCell n Q
  uniform : ∀ Q ∈ labels, μ (dyadicPointCell n Q) = (labels.card : ℝ≥0∞)⁻¹

namespace RadialMeasuredCells

variable {n : ℕ} {P T : Set PlanePoint} {μ ν : Measure PlanePoint}

/-- The common real weight of an occupied cell. -/
def weight (M : RadialMeasuredCells n P μ) : ℝ := (M.labels.card : ℝ)⁻¹

theorem weight_pos (M : RadialMeasuredCells n P μ) : 0 < M.weight := by
  unfold weight
  exact inv_pos.mpr (by exact_mod_cast M.nonempty.card_pos)

theorem sum_weight (M : RadialMeasuredCells n P μ) :
    (∑ _Q ∈ M.labels, M.weight) = 1 := by
  rw [sum_const, nsmul_eq_mul, weight]
  exact mul_inv_cancel₀ (by exact_mod_cast M.nonempty.card_pos.ne')

/-- Choose a representative belonging to the original set in each
occupied cell. The value at an unoccupied cell is immaterial. -/
def representative (M : RadialMeasuredCells n P μ) (Q : DyadicCellAddress) : PlanePoint :=
  if hQ : Q ∈ M.labels then Classical.choose (M.meets Q hQ) else 0

theorem representative_mem (M : RadialMeasuredCells n P μ) {Q : DyadicCellAddress}
    (hQ : Q ∈ M.labels) :
    M.representative Q ∈ P ∧ M.representative Q ∈ dyadicPointCell n Q := by
  unfold representative
  rw [dite_eq_left hQ]
  exact Classical.choose_spec (M.meets Q hQ)

theorem representative_label (M : RadialMeasuredCells n P μ) {Q : DyadicCellAddress}
    (hQ : Q ∈ M.labels) : dyadicPointLabel n (M.representative Q) = Q :=
  (M.representative_mem hQ).2

/-- The finite representatives have pairwise distinct cell addresses. -/
theorem representative_injOn (M : RadialMeasuredCells n P μ) :
    Set.InjOn M.representative (M.labels : Set DyadicCellAddress) := by
  intro Q hQ R hR he
  rw [← M.representative_label hQ, ← M.representative_label hR, he]

/-- One actual point of the original set per occupied cell. -/
def representatives (M : RadialMeasuredCells n P μ) : Finset PlanePoint :=
  M.labels.image M.representative

theorem representatives_subset (M : RadialMeasuredCells n P μ) :
    (M.representatives : Set PlanePoint) ⊆ P := by
  intro x hx
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
  exact (M.representative_mem hQ).1

theorem representatives_card (M : RadialMeasuredCells n P μ) :
    M.representatives.card = M.labels.card :=
  Finset.card_image_of_injOn M.representative_injOn

theorem representatives_total_weight (M : RadialMeasuredCells n P μ) :
    (∑ _x ∈ M.representatives, M.weight) = 1 := by
  rw [sum_const, M.representatives_card, nsmul_eq_mul, weight]
  exact mul_inv_cancel₀ (by exact_mod_cast M.nonempty.card_pos.ne')

/-- The cells hit by the intersection of the original set and a ball. -/
def cellsInBall (M : RadialMeasuredCells n P μ) (v : PlanePoint) (r : ℝ) :
    Finset DyadicCellAddress := by
  classical
  exact M.labels.filter (fun Q => (P ∩ Metric.ball v r ∩ dyadicPointCell n Q).Nonempty)

open Classical in
/-- The weighted representative ball count is bounded by the relative
occupied-cell count of the original set in the same ball. -/
theorem representative_ballMass_le (M : RadialMeasuredCells n P μ)
    (v : PlanePoint) (r B : ℝ)
    (hnc : ((M.cellsInBall v r).card : ℝ) ≤ B * (M.labels.card : ℝ)) :
    (∑ _x ∈ M.representatives.filter (fun x => x ∈ Metric.ball v r), M.weight) ≤ B := by
  classical
  let S := M.labels.filter fun Q => M.representative Q ∈ Metric.ball v r
  have hsub : S ⊆ M.cellsInBall v r := by
    intro Q hQ
    obtain ⟨hQL, hball⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hmem, hcell⟩ := M.representative_mem hQL
    exact Finset.mem_filter.mpr ⟨hQL, M.representative Q, ⟨hmem, hball⟩, hcell⟩
  have himage :
      M.representatives.filter (fun x => x ∈ Metric.ball v r) = S.image M.representative := by
    ext x
    simp only [representatives, S, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨Q, hQ, rfl⟩, hx⟩
      exact ⟨Q, ⟨hQ, hx⟩, rfl⟩
    · rintro ⟨Q, ⟨hQ, hx⟩, rfl⟩
      exact ⟨⟨Q, hQ, rfl⟩, hx⟩
  have hcard : (S.image M.representative).card = S.card :=
    Finset.card_image_of_injOn
      (M.representative_injOn.mono (Finset.filter_subset _ _))
  have hcount : (S.card : ℝ) ≤ ((M.cellsInBall v r).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [himage, sum_const, hcard, nsmul_eq_mul, weight, ← div_eq_mul_inv]
  exact (div_le_iff₀ (by exact_mod_cast M.nonempty.card_pos)).mpr
    (hcount.trans hnc)

/-- The union on which the law has all its mass. -/
def carrier (M : RadialMeasuredCells n P μ) : Set PlanePoint :=
  ⋃ Q ∈ M.labels, dyadicPointCell n Q

theorem measurableSet_carrier (M : RadialMeasuredCells n P μ) : MeasurableSet M.carrier :=
  MeasurableSet.biUnion M.labels.finite_toSet.countable
    (fun Q _ => FrostmanDyadic.measurableSet_cell n Q)

theorem measure_carrier (M : RadialMeasuredCells n P μ) : μ M.carrier = 1 := by
  classical
  unfold carrier
  rw [measure_biUnion_finset, sum_congr rfl M.uniform, sum_const, nsmul_eq_mul]
  · exact ENNReal.mul_inv_cancel (by exact_mod_cast M.nonempty.card_pos.ne')
      (ENNReal.natCast_ne_top _)
  · intro Q _ R _ hQR
    exact dyadicPointCell_disjoint n hQR
  · exact fun Q _ => FrostmanDyadic.measurableSet_cell n Q

theorem measure_cell_toReal (M : RadialMeasuredCells n P μ) {Q : DyadicCellAddress}
    (hQ : Q ∈ M.labels) : (μ (dyadicPointCell n Q)).toReal = M.weight := by
  rw [M.uniform Q hQ, ENNReal.toReal_inv, ENNReal.toReal_natCast, weight]

/-- The fraction of a pair of occupied cells belonging to the relation,
relative to the product of the two cells' common masses. -/
def pairFraction (M : RadialMeasuredCells n P μ) (N : RadialMeasuredCells n T ν)
    (E : Set (PlanePoint × PlanePoint)) (Q R : DyadicCellAddress) : ℝ :=
  ((μ.prod ν) (E ∩ (dyadicPointCell n Q ×ˢ dyadicPointCell n R))).toReal /
    (M.weight * N.weight)

/-- The conditional cell-pair weights, indexed by actual pinned and
target representatives. -/
def representativeFraction (M : RadialMeasuredCells n P μ) (N : RadialMeasuredCells n T ν)
    (E : Set (PlanePoint × PlanePoint)) (x y : PlanePoint) : ℝ :=
  M.pairFraction N E (dyadicPointLabel n x) (dyadicPointLabel n y)

theorem pairFraction_nonneg (M : RadialMeasuredCells n P μ) (N : RadialMeasuredCells n T ν)
    (E : Set (PlanePoint × PlanePoint)) (Q R : DyadicCellAddress) :
    0 ≤ M.pairFraction N E Q R :=
  div_nonneg ENNReal.toReal_nonneg (mul_pos M.weight_pos N.weight_pos).le

theorem weight_mul_pairFraction (M : RadialMeasuredCells n P μ)
    (N : RadialMeasuredCells n T ν) (E : Set (PlanePoint × PlanePoint))
    (Q R : DyadicCellAddress) :
    (M.weight * N.weight) * M.pairFraction N E Q R =
      ((μ.prod ν) (E ∩ (dyadicPointCell n Q ×ˢ dyadicPointCell n R))).toReal := by
  unfold pairFraction
  rw [mul_comm, div_mul_cancel₀ _ (mul_pos M.weight_pos N.weight_pos).ne']

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pairFraction_le_one (M : RadialMeasuredCells n P μ) (N : RadialMeasuredCells n T ν)
    (E : Set (PlanePoint × PlanePoint)) {Q R : DyadicCellAddress}
    (hQ : Q ∈ M.labels) (hR : R ∈ N.labels) : M.pairFraction N E Q R ≤ 1 := by
  apply (div_le_iff₀ (mul_pos M.weight_pos N.weight_pos)).mpr
  rw [one_mul]
  calc
    _ ≤ ((μ.prod ν) (dyadicPointCell n Q ×ˢ dyadicPointCell n R)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_right)
    _ = _ := by rw [Measure.prod_prod, ENNReal.toReal_mul,
      M.measure_cell_toReal hQ, N.measure_cell_toReal hR]

theorem representativeFraction_bounds (M : RadialMeasuredCells n P μ)
    (N : RadialMeasuredCells n T ν) (E : Set (PlanePoint × PlanePoint))
    {x y : PlanePoint} (hx : x ∈ M.representatives) (hy : y ∈ N.representatives) :
    0 ≤ M.representativeFraction N E x y ∧ M.representativeFraction N E x y ≤ 1 := by
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hy
  unfold representativeFraction
  rw [M.representative_label hQ, N.representative_label hR]
  exact ⟨M.pairFraction_nonneg N E Q R, M.pairFraction_le_one N E hQ hR⟩

private theorem measure_inter_carrier_full {Z : Type*} [MeasurableSpace Z] (law : Measure Z)
    [IsProbabilityMeasure law] (E U : Set Z) (hU : MeasurableSet U) (hfull : law U = 1) :
    law (E ∩ U) = law E := by
  have hnull : law Uᶜ = 0 := by
    rw [measure_compl hU (measure_ne_top _ _), measure_univ, hfull, tsub_self]
  have hd : law (E \ U) = 0 := by
    exact measure_mono_null (fun _ hp => hp.2) hnull
  apply le_antisymm (measure_mono inter_subset_left)
  have heq : E = (E ∩ U) ∪ (E \ U) := by
    ext p
    constructor
    · intro hp
      by_cases hpU : p ∈ U
      · exact Or.inl ⟨hp, hpU⟩
      · exact Or.inr ⟨hp, hpU⟩
    · intro hp
      exact Or.elim hp (fun h => h.1) (fun h => h.1)
  calc
    law E = law ((E ∩ U) ∪ (E \ U)) := congrArg (fun S => law S) heq
    _ ≤ law (E ∩ U) + law (E \ U) := measure_union_le _ _
    _ = _ := by rw [hd, add_zero]

private theorem cellProduct_mem (q : DyadicCellAddress × DyadicCellAddress)
    (p : PlanePoint × PlanePoint)
    (hq : p ∈ dyadicPointCell n q.1 ×ˢ dyadicPointCell n q.2) :
    (dyadicPointLabel n p.1, dyadicPointLabel n p.2) = q :=
  Prod.ext hq.1 hq.2

/-- The pair fractions reproduce the measure of the original Borel
relation exactly when summed against the two uniform cell weights. -/
theorem pairFraction_mass (M : RadialMeasuredCells n P μ) (N : RadialMeasuredCells n T ν)
    {E : Set (PlanePoint × PlanePoint)} (hE : MeasurableSet E) :
    (∑ Q ∈ M.labels, ∑ R ∈ N.labels, (M.weight * N.weight) * M.pairFraction N E Q R) =
      ((μ.prod ν) E).toReal := by
  classical
  let C (q : DyadicCellAddress × DyadicCellAddress) :=
    dyadicPointCell n q.1 ×ˢ dyadicPointCell n q.2
  let D := M.labels ×ˢ N.labels
  have hUnion : (⋃ q ∈ D, C q) = M.carrier ×ˢ N.carrier := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨Q, R⟩, hq⟩ := Set.mem_iUnion.mp hp
      obtain ⟨hDR, hmem⟩ := Set.mem_iUnion.mp hq
      obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hDR
      exact ⟨Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr ⟨hQ, hmem.1⟩⟩,
        Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion.mpr ⟨hR, hmem.2⟩⟩⟩
    · intro hp
      obtain ⟨Q, hQ⟩ := Set.mem_iUnion.mp hp.1
      obtain ⟨R, hR⟩ := Set.mem_iUnion.mp hp.2
      obtain ⟨hQm, hQp⟩ := Set.mem_iUnion.mp hQ
      obtain ⟨hRm, hRp⟩ := Set.mem_iUnion.mp hR
      exact Set.mem_iUnion.mpr ⟨(Q, R), Set.mem_iUnion.mpr
        ⟨Finset.mem_product.mpr ⟨hQm, hRm⟩, ⟨hQp, hRp⟩⟩⟩
  have hcarrier : (μ.prod ν) (M.carrier ×ˢ N.carrier) = 1 := by
    rw [Measure.prod_prod, M.measure_carrier, N.measure_carrier, one_mul]
  have hsplit :
      (μ.prod ν) (E ∩ ⋃ q ∈ D, C q) = ∑ q ∈ D, (μ.prod ν) (E ∩ C q) := by
    rw [inter_iUnion]
    simp_rw [inter_iUnion]
    apply measure_biUnion_finset
    · intro q _ r _ hqr
      change Disjoint (E ∩ C q) (E ∩ C r)
      rw [Set.disjoint_left]
      intro p hq hr
      exact hqr ((cellProduct_mem q p hq.2).symm.trans (cellProduct_mem r p hr.2))
    · intro q _
      exact hE.inter ((FrostmanDyadic.measurableSet_cell n q.1).prod
        (FrostmanDyadic.measurableSet_cell n q.2))
  have hEeq : (μ.prod ν) E = ∑ q ∈ D, (μ.prod ν) (E ∩ C q) := by
    rw [hUnion] at hsplit
    exact (measure_inter_carrier_full _ E _ (M.measurableSet_carrier.prod N.measurableSet_carrier)
      hcarrier).symm.trans hsplit
  simp only [M.weight_mul_pairFraction]
  rw [hEeq, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  change _ = ∑ q ∈ M.labels ×ˢ N.labels, ((μ.prod ν) (E ∩ C q)).toReal
  rw [Finset.sum_product]

/-- The weight on the finite point representatives has the same total
mass as the original relation. -/
theorem representativeFraction_mass (M : RadialMeasuredCells n P μ)
    (N : RadialMeasuredCells n T ν) {E : Set (PlanePoint × PlanePoint)} (hE : MeasurableSet E) :
    radialRelationMass M.representatives N.representatives (fun _ => M.weight) (fun _ => N.weight)
      (M.representativeFraction N E) = ((μ.prod ν) E).toReal := by
  classical
  unfold radialRelationMass representatives
  rw [Finset.sum_image (fun _ hQ _ hR he => M.representative_injOn hQ hR he)]
  refine (sum_congr rfl fun Q hQ => ?_).trans (M.pairFraction_mass N hE)
  rw [Finset.sum_image (fun _ hU _ hV he => N.representative_injOn hU hV he)]
  refine sum_congr rfl fun R hR => ?_
  rw [representativeFraction, M.representative_label hQ, N.representative_label hR]

/-- If every section of the relation based in one cell has bounded
mass in a union of target cells, the weighted representative fibre
over those same target cells has the same bound. -/
theorem pairFraction_fibre_le (M : RadialMeasuredCells n P μ) (N : RadialMeasuredCells n T ν)
    {E : Set (PlanePoint × PlanePoint)} (hE : MeasurableSet E) {Q : DyadicCellAddress}
    (hQ : Q ∈ M.labels) (S : Finset DyadicCellAddress) {B : ℝ} (hB : 0 ≤ B)
    (hsection : ∀ x ∈ dyadicPointCell n Q,
      ν (Prod.mk x ⁻¹' E ∩ ⋃ R ∈ S, dyadicPointCell n R) ≤ ENNReal.ofReal B) :
    (∑ R ∈ S, N.weight * M.pairFraction N E Q R) ≤ B := by
  classical
  let U := ⋃ R ∈ S, dyadicPointCell n R
  let V := E ∩ (dyadicPointCell n Q ×ˢ U)
  have hU : MeasurableSet U := MeasurableSet.biUnion S.finite_toSet.countable
    (fun R _ => FrostmanDyadic.measurableSet_cell n R)
  have hQmeas : MeasurableSet (dyadicPointCell n Q) := FrostmanDyadic.measurableSet_cell n Q
  have hV : MeasurableSet V := hE.inter (hQmeas.prod hU)
  have hsum : (μ.prod ν) V =
      ∑ R ∈ S, (μ.prod ν) (E ∩ (dyadicPointCell n Q ×ˢ dyadicPointCell n R)) := by
    have hVeq : V = ⋃ R ∈ S, E ∩ (dyadicPointCell n Q ×ˢ dyadicPointCell n R) := by
      ext z
      constructor
      · intro hz
        obtain ⟨R, hR⟩ := Set.mem_iUnion.mp hz.2.2
        obtain ⟨hRS, hRz⟩ := Set.mem_iUnion.mp hR
        exact Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion.mpr ⟨hRS, hz.1, hz.2.1, hRz⟩⟩
      · intro hz
        obtain ⟨R, hR⟩ := Set.mem_iUnion.mp hz
        obtain ⟨hRS, hzR⟩ := Set.mem_iUnion.mp hR
        exact ⟨hzR.1, hzR.2.1, Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion.mpr ⟨hRS, hzR.2.2⟩⟩⟩
    rw [hVeq, measure_biUnion_finset]
    · intro R _ R' _ hne
      change Disjoint (E ∩ (dyadicPointCell n Q ×ˢ dyadicPointCell n R))
        (E ∩ (dyadicPointCell n Q ×ˢ dyadicPointCell n R'))
      rw [Set.disjoint_left]
      intro z hz hz'
      exact (Set.disjoint_left.mp (dyadicPointCell_disjoint n hne)) hz.2.2 hz'.2.2
    · intro R _
      exact hE.inter (hQmeas.prod (FrostmanDyadic.measurableSet_cell n R))
  have hmass : (μ.prod ν) V ≤ ENNReal.ofReal B * μ (dyadicPointCell n Q) := by
    rw [Measure.prod_apply hV, ← lintegral_indicator_const hQmeas]
    apply lintegral_mono
    intro x
    change ν (Prod.mk x ⁻¹' V) ≤ _
    by_cases hx : x ∈ dyadicPointCell n Q
    · have hsect : Prod.mk x ⁻¹' V = Prod.mk x ⁻¹' E ∩ U := by
        ext y
        simp [V, hx]
      rw [hsect, indicator_of_mem hx]
      exact hsection x hx
    · have hsect : Prod.mk x ⁻¹' V = ∅ := by
        ext y
        simp [V, hx]
      rw [hsect, indicator_of_notMem hx, measure_empty]
  apply le_of_mul_le_mul_left _ M.weight_pos
  calc
    M.weight * (∑ R ∈ S, N.weight * M.pairFraction N E Q R) =
        ((μ.prod ν) V).toReal := by
      rw [mul_sum, hsum, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      exact sum_congr rfl fun R _ => by
        rw [← mul_assoc, M.weight_mul_pairFraction]
    _ ≤ (ENNReal.ofReal B * μ (dyadicPointCell n Q)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hmass
    _ = M.weight * B := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, M.measure_cell_toReal hQ, mul_comm]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem representative_cross_error (M : RadialMeasuredCells n P μ)
    (N : RadialMeasuredCells n T ν) {Q R : DyadicCellAddress}
    (hQ : Q ∈ M.labels) (hR : R ∈ N.labels)
    {x y e : PlanePoint} (hx : x ∈ dyadicPointCell n Q)
    (hy : y ∈ dyadicPointCell n R) (he : ‖e‖ = 1) :
    |planeCross (y - x) e| ≤
      |planeCross (N.representative R - M.representative Q) e| + 6 * FrostmanDyadic.side n := by
  let p := M.representative Q
  let q := N.representative R
  have hx' : ‖x - p‖ ≤ 3 * FrostmanDyadic.side n := by
    have h := (Metric.mem_ball.mp (cell_subset_ball (M.representative_mem hQ).2 hx)).le
    simpa only [dist_eq_norm] using h
  have hy' : ‖y - q‖ ≤ 3 * FrostmanDyadic.side n := by
    have h := (Metric.mem_ball.mp (cell_subset_ball (N.representative_mem hR).2 hy)).le
    simpa only [dist_eq_norm] using h
  let w := (y - x) - (q - p)
  have hw : ‖w‖ ≤ 6 * FrostmanDyadic.side n := by
    have h : w = (y - q) - (x - p) := by unfold w; abel
    rw [h]
    exact (norm_sub_le _ _).trans (by linarith only [hx', hy'])
  have hcross : |planeCross w e| ≤ 6 * FrostmanDyadic.side n := by
    have h := abs_planeCross_le w e
    rw [he, mul_one] at h
    exact h.trans hw
  have heq : planeCross (y - x) e = planeCross (q - p) e + planeCross w e := by
    dsimp only [w]
    rw [planeCross_sub_left (y - x) (q - p) e]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add_right hcross _)

/-- The thin strip bound for the original relation passes to the
weighted representatives with an enlargement of six fine cell sides.
The strip in the original section is based at the original pin. -/
theorem pairFraction_strip_le (M : RadialMeasuredCells n P μ) (N : RadialMeasuredCells n T ν)
    {E : Set (PlanePoint × PlanePoint)} (hE : MeasurableSet E)
    {Q : DyadicCellAddress} (hQ : Q ∈ M.labels)
    (S : Finset DyadicCellAddress) (hS : S ⊆ N.labels)
    (e : PlanePoint) (he : ‖e‖ = 1) (r : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hrep : ∀ R ∈ S,
      |planeCross (N.representative R - M.representative Q) e| ≤ r)
    (hsection : ∀ x ∈ dyadicPointCell n Q,
      ν {y | (x, y) ∈ E ∧ |planeCross (y - x) e| ≤ r + 6 * FrostmanDyadic.side n} ≤
        ENNReal.ofReal B) :
    (∑ R ∈ S, N.weight * M.pairFraction N E Q R) ≤ B := by
  apply M.pairFraction_fibre_le N hE hQ S hB
  intro x hx
  refine (measure_mono ?_).trans (hsection x hx)
  intro y hy
  obtain ⟨R, hR⟩ := Set.mem_iUnion.mp hy.2
  obtain ⟨hRS, hyR⟩ := Set.mem_iUnion.mp hR
  exact ⟨hy.1, (representative_cross_error M N hQ (hS hRS) hx hyR he).trans
    (add_le_add_left (hrep R hRS) _)⟩

open Classical in
/-- Uniform thin strip estimates for the measured relation transfer to
the finite point representatives at every radius at least one fine
cell side. The enlargement multiplies the radius by at most seven. -/
theorem representativeFraction_strip_le (M : RadialMeasuredCells n P μ)
    (N : RadialMeasuredCells n T ν) {E : Set (PlanePoint × PlanePoint)} (hE : MeasurableSet E)
    {C σ : ℝ} (hC : 0 ≤ C)
    (hthin : ∀ (x e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, FrostmanDyadic.side n ≤ r →
      ν {y | (x, y) ∈ E ∧ |planeCross (y - x) e| ≤ r} ≤ ENNReal.ofReal (C * r ^ σ))
    (x : PlanePoint) (hx : x ∈ M.representatives) (e : PlanePoint) (he : ‖e‖ = 1)
    (r : ℝ) (hr : FrostmanDyadic.side n ≤ r) :
    (∑ y ∈ N.representatives.filter (fun y => |planeCross (y - x) e| ≤ r),
      N.weight * M.representativeFraction N E x y) ≤ (C * (7 : ℝ) ^ σ) * r ^ σ := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
  let S := N.labels.filter fun R =>
    |planeCross (N.representative R - M.representative Q) e| ≤ r
  have hS : S ⊆ N.labels := Finset.filter_subset _ _
  have himage : N.representatives.filter
      (fun y => |planeCross (y - M.representative Q) e| ≤ r) = S.image N.representative := by
    ext y
    simp only [representatives, S, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨R, hR, rfl⟩, hy⟩
      exact ⟨R, ⟨hR, hy⟩, rfl⟩
    · rintro ⟨R, ⟨hR, hy⟩, rfl⟩
      exact ⟨⟨R, hR, rfl⟩, hy⟩
  have hrpos : 0 < r := (FrostmanDyadic.side_pos n).trans_le hr
  have hrbig : FrostmanDyadic.side n ≤ 7 * r := by linarith only [hrpos, hr]
  have hwidth : r + 6 * FrostmanDyadic.side n ≤ 7 * r := by linarith only [hr]
  have hB : 0 ≤ C * (7 * r) ^ σ := by positivity
  rw [himage, Finset.sum_image (fun _ hR _ hR' heq => N.representative_injOn (hS hR) (hS hR') heq)]
  calc
    _ = ∑ R ∈ S, N.weight * M.pairFraction N E Q R := by
      refine sum_congr rfl fun R hR => ?_
      rw [representativeFraction, M.representative_label hQ, N.representative_label (hS hR)]
    _ ≤ C * (7 * r) ^ σ := by
      apply M.pairFraction_strip_le N hE hQ S hS e he r hB
      · exact fun R hR => (Finset.mem_filter.mp hR).2
      · intro z _
        refine (measure_mono ?_).trans (hthin z e he (7 * r) hrbig)
        intro y hy
        exact ⟨hy.1, hy.2.trans hwidth⟩
    _ = _ := by rw [Real.mul_rpow (by norm_num) hrpos.le, mul_assoc]

end RadialMeasuredCells

/-- Keep the part of a weighted relation whose pairs have distance at
least the prescribed threshold. -/
def radialRelationSeparatedPart (d : ℝ) (f : PlanePoint → PlanePoint → ℝ)
    (x y : PlanePoint) : ℝ :=
  if d ≤ dist x y then f x y else 0

open Classical in
/-- Removing the close pairs loses at most the largest target ball
mass at that radius, since the pin weights have total at most one. -/
theorem radialRelationSeparatedPart_mass_le (X Y : Finset PlanePoint)
    (u w : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ) (d : ℝ) {B : ℝ}
    (hu : ∀ x ∈ X, 0 ≤ u x) (hw : ∀ y ∈ Y, 0 ≤ w y)
    (hu₁ : (∑ x ∈ X, u x) ≤ 1) (hB : 0 ≤ B)
    (hf : ∀ x ∈ X, ∀ y ∈ Y, f x y ≤ 1)
    (hball : ∀ x ∈ X, (∑ y ∈ Y.filter (fun y => y ∈ Metric.ball x d), w y) ≤ B) :
    radialRelationMass X Y u w f - B ≤
      radialRelationMass X Y u w (radialRelationSeparatedPart d f) := by
  classical
  have hpair (x : PlanePoint) (hx : x ∈ X) (y : PlanePoint) (hy : y ∈ Y) :
      (u x * w y) * f x y ≤
        (u x * w y) * radialRelationSeparatedPart d f x y +
          u x * (if y ∈ Metric.ball x d then w y else 0) := by
    by_cases hd : d ≤ dist x y
    · have hnot : y ∉ Metric.ball x d := by
        rw [Metric.mem_ball, dist_comm y x]
        exact not_lt.mpr hd
      simp [radialRelationSeparatedPart, hd, hnot]
    · have hmem : y ∈ Metric.ball x d := by
        rw [Metric.mem_ball, dist_comm y x]
        exact lt_of_not_ge hd
      simp only [radialRelationSeparatedPart, ite_eq_right hd, ite_eq_left hmem,
        mul_zero, zero_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf x hx y hy)
        (mul_nonneg (hu x hx) (hw y hy))
  apply (sub_le_iff_le_add).mpr
  calc
    radialRelationMass X Y u w f ≤
        ∑ x ∈ X, ∑ y ∈ Y, ((u x * w y) * radialRelationSeparatedPart d f x y +
          u x * (if y ∈ Metric.ball x d then w y else 0)) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hpair x hx y hy
    _ = radialRelationMass X Y u w (radialRelationSeparatedPart d f) +
        ∑ x ∈ X, u x * ∑ y ∈ Y.filter (fun y => y ∈ Metric.ball x d), w y := by
      simp only [radialRelationMass, sum_add_distrib, sum_filter, mul_sum]
    _ ≤ radialRelationMass X Y u w (radialRelationSeparatedPart d f) + B := by
      apply add_le_add_right
      calc
        _ ≤ ∑ x ∈ X, u x * B :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hball x hx) (hu x hx)
        _ = (∑ x ∈ X, u x) * B := by rw [← sum_mul]
        _ ≤ B := mul_le_of_le_one_left hB hu₁

/-- A pair of distance at least `4d` in two cells of side at most `d/2`
certifies separation by `d` for every pair in those cells. -/
theorem radialDyadicCells_separated {m : ℕ} {Q R : DyadicCellAddress} {d : ℝ}
    (hm : FrostmanDyadic.side m ≤ d / 2)
    {x y : PlanePoint} (hx : x ∈ dyadicPointCell m Q) (hy : y ∈ dyadicPointCell m R)
    (hfar : 4 * d ≤ dist x y) {p q : PlanePoint}
    (hp : p ∈ dyadicPointCell m Q) (hq : q ∈ dyadicPointCell m R) :
    d ≤ dist p q := by
  have hxp := Metric.mem_ball.mp (cell_subset_ball hp hx)
  have hqy := Metric.mem_ball.mp (cell_subset_ball hy hq)
  have h₁ := dist_triangle x p y
  have h₂ := dist_triangle p q y
  linarith only [hfar, hm, hxp, hqy, h₁, h₂]

/-- A relation supported on distant pairs admits a pair of separated
coarse cells carrying at least the average block mass. The pin and
target weights are restricted to those cells without renormalization. -/
theorem exists_radialSeparatedCellBlock (m : ℕ) (X Y : Finset PlanePoint)
    (u w : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ) {d : ℝ}
    (hm : FrostmanDyadic.side m ≤ d / 2)
    (hu : ∀ x ∈ X, 0 ≤ u x) (hw : ∀ y ∈ Y, 0 ≤ w y)
    (hfar : ∀ x ∈ X, ∀ y ∈ Y, 0 < f x y → 4 * d ≤ dist x y)
    (hpos : 0 < radialRelationMass X Y u w f) :
    ∃ Q ∈ X.image (dyadicPointLabel m), ∃ R ∈ Y.image (dyadicPointLabel m),
      let XQ := X.filter (fun x => dyadicPointLabel m x = Q)
      let YR := Y.filter (fun y => dyadicPointLabel m y = R)
      (∀ x ∈ XQ, ∀ y ∈ YR, d ≤ dist x y) ∧
      radialRelationMass X Y u w f ≤
        ((X.image (dyadicPointLabel m)).card : ℝ) * ((Y.image (dyadicPointLabel m)).card : ℝ) *
          radialRelationMass XQ YR u w f := by
  classical
  let D := dyadicPointLabel m
  let LX := X.image D
  let LY := Y.image D
  let XQ := fun Q => X.filter (fun x => D x = Q)
  let YR := fun R => Y.filter (fun y => D y = R)
  let U := LX ×ˢ LY
  let mass := radialRelationMass X Y u w f
  let b (q : DyadicCellAddress × DyadicCellAddress) := radialRelationMass (XQ q.1) (YR q.2) u w f
  have hX : X.Nonempty := by
    by_contra h
    simp [radialRelationMass, Finset.not_nonempty_iff_eq_empty.mp h] at hpos
  have hY : Y.Nonempty := by
    by_contra h
    simp [radialRelationMass, Finset.not_nonempty_iff_eq_empty.mp h] at hpos
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  have hU : U.Nonempty :=
    ⟨(D x, D y), Finset.mem_product.mpr ⟨mem_image_of_mem D hx, mem_image_of_mem D hy⟩⟩
  let pairs := X ×ˢ Y
  let pairLabel (p : PlanePoint × PlanePoint) := (D p.1, D p.2)
  let contribution (p : PlanePoint × PlanePoint) := (u p.1 * w p.2) * f p.1 p.2
  have hmaps : ∀ p ∈ pairs, pairLabel p ∈ U := by
    intro p hp
    obtain ⟨hpX, hpY⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨mem_image_of_mem D hpX, mem_image_of_mem D hpY⟩
  have hfilter (q : DyadicCellAddress × DyadicCellAddress) :
      pairs.filter (fun p => pairLabel p = q) = XQ q.1 ×ˢ YR q.2 := by
    obtain ⟨Q, R⟩ := q
    ext p
    obtain ⟨x, y⟩ := p
    simp only [pairs, pairLabel, XQ, YR, mem_filter, mem_product, Prod.mk.injEq]
    tauto
  have hsum : (∑ q ∈ U, b q) = mass := by
    calc
      _ = ∑ q ∈ U, ∑ p ∈ pairs.filter (fun p => pairLabel p = q), contribution p := by
        refine sum_congr rfl fun q _ => ?_
        simp only [hfilter q, Finset.sum_product, b, radialRelationMass, contribution]
      _ = ∑ p ∈ pairs, contribution p := sum_fiberwise_of_maps_to hmaps contribution
      _ = _ := by simp only [pairs, Finset.sum_product, mass, radialRelationMass, contribution]
  have hUpos : 0 < (U.card : ℝ) := by exact_mod_cast hU.card_pos
  have hconst : (∑ _q ∈ U, mass / (U.card : ℝ)) = mass := by
    rw [sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hUpos.ne']
  obtain ⟨⟨Q, R⟩, hQR, hbig⟩ := exists_le_of_sum_le hU
    (f := fun _ => mass / (U.card : ℝ)) (g := b) (hconst.trans hsum.symm).le
  obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hQR
  have hblock : 0 < b (Q, R) := (div_pos hpos hUpos).trans_le hbig
  have hpair : ∃ x ∈ XQ Q, ∃ y ∈ YR R, 0 < f x y := by
    by_contra h
    apply (not_lt_of_ge ?_) hblock
    unfold b radialRelationMass
    refine sum_nonpos fun x hx => sum_nonpos fun y hy => ?_
    have hf : f x y ≤ 0 := le_of_not_gt fun hf => h ⟨x, hx, y, hy, hf⟩
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hu x (mem_filter.mp hx).1) (hw y (mem_filter.mp hy).1)) hf
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hpair
  have hfar₀ := hfar x₀ (mem_filter.mp hx₀).1 y₀ (mem_filter.mp hy₀).1 hxy
  refine ⟨Q, hQ, R, hR, ?_, ?_⟩
  · intro x hx y hy
    exact radialDyadicCells_separated hm (mem_filter.mp hx₀).2 (mem_filter.mp hy₀).2
      hfar₀ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · have hUcard : (U.card : ℝ) = (LX.card : ℝ) * (LY.card : ℝ) := by
      simp only [U, Finset.card_product, Nat.cast_mul]
    change mass ≤ ((LX.card : ℝ) * (LY.card : ℝ)) * b (Q, R)
    rw [← hUcard, mul_comm (U.card : ℝ)]
    exact (div_le_iff₀ hUpos).mp hbig

end

end Kolmogorov.PointToSet
