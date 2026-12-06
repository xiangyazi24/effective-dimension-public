/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CellCollision
import EffectiveDimension.Distance.MetricEnergy
import EffectiveDimension.Geometry.CubeSlab
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Marstrand's projection theorem over the direction cube

For a probability measure `ν` on `ℝ^(m+1)` (sup metric) concentrated on a compact set `K` with
`I_1(ν) ≤ J`, some direction `v ∈ [1/2,1]^(m+1)` has `|v · K| ≥ 1 / (8J)`. This is the form of
O'Regan–Shmerkin–Wang (arXiv:2511.21656), Theorem 2.8 (Mattila 2015, Theorem 4.3) that their
Theorem 1.1 and Proposition 4.1 use. Their printed Theorem 2.8 states an upper bound on the
average size of projections; the uses need this lower bound. The direction cube replaces the
sphere, so the proof needs only the slab estimate `CubeSlab` and the collision bound
`CellCollision`.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace Kolmogorov.PointToSet

variable {m : ℕ}

/-- The linear form `x ↦ v · x`. -/
def dirProj (v x : Fin (m + 1) → ℝ) : ℝ := ∑ j, v j * x j

theorem continuous_dirProj (v : Fin (m + 1) → ℝ) : Continuous (dirProj v) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- The collision set in `directions × (ℝ^(m+1))²`. -/
def collisionSet (ε : ℝ) :
    Set ((Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))) :=
  {q | |∑ j, q.1 j * (q.2.1 j - q.2.2 j)| < ε}

theorem measurableSet_collisionSet (ε : ℝ) : MeasurableSet (collisionSet (m := m) ε) := by
  refine measurableSet_lt (continuous_abs.measurable.comp ?_) measurable_const
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp measurable_fst).mul
      (((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).sub
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))

theorem sum_mul_sub (v x y : Fin (m + 1) → ℝ) :
    ∑ j, v j * (x j - y j) = dirProj v x - dirProj v y := by
  simp only [dirProj, mul_sub, Finset.sum_sub_distrib]

/-- Collision probability of `v · ν` at scale `ε`. -/
noncomputable def collision (ν : Measure (Fin (m + 1) → ℝ)) (v : Fin (m + 1) → ℝ) (ε : ℝ) :
    ℝ≥0∞ :=
  (ν.prod ν) (Prod.mk v ⁻¹' collisionSet ε)

theorem collision_eq_map (ν : Measure (Fin (m + 1) → ℝ)) [SFinite ν]
    (v : Fin (m + 1) → ℝ) (ε : ℝ) :
    collision ν v ε =
      ((ν.map (dirProj v)).prod (ν.map (dirProj v))) {p : ℝ × ℝ | |p.1 - p.2| < ε} := by
  have hm := (continuous_dirProj v).measurable
  have hs : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| < ε} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [Measure.map_prod_map ν ν hm hm, Measure.map_apply (hm.prodMap hm) hs, collision]
  congr 1
  ext p
  simp [collisionSet, sum_mul_sub]

/-- Slab bound in the sup metric: the measure of directions in the cube with
`|v · (x − y)| < ε` is at most `2ε (1/2)^m / dist x y` (infinite on the diagonal). -/
theorem volume_dirCube_collision_le (x y : Fin (m + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    volume ({v | v ∈ dirCube (m + 1)} ∩ (fun v => (v, (x, y))) ⁻¹' collisionSet ε) ≤
      ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) ^ m *
        (ENNReal.ofReal (dist x y)) ^ (-1 : ℝ) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [dist_self, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num),
      ENNReal.mul_top (by positivity)]
    exact le_top
  have hd : 0 < dist x y := dist_pos.2 hxy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => dist (x i) (y i))
    Finset.univ_nonempty
  have hdi : dist x y ≤ |x i - y i| := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff dist_nonneg).2 fun j => hi j (Finset.mem_univ j)
  have hui : x i - y i ≠ 0 := by
    intro h; rw [h, abs_zero] at hdi; linarith
  have hsub : {v | v ∈ dirCube (m + 1)} ∩ (fun v => (v, (x, y))) ⁻¹' collisionSet ε ⊆
      {v | v ∈ dirCube (m + 1) ∧ |∑ j, v j * (x - y) j - 0| < ε} := by
    rintro v ⟨hv, hc⟩
    exact ⟨hv, by simpa [collisionSet] using hc⟩
  refine (measure_mono hsub).trans ((volume_dirCube_slab_le (x - y) i hui 0 ε).trans ?_)
  rw [ENNReal.ofReal_rpow_of_pos hd, mul_comm (ENNReal.ofReal (2 * ε)) _, mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]
  gcongr
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) hd (by simpa using hdi)

/-- **Average collision.** `∫_{cube} P_v(ε) dv ≤ 2ε (1/2)^m I_1(ν)`. -/
theorem lintegral_collision_le (ν : Measure (Fin (m + 1) → ℝ)) [SFinite ν] {ε : ℝ}
    (hε : 0 < ε) :
    ∫⁻ v in dirCube (m + 1), collision ν v ε ≤
      ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) ^ m * metricEnergy ν 1 := by
  have hT := measurableSet_collisionSet (m := m) ε
  calc ∫⁻ v in dirCube (m + 1), collision ν v ε
      = ((volume.restrict (dirCube (m + 1))).prod (ν.prod ν)) (collisionSet ε) :=
        (Measure.prod_apply hT).symm
    _ = ∫⁻ p, (volume.restrict (dirCube (m + 1))) ((fun v => (v, p)) ⁻¹' collisionSet ε)
          ∂(ν.prod ν) := Measure.prod_apply_symm hT
    _ ≤ ∫⁻ p, ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) ^ m *
          (ENNReal.ofReal (dist p.1 p.2)) ^ (-1 : ℝ) ∂(ν.prod ν) := by
        refine lintegral_mono fun p => ?_
        rw [Measure.restrict_apply (measurable_prodMk_right hT), inter_comm]
        exact volume_dirCube_collision_le p.1 p.2 hε
    _ = ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) ^ m * metricEnergy ν 1 := by
        rw [lintegral_const_mul' _ _ (by finiteness), metricEnergy]
        congr 1
        exact lintegral_prod _
          ((ENNReal.measurable_ofReal.comp measurable_dist).pow_const _).aemeasurable

/-- Directions with small collision probability fill half of the cube. -/
theorem half_cube_le_volume_collision_lt (ν : Measure (Fin (m + 1) → ℝ)) [SFinite ν] {ε J : ℝ}
    (hε : 0 < ε) (hJ : 0 < J) (hI : metricEnergy ν 1 ≤ ENNReal.ofReal J) :
    ENNReal.ofReal ((1 / 2) ^ (m + 1) / 2) ≤
      (volume.restrict (dirCube (m + 1)))
        {v | collision ν v ε < ENNReal.ofReal (8 * ε * J)} := by
  set ρ := volume.restrict (dirCube (m + 1))
  set X := ENNReal.ofReal ((1 / 2) ^ (m + 1) / 2) with hX
  set t := ENNReal.ofReal (8 * ε * J)
  have hPm : Measurable fun v => collision ν v ε :=
    measurable_measure_prodMk_left (measurableSet_collisionSet ε)
  have ht0 : t ≠ 0 := by simp [t]; positivity
  have hmarkov : ρ {v | t ≤ collision ν v ε} ≤ X := by
    refine (meas_ge_le_lintegral_div hPm.aemeasurable ht0 ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul ((lintegral_collision_le ν hε).trans ?_)
    calc ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) ^ m * metricEnergy ν 1
        ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) ^ m * ENNReal.ofReal J := by gcongr
      _ = X * t := by
        rw [hX, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  have huniv : ρ univ = X + X := by
    rw [Measure.restrict_apply_univ, volume_dirCube, ← ENNReal.ofReal_pow (by norm_num),
      hX, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hcov : ρ univ ≤ ρ {v | collision ν v ε < t} + ρ {v | t ≤ collision ν v ε} := by
    refine (measure_mono fun v _ => ?_).trans (measure_union_le _ _)
    rcases lt_or_ge (collision ν v ε) t with h | h
    · exact Or.inl h
    · exact Or.inr h
  rw [huniv] at hcov
  exact (ENNReal.add_le_add_iff_right (by simp [hX])).1
    (hcov.trans (add_le_add le_rfl hmarkov))

/-- A direction with small collision probability gives a large neighbourhood of `v · K`. -/
theorem le_volume_cthickening_of_collision_lt {ν : Measure (Fin (m + 1) → ℝ)}
    [IsProbabilityMeasure ν] {K : Set (Fin (m + 1) → ℝ)} (hK : IsCompact K) (hνK : ν Kᶜ = 0)
    {v : Fin (m + 1) → ℝ} {ε J : ℝ} (hε : 0 < ε) (hJ : 0 < J)
    (hv : collision ν v ε < ENNReal.ofReal (8 * ε * J)) :
    ENNReal.ofReal (1 / (8 * J)) ≤ volume (cthickening ε (dirProj v '' K)) := by
  have hm := (continuous_dirProj v).measurable
  have hS : IsCompact (dirProj v '' K) := hK.image (continuous_dirProj v)
  have hlamS : (ν.map (dirProj v)) (dirProj v '' K)ᶜ = 0 := by
    rw [Measure.map_apply hm hS.isClosed.isOpen_compl.measurableSet]
    refine measure_mono_null (fun x hx hxK => hx ⟨x, hxK, rfl⟩) hνK
  have h := ofReal_le_volume_cthickening_mul_collision hS.isBounded hlamS hε
  rw [← collision_eq_map] at h
  have h2 : ENNReal.ofReal ε ≤
      volume (cthickening ε (dirProj v '' K)) * ENNReal.ofReal (8 * ε * J) :=
    h.trans (by gcongr)
  have h3 := ENNReal.div_le_of_le_mul h2
  rwa [← ENNReal.ofReal_div_of_pos (by positivity),
    show ε / (8 * ε * J) = 1 / (8 * J) by field_simp] at h3

/-- **Marstrand over the direction cube.** A probability measure on `ℝ^(m+1)` concentrated on a
compact set `K` with `I_1(ν) ≤ J` (sup metric) has a direction `v ∈ [1/2,1]^(m+1)` with
`|v · K| ≥ 1 / (8J)`. -/
theorem exists_dirCube_le_volume_image {ν : Measure (Fin (m + 1) → ℝ)} [IsProbabilityMeasure ν]
    {K : Set (Fin (m + 1) → ℝ)} (hK : IsCompact K) (hνK : ν Kᶜ = 0) {J : ℝ} (hJ : 0 < J)
    (hI : metricEnergy ν 1 ≤ ENNReal.ofReal J) :
    ∃ v ∈ dirCube (m + 1), ENNReal.ofReal (1 / (8 * J)) ≤ volume (dirProj v '' K) := by
  set ρ := volume.restrict (dirCube (m + 1))
  set X := ENNReal.ofReal ((1 / 2) ^ (m + 1) / 2)
  have hX0 : X ≠ 0 := by simp [X]
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have heps : ∀ k, 0 < eps k := fun k => by positivity
  let H : ℕ → Set (Fin (m + 1) → ℝ) :=
    fun k => {v | collision ν v (eps k) < ENNReal.ofReal (8 * eps k * J)}
  have hHm : ∀ k, MeasurableSet (H k) := fun k =>
    measurableSet_lt (measurable_measure_prodMk_left (measurableSet_collisionSet _))
      measurable_const
  have hHX : ∀ k, X ≤ ρ (H k) := fun k =>
    half_cube_le_volume_collision_lt ν (heps k) hJ hI
  let s : ℕ → Set (Fin (m + 1) → ℝ) := fun M => ⋃ k ≥ M, H k
  have hs_anti : Antitone s := fun M N hMN =>
    iUnion₂_subset fun k hk => subset_biUnion_of_mem (hMN.trans hk)
  have hsm : ∀ M, NullMeasurableSet (s M) ρ := fun M =>
    (MeasurableSet.biUnion (to_countable _) fun k _ => hHm k).nullMeasurableSet
  have hlim : X ≤ ρ (⋂ M, s M) := by
    have hfin : ρ (s 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
      rw [Measure.restrict_apply_univ, volume_dirCube]; finiteness
    rw [hs_anti.measure_iInter hsm ⟨0, hfin⟩]
    exact le_iInf fun M => (hHX M).trans (measure_mono (subset_biUnion_of_mem (u := H) (show M ≥ M from le_rfl)))
  have hpos : ρ (⋂ M, s M) ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hX0) hlim).ne'
  rw [Measure.restrict_apply' (measurableSet_dirCube _)] at hpos
  obtain ⟨v, hvs, hvc⟩ := nonempty_of_measure_ne_zero hpos
  refine ⟨v, hvc, ?_⟩
  have hS : IsCompact (dirProj v '' K) := hK.image (continuous_dirProj v)
  have hall : ∀ ε > 0, ENNReal.ofReal (1 / (8 * J)) ≤ volume (cthickening ε (dirProj v '' K)) := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    have hvM := mem_iInter.1 hvs M
    simp only [s, mem_iUnion] at hvM
    obtain ⟨k, hk, hvk⟩ := hvM
    refine (le_volume_cthickening_of_collision_lt hK hνK (heps k) hJ hvk).trans
      (measure_mono (cthickening_mono ?_ _))
    calc eps k = 1 / ((k : ℝ) + 1) := rfl
      _ ≤ 1 / ((M : ℝ) + 1) := by gcongr
      _ ≤ ε := hM.le
  have ht := (tendsto_measure_cthickening_of_isCompact (μ := volume) hS).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hall ε hε)

end Kolmogorov.PointToSet
