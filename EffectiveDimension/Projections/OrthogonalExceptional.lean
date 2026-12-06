/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CompactProjectionSublevel
import EffectiveDimension.Projections.RenWangFromThm61
import EffectiveDimension.Distance.RWThm61OS
import EffectiveDimension.Projections.OrthogonalSlopeDirections
import EffectiveDimension.Projections.ProjectiveRadial

/-!
# The Ren–Wang exceptional set estimate for planar orthogonal projections

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 1.4. A compact subtarget with
large dimension gives a Borel set of exceptional slopes. Projective duality
turns these slopes into collinear pins for Theorem 1.3(2). Countably many
strict projection thresholds suffice at both endpoints of Theorem 1.4.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped ENNReal

noncomputable section

private theorem measurableSet_compact_slope_sublevel {K : Set PlanePoint}
    (hK : IsCompact K) (q : ℝ≥0∞) :
    MeasurableSet {h : ℝ | dimH (slopeInterceptImage h K) < q} := by
  have hn : LipschitzWith 1 (fun h : ℝ => lineParameters (-h) 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro h k
    have hs : dist (lineParameters (-h) 1) (lineParameters (-k) 1) ^ 2 = dist h k ^ 2 := by
      rw [lineParameters_dist_sq, Real.dist_eq, sq_abs]
      ring
    simpa only [NNReal.coe_one, one_mul] using (sq_le_sq₀ dist_nonneg dist_nonneg).mp hs.le
  have h := (measurableSet_compact_projection_dimH_lt hK q).preimage hn.continuous.measurable
  simpa only [slopeInterceptImage_eq_inner, Set.preimage_ofPred_eq] using h

private theorem measurableSet_projective_pins {F : Set ℝ} (hF : MeasurableSet F) :
    MeasurableSet (projectiveRadialPin '' F) := by
  have heq : projectiveRadialPin '' F = projectiveRadialPinLine ∩
      (fun z : PlanePoint => z 1) ⁻¹' F := by
    ext z
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨projectiveRadialPin_mem_line h, by simpa [projectiveRadialPin] using hh⟩
    · rintro ⟨hz, hFz⟩
      refine ⟨z 1, hFz, ?_⟩
      change z 0 = 0 at hz
      ext j
      fin_cases j <;> simp [projectiveRadialPin, hz]
  rw [heq]
  exact projectiveRadialPinLine_isPlaneAffineLine.isClosed.measurableSet.inter
    (hF.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable)

private theorem compact_slope_bound {K : Set PlanePoint} (hK : IsCompact K) (q : ℝ≥0∞)
    {F : Set ℝ} (hF : MeasurableSet F) (hpos : 0 < dimH F)
    (hbad : ∀ h ∈ F, dimH (slopeInterceptImage h K) ≤ q) :
    min (min ((dimH K + dimH F) / 2) (dimH K)) 1 ≤ q := by
  obtain ⟨Y, hY, hdisj, hdim, hrad⟩ := exists_projectiveRadialTarget hK
  have hdX := projectiveRadialPin_isometry.dimH_image F
  have hXL : projectiveRadialPin '' F ⊆ projectiveRadialPinLine := by
    rintro _ ⟨h, _, rfl⟩
    exact projectiveRadialPin_mem_line h
  have hdiff : Y \ projectiveRadialPinLine = Y := by
    ext y
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, fun hL => Set.disjoint_left.mp hdisj hy hL⟩⟩
  have h := csornyeiStull_radial_collinear_of_thm61 (fun _ h0 h1 _ he => rw_thm_61 h0 h1 he)
    (measurableSet_projective_pins hF)
    hY.measurableSet (hpos.trans_eq hdX.symm) projectiveRadialPinLine_isPlaneAffineLine hXL
  rw [hdiff, hdim, hdX] at h
  refine h.trans (iSup₂_le ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact (hrad a).trans (hbad a ha)

private theorem slope_subcritical {Y : Set PlanePoint} (hY : MeasurableSet Y)
    {q u : ℝ} (hq : 0 ≤ q) (hqu : q < u) (huY : u ≤ (dimH Y).toReal) (hu1 : u ≤ 1) :
    dimH {h : ℝ | dimH (slopeInterceptImage h Y) < ENNReal.ofReal q} ≤
      ENNReal.ofReal (2 * u - (dimH Y).toReal) := by
  let A : Set ℝ := {h | dimH (slopeInterceptImage h Y) < ENNReal.ofReal q}
  change dimH A ≤ _
  by_contra! hA
  let a := (dimH A).toReal
  let d := (dimH Y).toReal
  have hApos : 0 < dimH A := bot_le.trans_lt hA
  have hreal : 2 * u - d < a := by
    rcases le_or_gt 0 (2*u-d) with hn | hn
    · exact (ENNReal.ofReal_lt_iff_lt_toReal hn (Real.dimH_ne_top A)).mp hA
    · exact hn.trans_le ENNReal.toReal_nonneg
  let b := max q (2 * q - a)
  have hb0 : 0 ≤ b := hq.trans (le_max_left ..)
  have hbd : b < d := max_lt (hqu.trans_le huY) (by linarith only [hreal, hqu])
  have hbY : ENNReal.ofReal b < dimH Y :=
    (ENNReal.ofReal_lt_iff_lt_toReal hb0 (Real.dimH_ne_top Y)).mpr hbd
  obtain ⟨K, hKY, hK, hKb⟩ := exists_compact_dimH_gt_of_analytic hY.analyticSet
    (t := Real.toNNReal b) hbY
  let F : Set ℝ := {h | dimH (slopeInterceptImage h K) < ENNReal.ofReal q}
  have hAF : A ⊆ F := fun h hh =>
    (dimH_mono (Set.image_mono hKY : slopeInterceptImage h K ⊆ slopeInterceptImage h Y)).trans_lt hh
  have hdAF := dimH_mono hAF
  have hF := compact_slope_bound hK (ENNReal.ofReal q)
    (measurableSet_compact_slope_sublevel hK _) (hApos.trans_le hdAF)
    (fun _ hf => le_of_lt hf)
  have hbK : b < (dimH K).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hb0 (Real.dimH_ne_top K)).mp hKb
  have hqK : ENNReal.ofReal q < dimH K :=
    (ENNReal.ofReal_le_ofReal (le_max_left q (2*q-a))).trans_lt hKb
  have hsum : ENNReal.ofReal q < (dimH K + dimH F) / 2 := by
    have haF : a ≤ (dimH F).toReal := ENNReal.toReal_mono (Real.dimH_ne_top F) hdAF
    have hhalf : q < ((dimH K).toReal + (dimH F).toReal) / 2 := by
      have h := (le_max_right q (2*q-a)).trans_lt hbK
      linarith only [h, haF]
    apply (ENNReal.ofReal_lt_iff_lt_toReal hq
      (ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨Real.dimH_ne_top K, Real.dimH_ne_top F⟩)
        (by norm_num))).mpr
    simpa only [ENNReal.toReal_div,
      ENNReal.toReal_add (Real.dimH_ne_top K) (Real.dimH_ne_top F), ENNReal.toReal_ofNat] using hhalf
  have hq1 : ENNReal.ofReal q < 1 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr (hqu.trans_le hu1)
  exact (not_lt_of_ge hF) (lt_min (lt_min hsum hqK) hq1)

/-- **Csörnyei–Stull, Theorem 1.4** (Ren–Wang). The exceptional set of unit
normals has Hausdorff dimension at most the positive part of
`2 * u - dimH Y`, including `u = min (dimH Y) 1`. -/
theorem csornyeiStull_orthogonal_exceptional {Y : Set PlanePoint} (hY : MeasurableSet Y)
    {u : ℝ} (hu : 0 ≤ u) (huY : u ≤ (dimH Y).toReal) (hu1 : u ≤ 1) :
    dimH {e : PlanePoint | e ∈ Metric.sphere 0 1 ∧
      dimH ((fun z : PlanePoint => inner ℝ e z) '' Y) < ENNReal.ofReal u} ≤
      ENNReal.ofReal (2 * u - (dimH Y).toReal) := by
  refine (dimH_orthogonalDirections_le_slopes Y _).trans ?_
  let Q := {q : ℚ // 0 ≤ q ∧ (q : ℝ) < u}
  let A (q : Q) : Set ℝ := {h | dimH (slopeInterceptImage h Y) < ENNReal.ofReal (q.val : ℝ)}
  have hcover : {h : ℝ | dimH (slopeInterceptImage h Y) < ENNReal.ofReal u} ⊆ ⋃ q, A q := by
    intro h hh
    obtain ⟨q, hq0, hq, hqu⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hh
    have hqu' : (q : ℝ) < u := by
      have hn : 0 ≤ (q : ℝ) := by exact_mod_cast hq0
      simpa only [ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal hu] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mpr hqu
    exact mem_iUnion.mpr ⟨⟨q, hq0, hqu'⟩, hq⟩
  refine (dimH_mono hcover).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun q => slope_subcritical hY (by exact_mod_cast q.property.1) q.property.2 huY hu1

end

end Kolmogorov.PointToSet
