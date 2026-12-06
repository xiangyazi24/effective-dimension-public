/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmPlateGeometry
import EffectiveDimension.Distance.ShmLemmaB3
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Shmerkin, Appendix B: widening an affine neighbourhood preserves membership. -/
theorem shmPlaneTube_mono {d : ℕ} (p : V[d]) (U : Submodule ℝ V[d]) {r s : ℝ}
    (h : r ≤ s) : shmPlaneTube p U r ⊆ shmPlaneTube p U s := by
  rintro y ⟨u, hu, hy⟩
  exact ⟨u, hu, hy.trans_le h⟩

/-- Shmerkin, Appendix B: affine neighbourhoods are measurable. -/
theorem shmPlaneTube_measurable {d : ℕ} (p : V[d]) (U : Submodule ℝ V[d]) (r : ℝ) :
    MeasurableSet (shmPlaneTube p U r) :=
  (isOpen_shmPlaneTube p U r).measurableSet

/-- Shmerkin, Appendix B: the projection and axis-witness descriptions agree. -/
theorem shmPlaneTube_iff {d : ℕ} (p y : V[d]) (U : Submodule ℝ V[d]) (r : ℝ) :
    y ∈ shmPlaneTube p U r ↔ ‖Uᗮ.starProjection (y - p)‖ < r := by
  constructor
  · rintro ⟨u, hu, h⟩
    have hzero : Uᗮ.starProjection u = 0 := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hu, sub_self]
    have heq : Uᗮ.starProjection (y - p) = Uᗮ.starProjection (y - (p + u)) := by
      rw [show y - (p + u) = y - p - u by abel]
      simp only [map_sub, hzero, sub_zero]
    rw [heq]
    exact (Uᗮ.norm_starProjection_apply_le _).trans_lt h
  · intro hy
    refine ⟨U.starProjection (y - p), U.starProjection_apply_mem _, ?_⟩
    rw [show y - (p + U.starProjection (y - p)) = (y - p) - U.starProjection (y - p) by abel,
      ← Submodule.starProjection_orthogonal_val]
    exact hy

/-- Shmerkin, Appendix B: the directed gap is equivalently a homogeneous projection bound. -/
theorem shmGapLE_iff_projection {d : ℕ} {U W : Submodule ℝ V[d]} {s : ℝ}
    (hs : 0 ≤ s) :
    shmGapLE U W s ↔ ∀ u ∈ U, ‖Wᗮ.starProjection u‖ ≤ s * ‖u‖ := by
  constructor
  · intro hg u hu
    by_cases h : u = 0
    · simp [h]
    have hn : 0 < ‖u‖ := norm_pos_iff.2 h
    let v := ‖u‖⁻¹ • u
    have hv : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    obtain ⟨w, hw, hd⟩ := hg v (U.smul_mem _ hu) hv.le
    have hw0 : Wᗮ.starProjection w = 0 := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hw, sub_self]
    have hb : ‖Wᗮ.starProjection v‖ ≤ s := by
      have hh := Wᗮ.norm_starProjection_apply_le (v - w)
      rw [map_sub, hw0, sub_zero] at hh
      exact hh.trans hd
    have he : u = ‖u‖ • v := by
      dsimp [v]
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    calc
      ‖Wᗮ.starProjection u‖ = ‖u‖ * ‖Wᗮ.starProjection v‖ := by
        conv_lhs => rw [he, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn.le]
      _ ≤ s * ‖u‖ := by nlinarith [mul_le_mul_of_nonneg_left hb hn.le]
  · intro hg u hu hn
    refine ⟨W.starProjection u, W.starProjection_apply_mem _, ?_⟩
    rw [← Submodule.starProjection_orthogonal_val]
    exact (hg u hu).trans (by simpa using mul_le_mul_of_nonneg_left hn hs)

/-- Shmerkin, Lemma B.3: the library's clipped transfer estimate, expressed using affine neighbourhoods. -/
theorem shmPlaneTube_transfer {d : ℕ} {p q z : V[d]} {U W : Submodule ℝ V[d]}
    {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hg : shmGapLE U W s)
    (hz : z ∈ shmPlaneTube p U r ∩ shmPlaneTube q W r) (hzB : ‖z‖ ≤ 1) :
    shmPlaneTube p U r ∩ closedBall 0 1 ⊆ shmPlaneTube q W (3 * r + 4 * s) := by
  have hB : z ∈ closedBall 0 1 := mem_closedBall_zero_iff.2 hzB
  have h : (shmPlate p U r ∩ shmPlate q W r).Nonempty :=
    ⟨z, ⟨hz.1, hB⟩, ⟨hz.2, hB⟩⟩
  intro y hy
  exact (shmPlate_transfer hr hr1 hs hg h hy).1

/-- Shmerkin, Lemma B.3: two transverse k-plates have intersection
contained in a single lower-dimensional plate. -/
theorem shmPlaneTube_transverse_intersection {d k : ℕ} {p q : V[d]}
    {U W : Submodule ℝ V[d]} (hU : Module.finrank ℝ U = k)
    {s r : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hr : 0 < r)
    (hgap : ¬ shmGapLE U W s) :
    ∃ (q' : V[d]) (L : Submodule ℝ V[d]), Module.finrank ℝ L = k - 1 ∧
      shmPlaneTube p U r ∩ shmPlaneTube q W r ⊆ shmPlaneTube q' L (3 * r / s) := by
  rw [shmGapLE_iff_projection hs.le] at hgap
  push Not at hgap
  obtain ⟨v, hv, hvbig⟩ := hgap
  have hv0 : ‖v‖ ≠ 0 := by
    intro h
    have he : v = 0 := norm_eq_zero.mp h
    simp [he] at hvbig
  let u : V[d] := ‖v‖⁻¹ • v
  have hu : u ∈ U := U.smul_mem _ hv
  have hun : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hv0]
  have hubig : s < ‖Wᗮ.starProjection u‖ := by
    dsimp only [u]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_eq_div, lt_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) hv0.symm)]
    exact hvbig
  let w := Wᗮ.starProjection u
  have hwn : 0 < ‖w‖ := hs.trans hubig
  let n := ‖w‖⁻¹ • w
  have hn : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hwn.ne']
  have hnW : n ∈ Wᗮ := Wᗮ.smul_mem _ (Wᗮ.starProjection_apply_mem _)
  let f : V[d] →L[ℝ] ℝ := innerSL ℝ n
  have hf : ‖f‖ = 1 := by dsimp only [f]; rw [innerSL_apply_norm, hn]
  have hzero : ∀ z ∈ W, f z = 0 := by
    intro z hz
    exact (Submodule.mem_orthogonal' _ _).1 hnW z hz
  have hfu : f u = ‖w‖ := by
    have he : u = W.starProjection u + w := by
      dsimp only [w]
      rw [Submodule.starProjection_orthogonal_val]
      abel
    have hw : f w = ‖w‖ := by
      dsimp only [f, n]
      rw [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hwn.ne']
    nth_rw 1 [he]
    rw [map_add, hzero _ (W.starProjection_apply_mem _), zero_add, hw]
  have hfs : s < f u := hfu.symm ▸ hubig
  let g : U →ₗ[ℝ] ℝ := f.toLinearMap.comp U.subtype
  let L := (LinearMap.ker g).map U.subtype
  have hl : Module.finrank ℝ L = k - 1 := by
    have hg : Function.Surjective g := by
      intro t
      refine ⟨(t / f u) • (⟨u, hu⟩ : U), ?_⟩
      change f ((t / f u) • u) = t
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hs.trans hfs).ne']
    have hd := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, Module.finrank_self, hU] at hd
    have hm := (Submodule.equivMapOfInjective U.subtype U.subtype_injective
      (LinearMap.ker g)).finrank_eq
    change Module.finrank ℝ (LinearMap.ker g) = Module.finrank ℝ L at hm
    omega
  let q' := p + ((f q - f p) / f u) • u
  refine ⟨q', L, hl, ?_⟩
  intro y hy
  obtain ⟨a, ha, hya⟩ := hy.1
  obtain ⟨b, hb, hyb⟩ := hy.2
  have hbound : ∀ z : V[d], |f z| ≤ ‖z‖ := by
    intro z
    simpa [Real.norm_eq_abs, hf] using f.le_opNorm z
  have hA : |f (p + a) - f q| < 2 * r := by
    have he : f (p + a) - f q = f (y - (q + b)) - f (y - (p + a)) := by
      simp [map_sub, map_add, hzero b hb]
    rw [he]
    have ht0 := norm_sub_le (f (y - (q + b))) (f (y - (p + a)))
    simp only [Real.norm_eq_abs] at ht0
    linarith [hbound (y - (q + b)), hbound (y - (p + a))]
  let t := (f (p + a) - f q) / f u
  let a' := a - (f a / f u) • u
  have ha' : a' ∈ L := by
    have ham : a' ∈ U := U.sub_mem ha (U.smul_mem _ hu)
    refine Submodule.mem_map.2 ⟨⟨a', ham⟩, ?_, rfl⟩
    change f a' = 0
    dsimp only [a']
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hs.trans hfs).ne', sub_self]
  refine ⟨a', ha', ?_⟩
  have he : y - (q' + a') = y - (p + a) + t • u := by
    have hcoef : (f q - f p) / f u - f a / f u = -t := by
      dsimp only [t]
      rw [map_add]
      ring
    dsimp [q', a']
    rw [show p + ((f q - f p) / f u) • u + (a - (f a / f u) • u) =
      p + a + (((f q - f p) / f u) • u - (f a / f u) • u) by abel,
      ← sub_smul, hcoef, neg_smul]
    abel
  rw [he]
  have ht : |t| < 2 * r / s := by
    dsimp only [t]
    rw [abs_div, abs_of_pos (hs.trans hfs)]
    exact (div_lt_div_of_pos_right hA (hs.trans hfs)).trans_le
      (div_le_div_of_nonneg_left (by positivity) hs hfs.le)
  have htu : ‖t • u‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hun, mul_one]
  have hrs : r ≤ r / s := (le_div_iff₀ hs).2 (by nlinarith)
  have htriangle := norm_add_le (y - (p + a)) (t • u)
  rw [htu] at htriangle
  have heq : 3 * r / s = r / s + 2 * r / s := by ring
  rw [heq]
  linarith

end Kolmogorov.PointToSet
