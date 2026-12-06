/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37Plane
import EffectiveDimension.Projections.OSWThinLines

/-!
# Orponen–Shmerkin, Proposition 3.7: moving the measures into the unit square

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Proposition 3.7 (text l. 885–895). Proposition 3.6
is formalised (`os_prop_36_poly`) for measures supported in `[0,1)²`; the measures `ρᵢ` of Proposition 3.7 live
in `[−3, 3]²`. The homothety `box3Hom y = (y + (3,3))/7` maps `[−3,3]²` into `[0, 6/7]²`.

* `oswPairSetting_box3`: Frostman bounds and separated supports give `OSWPairSetting` for the images;
* `map_box3Hom_tube_le`: tube bounds move to the images;
* `OSWThin.of_map_box3Hom`: thin tubes of the images come back to `ρᵢ` with the same constants.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

/-- The corner `(−3, −3)`. -/
noncomputable def box3Corner : PlanePoint := pt2 (-3) (-3)

/-- The homothety `y ↦ (y − (−3,−3))/7`. -/
noncomputable def box3Hom : PlanePoint → PlanePoint := oswHom box3Corner 7

/-- Its inverse `p ↦ (−3,−3) + 7p`. -/
noncomputable def box3Inv (p : PlanePoint) : PlanePoint := box3Corner + (7 : ℝ) • p

/-- The box `[−3, 3]²`. -/
def box3 : Set PlanePoint := {p | |p.ofLp 0| ≤ 3 ∧ |p.ofLp 1| ≤ 3}

theorem measurable_box3Hom : Measurable box3Hom := measurable_oswHom _ _

theorem measurable_box3Inv : Measurable box3Inv := by unfold box3Inv; fun_prop

theorem box3Inv_box3Hom (y : PlanePoint) : box3Inv (box3Hom y) = y :=
  oswHom_inv (by norm_num) y

theorem box3Hom_ofLp (y : PlanePoint) (i : Fin 2) :
    (box3Hom y).ofLp i = 7⁻¹ * (y.ofLp i - box3Corner.ofLp i) := by
  simp [box3Hom, oswHom]

theorem box3Hom_mem_unitSq {y : PlanePoint} (hy : y ∈ box3) : box3Hom y ∈ oswUnitSq := by
  obtain ⟨h0, h1⟩ := hy
  rw [abs_le] at h0 h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [box3Hom_ofLp]
    simp only [box3Corner, pt2_ofLp_zero, pt2_ofLp_one]
    linarith

theorem norm_box3Inv_sub (x y : PlanePoint) : ‖box3Inv y - box3Inv x‖ = 7 * ‖y - x‖ := by
  rw [box3Inv, box3Inv, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 7)]

/-- The image support set. -/
def box3Set (X₀ : Set PlanePoint) : Set PlanePoint := oswUnitSq ∩ box3Inv ⁻¹' X₀

theorem measurableSet_box3Set {X₀ : Set PlanePoint} (h : MeasurableSet X₀) : MeasurableSet (box3Set X₀) :=
  measurableSet_oswUnitSq.inter (measurable_box3Inv h)

theorem map_box3Hom_compl_null {μ : Measure PlanePoint} {X₀ : Set PlanePoint} (hX₀ : MeasurableSet X₀)
    (hXb : X₀ ⊆ box3) (hμ : μ X₀ᶜ = 0) : (μ.map box3Hom) (box3Set X₀)ᶜ = 0 := by
  rw [Measure.map_apply measurable_box3Hom (measurableSet_box3Set hX₀).compl]
  refine measure_mono_null (fun y hy hyX => hy ⟨box3Hom_mem_unitSq (hXb hyX), ?_⟩) hμ
  show box3Inv (box3Hom y) ∈ X₀
  rw [box3Inv_box3Hom]; exact hyX

theorem map_box3Hom_ball_le {μ : Measure PlanePoint} {s M : ℝ}
    (hμ : ∀ z r, 0 < r → μ (ball z r) ≤ ENNReal.ofReal (M * r ^ s)) (z : PlanePoint) {r : ℝ} (hr : 0 < r) :
    (μ.map box3Hom) (ball z r) ≤ ENNReal.ofReal (M * 7 ^ s * r ^ s) := by
  rw [Measure.map_apply measurable_box3Hom measurableSet_ball, box3Hom,
    preimage_oswHom_ball (by norm_num) z r]
  refine (hμ _ _ (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]

/-- **The setting of Proposition 3.6** for the images of measures on `[−3, 3]²` with separated supports. -/
theorem oswPairSetting_box3 {μ ν : Measure PlanePoint} {X₀ Y₀ : Set PlanePoint} {s M d : ℝ}
    (hX₀ : MeasurableSet X₀) (hY₀ : MeasurableSet Y₀) (hXb : X₀ ⊆ box3) (hYb : Y₀ ⊆ box3)
    (hμX : μ X₀ᶜ = 0) (hνY : ν Y₀ᶜ = 0) (hd : 0 < d) (hsep : ∀ x ∈ X₀, ∀ y ∈ Y₀, d ≤ ‖y - x‖)
    (hs : 0 < s) (hμ : ∀ z r, 0 < r → μ (ball z r) ≤ ENNReal.ofReal (M * r ^ s))
    (hν : ∀ z r, 0 < r → ν (ball z r) ≤ ENNReal.ofReal (M * r ^ s)) :
    OSWPairSetting (μ.map box3Hom) (ν.map box3Hom) (box3Set X₀) (box3Set Y₀) s
      (max (max 1 (M * 7 ^ s)) (7 / d)) := by
  set C := max (max 1 (M * 7 ^ s)) (7 / d)
  have hC1 : M * 7 ^ s ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hfr : ∀ (ρ : Measure PlanePoint), (∀ z r, 0 < r → ρ (ball z r) ≤ ENNReal.ofReal (M * r ^ s)) →
      ∀ z r, 0 < r → (ρ.map box3Hom) (ball z r) ≤ ENNReal.ofReal (C * r ^ s) := fun ρ hρ z r hr =>
    (map_box3Hom_ball_le hρ z hr).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC1 (by positivity)))
  refine ⟨measurableSet_box3Set hX₀, measurableSet_box3Set hY₀, inter_subset_left, inter_subset_left,
    map_box3Hom_compl_null hX₀ hXb hμX, map_box3Hom_compl_null hY₀ hYb hνY, ?_, hfr μ hμ, hfr ν hν,
    (le_max_left _ _).trans (le_max_left _ _), hs⟩
  intro x hx y hy
  have h1 := hsep _ hx.2 _ hy.2
  rw [norm_box3Inv_sub] at h1
  have hC : 7 / d ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  rw [div_le_iff₀ hCpos]
  rw [div_le_iff₀ hd] at hC
  nlinarith [norm_nonneg (y - x)]

/-- Tube bounds move to the image. -/
theorem map_box3Hom_tube_le {ρ : Measure PlanePoint} {K u : ℝ}
    (hρ : ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r → ρ (pinLineTube x e r) ≤ ENNReal.ofReal (K * r ^ u))
    (x e : PlanePoint) (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    (ρ.map box3Hom) (pinLineTube x e r) ≤ ENNReal.ofReal (K * 7 ^ u * r ^ u) := by
  rw [Measure.map_apply measurable_box3Hom (measurableSet_pinLineTube' x e r), box3Hom,
    preimage_oswHom_pinLineTube (by norm_num) he x r]
  refine (hρ _ e he _ (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]

/-- **Thin tubes come back** from the images with the same constants. -/
theorem OSWThin.of_map_box3Hom {μ ν : Measure PlanePoint} [SFinite μ] [SFinite ν] {σ K c : ℝ}
    (h : OSWThin (μ.map box3Hom) (ν.map box3Hom) σ K c) (hσ : 0 ≤ σ) (hK : 0 ≤ K) :
    OSWThin μ ν σ K c := by
  obtain ⟨G', hG', hm, hb⟩ := h
  have hpm : Measurable (Prod.map box3Hom box3Hom) := measurable_box3Hom.prodMap measurable_box3Hom
  refine ⟨Prod.map box3Hom box3Hom ⁻¹' G', hpm hG', ?_, fun x e he r hr => ?_⟩
  · rw [← Measure.map_apply hpm hG', ← Measure.map_prod_map _ _ measurable_box3Hom measurable_box3Hom]
    exact hm
  · have htube : pinLineTube x e r = box3Hom ⁻¹' pinLineTube (box3Hom x) e (r / 7) := by
      rw [box3Hom, preimage_oswHom_pinLineTube (by norm_num) he, ← box3Hom, ← box3Inv,
        box3Inv_box3Hom, mul_div_cancel₀ r (by norm_num : (7 : ℝ) ≠ 0)]
    have hsec : Prod.mk x ⁻¹' (Prod.map box3Hom box3Hom ⁻¹' G') =
        box3Hom ⁻¹' (Prod.mk (box3Hom x) ⁻¹' G') := rfl
    rw [htube, hsec, ← preimage_inter, ← Measure.map_apply measurable_box3Hom
      ((measurableSet_pinLineTube' _ _ _).inter (measurable_prodMk_left hG'))]
    refine (hb _ e he _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith

end Kolmogorov.PointToSet
