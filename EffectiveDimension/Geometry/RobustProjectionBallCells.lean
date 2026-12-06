/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionEmptySet
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unions of radius-`δ` balls and their grid cells

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, Section 5 (Proposition 5.2 and the
proof of Theorem 1.3).

A finite union `E` of closed planar balls of radius `δ` is discretised by one *centre per occupied
grid square* of side `δ/2` (not by all squares meeting `E`).  With `P` the set of occupied squares
and `c_p` the chosen centre of `p ∈ P`:

* the squares of `P` lie in `E`, and `E` lies in the union of the balls `B(c_p, 2δ)`, so the area
  of `E` is between `(δ/2)² |P|` and `16 δ² |P|`;
* `E` is covered by `25 |P|` balls of radius `δ`;
* an arbitrary `G ⊆ E` is represented by the squares `p` with `G ∩ B(c_p, 2δ) ≠ ∅`: their number
  bounds `|G|` from below, and their projections lie in the `4δ`-neighbourhood of the projection
  of `G`;
* the non-concentration condition of a `(δ, β, K)`-set passes to the squares of `P`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- The `δ`-covering number: the least number of closed balls of radius `δ` covering `A`
(`0` if `A` cannot be covered by finitely many balls). -/
noncomputable def oswCoveringNumber {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (A : Set X) : ℕ :=
  sInf {n : ℕ | ∃ s : Finset X, s.card = n ∧ A ⊆ ⋃ c ∈ s, closedBall c δ}

theorem oswCoveringNumber_le {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {A : Set X}
    (s : Finset X) (h : A ⊆ ⋃ c ∈ s, closedBall c δ) : oswCoveringNumber δ A ≤ s.card :=
  Nat.sInf_le ⟨s, rfl, h⟩

theorem exists_cover_card_eq {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {A : Set X}
    (h : ∃ s : Finset X, A ⊆ ⋃ c ∈ s, closedBall c δ) :
    ∃ s : Finset X, s.card = oswCoveringNumber δ A ∧ A ⊆ ⋃ c ∈ s, closedBall c δ := by
  obtain ⟨s, hs⟩ := h
  exact Nat.sInf_mem (s := {n : ℕ | ∃ s : Finset X, s.card = n ∧ A ⊆ ⋃ c ∈ s, closedBall c δ})
    ⟨s.card, s, rfl, hs⟩

/-! ### The plane as a pair of coordinates -/

/-- The Euclidean plane as a pair of real coordinates. -/
noncomputable def planePair : (ℝ × ℝ) ≃ᵐ PlanePoint :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem planePair_preserving : MeasurePreserving planePair volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

theorem planePair_zero (z : ℝ × ℝ) : planePair z 0 = z.1 := rfl

theorem planePair_one (z : ℝ × ℝ) : planePair z 1 = z.2 := rfl

theorem planePair_coords (x : PlanePoint) : planePair (x 0, x 1) = x := by
  ext i
  fin_cases i
  · rfl
  · rfl

theorem volume_planePair_image (T : Set (ℝ × ℝ)) : volume (planePair '' T) = volume T := by
  have h := planePair_preserving.measure_preimage_equiv (planePair '' T)
  rw [(EquivLike.injective planePair).preimage_image] at h
  exact h.symm

theorem plane_norm_sq (x : PlanePoint) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem plane_dist_sq (x y : PlanePoint) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, plane_norm_sq]
  simp

theorem abs_le_of_sq_le' {a d : ℝ} (hd : 0 ≤ d) (h : a ^ 2 ≤ d ^ 2) : |a| ≤ d :=
  calc |a| = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
    _ ≤ Real.sqrt (d ^ 2) := Real.sqrt_le_sqrt h
    _ = d := Real.sqrt_sq hd

theorem le_of_sq_le' {a d : ℝ} (hd : 0 ≤ d) (h : a ^ 2 ≤ d ^ 2) : a ≤ d :=
  (le_abs_self a).trans (abs_le_of_sq_le' hd h)

theorem abs_coord0_le_dist (x y : PlanePoint) : |x 0 - y 0| ≤ dist x y :=
  abs_le_of_sq_le' dist_nonneg (by rw [plane_dist_sq]; nlinarith [sq_nonneg (x 1 - y 1)])

theorem abs_coord1_le_dist (x y : PlanePoint) : |x 1 - y 1| ≤ dist x y :=
  abs_le_of_sq_le' dist_nonneg (by rw [plane_dist_sq]; nlinarith [sq_nonneg (x 0 - y 0)])

theorem projectionScalar_eq (e z : PlanePoint) : projectionScalar e z = e 0 * z 0 + e 1 * z 1 := by
  simp [projectionScalar, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem projectionImage_planePair (θ : PlanePoint) (X : Set (ℝ × ℝ)) :
    projectionImage θ (planePair '' X) = linForm (θ 0, θ 1) '' X := by
  unfold projectionImage
  rw [← Set.image_comp]
  refine Set.image_congr fun z _ => ?_
  simp [Function.comp, projectionScalar_eq, linForm, planePair_zero, planePair_one]

theorem volume_closedBall_plane_le (c : PlanePoint) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall c r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  have hsub : closedBall c r ⊆
      planePair '' (Icc (c 0 - r) (c 0 + r) ×ˢ Icc (c 1 - r) (c 1 + r)) := by
    intro x hx
    rw [mem_closedBall] at hx
    have h0 := abs_coord0_le_dist x c
    have h1 := abs_coord1_le_dist x c
    rw [abs_le] at h0 h1
    exact ⟨(x 0, x 1), ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
      ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩, planePair_coords x⟩
  calc volume (closedBall c r)
      ≤ volume (planePair '' (Icc (c 0 - r) (c 0 + r) ×ˢ Icc (c 1 - r) (c 1 + r))) :=
        measure_mono hsub
    _ = volume (Icc (c 0 - r) (c 0 + r) ×ˢ Icc (c 1 - r) (c 1 + r)) := volume_planePair_image _
    _ = ENNReal.ofReal (4 * r ^ 2) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

/-! ### Grid squares of side `δ / 2` -/

/-- The grid square (of side `w`) containing a point. -/
noncomputable def cellOf (w : ℝ) (x : PlanePoint) : ℤ × ℤ := (⌊x 0 / w⌋, ⌊x 1 / w⌋)

theorem mem_cell2_cellOf {w : ℝ} (hw : 0 < w) (x : PlanePoint) :
    (x 0, x 1) ∈ cell2 w (cellOf w x) :=
  ⟨mem_cellIcc_floor hw _, mem_cellIcc_floor hw _⟩

theorem abs_sub_le_of_mem_cellIcc {w y y' : ℝ} {k : ℤ} (h : y ∈ cellIcc w k)
    (h' : y' ∈ cellIcc w k) : |y - y'| ≤ w := by
  simp only [cellIcc, mem_Icc] at h h'
  have e : ((k : ℝ) + 1) * w = k * w + w := by ring
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

variable {s : Finset PlanePoint} {δ : ℝ}

/-- The finite union of closed balls of radius `δ` about the points of `s`. -/
def ballUnionOf (s : Finset PlanePoint) (δ : ℝ) : Set PlanePoint := ⋃ c ∈ s, closedBall c δ

/-- The squares of side `δ / 2` containing a centre of `s`. -/
noncomputable def ballCells (s : Finset PlanePoint) (δ : ℝ) : Finset (ℤ × ℤ) :=
  s.image (cellOf (δ / 2))

theorem mem_ballCells {p : ℤ × ℤ} : p ∈ ballCells s δ ↔ ∃ c ∈ s, cellOf (δ / 2) c = p :=
  Finset.mem_image

open Classical in
/-- The chosen centre of an occupied square. -/
noncomputable def cellCentre (s : Finset PlanePoint) (δ : ℝ) (p : ℤ × ℤ) : PlanePoint :=
  if h : ∃ c ∈ s, cellOf (δ / 2) c = p then h.choose else 0

theorem cellCentre_spec {p : ℤ × ℤ} (hp : p ∈ ballCells s δ) :
    cellCentre s δ p ∈ s ∧ cellOf (δ / 2) (cellCentre s δ p) = p := by
  have h := mem_ballCells.1 hp
  simp only [cellCentre, h, ↓reduceDIte]
  exact h.choose_spec

theorem cellCentre_mem (hδ : 0 ≤ δ) {p : ℤ × ℤ} (hp : p ∈ ballCells s δ) :
    cellCentre s δ p ∈ ballUnionOf s δ := by
  obtain ⟨h1, _⟩ := cellCentre_spec hp
  exact mem_iUnion₂.2 ⟨_, h1, mem_closedBall_self hδ⟩

theorem dist_cellCentre_le (hδ : 0 < δ) {p : ℤ × ℤ} (hp : p ∈ ballCells s δ) {x : PlanePoint}
    (hx : (x 0, x 1) ∈ cell2 (δ / 2) p) : dist x (cellCentre s δ p) ≤ δ := by
  obtain ⟨_, h2⟩ := cellCentre_spec hp
  have hc := mem_cell2_cellOf (half_pos hδ) (cellCentre s δ p)
  rw [h2] at hc
  have e0 := abs_sub_le_of_mem_cellIcc hx.1 hc.1
  have e1 := abs_sub_le_of_mem_cellIcc hx.2 hc.2
  have a0 : (x 0 - cellCentre s δ p 0) ^ 2 ≤ (δ / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e0 2
  have a1 : (x 1 - cellCentre s δ p 1) ^ 2 ≤ (δ / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
  apply le_of_sq_le' hδ.le
  rw [plane_dist_sq]
  nlinarith [a0, a1, sq_nonneg δ]

theorem planeCells_subset (hδ : 0 < δ) :
    planePair '' cellUnion2 (δ / 2) (ballCells s δ) ⊆ ballUnionOf s δ := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, hzp⟩ := mem_cellUnion2.1 hz
  have h := dist_cellCentre_le hδ hp (x := planePair z) hzp
  obtain ⟨h1, _⟩ := cellCentre_spec hp
  exact mem_iUnion₂.2 ⟨_, h1, mem_closedBall.2 h⟩

theorem ballUnionOf_subset (hδ : 0 < δ) :
    ballUnionOf s δ ⊆ ⋃ p ∈ ballCells s δ, closedBall (cellCentre s δ p) (2 * δ) := by
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  have hp : cellOf (δ / 2) c ∈ ballCells s δ := mem_ballCells.2 ⟨c, hc, rfl⟩
  have h1 := dist_cellCentre_le hδ hp (x := c) (mem_cell2_cellOf (half_pos hδ) c)
  refine mem_iUnion₂.2 ⟨_, hp, mem_closedBall.2 ?_⟩
  have := mem_closedBall.1 hyc
  have := dist_triangle y c (cellCentre s δ (cellOf (δ / 2) c))
  linarith

theorem volume_biUnion_balls_le (hδ : 0 < δ) (H : Finset (ℤ × ℤ)) (f : ℤ × ℤ → PlanePoint) :
    volume (⋃ p ∈ H, closedBall (f p) (2 * δ)) ≤ ENNReal.ofReal (16 * δ ^ 2 * H.card) := by
  calc volume (⋃ p ∈ H, closedBall (f p) (2 * δ))
      ≤ ∑ p ∈ H, volume (closedBall (f p) (2 * δ)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ H, ENNReal.ofReal (16 * δ ^ 2) := Finset.sum_le_sum fun p _ => by
        refine (volume_closedBall_plane_le _ (by linarith)).trans (le_of_eq ?_)
        congr 1; ring
    _ = ENNReal.ofReal (16 * δ ^ 2 * H.card) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 16 * δ ^ 2 by positivity),
          ENNReal.ofReal_natCast, mul_comm]

theorem volume_ballUnionOf_le (hδ : 0 < δ) :
    volume (ballUnionOf s δ) ≤ ENNReal.ofReal (16 * δ ^ 2 * (ballCells s δ).card) :=
  (measure_mono (ballUnionOf_subset hδ)).trans (volume_biUnion_balls_le hδ _ _)

theorem volume_cells_le (hδ : 0 < δ) :
    ENNReal.ofReal ((δ / 2) ^ 2 * (ballCells s δ).card) ≤ volume (ballUnionOf s δ) := by
  rw [← volume_cellUnion2 (half_pos hδ), ← volume_planePair_image]
  exact measure_mono (planeCells_subset hδ)

/-! ### Covering by balls of radius `δ` -/

/-- The centre of the grid square `q` of side `δ / 2`. -/
noncomputable def gridCentre (δ : ℝ) (q : ℤ × ℤ) : PlanePoint :=
  planePair ((q.1 : ℝ) * (δ / 2) + δ / 4, (q.2 : ℝ) * (δ / 2) + δ / 4)

theorem gridCentre_zero (q : ℤ × ℤ) : gridCentre δ q 0 = (q.1 : ℝ) * (δ / 2) + δ / 4 := rfl

theorem gridCentre_one (q : ℤ × ℤ) : gridCentre δ q 1 = (q.2 : ℝ) * (δ / 2) + δ / 4 := rfl

theorem floor_div_sub_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) (hab : |a - b| ≤ δ) :
    -2 ≤ ⌊a / (δ / 2)⌋ - ⌊b / (δ / 2)⌋ ∧ ⌊a / (δ / 2)⌋ - ⌊b / (δ / 2)⌋ ≤ 2 := by
  have hw := half_pos hδ
  have ha1 := Int.floor_le (a / (δ / 2))
  have ha2 := Int.lt_floor_add_one (a / (δ / 2))
  have hb1 := Int.floor_le (b / (δ / 2))
  have hb2 := Int.lt_floor_add_one (b / (δ / 2))
  have hd : |a / (δ / 2) - b / (δ / 2)| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    linarith
  rw [abs_le] at hd
  have h3 : (⌊a / (δ / 2)⌋ : ℝ) < ⌊b / (δ / 2)⌋ + 3 := by linarith
  have h4 : (⌊b / (δ / 2)⌋ : ℝ) < ⌊a / (δ / 2)⌋ + 3 := by linarith
  have h3' : ⌊a / (δ / 2)⌋ < ⌊b / (δ / 2)⌋ + 3 := by exact_mod_cast h3
  have h4' : ⌊b / (δ / 2)⌋ < ⌊a / (δ / 2)⌋ + 3 := by exact_mod_cast h4
  omega

/-- A union of `δ`-balls with `|P|` occupied squares is covered by `25 |P|` balls of radius `δ`. -/
theorem covering_ballUnionOf_le (hδ : 0 < δ) :
    oswCoveringNumber δ (ballUnionOf s δ) ≤ 25 * (ballCells s δ).card := by
  classical
  have hw := half_pos hδ
  let T : Finset PlanePoint := (ballCells s δ).biUnion fun p =>
    (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).image
      fun d => gridCentre δ (p.1 + d.1, p.2 + d.2)
  have hT : T.card ≤ (ballCells s δ).card * 25 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun p _ => ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    simp
  refine (oswCoveringNumber_le T ?_).trans (by omega)
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  have hdc := mem_closedBall.1 hyc
  have hpm : cellOf (δ / 2) c ∈ ballCells s δ := mem_ballCells.2 ⟨c, hc, rfl⟩
  have d0 := floor_div_sub_le hδ (y 0) (c 0) ((abs_coord0_le_dist y c).trans hdc)
  have d1 := floor_div_sub_le hδ (y 1) (c 1) ((abs_coord1_le_dist y c).trans hdc)
  have hqmem : gridCentre δ (cellOf (δ / 2) y) ∈ T := by
    refine Finset.mem_biUnion.2 ⟨cellOf (δ / 2) c, hpm, Finset.mem_image.2
      ⟨((cellOf (δ / 2) y).1 - (cellOf (δ / 2) c).1, (cellOf (δ / 2) y).2 - (cellOf (δ / 2) c).2),
        ?_, ?_⟩⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨d0.1, d0.2⟩, ⟨d1.1, d1.2⟩⟩
    · have : ((cellOf (δ / 2) c).1 + ((cellOf (δ / 2) y).1 - (cellOf (δ / 2) c).1),
          (cellOf (δ / 2) c).2 + ((cellOf (δ / 2) y).2 - (cellOf (δ / 2) c).2)) =
          cellOf (δ / 2) y := by
        ext <;> simp
      rw [this]
  have hyq := mem_cell2_cellOf hw y
  refine mem_iUnion₂.2 ⟨_, hqmem, mem_closedBall.2 ?_⟩
  apply le_of_sq_le' hδ.le
  rw [plane_dist_sq, gridCentre_zero, gridCentre_one]
  have h0 := hyq.1
  have h1 := hyq.2
  simp only [cellIcc, mem_Icc] at h0 h1
  have e0 : |y 0 - (((cellOf (δ / 2) y).1 : ℝ) * (δ / 2) + δ / 4)| ≤ δ / 4 := by
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
  have e1 : |y 1 - (((cellOf (δ / 2) y).2 : ℝ) * (δ / 2) + δ / 4)| ≤ δ / 4 := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have a0 := pow_le_pow_left₀ (abs_nonneg _) e0 2
  have a1 := pow_le_pow_left₀ (abs_nonneg _) e1 2
  rw [sq_abs] at a0 a1
  nlinarith [a0, a1, sq_nonneg δ]

/-! ### Squares attached to a subset -/

open Classical in
/-- The squares of `P` whose centre has a point of `G` within `2δ`. -/
noncomputable def assocCells (s : Finset PlanePoint) (δ : ℝ) (G : Set PlanePoint) :
    Finset (ℤ × ℤ) :=
  (ballCells s δ).filter fun p => (G ∩ closedBall (cellCentre s δ p) (2 * δ)).Nonempty

theorem mem_assocCells {G : Set PlanePoint} {p : ℤ × ℤ} :
    p ∈ assocCells s δ G ↔
      p ∈ ballCells s δ ∧ (G ∩ closedBall (cellCentre s δ p) (2 * δ)).Nonempty := by
  classical
  simp only [assocCells, Finset.mem_filter]

theorem assocCells_subset (G : Set PlanePoint) : assocCells s δ G ⊆ ballCells s δ :=
  fun _ hp => (mem_assocCells.1 hp).1

/-- The area of a subset of a ball union is at most `16 δ²` times its number of squares. -/
theorem volume_le_assocCells (hδ : 0 < δ) {G : Set PlanePoint} (hG : G ⊆ ballUnionOf s δ) :
    volume G ≤ ENNReal.ofReal (16 * δ ^ 2 * (assocCells s δ G).card) := by
  have hsub : G ⊆ ⋃ p ∈ assocCells s δ G, closedBall (cellCentre s δ p) (2 * δ) := by
    intro g hg
    obtain ⟨p, hp, hgp⟩ := mem_iUnion₂.1 (ballUnionOf_subset hδ (hG hg))
    exact mem_iUnion₂.2 ⟨p, mem_assocCells.2 ⟨hp, g, hg, hgp⟩, hgp⟩
  exact (measure_mono hsub).trans (volume_biUnion_balls_le hδ _ _)

theorem mem_projectionImage_of_mem {θ g : PlanePoint} {G : Set PlanePoint} (hg : g ∈ G) :
    projectionScalar θ g ∈ projectionImage θ G :=
  Set.mem_image_of_mem _ hg

/-- The projection of the squares attached to `G` lies in the `4δ`-neighbourhood of the
projection of `G`. -/
theorem volume_projection_assocCells_le (hδ : 0 < δ) {G : Set PlanePoint} {θ : PlanePoint}
    (hθ : ‖θ‖ = 1) (t : Finset ℝ) (ht : projectionImage θ G ⊆ ⋃ a ∈ t, closedBall a δ) :
    volume (projectionImage θ (planePair '' cellUnion2 (δ / 2) (assocCells s δ G))) ≤
      ENNReal.ofReal (8 * δ * t.card) := by
  have hsub : projectionImage θ (planePair '' cellUnion2 (δ / 2) (assocCells s δ G)) ⊆
      ⋃ a ∈ t, closedBall a (4 * δ) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨p, hp, hzp⟩ := mem_cellUnion2.1 hz
    obtain ⟨hpb, g, hgG, hgb⟩ := mem_assocCells.1 hp
    have h1 := dist_cellCentre_le hδ hpb (x := planePair z) hzp
    have h2 : dist (planePair z) g ≤ 3 * δ := by
      have := mem_closedBall.1 hgb
      have := dist_triangle (planePair z) (cellCentre s δ p) g
      rw [dist_comm (cellCentre s δ p) g] at this
      linarith
    have h3 := projectionScalar_dist_le θ (planePair z) g hθ
    rw [← dist_eq_norm] at h3
    obtain ⟨a, ha, hga⟩ := mem_iUnion₂.1 (ht (mem_projectionImage_of_mem hgG))
    refine mem_iUnion₂.2 ⟨a, ha, mem_closedBall.2 ?_⟩
    have h4 := mem_closedBall.1 hga
    rw [Real.dist_eq] at h4 ⊢
    calc |projectionScalar θ (planePair z) - a|
        ≤ |projectionScalar θ (planePair z) - projectionScalar θ g| +
          |projectionScalar θ g - a| := abs_sub_le _ _ _
      _ ≤ 4 * δ := by linarith
  calc volume (projectionImage θ (planePair '' cellUnion2 (δ / 2) (assocCells s δ G)))
      ≤ volume (⋃ a ∈ t, closedBall a (4 * δ)) := measure_mono hsub
    _ ≤ ∑ a ∈ t, volume (closedBall a (4 * δ)) := measure_biUnion_finset_le _ _
    _ = ∑ a ∈ t, ENNReal.ofReal (8 * δ) := Finset.sum_congr rfl fun a _ => by
        rw [Real.volume_closedBall]; congr 1; ring
    _ = ENNReal.ofReal (8 * δ * t.card) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 * δ by positivity),
          ENNReal.ofReal_natCast, mul_comm]

/-! ### Non-concentration of the squares -/

theorem sq_lt_of_abs_lt' {a R : ℝ} (hR : 0 < R) (h : |a| < R) : a ^ 2 < R ^ 2 :=
  sq_lt_sq.2 (by rw [abs_of_pos hR]; exact h)

/-- The `(δ, β, K)` condition of a ball union passes to the occupied squares. -/
theorem volume_cellUnion_inter_ball_le (hδ : 0 < δ) {K β : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x ∈ ballUnionOf s δ, ∀ r : ℝ, δ ≤ r →
      volume (ballUnionOf s δ ∩ ball x r) ≤
        ENNReal.ofReal (K * r ^ β) * volume (ballUnionOf s δ))
    {x : ℝ × ℝ} (hx : x ∈ cellUnion2 (δ / 2) (ballCells s δ)) {R : ℝ} (hR : δ / 2 ≤ R) :
    volume (cellUnion2 (δ / 2) (ballCells s δ) ∩ ball x R) ≤
      ENNReal.ofReal (64 * (K * (4 * R) ^ β)) * volume (cellUnion2 (δ / 2) (ballCells s δ)) := by
  obtain ⟨p, hp, hxp⟩ := mem_cellUnion2.1 hx
  obtain ⟨hc, _⟩ := cellCentre_spec hp
  have hR0 : 0 < R := lt_of_lt_of_le (half_pos hδ) hR
  have hcE : cellCentre s δ p ∈ ballUnionOf s δ := mem_iUnion₂.2 ⟨_, hc, mem_closedBall_self hδ.le⟩
  have hxc := dist_cellCentre_le hδ hp (x := planePair x) hxp
  have hsub : planePair '' (cellUnion2 (δ / 2) (ballCells s δ) ∩ ball x R) ⊆
      ballUnionOf s δ ∩ ball (cellCentre s δ p) (4 * R) := by
    rintro _ ⟨z, ⟨hz, hzb⟩, rfl⟩
    refine ⟨planeCells_subset hδ ⟨z, hz, rfl⟩, mem_ball.2 ?_⟩
    have hzb' := mem_ball.1 hzb
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hzb'
    have s0 := sq_lt_of_abs_lt' hR0 hzb'.1
    have s1 := sq_lt_of_abs_lt' hR0 hzb'.2
    have hd : dist (planePair z) (planePair x) < 2 * R := by
      by_contra hcon
      push Not at hcon
      have h5 := pow_le_pow_left₀ (by positivity) hcon 2
      have h6 := plane_dist_sq (planePair z) (planePair x)
      rw [planePair_zero, planePair_zero, planePair_one, planePair_one] at h6
      nlinarith [sq_pos_of_pos hR0]
    have := dist_triangle (planePair z) (planePair x) (cellCentre s δ p)
    linarith
  have hKR : 0 ≤ K * (4 * R) ^ β := mul_nonneg hK (Real.rpow_nonneg (by linarith) _)
  calc volume (cellUnion2 (δ / 2) (ballCells s δ) ∩ ball x R)
      = volume (planePair '' (cellUnion2 (δ / 2) (ballCells s δ) ∩ ball x R)) :=
        (volume_planePair_image _).symm
    _ ≤ volume (ballUnionOf s δ ∩ ball (cellCentre s δ p) (4 * R)) := measure_mono hsub
    _ ≤ ENNReal.ofReal (K * (4 * R) ^ β) * volume (ballUnionOf s δ) :=
        hF _ hcE (4 * R) (by linarith)
    _ ≤ ENNReal.ofReal (K * (4 * R) ^ β) *
          ENNReal.ofReal (16 * δ ^ 2 * (ballCells s δ).card) := by
        gcongr
        exact volume_ballUnionOf_le hδ
    _ = ENNReal.ofReal (64 * (K * (4 * R) ^ β)) * volume (cellUnion2 (δ / 2) (ballCells s δ)) := by
        rw [volume_cellUnion2 (half_pos hδ), ← ENNReal.ofReal_mul hKR,
          ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hKR)]
        congr 1; ring

end Kolmogorov.PointToSet
