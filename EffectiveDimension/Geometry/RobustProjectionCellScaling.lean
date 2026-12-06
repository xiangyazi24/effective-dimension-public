/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionBallCells

/-!
# Scaling and reflecting cell families

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, Proposition 5.2 and the proof of
Theorem 1.3.

The cell theorem `robust_projection` is stated for cells of side `h` in the square `[-1,1]²`.  A
ball union `E ⊆ B(0, δ^{-ε})` is brought into that square by the dilation `z ↦ z / L`, which sends the
grid of side `δ / 2` to the grid of side `h = δ / (2L)`.  This module records how cell sets, balls,
areas and the slope projections `p_t(x, y) = x + t y` behave under the dilation, and under the
reflection `(x, y) ↦ (y, x)` which reduces directions with `|θ₁| < |θ₀|` to slopes in `[-1, 1]`.
-/

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace Kolmogorov.PointToSet

/-- The hypotheses of `robust_projection` on a family of cells of side `h`. -/
def CellHyps (h ε β a : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  P.Nonempty ∧ (∀ z ∈ cellUnion2 h P, |z.1| ≤ 1 ∧ |z.2| ≤ 1) ∧ h ^ 2 * P.card ≤ h ^ a ∧
    ∀ x ∈ cellUnion2 h P, ∀ r : ℝ, h ≤ r → volume (cellUnion2 h P ∩ ball x r) ≤
      ENNReal.ofReal (h ^ (-ε) * r ^ β) * volume (cellUnion2 h P)

/-! ### Dilations -/

theorem cellIcc_mul_iff {L : ℝ} (hL : 0 < L) (h : ℝ) (k : ℤ) (y : ℝ) :
    y ∈ cellIcc (L * h) k ↔ L⁻¹ * y ∈ cellIcc h k := by
  simp only [cellIcc, mem_Icc]
  rw [le_inv_mul_iff₀ hL, inv_mul_le_iff₀ hL]
  have e1 : (k : ℝ) * (L * h) = L * (k * h) := by ring
  have e2 : ((k : ℝ) + 1) * (L * h) = L * ((k + 1) * h) := by ring
  rw [e1, e2]

theorem cell2_smul {L : ℝ} (hL : 0 < L) (h : ℝ) (a : ℤ × ℤ) :
    cell2 (L * h) a = L • cell2 h a := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
  simp only [cell2, mem_prod, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [cellIcc_mul_iff hL, cellIcc_mul_iff hL]

theorem cellUnion2_smul {L : ℝ} (hL : 0 < L) (h : ℝ) (P : Finset (ℤ × ℤ)) :
    cellUnion2 (L * h) P = L • cellUnion2 h P := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
  simp only [mem_cellUnion2]
  constructor
  · rintro ⟨a, ha, hz⟩
    refine ⟨a, ha, ?_⟩
    rw [cell2_smul hL, Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne'] at hz
    exact hz
  · rintro ⟨a, ha, hz⟩
    refine ⟨a, ha, ?_⟩
    rw [cell2_smul hL, Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
    exact hz

theorem volume_smul_pair {L : ℝ} (hL : 0 < L) (S : Set (ℝ × ℝ)) :
    volume (L • S) = ENNReal.ofReal (L ^ 2) * volume S := by
  rw [Measure.addHaar_smul volume L S]
  have : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [this, abs_of_pos (pow_pos hL 2)]

theorem volume_smul_real (r : ℝ) (A : Set ℝ) :
    volume (r • A) = ENNReal.ofReal |r| * volume A := by
  rw [Measure.addHaar_smul volume r A]
  have : Module.finrank ℝ ℝ = 1 := by simp
  rw [this, pow_one]

theorem smul_set_inter_pair {L : ℝ} (hL : 0 < L) (A B : Set (ℝ × ℝ)) :
    L • (A ∩ B) = L • A ∩ L • B := by
  ext z
  simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne', Set.mem_inter_iff]

theorem smul_ball_pair {L : ℝ} (hL : 0 < L) (x : ℝ × ℝ) (r : ℝ) :
    L • ball x r = ball (L • x) (L * r) := by
  rw [smul_ball hL.ne', Real.norm_of_nonneg hL.le]

/-- Non-concentration of a dilated cell family, from that of the dilate. -/
theorem cell_frostman_scaled {L h : ℝ} (hL : 0 < L) (P : Finset (ℤ × ℤ)) (c : ℝ → ℝ)
    (H : ∀ x ∈ cellUnion2 (L * h) P, ∀ R : ℝ, L * h ≤ R →
      volume (cellUnion2 (L * h) P ∩ ball x R) ≤
        ENNReal.ofReal (c R) * volume (cellUnion2 (L * h) P)) :
    ∀ x ∈ cellUnion2 h P, ∀ r : ℝ, h ≤ r →
      volume (cellUnion2 h P ∩ ball x r) ≤ ENNReal.ofReal (c (L * r)) * volume (cellUnion2 h P) := by
  intro x hx r hr
  have hx' : L • x ∈ cellUnion2 (L * h) P := by
    rw [cellUnion2_smul hL]; exact Set.smul_mem_smul_set hx
  have h1 := H (L • x) hx' (L * r) (mul_le_mul_of_nonneg_left hr hL.le)
  rw [cellUnion2_smul hL, ← smul_ball_pair hL, ← smul_set_inter_pair hL,
    volume_smul_pair hL, volume_smul_pair hL] at h1
  have hne : ENNReal.ofReal (L ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [mul_left_comm] at h1
  exact (ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).1 h1

/-! ### Reflection -/

theorem cell2_swap (h : ℝ) (a : ℤ × ℤ) : cell2 h a.swap = Prod.swap '' cell2 h a := by
  rw [cell2, cell2, Set.image_swap_prod]
  rfl

theorem cellUnion2_image_swap (h : ℝ) (P : Finset (ℤ × ℤ)) :
    cellUnion2 h (P.image Prod.swap) = Prod.swap '' cellUnion2 h P := by
  classical
  simp only [cellUnion2, Finset.set_biUnion_finset_image, cell2_swap, Set.image_iUnion₂]

theorem volume_preimage_swap (S : Set (ℝ × ℝ)) : volume (Prod.swap ⁻¹' S) = volume S :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage_emb
    (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding S

theorem volume_image_swap (S : Set (ℝ × ℝ)) : volume (Prod.swap '' S) = volume S := by
  rw [Set.image_swap_eq_preimage_swap, volume_preimage_swap]

theorem swap_ball (y : ℝ × ℝ) (r : ℝ) : Prod.swap '' ball y r = ball y.swap r := by
  rw [Set.image_swap_eq_preimage_swap]
  ext z
  simp only [mem_preimage, mem_ball, Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm]

theorem CellHyps.swap {h ε β a : ℝ} {P : Finset (ℤ × ℤ)} (hP : CellHyps h ε β a P) :
    CellHyps h ε β a (P.image Prod.swap) := by
  obtain ⟨hne, h1, h2, h3⟩ := hP
  refine ⟨hne.image _, ?_, ?_, ?_⟩
  · intro z hz
    rw [cellUnion2_image_swap] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact (h1 y hy).symm
  · rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact h2
  · intro x hx r hr
    rw [cellUnion2_image_swap] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    have e : Prod.swap '' cellUnion2 h P ∩ ball y.swap r =
        Prod.swap '' (cellUnion2 h P ∩ ball y r) := by
      rw [Set.image_inter Prod.swap_injective, swap_ball]
    rw [e, volume_image_swap, volume_image_swap]
    exact h3 y hy r hr

/-! ### Projections of dilated cell sets -/

theorem image_linForm_smul {L c₁ c₂ : ℝ} (hc : c₁ ≠ 0) (Y : Set (ℝ × ℝ)) :
    linForm (c₁, c₂) '' (L • Y) = (c₁ * L) • (bourgainProj (c₂ / c₁) '' Y) := by
  ext u
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨bourgainProj (c₂ / c₁) y, ⟨y, hy, rfl⟩, ?_⟩
    simp only [linForm, bourgainProj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨L • y, ⟨y, hy, rfl⟩, ?_⟩
    simp only [linForm, bourgainProj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp

theorem volume_linForm_smul {L c₁ c₂ : ℝ} (hc : c₁ ≠ 0) (Y : Set (ℝ × ℝ)) :
    volume (linForm (c₁, c₂) '' (L • Y)) =
      ENNReal.ofReal |c₁ * L| * volume (bourgainProj (c₂ / c₁) '' Y) := by
  rw [image_linForm_smul hc, volume_smul_real]

theorem image_linForm_swap (c₁ c₂ : ℝ) (X : Set (ℝ × ℝ)) :
    linForm (c₁, c₂) '' X = linForm (c₂, c₁) '' (Prod.swap '' X) := by
  rw [Set.image_image]
  refine Set.image_congr fun z _ => ?_
  simp only [linForm, Prod.fst_swap, Prod.snd_swap]
  ring

theorem swap_smul_image {L : ℝ} (Y : Set (ℝ × ℝ)) : Prod.swap '' (L • Y) = L • (Prod.swap '' Y) := by
  ext z
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y.swap, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨L • y, ⟨y, hy, rfl⟩, rfl⟩

/-- The area of the projection of a dilated cell set in a direction `θ` with `θ₀ ≠ 0`. -/
theorem volume_projection_cells_eq_chart1 {δ L h : ℝ} (hL : 0 < L) (hLh : L * h = δ / 2)
    (H : Finset (ℤ × ℤ)) {θ : PlanePoint} (hθ : θ 0 ≠ 0) :
    volume (projectionImage θ (planePair '' cellUnion2 (δ / 2) H)) =
      ENNReal.ofReal (|θ 0| * L * projVol h H (θ 1 / θ 0)) := by
  rw [projectionImage_planePair, ← hLh, cellUnion2_smul hL, volume_linForm_smul hθ,
    ← ofReal_projVol, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, abs_of_pos hL]

/-- The area of the projection of a dilated cell set in a direction `θ` with `θ₁ ≠ 0`, through the
reflected cell family. -/
theorem volume_projection_cells_eq_chart2 {δ L h : ℝ} (hL : 0 < L) (hLh : L * h = δ / 2)
    (H : Finset (ℤ × ℤ)) {θ : PlanePoint} (hθ : θ 1 ≠ 0) :
    volume (projectionImage θ (planePair '' cellUnion2 (δ / 2) H)) =
      ENNReal.ofReal (|θ 1| * L * projVol h (H.image Prod.swap) (θ 0 / θ 1)) := by
  rw [projectionImage_planePair, ← hLh, cellUnion2_smul hL, image_linForm_swap, swap_smul_image,
    volume_linForm_smul hθ, ← cellUnion2_image_swap, ← ofReal_projVol,
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, abs_of_pos hL]

end Kolmogorov.PointToSet
