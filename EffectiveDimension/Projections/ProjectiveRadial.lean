/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Intersection
import EffectiveDimension.Projections.CsornyeiStullEndpoints
import EffectiveDimension.Projections.RadialLineCharts

/-!
# Projective coordinates for pinned radial projections

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 1.4. The projective
involution `(u, v) ↦ (1/u, v/u)` preserves the Hausdorff dimension of a
compact target in the positive horizontal half-plane. With pin `(0, h)`,
the slope of the transformed displacement is the original scalar
projection coordinate `v - h*u`.
-/

namespace Kolmogorov.PointToSet

open Set
open scoped NNReal

noncomputable section

/-- The pin of height `h` on the vertical axis. -/
def projectiveRadialPin (h : ℝ) : PlanePoint :=
  lineParameters 0 h

/-- The affine line containing the projective pins. -/
def projectiveRadialPinLine : Set PlanePoint :=
  {z | z 0 = 0}

/-- The vertical parametrization is an isometry. -/
theorem projectiveRadialPin_isometry : Isometry projectiveRadialPin := by
  apply Isometry.of_dist_eq
  intro a b
  have hs :
      dist (projectiveRadialPin a) (projectiveRadialPin b) ^ 2 = dist a b ^ 2 := by
    simp [projectiveRadialPin, lineParameters_dist_sq, Real.dist_eq, sq_abs]
  exact le_antisymm
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hs.le)
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hs.ge)

/-- Each projective pin lies on the vertical axis. -/
theorem projectiveRadialPin_mem_line (h : ℝ) :
    projectiveRadialPin h ∈ projectiveRadialPinLine := by
  simp [projectiveRadialPin, projectiveRadialPinLine]

/-- The vertical axis is a planar affine line. -/
theorem projectiveRadialPinLine_isPlaneAffineLine :
    IsPlaneAffineLine projectiveRadialPinLine := by
  refine ⟨0, projectiveRadialPin 1, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun z : PlanePoint => z 1) he
    simp [projectiveRadialPin] at hh
  · ext z
    change z 0 = 0 ↔ ∃ t : ℝ, z = 0 + t • projectiveRadialPin 1
    constructor
    · intro hz
      refine ⟨z 1, ?_⟩
      apply PiLp.ext
      intro j
      fin_cases j
      · simpa [projectiveRadialPin, PiLp.smul_apply] using hz
      · simp [projectiveRadialPin, PiLp.smul_apply]
    · rintro ⟨t, rfl⟩
      simp [projectiveRadialPin, PiLp.smul_apply]

/-- The projective transform with the vertical axis as its singular line. -/
def projectiveRadialTarget (z : PlanePoint) : PlanePoint :=
  lineParameters (z 0)⁻¹ (z 1 / z 0)

private theorem projectiveRadialTarget_pos {z : PlanePoint} (hz : 0 < z 0) :
    0 < projectiveRadialTarget z 0 := by
  simpa only [projectiveRadialTarget, lineParameters_zero] using inv_pos.mpr hz

private theorem projectiveRadialTarget_involutive {z : PlanePoint} (hz : z 0 ≠ 0) :
    projectiveRadialTarget (projectiveRadialTarget z) = z := by
  apply PiLp.ext
  intro j
  fin_cases j
  · change (projectiveRadialTarget (projectiveRadialTarget z)) 0 = z 0
    simp [projectiveRadialTarget]
  · change (projectiveRadialTarget (projectiveRadialTarget z)) 1 = z 1
    simp only [projectiveRadialTarget, lineParameters_zero, lineParameters_one]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ hz]

private theorem coord_dist_le (j : Fin 2) (z w : PlanePoint) :
    |z j - w j| ≤ dist z w := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (z - w) j)

private theorem lineParameters_dist_le (a b c d : ℝ) :
    dist (lineParameters a b) (lineParameters c d) ≤ |a - c| + |b - d| := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [lineParameters_dist_sq, ← sq_abs (a - c), ← sq_abs (b - d)]
  nlinarith only [mul_nonneg (abs_nonneg (a - c)) (abs_nonneg (b - d))]

private theorem projectiveRadialTarget_lipschitzOn {K : Set PlanePoint} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z 0) :
    ∃ C : ℝ≥0, LipschitzOnWith C projectiveRadialTarget K := by
  have hmargin : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ K, ρ ≤ z 0 := by
    by_cases hne : K.Nonempty
    · have hc : Continuous (fun z : PlanePoint => z 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
      obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn hne hc.continuousOn
      exact ⟨z 0, hpos z hz, isMinOn_iff.mp hm⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨ρ, hρ, hlow⟩ := hmargin
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let M := max 1 R
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left 1 R)
  let C : ℝ≥0 := ⟨(1 + M / ρ) / ρ, by positivity⟩
  refine ⟨C + C, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro z hz w hw
  have hquot (a b : ℝ) (hb : |b| ≤ M) (hab : |a - b| ≤ dist z w) :
      |a / z 0 - b / w 0| ≤ (C : ℝ) * dist z w := by
    have hb' : |b / w 0| ≤ M / ρ := by
      rw [abs_div, abs_of_pos (hpos w hw)]
      exact (div_le_div_of_nonneg_right hb (hpos w hw).le).trans
        (div_le_div_of_nonneg_left hM hρ (hlow w hw))
    exact radialChartQuotient_error ρ (M / ρ) hρ
      (by simpa only [abs_of_pos (hpos z hz)] using hlow z hz)
      (hpos w hw).ne' hb' hab (coord_dist_le 0 z w)
  have h₀ : |(z 0)⁻¹ - (w 0)⁻¹| ≤ (C : ℝ) * dist z w := by
    simpa only [one_div] using
      hquot 1 1 (by simpa only [abs_one] using le_max_left 1 R)
        (by simpa only [sub_self, abs_zero] using (dist_nonneg : 0 ≤ dist z w))
  have h₁ : |z 1 / z 0 - w 1 / w 0| ≤ (C : ℝ) * dist z w := by
    refine hquot (z 1) (w 1) ?_ (coord_dist_le 1 z w)
    simpa only [Real.norm_eq_abs] using
      ((PiLp.norm_apply_le w (1 : Fin 2)).trans (hR w hw)).trans (le_max_right 1 R)
  change dist (lineParameters (z 0)⁻¹ (z 1 / z 0)) (lineParameters (w 0)⁻¹ (w 1 / w 0))
    ≤ ((C + C : ℝ≥0) : ℝ) * dist z w
  rw [NNReal.coe_add, add_mul]
  exact (lineParameters_dist_le _ _ _ _).trans (add_le_add h₀ h₁)

/-- The transform of a compact set in the positive half-plane is compact. -/
theorem projectiveRadialTarget_isCompact {K : Set PlanePoint} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z 0) :
    IsCompact (projectiveRadialTarget '' K) := by
  obtain ⟨_, hLip⟩ := projectiveRadialTarget_lipschitzOn hK hpos
  exact hK.image_of_continuousOn hLip.continuousOn

/-- Every transformed target is off the pin line. -/
theorem projectiveRadialTarget_disjoint_line {K : Set PlanePoint}
    (hpos : ∀ z ∈ K, 0 < z 0) :
    Disjoint (projectiveRadialTarget '' K) projectiveRadialPinLine := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ he
  exact (projectiveRadialTarget_pos (hpos z hz)).ne' he

/-- The projective involution preserves Hausdorff dimension on compact
sets contained in the positive half-plane. -/
theorem projectiveRadialTarget_dimH {K : Set PlanePoint} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z 0) :
    dimH (projectiveRadialTarget '' K) = dimH K := by
  obtain ⟨_, hLip⟩ := projectiveRadialTarget_lipschitzOn hK hpos
  apply le_antisymm hLip.dimH_image_le
  have hp : ∀ z ∈ projectiveRadialTarget '' K, 0 < z 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact projectiveRadialTarget_pos (hpos z hz)
  obtain ⟨_, hInv⟩ :=
    projectiveRadialTarget_lipschitzOn (projectiveRadialTarget_isCompact hK hpos) hp
  have hK' : projectiveRadialTarget '' (projectiveRadialTarget '' K) = K := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [projectiveRadialTarget_involutive (hpos w hw).ne']
    · intro hz
      exact ⟨projectiveRadialTarget z, ⟨z, hz, rfl⟩,
        projectiveRadialTarget_involutive (hpos z hz).ne'⟩
  calc
    dimH K = dimH (projectiveRadialTarget '' (projectiveRadialTarget '' K)) :=
      congrArg dimH hK'.symm
    _ ≤ dimH (projectiveRadialTarget '' K) := hInv.dimH_image_le

private theorem projectiveRadialTarget_direction (h : ℝ) {z : PlanePoint} (hz : 0 < z 0) :
    pinnedRadialDirection (projectiveRadialPin h) (projectiveRadialTarget z) =
      radialSlopeDirection (z 1 - h * z 0) := by
  let w := projectiveRadialTarget z - projectiveRadialPin h
  have h₀ : w 0 = (z 0)⁻¹ := by
    simp [w, projectiveRadialTarget, projectiveRadialPin, PiLp.sub_apply]
  have h₁ : w 1 = z 1 / z 0 - h := by
    simp [w, projectiveRadialTarget, projectiveRadialPin, PiLp.sub_apply]
  have hw : 0 < w 0 := h₀.symm ▸ inv_pos.mpr hz
  change ‖w‖⁻¹ • w = _
  rw [radialSlopeDirection_normalize_pos w hw]
  congr 1
  rw [h₀, h₁, div_inv_eq_mul, sub_mul, div_mul_cancel₀ _ hz.ne']

/-- Radial image dimension at a projective pin is bounded by the scalar
projection dimension of the original target. -/
theorem projectiveRadialTarget_dimH_radial {K : Set PlanePoint}
    (hpos : ∀ z ∈ K, 0 < z 0) (h : ℝ) :
    dimH (pinnedRadialDirection (projectiveRadialPin h) ''
      ((projectiveRadialTarget '' K) \ {projectiveRadialPin h})) ≤
      dimH ((fun z : PlanePoint => z 1 - h * z 0) '' K) := by
  have hsub : pinnedRadialDirection (projectiveRadialPin h) ''
      ((projectiveRadialTarget '' K) \ {projectiveRadialPin h}) ⊆
        radialSlopeDirection '' ((fun z : PlanePoint => z 1 - h * z 0) '' K) := by
    rintro v ⟨w, ⟨⟨z, hz, rfl⟩, _⟩, rfl⟩
    exact ⟨z 1 - h * z 0, ⟨z, hz, rfl⟩,
      (projectiveRadialTarget_direction h (hpos z hz)).symm⟩
  exact (dimH_mono hsub).trans (radialSlopeDirection_lipschitz.dimH_image_le _)

/-- A compact projection target can be translated into a projective chart.
Translation shifts each scalar image by a constant, preserving its
Hausdorff dimension. -/
theorem exists_projectiveRadialTarget {K : Set PlanePoint} (hK : IsCompact K) :
    ∃ Y : Set PlanePoint, IsCompact Y ∧ Disjoint Y projectiveRadialPinLine ∧
      dimH Y = dimH K ∧ ∀ h : ℝ,
        dimH (pinnedRadialDirection (projectiveRadialPin h) ''
          (Y \ {projectiveRadialPin h})) ≤ dimH ((fun z : PlanePoint => z 1 - h * z 0) '' K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let T := fun z : PlanePoint => z + lineParameters (R + 1) 0
  have hT : Isometry T := Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  have hKT : IsCompact (T '' K) := hK.image hT.continuous
  have hpos : ∀ z ∈ T '' K, 0 < z 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have hzR : |z 0| ≤ R := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le z (0 : Fin 2)).trans (hR z hz)
    have hzlo : -R ≤ z 0 := (abs_le.mp hzR).1
    simp only [T, PiLp.add_apply, lineParameters_zero]
    linarith only [hzlo]
  refine ⟨projectiveRadialTarget '' (T '' K), projectiveRadialTarget_isCompact hKT hpos,
    projectiveRadialTarget_disjoint_line hpos,
    (projectiveRadialTarget_dimH hKT hpos).trans (hT.dimH_image K), ?_⟩
  intro h
  refine (projectiveRadialTarget_dimH_radial hpos h).trans ?_
  let f := fun z : PlanePoint => z 1 - h * z 0
  let g := fun t : ℝ => t + -(h * (R + 1))
  have hg : Isometry g :=
    Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  have hfg (z : PlanePoint) : f (T z) = g (f z) := by
    simp only [f, g, T, PiLp.add_apply, lineParameters_zero, lineParameters_one, add_zero]
    ring
  change dimH (f '' (T '' K)) ≤ dimH (f '' K)
  have heq : f '' (T '' K) = g '' (f '' K) := by
    ext t
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨f z, ⟨z, hz, rfl⟩, (hfg z).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨T z, ⟨z, hz, rfl⟩, hfg z⟩
  exact ((congrArg dimH heq).trans (hg.dimH_image _)).le

end

end Kolmogorov.PointToSet
