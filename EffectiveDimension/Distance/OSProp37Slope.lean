/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37Sep
import EffectiveDimension.Distance.OSProp39

/-!
# Orponen–Shmerkin, Proposition 3.7: the slope measure

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Proposition 3.7 (text l. 896–930). For a point
`x = (a₂, b₂)` and the section `F` of the thin-tubes set at `x`, the slopes `θ(z) = (b₁ − b₂)/(a₁ − a₂)` of the
points `z = (a₁, b₁) ∈ F` are pushed forward to a measure `λ` on `[−Λ, Λ]`. A slope ball `B(θ, r)` pulls back
into the tube of width `6r` around the line through `x` with slope `θ`, so the thin-tubes bound makes `λ`
Frostman. Proposition 3.9 then gives a slope that is realised by some `z ∈ F` and has small projected energy,
and for that `z` the form

  `(a₁ − a₂) u + (b₁ − b₂) v = (a₁ − a₂) · p_θ(u, v)`

has many `δ`-cells on every large `Q ⊆ P`.

* `slopeMap`, `slopeDir`, `mem_pinLineTube_slopeDir`: slope balls sit in tubes;
* `slopeMeasure_ball_le`, `slopeMeasure_compl_null`: Frostman and support bounds for `λ`;
* `deltaCount_le_mul_deltaCount_mul`: scaling by `c` loses at most a factor `2⌈1/|c|⌉ + 1` in `N_δ`;
* `os37_slope_step`: the step of the proof that picks `z`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

variable {δ : ℝ}

/-- The slope of the line from `x` to `z`. -/
noncomputable def slopeMap (x z : PlanePoint) : ℝ := (z.ofLp 1 - x.ofLp 1) / (z.ofLp 0 - x.ofLp 0)

theorem measurable_slopeMap (x : PlanePoint) : Measurable (slopeMap x) := by
  unfold slopeMap; fun_prop

/-- The unit direction of slope `θ`. -/
noncomputable def slopeDir (θ : ℝ) : PlanePoint := (Real.sqrt (1 + θ ^ 2))⁻¹ • pt2 1 θ

theorem slopeDir_ofLp_zero (θ : ℝ) : (slopeDir θ).ofLp 0 = (Real.sqrt (1 + θ ^ 2))⁻¹ := by
  simp [slopeDir]

theorem slopeDir_ofLp_one (θ : ℝ) : (slopeDir θ).ofLp 1 = (Real.sqrt (1 + θ ^ 2))⁻¹ * θ := by
  simp [slopeDir]

theorem norm_slopeDir (θ : ℝ) : ‖slopeDir θ‖ = 1 := by
  have h1 : ‖pt2 1 θ‖ = Real.sqrt (1 + θ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), plane_norm_sq]; simp
  have hpos : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [slopeDir, norm_smul, h1, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- **Slope balls sit in tubes.** -/
theorem mem_pinLineTube_slopeDir {x z : PlanePoint} {θ r D : ℝ} (hne : z.ofLp 0 - x.ofLp 0 ≠ 0)
    (hD : |z.ofLp 0 - x.ofLp 0| ≤ D) (h : |slopeMap x z - θ| < r) :
    z ∈ pinLineTube x (slopeDir θ) (D * r) := by
  rw [mem_pinLineTube_iff (norm_slopeDir θ)]
  set c := Real.sqrt (1 + θ ^ 2)
  have hc1 : 1 ≤ c := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg θ])
  have hcp : 0 < c := by linarith
  set u0 := z.ofLp 0 - x.ofLp 0
  set u1 := z.ofLp 1 - x.ofLp 1
  have hcross : planeCross (z - x) (slopeDir θ) = -(c⁻¹ * (u0 * (slopeMap x z - θ))) := by
    simp only [planeCross, slopeDir_ofLp_zero, slopeDir_ofLp_one, slopeMap, PiLp.sub_apply]
    rw [show (z.ofLp 1 - x.ofLp 1) = u1 from rfl, show (z.ofLp 0 - x.ofLp 0) = u0 from rfl]
    field_simp
    ring
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) h
  rw [hcross, abs_neg, abs_mul, abs_mul, abs_inv, abs_of_pos hcp]
  calc c⁻¹ * (|u0| * |slopeMap x z - θ|) ≤ |u0| * |slopeMap x z - θ| := by
        refine mul_le_of_le_one_left (by positivity) ?_
        exact inv_le_one_of_one_le₀ hc1
    _ ≤ D * |slopeMap x z - θ| := by gcongr
    _ < D * r := by
        have hD0 : 0 < D := lt_of_lt_of_le (abs_pos.2 hne) hD
        exact mul_lt_mul_of_pos_left h hD0

/-- The normalised push-forward of `ρ|_F` by the slope map at `x`. -/
noncomputable def slopeMeasure (ρ : Measure PlanePoint) (x : PlanePoint) (F : Set PlanePoint) : Measure ℝ :=
  ((ρ F)⁻¹ • ρ.restrict F).map (slopeMap x)

theorem isProbabilityMeasure_slopeMeasure (ρ : Measure PlanePoint) [IsFiniteMeasure ρ] (x : PlanePoint)
    {F : Set PlanePoint} (hF : ρ F ≠ 0) : IsProbabilityMeasure (slopeMeasure ρ x F) := by
  constructor
  rw [slopeMeasure, Measure.map_apply (measurable_slopeMap x) MeasurableSet.univ, preimage_univ,
    Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hF (measure_ne_top _ _)

theorem slopeMeasure_apply (ρ : Measure PlanePoint) (x : PlanePoint) (F : Set PlanePoint) {S : Set ℝ}
    (hS : MeasurableSet S) : slopeMeasure ρ x F S = (ρ F)⁻¹ * ρ (slopeMap x ⁻¹' S ∩ F) := by
  rw [slopeMeasure, Measure.map_apply (measurable_slopeMap x) hS, Measure.smul_apply,
    Measure.restrict_apply (measurable_slopeMap x hS), smul_eq_mul]

/-- **The slope measure is Frostman** when `F` has thin tubes at `x`. -/
theorem slopeMeasure_ball_le {ρ : Measure PlanePoint} {x : PlanePoint} {F : Set PlanePoint}
    {K σ m D : ℝ} (hm : 0 < m) (hρF : ENNReal.ofReal m ≤ ρ F)
    (hFx : ∀ z ∈ F, z.ofLp 0 - x.ofLp 0 ≠ 0 ∧ |z.ofLp 0 - x.ofLp 0| ≤ D)
    (htube : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ρ (pinLineTube x e r ∩ F) ≤ ENNReal.ofReal (K * r ^ σ))
    (hD : 0 < D) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    slopeMeasure ρ x F (ball θ r) ≤ ENNReal.ofReal (K * D ^ σ / m * r ^ σ) := by
  rw [slopeMeasure_apply ρ x F measurableSet_ball]
  have hsub : slopeMap x ⁻¹' ball θ r ∩ F ⊆ pinLineTube x (slopeDir θ) (D * r) ∩ F := by
    rintro z ⟨hz, hzF⟩
    refine ⟨mem_pinLineTube_slopeDir (hFx z hzF).1 (hFx z hzF).2 ?_, hzF⟩
    rw [mem_preimage, mem_ball, Real.dist_eq] at hz; exact hz
  calc (ρ F)⁻¹ * ρ (slopeMap x ⁻¹' ball θ r ∩ F)
      ≤ (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (K * (D * r) ^ σ) := by
        gcongr
        exact (measure_mono hsub).trans (htube _ (norm_slopeDir θ) _ (by positivity))
    _ = ENNReal.ofReal (K * D ^ σ / m * r ^ σ) := by
        rw [← ENNReal.ofReal_inv_of_pos hm, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hD.le hr.le]; field_simp

/-- The slope measure lives on `[−Λ, Λ]` when the slopes of `F` do. -/
theorem slopeMeasure_compl_null (ρ : Measure PlanePoint) (x : PlanePoint) {F : Set PlanePoint} {Λ : ℝ}
    (hFΛ : ∀ z ∈ F, slopeMap x z ∈ Icc (-Λ) Λ) : slopeMeasure ρ x F (Icc (-Λ) Λ)ᶜ = 0 := by
  rw [slopeMeasure_apply ρ x F measurableSet_Icc.compl]
  have : slopeMap x ⁻¹' (Icc (-Λ) Λ)ᶜ ∩ F = ∅ := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro h hz; exact h (hFΛ z hz)
  rw [this, measure_empty, mul_zero]

/-- A set of slopes of positive `λ`-measure is realised by a point of `F`. -/
theorem exists_mem_slopeMap_mem {ρ : Measure PlanePoint} {x : PlanePoint} {F : Set PlanePoint}
    {S : Set ℝ} (hS : MeasurableSet S) (h : 0 < slopeMeasure ρ x F S) : ∃ z ∈ F, slopeMap x z ∈ S := by
  by_contra hne
  push Not at hne
  have : slopeMap x ⁻¹' S ∩ F = ∅ := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    intro hz hzF; exact hne z hzF hz
  rw [slopeMeasure_apply ρ x F hS, this, measure_empty, mul_zero] at h
  exact lt_irrefl _ h

/-! ### Scaling a set by `c` -/

/-- **Scaling and `δ`-cells.** `N_δ(Y) ≤ (2⌈1/|c|⌉ + 1) N_δ(cY)` for bounded `Y` and `c ≠ 0`. -/
theorem deltaCount_le_mul_deltaCount_mul (hδ : 0 < δ) {c : ℝ} (hc : c ≠ 0) {Y : Set ℝ}
    (hY : Bornology.IsBounded Y) :
    (deltaCount δ Y : ℝ) ≤ (2 * ⌈|c|⁻¹⌉₊ + 1) * deltaCount δ ((fun y => c * y) '' Y) := by
  classical
  set n := ⌈|c|⁻¹⌉₊
  set Y' := (fun y => c * y) '' Y
  have hbY' : Bornology.IsBounded Y' := (lipschitzWith_smul c).isBounded_image hY
  have hfin' : (deltaCells δ Y').Finite := deltaCells_finite_of_bounded hδ hbY'
  set T := hfin'.toFinset
  let rep : ℤ → ℤ := fun k => if h : ∃ y ∈ Y, ⌊c * y / δ⌋ = k then ⌊h.choose / δ⌋ else 0
  set B := T.biUnion fun k => Finset.Icc (rep k - n) (rep k + n)
  have hcpos : 0 < |c| := abs_pos.2 hc
  have hsub : deltaCells δ Y ⊆ (B : Set ℤ) := by
    rintro j ⟨y, hy, rfl⟩
    have hk : ⌊c * y / δ⌋ ∈ T := hfin'.mem_toFinset.2 ⟨c * y, ⟨y, hy, rfl⟩, rfl⟩
    rw [Finset.coe_biUnion]
    refine mem_iUnion₂.2 ⟨_, hk, ?_⟩
    have hex : ∃ y' ∈ Y, ⌊c * y' / δ⌋ = ⌊c * y / δ⌋ := ⟨y, hy, rfl⟩
    have hrep : rep ⌊c * y / δ⌋ = ⌊hex.choose / δ⌋ := by simp only [rep, hex, ↓reduceDIte]
    obtain ⟨-, hy'⟩ := hex.choose_spec
    set y' := hex.choose
    have h1 : |c * y' / δ - c * y / δ| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor hy'
    have hn : 1 ≤ |c| * n := by
      calc (1 : ℝ) = |c| * |c|⁻¹ := (mul_inv_cancel₀ hcpos.ne').symm
        _ ≤ |c| * n := by gcongr; exact Nat.le_ceil _
    have h2 : |y' / δ - y / δ| < n := by
      rw [show c * y' / δ - c * y / δ = c * (y' / δ - y / δ) by ring, abs_mul] at h1
      exact lt_of_mul_lt_mul_left (h1.trans_le hn) hcpos.le
    rw [hrep, Finset.mem_coe, Finset.mem_Icc]
    have ha1 := Int.floor_le (y / δ)
    have ha2 := Int.lt_floor_add_one (y / δ)
    have hb1 := Int.floor_le (y' / δ)
    have hb2 := Int.lt_floor_add_one (y' / δ)
    rw [abs_lt] at h2
    have u1 : ((⌊y / δ⌋ - ⌊y' / δ⌋ : ℤ) : ℝ) < ((n : ℤ) : ℝ) + 1 := by push_cast; linarith
    have u2 : ((⌊y' / δ⌋ - ⌊y / δ⌋ : ℤ) : ℝ) < ((n : ℤ) : ℝ) + 1 := by push_cast; linarith
    have v1 : ⌊y / δ⌋ - ⌊y' / δ⌋ < (n : ℤ) + 1 := by exact_mod_cast u1
    have v2 : ⌊y' / δ⌋ - ⌊y / δ⌋ < (n : ℤ) + 1 := by exact_mod_cast u2
    show _ ≤ ⌊y / δ⌋ ∧ ⌊y / δ⌋ ≤ _
    constructor <;> omega
  have hcard : B.card ≤ T.card * (2 * n + 1) := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun k _ => ?_
    rw [Int.card_Icc]
    have : rep k + (n : ℤ) + 1 - (rep k - n) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h1 : deltaCount δ Y ≤ B.card := by
    rw [deltaCount, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub B.finite_toSet
  have h2 : deltaCount δ Y' = T.card := by rw [deltaCount, ncard_eq_toFinset_card _ hfin']
  rw [h2]
  have h3 : (deltaCount δ Y : ℝ) ≤ (T.card * (2 * n + 1) : ℕ) := by exact_mod_cast h1.trans hcard
  push_cast at h3
  linarith

/-! ### Choosing the point `z` -/

/-- The form `w ↦ (a₁ − a₂) w₁ + (b₁ − b₂) w₂` of a pair `p = (x, z)`, `x = (a₂, b₂)`, `z = (a₁, b₁)`. -/
noncomputable def configForm (p : PlanePoint × PlanePoint) (w : ℝ × ℝ) : ℝ :=
  (p.2.ofLp 0 - p.1.ofLp 0) * w.1 + (p.2.ofLp 1 - p.1.ofLp 1) * w.2

theorem configForm_eq {x z : PlanePoint} (hne : z.ofLp 0 - x.ofLp 0 ≠ 0) (w : ℝ × ℝ) :
    configForm (x, z) w = (z.ofLp 0 - x.ofLp 0) * bourgainProj (slopeMap x z) w := by
  simp only [configForm, bourgainProj, slopeMap]
  field_simp

theorem two_mul_ceil_add_one_le {ℓ c : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hc : ℓ ≤ |c|) :
    (2 * ⌈|c|⁻¹⌉₊ + 1 : ℝ) ≤ 5 / ℓ := by
  have h1 : ⌈|c|⁻¹⌉₊ ≤ ⌈ℓ⁻¹⌉₊ := Nat.ceil_mono (inv_anti₀ hℓ hc)
  have h2 : (⌈ℓ⁻¹⌉₊ : ℝ) < ℓ⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.2 hℓ.le)
  have h3 : (1 : ℝ) ≤ ℓ⁻¹ := one_le_inv₀ hℓ |>.2 hℓ1
  have h4 : (⌈|c|⁻¹⌉₊ : ℝ) ≤ ⌈ℓ⁻¹⌉₊ := by exact_mod_cast h1
  rw [div_eq_mul_inv]
  linarith

/-- **The step of Proposition 3.7 that picks `z`.** If `F` has thin tubes at `x` and its points are
separated from `x` in the first coordinate, some `z ∈ F` makes `configForm (x, z)` cover many `δ`-cells on
every large `Q ⊆ P`. -/
theorem os37_slope_step {κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) {α β C₁ K m ℓ : ℝ} (hκα : κ < α)
    (hκβ : κ < β) (hβ2 : β ≤ 2) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hm : 0 < m) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hE : ∀ x ∈ cellUnion2 δ P, ∀ r : ℝ, δ ≤ r →
      volume (cellUnion2 δ P ∩ ball x r) ≤ ENNReal.ofReal (C₁ * r ^ β) * volume (cellUnion2 δ P))
    {ρ : Measure PlanePoint} [IsFiniteMeasure ρ] {x : PlanePoint} {F : Set PlanePoint}
    (hρF : ENNReal.ofReal m ≤ ρ F)
    (hFx : ∀ z ∈ F, ℓ ≤ |z.ofLp 0 - x.ofLp 0| ∧ |z.ofLp 0 - x.ofLp 0| ≤ 6 ∧ |z.ofLp 1 - x.ofLp 1| ≤ 6)
    (htube : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ρ (pinLineTube x e r ∩ F) ≤ ENNReal.ofReal (K * r ^ α)) :
    ∃ z ∈ F, ∀ Q : Finset (ℤ × ℤ), Q ⊆ P → Q.Nonempty → ∀ a : ℝ, 0 < a → a * P.card ≤ Q.card →
      ℓ * (a ^ 2 * δ ^ (-κ)) / (5 * os39Const κ α β C₁ (K * 6 ^ α / m) (6 / ℓ)) ≤
        deltaCount δ (configForm (x, z) '' cellUnion2 δ Q) := by
  have hρF0 : ρ F ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hm) hρF).ne'
  have := isProbabilityMeasure_slopeMeasure ρ x hρF0
  have := isProbabilityMeasure_cellMeasure' hδ hP
  have hΛ : 1 ≤ 6 / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  have hC₂ : 0 ≤ K * 6 ^ α / m := by positivity
  have hFx' : ∀ z ∈ F, z.ofLp 0 - x.ofLp 0 ≠ 0 ∧ |z.ofLp 0 - x.ofLp 0| ≤ 6 := fun z hz =>
    ⟨abs_pos.1 (hℓ.trans_le (hFx z hz).1), (hFx z hz).2.1⟩
  have hν : ∀ θ r : ℝ, 0 < r → slopeMeasure ρ x F (ball θ r) ≤ ENNReal.ofReal (K * 6 ^ α / m * r ^ α) :=
    fun θ r hr => slopeMeasure_ball_le hm hρF hFx' htube (by norm_num) θ hr
  have hνI : slopeMeasure ρ x F (Icc (-(6 / ℓ)) (6 / ℓ))ᶜ = 0 := by
    refine slopeMeasure_compl_null ρ x fun z hz => ?_
    obtain ⟨h0, -, h1⟩ := hFx z hz
    have : |slopeMap x z| ≤ 6 / ℓ := by
      rw [slopeMap, abs_div]; exact div_le_div₀ (by norm_num) h1 hℓ h0
    exact abs_le.1 this
  have hgood := os_prop_39 hδ hκ hκα hκβ hβ2 hC₁ hC₂ hΛ hP hE _ hν hνI
  have hSm : MeasurableSet {t | metricEnergy ((cellMeasure δ P).map (bourgainProj t)) κ <
      ENNReal.ofReal (os39Const κ α β C₁ (K * 6 ^ α / m) (6 / ℓ))} :=
    measurableSet_lt (measurable_metricEnergy_map _ κ) measurable_const
  obtain ⟨z, hzF, hzS⟩ := exists_mem_slopeMap_mem hSm (lt_of_lt_of_le (by norm_num) hgood)
  refine ⟨z, hzF, fun Q hQP hQ a ha hcard => ?_⟩
  set T := os39Const κ α β C₁ (K * 6 ^ α / m) (6 / ℓ)
  have hT : 0 < T := os39Const_pos hC₁ hC₂ (by linarith)
  have hcount := os_prop_39_count hδ hκ hC₁ hC₂ (by linarith) hzS hQP hQ ha hcard
  obtain ⟨hne, -⟩ := hFx' z hzF
  set c := z.ofLp 0 - x.ofLp 0
  have himg : configForm (x, z) '' cellUnion2 δ Q =
      (fun y => c * y) '' (bourgainProj (slopeMap x z) '' cellUnion2 δ Q) := by
    rw [image_image]
    exact image_congr fun w _ => configForm_eq hne w
  have hscale := deltaCount_le_mul_deltaCount_mul hδ hne
    ((isCompact_cellUnion2 δ Q).image (continuous_bourgainProj (slopeMap x z))).isBounded
  rw [← himg] at hscale
  have hn := two_mul_ceil_add_one_le hℓ hℓ1 (hFx z hzF).1
  set D := (deltaCount δ (configForm (x, z) '' cellUnion2 δ Q) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hX : a ^ 2 * δ ^ (-κ) / T ≤ 5 / ℓ * D :=
    hcount.trans (hscale.trans (mul_le_mul_of_nonneg_right hn hD))
  rw [div_le_iff₀ hT] at hX
  rw [div_le_iff₀ (by positivity)]
  calc ℓ * (a ^ 2 * δ ^ (-κ)) ≤ ℓ * (5 / ℓ * D * T) := mul_le_mul_of_nonneg_left hX hℓ.le
    _ = D * (5 * T) := by field_simp

end Kolmogorov.PointToSet
