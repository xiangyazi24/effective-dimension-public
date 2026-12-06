/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakWolffAngular
import EffectiveDimension.Distance.RadialArcLengthFinite

/-!
# Wolff's two-annulus lemma

Cholak et al., arXiv:2509.05211v2, Lemma 2. Radially projecting the
intersection onto the first circle places its angles in two intervals,
one per semicircle about the line of centers. Subdividing these intervals
gives arcs with the specified angular width. At the first center the
radial projection uses a fixed unit direction.
-/

namespace Kolmogorov.PointToSet.Cholak

open Set

/-- The open `ε`-neighborhood of a circle, in radial coordinates. -/
def wolffOpenAnnulus (x : PlanePoint) (r ε : ℝ) : Set PlanePoint :=
  {y | |dist y x - r| < ε}

/-- The circle centered at `x` of radius `r` over the closed angular
interval from `a` to `a + w`. Its arc length is `r * w` for
`0 ≤ w ≤ 2 * Real.pi`, including a full circle at equality. -/
def wolffCircularArc (x : PlanePoint) (r a w : ℝ) : Set PlanePoint :=
  (fun θ => x + r • angularDirection θ) '' Icc a (a + w)

/-- The radial direction from `x` to `y`, with a unit direction assigned
at the center to keep the radial projection on the circle. -/
noncomputable def wolffRadialDirection (x y : PlanePoint) : PlanePoint := by
  classical
  exact if y = x then angularDirection 0 else pinnedRadialDirection x y

/-- Every radial direction in the covering construction has unit norm. -/
theorem wolffRadialDirection_unit (x y : PlanePoint) : ‖wolffRadialDirection x y‖ = 1 := by
  by_cases h : y = x
  · rw [wolffRadialDirection, ite_eq_left h, norm_angularDirection]
  · rw [wolffRadialDirection, ite_eq_right h]
    exact pinnedRadialDirection_unit x y (Ne.symm h)

private theorem dist_center_add_smul (x u : PlanePoint) (r : ℝ) (hu : ‖u‖ = 1) :
    dist (x + r • u) x = |r| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu, mul_one]

/-- The angular parametrization keeps each arc on its defining circle. -/
theorem wolffCircularArc_subset_sphere (x : PlanePoint) {r : ℝ} (hr : 0 ≤ r) (a w : ℝ) :
    wolffCircularArc x r a w ⊆ Metric.sphere x r := by
  rintro _ ⟨θ, _, rfl⟩
  rw [Metric.mem_sphere, dist_center_add_smul _ _ _ (norm_angularDirection θ), abs_of_nonneg hr]

private theorem radius_smul_radialDirection (x y : PlanePoint) :
    dist y x • wolffRadialDirection x y = y - x := by
  by_cases h : y = x
  · simp only [h, dist_self, zero_smul, sub_self]
  · have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    rw [dist_eq_norm, wolffRadialDirection, ite_eq_right h, pinnedRadialDirection,
      smul_smul, mul_inv_cancel₀ hn, one_smul]

private theorem radial_displacement (x y : PlanePoint) (r : ℝ) :
    dist (x + r • wolffRadialDirection x y) y = |r - dist y x| := by
  let u := wolffRadialDirection x y
  have hy : dist y x • u = y - x := radius_smul_radialDirection x y
  have he : x + r • u - y = (r - dist y x) • u := by
    rw [sub_smul, hy]
    abel
  change dist (x + r • u) y = _
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, wolffRadialDirection_unit, mul_one]

/-- The radial definition of the annulus agrees with the open
metric neighborhood of the circle, even for thickness above the radius. -/
theorem mem_wolffOpenAnnulus_iff (x y : PlanePoint) {r ε : ℝ} (hr : 0 ≤ r) :
    y ∈ wolffOpenAnnulus x r ε ↔ ∃ z ∈ Metric.sphere x r, dist y z < ε := by
  constructor
  · intro hy
    let z := x + r • wolffRadialDirection x y
    refine ⟨z, Metric.mem_sphere.2 ?_, ?_⟩
    · rw [dist_center_add_smul _ _ _ (wolffRadialDirection_unit x y), abs_of_nonneg hr]
    · rw [dist_comm, radial_displacement x y r, abs_sub_comm]
      exact hy
  · rintro ⟨z, hz, hdist⟩
    change |dist y x - r| < ε
    rw [← Metric.mem_sphere.mp hz]
    have h := pinnedDistance_reverse_triangle x y z
    rw [dist_comm x y, dist_comm x z] at h
    exact h.trans_lt hdist

private theorem exists_angular_coordinate {e : PlanePoint} (he : ‖e‖ = 1) :
    ∃ α ∈ Icc (-Real.pi) Real.pi, angularDirection α = e := by
  apply sphere_subset_angularDirection_image_Icc
  simpa only [Metric.mem_sphere, dist_zero_right] using he

private theorem angularDirection_add_turn (β : ℝ) :
    angularDirection (β + 2 * Real.pi) = angularDirection β := by
  ext i
  fin_cases i
  · exact Real.cos_add_two_pi β
  · exact Real.sin_add_two_pi β

private theorem exists_relative_angular_coordinate {α : ℝ} {e : PlanePoint}
    (hα : α ∈ Icc (-Real.pi) Real.pi) (he : ‖e‖ = 1) :
    ∃ θ ∈ Icc (-Real.pi) Real.pi, angularDirection (α + θ) = e := by
  obtain ⟨β, hβ, heq⟩ := exists_angular_coordinate he
  by_cases hlow : β - α < -Real.pi
  · refine ⟨β - α + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
    · linarith only [hα.2, hβ.1, Real.pi_pos]
    · linarith only [hlow]
    · rw [show α + (β - α + 2 * Real.pi) = β + 2 * Real.pi by ring,
        angularDirection_add_turn, heq]
  · by_cases hhigh : Real.pi < β - α
    · refine ⟨β - α - 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
      · linarith only [hhigh]
      · linarith only [hα.1, hβ.2, Real.pi_pos]
      · have hturn := (angularDirection_add_turn (β - 2 * Real.pi)).symm
        rw [sub_add_cancel] at hturn
        rw [show α + (β - α - 2 * Real.pi) = β - 2 * Real.pi by ring, hturn, heq]
    · refine ⟨β - α, ⟨le_of_not_gt hlow, le_of_not_gt hhigh⟩, ?_⟩
      rw [show α + (β - α) = β by ring, heq]

private theorem angular_inner (α θ : ℝ) :
    inner ℝ (angularDirection (α + θ)) (angularDirection α) = Real.cos θ := by
  calc
    _ = Real.cos ((α + θ) - α) := by
      rw [Real.cos_sub]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, angularDirection,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    _ = Real.cos θ := by congr 1; ring

private theorem radial_projection_angle {x z y : PlanePoint} {r R ε α θ : ℝ}
    (hr : 0 ≤ r)
    (hα : angularDirection α = wolffRadialDirection x z)
    (hθ : angularDirection (α + θ) = wolffRadialDirection x y)
    (hy : y ∈ wolffOpenAnnulus x r ε ∩ wolffOpenAnnulus z R ε) :
    WolffAngleAdmissible r R (dist z x) ε θ := by
  let p : PlanePoint := x + r • angularDirection (α + θ)
  let h : ℝ := dist z x
  have hp : dist p x = r := by
    change dist (x + r • angularDirection (α + θ)) x = r
    rw [dist_center_add_smul _ _ _ (norm_angularDirection _), abs_of_nonneg hr]
  have hrad : dist p y < ε := by
    change dist (x + r • angularDirection (α + θ)) y < ε
    rw [hθ, radial_displacement x y r, abs_sub_comm]
    exact hy.1
  have hband : |dist p z - R| ≤ 2 * ε := by
    have ht := abs_sub_le (dist p z) (dist y z) R
    have hb := abs_dist_sub_le p y z
    have hf : |dist y z - R| < ε := hy.2
    linarith only [ht, hb, hf, hrad]
  have hbase : z - x = h • angularDirection α := by
    rw [hα]
    exact (radius_smul_radialDirection x z).symm
  have hpz : p - z = r • angularDirection (α + θ) - h • angularDirection α := by
    rw [← hbase]
    dsimp [p]
    abel
  refine ⟨dist p z, ⟨?_, ?_⟩, hband, ?_⟩
  · linarith only [dist_triangle p z x, hp]
  · simpa only [hp, dist_comm x z] using (dist_triangle p x z)
  · change dist p z ^ 2 = r ^ 2 + h ^ 2 - 2 * r * h * Real.cos θ
    rw [dist_eq_norm, hpz, norm_sub_sq_real, norm_smul, norm_smul,
      norm_angularDirection, norm_angularDirection, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, angular_inner]
    ring

private theorem subdivide_angular_interval (a w θ : ℝ) (n : ℕ)
    (hlo : a ≤ θ) (hhi : θ ≤ a + ((n + 1 : ℕ) : ℝ) * w) :
    ∃ i : Fin (n + 1), θ ∈ Icc (a + (i.val : ℝ) * w) (a + (i.val : ℝ) * w + w) := by
  induction n with
  | zero =>
    exact ⟨0, by simpa using hlo, by simpa using hhi⟩
  | succ n ih =>
    by_cases h : θ ≤ a + ((n + 1 : ℕ) : ℝ) * w
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩
    · refine ⟨Fin.last (n + 1), (lt_of_not_ge h).le, ?_⟩
      change θ ≤ a + ((n + 1 : ℕ) : ℝ) * w + w
      calc
        θ ≤ a + ((n + 1 + 1 : ℕ) : ℝ) * w := hhi
        _ = a + ((n + 1 : ℕ) : ℝ) * w + w := by push_cast; ring

private theorem annulus_arc_cover_of_dist {x z : PlanePoint} {r R ε : ℝ}
    (hr : r ∈ Icc (99 / 100 : ℝ) (101 / 100))
    (hxz : dist z x ≤ 1 / 50) (hε : 0 < ε) :
    ∃ starts : Fin 16 ⊕ Fin 16 → ℝ,
      ∀ y ∈ wolffOpenAnnulus x r ε ∩ wolffOpenAnnulus z R ε,
        ∃ i, x + r • wolffRadialDirection x y ∈
          wolffCircularArc x r (starts i) (wolffAngularWidth r R (dist z x) ε) := by
  let h := dist z x
  let w := wolffAngularWidth r R h ε
  let S := Icc (0 : ℝ) Real.pi ∩ {θ | WolffAngleAdmissible r R h ε θ}
  let a := sInf S
  have hbdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  have hS (θ : ℝ) (hθ : θ ∈ S) : θ ∈ Icc a (a + 16 * w) := by
    refine ⟨csInf_le hbdd hθ, ?_⟩
    have hleft : θ - 16 * w ≤ a := by
      apply le_csInf ⟨θ, hθ⟩
      intro b hb
      by_cases hle : b ≤ θ
      · have hs := wolff_angular_span hr ⟨dist_nonneg, hxz⟩ hε
          hb.1.1 hle hθ.1.2 hb.2 hθ.2
        change θ - b ≤ 16 * w at hs
        linarith only [hs]
      · have hw := wolffAngularWidth_pos r R h hε
        change 0 < w at hw
        linarith only [lt_of_not_ge hle, hw]
    linarith only [hleft]
  have hsplit (θ : ℝ) (hθ : θ ∈ S) :
      ∃ i : Fin 16, θ ∈ Icc (a + (i.val : ℝ) * w) (a + (i.val : ℝ) * w + w) := by
    have hh := (hS θ hθ).2
    exact subdivide_angular_interval a w θ 15 (hS θ hθ).1 (by exact_mod_cast hh)
  obtain ⟨α, hα, hαeq⟩ := exists_angular_coordinate (wolffRadialDirection_unit x z)
  refine ⟨Sum.elim (fun i : Fin 16 => α + (a + (i.val : ℝ) * w))
    (fun i : Fin 16 => α - (a + (i.val : ℝ) * w + w)), ?_⟩
  intro y hy
  obtain ⟨θ, hθ, hθeq⟩ := exists_relative_angular_coordinate hα (wolffRadialDirection_unit x y)
  have hrad : WolffAngleAdmissible r R h ε θ :=
    radial_projection_angle (by linarith only [hr.1]) hαeq hθeq hy
  rcases le_total 0 θ with hpos | hneg
  · obtain ⟨i, hi⟩ := hsplit θ ⟨⟨hpos, hθ.2⟩, hrad⟩
    refine ⟨Sum.inl i, α + θ, ⟨?_, ?_⟩, ?_⟩
    · change α + (a + (i.val : ℝ) * w) ≤ α + θ
      linarith only [hi.1]
    · change α + θ ≤ α + (a + (i.val : ℝ) * w) + w
      linarith only [hi.2]
    · exact congrArg (fun u : PlanePoint => x + r • u) hθeq
  · have hrad' := (wolffAngleAdmissible_neg r R h ε θ).2 hrad
    obtain ⟨i, hi⟩ := hsplit (-θ) ⟨⟨by linarith only [hneg], by linarith only [hθ.1]⟩, hrad'⟩
    refine ⟨Sum.inr i, α + θ, ⟨?_, ?_⟩, ?_⟩
    · change α - (a + (i.val : ℝ) * w + w) ≤ α + θ
      linarith only [hi.2]
    · change α + θ ≤ α - (a + (i.val : ℝ) * w + w) + w
      linarith only [hi.1]
    · exact congrArg (fun u : PlanePoint => x + r • u) hθeq

private theorem cholak_center_distance {x z : PlanePoint}
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) (1 / 100))
    (hz : ∀ i, z i ∈ Icc (0 : ℝ) (1 / 100)) :
    dist z x ≤ 1 / 50 := by
  have hcoord (i : Fin 2) : |z i - x i| ≤ 1 / 100 := by
    apply abs_le.2
    exact ⟨by linarith only [(hz i).1, (hx i).2], by linarith only [(hz i).2, (hx i).1]⟩
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 50)).1
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs]
  have hsq (i : Fin 2) := (sq_le_sq₀ (abs_nonneg (z i - x i))
    (by norm_num : (0 : ℝ) ≤ 1 / 100)).2 (hcoord i)
  linarith only [hsq 0, hsq 1]

/-- Wolff's lemma, Cholak et al., arXiv:2509.05211v2, Lemma 2.
Thirty-two arcs of the prescribed length cover the radial image of the
intersection. The angular widths are at most a full turn. The radius
of the second circle needs no bounds, and at the first center the
radial image uses `wolffRadialDirection`. -/
theorem cholak_lemma2 {x z : PlanePoint} {r R ε : ℝ}
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) (1 / 100))
    (hz : ∀ i, z i ∈ Icc (0 : ℝ) (1 / 100))
    (hr : r ∈ Icc (99 / 100 : ℝ) (101 / 100)) (hε : 0 < ε) :
    ∃ starts : Fin 16 ⊕ Fin 16 → ℝ,
      ∀ y ∈ wolffOpenAnnulus x r ε ∩ wolffOpenAnnulus z R ε,
        ∃ i, x + r • wolffRadialDirection x y ∈
          wolffCircularArc x r (starts i) (wolffAngularWidth r R (dist z x) ε) :=
  annulus_arc_cover_of_dist hr (cholak_center_distance hx hz) hε

/-- The arc length in the statement of Lemma 2, obtained from its angular width. -/
theorem cholak_lemma2_arc_length (r R h ε : ℝ) :
    r * wolffAngularWidth r R h ε =
      2 * Real.pi * r * ε / Real.sqrt (max (h + |r - R|) ε * max |h - (|r - R|)| ε) := by
  unfold wolffAngularWidth
  ring

/-- Off the first center, Wolff's covering uses the normalized radial
vector in the printed statement. -/
theorem cholak_lemma2_off_center {x z : PlanePoint} {r R ε : ℝ}
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) (1 / 100))
    (hz : ∀ i, z i ∈ Icc (0 : ℝ) (1 / 100))
    (hr : r ∈ Icc (99 / 100 : ℝ) (101 / 100)) (hε : 0 < ε) :
    ∃ starts : Fin 16 ⊕ Fin 16 → ℝ,
      ∀ y ∈ wolffOpenAnnulus x r ε ∩ wolffOpenAnnulus z R ε, y ≠ x →
        ∃ i, x + r • pinnedRadialDirection x y ∈
          wolffCircularArc x r (starts i) (wolffAngularWidth r R (dist z x) ε) := by
  obtain ⟨starts, hcover⟩ := cholak_lemma2 (R := R) hx hz hr hε
  refine ⟨starts, fun y hy hne => ?_⟩
  simpa only [wolffRadialDirection, ite_eq_right hne] using hcover y hy

/-- If the annulus is no thicker than its radius, its center is absent. -/
theorem ne_center_of_mem_wolffOpenAnnulus {x y : PlanePoint} {r ε : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r) (hy : y ∈ wolffOpenAnnulus x r ε) : y ≠ x := by
  intro heq
  change |dist y x - r| < ε at hy
  rw [heq, dist_self, zero_sub, abs_neg, abs_of_nonneg (hε.le.trans hεr)] at hy
  exact (not_lt_of_ge hεr) hy

/-- Two unit circles centered at zero with thickness two contain their
common center. A radial direction totalized by zero at the center
places its image outside every circular arc. -/
theorem cholak_lemma2_zero_direction_counterexample :
    (0 : PlanePoint) ∈ wolffOpenAnnulus 0 1 2 ∩ wolffOpenAnnulus 0 1 2 ∧
      ∀ a w, (0 + (1 : ℝ) • pinnedRadialDirection 0 0 : PlanePoint) ∉
        wolffCircularArc 0 1 a w := by
  constructor
  · constructor <;> norm_num [wolffOpenAnnulus]
  · intro a w ha
    have hs := wolffCircularArc_subset_sphere (0 : PlanePoint) (by norm_num : 0 ≤ (1 : ℝ)) a w ha
    norm_num [pinnedRadialDirection, Metric.mem_sphere] at hs

end Kolmogorov.PointToSet.Cholak
