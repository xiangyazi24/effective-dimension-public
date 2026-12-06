/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullEndpoints
import EffectiveDimension.Distance.ShmThmB1

/-!
# Lines, uniformly thin tubes and the seed on a ball

Tools for thin tubes with a positive exponent (Orponen–Shmerkin–Wang, arXiv:2209.00348v1, proof of
Corollary 2.21, with Proposition 2.4 = Shmerkin, arXiv:2003.01636v2, Theorem B.1):

* lines as zero sets of a cross product, and two lines sharing two points;
* `exists_tube_mass_le`: a compactly supported finite measure with no mass on lines puts uniformly small
  mass on thin tubes (Orponen, [28, Lemma 2.1] of OSW);
* `thin_of_line_mass`: if `ν` charges a line `ℓ` and `μ` charges its complement, then `(μ, ν)` has `s`-thin
  tubes (OSW, first case of the proof of Corollary 2.21);
* `shm_thm_B1_ball`: Theorem B.1 for measures supported in any closed ball, by a homothety.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

/-! ## Lines -/

theorem planeCross_self (u : PlanePoint) : planeCross u u = 0 := by
  simp only [planeCross]; ring

theorem planeCross_smul_right (u v : PlanePoint) (a : ℝ) : planeCross u (a • v) = a * planeCross u v := by
  simp only [planeCross, PiLp.smul_apply, smul_eq_mul]; ring

theorem planeCross_smul_left (u v : PlanePoint) (a : ℝ) : planeCross (a • u) v = a * planeCross u v := by
  simp only [planeCross, PiLp.smul_apply, smul_eq_mul]; ring

theorem planeCross_add_left (a b g : PlanePoint) :
    planeCross (a + b) g = planeCross a g + planeCross b g := by
  simp only [planeCross, PiLp.add_apply]; ring

theorem planeCross_sub_right (g a b : PlanePoint) :
    planeCross g (a - b) = planeCross g a - planeCross g b := by
  simp only [planeCross, PiLp.sub_apply]; ring

theorem plane_ne_zero_coord {u : PlanePoint} (hu : u ≠ 0) : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 ≠ 0 := by
  rw [← plane_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hu)

theorem plane_ext {u v : PlanePoint} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- A line is the zero set of the cross product with its direction. -/
theorem mem_lineCarrier_iff {p u : PlanePoint} (hu : u ≠ 0) (z : PlanePoint) :
    z ∈ lineCarrier p u ↔ planeCross (z - p) u = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, planeCross_smul_left, planeCross_self, mul_zero]
  · intro h
    have hn := plane_ne_zero_coord hu
    refine ⟨planeInner (z - p) u / (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2), ?_⟩
    simp only [planeCross, PiLp.sub_apply] at h
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeInner, PiLp.sub_apply]
      field_simp
      linear_combination (u.ofLp 1) * h
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeInner, PiLp.sub_apply]
      field_simp
      linear_combination (-(u.ofLp 0)) * h

theorem measurableSet_lineCarrier {p u : PlanePoint} (hu : u ≠ 0) : MeasurableSet (lineCarrier p u) := by
  have : lineCarrier p u = (fun z => planeCross (z - p) u) ⁻¹' {0} := by
    ext z; simp only [mem_preimage, mem_singleton_iff]; exact mem_lineCarrier_iff hu z
  rw [this]
  refine measurableSet_singleton 0 |>.preimage ?_
  unfold planeCross; fun_prop

theorem IsPlaneAffineLine.measurableSet {L : Set PlanePoint} (hL : IsPlaneAffineLine L) :
    MeasurableSet L := by
  obtain ⟨p, u, hu, rfl⟩ := hL
  exact measurableSet_lineCarrier hu

/-- Two lines through two distinct common points are nested (indeed equal). -/
theorem lineCarrier_subset_of_two {p u q v a b : PlanePoint} (hu : u ≠ 0) (hv : v ≠ 0) (hab : a ≠ b)
    (ha : a ∈ lineCarrier p u) (hb : b ∈ lineCarrier p u) (ha' : a ∈ lineCarrier q v)
    (hb' : b ∈ lineCarrier q v) : lineCarrier q v ⊆ lineCarrier p u := by
  rw [mem_lineCarrier_iff hu] at ha hb
  rw [mem_lineCarrier_iff hv] at ha' hb'
  have hw : planeCross (b - a) u = 0 := by
    rw [show b - a = (b - p) - (a - p) by abel, planeCross_sub_left, ha, hb, sub_zero]
  have hw' : planeCross (b - a) v = 0 := by
    rw [show b - a = (b - q) - (a - q) by abel, planeCross_sub_left, ha', hb', sub_zero]
  have hX : planeCross v u = 0 := by
    have hne : (b - a).ofLp 0 ≠ 0 ∨ (b - a).ofLp 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hab (plane_ext (by simpa [sub_eq_zero] using hc.1) (by simpa [sub_eq_zero] using hc.2)).symm
    simp only [planeCross] at hw hw' ⊢
    rcases hne with h | h
    · refine (mul_eq_zero.1 (?_ : (b - a).ofLp 0 * (v.ofLp 0 * u.ofLp 1 - v.ofLp 1 * u.ofLp 0) = 0)).resolve_left h
      linear_combination (v.ofLp 0) * hw - (u.ofLp 0) * hw'
    · refine (mul_eq_zero.1 (?_ : (b - a).ofLp 1 * (v.ofLp 0 * u.ofLp 1 - v.ofLp 1 * u.ofLp 0) = 0)).resolve_left h
      linear_combination (v.ofLp 1) * hw - (u.ofLp 1) * hw'
  rintro z ⟨t, rfl⟩
  rw [mem_lineCarrier_iff hu]
  obtain ⟨ta, rfl⟩ := (mem_lineCarrier_iff hv a).2 ha'
  have : q + t • v - p = (q + ta • v - p) + (t - ta) • v := by
    rw [sub_smul]; abel
  rw [this, planeCross_add_left, ha, planeCross_smul_left, hX, mul_zero, add_zero]

/-- Two lines on which an atomless measure gives their intersection positive mass are nested. -/
theorem IsPlaneAffineLine.subset_of_measure_inter_pos {μ : Measure PlanePoint}
    (hμ : ∀ x : PlanePoint, μ {x} = 0) {L L' : Set PlanePoint} (hL : IsPlaneAffineLine L)
    (hL' : IsPlaneAffineLine L') (h : 0 < μ (L ∩ L')) : L' ⊆ L := by
  obtain ⟨p, u, hu, rfl⟩ := hL
  obtain ⟨q, v, hv, rfl⟩ := hL'
  have hnt : (lineCarrier p u ∩ lineCarrier q v).Nontrivial := by
    by_contra hc
    rw [not_nontrivial_iff] at hc
    rcases hc.eq_empty_or_singleton with he | ⟨x, hx⟩
    · rw [he, measure_empty] at h; exact lt_irrefl _ h
    · rw [hx, hμ x] at h; exact lt_irrefl _ h
  obtain ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab⟩ := hnt
  exact lineCarrier_subset_of_two hu hv hab ha hb ha' hb'

/-! ## Tubes -/

/-- Sliding the base point of a tube along its axis does not change it. -/
theorem pinLineTube_add_smul {e : PlanePoint} (he : ‖e‖ = 1) (x : PlanePoint) (t r : ℝ) :
    pinLineTube (x + t • e) e r = pinLineTube x e r := by
  ext z
  rw [mem_pinLineTube_iff he, mem_pinLineTube_iff he,
    show z - (x + t • e) = (z - x) - t • e by abel, planeCross_sub_left, planeCross_smul_left,
    planeCross_self, mul_zero, sub_zero]

/-- A tube meeting a point can be based within its width of that point. -/
theorem exists_base_near {e : PlanePoint} (he : ‖e‖ = 1) {x y : PlanePoint} {r : ℝ}
    (hy : y ∈ pinLineTube x e r) : ∃ x', pinLineTube x' e r = pinLineTube x e r ∧ dist y x' < r := by
  obtain ⟨t, ht⟩ := hy
  exact ⟨x + t • e, pinLineTube_add_smul he x t r, ht⟩

/-- The line through `x` with unit direction `e` is the intersection of the tubes around it. -/
theorem iInter_pinLineTube {e : PlanePoint} (he : ‖e‖ = 1) (x : PlanePoint) :
    (⋂ m : ℕ, pinLineTube x e (1 / ((m : ℝ) + 1))) = lineCarrier x e := by
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  ext z
  rw [mem_iInter, mem_lineCarrier_iff he0]
  simp only [mem_pinLineTube_iff he]
  constructor
  · intro h
    by_contra hne
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
    exact lt_irrefl _ ((h m).trans hm)
  · intro h m
    rw [h, abs_zero]; positivity

/-- **Uniformly thin tubes** (Orponen, [28, Lemma 2.1] in OSW): a compactly supported finite measure with no
mass on lines puts uniformly small mass on all thin enough tubes. -/
theorem exists_tube_mass_le {ν : Measure PlanePoint} [IsFiniteMeasure ν] {K : Set PlanePoint}
    (hK : IsCompact K) (hνK : ν Kᶜ = 0) (hline : ∀ L, IsPlaneAffineLine L → ν L = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x e : PlanePoint, ‖e‖ = 1 → ν (pinLineTube x e δ) ≤ ε := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz => by
    have := hR₀ hz; rw [mem_closedBall, dist_zero_right] at this; exact this.trans (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  have hstep : ∀ n : ℕ, ∃ p : PlanePoint × PlanePoint,
      p ∈ closedBall (0 : PlanePoint) (R + 1) ×ˢ sphere (0 : PlanePoint) 1 ∧
      ε < ν (pinLineTube p.1 p.2 (1 / ((n : ℝ) + 1))) := by
    intro n
    obtain ⟨x, e, he, hlt⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    have hpos : 0 < ν (pinLineTube x e (1 / ((n : ℝ) + 1)) ∩ K) := by
      rw [measure_inter_conull hνK]; exact hε.trans hlt
    obtain ⟨y, hyT, hyK⟩ := nonempty_of_measure_ne_zero hpos.ne'
    obtain ⟨x', hx'eq, hdist⟩ := exists_base_near he hyT
    refine ⟨(x', e), ⟨?_, ?_⟩, by rw [hx'eq]; exact hlt⟩
    · have h1 : dist y x' < 1 := hdist.trans_le (by
        rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      rw [mem_closedBall, dist_zero_right]
      have h2 : ‖x'‖ ≤ ‖y‖ + ‖x' - y‖ := by
        have := norm_add_le y (x' - y); rwa [add_sub_cancel] at this
      rw [← dist_eq_norm, dist_comm] at h2
      linarith [hR y hyK]
    · simpa using he
  choose p hpS hpν using hstep
  obtain ⟨q, hqS, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : PlanePoint) (R + 1)).prod (isCompact_sphere (0 : PlanePoint) 1)
      |>.tendsto_subseq hpS
  have he : ‖q.2‖ = 1 := by simpa using hqS.2
  have hq1 : ‖q.1‖ ≤ R + 1 := by simpa using hqS.1
  have he0 : q.2 ≠ 0 := by intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  have hρ : ∀ ρ : ℝ, 0 < ρ → ε ≤ ν (pinLineTube q.1 q.2 ρ) := by
    intro ρ hρ
    have h1 : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
    have h2 : Tendsto (fun k => (p (φ k)).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
    obtain ⟨k1, hk1⟩ := (Metric.tendsto_atTop.1 h1) (ρ / 3) (by positivity)
    obtain ⟨k2, hk2⟩ := (Metric.tendsto_atTop.1 h2) (ρ / (3 * (2 * R + 2))) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < ρ / 3)
    set k := max (max k1 k2) m
    have hφk : m ≤ φ k := (le_max_right _ _).trans (hφ.id_le k)
    have hdk : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      have : (m : ℝ) ≤ φ k := by exact_mod_cast hφk
      gcongr
    refine (hpν (φ k)).le.trans ?_
    rw [← measure_inter_conull hνK]
    apply measure_mono
    rintro z ⟨hzT, hzK⟩
    have he' : ‖(p (φ k)).2‖ = 1 := by simpa using (hpS (φ k)).2
    rw [mem_pinLineTube_iff he'] at hzT
    rw [mem_pinLineTube_iff he]
    set x' := (p (φ k)).1
    set e' := (p (φ k)).2
    have hid : planeCross (z - q.1) q.2 =
        planeCross (z - x') e' + planeCross (x' - q.1) e' + planeCross (z - q.1) (q.2 - e') := by
      simp only [planeCross, PiLp.sub_apply]; ring
    have hA := abs_planeCross_le (x' - q.1) e'
    have hB := abs_planeCross_le (z - q.1) (q.2 - e')
    have hxx : ‖x' - q.1‖ < ρ / 3 := by
      have := hk1 k ((le_max_left _ _).trans (le_max_left _ _)); rwa [dist_eq_norm] at this
    have hee : ‖q.2 - e'‖ < ρ / (3 * (2 * R + 2)) := by
      have := hk2 k ((le_max_right _ _).trans (le_max_left _ _)); rwa [dist_eq_norm, norm_sub_rev] at this
    have hzx : ‖z - q.1‖ ≤ 2 * R + 1 := (norm_sub_le z q.1).trans (by linarith [hR z hzK])
    have hC : ‖z - q.1‖ * ‖q.2 - e'‖ ≤ (2 * R + 2) * (ρ / (3 * (2 * R + 2))) :=
      mul_le_mul (by linarith) hee.le (norm_nonneg _) (by positivity)
    have hC' : (2 * R + 2) * (ρ / (3 * (2 * R + 2))) = ρ / 3 := by field_simp
    rw [he', mul_one] at hA
    rw [hid]
    calc |planeCross (z - x') e' + planeCross (x' - q.1) e' + planeCross (z - q.1) (q.2 - e')|
        ≤ |planeCross (z - x') e'| + |planeCross (x' - q.1) e'| + |planeCross (z - q.1) (q.2 - e')| :=
          abs_add_three _ _ _
      _ < ρ := by
          have : 1 / ((φ k : ℝ) + 1) < ρ / 3 := hdk.trans_lt hm
          linarith
  have hanti : Antitone fun m : ℕ => pinLineTube q.1 q.2 (1 / ((m : ℝ) + 1)) := by
    intro i j hij
    apply pinLineTube_mono
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have hmeas := hanti.measure_iInter (μ := ν)
    (fun m => (measurableSet_pinLineTube _ _ _).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  rw [iInter_pinLineTube he] at hmeas
  have hL := hline _ ⟨q.1, q.2, he0, rfl⟩
  rw [hmeas] at hL
  have : ε ≤ ⨅ m : ℕ, ν (pinLineTube q.1 q.2 (1 / ((m : ℝ) + 1))) :=
    le_iInf fun m => hρ _ (by positivity)
  rw [hL] at this
  exact (lt_irrefl _ (hε.trans_le this))

/-! ## A target line and pins off it -/

theorem lineCarrier_normalize {p u : PlanePoint} (hu : u ≠ 0) :
    lineCarrier p u = lineCarrier p (‖u‖⁻¹ • u) := by
  have hn : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hu)
  have hu' : ‖u‖⁻¹ • u ≠ 0 := smul_ne_zero hn hu
  ext z
  rw [mem_lineCarrier_iff hu, mem_lineCarrier_iff hu', planeCross_smul_right, mul_eq_zero,
    or_iff_right hn]

/-- Two points of a line `ℓ ∌ x` in one tube through `x`, all in a ball of radius `R`, are close. -/
theorem norm_sub_lt_of_line {p u x e y₁ y₂ : PlanePoint} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {R d r : ℝ}
    (hR : 0 < R) (hd : d ≤ |planeCross (x - p) u|) (hr : r < d / 2)
    (hx : ‖x‖ ≤ R) (hy₁ : ‖y₁‖ ≤ R) (hL₁ : planeCross (y₁ - p) u = 0) (hL₂ : planeCross (y₂ - p) u = 0)
    (hT₁ : |planeCross (y₁ - x) e| < r) (hT₂ : |planeCross (y₂ - x) e| < r) :
    ‖y₂ - y₁‖ < 8 * R * r / d := by
  have hd0 : 0 < d := by
    have := abs_nonneg (planeCross (y₁ - x) e); linarith
  -- the angle between the tube and the line
  have ha : planeCross (x - p) u = planeCross (x - y₁) u := by
    rw [show x - p = (x - y₁) + (y₁ - p) by abel, planeCross_add_left, hL₁, add_zero]
  have hdec := planeCross_decomp he (x - y₁) u
  have h1 : |planeInner (x - y₁) e| ≤ 2 * R := by
    have := abs_planeInner_le (x - y₁) e
    rw [he, mul_one] at this
    exact this.trans ((norm_sub_le x y₁).trans (by linarith))
  have h2 : |planeCross (x - y₁) e| < r := by rwa [planeCross_comm_abs, ← planeCross_comm_abs,
    show x - y₁ = -(y₁ - x) by abel, show planeCross (-(y₁ - x)) e = -planeCross (y₁ - x) e by
      simp only [planeCross, PiLp.neg_apply]; ring, abs_neg]
  have h3 : |planeInner e u| ≤ 1 := by
    have := abs_planeInner_le e u; rwa [he, hu, mul_one] at this
  have hang : d / (4 * R) < |planeCross e u| := by
    have hle : d ≤ 2 * R * |planeCross e u| + r := by
      calc d ≤ |planeCross (x - y₁) u| := by rw [← ha]; exact hd
        _ = |planeInner (x - y₁) e * planeCross e u + planeCross (x - y₁) e * planeInner e u| := by rw [hdec]
        _ ≤ |planeInner (x - y₁) e| * |planeCross e u| + |planeCross (x - y₁) e| * |planeInner e u| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 2 * R * |planeCross e u| + r * 1 :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
              (mul_le_mul h2.le h3 (abs_nonneg _) (by linarith [abs_nonneg (planeCross (x - y₁) e)]))
        _ = 2 * R * |planeCross e u| + r := by ring
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  -- the separation along the line
  set v := y₂ - y₁
  have hvu : planeCross v u = 0 := by
    have hv : v = (y₂ - p) - (y₁ - p) := by simp only [v]; abel
    rw [hv, planeCross_sub_left, hL₁, hL₂, sub_zero]
  have hdec2 := planeCross_decomp hu v e
  rw [hvu, zero_mul, add_zero] at hdec2
  have hnorm : ‖v‖ = |planeInner v u| := by
    have := planeInner_sq_add_planeCross_sq v u
    rw [hvu, hu] at this
    have h' : ‖v‖ ^ 2 = |planeInner v u| ^ 2 := by rw [sq_abs]; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h'
  have hve : |planeCross v e| < 2 * r := by
    have hv : v = (y₂ - x) - (y₁ - x) := by simp only [v]; abel
    rw [hv, planeCross_sub_left]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hmul : ‖v‖ * |planeCross e u| < 2 * r := by
    rw [hnorm, planeCross_comm_abs e u, ← abs_mul, ← hdec2]; exact hve
  have hlt : ‖v‖ * (d / (4 * R)) < 2 * r :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hang.le (norm_nonneg _)) hmul
  have : ‖v‖ * (d / (4 * R)) = ‖v‖ * d / (4 * R) := by ring
  rw [this, div_lt_iff₀ (by positivity)] at hlt
  rw [lt_div_iff₀ hd0]
  linarith

/-- **A charged target line** (OSW, first case of the proof of Corollary 2.21): if `ν` charges a line `ℓ` and
`μ` charges its complement, then `(μ, ν)` has `s`-thin tubes. -/
theorem thin_of_line_mass {μ ν : Measure PlanePoint} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {s : ℝ≥0} {C : ℝ} (hν : FrostmanBallBound ν s C) {R : ℝ} (hR : 0 < R)
    (hμR : μ (closedBall (0 : PlanePoint) R)ᶜ = 0) (hνR : ν (closedBall (0 : PlanePoint) R)ᶜ = 0)
    {L : Set PlanePoint} (hL : IsPlaneAffineLine L) (hνL : 0 < ν L) (hμL : 0 < μ Lᶜ) :
    ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧ 0 < μ.prod ν E ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C' * r ^ (s : ℝ)) := by
  obtain ⟨p, u₀, hu₀, rfl⟩ := hL
  rw [lineCarrier_normalize hu₀] at hνL hμL
  set u := ‖u₀‖⁻¹ • u₀
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₀)
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  let A : ℕ → Set PlanePoint := fun n => {x | 1 / ((n : ℝ) + 1) ≤ |planeCross (x - p) u|}
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const (by unfold planeCross; fun_prop)
  have hcov : (lineCarrier p u)ᶜ ⊆ ⋃ n, A n := by
    intro x hx
    rw [mem_compl_iff, mem_lineCarrier_iff hu0] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    exact mem_iUnion.2 ⟨n, hn.le⟩
  obtain ⟨n, hn⟩ : ∃ n, 0 < μ (A n) := by
    by_contra hc
    push Not at hc
    have : μ (⋃ n, A n) = 0 := measure_iUnion_null fun n => le_antisymm (hc n) zero_le
    exact (lt_irrefl _ (hμL.trans_le ((measure_mono hcov).trans this.le)))
  set d : ℝ := 1 / ((n : ℝ) + 1)
  have hd0 : 0 < d := by positivity
  set B := closedBall (0 : PlanePoint) R
  have hLm := measurableSet_lineCarrier (p := p) hu0
  refine ⟨(A n ∩ B) ×ˢ (lineCarrier p u ∩ B), ((hAm n).inter measurableSet_closedBall).prod
    (hLm.inter measurableSet_closedBall), ?_, (2 / d) ^ (s : ℝ) + C * (16 * R / d) ^ (s : ℝ), ?_, ?_⟩
  · rw [Measure.prod_prod, measure_inter_conull hμR, measure_inter_conull hνR]
    exact ENNReal.mul_pos hn.ne' hνL.ne'
  · have := hν.constant_pos; positivity
  intro x e he r hr
  by_cases hx : x ∈ A n ∩ B
  swap
  · rw [mk_preimage_prod_right_eq_empty hx, empty_inter, measure_empty]; exact zero_le
  rw [mk_preimage_prod_right hx]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hC0 := hν.constant_pos
  have hbig : ENNReal.ofReal (C * (16 * R / d) ^ (s : ℝ) * r ^ (s : ℝ)) ≤
      ENNReal.ofReal (((2 / d) ^ (s : ℝ) + C * (16 * R / d) ^ (s : ℝ)) * r ^ (s : ℝ)) := by
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ (2 / d) ^ (s : ℝ) * r ^ (s : ℝ) := by positivity
    nlinarith
  by_cases hrd : d / 2 ≤ r
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 ≤ (2 / d) ^ (s : ℝ) * r ^ (s : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hr.le]
      apply Real.one_le_rpow _ hs0
      rw [div_mul_eq_mul_div, le_div_iff₀ hd0]; linarith
    have : 0 ≤ C * (16 * R / d) ^ (s : ℝ) * r ^ (s : ℝ) := by positivity
    nlinarith
  push Not at hrd
  by_cases hS : (lineCarrier p u ∩ B ∩ pinLineTube x e r).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hS, measure_empty]; exact zero_le
  obtain ⟨y₁, ⟨hy₁L, hy₁B⟩, hy₁T⟩ := hS
  have hxB : ‖x‖ ≤ R := by have := hx.2; rwa [mem_closedBall, dist_zero_right] at this
  have hy₁R : ‖y₁‖ ≤ R := by rwa [mem_closedBall, dist_zero_right] at hy₁B
  have hsub : lineCarrier p u ∩ B ∩ pinLineTube x e r ⊆ ball y₁ (16 * R * r / d) := by
    rintro y₂ ⟨⟨hy₂L, -⟩, hy₂T⟩
    rw [mem_ball, dist_eq_norm]
    have : ‖y₂ - y₁‖ < 8 * R * r / d := norm_sub_lt_of_line hu he hR hx.1 hrd hxB hy₁R ((mem_lineCarrier_iff hu0 _).1 hy₁L)
      ((mem_lineCarrier_iff hu0 _).1 hy₂L) ((mem_pinLineTube_iff he _ _ _).1 hy₁T)
      ((mem_pinLineTube_iff he _ _ _).1 hy₂T)
    have h8 : 8 * R * r / d ≤ 16 * R * r / d := by gcongr; linarith
    linarith
  refine (measure_mono hsub).trans ((hν.bound y₁ _ (by positivity)).trans (le_trans ?_ hbig))
  apply le_of_eq
  congr 1
  rw [show 16 * R * r / d = 16 * R / d * r by ring, Real.mul_rpow (by positivity) hr.le]
  ring

/-! ## Theorem B.1 on any ball -/

/-- The homothety `y ↦ R⁻¹ (y - w)` taking `closedBall w R` onto the unit ball. -/
noncomputable def oswHom (w : PlanePoint) (R : ℝ) (y : PlanePoint) : PlanePoint := R⁻¹ • (y - w)

theorem measurable_oswHom (w : PlanePoint) (R : ℝ) : Measurable (oswHom w R) := by
  unfold oswHom; fun_prop

theorem oswHom_sub_eq {w : PlanePoint} {R : ℝ} (hR : 0 < R) (y z : PlanePoint) :
    oswHom w R y - z = R⁻¹ • (y - (w + R • z)) := by
  unfold oswHom
  rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]; abel

theorem oswHom_inv {w : PlanePoint} {R : ℝ} (hR : 0 < R) (x : PlanePoint) :
    w + R • oswHom w R x = x := by
  unfold oswHom; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel

theorem preimage_oswHom_pinLineTube {w : PlanePoint} {R : ℝ} (hR : 0 < R) {e : PlanePoint} (he : ‖e‖ = 1)
    (x : PlanePoint) (r : ℝ) :
    oswHom w R ⁻¹' pinLineTube x e r = pinLineTube (w + R • x) e (R * r) := by
  ext y
  rw [mem_preimage, mem_pinLineTube_iff he, mem_pinLineTube_iff he, oswHom_sub_eq hR,
    planeCross_smul_left, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR]

theorem preimage_oswHom_ball {w : PlanePoint} {R : ℝ} (hR : 0 < R) (z : PlanePoint) (r : ℝ) :
    oswHom w R ⁻¹' ball z r = ball (w + R • z) (R * r) := by
  ext y
  rw [mem_preimage, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, oswHom_sub_eq hR, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_lt_iff₀ hR]

theorem FrostmanBallBound.map_oswHom {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ} (h : FrostmanBallBound μ t C)
    (w : PlanePoint) {R : ℝ} (hR : 0 < R) :
    FrostmanBallBound (μ.map (oswHom w R)) t (C * R ^ (t : ℝ)) := by
  refine ⟨h.exponent_pos, mul_pos h.constant_pos (Real.rpow_pos_of_pos hR _), fun z r hr => ?_⟩
  rw [Measure.map_apply (measurable_oswHom w R) measurableSet_ball, preimage_oswHom_ball hR]
  refine (h.bound _ _ (mul_pos hR hr)).trans (le_of_eq ?_)
  rw [Real.mul_rpow hR.le hr.le, mul_assoc]

theorem map_oswHom_compl_closedBall {μ : Measure PlanePoint} {w : PlanePoint} {R : ℝ} (hR : 0 < R)
    (hμ : μ (closedBall w R)ᶜ = 0) : (μ.map (oswHom w R)) (closedBall (0 : PlanePoint) 1)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_oswHom w R) measurableSet_closedBall.compl]
  refine measure_mono_null ?_ hμ
  intro y hy
  simp only [mem_preimage, mem_compl_iff, mem_closedBall, dist_zero_right] at hy ⊢
  intro hyw
  apply hy
  unfold oswHom
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one, ← dist_eq_norm]
  exact hyw

/-- **Shmerkin, Theorem B.1, on any ball.** -/
theorem shm_thm_B1_ball {α κ : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hκ0 : 0 < (κ : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (hκ1 : (κ : ℝ) ≤ 1) :
    ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β ≤ (κ : ℝ) * α / 40 ∧
      ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Cμ Cν : ℝ},
        FrostmanBallBound μ α Cμ → FrostmanBallBound ν κ Cν →
        ∀ (w : PlanePoint) (R : ℝ), 0 < R → μ (closedBall w R)ᶜ = 0 → ν (closedBall w R)ᶜ = 0 →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ δt : ℝ, 0 < δt →
        (∀ x e : PlanePoint, ‖e‖ = 1 → ν (pinLineTube x e δt) ≤ ENNReal.ofReal (c * ε)) →
        ∃ G : Set (PlanePoint × PlanePoint), MeasurableSet G ∧
          ENNReal.ofReal (1 - ε) ≤ μ.prod ν G ∧ ∃ K : ℝ, 0 < K ∧
          ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
            ν (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (K * r ^ β) := by
  obtain ⟨c, β, hc, hβ, hβle, hB⟩ := shm_thm_B1 hα0 hκ0 hα1 hκ1
  refine ⟨c, β, hc, hβ, hβle, fun μ ν _ _ Cμ Cν hμ hν w R hR hμR hνR ε hε hε1 δt hδt htube => ?_⟩
  set h := oswHom w R
  have hh : Measurable h := measurable_oswHom w R
  obtain ⟨G', hG', hm, K, hK, hb⟩ := hB (μ.map h) (ν.map h) (hμ.map_oswHom w hR) (hν.map_oswHom w hR)
    (map_oswHom_compl_closedBall hR hμR) (map_oswHom_compl_closedBall hR hνR) ε hε hε1 (δt / R)
    (by positivity) fun x e he => by
      rw [Measure.map_apply hh (measurableSet_pinLineTube _ _ _), preimage_oswHom_pinLineTube hR he,
        mul_div_cancel₀ _ hR.ne']
      exact htube _ e he
  refine ⟨Prod.map h h ⁻¹' G', (hh.prodMap hh) hG', ?_, K / R ^ β, by positivity, ?_⟩
  · rw [Measure.map_prod_map μ ν hh hh, Measure.map_apply (hh.prodMap hh) hG'] at hm
    exact hm
  · intro x e he r hr
    have hT : pinLineTube x e r = h ⁻¹' pinLineTube (h x) e (r / R) := by
      rw [preimage_oswHom_pinLineTube hR he, oswHom_inv hR, mul_div_cancel₀ _ hR.ne']
    have := hb (h x) e he (r / R) (by positivity)
    rw [Measure.map_apply hh ((measurableSet_pinLineTube _ _ _).inter
      (measurable_prodMk_left hG'))] at this
    rw [hT]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rfl
    · congr 1
      rw [Real.div_rpow hr.le hR.le]; ring

end Kolmogorov.PointToSet
