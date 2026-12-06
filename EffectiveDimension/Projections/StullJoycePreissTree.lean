/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullJoycePreissCluster

/-! # The level-by-level cluster construction

In a compact set `A` all of whose
relative balls have infinite packing premeasure, replace every point of a finite level by a
cluster from `exists_jpCluster`. The limit set `K ⊆ A` is compact with
`0 < P₀(K) < ∞`.
-/

set_option linter.unusedSectionVars false

namespace Kolmogorov.PointToSet

open Set Metric Filter Topology
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Gaps in finite sets -/

theorem jpGap_eq_inf [DecidableEq V] (y : V) (C : Finset V) :
    jpGap y C = (C.erase y).inf (edist y) := by
  refine le_antisymm (Finset.le_inf fun z hz => jpGap_le (Finset.mem_of_mem_erase hz)
    (Finset.ne_of_mem_erase hz)) (le_jpGap fun z hz hne => Finset.inf_le (Finset.mem_erase.2 ⟨hne, hz⟩))

theorem jpGap_pos (y : V) (C : Finset V) : 0 < jpGap y C := by
  classical
  rw [jpGap_eq_inf, Finset.lt_inf_iff ENNReal.zero_lt_top]
  intro z hz
  exact edist_pos.2 (Finset.ne_of_mem_erase hz).symm

theorem jpGap_lt_top {y : V} {C : Finset V} (_hy : y ∈ C) (hC : 2 ≤ C.card) : jpGap y C < ⊤ := by
  obtain ⟨z, hz, hne⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) y
  exact (jpGap_le hz hne).trans_lt (edist_lt_top y z)

theorem jpGap_attained {y : V} {C : Finset V} (h : jpGap y C ≠ ⊤) :
    ∃ z ∈ C, z ≠ y ∧ jpGap y C = edist y z := by
  classical
  rw [jpGap_eq_inf] at h ⊢
  by_cases hne : (C.erase y).Nonempty
  · obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_inf _ hne (edist y)
    exact ⟨z, Finset.mem_of_mem_erase hz, Finset.ne_of_mem_erase hz, hzeq⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.inf_empty] at h
    exact absurd rfl h

/-- If every competitor of `y` in `U` is matched by a competitor of `x` in `P` at comparable
distance, the gaps compare. -/
theorem jpGap_le_mul {y x : V} {U P : Finset V} {c : ℝ≥0∞} (hc : c ≠ 0)
    (h : ∀ x' ∈ P, x' ≠ x → ∃ y' ∈ U, y' ≠ y ∧ edist y y' ≤ c * edist x x') :
    jpGap y U ≤ c * jpGap x P := by
  by_cases htop : jpGap x P = ⊤
  · rw [htop, ENNReal.mul_top hc]; exact le_top
  · obtain ⟨x', hx', hne, heq⟩ := jpGap_attained htop
    obtain ⟨y', hy', hne', hle⟩ := h x' hx' hne
    rw [heq]; exact (jpGap_le hy' hne').trans hle

theorem min_one_rpow_mul_le {s : ℝ} (hs : 0 < s) {c g : ℝ≥0∞} (hc : 1 ≤ c) {t : ℝ≥0∞}
    (ht : t ≤ c * g) : min t 1 ^ s ≤ c ^ s * min g 1 ^ s := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
  refine ENNReal.rpow_le_rpow ?_ hs.le
  rcases le_total g 1 with hg | hg
  · rw [min_eq_left hg]; exact (min_le_left _ _).trans ht
  · rw [min_eq_right hg, mul_one]; exact (min_le_right _ _).trans hc

/-! ## The data of the construction -/

/-- The data of the construction. -/
structure JPData (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  s : ℝ
  hs : 0 < s
  A : Set V
  hA : ∀ x ∈ A, ∀ ρ > 0, ppre s (A ∩ ball x ρ) = ⊤
  x0 : V
  hx0 : x0 ∈ A
  θ : ℕ → ℝ
  ε : ℕ → ℝ
  hθ0 : ∀ j, 0 < θ j
  hθ1 : ∀ j, θ j ≤ 1 / 16
  hε1 : ∀ j, ε j < 1
  hθε : ∀ j, 2 * (2 * θ j) ^ s ≤ ε j
  hεlow : ∀ j, (2 : ℝ) ^ (-(1 / 2 : ℝ) ^ (j + 1)) ≤ 1 - ε j
  hθup : ∀ j, (1 + 4 * θ j) ^ s ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) ^ (j + 1))

/-- A node of the construction. -/
structure JPNode (V : Type*) where
  pt : V
  r : ℝ
  depth : ℕ
  ppt : V
  pr : ℝ

namespace JPData

variable (D : JPData V)

open Classical in
/-- The cluster replacing `x` at scale `r` and depth `j`. -/
noncomputable def cl (x : V) (r : ℝ) (j : ℕ) : Finset V :=
  if h : x ∈ D.A ∧ 0 < r then
    Classical.choose (exists_jpCluster D.hs D.hA h.1 h.2 (D.hθ0 j) (D.hε1 j) (D.hθε j))
  else ∅

theorem cl_spec {x : V} {r : ℝ} (j : ℕ) (hx : x ∈ D.A) (hr : 0 < r) :
    (D.cl x r j : Set V) ⊆ D.A ∩ ball x (D.θ j * r) ∧ 2 ≤ (D.cl x r j).card ∧
      ENNReal.ofReal (1 - D.ε j) * ENNReal.ofReal r ^ D.s ≤ jpSum D.s (D.cl x r j) ∧
      ∀ U ⊆ D.cl x r j, 2 ≤ U.card → jpSum D.s U ≤ ENNReal.ofReal r ^ D.s := by
  have h : x ∈ D.A ∧ 0 < r := ⟨hx, hr⟩
  rw [cl, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec (exists_jpCluster D.hs D.hA h.1 h.2 (D.hθ0 j) (D.hε1 j) (D.hθε j))

/-- The child node of `ν` at the point `y`. -/
noncomputable def child (ν : JPNode V) (y : V) : JPNode V :=
  ⟨y, (jpGap y (D.cl ν.pt ν.r ν.depth)).toReal, ν.depth + 1, ν.pt, ν.r⟩

open Classical in
/-- The children of a node. -/
noncomputable def children (ν : JPNode V) : Finset (JPNode V) :=
  (D.cl ν.pt ν.r ν.depth).image (D.child ν)

open Classical in
/-- The levels of the construction. -/
noncomputable def level (D : JPData V) : ℕ → Finset (JPNode V)
  | 0 => {⟨D.x0, 1, 0, D.x0, 1⟩}
  | j + 1 => (level D j).biUnion D.children

open Classical in
/-- The points of a level. -/
noncomputable def pts (j : ℕ) : Finset V := (D.level j).image JPNode.pt

/-- A node with the standing properties at depth `j`. -/
def Good (j : ℕ) (ν : JPNode V) : Prop :=
  ν.depth = j ∧ ν.pt ∈ D.A ∧ 0 < ν.r ∧ ν.r ≤ (1 / 8 : ℝ) ^ j

theorem child_injective (ν : JPNode V) : Function.Injective (D.child ν) := by
  intro y y' h
  have := congrArg JPNode.pt h
  simpa [child] using this

theorem mem_children {ν μ : JPNode V} :
    μ ∈ D.children ν ↔ ∃ y ∈ D.cl ν.pt ν.r ν.depth, D.child ν y = μ := by
  classical
  simp [children]

/-- Properties of a child of a good node. -/
theorem child_props {j : ℕ} {ν : JPNode V} (hν : D.Good j ν) {y : V}
    (hy : y ∈ D.cl ν.pt ν.r ν.depth) :
    D.Good (j + 1) (D.child ν y) ∧ dist y ν.pt < D.θ j * ν.r ∧
      (D.child ν y).r < 2 * D.θ j * ν.r ∧
      ENNReal.ofReal (D.child ν y).r = jpGap y (D.cl ν.pt ν.r ν.depth) ∧
      (D.child ν y).ppt = ν.pt := by
  obtain ⟨hd, hA, hr, hr8⟩ := hν
  obtain ⟨hsub, hcard, -, -⟩ := D.cl_spec ν.depth hA hr
  rw [hd] at hsub hcard hy
  have hyA := hsub hy
  have hball : ∀ z ∈ D.cl ν.pt ν.r j, dist z ν.pt < D.θ j * ν.r := fun z hz =>
    mem_ball.1 (hsub hz).2
  set C := D.cl ν.pt ν.r ν.depth with hC
  have hCj : C = D.cl ν.pt ν.r j := by rw [hC, hd]
  have hlt : jpGap y C < ⊤ := jpGap_lt_top (by rw [hCj]; exact hy) (by rw [hCj]; exact hcard)
  have hpos : 0 < jpGap y C := jpGap_pos y C
  have hofr : ENNReal.ofReal (D.child ν y).r = jpGap y C := by
    simp only [child]; rw [ENNReal.ofReal_toReal hlt.ne]
  have hsmall : (D.child ν y).r < 2 * D.θ j * ν.r := by
    obtain ⟨z, hz, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (D.cl ν.pt ν.r j).card) y
    have h1 : jpGap y C ≤ edist y z := jpGap_le (by rw [hCj]; exact hz) hne
    have h2 : dist y z < 2 * D.θ j * ν.r := by
      have := dist_triangle_right y z ν.pt
      linarith [hball y hy, hball z hz]
    have h3 : (D.child ν y).r ≤ dist y z := by
      rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, hofr, ← edist_dist]; exact h1
    linarith
  have hθ1 := D.hθ1 j
  have hθ0 := D.hθ0 j
  refine ⟨⟨by simp [child, hd], hyA.1, ?_, ?_⟩, hball y hy, hsmall, hofr, rfl⟩
  · simp only [child]; exact ENNReal.toReal_pos hpos.ne' hlt.ne
  · rw [pow_succ]
    have : 2 * D.θ j * ν.r ≤ ν.r * (1 / 8) := by nlinarith
    linarith

open Classical in
/-- The invariants of a level. -/
structure Inv (j : ℕ) : Prop where
  good : ∀ ν ∈ D.level j, D.Good j ν
  gap : ∀ ν ∈ D.level j, ENNReal.ofReal ν.r ≤ jpGap ν.pt (D.pts j)
  inj : Set.InjOn JPNode.pt (D.level j : Set (JPNode V))
  low : ENNReal.ofReal ((2 : ℝ) ^ (-(1 - (1 / 2 : ℝ) ^ j))) ≤
    ∑ ν ∈ D.level j, ENNReal.ofReal ν.r ^ D.s
  up : ∀ U ⊆ D.level j, jpCap D.s (U.image JPNode.pt) ≤
    ENNReal.ofReal ((2 : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j))

variable {D}

theorem mem_pts {j : ℕ} {ν : JPNode V} (hν : ν ∈ D.level j) : ν.pt ∈ D.pts j := by
  classical
  exact Finset.mem_image_of_mem _ hν

/-- Distinct nodes of a level are at least their scales apart. -/
theorem Inv.scale_le_dist {j : ℕ} (hI : D.Inv j) {ν ν' : JPNode V} (hν : ν ∈ D.level j)
    (hν' : ν' ∈ D.level j) (hne : ν ≠ ν') : ν.r ≤ dist ν.pt ν'.pt := by
  have hpt : ν'.pt ≠ ν.pt := fun h => hne (hI.inj hν hν' h.symm)
  have h1 := (hI.gap ν hν).trans (jpGap_le (D.mem_pts hν') hpt)
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1

theorem Inv.dist_pos {j : ℕ} (hI : D.Inv j) {ν ν' : JPNode V} (hν : ν ∈ D.level j)
    (hν' : ν' ∈ D.level j) (hne : ν ≠ ν') : 0 < dist ν.pt ν'.pt :=
  lt_of_lt_of_le (hI.good ν hν).2.2.1 (hI.scale_le_dist hν hν' hne)

theorem level_zero_inv : D.Inv 0 := by
  classical
  have hlev : D.level 0 = {⟨D.x0, 1, 0, D.x0, 1⟩} := rfl
  have hpts : D.pts 0 = {D.x0} := by simp [pts, hlev]
  refine ⟨fun ν hν => ?_, fun ν hν => ?_, fun ν hν ν' hν' _ => ?_, ?_, fun U hU => ?_⟩
  · rw [hlev, Finset.mem_singleton] at hν; subst hν
    exact ⟨rfl, D.hx0, one_pos, by norm_num⟩
  · rw [hlev, Finset.mem_singleton] at hν; subst hν
    rw [hpts, jpGap_singleton]; exact le_top
  · rw [Finset.mem_coe, hlev, Finset.mem_singleton] at hν hν'; rw [hν, hν']
  · rw [hlev, Finset.sum_singleton]; simp
  · rw [hlev] at hU
    rcases Finset.subset_singleton_iff.1 hU with h | h
    · simp [h, jpCap]
    · simp [h, jpCap, jpGap_singleton]

/-! ## The induction step -/

theorem mem_level_succ {j : ℕ} {μ : JPNode V} :
    μ ∈ D.level (j + 1) ↔ ∃ ν ∈ D.level j, μ ∈ D.children ν := by
  classical
  simp [level]

/-- Parents of nodes of the next level. -/
theorem Inv.parent {j : ℕ} (_hI : D.Inv j) {μ : JPNode V} (hμ : μ ∈ D.level (j + 1)) :
    ∃ ν ∈ D.level j, ∃ y ∈ D.cl ν.pt ν.r ν.depth, D.child ν y = μ := by
  obtain ⟨ν, hν, hμν⟩ := (D.mem_level_succ).1 hμ
  exact ⟨ν, hν, (D.mem_children).1 hμν⟩

/-- Cross-cluster distances. -/
theorem Inv.cross {j : ℕ} (hI : D.Inv j) {ν ν' : JPNode V} (hν : ν ∈ D.level j)
    (hν' : ν' ∈ D.level j) (hne : ν ≠ ν') {y y' : V} (hy : dist y ν.pt < D.θ j * ν.r)
    (hy' : dist y' ν'.pt < D.θ j * ν'.r) :
    (1 - 2 * D.θ j) * dist ν.pt ν'.pt ≤ dist y y' ∧
      dist y y' ≤ (1 + 2 * D.θ j) * dist ν.pt ν'.pt := by
  have h1 := hI.scale_le_dist hν hν' hne
  have h2 := hI.scale_le_dist hν' hν hne.symm
  rw [dist_comm ν'.pt] at h2
  have hθ0 := (D.hθ0 j).le
  have e1 : D.θ j * ν.r ≤ D.θ j * dist ν.pt ν'.pt := mul_le_mul_of_nonneg_left h1 hθ0
  have e2 : D.θ j * ν'.r ≤ D.θ j * dist ν.pt ν'.pt := mul_le_mul_of_nonneg_left h2 hθ0
  constructor
  · have := dist_triangle4 ν.pt y y' ν'.pt
    rw [dist_comm ν.pt y] at this
    nlinarith
  · have := dist_triangle4 y ν.pt ν'.pt y'
    rw [dist_comm ν'.pt y'] at this
    nlinarith

theorem Inv.succ {j : ℕ} (hI : D.Inv j) : D.Inv (j + 1) := by
  classical
  have hθ0 := D.hθ0 j
  have hθ1 := D.hθ1 j
  -- facts about a child
  have hch : ∀ ν ∈ D.level j, ∀ y ∈ D.cl ν.pt ν.r ν.depth,
      D.Good (j + 1) (D.child ν y) ∧ dist y ν.pt < D.θ j * ν.r ∧
      (D.child ν y).r < 2 * D.θ j * ν.r ∧
      ENNReal.ofReal (D.child ν y).r = jpGap y (D.cl ν.pt ν.r ν.depth) ∧
      (D.child ν y).ppt = ν.pt := fun ν hν y hy => D.child_props (hI.good ν hν) hy
  have hcl_ball : ∀ ν ∈ D.level j, ∀ y ∈ D.cl ν.pt ν.r ν.depth, dist y ν.pt < D.θ j * ν.r :=
    fun ν hν y hy => (hch ν hν y hy).2.1
  -- points of different clusters are far apart
  have hfar : ∀ ν ∈ D.level j, ∀ ν' ∈ D.level j, ν ≠ ν' → ∀ y ∈ D.cl ν.pt ν.r ν.depth,
      ∀ y' ∈ D.cl ν'.pt ν'.r ν'.depth, 2 * D.θ j * ν.r < dist y y' := by
    intro ν hν ν' hν' hne y hy y' hy'
    have h := (hI.cross hν hν' hne (hcl_ball ν hν y hy) (hcl_ball ν' hν' y' hy')).1
    have h1 := hI.scale_le_dist hν hν' hne
    have hr := (hI.good ν hν).2.2.1
    nlinarith
  -- injectivity of points
  have hinj : Set.InjOn JPNode.pt (D.level (j + 1) : Set (JPNode V)) := by
    intro μ hμ μ' hμ' h
    obtain ⟨ν, hν, y, hy, rfl⟩ := hI.parent hμ
    obtain ⟨ν', hν', y', hy', rfl⟩ := hI.parent hμ'
    by_cases hνν : ν = ν'
    · subst hνν
      have : y = y' := by simpa [child] using h
      rw [this]
    · have := hfar ν hν ν' hν' hνν y hy y' hy'
      have hyy : y = y' := by simpa [child] using h
      rw [hyy, dist_self] at this
      have := (hI.good ν hν).2.2.1
      nlinarith
  -- children sets are disjoint
  have hdisj : (D.level j : Set (JPNode V)).PairwiseDisjoint D.children := by
    intro ν hν ν' hν' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro μ hμ hμ'
    obtain ⟨y, hy, rfl⟩ := (D.mem_children).1 hμ
    obtain ⟨y', hy', hyy⟩ := (D.mem_children).1 hμ'
    have h1 := congrArg JPNode.ppt hyy
    simp only [child] at h1
    exact hne (hI.inj hν' hν h1).symm
  -- the gap of a child in the next level
  have hgapC : ∀ ν ∈ D.level j, ∀ y ∈ D.cl ν.pt ν.r ν.depth,
      jpGap y (D.cl ν.pt ν.r ν.depth) ≤ jpGap y (D.pts (j + 1)) := by
    intro ν hν y hy
    refine le_jpGap fun z hz hne => ?_
    obtain ⟨μ', hμ', rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨ν', hν', y', hy', rfl⟩ := hI.parent hμ'
    by_cases hνν : ν = ν'
    · subst hνν; exact jpGap_le hy' hne
    · have h1 := hfar ν hν ν' hν' hνν y hy y' hy'
      have h2 := (hch ν hν y hy).2.2.1
      rw [← (hch ν hν y hy).2.2.2.1, edist_dist]
      exact ENNReal.ofReal_le_ofReal (by simp only [child] at h2 ⊢; linarith)
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_, hinj, ?_, fun U hU => ?_⟩
  · obtain ⟨ν, hν, y, hy, rfl⟩ := hI.parent hμ
    exact (hch ν hν y hy).1
  · obtain ⟨ν, hν, y, hy, rfl⟩ := hI.parent hμ
    rw [(hch ν hν y hy).2.2.2.1]
    exact hgapC ν hν y hy
  · -- lower bound
    have hsum : ∑ μ ∈ D.level (j + 1), ENNReal.ofReal μ.r ^ D.s =
        ∑ ν ∈ D.level j, jpSum D.s (D.cl ν.pt ν.r ν.depth) := by
      simp only [level]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun ν hν => ?_
      rw [children, Finset.sum_image (fun y _ y' _ h => D.child_injective ν h), jpSum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [(hch ν hν y hy).2.2.2.1]
    rw [hsum]
    calc ENNReal.ofReal ((2 : ℝ) ^ (-(1 - (1 / 2 : ℝ) ^ (j + 1))))
        = ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) ^ (j + 1))) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(1 - (1 / 2 : ℝ) ^ j))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
          congr 2; rw [pow_succ]; ring
      _ ≤ ENNReal.ofReal (1 - D.ε j) * ∑ ν ∈ D.level j, ENNReal.ofReal ν.r ^ D.s :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (D.hεlow j)) hI.low
      _ = ∑ ν ∈ D.level j, ENNReal.ofReal (1 - D.ε j) * ENNReal.ofReal ν.r ^ D.s := by
          rw [Finset.mul_sum]
      _ ≤ ∑ ν ∈ D.level j, jpSum D.s (D.cl ν.pt ν.r ν.depth) := by
          refine Finset.sum_le_sum fun ν hν => ?_
          have hg := hI.good ν hν
          have := (D.cl_spec ν.depth hg.2.1 hg.2.2.1).2.2.1
          rw [hg.1] at this ⊢; exact this
  · -- upper bound
    set P := U.image JPNode.ppt with hP
    set Ubar := (D.level j).filter fun ν => ν.pt ∈ P with hUbar
    have hPeq : Ubar.image JPNode.pt = P := by
      ext x; constructor
      · intro hx
        obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
        exact (Finset.mem_filter.1 hν).2
      · intro hx
        obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨ν, hν, y, hy, rfl⟩ := hI.parent (hU hμ)
        exact Finset.mem_image.2 ⟨ν, Finset.mem_filter.2 ⟨hν, Finset.mem_image_of_mem _ hμ⟩,
          (hch ν hν y hy).2.2.2.2⟩
    have hIH := hI.up Ubar (Finset.filter_subset _ _)
    rw [hPeq] at hIH
    have hPsub : P ⊆ D.pts j := by
      intro x hx
      rw [← hPeq] at hx
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
      exact D.mem_pts (Finset.mem_filter.1 hν).1
    -- the node of a parent point
    have hparnode : ∀ μ ∈ U, ∃ ν ∈ D.level j, ∃ y ∈ D.cl ν.pt ν.r ν.depth,
        D.child ν y = μ ∧ μ.ppt = ν.pt := by
      intro μ hμ
      obtain ⟨ν, hν, y, hy, rfl⟩ := hI.parent (hU hμ)
      exact ⟨ν, hν, y, hy, rfl, (hch ν hν y hy).2.2.2.2⟩
    have hinjU : Set.InjOn JPNode.pt (U : Set (JPNode V)) := hinj.mono (by exact_mod_cast hU)
    set c : ℝ≥0∞ := ENNReal.ofReal (1 + 2 * D.θ j) with hc
    have hc1 : 1 ≤ c := by rw [hc, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hc0 : c ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
    have hfib : ∀ x ∈ P, ∑ μ ∈ U.filter (fun μ => μ.ppt = x),
        min (jpGap μ.pt (U.image JPNode.pt)) 1 ^ D.s ≤ c ^ D.s * min (jpGap x P) 1 ^ D.s := by
      intro x hx
      obtain ⟨μ0, hμ0, hμ0x⟩ := Finset.mem_image.1 hx
      obtain ⟨ν, hν, -, -, -, hνx⟩ := hparnode μ0 hμ0
      rw [hνx] at hμ0x
      subst hμ0x
      set Ux := U.filter fun μ => μ.ppt = ν.pt with hUx
      -- all members of `Ux` are children of `ν`
      have hUxch : ∀ μ ∈ Ux, ∃ y ∈ D.cl ν.pt ν.r ν.depth, D.child ν y = μ := by
        intro μ hμ
        obtain ⟨hμU, hμx⟩ := Finset.mem_filter.1 hμ
        obtain ⟨ν', hν', y, hy, hyμ, hppt⟩ := hparnode μ hμU
        have : ν' = ν := hI.inj hν' hν (by rw [← hppt, hμx])
        subst this
        exact ⟨y, hy, hyμ⟩
      have hUxpts : Ux.image JPNode.pt ⊆ D.cl ν.pt ν.r ν.depth := by
        intro y hy
        obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨y2, hy2, rfl⟩ := hUxch μ hμ
        exact hy2
      have hgν : ENNReal.ofReal ν.r ≤ min (jpGap ν.pt P) 1 := by
        refine le_min ((hI.gap ν hν).trans (jpGap_anti hPsub)) ?_
        have := (hI.good ν hν).2.2.2
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (this.trans (pow_le_one₀ (by norm_num) (by norm_num)))
      have hUxne : Ux.Nonempty := ⟨μ0, Finset.mem_filter.2 ⟨hμ0, hνx⟩⟩
      by_cases h2 : 2 ≤ Ux.card
      · have hinjUx : Set.InjOn JPNode.pt (Ux : Set (JPNode V)) :=
          hinjU.mono (by exact_mod_cast Finset.filter_subset _ _)
        have hcard2 : 2 ≤ (Ux.image JPNode.pt).card := by
          rwa [Finset.card_image_of_injOn hinjUx]
        have hcl := (D.cl_spec ν.depth (hI.good ν hν).2.1 (hI.good ν hν).2.2.1).2.2.2
          _ hUxpts hcard2
        calc ∑ μ ∈ Ux, min (jpGap μ.pt (U.image JPNode.pt)) 1 ^ D.s
            ≤ ∑ μ ∈ Ux, jpGap μ.pt (Ux.image JPNode.pt) ^ D.s := by
              refine Finset.sum_le_sum fun μ _ => ENNReal.rpow_le_rpow ?_ D.hs.le
              exact (min_le_left _ _).trans
                (jpGap_anti (Finset.image_subset_image (Finset.filter_subset _ _)))
          _ = jpSum D.s (Ux.image JPNode.pt) := by
              rw [jpSum, Finset.sum_image (fun a ha b hb h => hinjUx ha hb h)]
          _ ≤ ENNReal.ofReal ν.r ^ D.s := hcl
          _ ≤ min (jpGap ν.pt P) 1 ^ D.s := ENNReal.rpow_le_rpow hgν D.hs.le
          _ ≤ c ^ D.s * min (jpGap ν.pt P) 1 ^ D.s :=
              le_mul_of_one_le_left zero_le (ENNReal.one_le_rpow hc1 D.hs)
      · have h1 : Ux.card = 1 := by
          have := Finset.card_pos.2 hUxne; omega
        obtain ⟨μ, hμeq⟩ := Finset.card_eq_one.1 h1
        rw [hμeq, Finset.sum_singleton]
        have hμ : μ ∈ Ux := by rw [hμeq]; exact Finset.mem_singleton_self μ
        obtain ⟨y, hy, rfl⟩ := hUxch μ hμ
        refine min_one_rpow_mul_le D.hs hc1 (jpGap_le_mul hc0 fun x' hx' hne => ?_)
        obtain ⟨μ', hμ', rfl⟩ := Finset.mem_image.1 hx'
        obtain ⟨ν', hν', y', hy', rfl, hppt⟩ := hparnode μ' hμ'
        have hνν : ν ≠ ν' := by
          intro h; apply hne; rw [hppt, h]
        refine ⟨(D.child ν' y').pt, Finset.mem_image_of_mem _ hμ', ?_, ?_⟩
        · intro h
          have := hfar ν hν ν' hν' hνν y hy y' hy'
          have hy'y : y' = y := by simpa [child] using h
          rw [hy'y, dist_self] at this
          have := (hI.good ν hν).2.2.1
          nlinarith
        · have := (hI.cross hν hν' hνν (hcl_ball ν hν y hy) (hcl_ball ν' hν' y' hy')).2
          simp only [child]
          rw [edist_dist, edist_dist, hc, ← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal this
    calc jpCap D.s (U.image JPNode.pt)
        = ∑ μ ∈ U, min (jpGap μ.pt (U.image JPNode.pt)) 1 ^ D.s := by
          rw [jpCap, Finset.sum_image (fun a ha b hb h => hinjU ha hb h)]
      _ = ∑ x ∈ P, ∑ μ ∈ U.filter (fun μ => μ.ppt = x),
            min (jpGap μ.pt (U.image JPNode.pt)) 1 ^ D.s :=
          (Finset.sum_fiberwise_of_maps_to (fun μ hμ => Finset.mem_image_of_mem _ hμ) _).symm
      _ ≤ ∑ x ∈ P, c ^ D.s * min (jpGap x P) 1 ^ D.s := Finset.sum_le_sum hfib
      _ = c ^ D.s * jpCap D.s P := by rw [jpCap, Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((1 / 2 : ℝ) ^ (j + 1))) *
            ENNReal.ofReal ((2 : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j)) := by
          refine mul_le_mul' ?_ hIH
          rw [hc, ENNReal.ofReal_rpow_of_nonneg (by linarith) D.hs.le]
          refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (by linarith) (by linarith)
            D.hs.le).trans (D.hθup j))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 - (1 / 2 : ℝ) ^ (j + 1))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
          congr 2; rw [pow_succ]; ring

theorem inv_all (j : ℕ) : D.Inv j := by
  induction j with
  | zero => exact D.level_zero_inv
  | succ j ih => exact ih.succ

end JPData

end Kolmogorov.PointToSet
