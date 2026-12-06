/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullJoycePreissTree

/-! # The limit set of the cluster construction

The limit set
`K = ⋂ⱼ closure (⋃_{p ≥ j} Mₚ)` of the levels is a compact subset of `A` with
`(2/3)ˢ/2 ≤ P₀(K) ≤ 2ˢ (5/4)ˢ 2`. The parameters `θⱼ, εⱼ` exist, so every compact nonempty
`A` whose relative balls all have infinite packing premeasure contains a compact `K` with
`0 < P₀(K) < ∞`.
-/

set_option linter.unusedSectionVars false

namespace Kolmogorov.PointToSet

open Set Metric Filter Topology
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace JPData

variable (D : JPData V)

/-- The limit set of the construction. -/
def K : Set V := ⋂ j : ℕ, closure (⋃ p : ℕ, ⋃ (_ : j ≤ p), (D.pts p : Set V))

variable {D}

theorem mem_pts_iff {j : ℕ} {x : V} : x ∈ D.pts j ↔ ∃ ν ∈ D.level j, ν.pt = x := by
  classical
  simp [pts]

theorem pts_subset_A (j : ℕ) : (D.pts j : Set V) ⊆ D.A := by
  intro x hx
  obtain ⟨ν, hν, rfl⟩ := mem_pts_iff.1 (Finset.mem_coe.1 hx)
  exact ((D.inv_all j).good ν hν).2.1

/-- A child stays in the shrunken region of its parent. -/
theorem step_region {i : ℕ} {ν : JPNode V} (hν : ν ∈ D.level i) {y : V}
    (hy : y ∈ D.cl ν.pt ν.r ν.depth) :
    dist (D.child ν y).pt ν.pt + 2 * D.θ (i + 1) * (D.child ν y).r ≤ 2 * D.θ i * ν.r := by
  have hp := D.child_props ((D.inv_all i).good ν hν) hy
  obtain ⟨⟨-, -, hcr, -⟩, hd, hr, -, -⟩ := hp
  have h1 := D.hθ1 (i + 1)
  have h0 := D.hθ0 (i + 1)
  have : 2 * D.θ (i + 1) * (D.child ν y).r ≤ (1 / 8) * (D.child ν y).r := by nlinarith
  have hpt : (D.child ν y).pt = y := rfl
  rw [hpt]
  linarith

theorem exists_child {j : ℕ} {ν : JPNode V} (hν : ν ∈ D.level j) :
    ∃ y, y ∈ D.cl ν.pt ν.r ν.depth := by
  have hg := (D.inv_all j).good ν hν
  obtain ⟨-, hcard, -⟩ := D.cl_spec ν.depth hg.2.1 hg.2.2.1
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < (D.cl ν.pt ν.r ν.depth).card)
  exact ⟨y, hy⟩

/-- Every node has an ancestor at every earlier level, in whose region it stays. -/
theorem exists_ancestor (j k : ℕ) {μ : JPNode V} (hμ : μ ∈ D.level (j + k)) :
    ∃ ν ∈ D.level j, dist μ.pt ν.pt + 2 * D.θ (j + k) * μ.r ≤ 2 * D.θ j * ν.r := by
  induction k generalizing μ with
  | zero => exact ⟨μ, hμ, by simp⟩
  | succ k ih =>
    obtain ⟨ν', hν', y, hy, rfl⟩ := (D.inv_all (j + k)).parent hμ
    obtain ⟨ν, hν, h⟩ := ih hν'
    refine ⟨ν, hν, ?_⟩
    have h2 := step_region hν' hy
    have h3 := dist_triangle (D.child ν' y).pt ν'.pt ν.pt
    have e : j + (k + 1) = j + k + 1 := rfl
    rw [e]
    linarith

/-- Every node has a descendant at every later level, staying in its region. -/
theorem exists_desc {j : ℕ} {ν : JPNode V} (hν : ν ∈ D.level j) (k : ℕ) :
    ∃ μ ∈ D.level (j + k), dist μ.pt ν.pt + 2 * D.θ (j + k) * μ.r ≤ 2 * D.θ j * ν.r := by
  induction k with
  | zero => exact ⟨ν, hν, by simp⟩
  | succ k ih =>
    obtain ⟨μ, hμ, h⟩ := ih
    obtain ⟨y, hy⟩ := exists_child hμ
    refine ⟨D.child μ y, (D.mem_level_succ).2 ⟨μ, hμ, D.mem_children.2 ⟨y, hy, rfl⟩⟩, ?_⟩
    have h2 := step_region hμ hy
    have h3 := dist_triangle (D.child μ y).pt μ.pt ν.pt
    have e : j + (k + 1) = j + k + 1 := rfl
    rw [e]
    linarith

theorem K_subset (hAc : IsClosed D.A) : D.K ⊆ D.A := by
  intro x hx
  refine closure_minimal ?_ hAc (Set.mem_iInter.1 hx 0)
  intro y hy
  simp only [Set.mem_iUnion] at hy
  obtain ⟨p, -, hp⟩ := hy
  exact pts_subset_A p hp

theorem isCompact_K (hA : IsCompact D.A) : IsCompact D.K :=
  hA.of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) (K_subset hA.isClosed)

/-- Every point of `K` lies in the region of a node of every level. -/
theorem K_near (j : ℕ) {x : V} (hx : x ∈ D.K) :
    ∃ ν ∈ D.level j, dist x ν.pt ≤ 2 * D.θ j * ν.r := by
  have hT : IsClosed (⋃ ν ∈ D.level j, closedBall ν.pt (2 * D.θ j * ν.r)) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  have hsub : (⋃ p : ℕ, ⋃ (_ : j ≤ p), (D.pts p : Set V)) ⊆
      ⋃ ν ∈ D.level j, closedBall ν.pt (2 * D.θ j * ν.r) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨p, hjp, hp⟩ := hy
    obtain ⟨μ, hμ, rfl⟩ := mem_pts_iff.1 (Finset.mem_coe.1 hp)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjp
    obtain ⟨ν, hν, h⟩ := exists_ancestor j k hμ
    have hr := ((D.inv_all (j + k)).good μ hμ).2.2.1
    have hθ := D.hθ0 (j + k)
    simp only [Set.mem_iUnion, mem_closedBall]
    exact ⟨ν, hν, by nlinarith⟩
  have := closure_minimal hsub hT (Set.mem_iInter.1 hx j)
  simpa [mem_closedBall] using this

/-- Every node has a point of `K` in its region. -/
theorem exists_K_near (hA : IsCompact D.A) {j : ℕ} {ν : JPNode V} (hν : ν ∈ D.level j) :
    ∃ x ∈ D.K, dist x ν.pt ≤ 2 * D.θ j * ν.r := by
  choose μ hμ hμd using exists_desc hν
  have hmemA : ∀ k, (μ k).pt ∈ D.A := fun k => ((D.inv_all (j + k)).good _ (hμ k)).2.1
  obtain ⟨x, -, φ, hφ, hlim⟩ := hA.tendsto_subseq hmemA
  have hball : ∀ k, (μ k).pt ∈ closedBall ν.pt (2 * D.θ j * ν.r) := by
    intro k
    have hr := ((D.inv_all (j + k)).good _ (hμ k)).2.2.1
    have hθ := D.hθ0 (j + k)
    rw [mem_closedBall]
    nlinarith [hμd k]
  refine ⟨x, ?_, ?_⟩
  · refine Set.mem_iInter.2 fun j' => mem_closure_of_tendsto hlim ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop j'] with n hn
    simp only [Function.comp, Set.mem_iUnion]
    exact ⟨j + φ n, by omega, Finset.mem_coe.2 (D.mem_pts (hμ (φ n)))⟩
  · have := isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall fun n => hball (φ n))
    simpa [mem_closedBall] using this

/-- The lower bound `(2/3)ˢ/2 ≤ P₀(K)`. -/
theorem K_lower (hA : IsCompact D.A) :
    ENNReal.ofReal (2 / 3) ^ D.s * ENNReal.ofReal (1 / 2) ≤ ppre D.s D.K := by
  classical
  refine le_iInf₂ fun δ hδ => ?_
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 8 : ℝ) < 1)
  have hI := D.inv_all j
  choose! xK hxK hxd using fun ν (hν : ν ∈ D.level j) => exists_K_near hA hν
  have hθ0 := D.hθ0 j
  have hθ1 := D.hθ1 j
  -- the key separation
  have hkey : ∀ ν ∈ D.level j, ∀ ν' ∈ D.level j, ν ≠ ν' →
      ν.r / 3 + ν'.r / 3 < dist (xK ν) (xK ν') := by
    intro ν hν ν' hν' hne
    have h1 := hI.scale_le_dist hν hν' hne
    have h2 := hI.scale_le_dist hν' hν hne.symm
    rw [dist_comm ν'.pt] at h2
    have hr := (hI.good ν hν).2.2.1
    have hr' := (hI.good ν' hν').2.2.1
    have e1 : 2 * D.θ j * ν.r ≤ ν.r / 8 := by nlinarith
    have e2 : 2 * D.θ j * ν'.r ≤ ν'.r / 8 := by nlinarith
    have d1 := hxd ν hν
    have d2 := hxd ν' hν'
    have := dist_triangle4 ν.pt (xK ν) (xK ν') ν'.pt
    rw [dist_comm ν.pt (xK ν)] at this
    linarith
  set g : JPNode V → V × ℝ := fun ν => (xK ν, ν.r / 3) with hg
  have hinj : Set.InjOn g (D.level j : Set (JPNode V)) := by
    intro ν hν ν' hν' h
    by_contra hne
    have := hkey ν hν ν' hν' hne
    have h1 : xK ν = xK ν' := congrArg Prod.fst h
    rw [h1, dist_self] at this
    have hr := (hI.good ν hν).2.2.1
    have hr' := (hI.good ν' hν').2.2.1
    linarith
  have hpack : PairPack D.K δ ((D.level j).image g) := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
    · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hp
      have hr := (hI.good ν hν).2.2.1
      have hr8 := (hI.good ν hν).2.2.2
      exact ⟨hxK ν hν, by simp only [hg]; linarith, by simp only [hg]; linarith⟩
    · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
      obtain ⟨ν', hν', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
      have hne : ν ≠ ν' := fun h => hpq (by rw [h])
      have hr := (hI.good ν hν).2.2.1
      have hr' := (hI.good ν' hν').2.2.1
      exact (disjoint_closedBall_closedBall_iff (by simp only [hg]; linarith)
        (by simp only [hg]; linarith)).2 (hkey ν hν ν' hν' hne)
  refine le_trans ?_ (le_pc hpack)
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  have hterm : ∀ ν ∈ D.level j, pw D.s (g ν) =
      ENNReal.ofReal (2 / 3) ^ D.s * ENNReal.ofReal ν.r ^ D.s := by
    intro ν hν
    have hr := (hI.good ν hν).2.2.1
    rw [pw, ← ENNReal.mul_rpow_of_nonneg _ _ D.hs.le, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    simp only [hg]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_le_mul' le_rfl (le_trans (ENNReal.ofReal_le_ofReal ?_) hI.low)
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith : (-1 : ℝ) ≤ -(1 - (1 / 2 : ℝ) ^ j))
  rw [Real.rpow_neg_one] at this
  linarith

/-- The upper bound `P₀(K) ≤ 2ˢ (5/4)ˢ 2`, at scale `1`. -/
theorem K_upper :
    pc D.s D.K 1 ≤ ENNReal.ofReal 2 ^ D.s * (ENNReal.ofReal (5 / 4) ^ D.s * 2) := by
  classical
  refine iSup₂_le fun F hF => ?_
  -- step 1: compare with the gap sum of the centres
  have hsumY : ∀ f : V → ℝ≥0∞, ∑ y ∈ F.image Prod.fst, f y = ∑ p ∈ F, f p.1 :=
    fun f => Finset.sum_image (fun a ha b hb h => hF.fst_injOn ha hb h)
  have h1 : ∑ p ∈ F, pw D.s p ≤ ENNReal.ofReal 2 ^ D.s * jpCap D.s (F.image Prod.fst) := by
    rw [jpCap, hsumY, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [pw, ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ D.hs.le]
    refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ D.hs.le)
    refine le_min ?_ ?_
    · refine le_jpGap fun z hz hne => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
      have hpq : p ≠ q := fun h => hne (by rw [h])
      have := (disjoint_closedBall_closedBall_iff (hF.1 p hp).2.1.le
        (hF.1 q hq).2.1.le).1 (hF.2 hp hq hpq)
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hF.1 q hq).2.1])
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hF.1 p hp).2.2])
  refine h1.trans (mul_le_mul' le_rfl ?_)
  set Y := F.image Prod.fst with hY
  have hYK : ∀ y ∈ Y, y ∈ D.K := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    exact (hF.1 p hp).1
  -- step 2: a level fine enough to separate the centres
  set S := (Y ×ˢ Y).filter fun q => q.1 ≠ q.2 with hS
  have hSn : ∀ q ∈ S, ∃ n : ℕ, (1 / 8 : ℝ) ^ n < dist q.1 q.2 := by
    intro q hq
    have := (Finset.mem_filter.1 hq).2
    exact exists_pow_lt_of_lt_one (dist_pos.2 this) (by norm_num)
  choose! n hn using hSn
  set j := S.sup n with hj
  have hsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → (1 / 8 : ℝ) ^ j < dist y y' := by
    intro y hy y' hy' hne
    have hq : (y, y') ∈ S := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hy, hy'⟩, hne⟩
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Finset.le_sup (f := n) hq)) (hn _ hq)
  have hI := D.inv_all j
  have hθ0 := D.hθ0 j
  have hθ1 := D.hθ1 j
  have : Nonempty (JPNode V) := ⟨⟨0, 0, 0, 0, 0⟩⟩
  choose! N hN hNd using fun y (hy : y ∈ Y) => K_near j (hYK y hy)
  have hNinj : Set.InjOn N (Y : Set V) := by
    intro y hy y' hy' h
    by_contra hne
    have h1 := hsep y hy y' hy' hne
    have d1 := hNd y hy
    have d2 := hNd y' hy'
    rw [h] at d1
    have hr8 := (hI.good _ (hN y' hy')).2.2.2
    have hr := (hI.good _ (hN y' hy')).2.2.1
    have := dist_triangle_right y y' (N y').pt
    have e : 2 * D.θ j * (N y').r ≤ (1 / 8) * (N y').r := by nlinarith
    have hpow : (0 : ℝ) < (1 / 8 : ℝ) ^ j := by positivity
    linarith
  set U := Y.image N with hU
  have hUsub : U ⊆ D.level j := by
    intro ν hν
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hν
    exact hN y hy
  have hptinj : Set.InjOn JPNode.pt (U : Set (JPNode V)) :=
    hI.inj.mono (by exact_mod_cast hUsub)
  set c : ℝ≥0∞ := ENNReal.ofReal (1 + 4 * D.θ j) with hc
  have hc1 : 1 ≤ c := by
    rw [hc, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hc0 : c ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
  have hc54 : c ≤ ENNReal.ofReal (5 / 4) := ENNReal.ofReal_le_ofReal (by linarith)
  have hterm : ∀ y ∈ Y, min (jpGap y Y) 1 ^ D.s ≤
      c ^ D.s * min (jpGap (N y).pt (U.image JPNode.pt)) 1 ^ D.s := by
    intro y hy
    refine min_one_rpow_mul_le D.hs hc1 (jpGap_le_mul hc0 fun x' hx' hne => ?_)
    obtain ⟨ν', hν', rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hν'
    have hNN : N y ≠ N y' := fun h => hne (by rw [h])
    have hyy : y' ≠ y := fun h => hNN (by rw [h])
    refine ⟨y', hy', hyy, ?_⟩
    have s1 := hI.scale_le_dist (hN y hy) (hN y' hy') hNN
    have s2 := hI.scale_le_dist (hN y' hy') (hN y hy) hNN.symm
    rw [dist_comm (N y').pt] at s2
    have d1 := hNd y hy
    have d2 := hNd y' hy'
    have e1 : D.θ j * (N y).r ≤ D.θ j * dist (N y).pt (N y').pt :=
      mul_le_mul_of_nonneg_left s1 hθ0.le
    have e2 : D.θ j * (N y').r ≤ D.θ j * dist (N y).pt (N y').pt :=
      mul_le_mul_of_nonneg_left s2 hθ0.le
    have := dist_triangle4 y (N y).pt (N y').pt y'
    rw [dist_comm (N y').pt] at this
    rw [edist_dist, edist_dist, hc, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc jpCap D.s Y = ∑ y ∈ Y, min (jpGap y Y) 1 ^ D.s := rfl
    _ ≤ ∑ y ∈ Y, c ^ D.s * min (jpGap (N y).pt (U.image JPNode.pt)) 1 ^ D.s :=
        Finset.sum_le_sum hterm
    _ = c ^ D.s * jpCap D.s (U.image JPNode.pt) := by
        rw [jpCap, Finset.sum_image (fun a ha b hb h => hptinj ha hb h), ← Finset.mul_sum,
          hU, Finset.sum_image (fun a ha b hb h => hNinj ha hb h)]
    _ ≤ ENNReal.ofReal (5 / 4) ^ D.s * 2 := by
        refine mul_le_mul' (ENNReal.rpow_le_rpow hc54 D.hs.le) ((hI.up U hUsub).trans ?_)
        rw [← ENNReal.ofReal_ofNat 2]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 1 - (1 / 2 : ℝ) ^ j ≤ 1)
        simpa using this

/-- The limit set is a compact subset of `A` with positive finite packing premeasure. -/
theorem exists_K (hA : IsCompact D.A) :
    D.K ⊆ D.A ∧ IsCompact D.K ∧ 0 < ppre D.s D.K ∧ ppre D.s D.K < ⊤ := by
  refine ⟨K_subset hA.isClosed, isCompact_K hA, lt_of_lt_of_le ?_ (K_lower hA), ?_⟩
  · refine ENNReal.mul_pos (ENNReal.rpow_pos (by norm_num) ENNReal.ofReal_ne_top).ne'
      (by norm_num)
  · refine lt_of_le_of_lt ((ppre_le_pc one_pos).trans K_upper) ?_
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg D.hs.le ENNReal.ofReal_ne_top)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg D.hs.le ENNReal.ofReal_ne_top)
        (by norm_num))

end JPData

/-- The parameters of the construction exist. -/
theorem exists_jp_param {s : ℝ} (hs : 0 < s) {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 16 ∧ 2 * (2 * θ) ^ s ≤ a ∧ (1 + 4 * θ) ^ s ≤ b := by
  have hf : Continuous fun θ : ℝ => 2 * (2 * θ) ^ s :=
    continuous_const.mul ((Real.continuous_rpow_const hs.le).comp
      (continuous_const.mul continuous_id))
  have hg : Continuous fun θ : ℝ => (1 + 4 * θ) ^ s :=
    (Real.continuous_rpow_const hs.le).comp (continuous_const.add
      (continuous_const.mul continuous_id))
  have hf0 : (2 : ℝ) * (2 * 0) ^ s < a := by
    rw [mul_zero, Real.zero_rpow hs.ne', mul_zero]; exact ha
  have hg0 : ((1 : ℝ) + 4 * 0) ^ s < b := by
    rw [mul_zero, add_zero, Real.one_rpow]; exact hb
  have e1 : ∀ᶠ θ in 𝓝 (0 : ℝ), 2 * (2 * θ) ^ s < a :=
    hf.continuousAt.tendsto.eventually (gt_mem_nhds hf0)
  have e2 : ∀ᶠ θ in 𝓝 (0 : ℝ), (1 + 4 * θ) ^ s < b :=
    hg.continuousAt.tendsto.eventually (gt_mem_nhds hg0)
  have e3 : ∀ᶠ θ in 𝓝 (0 : ℝ), θ < 1 / 16 := gt_mem_nhds (by norm_num)
  have e4 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ((2 * (2 * θ) ^ s < a ∧ (1 + 4 * θ) ^ s < b) ∧ θ < 1 / 16)
      ∧ θ ∈ Ioi (0 : ℝ) :=
    (((e1.and e2).and e3).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨θ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := e4.exists
  exact ⟨θ, h4, h3.le, h1.le, h2.le⟩

/-- **Joyce–Preiss for the packing premeasure.** A compact nonempty set all of whose relative
balls have infinite packing premeasure contains a compact set of positive finite packing
premeasure. -/
theorem exists_compact_ppre_pos_lt_top {s : ℝ} (hs : 0 < s) {A : Set V} (hA : IsCompact A)
    (hne : A.Nonempty) (hinf : ∀ x ∈ A, ∀ ρ > 0, ppre s (A ∩ ball x ρ) = ⊤) :
    ∃ K ⊆ A, IsCompact K ∧ 0 < ppre s K ∧ ppre s K < ⊤ := by
  obtain ⟨x0, hx0⟩ := hne
  have hq : ∀ j : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := fun j => by positivity
  have hεpos : ∀ j : ℕ, 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ) ^ (j + 1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hq j])
    linarith
  have hb : ∀ j : ℕ, 1 < (2 : ℝ) ^ ((1 / 2 : ℝ) ^ (j + 1)) :=
    fun j => Real.one_lt_rpow (by norm_num) (hq j)
  choose θ hθ0 hθ1 hθε hθup using fun j => exists_jp_param hs (hεpos j) (hb j)
  let D : JPData V :=
    { s := s, hs := hs, A := A, hA := hinf, x0 := x0, hx0 := hx0, θ := θ,
      ε := fun j => 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ) ^ (j + 1)),
      hθ0 := hθ0, hθ1 := hθ1,
      hε1 := fun j => by
        have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 / 2 : ℝ) ^ (j + 1))
        linarith,
      hθε := hθε,
      hεlow := fun j => by linarith,
      hθup := hθup }
  obtain ⟨h1, h2, h3, h4⟩ := JPData.exists_K (D := D) hA
  exact ⟨D.K, h1, h2, h3, h4⟩

end Kolmogorov.PointToSet
