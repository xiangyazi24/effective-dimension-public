/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWMetricCovering
import EffectiveDimension.Geometry.OSWLineCells

/-!
# From metric nonconcentration to dyadic nonconcentration

Orponen–Shmerkin–Wang, arXiv:2209.00348, Definition 2.5 and the deduction of Theorem 2.7. At
a scale `δ` with `δ · 2^N ≤ 512` and `256 · 2^{-N} ≤ δ`, a set of points of the unit ball that is a
`(δ, t, C)`-set in the sense of Definition 2.5 has a set of occupied level-`N` cells that is a dyadic
`(2^{-N}, t, 10^15 C)`-set, and likewise for a nonempty set of lines of the neighbourhood of the ball
(for the metric of Definition 2.6) and its two-chart cells.

* `oswPointCells_nonconc`: points; * `oswLineCells_nonconc`: lines;
* `exists_dyadic_level_of_scale`: the choice of the level `N`;
* `exists_delta_le_rpow_neg`: a fixed constant is below `δ^{-κ}` for small `δ`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem exists_delta_le_rpow_neg (A : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → A ≤ δ ^ (-κ) := by
  set K : ℝ := |A| + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K ^ (-(1 / κ)), Real.rpow_pos_of_pos hK0 _, fun δ hδ hδ1 => ?_⟩
  have h1 : (K ^ (-(1 / κ))) ^ (-κ) = K := by
    rw [← Real.rpow_mul hK0.le]
    have : -(1 / κ) * -κ = 1 := by rw [neg_mul_neg, one_div_mul_cancel hκ.ne']
    rw [this, Real.rpow_one]
  have h2 : (K ^ (-(1 / κ))) ^ (-κ) ≤ δ ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos hδ hδ1 (by linarith)
  rw [h1] at h2
  linarith [le_abs_self A]

/-- A scale `δ ≤ 2^{-N₀}` is comparable to `2^{-N}` for some `N ≥ N₀`. -/
theorem oswSide_le_side {m N : ℕ} (h : m ≤ N) : FrostmanDyadic.side N ≤ FrostmanDyadic.side m := by
  unfold FrostmanDyadic.side
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem exists_dyadic_level_of_scale {δ : ℝ} {N₀ : ℕ} (hδ0 : 0 < δ) (hδN : δ ≤ FrostmanDyadic.side N₀) :
    ∃ N : ℕ, N₀ ≤ N ∧ δ * 2 ^ N ≤ 512 ∧ 256 * FrostmanDyadic.side N ≤ δ := by
  have hδ1 : δ ≤ 1 := hδN.trans (by
    unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num))
  have hx : (1 : ℝ) ≤ 256 / δ := by rw [le_div_iff₀ hδ0]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have h256 : 256 < δ * 2 ^ (n + 1) := by
    have := (div_lt_iff₀ hδ0).mp hn2
    linarith
  have hsp := FrostmanDyadic.side_pos (n + 1)
  have h3 : 256 * FrostmanDyadic.side (n + 1) ≤ δ := by
    calc 256 * FrostmanDyadic.side (n + 1) ≤ (δ * 2 ^ (n + 1)) * FrostmanDyadic.side (n + 1) := by
          exact mul_le_mul_of_nonneg_right h256.le hsp.le
      _ = δ * (FrostmanDyadic.side (n + 1) * 2 ^ (n + 1)) := by ring
      _ = δ := by rw [osSide_mul_two_pow, mul_one]
  refine ⟨n + 1, ?_, ?_, h3⟩
  · by_contra hlt
    have h1 := oswSide_le_side (Nat.le_of_lt (not_le.mp hlt))
    linarith
  · have h4 : δ * 2 ^ n ≤ 256 := by
      have := (le_div_iff₀ hδ0).mp hn1
      linarith
    calc δ * 2 ^ (n + 1) = 2 * (δ * 2 ^ n) := by ring
      _ ≤ 512 := by linarith

theorem rpow_le_const_mul_rpow {r a s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hr0 : 0 ≤ r)
    (hr : r ≤ 512 * a) (ha : 0 ≤ a) : r ^ s ≤ 512 ^ 2 * a ^ s := by
  have h1 : (512 : ℝ) ^ s ≤ 512 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
  rw [Real.rpow_two] at h1
  calc r ^ s ≤ (512 * a) ^ s := Real.rpow_le_rpow hr0 hr hs0
    _ = 512 ^ s * a ^ s := Real.mul_rpow (by norm_num) ha
    _ ≤ 512 ^ 2 * a ^ s := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha s)

/-- The common constant: the number of cells of a ball times the loss of the exponent. -/
theorem card_bound_step {M : ℕ} (hM : (M : ℝ) * 512 ^ 2 ≤ 10 ^ 15) {C a s r : ℝ} {k : ℝ}
    (hC : 0 ≤ C) (hk : 0 ≤ k) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hr0 : 0 ≤ r) (ha : 0 ≤ a)
    (hr : r ≤ 512 * a) :
    (M : ℝ) * (C * r ^ s) * k ≤ 10 ^ 15 * C * a ^ s * k := by
  have h1 := rpow_le_const_mul_rpow hs0 hs2 hr0 hr ha
  have h2 : 0 ≤ a ^ s := Real.rpow_nonneg ha s
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  calc (M : ℝ) * (C * r ^ s) * k ≤ (M : ℝ) * (C * (512 ^ 2 * a ^ s)) * k := by gcongr
    _ = ((M : ℝ) * 512 ^ 2) * C * a ^ s * k := by ring
    _ ≤ 10 ^ 15 * C * a ^ s * k := by gcongr

theorem side_le_side_mul {N m : ℕ} (hm : m ≤ N) {δ : ℝ} (hW : δ * 2 ^ N ≤ 512) :
    δ ≤ 512 * FrostmanDyadic.side m := by
  have e : δ * 2 ^ N * FrostmanDyadic.side N = δ := by
    calc δ * 2 ^ N * FrostmanDyadic.side N = δ * (FrostmanDyadic.side N * 2 ^ N) := by ring
      _ = δ := by rw [osSide_mul_two_pow, mul_one]
  have h1 := mul_le_mul_of_nonneg_right hW (FrostmanDyadic.side_pos N).le
  have h2 := oswSide_le_side hm
  linarith

/-! ### Points -/

theorem oswPtCell_mem_box {N : ℕ} {x : PlanePoint} (hx : ‖x‖ ≤ 1) :
    oswPtCell N x ∈ Finset.Icc (0 : ℤ) (2 ^ N - 1) ×ˢ Finset.Icc (0 : ℤ) (2 ^ N - 1) := by
  have h := oswPtCell_unit (N := N) hx
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, Int.le_sub_one_of_lt h.2.1⟩,
    Finset.mem_Icc.mpr ⟨h.2.2.1, Int.le_sub_one_of_lt h.2.2.2⟩⟩

/-- The occupied cells of a `(δ, t, C)`-set of points of the unit ball form a dyadic
`(2^{-N}, t, 10^15 C)`-set. -/
theorem oswPointCells_nonconc {N : ℕ} {δ t ε : ℝ} (hW : δ * 2 ^ N ≤ 512)
    (hs : 256 * FrostmanDyadic.side N ≤ δ) (ht2 : t ≤ 2)
    {X : Set PlanePoint} (hX : X ⊆ Metric.closedBall 0 1) (hne : X.Nonempty)
    (hnc : OSWMetricDeltaSet dist δ t (δ ^ (-ε)) X)
    {P : Finset (ℤ × ℤ)} (hP : ∀ i, i ∈ P ↔ ∃ a ∈ X, oswPtCell N a = i) :
    IsDyadicNonconcentrated N t (10 ^ 15 * δ ^ (-ε)) P := by
  obtain ⟨hδ0, ht0, hC, hnc'⟩ := hnc
  have hnorm : ∀ a ∈ X, ‖a‖ ≤ 1 := fun a ha => by
    simpa using hX ha
  have hcov : oswClosedCoveringNumber dist δ X ≤ P.card := by
    refine oswClosedCoveringNumber_le_card dist δ X (oswPtCell N) P ?_ ?_ ?_
    · intro i hi; exact (hP i).mp hi
    · intro a ha; exact (hP _).mpr ⟨a, ha, rfl⟩
    · intro a ha a' ha' h
      have := oswPtCell_dist_le (le_refl N) (x := a) (y := a')
        (by rw [osAnc_self, osAnc_self]; exact h)
      linarith
  refine ⟨?_, ht0, by positivity, fun m hm Q => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    exact ⟨oswPtCell N a, (hP _).mpr ⟨a, ha, rfl⟩⟩
  have hM : ∀ (z : PlanePoint) (F' : Finset (ℤ × ℤ)),
      (∀ i ∈ F', ∃ a ∈ Metric.closedBall (0 : PlanePoint) 1, oswPtCell N a = i ∧ dist z a ≤ δ) →
      F'.card ≤ (2 * 256 + 1) ^ 2 := by
    intro z F' h
    refine card_le_of_close_box (B := 256) ?_
    intro i hi j hj
    obtain ⟨a, -, rfl, haz⟩ := h i hi
    obtain ⟨a', -, rfl, ha'z⟩ := h j hj
    simpa using oswPtCell_sep hW haz ha'z
  have hdiam : ∀ a ∈ Metric.closedBall (0 : PlanePoint) 1, ∀ a' ∈ Metric.closedBall (0 : PlanePoint) 1,
      osAnc m N (oswPtCell N a) = osAnc m N (oswPtCell N a') →
        dist a a' ≤ max δ (8 * FrostmanDyadic.side m) := fun a _ a' _ h =>
    (oswPtCell_dist_le hm h).trans (le_max_right _ _)
  have key := card_filter_le_of_nonconc dist δ (max δ (8 * FrostmanDyadic.side m)) (δ ^ (-ε)) t X
    (Metric.closedBall 0 1) hX (oswPtCell N) (osAnc m N) ((2 * 256 + 1) ^ 2) (by norm_num) hM hdiam
    (le_max_left _ _) hδ0.le hC.le hnc' P hP hcov Q
  have hsm := FrostmanDyadic.side_pos m
  have hr : max δ (8 * FrostmanDyadic.side m) ≤ 512 * FrostmanDyadic.side m :=
    max_le (side_le_side_mul hm hW) (by linarith)
  have hr0 : 0 ≤ max δ (8 * FrostmanDyadic.side m) := (hδ0.le).trans (le_max_left _ _)
  have hb := card_bound_step (M := (2 * 256 + 1) ^ 2) (by norm_num) hC.le (Nat.cast_nonneg P.card)
    ht0 ht2 hr0 hsm.le hr
  unfold dyadicDescendants
  push_cast at key hb
  exact key.trans hb

/-! ### Lines -/

theorem card_dyadicDescendants_osChart_le (F : Finset (Bool × (ℤ × ℤ))) (c : Bool) (m N : ℕ)
    (Q : ℤ × ℤ) :
    (dyadicDescendants m N (osChart c F) Q).card ≤
      (F.filter (fun i => oswCoarse m N i = (c, Q))).card := by
  have hsub : dyadicDescendants m N (osChart c F) Q ⊆
      (F.filter (fun i => oswCoarse m N i = (c, Q))).image Prod.snd := by
    intro t ht
    unfold dyadicDescendants at ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    unfold osChart at ht1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨hiF, hic⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiF, ?_⟩, rfl⟩
    unfold oswCoarse
    rw [hic]
    exact Prod.ext rfl ht2
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The occupied two-chart cells of a nonempty `(δ, s, C)`-set of lines of the neighbourhood of the
ball form a two-chart dyadic `(2^{-N}, s, 10^15 C)`-set. -/
theorem oswLineCells_nonconc {N : ℕ} {δ s ε : ℝ} (hδ1 : δ ≤ 1) (hW : δ * 2 ^ N ≤ 512)
    (hs : 256 * FrostmanDyadic.side N ≤ δ) (hs2 : s ≤ 2)
    {S : Set OSWAffineLine} (hS : S ⊆ OSWNearBall δ) (hne : S.Nonempty)
    (hnc : OSWMetricDeltaSet oswLineDist δ s (δ ^ (-ε)) S)
    {F : Finset (Bool × (ℤ × ℤ))} (hF : ∀ i, i ∈ F ↔ ∃ L ∈ S, oswLineCell N L = i) :
    OSChartNonconc N s (10 ^ 15 * δ ^ (-ε)) F := by
  obtain ⟨hδ0, hs0, hC, hnc'⟩ := hnc
  have hcov : oswClosedCoveringNumber oswLineDist δ S ≤ F.card := by
    refine oswClosedCoveringNumber_le_card oswLineDist δ S (oswLineCell N) F ?_ ?_ ?_
    · intro i hi; exact (hF i).mp hi
    · intro a ha; exact (hF _).mpr ⟨a, ha, rfl⟩
    · intro a ha a' ha' h
      have := oswLineCell_dist_le_of_eq hδ1 (hS ha) (hS ha') h
      have h2 := FrostmanDyadic.side_pos N
      linarith
  refine ⟨?_, hs0, by positivity, fun c m hm Q => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    exact ⟨oswLineCell N a, (hF _).mpr ⟨a, ha, rfl⟩⟩
  have hM : ∀ (z : OSWAffineLine) (F' : Finset (Bool × (ℤ × ℤ))),
      (∀ i ∈ F', ∃ a ∈ OSWNearBall δ, oswLineCell N a = i ∧ oswLineDist z a ≤ δ) →
      F'.card ≤ 2 * (2 * 10240 + 1) ^ 2 := fun z F' h => oswLineCell_card_le hδ1 hW z F' h
  have hdiam : ∀ a ∈ OSWNearBall δ, ∀ a' ∈ OSWNearBall δ,
      oswCoarse m N (oswLineCell N a) = oswCoarse m N (oswLineCell N a') →
        oswLineDist a a' ≤ max δ (168 * FrostmanDyadic.side m) := fun a ha a' ha' h =>
    (oswLineDist_le_of_coarse_eq hm hδ1 ha ha' h).trans (le_max_right _ _)
  have key := card_filter_le_of_nonconc oswLineDist δ (max δ (168 * FrostmanDyadic.side m))
    (δ ^ (-ε)) s S (OSWNearBall δ) hS (oswLineCell N) (oswCoarse m N) (2 * (2 * 10240 + 1) ^ 2)
    (by norm_num) hM hdiam (le_max_left _ _) hδ0.le hC.le hnc' F hF hcov (c, Q)
  have hsm := FrostmanDyadic.side_pos m
  have hr : max δ (168 * FrostmanDyadic.side m) ≤ 512 * FrostmanDyadic.side m :=
    max_le (side_le_side_mul hm hW) (by linarith)
  have hr0 : 0 ≤ max δ (168 * FrostmanDyadic.side m) := (hδ0.le).trans (le_max_left _ _)
  have hb := card_bound_step (M := 2 * (2 * 10240 + 1) ^ 2) (by norm_num) hC.le
    (Nat.cast_nonneg F.card) hs0 hs2 hr0 hsm.le hr
  have hd := card_dyadicDescendants_osChart_le F c m N Q
  have hd' : ((dyadicDescendants m N (osChart c F) Q).card : ℝ) ≤
      ((F.filter (fun i => oswCoarse m N i = (c, Q))).card : ℝ) := by exact_mod_cast hd
  push_cast at key hb
  exact hd'.trans (key.trans hb)

end

end Kolmogorov.PointToSet
