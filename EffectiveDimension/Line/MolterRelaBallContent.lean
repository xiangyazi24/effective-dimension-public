/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.MolterRelaBallPairs
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Separated pairs in a single-scale cover of a line section

Molter and Rela, *Furstenberg sets for a fractal set of directions*,
arXiv:1009.0481, Lemma 4.1 and Theorem 4.3. For each first ball hitting the
section, discarding one neighborhood of the selected point leaves enough
content to require many second balls at the same scale.
This count supports Lutz–Stull, arXiv:1612.00143v3, Theorem 11.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open scoped BigOperators ENNReal NNReal

private theorem molterRela_outerMeasure_le_ballCover {B : Type*}
    (μ : OuterMeasure PlanePoint) (X : Set PlanePoint) (C : Finset B)
    (center : B → PlanePoint) (δ : ℝ) (weight : ℝ≥0∞)
    (hCover : X ⊆ ⋃ i ∈ C, Metric.ball (center i) δ)
    (hWeight : ∀ i ∈ C, μ (Metric.ball (center i) δ) ≤ weight) :
    μ X ≤ (C.card : ℝ≥0∞) * weight := by
  calc
    μ X ≤ μ (⋃ i ∈ C, Metric.ball (center i) δ) := measure_mono hCover
    _ ≤ ∑ i ∈ C, μ (Metric.ball (center i) δ) :=
      measure_biUnion_finset_le C _
    _ ≤ ∑ _i ∈ C, weight := Finset.sum_le_sum hWeight
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem molterRela_count_of_mass (near weight mass : ℝ≥0∞) {L N : ℕ}
    (hSmall : mass ≤ near + (N : ℝ≥0∞) * weight)
    (hLarge : near + (L : ℝ≥0∞) * weight < mass) : L ≤ N := by
  apply le_of_not_gt
  intro hlt
  have hcast : (N : ℝ≥0∞) ≤ (L : ℝ≥0∞) := by exact_mod_cast hlt.le
  have hmul : (N : ℝ≥0∞) * weight ≤ (L : ℝ≥0∞) * weight :=
    mul_le_mul' hcast le_rfl
  exact (not_lt_of_ge (hSmall.trans (add_le_add le_rfl hmul))) hLarge

private theorem molterRela_coveredPairs_card {B : Type*} (C F : Finset B)
    (hit : B → B → Prop) [DecidableRel hit] (L : ℕ)
    (hF : F ⊆ C) (hFirst : L ≤ F.card)
    (hRow : ∀ i ∈ F, L ≤ (C.filter (hit i)).card) :
    L ^ 2 ≤ ((C ×ˢ C).filter fun p => hit p.1 p.2).card := by
  have hInd (i : B) : (∑ j ∈ C, if hit i j then (1 : ℕ) else 0) = (C.filter (hit i)).card :=
    Finset.sum_boole (R := ℕ) (hit i) C
  calc
    L ^ 2 ≤ F.card * L := by
      rw [pow_two]
      exact Nat.mul_le_mul_right L hFirst
    _ = ∑ _i ∈ F, L := by simp
    _ ≤ ∑ i ∈ F, (C.filter (hit i)).card := Finset.sum_le_sum hRow
    _ ≤ ∑ i ∈ C, (C.filter (hit i)).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => Nat.zero_le _)
    _ = ∑ p ∈ C ×ˢ C, if hit p.1 p.2 then 1 else 0 := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl (fun i _ => (hInd i).symm)
    _ = _ := Finset.sum_boole (R := ℕ) (fun p => hit p.1 p.2) (C ×ˢ C)

open Classical in
private theorem molterRela_firstBallHits {B : Type*}
    (μ : OuterMeasure PlanePoint) (X : Set PlanePoint) (C : Finset B)
    (center : B → PlanePoint) (δ : ℝ) (weight near : ℝ≥0∞) (L : ℕ)
    (hCover : X ⊆ ⋃ i ∈ C, Metric.ball (center i) δ)
    (hWeight : ∀ i ∈ C, μ (Metric.ball (center i) δ) ≤ weight)
    (hLarge : near + (L : ℝ≥0∞) * weight < μ X) :
    L ≤ (C.filter fun i => ∃ x ∈ X, x ∈ Metric.ball (center i) δ).card := by
  let F := C.filter fun i => ∃ x ∈ X, x ∈ Metric.ball (center i) δ
  have hsub : X ⊆ ⋃ i ∈ F, Metric.ball (center i) δ := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hCover hx)
    have hMem : i ∈ F := Finset.mem_filter.mpr ⟨hi, x, hx, hxi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hMem, hxi⟩
  have hmass : μ X ≤ (F.card : ℝ≥0∞) * weight :=
    molterRela_outerMeasure_le_ballCover μ X F center δ weight hsub
      (fun i hi => hWeight i (Finset.filter_subset _ _ hi))
  exact molterRela_count_of_mass near weight (μ X) (hmass.trans le_add_self) hLarge

open Classical in
private theorem molterRela_separatedBallRow {B : Type*}
    (μ : OuterMeasure PlanePoint) (X : Set PlanePoint) (C : Finset B)
    (center : B → PlanePoint) (δ s : ℝ) (weight near : ℝ≥0∞) (L : ℕ)
    (hCover : X ⊆ ⋃ i ∈ C, Metric.ball (center i) δ)
    (hWeight : ∀ i ∈ C, μ (Metric.ball (center i) δ) ≤ weight)
    (hLarge : near + (L : ℝ≥0∞) * weight < μ X)
    (i : B) (x : PlanePoint) (hx : x ∈ X) (hxi : x ∈ Metric.ball (center i) δ)
    (hNear : μ (Metric.ball x s) ≤ near) :
    L ≤ (C.filter fun j => ∃ x ∈ X, x ∈ Metric.ball (center i) δ ∧
      ∃ y ∈ X, y ∈ Metric.ball (center j) δ ∧ s ≤ dist y x).card := by
  let hit (j : B) := ∃ x ∈ X, x ∈ Metric.ball (center i) δ ∧
    ∃ y ∈ X, y ∈ Metric.ball (center j) δ ∧ s ≤ dist y x
  let F := C.filter hit
  have hsub : X \ Metric.ball x s ⊆ ⋃ j ∈ F, Metric.ball (center j) δ := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp (hCover hy.1)
    have hdist : s ≤ dist y x := le_of_not_gt (fun h => hy.2 (Metric.mem_ball.mpr h))
    have hpair : hit j := ⟨x, hx, hxi, y, hy.1, hyj, hdist⟩
    have hMem : j ∈ F := Finset.mem_filter.mpr ⟨hj, hpair⟩
    exact Set.mem_iUnion₂.mpr ⟨j, hMem, hyj⟩
  have hmass : μ (X \ Metric.ball x s) ≤ (F.card : ℝ≥0∞) * weight :=
    molterRela_outerMeasure_le_ballCover μ (X \ Metric.ball x s) F
      center δ weight hsub (fun j hj => hWeight j (Finset.filter_subset _ _ hj))
  have hsplit := measure_le_inter_add_sdiff μ X (Metric.ball x s)
  have hleft : μ (X ∩ Metric.ball x s) ≤ near :=
    (measure_mono Set.inter_subset_right).trans hNear
  exact molterRela_count_of_mass near weight (μ X) (hsplit.trans (add_le_add hleft hmass)) hLarge

open Classical in
/-- If the section's content exceeds `near + L * weight`, and a ball of
radius `s` has content at most `near`, at least `L²` ordered pairs contain
points of the section at distance at least `s`. The content can be a
fixed-diameter Hausdorff outer measure and needs no measurability of the
section. Molter–Rela, arXiv:1009.0481, inequalities (17)–(18). -/
theorem molterRela_ballContent_separatedPairs {B : Type*}
    (μ : OuterMeasure PlanePoint) (X : Set PlanePoint) (C : Finset B)
    (center : B → PlanePoint) (δ s : ℝ) (weight near : ℝ≥0∞) (L : ℕ)
    (hCover : X ⊆ ⋃ i ∈ C, Metric.ball (center i) δ)
    (hWeight : ∀ i ∈ C, μ (Metric.ball (center i) δ) ≤ weight)
    (hNear : ∀ x ∈ X, μ (Metric.ball x s) ≤ near)
    (hLarge : near + (L : ℝ≥0∞) * weight < μ X) :
    L ^ 2 ≤ ((C ×ˢ C).filter fun p =>
      ∃ x ∈ X, x ∈ Metric.ball (center p.1) δ ∧
        ∃ y ∈ X, y ∈ Metric.ball (center p.2) δ ∧ s ≤ dist y x).card := by
  let first := C.filter fun i => ∃ x ∈ X, x ∈ Metric.ball (center i) δ
  let hit (i j : B) := ∃ x ∈ X, x ∈ Metric.ball (center i) δ ∧
    ∃ y ∈ X, y ∈ Metric.ball (center j) δ ∧ s ≤ dist y x
  apply molterRela_coveredPairs_card C first hit L (Finset.filter_subset _ _)
    (molterRela_firstBallHits μ X C center δ weight near L hCover hWeight hLarge)
  intro i hi
  obtain ⟨_, x, hx, hxi⟩ := Finset.mem_filter.mp hi
  exact molterRela_separatedBallRow μ X C center δ s weight near L hCover hWeight hLarge
    i x hx hxi (hNear x hx)

/-- A single-scale family of balls covering content-rich line sections
forces a small finite cover of their unit directions. The direction
cover radius is `8δ/s` and each direction contributes at least `L²`
separated ball pairs. Molter–Rela, arXiv:1009.0481, Theorem 4.3. -/
theorem molterRela_direction_cover_of_fiber_content {B : Type*}
    (J : Set PlanePoint) (hJ : TotallyBounded J)
    (base : PlanePoint → PlanePoint) (X : PlanePoint → Set PlanePoint)
    (μ : OuterMeasure PlanePoint) (C : Finset B) (center : B → PlanePoint)
    (δ s : ℝ) (weight near : ℝ≥0∞) (L : ℕ)
    (hδ : 0 < δ) (hs : 2 * δ ≤ s)
    (hUnit : ∀ e ∈ J, ‖e‖ = 1)
    (hLine : ∀ e ∈ J, X e ⊆ lineCarrier (base e) e)
    (hCover : ∀ e ∈ J, X e ⊆ ⋃ i ∈ C, Metric.ball (center i) δ)
    (hWeight : ∀ i ∈ C, μ (Metric.ball (center i) δ) ≤ weight)
    (hNear : ∀ e ∈ J, ∀ x ∈ X e, μ (Metric.ball x s) ≤ near)
    (hLarge : ∀ e ∈ J, near + (L : ℝ≥0∞) * weight < μ (X e)) :
    ∃ D : Finset PlanePoint,
      J ⊆ ⋃ e ∈ D, Metric.closedBall e (8 * δ / s) ∧
      D.card * L ^ 2 ≤ C.card ^ 2 * 2 := by
  classical
  have hspos : 0 < s := (show 0 < 2 * δ by positivity).trans_le hs
  let ε := Real.toNNReal (4 * δ / s)
  have hpos : 0 < 4 * δ / s := by positivity
  have hε : (ε : ℝ) = 4 * δ / s := Real.coe_toNNReal _ hpos.le
  have hεne : ε ≠ 0 := by
    intro hzero
    rw [hzero, NNReal.coe_zero] at hε
    exact hpos.ne' hε.symm
  obtain ⟨D, hsub, hDcover, hDsep⟩ := molterRela_exists_separated_cover J hJ ε hεne
  have hRadius : 2 * (ε : ℝ) = 8 * δ / s := by rw [hε]; ring
  refine ⟨D, ?_, ?_⟩
  · have hCover' := Metric.isCover_iff_subset_iUnion_closedBall.mp hDcover
    rw [NNReal.coe_mul, NNReal.coe_ofNat, hRadius] at hCover'
    exact hCover'
  let hit (e : PlanePoint) (p : B × B) :=
    ∃ x ∈ X e, x ∈ Metric.ball (center p.1) δ ∧
      ∃ y ∈ X e, y ∈ Metric.ball (center p.2) δ ∧ s ≤ dist y x
  apply molterRela_separatedDirections_ballPair_count D C center hit δ s (L ^ 2) hδ hs
  · exact fun e he => hUnit e (hsub he)
  · intro e he f hf hne
    rw [← hRadius]
    exact hDsep e he f hf hne
  · intro e he p _ hhit
    obtain ⟨x, hx, hxp, y, hy, hyq, hsep⟩ := hhit
    obtain ⟨u, hu⟩ := hLine e (hsub he) hx
    obtain ⟨v, hv⟩ := hLine e (hsub he) hy
    refine ⟨x, hxp, y, hyq, hsep, v - u, ?_⟩
    rw [hu, hv, sub_smul]
    abel
  · intro e he
    exact molterRela_ballContent_separatedPairs μ (X e) C center δ s weight near L
      (hCover e (hsub he)) hWeight (hNear e (hsub he)) (hLarge e (hsub he))

end Kolmogorov.PointToSet
