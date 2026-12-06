/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalHausdorffProductRates
import EffectiveDimension.Projections.OptimalOracleProductRetention
import EffectiveDimension.Products.ProductPacking
import EffectiveDimension.Products.BlockSwap

/-!
# Optimal Hausdorff oracles for regular-factor Euclidean products

Stull, arXiv:2101.11152v2, Lemma 21. The first factor must be nonempty
for the witness-based definition of an optimal oracle.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem product_log_div_tendsto_zero :
    Tendsto (fun r : ℕ => Real.log ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun r : ℕ => Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
      atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hs).tendsto_div_nhds_zero
  have hr : Tendsto (fun r : ℕ => 1 + 2 / (r : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
  have hh := hl.mul hr
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr'
  have h₀ : (r : ℝ) ≠ 0 := by exact_mod_cast hr'.ne'
  have h₂ : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private theorem product_log_linear_tail (C c d : ℝ) (hd : 0 < d) :
    ∀ᶠ r : ℕ in atTop,
      C * Real.logb 2 ((r : ℝ) + 2) + c ≤ d * (r : ℝ) := by
  have hh := (product_log_div_tendsto_zero.const_mul (C / Real.log 2)).add
    (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at hh
  have he : Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + c) / (r : ℝ)) atTop (𝓝 0) := by
    apply hh.congr
    intro r
    simp only [Real.logb]
    ring
  filter_upwards [he.eventually (gt_mem_nhds hd), eventually_gt_atTop 0] with r hr hr'
  have hp : (0 : ℝ) < r := by exact_mod_cast hr'
  exact ((div_lt_iff₀ hp).mp hr).le

private theorem product_image2_append (m n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin m))) (G : Set (EuclideanSpace ℝ (Fin n))) :
    Set.image2 euclideanAppend F G = euclideanProductSet m n F G := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩

private theorem dimH_product_swap_le (m n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin m))) (G : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet m n F G) ≤ dimH (euclideanProductSet n m G F) := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle
    (euclideanPresentation (n+m)) (euclideanProductSet n m G F)
  refine (hausdorffLeSupPointDimension (euclideanPresentation (m+n))
    (euclideanProductSet m n F G) A).trans ?_
  refine iSup_le fun z => iSup_le fun hz => ?_
  rcases hz with ⟨x,hx,y,hy,rfl⟩
  rw [euclideanAppend_dimension_swap m n A x y]
  exact (le_iSup_of_le (euclideanAppend y x)
    (le_iSup_of_le (f := fun _ : euclideanAppend y x ∈ euclideanProductSet n m G F =>
      (staticPointDimensions (euclideanPresentation (n+m)) A (euclideanAppend y x)).1)
      ⟨y,hy,x,hx,rfl⟩ le_rfl)).trans hA

private theorem dimH_product_swap (m n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin m))) (G : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (euclideanProductSet m n F G) = dimH (euclideanProductSet n m G F) :=
  le_antisymm (dimH_product_swap_le m n F G) (dimH_product_swap_le n m G F)

/-- For nonempty F with equal Hausdorff and packing dimension, its product
with G admits an optimal Hausdorff oracle iff G does. This is Stull's
Lemma 21 with its necessary nonempty hypothesis, for positive ambient
dimensions; the second factor itself is allowed to be empty. -/
theorem exists_optimalHausdorffOracle_euclideanProduct_iff_of_pos
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (F : Set (EuclideanSpace ℝ (Fin m))) (G : Set (EuclideanSpace ℝ (Fin n)))
    (hF : F.Nonempty) (hpack : dimH F = metricPackingDimension F) :
    (∃ A, OptimalHausdorffOracle (euclideanPresentation (m + n))
      (euclideanProductSet m n F G) A) ↔
      ∃ A, OptimalHausdorffOracle (euclideanPresentation n) G A := by
  rw [← product_image2_append m n F G]
  apply exists_optimalHausdorffOracle_product_iff_of_precision
    (euclideanPresentation m) (euclideanPresentation n) (euclideanPresentation (m+n))
    euclideanAppend pointOracle F G hF (Real.dimH_ne_top F) (Real.dimH_ne_top G) hpack
  · intro hG
    rw [product_image2_append]
    refine le_antisymm ?_ (euclideanProduct_dimension_chain m n hm hn F G hF hG).1
    rw [dimH_product_swap m n F G]
    exact (euclideanProduct_dimension_hausdorff_upper n m hn hm G F).trans (by
      rw [← hpack, add_comm])
  · intro A x y d hd
    obtain ⟨C, _, hC⟩ := euclideanProduct_precision_subadditive m n hm hn A
    filter_upwards [product_log_linear_tail 16 C d hd] with r hr
    linarith only [hC x y r, hr]
  · intro A x y d hd
    obtain ⟨C, _, hC⟩ := euclideanProduct_precision_relative_lower m n hm hn A y
    filter_upwards [product_log_linear_tail 20 C d hd] with r hr
    linarith only [hC x r, hr]
  · intro A B x y d hd
    obtain ⟨M, hM, hlinear⟩ := euclideanProduct_condition_grid_linear n A y
    obtain ⟨C, hC⟩ := precisionLoss_second_le_joint m n hm hn A (oracleJoin A B)
      (oracle_joins A B) y M hM hlinear
    filter_upwards [product_log_linear_tail 50 C d hd] with r hr
    linarith only [hC x r, hr]


private theorem product_zero_right (m : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin m))) (G : Set (EuclideanSpace ℝ (Fin 0)))
    (hG : G.Nonempty) : euclideanProductSet m 0 F G = F := by
  have heq (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin 0)) :
      euclideanAppend x y = x := by
    ext i
    have h : Fin.castAdd 0 i = i := Fin.ext rfl
    simpa only [h] using euclideanAppend_castAdd x y i
  ext z
  constructor
  · rintro ⟨x,hx,y,_,rfl⟩
    simpa only [heq] using hx
  · intro hz
    obtain ⟨y,hy⟩ := hG
    exact ⟨z,hz,y,hy,(heq z y).symm⟩

private theorem productOptimal_swap (m n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin m))) (G : Set (EuclideanSpace ℝ (Fin n)))
    (A : Set ℕ)
    (hA : OptimalHausdorffOracle (euclideanPresentation (m+n))
      (euclideanProductSet m n F G) A) :
    OptimalHausdorffOracle (euclideanPresentation (n+m))
      (euclideanProductSet n m G F) A := by
  refine ⟨le_antisymm ?_ (hausdorffLeSupPointDimension (euclideanPresentation (n+m))
    (euclideanProductSet n m G F) A), ?_⟩
  · refine iSup_le fun z => iSup_le fun hz => ?_
    rcases hz with ⟨y, hy, x, hx, rfl⟩
    rw [euclideanAppend_dimension_swap n m A y x, ← dimH_product_swap m n F G,
      ← hA.1]
    exact le_iSup_of_le (euclideanAppend x y)
      (le_iSup_of_le (f := fun _ : euclideanAppend x y ∈ euclideanProductSet m n F G =>
          (staticPointDimensions (euclideanPresentation (m+n)) A (euclideanAppend x y)).1)
        ⟨x,hx,y,hy,rfl⟩ le_rfl)
  · intro B ε hε
    let d := ε / 3
    let O := oracleJoin A B
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨z,hz,hdiv,hret⟩ := hA.2 B d hd
    rcases hz with ⟨x,hx,y,hy,rfl⟩
    refine ⟨euclideanAppend y x, ⟨y,hy,x,hx,rfl⟩, ?_, ?_⟩
    · rw [← dimH_product_swap m n F G, euclideanAppend_dimension_swap n m O y x]
      exact hdiv.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by dsimp [d]; linarith)))
    · obtain ⟨c, _, hc⟩ := euclideanAppend_swap_precision_log m n A
      obtain ⟨c', _, hc'⟩ := euclideanAppend_swap_precision_log m n O
      filter_upwards [hret, product_log_linear_tail 8 c d hd,
          product_log_linear_tail 8 c' d hd] with r hr ht ht'
      have h := (hc x y r).2
      have h' := (hc' x y r).1
      dsimp only [d, O] at *
      linarith only [hr, ht, ht', h, h']

/-- Stull's Lemma 21 with the nonempty first-factor repair, including zero
ambient dimensions and an arbitrary, possibly empty, second set. -/
theorem exists_optimalHausdorffOracle_euclideanProduct_iff
    (m n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin m))) (G : Set (EuclideanSpace ℝ (Fin n)))
    (hF : F.Nonempty) (hpack : dimH F = metricPackingDimension F) :
    (∃ A, OptimalHausdorffOracle (euclideanPresentation (m + n))
      (euclideanProductSet m n F G) A) ↔
      ∃ A, OptimalHausdorffOracle (euclideanPresentation n) G A := by
  by_cases hG : G.Nonempty
  swap
  · have hempty : G = ∅ := Set.not_nonempty_iff_eq_empty.mp hG
    subst G
    rw [← product_image2_append, Set.image2_empty_right]
    constructor <;> rintro ⟨A,hA⟩ <;> exact
      (not_optimalHausdorffOracle_empty _ A hA).elim
  by_cases hm : m = 0
  · subst m
    have heq := product_zero_right n G F hF
    constructor
    · rintro ⟨A,hA⟩
      have h := productOptimal_swap 0 n F G A hA
      exact ⟨A, heq ▸ h⟩
    · rintro ⟨A,hA⟩
      have h : OptimalHausdorffOracle (euclideanPresentation (n+0))
          (euclideanProductSet n 0 G F) A := heq.symm ▸ hA
      exact ⟨A, productOptimal_swap n 0 G F A h⟩
  by_cases hn : n = 0
  · subst n
    rw [product_zero_right m F G hG]
    have hdim : dimH G = 0 := by
      apply dimH_subsingleton
      intro x _ y _
      ext i
      exact Fin.elim0 i
    have hp : metricPackingDimension G = 0 := by
      apply le_antisymm
      · obtain ⟨y, _⟩ := hG
        refine (packingLeSupPointDimension (euclideanPresentation 0) G (pointOracle y)).trans ?_
        refine iSup_le fun x => iSup_le fun _ => ?_
        have hx : x = y := by
          ext i
          exact Fin.elim0 i
        rw [hx, pointOracle_staticPointDimensions_upper_zero]
      · exact bot_le
    exact iff_of_true
      (exists_optimalHausdorffOracle_euclidean_of_dimH_eq_packing m F hF hpack)
      (exists_optimalHausdorffOracle_euclidean_of_dimH_eq_packing 0 G hG (hdim.trans hp.symm))
  exact exists_optimalHausdorffOracle_euclideanProduct_iff_of_pos
    m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) F G hF hpack

end Kolmogorov.PointToSet
