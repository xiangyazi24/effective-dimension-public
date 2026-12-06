/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DyadicNonconcentration
import EffectiveDimension.OuterMeasure.DyadicCubes
import EffectiveDimension.Line.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic

/-! # Exact incidence of a half-open point cell and graph-dual cell -/

namespace Kolmogorov.PointToSet

open Set

/-- Lower corner bound for multiplication on a signed rectangle. -/
def dyadicCornerMin (a₀ a₁ x₀ x₁ : ℝ) : ℝ :=
  min (min (a₀*x₀) (a₀*x₁)) (min (a₁*x₀) (a₁*x₁))

/-- Upper corner bound for multiplication on a signed rectangle. -/
def dyadicCornerMax (a₀ a₁ x₀ x₁ : ℝ) : ℝ :=
  max (max (a₀*x₀) (a₀*x₁)) (max (a₁*x₀) (a₁*x₁))

private theorem mul_mem_corner_pair (a : ℝ) {x₀ x x₁ : ℝ} (hx : x ∈ Icc x₀ x₁) :
    min (a*x₀) (a*x₁) ≤ a*x ∧ a*x ≤ max (a*x₀) (a*x₁) := by
  by_cases ha : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 ha),
      (mul_le_mul_of_nonneg_left hx.2 ha).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge ha)),
      (mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge ha)).trans (le_max_left _ _)⟩

/-- The product of a slope in `[a₀, a₁]` and a coordinate in `[x₀, x₁]` lies between the corner minimum and the corner maximum. -/
theorem mul_mem_dyadicCornerInterval {a₀ a₁ x₀ x₁ a x : ℝ}
    (ha : a ∈ Icc a₀ a₁) (hx : x ∈ Icc x₀ x₁) :
    a*x ∈ Icc (dyadicCornerMin a₀ a₁ x₀ x₁) (dyadicCornerMax a₀ a₁ x₀ x₁) := by
  have hax := mul_mem_corner_pair x ha
  rw [mul_comm x a₀, mul_comm x a₁, mul_comm x a] at hax
  have hl := mul_mem_corner_pair a₀ hx
  have hr := mul_mem_corner_pair a₁ hx
  exact ⟨(le_min ((min_le_left _ _).trans hl.1) ((min_le_right _ _).trans hr.1)).trans hax.1,
    hax.2.trans (max_le (hl.2.trans (le_max_left _ _)) (hr.2.trans (le_max_right _ _)))⟩

private theorem corner_extrema {a₀ a₁ x₀ x₁ : ℝ} (ha : a₀ ≤ a₁) (hx : x₀ ≤ x₁) :
    (∃ a ∈ Icc a₀ a₁, ∃ x ∈ Icc x₀ x₁, a*x = dyadicCornerMin a₀ a₁ x₀ x₁) ∧
    (∃ a ∈ Icc a₀ a₁, ∃ x ∈ Icc x₀ x₁, a*x = dyadicCornerMax a₀ a₁ x₀ x₁) := by
  have ha₀ : a₀ ∈ Icc a₀ a₁ := ⟨le_rfl,ha⟩
  have ha₁ : a₁ ∈ Icc a₀ a₁ := ⟨ha,le_rfl⟩
  have hx₀ : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl,hx⟩
  have hx₁ : x₁ ∈ Icc x₀ x₁ := ⟨hx,le_rfl⟩
  constructor
  · unfold dyadicCornerMin
    simp only [min_def]
    split_ifs <;> first
      | exact ⟨a₀,ha₀,x₀,hx₀,rfl⟩
      | exact ⟨a₀,ha₀,x₁,hx₁,rfl⟩
      | exact ⟨a₁,ha₁,x₀,hx₀,rfl⟩
      | exact ⟨a₁,ha₁,x₁,hx₁,rfl⟩
  · unfold dyadicCornerMax
    simp only [max_def]
    split_ifs <;> first
      | exact ⟨a₀,ha₀,x₀,hx₀,rfl⟩
      | exact ⟨a₀,ha₀,x₁,hx₁,rfl⟩
      | exact ⟨a₁,ha₁,x₀,hx₀,rfl⟩
      | exact ⟨a₁,ha₁,x₁,hx₁,rfl⟩

/-- A graph `y = a*x+b` from the half-open parameter rectangle meets the
half-open point rectangle exactly when the two strict corner comparisons
hold. The four coordinates can have arbitrary signs. -/
theorem dyadicHalfOpen_graph_incidence_iff {a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : ℝ}
    (ha : a₀ < a₁) (hb : b₀ < b₁) (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (∃ a ∈ Ico a₀ a₁, ∃ b ∈ Ico b₀ b₁, ∃ x ∈ Ico x₀ x₁, a*x+b ∈ Ico y₀ y₁) ↔
      b₀ + dyadicCornerMin a₀ a₁ x₀ x₁ < y₁ ∧
      y₀ < b₁ + dyadicCornerMax a₀ a₁ x₀ x₁ := by
  constructor
  · rintro ⟨a,ha',b,hb',x,hx',hy'⟩
    have hprod := mul_mem_dyadicCornerInterval (Ico_subset_Icc_self ha') (Ico_subset_Icc_self hx')
    exact ⟨(add_le_add hb'.1 hprod.1).trans_lt (by simpa only [add_comm] using hy'.2),
      hy'.1.trans_lt (by simpa only [add_comm] using add_lt_add_of_lt_of_le hb'.2 hprod.2)⟩
  · rintro ⟨hlo,hhi⟩
    let lo := b₀ + dyadicCornerMin a₀ a₁ x₀ x₁
    let hi := b₁ + dyadicCornerMax a₀ a₁ x₀ x₁
    have hminmax := mul_mem_dyadicCornerInterval (a := a₀) (x := x₀)
      (show a₀ ∈ Icc a₀ a₁ from ⟨le_rfl,ha.le⟩) (show x₀ ∈ Icc x₀ x₁ from ⟨le_rfl,hx.le⟩)
    have hband : lo < hi := add_lt_add_of_lt_of_le hb (hminmax.1.trans hminmax.2)
    have hvband : max lo y₀ < min hi y₁ :=
      max_lt (lt_min hband hlo) (lt_min hhi hy)
    obtain ⟨v,hvl,hvu⟩ := exists_between hvband
    let S : Set (ℝ × ℝ × ℝ) := Ico a₀ a₁ ×ˢ (Ico x₀ x₁ ×ˢ Ico b₀ b₁)
    let F : ℝ × ℝ × ℝ → ℝ := fun z => z.1*z.2.1+z.2.2
    have hF : Continuous F := (continuous_fst.mul (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)
    have hS : IsPreconnected S := isPreconnected_Ico.prod (isPreconnected_Ico.prod isPreconnected_Ico)
    have hcl : closure S = Icc a₀ a₁ ×ˢ (Icc x₀ x₁ ×ˢ Icc b₀ b₁) := by
      simp only [S,closure_prod_eq,closure_Ico ha.ne,closure_Ico hx.ne,closure_Ico hb.ne]
    obtain ⟨⟨aL,haL,xL,hxL,hL⟩,⟨aH,haH,xH,hxH,hH⟩⟩ := corner_extrema ha.le hx.le
    have hlo' : lo ∈ closure (F '' S) := by
      apply image_closure_subset_closure_image hF
      refine ⟨(aL,xL,b₀), ?_, ?_⟩
      · rw [hcl]
        exact ⟨haL,hxL,le_rfl,hb.le⟩
      · simp only [F,lo,hL,add_comm]
    have hhi' : hi ∈ closure (F '' S) := by
      apply image_closure_subset_closure_image hF
      refine ⟨(aH,xH,b₁), ?_, ?_⟩
      · rw [hcl]
        exact ⟨haH,hxH,hb.le,le_rfl⟩
      · simp only [F,hi,hH,add_comm]
    have hbelow : ∃ u ∈ F '' S, u < v := by
      by_contra! h
      exact (not_le_of_gt ((le_max_left _ _).trans_lt hvl))
        (closure_minimal (t := Ici v) (fun u hu => h u hu) isClosed_Ici hlo')
    have habove : ∃ u ∈ F '' S, v < u := by
      by_contra! h
      exact (not_le_of_gt (hvu.trans_le (min_le_left _ _)))
        (closure_minimal (t := Iic v) (fun u hu => h u hu) isClosed_Iic hhi')
    obtain ⟨u,hu,huv⟩ := hbelow
    obtain ⟨w,hw,hvw⟩ := habove
    have hv : v ∈ F '' S := (hS.image F hF.continuousOn).ordConnected.out hu hw ⟨huv.le,hvw.le⟩
    obtain ⟨⟨a,x,b⟩,⟨ha',hx',hb'⟩,he⟩ := hv
    refine ⟨a,ha',b,hb',x,hx',?_⟩
    change F (a,x,b) ∈ Ico y₀ y₁
    rw [he]
    exact ⟨((le_max_right _ _).trans_lt hvl).le,hvu.trans_le (min_le_right _ _)⟩


/-- Lower endpoint of one signed dyadic address coordinate. -/
noncomputable def dyadicGraphCellLower (n : ℕ) (i : ℤ) : ℝ := i / (2:ℝ)^n

/-- The excluded upper endpoint of one signed address coordinate. -/
noncomputable def dyadicGraphCellUpper (n : ℕ) (i : ℤ) : ℝ := ((i:ℝ)+1) / (2:ℝ)^n

private theorem dyadicGraphCellLower_lt_upper (n : ℕ) (i : ℤ) :
    dyadicGraphCellLower n i < dyadicGraphCellUpper n i := by
  unfold dyadicGraphCellLower dyadicGraphCellUpper
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private theorem mem_dyadicCube_iff_graphIntervals {n : ℕ} {Q : Fin 2 → ℤ} {p : PlanePoint} :
    p ∈ dyadicCube n Q ↔
      p 0 ∈ Ico (dyadicGraphCellLower n (Q 0)) (dyadicGraphCellUpper n (Q 0)) ∧
      p 1 ∈ Ico (dyadicGraphCellLower n (Q 1)) (dyadicGraphCellUpper n (Q 1)) := by
  rw [mem_dyadicCube_iff, Fin.forall_fin_two]
  have hd : 0 < (2:ℝ)^n := by positivity
  simp only [mem_Ico, dyadicGraphCellLower, dyadicGraphCellUpper,
    div_le_iff₀ hd, lt_div_iff₀ hd, mul_comm]

/-- Literal Ren–Wang incidence in one graph chart: some point in Q lies
on some graph whose slope/intercept parameter belongs to T. The two
precisions need not agree. No test of line-through-center is substituted. -/
def dyadicGraphCellIncidence (n m : ℕ) (Q T : Fin 2 → ℤ) : Prop :=
  ∃ p ∈ dyadicCube n Q, ∃ d ∈ dyadicCube m T, p 1 = d 0 * p 0 + d 1

/-- The graph-cell incidence is equivalent to an explicit comparison of the lower and upper corner bounds of the two cells. -/
theorem dyadicGraphCellIncidence_iff (n m : ℕ) (Q T : Fin 2 → ℤ) :
    dyadicGraphCellIncidence n m Q T ↔
      (dyadicGraphCellLower m (T 1) +
        dyadicCornerMin (dyadicGraphCellLower m (T 0)) (dyadicGraphCellUpper m (T 0))
          (dyadicGraphCellLower n (Q 0)) (dyadicGraphCellUpper n (Q 0))
          < dyadicGraphCellUpper n (Q 1)) ∧
      (dyadicGraphCellLower n (Q 1) <
        dyadicGraphCellUpper m (T 1) +
        dyadicCornerMax (dyadicGraphCellLower m (T 0)) (dyadicGraphCellUpper m (T 0))
          (dyadicGraphCellLower n (Q 0)) (dyadicGraphCellUpper n (Q 0))) := by
  rw [←dyadicHalfOpen_graph_incidence_iff
    (dyadicGraphCellLower_lt_upper m (T 0)) (dyadicGraphCellLower_lt_upper m (T 1))
    (dyadicGraphCellLower_lt_upper n (Q 0)) (dyadicGraphCellLower_lt_upper n (Q 1))]
  constructor
  · rintro ⟨p,hp,d,hd,hgraph⟩
    obtain ⟨hx,hy⟩ := mem_dyadicCube_iff_graphIntervals.mp hp
    obtain ⟨ha,hb⟩ := mem_dyadicCube_iff_graphIntervals.mp hd
    exact ⟨d 0,ha,d 1,hb,p 0,hx,hgraph ▸ hy⟩
  · rintro ⟨a,ha,b,hb,x,hx,hy⟩
    refine ⟨lineParameters x (a*x+b),
      mem_dyadicCube_iff_graphIntervals.mpr ?_,
      lineParameters a b,mem_dyadicCube_iff_graphIntervals.mpr ?_,?_⟩
    · simpa only [lineParameters_zero,lineParameters_one] using And.intro hx hy
    · simpa only [lineParameters_zero,lineParameters_one] using And.intro ha hb
    · simp only [lineParameters_zero,lineParameters_one]


private theorem frostmanDyadic_cell_eq_dyadicCube (k : ℕ) (Q : DyadicCellAddress) :
    FrostmanDyadic.cell k Q = dyadicCube k ![Q.1,Q.2] := by
  ext p
  have hc (i : Fin 2) : FrostmanDyadic.coord k p i = dyadicCubeAddress k p i := by
    unfold FrostmanDyadic.coord dyadicCubeAddress FrostmanDyadic.side
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
  change (FrostmanDyadic.coord k p 0,FrostmanDyadic.coord k p 1) = Q ↔
    dyadicCubeAddress k p = ![Q.1,Q.2]
  rw [Prod.ext_iff, funext_iff, Fin.forall_fin_two, hc, hc]
  simp

/-- This specializes the two-precision graph predicate to the existing
Ren–Wang incidence predicate in the slope/intercept chart. -/
theorem dyadicTubeMeetsPointCell_iff_graphIncidence
    (k : ℕ) (Q L : DyadicCellAddress) :
    DyadicTubeMeetsPointCell k Q L ↔ dyadicGraphCellIncidence k k ![Q.1,Q.2] ![L.1,L.2] := by
  unfold DyadicTubeMeetsPointCell dyadicPointCell dyadicTubeCell dyadicGraphCellIncidence
  rw [frostmanDyadic_cell_eq_dyadicCube, frostmanDyadic_cell_eq_dyadicCube]
  constructor
  · rintro ⟨a,b,hL,p,hQ,hgraph⟩
    exact ⟨p,hQ,lineParameters a b,hL,by simpa only [lineParameters_zero,lineParameters_one]⟩
  · rintro ⟨p,hQ,d,hL,hgraph⟩
    have hd : lineParameters (d 0) (d 1) = d := by
      ext i
      fin_cases i <;> simp
    exact ⟨d 0,d 1,hd.symm ▸ hL,p,hQ,hgraph⟩

end Kolmogorov.PointToSet
