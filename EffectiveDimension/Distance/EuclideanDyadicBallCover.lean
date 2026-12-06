/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanDyadicCoding
import EffectiveDimension.Distance.QuadtreePlanarCoding

/-! # Ball covers by finite Euclidean dyadic cylinders
Physical comparison for the compact extraction in Lutz–Stull,
arXiv:1711.02124v2, Lemma 4.2. -/

namespace Kolmogorov.PointToSet.EuclideanDyadic

open Set Metric
open scoped ENNReal BigOperators

private def extend {d : ℕ} (w : Word d) (j : ℕ) : Fin d → Fin 2 :=
  if h : j < w.1 then w.2 ⟨j,h⟩ else fun _ => 0

private def coordinateLabel {d : ℕ} (w : Word d) (i : Fin d) : ℕ :=
  Quadtree.prefixValue (fun j => extend w j i) w.1

private theorem coordinateLabel_bounds {d : ℕ} {w : Word d} {x : Address d}
    (hx : x ∈ wordCell w) (i : Fin d) :
    (coordinateLabel w i : ℝ) * FrostmanDyadic.side w.1 ≤ coded x i ∧
    coded x i ≤ ((coordinateLabel w i : ℝ) + 1) * FrostmanDyadic.side w.1 := by
  have he : Quadtree.prefixValue (fun j => x j i) w.1 = coordinateLabel w i := by
    apply Quadtree.prefixValue_congr
    intro j hj
    simpa [extend,hj] using congrArg (fun v : Fin d → Fin 2 => v i) (hx ⟨j,hj⟩)
  simpa only [coded_apply, he] using Quadtree.ofDigits_bounds (fun j => x j i) w.1

private theorem label_injective {d : ℕ} (n : ℕ) :
    Function.Injective (fun w : Fin n → (Fin d → Fin 2) =>
      fun i : Fin d => coordinateLabel ⟨n,w⟩ i) := by
  intro a b hab
  funext j i
  have he := congrFun hab i
  have h := Quadtree.prefixValue_inj (n := n) he j.1 j.isLt
  simpa [extend, j.isLt] using h

private noncomputable def centreLabel {d : ℕ} (n : ℕ) (p : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : ℤ := ⌊p i / FrostmanDyadic.side n⌋

private theorem label_near {d : ℕ} {w : Word d} {x : Address d}
    (hx : x ∈ wordCell w) {p : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hp : coded x ∈ ball p r) (hr : r ≤ FrostmanDyadic.side w.1) (i : Fin d) :
    centreLabel w.1 p i - 1 ≤ (coordinateLabel w i : ℤ) ∧
      (coordinateLabel w i : ℤ) ≤ centreLabel w.1 p i + 1 := by
  have hpos := FrostmanDyadic.side_pos w.1
  have hpl : (centreLabel w.1 p i : ℝ) * FrostmanDyadic.side w.1 ≤ p i :=
    (le_div_iff₀ hpos).mp (Int.floor_le _)
  have hpu : p i < ((centreLabel w.1 p i : ℝ) + 1) * FrostmanDyadic.side w.1 :=
    (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one _)
  obtain ⟨hxl, hxu⟩ := coordinateLabel_bounds hx i
  have hd : |coded x i - p i| ≤ dist (coded x) p := by
    simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (coded x - p) i
  obtain ⟨hbl, hbu⟩ := abs_lt.mp (hd.trans_lt ((mem_ball.mp hp).trans_le hr))
  have hl : (centreLabel w.1 p i : ℝ) - 2 < (coordinateLabel w i : ℝ) := by
    apply (lt_of_mul_lt_mul_right · hpos.le)
    rw [sub_mul]
    linarith
  have hu : (coordinateLabel w i : ℝ) < (centreLabel w.1 p i : ℝ) + 2 := by
    apply (lt_of_mul_lt_mul_right · hpos.le)
    rw [add_mul]
    linarith
  have hl' : centreLabel w.1 p i - 2 < (coordinateLabel w i : ℤ) := by exact_mod_cast hl
  have hu' : (coordinateLabel w i : ℤ) < centreLabel w.1 p i + 2 := by exact_mod_cast hu
  omega

/-- At a level whose dyadic side is at least the ball radius, its full
address preimage is covered by at most (3^d) cylinders of that level,
including all binary representations on their boundaries.
Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2, physical comparison. -/
theorem preimage_ball_covered {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {n : ℕ} {r : ℝ} (hr : r ≤ ((2 : ℝ)^n)⁻¹) :
    ∃ q : Finset (Word d), q.card ≤ 3^d ∧ (∀ w ∈ q, w.1 = n) ∧
      coded ⁻¹' ball p r ⊆ ⋃ w ∈ q, wordCell w := by
  classical
  let f (w : Fin n → (Fin d → Fin 2)) : Word d := ⟨n,w⟩
  let T : Finset (Fin n → (Fin d → Fin 2)) := Finset.univ.filter fun w =>
    ∀ i : Fin d, centreLabel n p i - 1 ≤ (coordinateLabel (f w) i : ℤ) ∧
      (coordinateLabel (f w) i : ℤ) ≤ centreLabel n p i + 1
  let coord (w : T) (i : Fin d) : ℤ :=
    (coordinateLabel (f w.1) i : ℤ) - centreLabel n p i + 1
  have hcoord (w : T) (i : Fin d) : 0 ≤ coord w i ∧ coord w i < 3 := by
    obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp w.2).2 i
    dsimp [coord]
    omega
  let lab (w : T) (i : Fin d) : Fin 3 :=
    ⟨(coord w i).toNat, by
      have hc := hcoord w i
      omega⟩
  have hi : Function.Injective lab := by
    intro a b he
    apply Subtype.ext
    apply label_injective n
    funext i
    have hh := congrArg Fin.val (congrFun he i)
    change (coord a i).toNat = (coord b i).toNat at hh
    have ha := (hcoord a i).1
    have hb := (hcoord b i).1
    have hv : coord a i = coord b i := by omega
    change (coordinateLabel (f a.1) i : ℤ) - centreLabel n p i + 1 =
      (coordinateLabel (f b.1) i : ℤ) - centreLabel n p i + 1 at hv
    exact_mod_cast (show (coordinateLabel (f a.1) i : ℤ) =
      (coordinateLabel (f b.1) i : ℤ) by omega)
  have hct : T.card ≤ 3^d := by
    simpa [Fintype.card_coe, Fintype.card_fun] using Fintype.card_le_of_injective lab hi
  refine ⟨T.image f, Finset.card_image_le.trans hct, ?_, ?_⟩
  · intro w hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    rfl
  · intro x hx
    let u : Fin n → (Fin d → Fin 2) := fun i => x i.1
    have hu : x ∈ wordCell (f u) := fun _ => rfl
    have hT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      label_near hu hx (by simpa only [Quadtree.inv_two_pow_eq_side] using hr) i⟩
    exact mem_iUnion.mpr ⟨f u, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hT, hu⟩⟩

end Kolmogorov.PointToSet.EuclideanDyadic
