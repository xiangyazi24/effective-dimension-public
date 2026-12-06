/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.QuadtreePrefixBasis
import EffectiveDimension.Distance.FrostmanDyadic
import Mathlib.Analysis.Real.OfDigits

/-! Binary address coding of the unit square and bounded overlap of
level cells against a physical ball. -/

namespace Kolmogorov.PointToSet.Quadtree

open Set FrostmanDyadic
open scoped BigOperators ENNReal NNReal

def digit (e : Fin 4) (i : Fin 2) : Fin 2 :=
  if i = 0 then ⟨e.1 / 2, by omega⟩ else ⟨e.1 % 2, by omega⟩

def pair (a b : Fin 2) : Fin 4 :=
  ⟨2 * a.1 + b.1, by omega⟩

@[simp] theorem digit_pair_zero (a b : Fin 2) : digit (pair a b) 0 = a := by
  revert a b
  decide

@[simp] theorem digit_pair_one (a b : Fin 2) : digit (pair a b) 1 = b := by
  revert a b
  decide

@[simp] theorem pair_digit (e : Fin 4) : pair (digit e 0) (digit e 1) = e := by
  revert e
  decide

noncomputable def coded (x : Address) : PlanePoint :=
  WithLp.toLp 2 (fun i : Fin 2 => Real.ofDigits (fun j => digit (x j) i))

@[simp] theorem coded_apply (x : Address) (i : Fin 2) :
    coded x i = Real.ofDigits (fun j => digit (x j) i) := rfl

theorem continuous_coded : Continuous coded := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro j
  exact (continuous_of_discreteTopology (f := fun e : Fin 4 => digit e i)).comp
    (continuous_apply j)

theorem exists_coded_eq_of_unit_square {y : PlanePoint} (hy : ∀ i : Fin 2, y i ∈ Icc 0 1) :
    ∃ x : Address, coded x = y := by
  have hs : ∀ i : Fin 2, ∃ d : ℕ → Fin 2, Real.ofDigits d = y i := by
    intro i
    obtain ⟨d, _, hd⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) (hy i)
    exact ⟨d, hd⟩
  choose d hd using hs
  let x : Address := fun n => pair (d 0 n) (d 1 n)
  refine ⟨x, ?_⟩
  ext i
  fin_cases i
  · simpa [x] using hd 0
  · simpa [x] using hd 1

theorem inv_two_pow_eq_side (n : ℕ) : ((2 : ℝ) ^ n)⁻¹ = side n := by
  simp [side, inv_pow, one_div]

theorem coded_dist_le_of_mem_wordCell {w : Word} {x y : Address}
    (hx : x ∈ wordCell w) (hy : y ∈ wordCell w) :
    dist (coded x) (coded y) ≤ 2 * side w.1 := by
  have hcoord (i : Fin 2) : |coded x i - coded y i| ≤ side w.1 := by
    rw [coded_apply, coded_apply, ← inv_two_pow_eq_side]
    exact Real.abs_ofDigits_sub_ofDigits_le (fun j h => congrArg (fun e => digit e i)
      ((hx ⟨j, h⟩).trans (hy ⟨j, h⟩).symm))
  have hs := PiLp.dist_sq_eq_of_L2 (coded x) (coded y)
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq] at hs
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
  nlinarith [side_pos w.1, dist_nonneg (x := coded x) (y := coded y)]

theorem ediam_image_wordCell_le (w : Word) :
    Metric.ediam (coded '' wordCell w) ≤ ENNReal.ofReal (2 * side w.1) := by
  apply Metric.ediam_le_of_forall_dist_le
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact coded_dist_le_of_mem_wordCell hx hy

def prefixValue (d : ℕ → Fin 2) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * prefixValue d n + (d n).1

theorem prefixValue_congr {a b : ℕ → Fin 2} {n : ℕ}
    (h : ∀ j < n, a j = b j) : prefixValue a n = prefixValue b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixValue, prefixValue, ih (fun j hj => h j (hj.trans_le (Nat.le_succ _))),
      h n (Nat.lt_succ_self _)]

theorem prefixValue_inj {a b : ℕ → Fin 2} {n : ℕ}
    (h : prefixValue a n = prefixValue b n) : ∀ j < n, a j = b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixValue, prefixValue] at h
    have h0 : prefixValue a n = prefixValue b n := by
      have := (a n).isLt
      have := (b n).isLt
      omega
    have h1 : a n = b n := Fin.ext (by omega)
    intro j hj
    by_cases hEq : j = n
    · simpa [hEq] using h1
    · exact ih h0 j (by omega)

theorem prefix_sum_eq (d : ℕ → Fin 2) (n : ℕ) :
    (∑ j ∈ Finset.range n, Real.ofDigitsTerm d j) = (prefixValue d n : ℝ) * side n := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, prefixValue, Real.ofDigitsTerm]
    push_cast
    rw [inv_two_pow_eq_side, side_succ]
    ring

theorem ofDigits_bounds (d : ℕ → Fin 2) (n : ℕ) :
    (prefixValue d n : ℝ) * side n ≤ Real.ofDigits d ∧
    Real.ofDigits d ≤ ((prefixValue d n : ℝ) + 1) * side n := by
  rw [Real.ofDigits_eq_sum_add_ofDigits d n, prefix_sum_eq]
  simp only [Nat.cast_ofNat, inv_two_pow_eq_side]
  have hl := Real.ofDigits_nonneg (fun i => d (i + n))
  have hu := Real.ofDigits_le_one (fun i => d (i + n))
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (side_pos n).le hl)
  · rw [add_mul, one_mul]
    exact add_le_add le_rfl (by
      simpa using mul_le_mul_of_nonneg_left hu (side_pos n).le)

def wordCoordinate (w : Word) (i : Fin 2) : ℕ :=
  prefixValue (fun j => digit (extend w j) i) w.1

def wordLabel (w : Word) : Index :=
  (wordCoordinate w 0, wordCoordinate w 1)

theorem code_mem_closed_grid {w : Word} {x : Address} (hx : x ∈ wordCell w) (i : Fin 2) :
    (wordCoordinate w i : ℝ) * side w.1 ≤ coded x i ∧
    coded x i ≤ ((wordCoordinate w i : ℝ) + 1) * side w.1 := by
  have he : prefixValue (fun j => digit (x j) i) w.1 = wordCoordinate w i := by
    apply prefixValue_congr
    intro j hj
    simpa [extend, hj] using congrArg (fun e => digit e i) (hx ⟨j, hj⟩)
  simpa [he] using ofDigits_bounds (fun j => digit (x j) i) w.1

theorem wordLabel_injective_at (n : ℕ) :
    Function.Injective (fun w : Fin n → Fin 4 => wordLabel ⟨n, w⟩) := by
  intro u v h
  have h0 : wordCoordinate ⟨n, u⟩ 0 = wordCoordinate ⟨n, v⟩ 0 := by
    have hh := congrArg Prod.fst h
    change ((wordCoordinate ⟨n,u⟩ 0 : ℕ) : ℤ) = (wordCoordinate ⟨n,v⟩ 0 : ℤ) at hh
    exact_mod_cast hh
  have h1 : wordCoordinate ⟨n, u⟩ 1 = wordCoordinate ⟨n, v⟩ 1 := by
    have hh := congrArg Prod.snd h
    change ((wordCoordinate ⟨n,u⟩ 1 : ℕ) : ℤ) = (wordCoordinate ⟨n,v⟩ 1 : ℤ) at hh
    exact_mod_cast hh
  funext j
  have hu := prefixValue_inj h0 j.1 j.isLt
  have hv := prefixValue_inj h1 j.1 j.isLt
  have a : digit (u j) 0 = digit (v j) 0 := by simpa [extend, j.isLt] using hu
  have b : digit (u j) 1 = digit (v j) 1 := by simpa [extend, j.isLt] using hv
  rw [← pair_digit (u j), ← pair_digit (v j), a, b]

theorem wordLabel_mem_nearby {w : Word} {x : Address} (hx : x ∈ wordCell w)
    {p : PlanePoint} {r : ℝ} (hp : coded x ∈ Metric.ball p r)
    (hr : r ≤ side w.1) : wordLabel w ∈ nearby w.1 p := by
  have hd : dist (coded x) p < side w.1 := (Metric.mem_ball.mp hp).trans_le hr
  have hcoord (i : Fin 2) :
      coord w.1 p i - 1 ≤ (wordCoordinate w i : ℤ) ∧
      (wordCoordinate w i : ℤ) ≤ coord w.1 p i + 1 := by
    obtain ⟨hpl, hpu⟩ := coord_interval w.1 p i
    obtain ⟨hxl, hxu⟩ := code_mem_closed_grid hx i
    obtain ⟨hbl, hbu⟩ := abs_lt.mp ((coord_distance_le (coded x) p i).trans_lt hd)
    have hl : ((coord w.1 p i : ℤ) : ℝ) - 2 < (wordCoordinate w i : ℝ) := by
      apply (lt_of_mul_lt_mul_right · (side_pos w.1).le)
      rw [sub_mul]
      linarith
    have hu : (wordCoordinate w i : ℝ) < ((coord w.1 p i : ℤ) : ℝ) + 2 := by
      apply (lt_of_mul_lt_mul_right · (side_pos w.1).le)
      rw [add_mul]
      linarith
    have hl' : coord w.1 p i - 2 < (wordCoordinate w i : ℤ) := by exact_mod_cast hl
    have hu' : (wordCoordinate w i : ℤ) < coord w.1 p i + 2 := by exact_mod_cast hu
    omega
  simpa [nearby, wordLabel, label, Finset.mem_product, Finset.mem_Icc] using
    And.intro (hcoord 0) (hcoord 1)

theorem preimage_ball_covered_by_nine
    (p : PlanePoint) {n : ℕ} {r : ℝ} (hr : r ≤ side n) :
    ∃ q : Finset Word, q.card ≤ 9 ∧ (∀ w ∈ q, w.1 = n) ∧
      coded ⁻¹' Metric.ball p r ⊆ ⋃ w ∈ q, wordCell w := by
  classical
  let f (w : Fin n → Fin 4) : Word := ⟨n, w⟩
  let t : Finset (Fin n → Fin 4) :=
    Finset.univ.filter (fun w => wordLabel (f w) ∈ nearby n p)
  let q := t.image f
  have ht : t.card ≤ (nearby n p).card := by
    apply Finset.card_le_card_of_injOn (fun w => wordLabel (f w))
    · intro w hw
      exact (Finset.mem_filter.mp hw).2
    · exact (wordLabel_injective_at n).injOn
  refine ⟨q, Finset.card_image_le.trans (ht.trans_eq (card_nearby n p)), ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rfl
  · intro x hx
    let u : Fin n → Fin 4 := fun i => x i.1
    have hu : x ∈ wordCell (f u) := fun _ => rfl
    have hl := wordLabel_mem_nearby hu hx hr
    exact mem_iUnion.mpr ⟨f u, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩), hu⟩⟩

end Kolmogorov.PointToSet.Quadtree

