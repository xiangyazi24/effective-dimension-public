/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.AlgorithmicRandomness.LevelStrings
import EffectiveDimension.Complexity.CountableCapitalMixture
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card

/-!
# Exact capital gives a countable prefix-growth cover

Let `D` be a nonnegative capital on binary words with finite root and exact child
equation `D (w ++ [false]) + D (w ++ [true]) = q * D w`. The total capital on level `n`
is `D [] * q ^ n`. If `D` strongly succeeds on a set `A` of paths (the real-valued capital
along each path tends to infinity), the sets `tailAboveOne A D m` of paths whose capital
stays at least one from length `m` on increase to `A`, and the number of distinct length-`n`
prefixes of `tailAboveOne A D m` is at most `D [] * q ^ n` for `m ≤ n`.

The statements use `ℝ≥0∞`-valued capitals, so `q = 0` is allowed; the real-parameter
versions assume only `0 ≤ q`. No division by `q` or by the root capital is used.
-/

namespace EffectiveDimension.ExactCapitalCover

noncomputable section

open Kolmogorov Filter
open scoped BigOperators ENNReal Topology

/-- Exact conservation on the duplicate-free list of one binary level. -/
theorem sum_levelList_exact {q : ℝ≥0∞} {D : BitString → ℝ≥0∞}
    (hchildren : ∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w)
    (n : ℕ) :
    ((levelList n).map D).sum = q ^ n * D [] := by
  induction n with
  | zero => simp [levelList]
  | succ n ih =>
    simp only [levelList, List.map_append, List.map_map, List.sum_append,
      Function.comp_def]
    rw [← List.sum_map_add]
    simp_rw [hchildren]
    rw [List.sum_map_mul_left, ih, pow_succ]
    ac_rfl

/-- Exact total capital at level n, without normalizing the root. -/
theorem sum_levelFinset_exact {q : ℝ≥0∞} {D : BitString → ℝ≥0∞}
    (hchildren : ∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w)
    (n : ℕ) :
    ∑ w ∈ levelFinset n, D w = D [] * q ^ n := by
  rw [sum_levelFinset_eq_sum_levelList, sum_levelList_exact hchildren, mul_comm]

/-- An arbitrary set of paths has a finite image at every prefix length. -/
theorem finite_prefix_image (A : Set CantorSeq) (n : ℕ) :
    ((fun x => cantorPrefix x n) '' A).Finite := by
  refine (levelFinset n).finite_toSet.subset ?_
  rintro w ⟨x, hx, rfl⟩
  exact mem_levelFinset.mpr (cantorPrefix_length x n)

/-- Distinct realized prefixes above one can be charged to the whole level. -/
theorem prefix_ncard_le_of_one_le {q : ℝ≥0∞} {D : BitString → ℝ≥0∞}
    (hchildren : ∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w)
    (A : Set CantorSeq) (n : ℕ)
    (habove : ∀ x ∈ A, 1 ≤ D (cantorPrefix x n)) :
    (((fun x => cantorPrefix x n) '' A).ncard : ℝ≥0∞) ≤ D [] * q ^ n := by
  classical
  let P : Finset BitString := (finite_prefix_image A n).toFinset
  have hcard : P.card = ((fun x => cantorPrefix x n) '' A).ncard :=
    (Set.ncard_eq_toFinset_card _ (finite_prefix_image A n)).symm
  have hsub : P ⊆ levelFinset n := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := (finite_prefix_image A n).mem_toFinset.mp hw
    exact mem_levelFinset.mpr (cantorPrefix_length x n)
  have hcapital : ∀ w ∈ P, (1 : ℝ≥0∞) ≤ D w := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := (finite_prefix_image A n).mem_toFinset.mp hw
    exact habove x hx
  rw [← hcard]
  calc
    (P.card : ℝ≥0∞) = ∑ _w ∈ P, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ w ∈ P, D w := Finset.sum_le_sum hcapital
    _ ≤ ∑ w ∈ levelFinset n, D w :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le)
    _ = D [] * q ^ n := sum_levelFinset_exact hchildren n

/-- Finite multiplier and root justify the real-valued count estimate. -/
theorem prefix_ncard_toReal_le_of_one_le {q : ℝ≥0∞} {D : BitString → ℝ≥0∞}
    (hq : q ≠ ⊤) (hroot : D [] ≠ ⊤)
    (hchildren : ∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w)
    (A : Set CantorSeq) (n : ℕ)
    (habove : ∀ x ∈ A, 1 ≤ D (cantorPrefix x n)) :
    (((fun x => cantorPrefix x n) '' A).ncard : ℝ) ≤
      (D []).toReal * q.toReal ^ n := by
  have hbound : D [] * q ^ n ≠ ⊤ :=
    ENNReal.mul_ne_top hroot (ENNReal.pow_ne_top hq)
  have h := ENNReal.toReal_mono hbound
    (prefix_ncard_le_of_one_le hchildren A n habove)
  simpa only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow] using h

/-- Paths of A whose capital stays above one at every length from m onward. -/
def tailAboveOne (A : Set CantorSeq) (D : BitString → ℝ≥0∞) (m : ℕ) :
    Set CantorSeq :=
  {x | x ∈ A ∧ ∀ n, m ≤ n → (1 : ℝ≥0∞) ≤ D (cantorPrefix x n)}

theorem tailAboveOne_subset (A : Set CantorSeq) (D : BitString → ℝ≥0∞) (m : ℕ) :
    tailAboveOne A D m ⊆ A :=
  fun _ hx => hx.1

/-- Enlarging the starting index weakens the all-future-length requirement. -/
theorem monotone_tailAboveOne (A : Set CantorSeq) (D : BitString → ℝ≥0∞) :
    Monotone (tailAboveOne A D) := by
  intro m k hmk x hx
  exact ⟨hx.1, fun n hkn => hx.2 n (hmk.trans hkn)⟩

/-- Strong success makes the explicit threshold pieces cover exactly A. -/
theorem iUnion_tailAboveOne_eq (A : Set CantorSeq) (D : BitString → ℝ≥0∞)
    (hfinite : ∀ w, D w ≠ ⊤)
    (hlim : ∀ x ∈ A,
      Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) :
    (⋃ m : ℕ, tailAboveOne A D m) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    exact hm.1
  · intro hx
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (hlim x hx)) (1 : ℝ)
    refine Set.mem_iUnion.mpr ⟨m, hx, ?_⟩
    intro n hn
    apply (ENNReal.toReal_le_toReal (by simp) (hfinite (cantorPrefix x n))).mp
    simpa only [ENNReal.toReal_one] using hm n hn

theorem tailAboveOne_prefix_ncard_le {q : ℝ≥0∞} {D : BitString → ℝ≥0∞}
    (hchildren : ∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w)
    (A : Set CantorSeq) (m n : ℕ) (hmn : m ≤ n) :
    (((fun x => cantorPrefix x n) '' tailAboveOne A D m).ncard : ℝ≥0∞) ≤
      D [] * q ^ n :=
  prefix_ncard_le_of_one_le hchildren (tailAboveOne A D m) n
    (fun _ hx => hx.2 n hmn)

theorem tailAboveOne_prefix_ncard_toReal_le {q : ℝ≥0∞} {D : BitString → ℝ≥0∞}
    (hq : q ≠ ⊤) (hroot : D [] ≠ ⊤)
    (hchildren : ∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w)
    (A : Set CantorSeq) (m n : ℕ) (hmn : m ≤ n) :
    (((fun x => cantorPrefix x n) '' tailAboveOne A D m).ncard : ℝ) ≤
      (D []).toReal * q.toReal ^ n :=
  prefix_ncard_toReal_le_of_one_le hq hroot hchildren (tailAboveOne A D m) n
    (fun _ hx => hx.2 n hmn)

/-- The complete explicit converse. Only finite root is assumed; everywhere
finiteness is obtained from the capital-mixture lemmas of `CountableCapitalMixture`. -/
theorem exact_capital_to_prefix_cover (A : Set CantorSeq)
    {q : ℝ≥0∞} {D : BitString → ℝ≥0∞}
    (hq : q ≠ ⊤) (hroot : D [] ≠ ⊤)
    (hchildren : ∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w)
    (hlim : ∀ x ∈ A,
      Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) :
    (∀ w, D w ≠ ⊤) ∧
    A = (⋃ m : ℕ, tailAboveOne A D m) ∧
    (∀ m, tailAboveOne A D m ⊆ A) ∧
    Monotone (tailAboveOne A D) ∧
    (∀ m n, m ≤ n →
      (((fun x => cantorPrefix x n) '' tailAboveOne A D m).ncard : ℝ≥0∞) ≤
        D [] * q ^ n) ∧
    (∀ m n, m ≤ n →
      (((fun x => cantorPrefix x n) '' tailAboveOne A D m).ncard : ℝ) ≤
        (D []).toReal * q.toReal ^ n) := by
  have hfinite : ∀ w, D w ≠ ⊤ :=
    ClassicalMixture.ne_top_of_root_children hq hroot hchildren
  exact ⟨hfinite, (iUnion_tailAboveOne_eq A D hfinite hlim).symm,
    tailAboveOne_subset A D, monotone_tailAboveOne A D,
    tailAboveOne_prefix_ncard_le hchildren A,
    tailAboveOne_prefix_ncard_toReal_le hq hroot hchildren A⟩

/-- Real-parameter version with the exact child equation
scaled by `ENNReal.ofReal q`. The universal real coefficient is the actual root capital. -/
theorem exact_real_capital_to_prefix_cover (A : Set CantorSeq)
    (q : ℝ) (hq : 0 ≤ q) (D : BitString → ℝ≥0∞)
    (hroot : D [] ≠ ⊤)
    (hchildren : ∀ w,
      D (w ++ [false]) + D (w ++ [true]) = ENNReal.ofReal q * D w)
    (hlim : ∀ x ∈ A,
      Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) :
    A = (⋃ m : ℕ, tailAboveOne A D m) ∧
    (∀ m n, m ≤ n →
      (((fun x => cantorPrefix x n) '' tailAboveOne A D m).ncard : ℝ) ≤
        (D []).toReal * q ^ n) := by
  obtain ⟨hfinite, hcover, hsub, hmono, hcount, hreal⟩ :=
    exact_capital_to_prefix_cover A ENNReal.ofReal_ne_top hroot hchildren hlim
  refine ⟨hcover, ?_⟩
  intro m n hmn
  simpa only [ENNReal.toReal_ofReal hq] using hreal m n hmn

/-- Packaging for a later infimum argument: a countable increasing cover and
one finite nonnegative real coefficient for every member's eventual bound. -/
theorem exists_countable_prefix_growth_cover (A : Set CantorSeq)
    (q : ℝ) (hq : 0 ≤ q) (D : BitString → ℝ≥0∞)
    (hroot : D [] ≠ ⊤)
    (hchildren : ∀ w,
      D (w ++ [false]) + D (w ++ [true]) = ENNReal.ofReal q * D w)
    (hlim : ∀ x ∈ A,
      Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) :
    ∃ (B : ℕ → Set CantorSeq) (C : ℝ),
      C = (D []).toReal ∧ 0 ≤ C ∧
      A = (⋃ m : ℕ, B m) ∧ (∀ m, B m ⊆ A) ∧ Monotone B ∧
      (∀ m n, m ≤ n →
        (((fun x => cantorPrefix x n) '' B m).ncard : ℝ) ≤ C * q ^ n) := by
  obtain ⟨hcover, hcount⟩ := exact_real_capital_to_prefix_cover A q hq D
    hroot hchildren hlim
  exact ⟨tailAboveOne A D, (D []).toReal, rfl, ENNReal.toReal_nonneg,
    hcover, tailAboveOne_subset A D, monotone_tailAboveOne A D, hcount⟩

end

end EffectiveDimension.ExactCapitalCover
