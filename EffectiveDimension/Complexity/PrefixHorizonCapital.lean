/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.AlgorithmicRandomness.Cantor
import EffectiveDimension.Complexity.CountableCapitalMixture
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

/-!
# Prefix-horizon capital

The converse construction to `ExactCapitalCover`. A set `A` of paths whose length-`n`
prefixes number at most `C * p ^ n` (for `n ≥ N`) carries an exact capital: one finite-root
function `D` on binary words with `D (w ++ [false]) + D (w ++ [true]) = q * D w`, root at most
`C * (u * p) ^ N / (1 - u * p)`, and `(u * q) ^ n ≤ D (cantorPrefix x n)` for `x ∈ A`, `n ≥ N`.
The capital is the unweighted sum over horizons of the cylinder indicators of the allowed
prefixes, scaled by `u ^ n`, where `u` is the reciprocal horizon scale. The critical inequalities
are `u * p < 1` (finite root) and `1 < (u * q).toReal` (divergence along `A`). The
horizon sum is unweighted because the dyadic weights of a countable mixture would spoil the
diagonal growth.

The count is the `ncard` of the image of `A` under `cantorPrefix · n`, which is finite.
-/

namespace EffectiveDimension.PrefixHorizon

noncomputable section

open Kolmogorov Filter
open scoped BigOperators ENNReal Topology

/-- Appending one bit specifies the next coordinate of a prefix. -/
theorem isCantorPrefix_append_singleton_iff (w : BitString) (b : Bool)
    (x : CantorSeq) :
    IsCantorPrefix (w ++ [b]) x ↔ IsCantorPrefix w x ∧ x w.length = b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hi' : i < (w ++ [b]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      simpa only [List.getElem_append_left hi] using h i hi'
    · simpa using h w.length (by simp)
  · rintro ⟨h, hb⟩ i hi
    by_cases hiw : i < w.length
    · simpa only [List.getElem_append_left hiw] using h i hiw
    · have hieq : i = w.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      simpa using hb

/-- Cylinder indicator of one infinite path, in the word convention of `cantorPrefix`. -/
def pathIndicator (x : CantorSeq) (w : BitString) : ℝ≥0∞ := by
  classical
  exact if IsCantorPrefix w x then 1 else 0

theorem pathIndicator_children (x : CantorSeq) (w : BitString) :
    pathIndicator x (w ++ [false]) + pathIndicator x (w ++ [true]) =
      pathIndicator x w := by
  classical
  simp only [pathIndicator, isCantorPrefix_append_singleton_iff]
  by_cases hw : IsCantorPrefix w x
  · cases hb : x w.length <;> simp [hw]
  · simp [hw]

@[simp] theorem pathIndicator_nil (x : CantorSeq) : pathIndicator x [] = 1 := by
  classical
  simp [pathIndicator, IsCantorPrefix]

/-- A single path carries exact q-capital; no success claim is made for it. -/
def pathCapital (q : ℝ≥0∞) (x : CantorSeq) (w : BitString) : ℝ≥0∞ :=
  q ^ w.length * pathIndicator x w

theorem pathCapital_children (q : ℝ≥0∞) (x : CantorSeq) (w : BitString) :
    pathCapital q x (w ++ [false]) + pathCapital q x (w ++ [true]) =
      q * pathCapital q x w := by
  simp only [pathCapital, List.length_append, List.length_singleton, pow_succ]
  rw [← mul_add, pathIndicator_children]
  ac_rfl

@[simp] theorem pathCapital_nil (q : ℝ≥0∞) (x : CantorSeq) :
    pathCapital q x [] = 1 := by
  simp [pathCapital]

theorem pathCapital_zeroTail_self (q : ℝ≥0∞) (v : BitString) :
    pathCapital q (prependCantor v (fun _ => false)) v = q ^ v.length := by
  classical
  simp [pathCapital, pathIndicator, isCantorPrefix_prepend]

/-- Horizon n: one zero-tail atom for each distinct word supplied at that level. -/
def horizon (P : ℕ → Finset BitString) (u q : ℝ≥0∞) (n : ℕ)
    (w : BitString) : ℝ≥0∞ :=
  u ^ n * ∑ v ∈ P n, pathCapital q (prependCantor v (fun _ => false)) w

theorem horizon_children (P : ℕ → Finset BitString) (u q : ℝ≥0∞)
    (n : ℕ) (w : BitString) :
    horizon P u q n (w ++ [false]) + horizon P u q n (w ++ [true]) =
      q * horizon P u q n w := by
  unfold horizon
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp_rw [pathCapital_children]
  rw [← Finset.mul_sum]
  ac_rfl

@[simp] theorem horizon_root (P : ℕ → Finset BitString) (u q : ℝ≥0∞)
    (n : ℕ) : horizon P u q n [] = u ^ n * (P n).card := by
  simp [horizon]

/-- The matching horizon contains the actual prefix's atom with coefficient u^n. -/
theorem horizon_diagonal {P : ℕ → Finset BitString} (u q : ℝ≥0∞)
    (x : CantorSeq) (n : ℕ) (hmem : cantorPrefix x n ∈ P n) :
    (u * q) ^ n ≤ horizon P u q n (cantorPrefix x n) := by
  have hsingle := Finset.single_le_sum_of_canonicallyOrdered
    (f := fun v => pathCapital q (prependCantor v (fun _ => false))
      (cantorPrefix x n)) hmem
  have hmul := mul_le_mul_right hsingle (u ^ n)
  simpa only [horizon, pathCapital_zeroTail_self, cantorPrefix_length, mul_pow]
    using hmul

/-- The horizon index changes with prefix length; there are no extra mixture weights. -/
def capital (P : ℕ → Finset BitString) (u q : ℝ≥0∞) (N : ℕ)
    (w : BitString) : ℝ≥0∞ :=
  ∑' j : ℕ, horizon P u q (N + j) w

theorem capital_children (P : ℕ → Finset BitString) (u q : ℝ≥0∞)
    (N : ℕ) (w : BitString) :
    capital P u q N (w ++ [false]) + capital P u q N (w ++ [true]) =
      q * capital P u q N w := by
  unfold capital
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  exact horizon_children P u q (N + j) w

/-- The count estimate is used at every horizon in the tail, including N itself. -/
theorem capital_root_le {P : ℕ → Finset BitString} {u p q C : ℝ≥0∞}
    {N : ℕ} (hcount : ∀ n, N ≤ n → (P n).card ≤ C * p ^ n) :
    capital P u q N [] ≤ C * (u * p) ^ N / (1 - u * p) := by
  calc
    capital P u q N [] ≤ ∑' j : ℕ, C * (u * p) ^ (N + j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [horizon_root]
      calc
        u ^ (N + j) * (P (N + j)).card ≤
            u ^ (N + j) * (C * p ^ (N + j)) :=
          mul_le_mul_right (hcount (N + j) (Nat.le_add_right N j)) _
        _ = C * (u * p) ^ (N + j) := by rw [mul_pow]; ac_rfl
    _ = C * (u * p) ^ N / (1 - u * p) := by
      simp only [pow_add, ← mul_assoc, ENNReal.tsum_mul_left,
        ENNReal.tsum_geometric, div_eq_mul_inv]

theorem capital_ne_top {P : ℕ → Finset BitString} {u p q C : ℝ≥0∞}
    {N : ℕ} (hr : u * p < 1) (hC : C ≠ ⊤) (hq : q ≠ ⊤)
    (hcount : ∀ n, N ≤ n → (P n).card ≤ C * p ^ n)
    (w : BitString) : capital P u q N w ≠ ⊤ := by
  have hbound : C * (u * p) ^ N / (1 - u * p) ≠ ⊤ := by
    apply ENNReal.div_ne_top
    · exact ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hr.ne_top)
    · exact (tsub_pos_iff_lt.mpr hr).ne'
  exact ClassicalMixture.ne_top_of_root_children hq
    (ne_top_of_le_ne_top hbound (capital_root_le hcount))
    (capital_children P u q N) w

theorem capital_diagonal {P : ℕ → Finset BitString} (u q : ℝ≥0∞)
    {N n : ℕ} (hn : N ≤ n) (x : CantorSeq)
    (hmem : cantorPrefix x n ∈ P n) :
    (u * q) ^ n ≤ capital P u q N (cantorPrefix x n) := by
  calc
    (u * q) ^ n ≤ horizon P u q n (cantorPrefix x n) :=
      horizon_diagonal u q x n hmem
    _ ≤ capital P u q N (cantorPrefix x n) := by
      have h := ENNReal.le_tsum (f := fun j : ℕ =>
        horizon P u q (N + j) (cantorPrefix x n)) (n - N)
      simpa only [capital, Nat.add_sub_of_le hn] using h

/-- The all-eventual-length lower bound proves strong, rather than ordinary, success. -/
theorem capital_strongLimit {P : ℕ → Finset BitString} {u p q C : ℝ≥0∞}
    {N : ℕ} (hr : u * p < 1) (hC : C ≠ ⊤) (hq : q ≠ ⊤)
    (hcount : ∀ n, N ≤ n → (P n).card ≤ C * p ^ n)
    (hgrowth : 1 < (u * q).toReal) (x : CantorSeq)
    (hmem : ∀ n, N ≤ n → cantorPrefix x n ∈ P n) :
    Tendsto (fun n => (capital P u q N (cantorPrefix x n)).toReal)
      atTop atTop := by
  apply tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    (tendsto_pow_atTop_atTop_of_one_lt hgrowth)
  simpa only [ENNReal.toReal_pow] using
    ENNReal.toReal_mono (capital_ne_top hr hC hq hcount (cantorPrefix x n))
      (capital_diagonal u q hn x (hmem n hn))

/-- Main finite-horizon assembly interface. No simultaneous choice of points is needed. -/
theorem finite_horizons_exact_capital {A : Set CantorSeq}
    {P : ℕ → Finset BitString} {u p q C : ℝ≥0∞} {N : ℕ}
    (hr : u * p < 1) (hC : C ≠ ⊤) (hq : q ≠ ⊤)
    (hcount : ∀ n, N ≤ n → (P n).card ≤ C * p ^ n)
    (hgrowth : 1 < (u * q).toReal)
    (hcover : ∀ x ∈ A, ∀ n, N ≤ n → cantorPrefix x n ∈ P n) :
    ∃ D : BitString → ℝ≥0∞,
      D [] ≤ C * (u * p) ^ N / (1 - u * p) ∧
      (∀ w, D w ≠ ⊤) ∧
      (∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w) ∧
      (∀ x ∈ A, ∀ n, N ≤ n → (u * q) ^ n ≤ D (cantorPrefix x n)) ∧
      (∀ x ∈ A, Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) := by
  refine ⟨capital P u q N, capital_root_le hcount,
    capital_ne_top hr hC hq hcount, capital_children P u q N, ?_, ?_⟩
  · intro x hx n hn
    exact capital_diagonal u q hn x (hcover x hx n hn)
  · intro x hx
    exact capital_strongLimit hr hC hq hcount hgrowth x (hcover x hx)

/-- Prefix growth supplies the finite horizon sets automatically. The count is
the ncard of the cantorPrefix image, with finiteness proved here;
there is no redefined prefix count, metric covering number, or gale predicate.

For real parameters, specialize
u = ofReal (1/a), p = ofReal p, q = ofReal q, C = ofReal C.
Then u*p < 1 is p/a < 1, and the diagonal base is q/a > 1. -/
theorem prefix_growth_exact_capital (A : Set CantorSeq)
    {u p q C : ℝ≥0∞} {N : ℕ}
    (hr : u * p < 1) (hC : C ≠ ⊤) (hq : q ≠ ⊤)
    (hcount : ∀ n, N ≤ n →
      (((fun x => cantorPrefix x n) '' A).ncard : ℝ≥0∞) ≤ C * p ^ n)
    (hgrowth : 1 < (u * q).toReal) :
    ∃ D : BitString → ℝ≥0∞,
      D [] ≤ C * (u * p) ^ N / (1 - u * p) ∧
      (∀ w, D w ≠ ⊤) ∧
      (∀ w, D (w ++ [false]) + D (w ++ [true]) = q * D w) ∧
      (∀ x ∈ A, ∀ n, N ≤ n → (u * q) ^ n ≤ D (cantorPrefix x n)) ∧
      (∀ x ∈ A, Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) := by
  classical
  have hfin : ∀ n : ℕ, ((fun x => cantorPrefix x n) '' A).Finite := by
    intro n
    let allAtLevel : Finset BitString :=
      Finset.univ.image (fun t : Fin n → Bool => List.ofFn t)
    refine allAtLevel.finite_toSet.subset ?_
    rintro w ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨(fun i : Fin n => x i), Finset.mem_univ _, rfl⟩
  let P : ℕ → Finset BitString := fun n => (hfin n).toFinset
  have hcard (n : ℕ) : (P n).card = ((fun x => cantorPrefix x n) '' A).ncard :=
    (Set.ncard_eq_toFinset_card _ (hfin n)).symm
  apply finite_horizons_exact_capital (P := P) hr hC hq
    (fun n hn => by rw [hcard]; exact hcount n hn) hgrowth
  intro x hx n hn
  exact (hfin n).mem_toFinset.mpr ⟨x, hx, rfl⟩

/-- Real-parameter form: a prefix-growth bound `C * p ^ n` with `1 ≤ p < a < q` gives an exact
capital at multiplier `q` whose growth along `A` is at least `(q / a) ^ n`.
The conclusion asserts actual finite capital and a quantitative lower bound at
EVERY sufficiently long prefix. It makes no computability assertion about A. -/
theorem prefix_growth_to_exact_capital (A : Set CantorSeq)
    (p a q C : ℝ) (N : ℕ)
    (hp : 1 ≤ p) (hpa : p < a) (haq : a < q) (hC : 0 ≤ C)
    (hcount : ∀ n, N ≤ n →
      (((fun x => cantorPrefix x n) '' A).ncard : ℝ) ≤ C * p ^ n) :
    ∃ D : BitString → ℝ≥0∞,
      D [] ≤ ENNReal.ofReal (C * (p / a) ^ N / (1 - p / a)) ∧
      (∀ w, D w ≠ ⊤) ∧
      (∀ w, D (w ++ [false]) + D (w ++ [true]) = ENNReal.ofReal q * D w) ∧
      (∀ x ∈ A, ∀ n, N ≤ n → (q / a) ^ n ≤ (D (cantorPrefix x n)).toReal) ∧
      (∀ x ∈ A, Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ha0 : 0 < a := hp0.trans hpa
  have hq0 : 0 < q := ha0.trans haq
  have hu0 : 0 ≤ 1 / a := (one_div_pos.mpr ha0).le
  have hpa0 : 0 ≤ p / a := div_nonneg hp0.le ha0.le
  have hqa0 : 0 ≤ q / a := div_nonneg hq0.le ha0.le
  have hratio : p / a < 1 := (div_lt_one ha0).mpr hpa
  have hup : ENNReal.ofReal (1 / a) * ENNReal.ofReal p =
      ENNReal.ofReal (p / a) := by
    rw [← ENNReal.ofReal_mul hu0]
    congr 1
    rw [one_div, div_eq_mul_inv]
    exact mul_comm _ _
  have huq : ENNReal.ofReal (1 / a) * ENNReal.ofReal q =
      ENNReal.ofReal (q / a) := by
    rw [← ENNReal.ofReal_mul hu0]
    congr 1
    rw [one_div, div_eq_mul_inv]
    exact mul_comm _ _
  have hr : ENNReal.ofReal (1 / a) * ENNReal.ofReal p < 1 := by
    rw [hup, ENNReal.ofReal_lt_one]
    exact hratio
  have hgrowth : 1 < (ENNReal.ofReal (1 / a) * ENNReal.ofReal q).toReal := by
    rw [huq, ENNReal.toReal_ofReal hqa0]
    exact (one_lt_div ha0).mpr haq
  have hcount' : ∀ n, N ≤ n →
      (((fun x => cantorPrefix x n) '' A).ncard : ℝ≥0∞) ≤
        ENNReal.ofReal C * ENNReal.ofReal p ^ n := by
    intro n hn
    have h := ENNReal.ofReal_le_ofReal (hcount n hn)
    simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_pow hp0.le] using h
  obtain ⟨D, hroot, hfinite, hchildren, hdiag, hlim⟩ :=
    prefix_growth_exact_capital A hr ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      hcount' hgrowth
  refine ⟨D, ?_, hfinite, hchildren, ?_, hlim⟩
  · have hbound :
        ENNReal.ofReal C *
            (ENNReal.ofReal (1 / a) * ENNReal.ofReal p) ^ N /
            (1 - ENNReal.ofReal (1 / a) * ENNReal.ofReal p) =
          ENNReal.ofReal (C * (p / a) ^ N / (1 - p / a)) := by
      rw [hup, ENNReal.ofReal_div_of_pos (sub_pos.mpr hratio),
        ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hpa0,
        ENNReal.ofReal_sub 1 hpa0, ENNReal.ofReal_one]
    exact hroot.trans_eq hbound
  · intro x hx n hn
    have h := ENNReal.toReal_mono (hfinite (cantorPrefix x n)) (hdiag x hx n hn)
    simpa only [huq, ENNReal.toReal_pow, ENNReal.toReal_ofReal hqa0] using h

end

end EffectiveDimension.PrefixHorizon
