/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Pi.Interval
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Stull, Theorem 8 (1): compact subsets of positive finite Hausdorff measure

D. M. Stull, *Pinned distance sets using effective dimension*
(arXiv 2207.12501v2), Theorem 8, part (1), a classical theorem
(Besicovitch, Davies 1952; Falconer, *The Geometry of Fractal Sets*, Thm 5.4;
Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Thm 8.13):

> Suppose `E ⊆ ℝⁿ` is compact and satisfies `𝓗^s(E) > 0`. Then there is a
> compact subset `F ⊆ E` such that `0 < 𝓗^s(F) < ∞`.

Main results:

* `stull_theorem8_compact`: the statement for `0 ≤ s`.
* `stull_theorem8_compact_not_of_neg`: for `s < 0` the conclusion fails for
  every `E` (Mathlib's `𝓗^s` of any point is `∞` when `s < 0`), and
  `not_stull_theorem8_compact_all_real`: the statement quantified over all
  real `s` is false.

The proof for `s > 0`
works in `ι → ℝ` with the sup metric: on the tree of dyadic cubes meeting `E`
we run a greedy flow bounded by the dyadic cut capacities (a fractional
version of the Besicovitch–Davies trimming), and `F` is the part of `E`
carried by the support of the flow.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

namespace StullTheorem8Compact

noncomputable section

open Classical

variable {ι : Type*}

/-! ### Dyadic cubes -/

/-- The dyadic parent of an integer address. -/
def par (z : ι → ℤ) : ι → ℤ := fun i => z i / 2

/-- The address of the half-open dyadic cube of side `2⁻ᵏ` containing `x`. -/
def node (k : ℕ) (x : ι → ℝ) : ι → ℤ := fun i => ⌊(2 : ℝ) ^ k * x i⌋

theorem par_node (k : ℕ) (x : ι → ℝ) : par (node (k + 1) x) = node k x := by
  funext i
  simp only [par, node]
  set a := (2 : ℝ) ^ k * x i
  have h2 : (2 : ℝ) ^ (k + 1) * x i = 2 * a := by rw [pow_succ]; ring
  rw [h2]
  have h1 : 2 * ⌊a⌋ ≤ ⌊2 * a⌋ := by
    rw [Int.le_floor]; push_cast; linarith [Int.floor_le a]
  have h3 : ⌊2 * a⌋ < 2 * ⌊a⌋ + 2 := by
    rw [Int.floor_lt]; push_cast; linarith [Int.lt_floor_add_one a]
  omega

theorem par_iterate_node (d k : ℕ) (x : ι → ℝ) : par^[d] (node (k + d) x) = node k x := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, show k + (d + 1) = (k + d) + 1 by omega, par_node, ih]

theorem par_iterate_node' {j K : ℕ} (h : j ≤ K) (x : ι → ℝ) :
    par^[K - j] (node K x) = node j x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using par_iterate_node d j x

/-- The closed dyadic cube with address `z` at level `k`. -/
def ccube (k : ℕ) (z : ι → ℤ) : Set (ι → ℝ) :=
  {x | ∀ i, (z i : ℝ) ≤ 2 ^ k * x i ∧ 2 ^ k * x i ≤ z i + 1}

theorem isClosed_ccube (k : ℕ) (z : ι → ℤ) : IsClosed (ccube k z) := by
  have : ccube k z = ⋂ i, ({x : ι → ℝ | (z i : ℝ) ≤ 2 ^ k * x i} ∩
      {x | 2 ^ k * x i ≤ z i + 1}) := by
    ext x; simp [ccube]
  rw [this]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)

theorem mem_ccube_node (k : ℕ) (x : ι → ℝ) : x ∈ ccube k (node k x) := fun _ =>
  ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

theorem ccube_succ_subset (k : ℕ) (z : ι → ℤ) : ccube (k + 1) z ⊆ ccube k (par z) := by
  intro x hx i
  obtain ⟨h1, h2⟩ := hx i
  have e : (2 : ℝ) ^ (k + 1) * x i = 2 * (2 ^ k * x i) := by rw [pow_succ]; ring
  rw [e] at h1 h2
  have q1 : 2 * (z i / 2) ≤ z i := by omega
  have q2 : z i ≤ 2 * (z i / 2) + 1 := by omega
  have r1 : (2 : ℝ) * ((z i / 2 : ℤ) : ℝ) ≤ z i := by exact_mod_cast q1
  have r2 : (z i : ℝ) ≤ 2 * ((z i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast q2
  simp only [par]
  constructor <;> linarith

theorem ccube_iterate_subset (d k : ℕ) (y : ι → ℤ) :
    ccube (k + d) y ⊆ ccube k (par^[d] y) := by
  induction d generalizing y with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact (show k + (d + 1) = (k + d) + 1 by omega) ▸ (ccube_succ_subset (k + d) y).trans (ih _)

theorem ccube_iterate_subset' {j K : ℕ} (h : j ≤ K) (y : ι → ℤ) :
    ccube K y ⊆ ccube j (par^[K - j] y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using ccube_iterate_subset d j y

theorem ediam_ccube_le [Fintype ι] (k : ℕ) (z : ι → ℤ) :
    ediam (ccube k z) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  apply ediam_le_of_forall_dist_le
  intro x hx y hy
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq]
  obtain ⟨a1, a2⟩ := hx i
  obtain ⟨b1, b2⟩ := hy i
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h : |2 ^ k * x i - 2 ^ k * y i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos hp] at h
  rw [one_div_pow, le_div_iff₀ hp]
  linarith

/-! ### Weights -/

/-- The weight `(2⁻ʲ)^s` of a level-`j` cube. -/
def wt (s : ℝ) (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ s

theorem wt_anti {s : ℝ} (hs : 0 ≤ s) {j k : ℕ} (h : j ≤ k) : wt s k ≤ wt s j := by
  unfold wt
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)) hs

theorem wt_ne_top {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : wt s j ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top

theorem wt_pos (s : ℝ) (j : ℕ) : 0 < wt s j := by
  unfold wt
  apply ENNReal.rpow_pos
  · exact ENNReal.ofReal_pos.2 (by positivity)
  · exact ENNReal.ofReal_ne_top

theorem tendsto_side : Tendsto (fun j : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem tendsto_wt {s : ℝ} (hs : 0 < s) : Tendsto (wt s) atTop (𝓝 0) := by
  have h1 := tendsto_side
  have h2 := (ENNReal.continuous_rpow_const (y := s)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos hs] at h2
  exact h2.comp h1

theorem ediam_ccube_rpow_le [Fintype ι] {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (z : ι → ℤ) :
    ediam (ccube k z) ^ s ≤ wt s k :=
  ENNReal.rpow_le_rpow (ediam_ccube_le k z) hs

/-! ### Cuts and capacities -/

/-- `C` is a cut of the family of finite sets of nodes `P` below the node `(k, z)`. -/
structure IsCut (P : ℕ → Finset (ι → ℤ)) (k : ℕ) (z : ι → ℤ)
    (C : Finset (ℕ × (ι → ℤ))) : Prop where
  below : ∀ a ∈ C, k ≤ a.1 ∧ par^[a.1 - k] a.2 = z
  cover : ∃ K, ∀ K' ≥ K, ∀ y ∈ P K', par^[K' - k] y = z →
    ∃ a ∈ C, a.1 ≤ K' ∧ par^[K' - a.1] y = a.2

/-- The cut capacity of `P` below `(k, z)`. -/
def cap (s : ℝ) (P : ℕ → Finset (ι → ℤ)) (k : ℕ) (z : ι → ℤ) : ℝ≥0∞ :=
  ⨅ (C : Finset (ℕ × (ι → ℤ))) (_ : IsCut P k z C), ∑ a ∈ C, wt s a.1

theorem exists_cut_lt {s : ℝ} {P : ℕ → Finset (ι → ℤ)} {k : ℕ} {z : ι → ℤ} {b : ℝ≥0∞}
    (h : cap s P k z < b) : ∃ C, IsCut P k z C ∧ ∑ a ∈ C, wt s a.1 < b := by
  simpa [cap, iInf_lt_iff] using h

theorem cap_le_wt (s : ℝ) (P : ℕ → Finset (ι → ℤ)) (k : ℕ) (z : ι → ℤ) :
    cap s P k z ≤ wt s k := by
  refine (iInf₂_le ({(k, z)} : Finset (ℕ × (ι → ℤ))) ⟨?_, ⟨k, ?_⟩⟩).trans (by simp)
  · intro a ha
    rw [Finset.mem_singleton] at ha
    subst ha
    simp
  · intro K' hK' y _ hy
    exact ⟨(k, z), Finset.mem_singleton_self _, hK', hy⟩

theorem cap_ne_top {s : ℝ} (hs : 0 ≤ s) (P : ℕ → Finset (ι → ℤ)) (k : ℕ) (z : ι → ℤ) :
    cap s P k z ≠ ⊤ :=
  ne_top_of_le_ne_top (wt_ne_top hs k) (cap_le_wt s P k z)

theorem cap_mono (s : ℝ) {P Q : ℕ → Finset (ι → ℤ)} (h : ∀ k, P k ⊆ Q k) (k : ℕ)
    (z : ι → ℤ) : cap s P k z ≤ cap s Q k z := by
  refine le_iInf₂ fun C hC => iInf₂_le C ⟨hC.below, ?_⟩
  obtain ⟨K, hK⟩ := hC.cover
  exact ⟨K, fun K' hK' y hy => hK K' hK' y (h K' hy)⟩

theorem mem_of_iterate {P : ℕ → Finset (ι → ℤ)} (hP : ∀ k y, y ∈ P (k + 1) → par y ∈ P k)
    (d j : ℕ) (y : ι → ℤ) (hy : y ∈ P (j + d)) : par^[d] y ∈ P j := by
  induction d generalizing y with
  | zero => simpa using hy
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (hP _ _ hy)

theorem mem_of_iterate' {P : ℕ → Finset (ι → ℤ)} (hP : ∀ k y, y ∈ P (k + 1) → par y ∈ P k)
    {j K : ℕ} (h : j ≤ K) (y : ι → ℤ) (hy : y ∈ P K) : par^[K - j] y ∈ P j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using mem_of_iterate hP d j y hy

theorem sum_biUnion_le' {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ≥0∞) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ b ∈ t a ∪ s.biUnion t, f b
        ≤ ∑ b ∈ t a ∪ s.biUnion t, f b + ∑ b ∈ t a ∩ s.biUnion t, f b := le_self_add
      _ = ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := Finset.sum_union_inter
      _ ≤ _ := by gcongr

theorem cap_le_sum {s : ℝ} (hs : 0 ≤ s) {P : ℕ → Finset (ι → ℤ)}
    (hP : ∀ k y, y ∈ P (k + 1) → par y ∈ P k) (k : ℕ) (z : ι → ℤ) :
    cap s P k z ≤ ∑ z' ∈ (P (k + 1)).filter (fun z' => par z' = z), cap s P (k + 1) z' := by
  set A := (P (k + 1)).filter (fun z' => par z' = z)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (A.card + 1)
  have hA1 : ((A.card : ℝ≥0∞) + 1) ≠ 0 := by simp
  have hA2 : ((A.card : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  have hδ : 0 < δ := ENNReal.div_pos (by simpa using hε.ne') hA2
  have hex : ∀ z', ∃ C, IsCut P (k + 1) z' C ∧
      ∑ a ∈ C, wt s a.1 < cap s P (k + 1) z' + δ := fun z' =>
    exists_cut_lt (ENNReal.lt_add_right (cap_ne_top hs P _ _) hδ.ne')
  choose C hCcut hCsum using hex
  choose Kf hKf using fun z' => (hCcut z').cover
  have hcut : IsCut P k z (A.biUnion C) := by
    refine ⟨?_, ⟨max (k + 1) (A.sup Kf), ?_⟩⟩
    · intro a ha
      obtain ⟨z', hz', haC⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨h1, h2⟩ := (hCcut z').below a haC
      have hz'2 : par z' = z := (Finset.mem_filter.1 hz').2
      refine ⟨by omega, ?_⟩
      rw [show a.1 - k = (a.1 - (k + 1)) + 1 by omega, Function.iterate_succ_apply', h2, hz'2]
    · intro K' hK' y hy hyz
      have hk1 : k + 1 ≤ K' := le_trans (le_max_left _ _) hK'
      set z' := par^[K' - (k + 1)] y with hz'def
      have hz'P : z' ∈ P (k + 1) := mem_of_iterate' hP hk1 y hy
      have hz'z : par z' = z := by
        rw [hz'def, ← Function.iterate_succ_apply' par, ← hyz]
        congr 1
        omega
      have hz'A : z' ∈ A := Finset.mem_filter.2 ⟨hz'P, hz'z⟩
      have hKz : Kf z' ≤ K' :=
        le_trans (Finset.le_sup hz'A) (le_trans (le_max_right _ _) hK')
      obtain ⟨a, haC, ha1, ha2⟩ := hKf z' K' hKz y hy hz'def.symm
      exact ⟨a, Finset.mem_biUnion.2 ⟨z', hz'A, haC⟩, ha1, ha2⟩
  calc cap s P k z ≤ ∑ a ∈ A.biUnion C, wt s a.1 := iInf₂_le _ hcut
    _ ≤ ∑ z' ∈ A, ∑ a ∈ C z', wt s a.1 := sum_biUnion_le' _ _ _
    _ ≤ ∑ z' ∈ A, (cap s P (k + 1) z' + δ) := Finset.sum_le_sum fun z' _ => (hCsum z').le
    _ = ∑ z' ∈ A, cap s P (k + 1) z' + A.card * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z' ∈ A, cap s P (k + 1) z' + ε := by
        gcongr
        calc (A.card : ℝ≥0∞) * δ ≤ ((A.card : ℝ≥0∞) + 1) * δ := by gcongr; exact le_self_add
          _ = ε := ENNReal.mul_div_cancel hA1 hA2

/-! ### The greedy flow -/

theorem greedy {α : Type*} (A : Finset α) (c : α → ℝ≥0∞) (b : ℝ≥0∞)
    (hb : b ≤ ∑ i ∈ A, c i) :
    ∃ f : α → ℝ≥0∞, (∀ i, f i ≤ c i) ∧ ∑ i ∈ A, f i = b ∧
      ∀ i ∈ A, ∀ j ∈ A, 0 < f i → f i < c i → 0 < f j → f j < c j → i = j := by
  induction A using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨fun _ => 0, fun _ => zero_le, ?_, by simp⟩
    simp only [Finset.sum_empty] at hb ⊢
    exact (nonpos_iff_eq_zero.1 hb).symm
  | insert a A ha ih =>
    rw [Finset.sum_insert ha] at hb
    by_cases hcase : b ≤ ∑ i ∈ A, c i
    · obtain ⟨f, hf1, hf2, hf3⟩ := ih b hcase
      refine ⟨Function.update f a 0, fun i => ?_, ?_, ?_⟩
      · by_cases hi : i = a
        · subst hi; simp
        · simpa [Function.update_of_ne hi] using hf1 i
      · rw [Finset.sum_insert ha, Function.update_self, zero_add]
        rw [← hf2]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
      · intro i hi j hj hi1 hi2 hj1 hj2
        have hia : i ≠ a := by rintro rfl; simp at hi1
        have hja : j ≠ a := by rintro rfl; simp at hj1
        rw [Function.update_of_ne hia] at hi1 hi2
        rw [Function.update_of_ne hja] at hj1 hj2
        exact hf3 i ((Finset.mem_insert.1 hi).resolve_left hia) j
          ((Finset.mem_insert.1 hj).resolve_left hja) hi1 hi2 hj1 hj2
    · replace hcase := not_le.1 hcase
      refine ⟨fun i => if i = a then b - ∑ i ∈ A, c i else c i, fun i => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with hi
        · subst hi
          rw [tsub_le_iff_left]
          rwa [add_comm]
        · exact le_rfl
      · rw [Finset.sum_insert ha, ite_eq_left rfl]
        rw [Finset.sum_congr rfl (g := c) fun i hi => ite_eq_right (by rintro rfl; exact ha hi)]
        exact tsub_add_cancel_of_le hcase.le
      · intro i hi j hj hi1 hi2 hj1 hj2
        have hia : i = a := by
          by_contra hia
          simp [hia] at hi2
        have hja : j = a := by
          by_contra hja
          simp [hja] at hj2
        rw [hia, hja]

section Flow

variable (s : ℝ) (T : ℕ → Finset (ι → ℤ))

/-- The children of a node in `T`. -/
def children (k : ℕ) (z : ι → ℤ) : Finset (ι → ℤ) := (T (k + 1)).filter (fun z' => par z' = z)

/-- The greedy split of a budget among the children. -/
def split (k : ℕ) (z : ι → ℤ) (b : ℝ≥0∞) : (ι → ℤ) → ℝ≥0∞ :=
  if h : b ≤ ∑ z' ∈ children T k z, cap s T (k + 1) z' then
    Classical.choose (greedy _ _ _ h)
  else fun _ => 0

theorem split_spec {k : ℕ} {z : ι → ℤ} {b : ℝ≥0∞}
    (h : b ≤ ∑ z' ∈ children T k z, cap s T (k + 1) z') :
    (∀ i, split s T k z b i ≤ cap s T (k + 1) i) ∧
      ∑ i ∈ children T k z, split s T k z b i = b ∧
      ∀ i ∈ children T k z, ∀ j ∈ children T k z, 0 < split s T k z b i →
        split s T k z b i < cap s T (k + 1) i → 0 < split s T k z b j →
        split s T k z b j < cap s T (k + 1) j → i = j := by
  unfold split
  rw [dite_eq_left h]
  exact Classical.choose_spec (greedy _ _ _ h)

/-- The greedy flow on the tree `T`. -/
def theta : ℕ → (ι → ℤ) → ℝ≥0∞
  | 0, z => if z ∈ T 0 then cap s T 0 z else 0
  | k + 1, z' => if z' ∈ T (k + 1) then split s T k (par z') (theta k (par z')) z' else 0

variable {s T}

theorem theta_eq_zero {k : ℕ} {z : ι → ℤ} (hz : z ∉ T k) : theta s T k z = 0 := by
  cases k with
  | zero => simp [theta, hz]
  | succ k => simp [theta, hz]

variable (hs : 0 ≤ s) (hT : ∀ k y, y ∈ T (k + 1) → par y ∈ T k)
include hs hT

theorem theta_le_cap : ∀ k z, theta s T k z ≤ cap s T k z
  | 0, z => by
    unfold theta
    split_ifs
    · exact le_rfl
    · exact zero_le
  | k + 1, z' => by
    unfold theta
    split_ifs with hz'
    · have h : theta s T k (par z') ≤ ∑ z'' ∈ children T k (par z'), cap s T (k + 1) z'' :=
        (theta_le_cap k (par z')).trans (cap_le_sum hs hT k (par z'))
      exact (split_spec s T h).1 z'
    · exact zero_le

theorem theta_feasible (k : ℕ) (z : ι → ℤ) :
    theta s T k z ≤ ∑ z' ∈ children T k z, cap s T (k + 1) z' :=
  (theta_le_cap hs hT k z).trans (cap_le_sum hs hT k z)

omit hs hT in
theorem theta_succ_of_mem {k : ℕ} {z z' : ι → ℤ} (hz' : z' ∈ children T k z) :
    theta s T (k + 1) z' = split s T k z (theta s T k z) z' := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz'
  simp only [theta, ite_eq_left h1, h2]

omit hs in
theorem children_eq_empty {k : ℕ} {z : ι → ℤ} (hz : z ∉ T k) : children T k z = ∅ := by
  ext z'
  simp only [children, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  exact hz (h2 ▸ hT k z' h1)

theorem theta_sum_children (k : ℕ) (z : ι → ℤ) :
    ∑ z' ∈ children T k z, theta s T (k + 1) z' = theta s T k z := by
  by_cases hz : z ∈ T k
  · rw [Finset.sum_congr rfl fun z' hz' => theta_succ_of_mem hz']
    exact (split_spec s T (theta_feasible hs hT k z)).2.1
  · rw [children_eq_empty hT hz, theta_eq_zero hz, Finset.sum_empty]

theorem theta_partial (k : ℕ) (z : ι → ℤ) :
    ∀ i ∈ children T k z, ∀ j ∈ children T k z, 0 < theta s T (k + 1) i →
      theta s T (k + 1) i < cap s T (k + 1) i → 0 < theta s T (k + 1) j →
      theta s T (k + 1) j < cap s T (k + 1) j → i = j := by
  intro i hi j hj
  rw [theta_succ_of_mem hi, theta_succ_of_mem hj]
  exact (split_spec s T (theta_feasible hs hT k z)).2.2 i hi j hj

theorem theta_le_wt (k : ℕ) (z : ι → ℤ) : theta s T k z ≤ wt s k :=
  (theta_le_cap hs hT k z).trans (cap_le_wt s T k z)

theorem theta_ne_top (k : ℕ) (z : ι → ℤ) : theta s T k z ≠ ⊤ :=
  ne_top_of_le_ne_top (wt_ne_top hs k) (theta_le_wt hs hT k z)

theorem theta_iter (d j : ℕ) (c : ι → ℤ) :
    theta s T j c = ∑ y ∈ (T (j + d)).filter (fun y => par^[d] y = c), theta s T (j + d) y := by
  induction d generalizing c with
  | zero =>
    simp only [add_zero, Function.iterate_zero, id_eq]
    rw [Finset.sum_filter, Finset.sum_ite_eq']
    split_ifs with hc
    · rfl
    · exact theta_eq_zero hc
  | succ d ih =>
    rw [ih c]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := par)
      (t := (T (j + d)).filter (fun y => par^[d] y = c))]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [← theta_sum_children hs hT (j + d) u, Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [children, Finset.mem_filter]
      have hu' := (Finset.mem_filter.1 hu).2
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨h1, ?_, h3⟩
        rw [Function.iterate_succ_apply, h3, hu']
    · intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      rw [Function.iterate_succ_apply] at h2
      exact Finset.mem_filter.2 ⟨hT _ _ h1, h2⟩

theorem theta_iter' {j K : ℕ} (h : j ≤ K) (c : ι → ℤ) :
    theta s T j c = ∑ y ∈ (T K).filter (fun y => par^[K - j] y = c), theta s T K y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using theta_iter hs hT d j c

theorem theta_total (K : ℕ) :
    ∑ y ∈ T K, theta s T K y = ∑ c ∈ T 0, theta s T 0 c := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := par^[K]) (t := T 0)]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [theta_iter hs hT K 0 c, zero_add]
  · intro y hy
    exact mem_of_iterate hT K 0 y (by simpa using hy)

omit hs hT in
/-- The support of the flow. -/
def supp (s : ℝ) (T : ℕ → Finset (ι → ℤ)) (k : ℕ) : Finset (ι → ℤ) :=
  (T k).filter (fun z => theta s T k z ≠ 0)

omit hs hT in
theorem supp_subset (k : ℕ) : supp s T k ⊆ T k := Finset.filter_subset _ _

theorem supp_par (k : ℕ) (y : ι → ℤ) (hy : y ∈ supp s T (k + 1)) : par y ∈ supp s T k := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  refine Finset.mem_filter.2 ⟨hT k y h1, ?_⟩
  rw [← theta_sum_children hs hT k (par y)]
  refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 h2) ?_)
  exact Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_filter.2 ⟨h1, rfl⟩ : y ∈ children T k (par y))

omit hs hT in
theorem sum_supp (K : ℕ) : ∑ y ∈ supp s T K, theta s T K y = ∑ y ∈ T K, theta s T K y := by
  unfold supp
  exact Finset.sum_filter_ne_zero _

theorem cap_supp_le_add (d : ℕ) :
    ∀ k z, z ∈ supp s T k → cap s (supp s T) k z ≤ theta s T k z + wt s (k + d) := by
  induction d with
  | zero =>
    intro k z _
    simpa using (cap_le_wt s _ k z).trans (le_add_self (a := wt s k) (b := theta s T k z))
  | succ d ih =>
    intro k z _
    set B := (supp s T (k + 1)).filter (fun z' => par z' = z)
    have hBsub : B ⊆ children T k z := by
      intro z' hz'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz'
      exact Finset.mem_filter.2 ⟨supp_subset _ h1, h2⟩
    let part : (ι → ℤ) → Prop := fun z' =>
      0 < theta s T (k + 1) z' ∧ theta s T (k + 1) z' < cap s T (k + 1) z'
    have hterm : ∀ z' ∈ B, cap s (supp s T) (k + 1) z' ≤
        theta s T (k + 1) z' + if part z' then wt s (k + (d + 1)) else 0 := by
      intro z' hz'
      have hz'S : z' ∈ supp s T (k + 1) := (Finset.mem_filter.1 hz').1
      by_cases hp : part z'
      · rw [ite_eq_left hp, show k + (d + 1) = (k + 1) + d by omega]
        exact ih (k + 1) z' hz'S
      · rw [ite_eq_right hp, add_zero]
        have hne : theta s T (k + 1) z' ≠ 0 := (Finset.mem_filter.1 hz'S).2
        have heq : theta s T (k + 1) z' = cap s T (k + 1) z' := by
          refine le_antisymm (theta_le_cap hs hT _ _) ?_
          by_contra hlt
          exact hp ⟨pos_iff_ne_zero.2 hne, lt_of_not_ge hlt⟩
        rw [heq]
        exact cap_mono s supp_subset _ _
    have hcard : (B.filter part).card ≤ 1 := by
      refine Finset.card_le_one.2 fun i hi j hj => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      exact theta_partial hs hT k z i (hBsub hi1) j (hBsub hj1) hi2.1 hi2.2 hj2.1 hj2.2
    calc cap s (supp s T) k z ≤ ∑ z' ∈ B, cap s (supp s T) (k + 1) z' :=
          cap_le_sum hs (supp_par hs hT) k z
      _ ≤ ∑ z' ∈ B, (theta s T (k + 1) z' + if part z' then wt s (k + (d + 1)) else 0) :=
          Finset.sum_le_sum hterm
      _ = ∑ z' ∈ B, theta s T (k + 1) z' +
            (B.filter part).card * wt s (k + (d + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z' ∈ children T k z, theta s T (k + 1) z' + 1 * wt s (k + (d + 1)) := by
          refine add_le_add (Finset.sum_le_sum_of_subset hBsub) ?_
          gcongr
          exact_mod_cast hcard
      _ = theta s T k z + wt s (k + (d + 1)) := by
          rw [theta_sum_children hs hT, one_mul]

theorem cap_supp_le (hs' : 0 < s) (k : ℕ) (z : ι → ℤ) (hz : z ∈ supp s T k) :
    cap s (supp s T) k z ≤ theta s T k z := by
  have ht : Tendsto (fun d => theta s T k z + wt s (d + k)) atTop (𝓝 (theta s T k z + 0)) :=
    tendsto_const_nhds.add ((tendsto_add_atTop_iff_nat k).2 (tendsto_wt hs'))
  rw [add_zero] at ht
  exact ge_of_tendsto' ht fun d => by
    simpa [add_comm] using cap_supp_le_add hs hT d k z hz

end Flow

/-! ### The dyadic tree of a compact set -/

section Geometry

variable [Fintype ι] {E : Set (ι → ℝ)}

theorem finite_node_image (hE : IsCompact E) (k : ℕ) : (node k '' E).Finite := by
  obtain ⟨r, hr⟩ := hE.isBounded.subset_closedBall 0
  refine (Set.finite_Icc (fun _ : ι => ⌊-((2 : ℝ) ^ k * r)⌋) (fun _ => ⌊(2 : ℝ) ^ k * r⌋)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxr := hr hx
  rw [mem_closedBall, dist_zero_right] at hxr
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hi : ∀ i, |x i| ≤ r := fun i => by
    have := (norm_le_pi_norm x i).trans hxr
    rwa [Real.norm_eq_abs] at this
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.1 (hi i)).1
    exact Int.floor_mono (by nlinarith)
  · have := (abs_le.1 (hi i)).2
    exact Int.floor_mono (by nlinarith)

/-- The level-`k` nodes of the dyadic tree of `E`. -/
def Tset (hE : IsCompact E) (k : ℕ) : Finset (ι → ℤ) := (finite_node_image hE k).toFinset

theorem mem_Tset {hE : IsCompact E} {k : ℕ} {y : ι → ℤ} :
    y ∈ Tset hE k ↔ ∃ x ∈ E, node k x = y := by
  simp [Tset]

theorem node_mem_Tset (hE : IsCompact E) {x : ι → ℝ} (hx : x ∈ E) (k : ℕ) :
    node k x ∈ Tset hE k :=
  mem_Tset.2 ⟨x, hx, rfl⟩

theorem Tset_par (hE : IsCompact E) : ∀ k y, y ∈ Tset hE (k + 1) → par y ∈ Tset hE k := by
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := mem_Tset.1 hy
  rw [par_node]
  exact node_mem_Tset hE hx k

/-- The compact subset carried by the support of the greedy flow. -/
def Fset (hE : IsCompact E) (s : ℝ) : Set (ι → ℝ) :=
  ⋂ k, (E ∩ ⋃ y ∈ supp s (Tset hE) k, ccube k y)

/-- The total mass of the greedy flow. -/
def mass (hE : IsCompact E) (s : ℝ) : ℝ≥0∞ := ∑ c ∈ Tset hE 0, theta s (Tset hE) 0 c

theorem Fset_subset (hE : IsCompact E) (s : ℝ) : Fset hE s ⊆ E := fun _ hx =>
  (mem_iInter.1 hx 0).1

theorem isCompact_Fset (hE : IsCompact E) (s : ℝ) : IsCompact (Fset hE s) := by
  refine hE.of_isClosed_subset ?_ (Fset_subset hE s)
  refine isClosed_iInter fun k => hE.isClosed.inter ?_
  exact isClosed_biUnion_finset fun y _ => isClosed_ccube k y

theorem supp_cubes_anti (hE : IsCompact E) {s : ℝ} (hs : 0 ≤ s) {K₀ K : ℕ} (h : K₀ ≤ K) :
    (⋃ y ∈ supp s (Tset hE) K, ccube K y) ⊆ ⋃ y ∈ supp s (Tset hE) K₀, ccube K₀ y := by
  intro x hx
  simp only [mem_iUnion] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨par^[K - K₀] y, mem_of_iterate' (supp_par hs (Tset_par hE)) h y hy,
    ccube_iterate_subset' h y hxy⟩

theorem mass_eq (hE : IsCompact E) {s : ℝ} (hs : 0 ≤ s) (K : ℕ) :
    mass hE s = ∑ y ∈ supp s (Tset hE) K, theta s (Tset hE) K y := by
  rw [sum_supp, theta_total hs (Tset_par hE)]
  rfl

theorem mass_ne_top (hE : IsCompact E) {s : ℝ} (hs : 0 ≤ s) : mass hE s ≠ ⊤ := by
  unfold mass
  exact ENNReal.sum_ne_top.2 fun c _ => theta_ne_top hs (Tset_par hE) 0 c

/-! ### Upper bound -/

theorem hausdorffMeasure_Fset_le (hE : IsCompact E) {s : ℝ} (hs : 0 < s) :
    μH[s] (Fset hE s) ≤ 2 * mass hE s := by
  set T := Tset hE
  set S := supp s T
  have hT := Tset_par hE
  have hex : ∀ k z, ∃ C, ∃ K, z ∈ S k → IsCut S k z C ∧
      ∑ a ∈ C, wt s a.1 < theta s T k z + theta s T k z ∧
      ∀ K' ≥ K, ∀ y ∈ S K', par^[K' - k] y = z →
        ∃ a ∈ C, a.1 ≤ K' ∧ par^[K' - a.1] y = a.2 := by
    intro k z
    by_cases hz : z ∈ S k
    · have hne : theta s T k z ≠ 0 := (Finset.mem_filter.1 hz).2
      have hlt : cap s S k z < theta s T k z + theta s T k z :=
        lt_of_le_of_lt (cap_supp_le hs.le hT hs k z hz)
          (ENNReal.lt_add_right (theta_ne_top hs.le hT k z) hne)
      obtain ⟨C, hC, hCs⟩ := exists_cut_lt hlt
      obtain ⟨K, hK⟩ := hC.cover
      exact ⟨C, K, fun _ => ⟨hC, hCs, hK⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hz⟩
  choose C Kf hC using hex
  set 𝒟 : ℕ → Finset (ℕ × (ι → ℤ)) := fun k => (S k).biUnion (C k)
  have hmem : ∀ k a, a ∈ 𝒟 k → ∃ z ∈ S k, a ∈ C k z := fun k a ha => Finset.mem_biUnion.1 ha
  have hlev : ∀ k a, a ∈ 𝒟 k → k ≤ a.1 := by
    intro k a ha
    obtain ⟨z, hz, haC⟩ := hmem k a ha
    exact ((hC k z hz).1.below a haC).1
  have hsum : ∀ k, ∑ a ∈ 𝒟 k, wt s a.1 ≤ 2 * mass hE s := by
    intro k
    calc ∑ a ∈ 𝒟 k, wt s a.1 ≤ ∑ z ∈ S k, ∑ a ∈ C k z, wt s a.1 := sum_biUnion_le' _ _ _
      _ ≤ ∑ z ∈ S k, (theta s T k z + theta s T k z) :=
          Finset.sum_le_sum fun z hz => ((hC k z hz).2.1).le
      _ = 2 * mass hE s := by
          rw [Finset.sum_add_distrib, ← two_mul, mass_eq hE hs.le k]
  refine (Measure.hausdorffMeasure_le_liminf_sum (ι := fun k => ↥(𝒟 k)) s (Fset hE s)
    (fun k => ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) tendsto_side
    (fun k a => ccube a.1.1 a.1.2) ?_ ?_).trans ?_
  · refine Eventually.of_forall fun k a => (ediam_ccube_le _ _).trans ?_
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hlev k a.1 a.2))
  · refine Eventually.of_forall fun k x hx => ?_
    set K := max k ((S k).sup (Kf k))
    have hxK := (mem_iInter.1 hx K).2
    simp only [mem_iUnion] at hxK
    obtain ⟨y, hy, hxy⟩ := hxK
    have hkK : k ≤ K := le_max_left _ _
    set z := par^[K - k] y
    have hz : z ∈ S k := mem_of_iterate' (supp_par hs.le hT) hkK y hy
    have hKz : Kf k z ≤ K := le_trans (Finset.le_sup hz) (le_max_right _ _)
    obtain ⟨a, haC, ha1, ha2⟩ := (hC k z hz).2.2 K hKz y hy rfl
    refine mem_iUnion.2 ⟨⟨a, Finset.mem_biUnion.2 ⟨z, hz, haC⟩⟩, ?_⟩
    have := ccube_iterate_subset' ha1 y hxy
    rwa [ha2] at this
  · refine (liminf_le_liminf (Eventually.of_forall fun k => ?_)).trans (liminf_const _).le
    calc ∑ a : ↥(𝒟 k), ediam (ccube a.1.1 a.1.2) ^ s ≤ ∑ a : ↥(𝒟 k), wt s a.1.1 :=
          Finset.sum_le_sum fun a _ => ediam_ccube_rpow_le hs.le _ _
      _ = ∑ a ∈ 𝒟 k, wt s a.1 := Finset.sum_coe_sort (𝒟 k) (fun a => wt s a.1)
      _ ≤ 2 * mass hE s := hsum k

/-! ### Positivity of the mass -/

theorem mass_ne_zero (hE : IsCompact E) {s : ℝ} (hs : 0 < s) (hpos : 0 < μH[s] E) :
    mass hE s ≠ 0 := by
  intro hm
  set T := Tset hE
  have hT := Tset_par hE
  have hcap : ∀ c ∈ T 0, cap s T 0 c = 0 := by
    intro c hc
    have := (Finset.sum_eq_zero_iff.1 hm) c hc
    rwa [show theta s T 0 c = cap s T 0 c by simp [theta, hc]] at this
  have hex : ∀ k c, ∃ C, ∃ K, c ∈ T 0 → IsCut T 0 c C ∧ ∑ a ∈ C, wt s a.1 < wt s k ∧
      ∀ K' ≥ K, ∀ y ∈ T K', par^[K' - 0] y = c →
        ∃ a ∈ C, a.1 ≤ K' ∧ par^[K' - a.1] y = a.2 := by
    intro k c
    by_cases hc : c ∈ T 0
    · have hlt : cap s T 0 c < wt s k := by rw [hcap c hc]; exact wt_pos s k
      obtain ⟨C, hC, hCs⟩ := exists_cut_lt hlt
      obtain ⟨K, hK⟩ := hC.cover
      exact ⟨C, K, fun _ => ⟨hC, hCs, hK⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hc⟩
  choose C Kf hC using hex
  set 𝒟 : ℕ → Finset (ℕ × (ι → ℤ)) := fun k => (T 0).biUnion (C k)
  have hlev : ∀ k a, a ∈ 𝒟 k → k ≤ a.1 := by
    intro k a ha
    obtain ⟨c, hc, haC⟩ := Finset.mem_biUnion.1 ha
    by_contra hlt
    have h1 : wt s a.1 ≤ ∑ b ∈ C k c, wt s b.1 :=
      Finset.single_le_sum (f := fun b : ℕ × (ι → ℤ) => wt s b.1) (fun _ _ => zero_le) haC
    have h2 := wt_anti hs.le (le_of_lt (not_le.1 hlt))
    exact absurd (lt_of_le_of_lt h2 (lt_of_le_of_lt h1 (hC k c hc).2.1)) (lt_irrefl _)
  have hsum : ∀ k, ∑ a ∈ 𝒟 k, wt s a.1 ≤ (T 0).card * wt s k := by
    intro k
    calc ∑ a ∈ 𝒟 k, wt s a.1 ≤ ∑ c ∈ T 0, ∑ a ∈ C k c, wt s a.1 := sum_biUnion_le' _ _ _
      _ ≤ ∑ c ∈ T 0, wt s k := Finset.sum_le_sum fun c hc => ((hC k c hc).2.1).le
      _ = (T 0).card * wt s k := by rw [Finset.sum_const, nsmul_eq_mul]
  have hle : μH[s] E ≤ 0 := by
    refine (Measure.hausdorffMeasure_le_liminf_sum (ι := fun k => ↥(𝒟 k)) s E
      (fun k => ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) tendsto_side
      (fun k a => ccube a.1.1 a.1.2) ?_ ?_).trans ?_
    · refine Eventually.of_forall fun k a => (ediam_ccube_le _ _).trans ?_
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (hlev k a.1 a.2))
    · refine Eventually.of_forall fun k x hx => ?_
      set K := (T 0).sup (Kf k)
      have hc : node 0 x ∈ T 0 := node_mem_Tset hE hx 0
      have hKc : Kf k (node 0 x) ≤ K := Finset.le_sup hc
      obtain ⟨a, haC, ha1, ha2⟩ := (hC k _ hc).2.2 K hKc (node K x) (node_mem_Tset hE hx K)
        (par_iterate_node' (Nat.zero_le K) x)
      refine mem_iUnion.2 ⟨⟨a, Finset.mem_biUnion.2 ⟨_, hc, haC⟩⟩, ?_⟩
      rw [par_iterate_node' ha1 x] at ha2
      show x ∈ ccube a.1 a.2
      rw [← ha2]
      exact mem_ccube_node _ x
    · have htend : Tendsto (fun k => ((T 0).card : ℝ≥0∞) * wt s k) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (tendsto_wt hs) (a := ((T 0).card : ℝ≥0∞))
          (Or.inr (ENNReal.natCast_ne_top _))
        rwa [mul_zero] at this
      rw [← htend.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
      calc ∑ a : ↥(𝒟 k), ediam (ccube a.1.1 a.1.2) ^ s ≤ ∑ a : ↥(𝒟 k), wt s a.1.1 :=
            Finset.sum_le_sum fun a _ => ediam_ccube_rpow_le hs.le _ _
        _ = ∑ a ∈ 𝒟 k, wt s a.1 := Finset.sum_coe_sort (𝒟 k) (fun a => wt s a.1)
        _ ≤ _ := hsum k
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl _)

/-! ### Lower bound -/

theorem card_nodes_le {V : Set (ι → ℝ)} {j : ℕ}
    (hV : ediam V ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j))
    (A : Finset (ι → ℤ)) (hA : ∀ z ∈ A, ∃ x ∈ V, node j x = z) :
    A.card ≤ 3 ^ Fintype.card ι := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  obtain ⟨x₀, hx₀, rfl⟩ := hA z₀ hz₀
  have hsub : A ⊆ Fintype.piFinset
      (fun l => Finset.Icc (node j x₀ l - 1) (node j x₀ l + 1)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hA z hz
    rw [Fintype.mem_piFinset]
    intro l
    have hd : dist x x₀ ≤ (1 / 2 : ℝ) ^ j := by
      rw [← edist_le_ofReal (by positivity)]
      exact edist_le_of_ediam_le hx hx₀ hV
    have hl : |x l - x₀ l| ≤ (1 / 2 : ℝ) ^ j := by
      have := (dist_le_pi_dist x x₀ l).trans hd
      rwa [Real.dist_eq] at this
    have hp : (0 : ℝ) ≤ 2 ^ j := by positivity
    have h2 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hu := mul_le_mul_of_nonneg_left (abs_le.1 hl).2 hp
    have hd' := mul_le_mul_of_nonneg_left (abs_le.1 hl).1 hp
    rw [mul_sub, h2] at hu
    rw [mul_sub, mul_neg, h2] at hd'
    have hu' : (2 : ℝ) ^ j * x l ≤ 2 ^ j * x₀ l + 1 := by linarith
    have hd'' : (2 : ℝ) ^ j * x₀ l ≤ 2 ^ j * x l + 1 := by linarith
    simp only [Finset.mem_Icc, node]
    constructor
    · have := Int.floor_mono hd''
      rw [Int.floor_add_one] at this
      omega
    · have := Int.floor_mono hu'
      rw [Int.floor_add_one] at this
      omega
  calc A.card ≤ (Fintype.piFinset
        (fun l => Finset.Icc (node j x₀ l - 1) (node j x₀ l + 1))).card :=
        Finset.card_le_card hsub
    _ = 3 ^ Fintype.card ι := by
      rw [Fintype.card_piFinset]
      rw [Finset.prod_congr rfl (fun l _ => (by rw [Int.card_Icc]; omega :
        (Finset.Icc (node j x₀ l - 1) (node j x₀ l + 1)).card = 3))]
      simp

theorem rpow_add_le_two_mul {s : ℝ} (hs : 0 ≤ s) (x y : ℝ≥0∞) :
    (x + y) ^ s ≤ 2 ^ s * (x ^ s + y ^ s) := by
  have h1 : x + y ≤ 2 * max x y := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (x + y) ^ s ≤ (2 * max x y) ^ s := ENNReal.rpow_le_rpow h1 hs
    _ = 2 ^ s * (max x y) ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs
    _ ≤ 2 ^ s * (x ^ s + y ^ s) := by
      gcongr
      rcases max_choice x y with h | h <;> rw [h]
      · exact le_self_add
      · exact le_add_self

theorem wt_le_of_near {s : ℝ} (hs : 0 ≤ s) {j : ℕ} {D : ℝ} (hD : (1 / 2 : ℝ) ^ (j + 1) < D) :
    wt s j ≤ 2 ^ s * ENNReal.ofReal D ^ s := by
  have h1 : (1 / 2 : ℝ) ^ j ≤ 2 * D := by rw [pow_succ] at hD; linarith
  calc wt s j ≤ ENNReal.ofReal (2 * D) ^ s :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hs
    _ = (2 * ENNReal.ofReal D) ^ s := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ = 2 ^ s * ENNReal.ofReal D ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs

theorem mass_le_of_open_cover (hE : IsCompact E) {s : ℝ} (hs : 0 < s) (I : Finset ℕ)
    (V : ℕ → Set (ι → ℝ)) (hVo : ∀ i, IsOpen (V i)) (D : ℕ → ℝ) (hD0 : ∀ i, 0 < D i)
    (hD1 : ∀ i, D i ≤ 1) (hVD : ∀ i, ediam (V i) ≤ ENNReal.ofReal (D i))
    (hF : Fset hE s ⊆ ⋃ i ∈ I, V i) :
    mass hE s ≤ 3 ^ Fintype.card ι * 2 ^ s * ∑ i ∈ I, ENNReal.ofReal (D i) ^ s := by
  set T := Tset hE
  set S := supp s T
  have hT := Tset_par hE
  have hj : ∀ i, ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) < D i ∧ D i ≤ (1 / 2) ^ j := fun i =>
    exists_nat_pow_near_of_lt_one (hD0 i) (hD1 i) (by norm_num) (by norm_num)
  choose j hj1 hj2 using hj
  set W := ⋃ i ∈ I, V i
  have hWo : IsOpen W := isOpen_biUnion fun i _ => hVo i
  set t : ℕ → Set (ι → ℝ) := fun K => (⋃ y ∈ S K, ccube K y) \ W
  have htc : ∀ K, IsClosed (t K) := fun K =>
    (isClosed_biUnion_finset fun y _ => isClosed_ccube K y).sdiff hWo
  have hanti : Antitone t := fun K₀ K h => sdiff_subset_sdiff_left (supp_cubes_anti hE hs.le h)
  have hdisj : Disjoint E (⋂ K, t K) := by
    rw [Set.disjoint_left]
    intro x hxE hx
    have hxF : x ∈ Fset hE s := mem_iInter.2 fun K => ⟨hxE, (mem_iInter.1 hx K).1⟩
    exact (mem_iInter.1 hx 0).2 (hF hxF)
  obtain ⟨K₀, hK₀⟩ := hE.elim_directed_family_closed t htc hdisj hanti.directed_ge
  set K := max K₀ (I.sup j)
  have hjK : ∀ i ∈ I, j i ≤ K := fun i hi => le_trans (Finset.le_sup hi) (le_max_right _ _)
  have hcov : ∀ x ∈ E, ∀ y ∈ S K, x ∈ ccube K y → ∃ i ∈ I, x ∈ V i := by
    intro x hxE y hy hxy
    have hx1 : x ∈ ⋃ y ∈ S K₀, ccube K₀ y :=
      supp_cubes_anti hE hs.le (le_max_left _ _) (mem_biUnion hy hxy)
    have hxW : x ∈ W := by
      by_contra hxW
      exact Set.disjoint_left.1 hK₀ hxE ⟨hx1, hxW⟩
    simpa [W] using hxW
  set Pc : ℕ → Finset (ι → ℤ) := fun i =>
    (T (j i)).filter (fun z => ∃ x ∈ E ∩ V i, node (j i) x = z)
  have hcard : ∀ i, (Pc i).card ≤ 3 ^ Fintype.card ι := fun i =>
    card_nodes_le ((hVD i).trans (ENNReal.ofReal_le_ofReal (hj2 i))) _ fun z hz => by
      obtain ⟨x, hx, hxz⟩ := (Finset.mem_filter.1 hz).2
      exact ⟨x, hx.2, hxz⟩
  calc mass hE s = ∑ y ∈ S K, theta s T K y := mass_eq hE hs.le K
    _ ≤ ∑ y ∈ S K, ∑ i ∈ I, ∑ z ∈ Pc i,
          (if par^[K - j i] y = z then theta s T K y else 0) := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨x, hxE, rfl⟩ := mem_Tset.1 (supp_subset K hy)
        obtain ⟨i, hi, hxV⟩ := hcov x hxE _ hy (mem_ccube_node K x)
        have hz : node (j i) x ∈ Pc i :=
          Finset.mem_filter.2 ⟨node_mem_Tset hE hxE _, x, ⟨hxE, hxV⟩, rfl⟩
        have e : par^[K - j i] (node K x) = node (j i) x := par_iterate_node' (hjK i hi) x
        calc theta s T K (node K x)
            = if par^[K - j i] (node K x) = node (j i) x then theta s T K (node K x) else 0 := by
              rw [ite_eq_left e]
          _ ≤ ∑ z ∈ Pc i, (if par^[K - j i] (node K x) = z then theta s T K (node K x) else 0) :=
              Finset.single_le_sum (f := fun z =>
                if par^[K - j i] (node K x) = z then theta s T K (node K x) else 0)
                (fun _ _ => zero_le) hz
          _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ z ∈ Pc i,
                (if par^[K - j i] (node K x) = z then theta s T K (node K x) else 0))
                (fun _ _ => zero_le) hi
    _ = ∑ i ∈ I, ∑ z ∈ Pc i, ∑ y ∈ S K,
          (if par^[K - j i] y = z then theta s T K y else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ I, ∑ z ∈ Pc i, wt s (j i) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun z _ => ?_
        calc ∑ y ∈ S K, (if par^[K - j i] y = z then theta s T K y else 0)
            ≤ ∑ y ∈ T K, (if par^[K - j i] y = z then theta s T K y else 0) :=
              Finset.sum_le_sum_of_subset (supp_subset K)
          _ = theta s T (j i) z := by
              rw [theta_iter' hs.le hT (hjK i hi) z, Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => ?_
              split_ifs <;> rfl
          _ ≤ wt s (j i) := theta_le_wt hs.le hT _ _
    _ = ∑ i ∈ I, ((Pc i).card : ℝ≥0∞) * wt s (j i) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, (3 : ℝ≥0∞) ^ Fintype.card ι * (2 ^ s * ENNReal.ofReal (D i) ^ s) := by
        refine Finset.sum_le_sum fun i _ => ?_
        gcongr
        · exact_mod_cast hcard i
        · exact wt_le_of_near hs.le (hj1 i)
    _ = 3 ^ Fintype.card ι * 2 ^ s * ∑ i ∈ I, ENNReal.ofReal (D i) ^ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- The constant in the lower bound. -/
def lowerConst (ι : Type*) [Fintype ι] (s : ℝ) : ℝ≥0∞ :=
  3 ^ Fintype.card ι * (2 ^ s * 2 ^ s)

theorem lowerConst_ne_top (ι : Type*) [Fintype ι] {s : ℝ} (hs : 0 ≤ s) : lowerConst ι s ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs (by norm_num))
      (ENNReal.rpow_ne_top_of_nonneg hs (by norm_num)))

theorem mass_div_le_hausdorff (hE : IsCompact E) {s : ℝ} (hs : 0 < s) :
    mass hE s / lowerConst ι s ≤ μH[s] (Fset hE s) := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.2 (by norm_num))
    (le_iInf fun t => le_iInf fun htF => le_iInf fun htd => ?_)
  set a : ℕ → ℝ≥0∞ := fun n => ⨆ _ : (t n).Nonempty, ediam (t n) ^ s with ha
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ε', hε'0, hε'⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  set ρr : ℕ → ℝ := fun n => min (1 / 4) ((ε' n : ℝ) ^ s⁻¹ / 2)
  have hρ0 : ∀ n, 0 < ρr n := fun n =>
    lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.2 (hε'0 n)) _)
      (by norm_num))
  have hρs : ∀ n, ENNReal.ofReal (2 * ρr n) ^ s ≤ ε' n := by
    intro n
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [hρ0 n]) hs.le, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 * ρr n ≤ (ε' n : ℝ) ^ s⁻¹ := by
      have := min_le_right (1 / 4 : ℝ) ((ε' n : ℝ) ^ s⁻¹ / 2)
      linarith
    calc (2 * ρr n) ^ s ≤ ((ε' n : ℝ) ^ s⁻¹) ^ s :=
          Real.rpow_le_rpow (by linarith [hρ0 n]) h1 hs.le
      _ = ε' n := Real.rpow_inv_rpow (NNReal.coe_nonneg _) hs.ne'
  set ρ : ℕ → ℝ≥0 := fun n => (ρr n).toNNReal
  have hρρ : ∀ n, ((ρ n : ℝ≥0) : ℝ) = ρr n := fun n => Real.coe_toNNReal _ (hρ0 n).le
  have h2ρ : ∀ n, 2 * ((ρ n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * ρr n) := by
    intro n
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
    rfl
  set V : ℕ → Set (ι → ℝ) := fun n => thickening (ρ n) (t n)
  have hdt : ∀ n, ediam (t n) ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htd n)
  set D : ℕ → ℝ := fun n => (ediam (t n)).toReal + 2 * ρr n
  have hDeq : ∀ n, ENNReal.ofReal (D n) = ediam (t n) + ENNReal.ofReal (2 * ρr n) := by
    intro n
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith [hρ0 n]),
      ENNReal.ofReal_toReal (hdt n)]
  have hD0 : ∀ n, 0 < D n := fun n => by
    have := hρ0 n
    have := (ediam (t n)).toReal_nonneg
    simp only [D]
    linarith
  have hD1 : ∀ n, D n ≤ 1 := by
    intro n
    have h1 : (ediam (t n)).toReal ≤ 1 / 2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (htd n)
    have h2 := min_le_left (1 / 4 : ℝ) ((ε' n : ℝ) ^ s⁻¹ / 2)
    simp only [D, ρr] at h1 h2 ⊢
    linarith
  have hVD : ∀ n, ediam (V n) ≤ ENNReal.ofReal (D n) := fun n => by
    rw [hDeq, ← h2ρ]
    exact ediam_thickening_le _
  have hVo : ∀ n, IsOpen (V n) := fun n => isOpen_thickening
  have htV : ∀ n, t n ⊆ V n := fun n =>
    self_subset_thickening (by rw [hρρ]; exact hρ0 n) _
  obtain ⟨I, hI⟩ :=
    (isCompact_Fset hE s).elim_finite_subcover V hVo (htF.trans (iUnion_mono htV))
  have hm := mass_le_of_open_cover hE hs I V hVo D hD0 hD1 hVD hI
  refine ENNReal.div_le_of_le_mul ?_
  have hai : ∀ i, ediam (t i) ^ s ≤ a i := by
    intro i
    rcases (t i).eq_empty_or_nonempty with h | h
    · rw [h, ediam_empty, ENNReal.zero_rpow_of_pos hs]
      exact zero_le
    · exact le_iSup (fun _ : (t i).Nonempty => ediam (t i) ^ s) h
  calc mass hE s ≤ 3 ^ Fintype.card ι * 2 ^ s * ∑ i ∈ I, ENNReal.ofReal (D i) ^ s := hm
    _ ≤ 3 ^ Fintype.card ι * 2 ^ s * ∑ i ∈ I, 2 ^ s * (a i + ε' i) := by
        gcongr with i hi
        rw [hDeq]
        refine (rpow_add_le_two_mul hs.le _ _).trans ?_
        gcongr
        · exact hai i
        · exact hρs i
    _ = lowerConst ι s * ∑ i ∈ I, (a i + ε' i) := by
        rw [lowerConst, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ lowerConst ι s * (∑' n, a n + ε) := by
        gcongr
        rw [Finset.sum_add_distrib]
        exact add_le_add (ENNReal.sum_le_tsum _) ((ENNReal.sum_le_tsum _).trans hε'.le)
    _ = (∑' n, a n + ε) * lowerConst ι s := mul_comm _ _

/-- The main theorem in `ι → ℝ` with the sup metric, for `s > 0`. -/
theorem exists_compact_pos_finite_pi (hE : IsCompact E) {s : ℝ} (hs : 0 < s)
    (hpos : 0 < μH[s] E) :
    ∃ F ⊆ E, IsCompact F ∧ 0 < μH[s] F ∧ μH[s] F < ⊤ := by
  refine ⟨Fset hE s, Fset_subset hE s, isCompact_Fset hE s, ?_, ?_⟩
  · exact lt_of_lt_of_le (ENNReal.div_pos (mass_ne_zero hE hs hpos)
      (lowerConst_ne_top ι hs.le)) (mass_div_le_hausdorff hE hs)
  · exact lt_of_le_of_lt (hausdorffMeasure_Fset_le hE hs)
      (ENNReal.mul_ne_top (by norm_num) (mass_ne_top hE hs.le)).lt_top

end Geometry

/-! ### Euclidean space and the full range of `s` -/

theorem hausdorffMeasure_pos_of_image {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] {K : ℝ≥0}
    {f : X → Y} (hf : LipschitzWith K f) {s : ℝ} (hs : 0 ≤ s) {A : Set X}
    (h : 0 < μH[s] (f '' A)) : 0 < μH[s] A := by
  have := hf.hausdorffMeasure_image_le hs A
  rw [pos_iff_ne_zero] at h ⊢
  intro h0
  rw [h0, mul_zero] at this
  exact h (le_antisymm this zero_le)

theorem hausdorffMeasure_image_lt_top {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] {K : ℝ≥0}
    {f : X → Y} (hf : LipschitzWith K f) {s : ℝ} (hs : 0 ≤ s) {A : Set X}
    (h : μH[s] A < ⊤) : μH[s] (f '' A) < ⊤ :=
  lt_of_le_of_lt (hf.hausdorffMeasure_image_le hs A)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs ENNReal.coe_ne_top) h)

/-- For `s < 0`, Mathlib's `s`-dimensional Hausdorff measure of a point is `∞`. -/
theorem hausdorffMeasure_singleton_eq_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} (hs : s < 0) (x : X) : μH[s] ({x} : Set X) = ⊤ :=
  (Measure.hausdorffMeasure_zero_or_top hs {x}).resolve_left
    (by rw [Measure.hausdorffMeasure_zero_singleton]; exact one_ne_zero)

end

/-- **Stull, Theorem 8 (1)** (Besicovitch–Davies), for `0 ≤ s`: a compact set
`E ⊆ ℝⁿ` with `𝓗^s(E) > 0` contains a compact set `F` with `0 < 𝓗^s(F) < ∞`.
For `s < 0` the statement is false, see `stull_theorem8_compact_not_of_neg`. -/
theorem stull_theorem8_compact (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE : IsCompact E) (hpos : 0 < MeasureTheory.Measure.hausdorffMeasure s E) :
    ∃ F ⊆ E, IsCompact F ∧ 0 < MeasureTheory.Measure.hausdorffMeasure s F ∧
      MeasureTheory.Measure.hausdorffMeasure s F < ⊤ := by
  rcases hs.eq_or_lt with h0 | hs'
  · subst h0
    obtain ⟨x, hx⟩ : E.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [h] at hpos
    refine ⟨{x}, singleton_subset_iff.2 hx, isCompact_singleton, ?_, ?_⟩
    · rw [Measure.hausdorffMeasure_zero_singleton]; exact one_pos
    · rw [Measure.hausdorffMeasure_zero_singleton]; exact ENNReal.one_lt_top
  · set e := EuclideanSpace.equiv (Fin n) ℝ
    obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K (e : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
      ⟨_, (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).lipschitzWith⟩
    obtain ⟨K', hK'⟩ : ∃ K', LipschitzWith K' (e.symm : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      ⟨_, (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).lipschitzWith⟩
    have hE' : IsCompact (e '' E) := hE.image e.continuous
    have hpos' : 0 < μH[s] (e '' E) := by
      refine hausdorffMeasure_pos_of_image hK' hs ?_
      rwa [e.symm_image_image]
    obtain ⟨F', hF'E, hF'c, hF'pos, hF'fin⟩ := StullTheorem8Compact.exists_compact_pos_finite_pi hE' hs' hpos'
    refine ⟨e.symm '' F', ?_, hF'c.image e.symm.continuous, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨z, hz, rfl⟩ := hF'E hx
      rwa [e.symm_apply_apply]
    · refine hausdorffMeasure_pos_of_image hK hs ?_
      rwa [e.image_symm_image]
    · exact hausdorffMeasure_image_lt_top hK' hs hF'fin

/-- For `s < 0` the conclusion of Theorem 8 (1) fails for every set `E`: every point has
infinite `s`-dimensional Hausdorff measure, so no set has positive finite measure. -/
theorem stull_theorem8_compact_not_of_neg (n : ℕ) {s : ℝ} (hs : s < 0)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    ¬ ∃ F ⊆ E, IsCompact F ∧ 0 < MeasureTheory.Measure.hausdorffMeasure s F ∧
      MeasureTheory.Measure.hausdorffMeasure s F < ⊤ := by
  rintro ⟨F, -, -, hpos, hfin⟩
  obtain ⟨x, hx⟩ : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  have := measure_mono (μ := μH[s]) (singleton_subset_iff.2 hx)
  rw [hausdorffMeasure_singleton_eq_top hs] at this
  exact absurd (lt_of_le_of_lt this hfin) (lt_irrefl _)

/-- The printed statement, quantified over all real `s`, is false (take `s = -1`, `E = {0}`). -/
theorem not_stull_theorem8_compact_all_real :
    ¬ ∀ (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))), IsCompact E →
      0 < MeasureTheory.Measure.hausdorffMeasure s E →
      ∃ F ⊆ E, IsCompact F ∧ 0 < MeasureTheory.Measure.hausdorffMeasure s F ∧
        MeasureTheory.Measure.hausdorffMeasure s F < ⊤ := by
  intro h
  refine stull_theorem8_compact_not_of_neg 0 (s := -1) (by norm_num) {0}
    (h 0 (-1) {0} isCompact_singleton ?_)
  rw [hausdorffMeasure_singleton_eq_top (by norm_num)]
  exact ENNReal.zero_lt_top

end StullTheorem8Compact
