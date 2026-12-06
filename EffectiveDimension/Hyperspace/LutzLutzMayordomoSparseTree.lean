/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Metric.CantorCoveringNumbers
import Mathlib.Tactic

/-!
# Sparse cut space for Lutz–Lutz–Mayordomo, journal Theorem 5.6

A rational threshold is introduced at each coordinate of a binary sequence.
There are at most `n + 1` distinct prefixes of length `n`. Each nonempty
cylinder nevertheless contains disjoint cylinders whose diameters are the
dyadic scales indexed by an arithmetic progression. The scheduling ensures
this for every rational interval separately.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric Set Filter
open scoped ENNReal Topology

noncomputable section

local instance : MetricSpace CantorSeq := PiNat.metricSpace

private def intervalPair (i : ℕ) : ℚ × ℚ :=
  let p := (Encodable.decode (α := ℚ × ℚ) i).getD (0, 1)
  if p.1 < p.2 then p else (0, 1)

private theorem intervalPair_lt (i : ℕ) :
    (intervalPair i).1 < (intervalPair i).2 := by
  unfold intervalPair
  dsimp only
  split <;> simp_all

private theorem intervalPair_surj {a b : ℚ} (hab : a < b) :
    ∃ i, intervalPair i = (a, b) := by
  refine ⟨Encodable.encode (a, b), ?_⟩
  simp [intervalPair, Encodable.encodek, hab]

private def slot (i k : ℕ) : ℕ := 2 ^ i * (2 * k + 1)

private theorem slot_inj : Function.Injective (fun p : ℕ × ℕ => slot p.1 p.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  change 2 ^ i * (2 * k + 1) = 2 ^ j * (2 * l + 1) at h
  have aux : ∀ a b c d : ℕ, a < b →
      2 ^ a * (2 * c + 1) ≠ 2 ^ b * (2 * d + 1) := by
    intro a b c d hab heq
    have hb : b = a + (b - a - 1) + 1 := by omega
    have hp : (2 : ℕ)^b = 2^a * (2 * 2^(b-a-1)) := by
      conv_lhs => rw [hb,pow_succ,pow_add]
      ring
    rw [hp,mul_assoc] at heq
    have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a) heq
    have he' : 2*c+1 = 2 * (2^(b-a-1)*(2*d+1)) := by
      calc _ = (2 * 2^(b-a-1)) * (2*d+1) := he
        _ = _ := by ring
    omega
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim (aux i j k l hlt h)
    · exact heq
    · exact False.elim (aux j i l k hgt h.symm)
  subst j
  have hkl := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i) h
  congr 1
  omega

private def request (m : ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ p : ℕ × ℕ, slot p.1 p.2 = m then h.choose else (0,0)

private theorem request_slot (i k : ℕ) : request (slot i k) = (i,k) := by
  classical
  have h : ∃ p : ℕ × ℕ, slot p.1 p.2 = slot i k := ⟨(i,k), rfl⟩
  rw [request, dite_eq_left h]
  apply slot_inj
  exact h.choose_spec

private def low (i k : ℕ) : ℚ :=
  let p := intervalPair i
  p.1 + (p.2 - p.1) / ((k : ℚ) + 2)

private def high (i k : ℕ) : ℚ :=
  let p := intervalPair i
  p.1 + (p.2 - p.1) / ((k : ℚ) + 1)

private theorem low_lt_high (i k : ℕ) : low i k < high i k := by
  unfold low high
  dsimp only
  have hp : 0 < (intervalPair i).2 - (intervalPair i).1 :=
    sub_pos.mpr (intervalPair_lt i)
  apply add_lt_add_right
  apply div_lt_div_of_pos_left hp (by positivity)
  linarith

private theorem pair_left_lt_low (i k : ℕ) : (intervalPair i).1 < low i k := by
  unfold low
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr (intervalPair_lt i)) (by positivity))

private theorem high_le_pair_right (i k : ℕ) : high i k ≤ (intervalPair i).2 := by
  unfold high
  dsimp only
  have hp := intervalPair_lt i
  have hk : (1 : ℚ) ≤ (k : ℚ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℚ) k]
  have hh : ((intervalPair i).2 - (intervalPair i).1) / ((k : ℚ) + 1) ≤
      ((intervalPair i).2 - (intervalPair i).1) := by
    apply (div_le_iff₀ (by positivity)).2
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hp.le))
  linarith

private theorem high_le_low {i k l : ℕ} (hkl : k < l) :
    high i l ≤ low i k := by
  unfold high low
  dsimp only
  apply add_le_add_right
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr (intervalPair_lt i).le) (by positivity)
  exact_mod_cast (show k + 2 ≤ l + 1 by omega)

private def target (n : ℕ) : ℚ × ℚ :=
  let p := request (n / 3)
  let a := low p.1 p.2
  let b := high p.1 p.2
  if n % 3 = 0 then (a, (2*a+b)/3)
  else if n % 3 = 1 then ((a+2*b)/3, b)
  else ((2*a+b)/3, (a+2*b)/3)

private theorem target_lt (n : ℕ) : (target n).1 < (target n).2 := by
  have h := low_lt_high (request (n/3)).1 (request (n/3)).2
  unfold target
  dsimp only
  split
  · dsimp
    linarith
  · split <;> dsimp <;> linarith

private theorem target_slot (i k : ℕ) (r : ℕ) (hr : r < 3) :
    target (3 * slot i k + r) =
      if r = 0 then (low i k, (2*low i k+high i k)/3)
      else if r = 1 then ((low i k+2*high i k)/3, high i k)
      else ((2*low i k+high i k)/3, (low i k+2*high i k)/3) := by
  have hd : (3 * slot i k + r) / 3 = slot i k := by omega
  have hm : (3 * slot i k + r) % 3 = r := by omega
  simp only [target, hd, hm, request_slot]

private theorem fresh_rat (s : Finset ℚ) (a b : ℚ) (hab : a < b) :
    ∃ q : ℚ, a < q ∧ q < b ∧ q ∉ s := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty => exact ⟨(a+b)/2, by linarith, by linarith, by simp⟩
  | @insert t s _ ih =>
    let m := (a+b)/2
    by_cases hm : t ≤ m
    · obtain ⟨q, hq, hqb, hqs⟩ := ih m b (by dsimp [m]; linarith)
      refine ⟨q, ?_, hqb, ?_⟩
      · dsimp [m] at hq
        linarith
      · simp [Finset.mem_insert, hqs, (ne_of_gt (lt_of_le_of_lt hm hq))]
    · obtain ⟨q, haq, hq, hqs⟩ := ih a m (by dsimp [m]; linarith)
      refine ⟨q, haq, ?_, ?_⟩
      · dsimp [m] at hq
        linarith
      · simp [Finset.mem_insert, hqs, (ne_of_lt (lt_trans hq (lt_of_not_ge hm)))]

private def chooseCut (n : ℕ) (s : Finset ℚ) : ℚ :=
  (fresh_rat s (target n).1 (target n).2 (target_lt n)).choose

private theorem chooseCut_spec (n : ℕ) (s : Finset ℚ) :
    (target n).1 < chooseCut n s ∧ chooseCut n s < (target n).2 ∧ chooseCut n s ∉ s :=
  (fresh_rat s (target n).1 (target n).2 (target_lt n)).choose_spec

private def history : ℕ → Finset ℚ
  | 0 => ∅
  | n + 1 => insert (chooseCut n (history n)) (history n)

private def cut (n : ℕ) : ℚ := chooseCut n (history n)

private theorem cut_in_history {m n : ℕ} (hmn : m < n) : cut m ∈ history n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [history]
    by_cases h : m = n
    · subst m
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih (by omega))

private theorem cut_injective : Function.Injective cut := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hh := cut_in_history hlt
    rw [hij] at hh
    exact False.elim ((chooseCut_spec j (history j)).2.2 hh)
  · exact heq
  · have hh := cut_in_history hgt
    rw [← hij] at hh
    exact False.elim ((chooseCut_spec i (history i)).2.2 hh)

private theorem cut_spec (n : ℕ) : (target n).1 < cut n ∧ cut n < (target n).2 :=
  ⟨(chooseCut_spec n (history n)).1, (chooseCut_spec n (history n)).2.1⟩

private theorem tripleCuts (i k : ℕ) :
    low i k < cut (3 * slot i k) ∧
    cut (3 * slot i k) < cut (3 * slot i k + 2) ∧
    cut (3 * slot i k + 2) < cut (3 * slot i k + 1) ∧
    cut (3 * slot i k + 1) < high i k := by
  have h0 := cut_spec (3 * slot i k + 0)
  have h1 := cut_spec (3 * slot i k + 1)
  have h2 := cut_spec (3 * slot i k + 2)
  rw [target_slot i k 0 (by omega)] at h0
  rw [target_slot i k 1 (by omega)] at h1
  rw [target_slot i k 2 (by omega)] at h2
  simp at h0 h1 h2
  exact ⟨h0.1, h0.2.trans h2.1, h2.2.trans h1.1, h1.2⟩

private def cutCode (q : ℚ) : CantorSeq := fun n => decide (cut n ≤ q)

/-- The compact cut space used for the counterexample to Lutz–Lutz–Mayordomo,
journal Theorem 5.6. -/
def SparseTree := ↥(closure (range cutCode))

/-- The first-difference metric for the cut-space counterexample to
Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
instance : MetricSpace SparseTree :=
  inferInstanceAs (MetricSpace ↥(closure (range cutCode)))

/-- Compactness of the cut space for Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
instance : CompactSpace SparseTree := by
  have hc : IsCompact (closure (range cutCode)) :=
    isClosed_closure.isCompact
  exact isCompact_iff_compactSpace.mp hc

private def point (q : ℚ) : SparseTree :=
  ⟨cutCode q, subset_closure ⟨q, rfl⟩⟩

/-- Nonemptiness of the cut space for Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
instance : Nonempty SparseTree := ⟨point 0⟩

private def bits (x : SparseTree) : CantorSeq := x.val

private theorem bits_point (q : ℚ) (n : ℕ) :
    bits (point q) n = decide (cut n ≤ q) := rfl

private theorem dist_bits (x y : SparseTree) : dist x y = dist (bits x) (bits y) := rfl

private theorem dist_le_of_agree {x y : SparseTree} {n : ℕ}
    (h : ∀ j < n, bits x j = bits y j) : dist x y ≤ (1/2 : ℝ)^n := by
  rw [dist_bits]
  exact PiNat.mem_cylinder_iff_dist_le.mp h

private theorem agree_of_dist_lt {x y : SparseTree} {n j : ℕ}
    (h : dist x y < (1/2 : ℝ)^n) (hj : j ≤ n) : bits x j = bits y j :=
  PiNat.apply_eq_of_dist_lt (by rwa [← dist_bits]) hj

/-- The cut-space metric is ultrametric, for Lutz–Lutz–Mayordomo, journal
Theorem 5.6. -/
theorem sparseTree_ultrametric (x y z : SparseTree) :
    dist x z ≤ max (dist x y) (dist y z) := by
  simp only [dist_bits]
  exact PiNat.dist_triangle_nonarch _ _ _

private theorem approximate_prefix (x : SparseTree) (n : ℕ) :
    ∃ q : ℚ, ∀ j < n, bits x j = cutCode q j := by
  have hx : bits x ∈ closure (range cutCode) := x.property
  obtain ⟨y, ⟨q,rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hx ((1/2:ℝ)^n) (by positivity)
  refine ⟨q, fun j hj => ?_⟩
  exact PiNat.apply_eq_of_dist_lt hy hj.le

private def prefixCuts (n : ℕ) : Finset ℚ := (Finset.range n).image cut

private theorem cut_mem_prefix {j n : ℕ} (hj : j < n) : cut j ∈ prefixCuts n :=
  Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

private def belowAll (n : ℕ) : ℚ :=
  (insert (cut 0) (prefixCuts n)).min' ⟨cut 0, by simp⟩ - 1

private theorem belowAll_lt {n j : ℕ} (hj : j < n) : belowAll n < cut j := by
  have hm := Finset.min'_le (insert (cut 0) (prefixCuts n)) (cut j)
    (Finset.mem_insert_of_mem (cut_mem_prefix hj))
  unfold belowAll
  linarith

private theorem rep_prefix (q : ℚ) (n : ℕ) :
    ∃ r ∈ insert (belowAll n) (prefixCuts n),
      ∀ j < n, cutCode q j = cutCode r j := by
  classical
  let s := (prefixCuts n).filter (fun t => t ≤ q)
  by_cases hs : s.Nonempty
  · let r := s.max' hs
    have hr : r ∈ s := Finset.max'_mem s hs
    have hr' : r ∈ prefixCuts n ∧ r ≤ q := Finset.mem_filter.mp hr
    refine ⟨r, Finset.mem_insert_of_mem hr'.1, fun j hj => ?_⟩
    unfold cutCode
    by_cases h : cut j ≤ q
    · have hj' : cut j ∈ s := Finset.mem_filter.mpr ⟨cut_mem_prefix hj, h⟩
      have hle : cut j ≤ r := Finset.le_max' _ _ hj'
      simp [h, hle]
    · have hle : ¬ cut j ≤ r := fun h' => h (h'.trans hr'.2)
      simp [h, hle]
  · refine ⟨belowAll n, Finset.mem_insert_self _ _, fun j hj => ?_⟩
    have hq : ¬ cut j ≤ q := fun h => hs ⟨cut j, Finset.mem_filter.mpr ⟨cut_mem_prefix hj, h⟩⟩
    simp [cutCode, hq, not_le.mpr (belowAll_lt hj)]

/-- At dyadic scale `2^(-n)` the cut space has a closed-ball cover with
at most `n + 1` centers. Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
theorem sparseTree_cover (n : ℕ) :
    ∃ F : Finset SparseTree, F.card ≤ n+1 ∧ ∀ x : SparseTree,
      ∃ y ∈ F, dist x y ≤ (1/2:ℝ)^n := by
  classical
  let F := (insert (belowAll n) (prefixCuts n)).image point
  refine ⟨F, ?_, fun x => ?_⟩
  · calc F.card ≤ (insert (belowAll n) (prefixCuts n)).card := Finset.card_image_le
      _ ≤ (prefixCuts n).card + 1 := Finset.card_insert_le _ _
      _ ≤ n+1 := by
        have h : (prefixCuts n).card ≤ (Finset.range n).card := Finset.card_image_le
        simp at h
        omega
  · obtain ⟨q,hq⟩ := approximate_prefix x n
    obtain ⟨r,hr,heq⟩ := rep_prefix q n
    exact ⟨point r, Finset.mem_image.mpr ⟨r,hr,rfl⟩,
      dist_le_of_agree (fun j hj => (hq j hj).trans (heq j hj))⟩

private theorem right_interval (q : ℚ) (n : ℕ) :
    ∃ u : ℚ, q < u ∧ ∀ r : ℚ, q ≤ r → r < u →
      ∀ j < n, cutCode r j = cutCode q j := by
  let s := insert (q+1) ((prefixCuts n).filter (fun t => q < t))
  let hne : s.Nonempty := ⟨q+1, Finset.mem_insert_self _ _⟩
  let u := s.min' hne
  have hu : u ∈ s := Finset.min'_mem s hne
  have hqu : q < u := by
    rcases Finset.mem_insert.mp hu with he | hm
    · rw [he]; linarith
    · exact (Finset.mem_filter.mp hm).2
  refine ⟨u,hqu,fun r hqr hru j hj => ?_⟩
  unfold cutCode
  by_cases h : cut j ≤ q
  · simp [h,h.trans hqr]
  · have hm : cut j ∈ s := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨cut_mem_prefix hj, lt_of_not_ge h⟩)
    have huj : u ≤ cut j := Finset.min'_le _ _ hm
    simp [h, not_le.mpr (hru.trans_le huj)]

private theorem left_interval (q : ℚ) (n : ℕ) (hq : ∀ j < n, cut j ≠ q) :
    ∃ r : ℚ, r < q ∧ ∀ j < n, cutCode r j = cutCode q j := by
  let s := insert (q-1) ((prefixCuts n).filter (fun t => t < q))
  let hne : s.Nonempty := ⟨q-1, Finset.mem_insert_self _ _⟩
  let l := s.max' hne
  have hl : l ∈ s := Finset.max'_mem s hne
  have hlq : l < q := by
    rcases Finset.mem_insert.mp hl with he | hm
    · rw [he]; linarith
    · exact (Finset.mem_filter.mp hm).2
  let r := (l+q)/2
  have hrq : r < q := by dsimp [r]; linarith
  have hlr : l < r := by dsimp [r]; linarith
  refine ⟨r,hrq,fun j hj => ?_⟩
  unfold cutCode
  by_cases h : cut j ≤ q
  · have hstrict := lt_of_le_of_ne h (hq j hj)
    have hm : cut j ∈ s := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨cut_mem_prefix hj,hstrict⟩)
    have hjl : cut j ≤ l := Finset.le_max' _ _ hm
    simp [h,hjl.trans hlr.le]
  · have hr' : ¬ cut j ≤ r := fun h' => h (h'.trans hrq.le)
    simp [h,hr']

private def midRadius (n : ℕ) : ℝ := (3/2) * (1/2)^n

private theorem dyadic_lt_midRadius (n : ℕ) :
    (1/2:ℝ)^n < midRadius n := by
  unfold midRadius
  have h : (0:ℝ) < (1/2:ℝ)^n := by positivity
  linarith

private theorem agree_iff_mem_midBall {x y : SparseTree} {n : ℕ} :
    y ∈ ball x (midRadius n) ↔ ∀ j < n, bits y j = bits x j := by
  constructor
  · intro h j hj
    apply agree_of_dist_lt (n := j) _ le_rfl
    have hp : (1/2:ℝ)^n ≤ (1/2:ℝ)^(j+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hle : midRadius n ≤ (1/2:ℝ)^j := by
      rw [pow_succ] at hp
      unfold midRadius
      have hpos : (0:ℝ) ≤ (1/2:ℝ)^j := by positivity
      nlinarith
    exact (mem_ball.mp h).trans_le hle
  · intro h
    exact mem_ball.mpr ((dist_le_of_agree h).trans_lt (dyadic_lt_midRadius n))

private theorem midBall_diam (n : ℕ) :
    ENNReal.ofReal ((1/2:ℝ)^n) ≤ ediam (ball (point (cut n)) (midRadius n)) := by
  obtain ⟨q,hqn,hagree⟩ :=
    left_interval (cut n) n (fun j hj h => (Nat.ne_of_lt hj) (cut_injective h))
  have hm : point q ∈ ball (point (cut n)) (midRadius n) :=
    agree_iff_mem_midBall.mpr hagree
  have hc : point (cut n) ∈ ball (point (cut n)) (midRadius n) :=
    mem_ball_self (by unfold midRadius; positivity)
  have hdiff : cutCode q n ≠ cutCode (cut n) n := by
    simp [cutCode, not_le.mpr hqn]
  have hne : cutCode q ≠ cutCode (cut n) := fun h => hdiff (congrFun h n)
  have hfirst : PiNat.firstDiff (cutCode q) (cutCode (cut n)) = n := by
    apply le_antisymm
    · by_contra! hh
      exact hdiff (PiNat.apply_eq_of_lt_firstDiff hh)
    · exact (PiNat.mem_cylinder_iff_le_firstDiff hne n).mp hagree
  have he := edist_le_ediam_of_mem hm hc
  rw [edist_dist, dist_bits] at he
  change ENNReal.ofReal (dist (cutCode q) (cutCode (cut n))) ≤ _ at he
  rwa [PiNat.dist_eq_of_ne hne, hfirst] at he

/-- Every neighborhood in the cut space contains a sequence of pairwise
disjoint positive-diameter balls with an arithmetic progression of dyadic
diameter lower bounds. Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
theorem sparseTree_packing (x : SparseTree) (ε : ℝ) (hε : 0 < ε) :
    ∃ A B : ℕ, 0 < A ∧ ∃ (z : ℕ → SparseTree) (ρ : ℕ → ℝ),
      (∀ k, 0 < ρ k ∧ ball (z k) (ρ k) ⊆ ball x ε ∧
        ENNReal.ofReal ((1/2:ℝ)^(A*k+B)) ≤ ediam (ball (z k) (ρ k))) ∧
      (∀ i j, i ≠ j → Disjoint (ball (z i) (ρ i)) (ball (z j) (ρ j))) ∧
      Tendsto ρ atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨q,hq⟩ := approximate_prefix x N
  obtain ⟨u,hqu,hu⟩ := right_interval q N
  obtain ⟨i,hi⟩ := intervalPair_surj hqu
  let m : ℕ → ℕ := fun k => 3 * slot i (k+N) + 2
  let z : ℕ → SparseTree := fun k => point (cut (m k))
  let ρ : ℕ → ℝ := fun k => midRadius (m k)
  let A : ℕ := 6 * 2^i
  let B : ℕ := 3 * 2^i * (2*N+1) + 2
  have hp : (0:ℕ) < 2^i := by positivity
  have hm : ∀ k, m k = A*k+B := by
    intro k
    dsimp [m,A,B,slot]
    ring
  have hmN : ∀ k, N ≤ m k := by
    intro k
    have h := Nat.le_mul_of_pos_left (2 * (k+N) + 1) hp
    dsimp [m,slot]
    omega
  have hmK : ∀ k, k ≤ m k := by
    intro k
    have h := Nat.le_mul_of_pos_left (2 * (k+N) + 1) hp
    dsimp [m,slot]
    omega
  refine ⟨A,B,by dsimp [A]; positivity,z,ρ,?_,?_,?_⟩
  · intro k
    refine ⟨by dsimp [ρ,midRadius]; positivity,?_,?_⟩
    · have ht := tripleCuts i (k+N)
      have hlow := pair_left_lt_low i (k+N)
      have hhigh := high_le_pair_right i (k+N)
      rw [hi] at hlow hhigh
      have hq' : q ≤ cut (m k) := (hlow.trans (ht.1.trans ht.2.1)).le
      have hu' : cut (m k) < u := ht.2.2.1.trans (ht.2.2.2.trans_le hhigh)
      intro y hy
      apply mem_ball.mpr
      apply lt_of_le_of_lt _ hN
      apply dist_le_of_agree
      intro j hj
      have hj' : j < m k := hj.trans_le (hmN k)
      have hyj := agree_iff_mem_midBall.mp hy j hj'
      exact hyj.trans ((hu (cut (m k)) hq' hu' j hj).trans (hq j hj).symm)
    · rw [← hm]
      exact midBall_diam _
  · intro k l hne
    suffices h : ∀ a b : ℕ, a < b → Disjoint (ball (z a) (ρ a)) (ball (z b) (ρ b)) by
      rcases lt_or_gt_of_ne hne with hh | hh
      · exact h _ _ hh
      · exact (h _ _ hh).symm
    intro a b hab
    have hslots : slot i (a+N) < slot i (b+N) := by
      unfold slot
      exact Nat.mul_lt_mul_of_pos_left (by omega) hp
    have h0 : 3 * slot i (a+N) < m a := by dsimp [m]; omega
    have h1 : 3 * slot i (a+N) < m b := by dsimp [m]; omega
    have ha := tripleCuts i (a+N)
    have hb := tripleCuts i (b+N)
    have hba := high_le_low (i := i) (k := a+N) (l := b+N) (by omega)
    have hqa : cut (3*slot i (a+N)) ≤ cut (m a) := ha.2.1.le
    have hqb : cut (m b) < cut (3*slot i (a+N)) :=
      hb.2.2.1.trans (hb.2.2.2.trans (hba.trans_lt ha.1))
    apply Set.disjoint_left.mpr
    intro y hya hyb
    have hEq := (agree_iff_mem_midBall.mp hya _ h0).symm.trans
      (agree_iff_mem_midBall.mp hyb _ h1)
    simp [z,bits_point,hqa,not_le.mpr hqb] at hEq
  · have ht : Tendsto m atTop atTop := tendsto_atTop_mono hmK tendsto_id
    simpa [ρ,midRadius] using (hlim.comp ht).const_mul (3/2:ℝ)

end
end Kolmogorov.PointToSet
