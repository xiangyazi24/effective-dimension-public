/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Entropy.Coding
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Limits of finite Frostman entropy optima

The entropy selection argument for Fiedler–Stull, arXiv:2309.11701, Lemma 39,
uses decreasing compact feasibility sets. A uniform bound on the omitted
entropy terms controls the finite optimal values.
-/

namespace Kolmogorov.PointToSet

open Filter Finset Set
open scoped BigOperators Topology

/-- A uniform error bound transfers the maxima on decreasing compact feasible
sets to the maximum of the continuous limit on their intersection. -/
theorem exists_maximizers_tendsto_of_antitone {X : Type*} [TopologicalSpace X]
    (P : ℕ → Set X) (hanti : Antitone P) (hclosed : ∀ n, IsClosed (P n))
    (hcompact : IsCompact (P 0)) (hne : ∀ n, (P n).Nonempty)
    (f : ℕ → X → ℝ) (F : X → ℝ) (tail : ℕ → ℝ)
    (hcont : ∀ n, Continuous (f n)) (hF : Continuous F)
    (htail : Tendsto tail atTop (𝓝 0))
    (hgap : ∀ n x, x ∈ P n → f n x ≤ F x ∧ F x ≤ f n x + tail n) :
    ∃ p ∈ ⋂ n, P n, (∀ x ∈ ⋂ n, P n, F x ≤ F p) ∧
      ∃ q : ℕ → X, (∀ n, q n ∈ P n ∧ ∀ x ∈ P n, f n x ≤ f n (q n)) ∧
        (∀ n, F p ≤ f n (q n) + tail n) ∧
        Tendsto (fun n => f n (q n) + tail n) atTop (𝓝 (F p)) := by
  have hcomp (n : ℕ) : IsCompact (P n) :=
    hcompact.of_isClosed_subset (hclosed n) (hanti (Nat.zero_le n))
  have hP : (⋂ n, P n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed P
      (fun n => hanti (Nat.le_succ n)) hne hcompact hclosed
  have hPc : IsCompact (⋂ n, P n) :=
    hcompact.of_isClosed_subset (isClosed_iInter hclosed) (iInter_subset P 0)
  obtain ⟨p, hp, hpmax⟩ := hPc.exists_isMaxOn hP hF.continuousOn
  choose q hq hqmax using fun n => (hcomp n).exists_isMaxOn (hne n) (hcont n).continuousOn
  have hlower (n : ℕ) : F p ≤ f n (q n) + tail n :=
    (hgap n p (mem_iInter.mp hp n)).2.trans
      (add_le_add_left (hqmax n (mem_iInter.mp hp n)) _)
  refine ⟨p, hp, fun _ hx => hpmax hx, q, fun n => ⟨hq n, fun _ hx => hqmax n hx⟩,
    hlower, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (hlower n))
  · intro b hb
    let c := (F p + b) / 2
    have hpc : F p < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hcclosed : IsClosed {x : X | c ≤ F x} := isClosed_le continuous_const hF
    let Q (n : ℕ) := P n ∩ {x : X | c ≤ F x}
    have hQclosed (n : ℕ) : IsClosed (Q n) := (hclosed n).inter hcclosed
    have hN : ∃ N, ∀ x ∈ P N, F x < c := by
      by_contra! h
      have hQne (n : ℕ) : (Q n).Nonempty := by
        obtain ⟨x, hx, hcx⟩ := h n
        exact ⟨x, hx, hcx⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Q
        (fun n z hz => ⟨hanti (Nat.le_succ n) hz.1, hz.2⟩) hQne
        (hcompact.of_isClosed_subset (hQclosed 0) inter_subset_left) hQclosed
      have hxP : x ∈ ⋂ n, P n := mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1)
      exact (not_le_of_gt hpc) ((mem_iInter.mp hx 0).2.trans (hpmax hxP))
    obtain ⟨N, hN⟩ := hN
    filter_upwards [eventually_ge_atTop N, htail.eventually (eventually_lt_nhds (sub_pos.mpr hcb))]
      with n hn ht
    have hscore := (hgap n (q n) (hq n)).1.trans_lt (hN _ (hanti hn (hq n)))
    linarith

/-- The summand for depth `n + 1` in the weighted entropy series. -/
noncomputable def frostmanEntropyTerm {X : Type*} (H : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  H n x / ((n : ℝ) + 1) ^ 4

/-- The weighted entropy up to and including depth `n + 1`. -/
noncomputable def frostmanEntropyPartial {X : Type*} (H : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  ∑ j ∈ range (n + 1), frostmanEntropyTerm H j x

/-- The full weighted entropy of the cylinder marginals. -/
noncomputable def frostmanEntropyScore {X : Type*} (H : ℕ → X → ℝ) (x : X) : ℝ :=
  ∑' n, frostmanEntropyTerm H n x

/-- Uniform error bound after including the marginal at depth `n + 1`. -/
noncomputable def frostmanEntropyTail (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

private theorem frostmanEntropyTail_tendsto : Tendsto frostmanEntropyTail atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 (0 : ℝ))
  simpa [one_div, inv_pow] using hinv.pow 2

private theorem frostmanEntropyTail_step (a : ℝ) (ha : 0 < a) :
    2 / (a + 1) ^ 3 ≤ 1 / a ^ 2 - 1 / (a + 1) ^ 2 := by
  have hb : 0 < a + 1 := by positivity
  have he : 1 / a ^ 2 - 1 / (a + 1) ^ 2 - 2 / (a + 1) ^ 3 =
      (3 * a + 1) / (a ^ 2 * (a + 1) ^ 3) := by
    field_simp [ha.ne', hb.ne']
    ring
  have h : 0 ≤ (3 * a + 1) / (a ^ 2 * (a + 1) ^ 3) := by positivity
  rw [← he] at h
  exact sub_nonneg.mp h

/-- The entropy bound `H ≤ 2 * depth` gives the same tail estimate at every array. -/
theorem frostmanEntropyScore_bounds {X : Type*} (H : ℕ → X → ℝ)
    (hH : ∀ n x, 0 ≤ H n x ∧ H n x ≤ 2 * ((n : ℝ) + 1)) (n : ℕ) (x : X) :
    frostmanEntropyPartial H n x ≤ frostmanEntropyScore H x ∧
    frostmanEntropyScore H x ≤ frostmanEntropyPartial H n x + frostmanEntropyTail n := by
  have hnonneg (j : ℕ) : 0 ≤ frostmanEntropyTerm H j x :=
    div_nonneg (hH j x).1 (by positivity)
  have hterm (j : ℕ) : frostmanEntropyTerm H j x ≤ 2 / ((j : ℝ) + 1) ^ 3 := by
    have hj : 0 < (j : ℝ) + 1 := by positivity
    calc
      _ ≤ 2 * ((j : ℝ) + 1) / ((j : ℝ) + 1) ^ 4 :=
        div_le_div_of_nonneg_right (hH j x).2 (by positivity)
      _ = _ := by
        rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, mul_div_mul_right _ _ hj.ne']
  have hsum : Summable (fun j => frostmanEntropyTerm H j x) := by
    apply Summable.of_nonneg_of_le hnonneg hterm
    have hbase : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hshift := (summable_nat_add_iff 1).mpr hbase
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using hshift.mul_left 2
  have hconv : Tendsto (fun j => frostmanEntropyPartial H j x) atTop
      (𝓝 (frostmanEntropyScore H x)) := by
    exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsucc (j : ℕ) : frostmanEntropyPartial H (j + 1) x =
      frostmanEntropyPartial H j x + frostmanEntropyTerm H (j + 1) x := by
    simp only [frostmanEntropyPartial, sum_range_succ]
  have hlo : Monotone (fun j => frostmanEntropyPartial H j x) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [hsucc]
    exact le_add_of_nonneg_right (hnonneg (j + 1))
  have hup : Antitone (fun j => frostmanEntropyPartial H j x + frostmanEntropyTail j) := by
    apply antitone_nat_of_succ_le
    intro j
    change frostmanEntropyPartial H (j + 1) x + frostmanEntropyTail (j + 1) ≤ _
    rw [hsucc]
    have hs : frostmanEntropyTerm H (j + 1) x ≤ frostmanEntropyTail j - frostmanEntropyTail (j + 1) :=
      (hterm (j + 1)).trans (by
        simpa only [frostmanEntropyTail, Nat.cast_add, Nat.cast_one] using
          frostmanEntropyTail_step ((j : ℝ) + 1) (by positivity))
    linarith
  have hconv' : Tendsto (fun j => frostmanEntropyPartial H j x + frostmanEntropyTail j)
      atTop (𝓝 (frostmanEntropyScore H x)) := by
    simpa only [add_zero] using hconv.add frostmanEntropyTail_tendsto
  exact ⟨ge_of_tendsto hconv ((eventually_ge_atTop n).mono fun _ hj => hlo hj),
    le_of_tendsto hconv' ((eventually_ge_atTop n).mono fun _ hj => hup hj)⟩

private theorem continuous_frostmanEntropyPartial {X : Type*} [TopologicalSpace X]
    {H : ℕ → X → ℝ} (hH : ∀ n, Continuous (H n)) (n : ℕ) :
    Continuous (frostmanEntropyPartial H n) :=
  continuous_finsetSum _ (fun j _ => (hH j).div_const _)

/-- Continuous finite entropy scores and the uniform bound give a continuous total score. -/
theorem continuous_frostmanEntropyScore {X : Type*} [TopologicalSpace X]
    {H : ℕ → X → ℝ} (hcont : ∀ n, Continuous (H n))
    (hH : ∀ n x, 0 ≤ H n x ∧ H n x ≤ 2 * ((n : ℝ) + 1)) :
    Continuous (frostmanEntropyScore H) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨n, hn⟩ := (frostmanEntropyTail_tendsto.eventually
    (eventually_lt_nhds (half_pos hε))).exists
  have hc : ContinuousAt (frostmanEntropyPartial H n) x :=
    (continuous_frostmanEntropyPartial hcont n).continuousAt
  filter_upwards [Metric.continuousAt_iff'.mp hc (ε / 2) (half_pos hε)] with y hy
  have hx' := frostmanEntropyScore_bounds H hH n x
  have hy' := frostmanEntropyScore_bounds H hH n y
  rw [Real.dist_eq, abs_lt] at hy ⊢
  constructor <;> linarith only [hn, hy.1, hy.2, hx'.1, hx'.2, hy'.1, hy'.2]

/-- Finite and infinite entropy maximizers exist on a decreasing family of
closed constraints, and the finite optima plus their tail bounds converge
to the total entropy of an infinite maximizer. -/
theorem exists_frostmanEntropy_maximizers {X : Type*} [TopologicalSpace X]
    (P : ℕ → Set X) (hanti : Antitone P) (hclosed : ∀ n, IsClosed (P n))
    (hcompact : IsCompact (P 0)) (hne : ∀ n, (P n).Nonempty)
    (H : ℕ → X → ℝ) (hcont : ∀ n, Continuous (H n))
    (hH : ∀ n x, 0 ≤ H n x ∧ H n x ≤ 2 * ((n : ℝ) + 1)) :
    ∃ p ∈ ⋂ n, P n, (∀ x ∈ ⋂ n, P n, frostmanEntropyScore H x ≤ frostmanEntropyScore H p) ∧
      frostmanEntropyScore H p ∈ Set.Icc 0 3 ∧
      ∃ q : ℕ → X,
        (∀ n, q n ∈ P n ∧ ∀ x ∈ P n, frostmanEntropyPartial H n x ≤ frostmanEntropyPartial H n (q n)) ∧
        (∀ n, frostmanEntropyScore H p ≤ frostmanEntropyPartial H n (q n) + frostmanEntropyTail n) ∧
        Tendsto (fun n => frostmanEntropyPartial H n (q n) + frostmanEntropyTail n)
          atTop (𝓝 (frostmanEntropyScore H p)) := by
  obtain ⟨p, hp, hpmax, q, hq, hlo, hlim⟩ :=
    exists_maximizers_tendsto_of_antitone P hanti hclosed hcompact hne
      (frostmanEntropyPartial H) (frostmanEntropyScore H) frostmanEntropyTail
      (continuous_frostmanEntropyPartial hcont) (continuous_frostmanEntropyScore hcont hH)
      frostmanEntropyTail_tendsto (fun n x _ => frostmanEntropyScore_bounds H hH n x)
  refine ⟨p, hp, hpmax, ?_, q, hq, hlo, hlim⟩
  have hzero := frostmanEntropyScore_bounds H hH 0 p
  simp only [frostmanEntropyPartial, zero_add, sum_range_one, frostmanEntropyTerm,
    frostmanEntropyTail, Nat.cast_zero, one_pow, div_one] at hzero
  have hH0 : H 0 p ≤ 2 := by simpa using (hH 0 p).2
  exact ⟨(hH 0 p).1.trans hzero.1, hzero.2.trans (by linarith)⟩

/-- Entropy of a probability marginal at depth `n + 1`. -/
noncomputable def cylinderMarginalEntropy {X : Type*} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] (mass : ∀ n, X → ι n → ℝ) (n : ℕ) (x : X) : ℝ :=
  entropyDist (mass n x)

/-- Entropy selection for a compact space of cylinder arrays. The fibres have
`4^(n+1)` coordinates, and each coordinate projection is continuous. -/
theorem exists_frostmanCylinderEntropy_maximizers {X : Type*} [TopologicalSpace X]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (hcard : ∀ n, Fintype.card (ι n) = 4 ^ (n + 1))
    (P : ℕ → Set X) (hanti : Antitone P) (hclosed : ∀ n, IsClosed (P n))
    (hcompact : IsCompact (P 0)) (hne : ∀ n, (P n).Nonempty)
    (mass : ∀ n, X → ι n → ℝ) (hcont : ∀ n a, Continuous (fun x => mass n x a))
    (hnonneg : ∀ n x a, 0 ≤ mass n x a) (htotal : ∀ n x, ∑ a, mass n x a = 1) :
    ∃ p ∈ ⋂ n, P n,
      (∀ x ∈ ⋂ n, P n, frostmanEntropyScore (cylinderMarginalEntropy mass) x ≤
        frostmanEntropyScore (cylinderMarginalEntropy mass) p) ∧
      frostmanEntropyScore (cylinderMarginalEntropy mass) p ∈ Set.Icc 0 3 ∧
      ∃ q : ℕ → X,
        (∀ n, q n ∈ P n ∧ ∀ x ∈ P n,
          frostmanEntropyPartial (cylinderMarginalEntropy mass) n x ≤
          frostmanEntropyPartial (cylinderMarginalEntropy mass) n (q n)) ∧
        (∀ n, frostmanEntropyScore (cylinderMarginalEntropy mass) p ≤
          frostmanEntropyPartial (cylinderMarginalEntropy mass) n (q n) + frostmanEntropyTail n) ∧
        Tendsto (fun n => frostmanEntropyPartial (cylinderMarginalEntropy mass) n (q n) +
          frostmanEntropyTail n) atTop (𝓝 (frostmanEntropyScore (cylinderMarginalEntropy mass) p)) := by
  apply exists_frostmanEntropy_maximizers P hanti hclosed hcompact hne
  · intro n
    exact continuous_finsetSum _ fun a _ =>
      (Real.continuous_negMulLog.div_const _).comp (hcont n a)
  · intro n x
    constructor
    · change 0 ≤ ∑ a, negMulLog2 (mass n x a)
      refine sum_nonneg fun a ha => negMulLog2_nonneg (hnonneg n x a) ?_
      rw [← htotal n x]
      exact single_le_sum (f := mass n x) (fun b _ => hnonneg n x b) ha
    · refine (entropyDist_le_logb_card (hnonneg n x) (htotal n x)).trans_eq ?_
      rw [hcard n, Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring

end Kolmogorov.PointToSet
