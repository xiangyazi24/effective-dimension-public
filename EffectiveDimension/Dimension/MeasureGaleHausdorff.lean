/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.MeasureGaleBasic

/-!
# Lutz–Mayordomo, Theorem 3.6, Hausdorff part

For a strongly positive probability measure `ν` on `Σ^∞` (with `|Σ| ≥ 2`)
and every `X ⊆ Σ^∞`,

  `dim^ν_H(X) = inf G^ν(X) = inf Ĝ^ν(X)`,

where `dim^ν_H` is the Hausdorff dimension in the metric `ρ_ν`, `G^ν(X)` is
the set of `s ∈ [0, ∞)` admitting a `ν`-`s`-gale succeeding on every point of
`X`, and `Ĝ^ν(X)` the same with supergales.  Gales are real-valued
`d : Σ* → [0, ∞)`; success on `S` means `limsup_t d(S[0..t-1]) = ∞`.
-/

open scoped ENNReal BigOperators
open MeasureTheory Filter Topology

namespace Kolmogorov
namespace LutzMayordomo

variable {α : Type*} [Fintype α]

/-- A `ν`-`s`-gale: a `ν`-`s`-supergale with equality in (3.2). -/
def IsMeasureGale (ν : List α → ℝ) (s : ℝ) (d : List α → ℝ) : Prop :=
  (∀ w, 0 ≤ d w) ∧
    ∀ w, ∑ a, d (w ++ [a]) * ν (w ++ [a]) ^ s = d w * ν w ^ s

theorem IsMeasureGale.isSupergale {ν : List α → ℝ} {s : ℝ} {d : List α → ℝ}
    (h : IsMeasureGale ν s d) : IsMeasureSupergale ν s d :=
  ⟨h.1, fun w => (h.2 w).le⟩

/-- `d` succeeds on `S`: `limsup_{t → ∞} d(S[0..t-1]) = ∞`. -/
def NuSucceeds (d : List α → ℝ) (S : ℕ → α) : Prop :=
  ∀ B : ℝ, ∀ N : ℕ, ∃ t, N ≤ t ∧ B ≤ d (seqPrefix S t)

/-- `d` succeeds strongly on `S`: `liminf_{t → ∞} d(S[0..t-1]) = ∞`. -/
def NuStronglySucceeds (d : List α → ℝ) (S : ℕ → α) : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → B ≤ d (seqPrefix S t)

/-- `G^ν(X)`. -/
def nuGaleSet (ν : List α → ℝ) (X : Set (ℕ → α)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ d, IsMeasureGale ν s d ∧ ∀ S ∈ X, NuSucceeds d S}

/-- `Ĝ^ν(X)`. -/
def nuSupergaleSet (ν : List α → ℝ) (X : Set (ℕ → α)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ d, IsMeasureSupergale ν s d ∧ ∀ S ∈ X, NuSucceeds d S}

/-- `inf G^ν(X)`, as an extended real (`⊤` if `G^ν(X)` is empty). -/
noncomputable def nuGaleDim (ν : List α → ℝ) (X : Set (ℕ → α)) : ℝ≥0∞ :=
  ⨅ s ∈ nuGaleSet ν X, ENNReal.ofReal s

/-- `inf Ĝ^ν(X)`. -/
noncomputable def nuSupergaleDim (ν : List α → ℝ) (X : Set (ℕ → α)) : ℝ≥0∞ :=
  ⨅ s ∈ nuSupergaleSet ν X, ENNReal.ofReal s

theorem nuSupergaleDim_le_nuGaleDim (ν : List α → ℝ) (X : Set (ℕ → α)) :
    nuSupergaleDim ν X ≤ nuGaleDim ν X := by
  refine le_iInf₂ fun s hs => iInf₂_le s ?_
  obtain ⟨h0, d, hd, hX⟩ := hs
  exact ⟨h0, d, hd.isSupergale, hX⟩

namespace StronglyPositiveMeasure

variable (μ : StronglyPositiveMeasure α)

/-- The first-crossing set at threshold `n + 1` beyond length `n`. -/
def firstCrossing (d : List α → ℝ) (n : ℕ) : Set (List α) :=
  {u | n ≤ u.length ∧ ((n : ℝ) + 1) ≤ d u ∧
    ∀ v, v <+: u → v ≠ u → n ≤ v.length → d v < (n : ℝ) + 1}

omit [Fintype α] in
theorem firstCrossing_prefixSet (d : List α → ℝ) (n : ℕ) :
    IsPrefixSet (firstCrossing d n) := by
  intro u hu v hv huv
  by_contra hne
  exact absurd hu.2.1 (not_le.mpr (hv.2.2 u huv hne hu.1))

omit [Fintype α] in
theorem exists_firstCrossing {d : List α → ℝ} {S : ℕ → α} (hS : NuSucceeds d S) (n : ℕ) :
    ∃ u ∈ firstCrossing d n, seqPrefix S u.length = u := by
  classical
  have hex : ∃ t, n ≤ t ∧ (n : ℝ) + 1 ≤ d (seqPrefix S t) := hS _ n
  refine ⟨seqPrefix S (Nat.find hex), ⟨?_, ?_, ?_⟩, by simp⟩
  · simpa using (Nat.find_spec hex).1
  · exact (Nat.find_spec hex).2
  · intro v hv hne hlen
    have hveq := eq_seqPrefix_of_prefix hv
    have hlt : v.length < Nat.find hex := by
      have hle : v.length ≤ Nat.find hex := by simpa using hv.length_le
      rcases hle.lt_or_eq with h | h
      · exact h
      · exact absurd (hveq.trans (by rw [h])) hne
    have := Nat.find_min hex hlt
    push Not at this
    rw [hveq]
    exact this hlen

/-- A supergale succeeding on `X` bounds `dim^ν_H(X)` by its exponent. -/
theorem dimH_le_of_supergale [Nontrivial α] {s : ℝ} (hs : 0 ≤ s) {d : List α → ℝ}
    (hd : IsMeasureSupergale μ.ν s d) (X : Set (NuSpace μ))
    (hX : ∀ S ∈ X, NuSucceeds d S) :
    dimH X ≤ ENNReal.ofReal s := by
  borelize (NuSpace μ)
  obtain ⟨δ, hδ, hδ1, hdecay⟩ := μ.exists_decay
  set s' : NNReal := ⟨s, hs⟩ with hs'
  have hs'coe : ((s' : NNReal) : ℝ≥0∞) = ENNReal.ofReal s := by
    rw [hs']; exact (ENNReal.ofReal_eq_coe_nnreal hs).symm
  -- covers
  let ι : ℕ → Type _ := fun n => firstCrossing d n
  let t : ∀ n, ι n → Set (NuSpace μ) := fun n u => μ.nuCyl (u : List α)
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((1 - δ) ^ n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 - δ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    simpa [r] using ENNReal.tendsto_ofReal h1
  have hdiam : ∀ n (u : ι n), Metric.ediam (t n u) ≤ r n := by
    intro n u
    refine (μ.ediam_cyl_le u).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (hdecay u).2.trans (pow_le_pow_of_le_one (by linarith) (by linarith) u.2.1)
  have hcover : ∀ n, X ⊆ ⋃ u, t n u := by
    intro n S hS
    obtain ⟨u, hu, hpre⟩ := exists_firstCrossing (hX S hS) n
    exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hpre⟩
  -- cost bound
  have hcost : ∀ n : ℕ, ∑' u : ι n, Metric.ediam (t n u) ^ s ≤
      ENNReal.ofReal (d [] / ((n : ℝ) + 1)) := by
    intro n
    classical
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨hsum, hle⟩ := lutzMayordomo_lemma3_5 μ.ν μ.isProb s hs d hd [] _
      (firstCrossing_prefixSet d n)
    simp only [List.nil_append, μ.root, Real.one_rpow, mul_one] at hsum hle
    have hterm : ∀ u : firstCrossing d n,
        μ.ν (u : List α) ^ s ≤ d (u : List α) * μ.ν (u : List α) ^ s / ((n : ℝ) + 1) := by
      intro u
      rw [le_div_iff₀ hn]
      have h0 : 0 ≤ μ.ν (u : List α) ^ s := Real.rpow_nonneg (μ.nonneg _) s
      nlinarith [u.2.2.1]
    have hnn : ∀ u : firstCrossing d n, 0 ≤ μ.ν (u : List α) ^ s :=
      fun u => Real.rpow_nonneg (μ.nonneg _) s
    have hsum2 : Summable fun u : firstCrossing d n => μ.ν (u : List α) ^ s :=
      Summable.of_nonneg_of_le hnn hterm (hsum.div_const _)
    calc ∑' u : ι n, Metric.ediam (t n u) ^ s
        ≤ ∑' u : firstCrossing d n, ENNReal.ofReal (μ.ν (u : List α) ^ s) := by
          refine ENNReal.tsum_le_tsum fun u => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (μ.nonneg _) hs]
          exact ENNReal.rpow_le_rpow (μ.ediam_cyl_le u) hs
      _ = ENNReal.ofReal (∑' u : firstCrossing d n, μ.ν (u : List α) ^ s) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn hsum2).symm
      _ ≤ ENNReal.ofReal (d [] / ((n : ℝ) + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          calc ∑' u : firstCrossing d n, μ.ν (u : List α) ^ s
              ≤ ∑' u : firstCrossing d n,
                  d (u : List α) * μ.ν (u : List α) ^ s / ((n : ℝ) + 1) :=
                hsum2.tsum_le_tsum hterm (hsum.div_const _)
            _ = (∑' u : firstCrossing d n, d (u : List α) * μ.ν (u : List α) ^ s) /
                  ((n : ℝ) + 1) := tsum_div_const
            _ ≤ d [] / ((n : ℝ) + 1) := div_le_div_of_nonneg_right hle hn.le
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (d [] / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (d [])
    rw [mul_zero] at h0
    have h1 : Tendsto (fun n : ℕ => d [] / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      h0.congr fun n => by ring
    simpa using ENNReal.tendsto_ofReal h1
  have hμ : μH[s] X = 0 := by
    refine le_antisymm ?_ zero_le
    calc μH[s] X ≤ liminf (fun n => ∑' u : ι n, Metric.ediam (t n u) ^ s) atTop :=
          Measure.hausdorffMeasure_le_liminf_tsum s X r hr t
            (Eventually.of_forall hdiam) (Eventually.of_forall hcover)
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (d [] / ((n : ℝ) + 1))) atTop :=
          liminf_le_liminf (Eventually.of_forall hcost)
      _ = 0 := hlim.liminf_eq
  rw [← hs'coe]
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [show ((s' : NNReal) : ℝ) = s from rfl, hμ]
  exact ENNReal.zero_ne_top

/-- `dim^ν_H(X) ≤ inf Ĝ^ν(X)`. -/
theorem dimH_le_nuSupergaleDim [Nontrivial α] (X : Set (NuSpace μ)) :
    dimH X ≤ nuSupergaleDim μ.ν X := by
  refine le_iInf₂ fun s hs => ?_
  obtain ⟨h0, d, hd, hX⟩ := hs
  exact μ.dimH_le_of_supergale h0 hd X hX

/-- Indicator of `u ⊑ B`. -/
noncomputable def branchInd (B : ℕ → α) (u : List α) : ℝ≥0∞ := by
  classical exact if seqPrefix B u.length = u then 1 else 0

omit [Fintype α] in
theorem branchInd_le_one (B : ℕ → α) (u : List α) : branchInd B u ≤ 1 := by
  unfold branchInd; split_ifs <;> simp

omit [Fintype α] in
theorem branchInd_nil (B : ℕ → α) : branchInd B [] = 1 := by
  simp [branchInd]

theorem branchInd_children (B : ℕ → α) (u : List α) :
    ∑ a, branchInd B (u ++ [a]) = branchInd B u := by
  classical
  have hchild : ∀ a, (seqPrefix B (u ++ [a]).length = u ++ [a]) ↔
      (seqPrefix B u.length = u ∧ B u.length = a) := by
    intro a
    rw [List.length_append, List.length_singleton, seqPrefix_succ]
    constructor
    · intro h
      have := List.append_inj h (by simp)
      exact ⟨this.1, by simpa using this.2⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  unfold branchInd
  by_cases h : seqPrefix B u.length = u
  · simp only [hchild, h, true_and, ite_true]
    rw [Finset.sum_ite_eq]; simp
  · simp only [hchild, h, false_and, ite_false, Finset.sum_const_zero]

omit [Fintype α] in
/-- Extend a word by a fixed letter. -/
theorem seqPrefix_extend (a0 : α) (w : List α) :
    seqPrefix (fun i => w.getD i a0) w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i h _; simp [seqPrefix, List.getElem?_eq_getElem (by simpa using h)]

/-- Every exponent above `dim^ν_H(X)` lies in `G^ν(X)`. -/
theorem mem_nuGaleSet_of_dimH_lt [Nontrivial α] (X : Set (NuSpace μ)) {s : ℝ}
    (h : dimH X < ENNReal.ofReal s) : s ∈ nuGaleSet μ.ν X := by
  classical
  borelize (NuSpace μ)
  obtain ⟨δ, hδ, hδ1, hdecay⟩ := μ.exists_decay
  obtain ⟨q, hq1, hq2⟩ := exists_between h
  have hqtop : q ≠ ⊤ := ne_top_of_lt hq2
  have hqpos : 0 < q := lt_of_le_of_lt zero_le hq1
  set a : ℝ := q.toReal with ha_def
  have ha : 0 < a := ENNReal.toReal_pos hqpos.ne' hqtop
  have has : a < s := ENNReal.toReal_lt_of_lt_ofReal hq2
  have hs0 : 0 ≤ s := by linarith
  have hnull : μH[a] X = 0 := by
    have := hausdorffMeasure_of_dimH_lt (s := X) (d := q.toNNReal)
      (by rwa [ENNReal.coe_toNNReal hqtop])
    rw [ENNReal.coe_toNNReal_eq_toReal] at this
    exact this
  -- covers with small cost at every level
  have hF : (⨅ (t : ℕ → Set (NuSpace μ)) (_ : X ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ 1),
      ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ a) = 0 := by
    apply le_antisymm _ zero_le
    rw [← hnull, Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le (1 : ℝ≥0∞) one_pos le_rfl
  have hcovers : ∀ k : ℕ, ∃ t : ℕ → Set (NuSpace μ), X ⊆ ⋃ n, t n ∧
      ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ a < (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ k :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k
    rw [← hF] at hpos
    obtain ⟨t, ht⟩ := iInf_lt_iff.mp hpos
    obtain ⟨hcov, ht⟩ := iInf_lt_iff.mp ht
    obtain ⟨-, ht⟩ := iInf_lt_iff.mp ht
    exact ⟨t, hcov, ht⟩
  choose t ht hcost using hcovers
  -- singleton cylinders can be made arbitrarily light
  have hsmall : ∀ (S : ℕ → α) (ε : ℝ≥0∞), 0 < ε →
      ∃ m, nuE μ.ν (seqPrefix S m) ^ a ≤ ε := by
    intro S ε hε
    have hlt : (1 - δ) ^ a < 1 := Real.rpow_lt_one (by linarith) (by linarith) ha
    have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (((1 - δ) ^ a) ^ m)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by linarith) a) hlt)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨m, le_trans ?_ hm.le⟩
    rw [nuE, ENNReal.ofReal_rpow_of_nonneg (μ.nonneg _) ha.le]
    apply ENNReal.ofReal_le_ofReal
    have h1 := (hdecay (seqPrefix S m)).2
    rw [seqPrefix_length] at h1
    calc μ.ν (seqPrefix S m) ^ a ≤ ((1 - δ) ^ m) ^ a :=
          Real.rpow_le_rpow (μ.nonneg _) h1 ha.le
      _ = ((1 - δ) ^ a) ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            ← Real.rpow_mul (by linarith), mul_comm]
  -- choose a word for each covering set
  let ε : ℕ → ℕ → ℝ≥0∞ := fun k n => (2⁻¹ : ℝ≥0∞) ^ k * (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  have hεpos : ∀ k n, 0 < ε k n := fun k n =>
    ENNReal.mul_pos (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k).ne'
      (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _).ne'
  let cost : Option (List α) → ℝ≥0∞ := fun o => o.elim 0 fun w => nuE μ.ν w ^ a
  have hword : ∀ k n, ∃ o : Option (List α), t k n ⊆ o.elim ∅ μ.nuCyl ∧
      cost o ≤ (⨆ (_ : (t k n).Nonempty), Metric.ediam (t k n) ^ a) + ε k n := by
    intro k n
    by_cases hnt : (t k n).Nontrivial
    · obtain ⟨w, hw, hwd⟩ := μ.exists_cyl_of_nontrivial _ hnt
      refine ⟨some w, hw, le_trans ?_ le_self_add⟩
      exact le_iSup_of_le hnt.nonempty (ENNReal.rpow_le_rpow hwd ha.le)
    · by_cases hne : (t k n).Nonempty
      · obtain ⟨S, hS⟩ := hne
        obtain ⟨m, hm⟩ := hsmall S (ε k n) (hεpos k n)
        refine ⟨some (seqPrefix S m), ?_, hm.trans le_add_self⟩
        intro T hT
        have hTS : T = S := (Set.not_nontrivial_iff.mp hnt) hT hS
        subst hTS
        exact congrArg (seqPrefix (T : ℕ → α)) (seqPrefix_length (T : ℕ → α) m)
      · refine ⟨none, ?_, by simp [cost]⟩
        rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact le_rfl
  choose o ho hoc using hword
  -- level and total mass bounds
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n = 2 := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hεsum : ∀ k, ∑' n, ε k n = (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    simp only [ε, pow_succ, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hgeom]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  set c : ℕ → ℝ≥0∞ := fun k => 2 * (2⁻¹ : ℝ≥0∞) ^ k with hc
  have hlevel : ∀ k, ∑' n, cost (o k n) ≤ c k := by
    intro k
    calc ∑' n, cost (o k n)
        ≤ ∑' n, ((⨆ (_ : (t k n).Nonempty), Metric.ediam (t k n) ^ a) + ε k n) :=
          ENNReal.tsum_le_tsum (hoc k)
      _ = (∑' n, ⨆ (_ : (t k n).Nonempty), Metric.ediam (t k n) ^ a) + ∑' n, ε k n :=
          ENNReal.tsum_add
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k + (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [hεsum]; exact add_le_add_left (hcost k).le _
      _ = c k := by simp only [hc]; rw [two_mul]
  have hone : ∀ k n, cost (o k n) ≤ c k := fun k n =>
    (ENNReal.le_tsum (f := fun n => cost (o k n)) n).trans (hlevel k)
  have htotal : ∑' p : ℕ × ℕ, cost (o p.1 p.2) < ⊤ := by
    rw [ENNReal.tsum_prod (f := fun k n => cost (o k n))]
    calc ∑' k, ∑' n, cost (o k n) ≤ ∑' k, c k := ENNReal.tsum_le_tsum hlevel
      _ = 2 * 2 := by rw [hc, ENNReal.tsum_mul_left, hgeom]
      _ < ⊤ := by norm_num
  -- the mixture of branch masses
  obtain ⟨a0⟩ := (inferInstance : Nonempty α)
  let ext : List α → ℕ → α := fun w i => w.getD i a0
  let term : ℕ × ℕ → List α → ℝ≥0∞ := fun p u =>
    (o p.1 p.2).elim 0 fun w => nuE μ.ν w ^ a * branchInd (ext w) u
  let M : List α → ℝ≥0∞ := fun u => ∑' p, term p u
  have hMchild : ∀ u, ∑ b, M (u ++ [b]) = M u := by
    intro u
    simp only [M]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun p => ?_
    simp only [term]
    cases o p.1 p.2 with
    | none => simp
    | some w => simp only [Option.elim]; rw [← Finset.mul_sum, branchInd_children]
  have hMle : ∀ u, M u ≤ ∑' p : ℕ × ℕ, cost (o p.1 p.2) := by
    intro u
    refine ENNReal.tsum_le_tsum fun p => ?_
    simp only [term, cost]
    cases o p.1 p.2 with
    | none => simp
    | some w =>
      simp only [Option.elim]
      calc nuE μ.ν w ^ a * branchInd (ext w) u ≤ nuE μ.ν w ^ a * 1 :=
            mul_le_mul' le_rfl (branchInd_le_one _ _)
        _ = nuE μ.ν w ^ a := mul_one _
  have hMtop : ∀ u, M u ≠ ⊤ := fun u => ne_top_of_le_ne_top htotal.ne (hMle u)
  let d : List α → ℝ := fun u => (M u).toReal / μ.ν u ^ s
  have hνs : ∀ u, 0 < μ.ν u ^ s := fun u => Real.rpow_pos_of_pos (μ.pos u) s
  refine ⟨hs0, d, ⟨fun u => div_nonneg ENNReal.toReal_nonneg (hνs u).le, fun u => ?_⟩, ?_⟩
  · simp only [d, div_mul_cancel₀ _ (hνs _).ne']
    rw [← ENNReal.toReal_sum (fun b _ => hMtop _), hMchild]
  -- success
  intro S hS B N
  set M0 : ℝ := max B 1 with hM0
  have hM0pos : 0 < M0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set γ : ℝ := (s - a) / a with hγ
  have hγpos : 0 < γ := div_pos (by linarith) ha
  set T : ℝ := min (((δ ^ N) ^ a) / 2) (M0 ^ (-γ⁻¹)) with hT
  have hδN : 0 < (δ ^ N) ^ a := Real.rpow_pos_of_pos (pow_pos hδ N) a
  have hTpos : 0 < T := lt_min (by linarith) (Real.rpow_pos_of_pos hM0pos _)
  have hcR : Tendsto (fun k : ℕ => 2 * (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).const_mul 2
    simpa using this
  obtain ⟨k, hk⟩ := (hcR.eventually (gt_mem_nhds hTpos)).exists
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ht k hS)
  have hon := ho k n hn
  cases hw : o k n with
  | none => rw [hw] at hon; exact absurd hon (Set.notMem_empty _)
  | some w =>
    rw [hw] at hon
    have hpre : seqPrefix S w.length = w := hon
    have hcostw : nuE μ.ν w ^ a ≤ c k := by simpa [cost, hw] using hone k n
    have hck : c k = ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) := by
      rw [hc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    have hνa : μ.ν w ^ a ≤ T := by
      rw [hck, nuE, ENNReal.ofReal_rpow_of_nonneg (μ.nonneg _) ha.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcostw
      exact hcostw.trans hk.le
    have hlen : N ≤ w.length := by
      by_contra hlt
      push Not at hlt
      have h1 : δ ^ N ≤ μ.ν w :=
        (pow_le_pow_of_le_one hδ.le hδ1.le hlt.le).trans (hdecay w).1
      have h2 : (δ ^ N) ^ a ≤ μ.ν w ^ a := Real.rpow_le_rpow (pow_pos hδ N).le h1 ha.le
      have h3 : T ≤ ((δ ^ N) ^ a) / 2 := min_le_left _ _
      linarith
    refine ⟨w.length, hlen, ?_⟩
    rw [hpre]
    -- capital lower bound
    have hMw : ENNReal.ofReal (μ.ν w ^ a) ≤ M w := by
      have : term (k, n) w = nuE μ.ν w ^ a := by
        simp only [term, hw, Option.elim]
        rw [branchInd, ite_eq_left_of_eq_true _ _ (eq_true (seqPrefix_extend a0 w)), mul_one]
      rw [← ENNReal.ofReal_rpow_of_nonneg (μ.nonneg _) ha.le]
      exact this ▸ ENNReal.le_tsum (f := fun p => term p w) (k, n)
    have hdw : μ.ν w ^ (a - s) ≤ d w := by
      rw [Real.rpow_sub (μ.pos w)]
      exact div_le_div_of_nonneg_right
        ((ENNReal.ofReal_le_iff_le_toReal (hMtop w)).mp hMw) (hνs w).le
    have hνw : μ.ν w ≤ T ^ a⁻¹ := by
      calc μ.ν w = (μ.ν w ^ a) ^ a⁻¹ := (Real.rpow_rpow_inv (μ.nonneg w) ha.ne').symm
        _ ≤ T ^ a⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg (μ.nonneg w) a) hνa
            (inv_nonneg.mpr ha.le)
    have hTle : T ≤ M0 ^ (-γ⁻¹) := min_le_right _ _
    have hexp : a⁻¹ * (a - s) = -γ := by rw [hγ]; field_simp; ring
    calc B ≤ M0 := le_max_left _ _
      _ = (M0 ^ (-γ⁻¹)) ^ (-γ) := by
          rw [← Real.rpow_mul hM0pos.le]
          field_simp
          simp
      _ ≤ T ^ (-γ) := Real.rpow_le_rpow_of_nonpos hTpos hTle (by linarith)
      _ = (T ^ a⁻¹) ^ (a - s) := by rw [← Real.rpow_mul hTpos.le, hexp]
      _ ≤ μ.ν w ^ (a - s) :=
          Real.rpow_le_rpow_of_nonpos (μ.pos w) hνw (by linarith)
      _ ≤ d w := hdw

/-- `inf G^ν(X) ≤ dim^ν_H(X)`. -/
theorem nuGaleDim_le_dimH [Nontrivial α] (X : Set (NuSpace μ)) :
    nuGaleDim μ.ν X ≤ dimH X := by
  refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
  rcases eq_top_or_lt_top q with rfl | hlt
  · exact le_top
  have hq' : dimH X < ENNReal.ofReal q.toReal := by rwa [ENNReal.ofReal_toReal hlt.ne]
  calc nuGaleDim μ.ν X ≤ ENNReal.ofReal q.toReal :=
        iInf₂_le _ (μ.mem_nuGaleSet_of_dimH_lt X hq')
    _ = q := ENNReal.ofReal_toReal hlt.ne

/-- **Lutz–Mayordomo, Theorem 3.6, (3.4).** For a strongly positive
probability measure `ν` on `Σ^∞` (`|Σ| ≥ 2`) and every `X ⊆ Σ^∞`,
`dim^ν_H(X) = inf G^ν(X) = inf Ĝ^ν(X)`, where `dim^ν_H` is Hausdorff
dimension in the metric `ρ_ν`. -/
theorem lutzMayordomo_theorem3_6_hausdorff [Nontrivial α] (X : Set (NuSpace μ)) :
    dimH X = nuGaleDim μ.ν X ∧ dimH X = nuSupergaleDim μ.ν X := by
  have h1 := μ.dimH_le_nuSupergaleDim X
  have h2 := nuSupergaleDim_le_nuGaleDim μ.ν X
  have h3 := μ.nuGaleDim_le_dimH X
  exact ⟨le_antisymm (h1.trans h2) h3, le_antisymm h1 (h2.trans h3)⟩

end StronglyPositiveMeasure

end LutzMayordomo
end Kolmogorov
