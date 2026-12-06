/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A common stage for the singleton budget

Finite stage reports in an increasing window may be admitted only after the
reports on the whole completed prefix have been checked for consistency.
This file shows why the singleton budget then survives pointwise maximization,
finite-cover envelopes bounded by those singleton values, and the external
stage supremum.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators ENNReal

section

variable {Q : Type*} [DecidableEq Q]

/-- A candidate prefix checks the empty-set value, normalized output range,
and both stage and finite-set monotonicity on every completed table entry. -/
def ConsistentStagePrefix (window : ℕ → Finset Q)
    (report : ℕ → Finset Q → ℝ≥0∞) (u : ℕ) : Prop :=
  (∀ s ≤ u, report s ∅ = 0) ∧
  (∀ s ≤ u, ∀ A ⊆ window u, report s A ≤ 1) ∧
  ∀ s ≤ u, ∀ t ≤ u, s ≤ t →
    ∀ A ⊆ window u, ∀ B ⊆ window u, A ⊆ B → report s A ≤ report t B

/-- The upper envelope of reports from accepted candidate stages, restricted
at each stage to its own observation window. An empty gate gives value zero. -/
noncomputable def acceptedStageEnvelope (window : ℕ → Finset Q)
    (report : ℕ → Finset Q → ℝ≥0∞) (gate : Finset ℕ) (A : Finset Q) : ℝ≥0∞ :=
  ⨆ s : {s // s ∈ gate}, report s.1 (A ∩ window s.1)

variable {window : ℕ → Finset Q} {report : ℕ → Finset Q → ℝ≥0∞}

/-- Enlarging the gate cannot decrease the accepted envelope. -/
theorem acceptedStageEnvelope_mono_gate (A : Finset Q) :
    Monotone (fun gate : Finset ℕ => acceptedStageEnvelope window report gate A) := by
  intro gate₁ gate₂ h
  apply iSup_le
  intro s
  exact le_iSup (fun z : {z // z ∈ gate₂} => report z.1 (A ∩ window z.1))
    ⟨s.1, h s.2⟩

/-- On a nonempty admissible gate all pointwise maxima occur at one common
stage, namely the largest accepted stage. -/
theorem acceptedStageEnvelope_eq_max {gate : Finset ℕ} (hg : gate.Nonempty)
    (hw : Monotone window) (hc : ∀ s ∈ gate, ConsistentStagePrefix window report s)
    (A : Finset Q) :
    acceptedStageEnvelope window report gate A =
      report (gate.max' hg) (A ∩ window (gate.max' hg)) := by
  have hm : gate.max' hg ∈ gate := gate.max'_mem hg
  apply le_antisymm
  · apply iSup_le
    intro s
    have hsm : s.1 ≤ gate.max' hg := gate.le_max' s.1 s.2
    apply (hc _ hm).2.2 s.1 hsm (gate.max' hg) le_rfl hsm
    · exact Finset.inter_subset_right.trans (hw hsm)
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_inter (by rfl) (hw hsm)
  · exact le_iSup (fun z : {z // z ∈ gate} => report z.1 (A ∩ window z.1))
      ⟨gate.max' hg, hm⟩

/-- The accepted envelope is normalized, including on an empty gate. -/
theorem acceptedStageEnvelope_le_one (gate : Finset ℕ)
    (hc : ∀ s ∈ gate, ConsistentStagePrefix window report s) (A : Finset Q) :
    acceptedStageEnvelope window report gate A ≤ 1 := by
  apply iSup_le
  intro s
  exact (hc _ s.2).2.1 _ le_rfl _ Finset.inter_subset_right

/-- A per-report singleton budget survives pointwise maximization over
admissible candidates. The bound holds on any finite test set. -/
theorem acceptedStageEnvelope_singleton_budget (gate : Finset ℕ) (b : ℝ≥0∞)
    (hw : Monotone window) (hc : ∀ s ∈ gate, ConsistentStagePrefix window report s)
    (hb : ∀ s ∈ gate, ∑ q ∈ window s, report s {q} ≤ b) (A : Finset Q) :
    ∑ q ∈ A, acceptedStageEnvelope window report gate {q} ≤ b := by
  classical
  by_cases hg : gate.Nonempty
  · let u := gate.max' hg
    have hu : u ∈ gate := gate.max'_mem hg
    have hsum : ∑ q ∈ A, report u ({q} ∩ window u) =
        ∑ q ∈ A ∩ window u, report u {q} := by
      have hf : A ∩ window u = A.filter (fun q => q ∈ window u) := by
        ext q
        simp
      rw [hf, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : q ∈ window u
      · rw [ite_eq_left hq, Finset.singleton_inter_of_mem hq]
      · rw [ite_eq_right hq, Finset.singleton_inter_of_notMem hq, (hc u hu).1 u le_rfl]
    calc
      _ = ∑ q ∈ A, report u ({q} ∩ window u) := by
        apply Finset.sum_congr rfl
        intro q _
        exact acceptedStageEnvelope_eq_max hg hw hc {q}
      _ = ∑ q ∈ A ∩ window u, report u {q} := hsum
      _ ≤ ∑ q ∈ window u, report u {q} :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ => zero_le)
      _ ≤ b := hb u hu
  · have he : gate = ∅ := Finset.not_nonempty_iff_eq_empty.mp hg
    subst gate
    simp [acceptedStageEnvelope]

/-- Any increasing family of singleton approximations bounded by the
validated stage envelope has total limiting singleton mass at most the
original per-report budget. -/
theorem tsum_iSup_le_of_acceptedStageEnvelope
    (gate : ℕ → Finset ℕ) (b : ℝ≥0∞) (hw : Monotone window)
    (hc : ∀ t s, s ∈ gate t → ConsistentStagePrefix window report s)
    (hb : ∀ t s, s ∈ gate t → ∑ q ∈ window s, report s {q} ≤ b)
    (a : Q → ℕ → ℝ≥0∞) (ha : ∀ q, Monotone (a q))
    (hle : ∀ q t, a q t ≤ acceptedStageEnvelope window report (gate t) {q}) :
    (∑' q, ⨆ t, a q t) ≤ b := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun A => ?_
  rw [ENNReal.finsetSum_iSup_of_monotone ha]
  refine iSup_le fun t => ?_
  exact (Finset.sum_le_sum (fun q _ => hle q t)).trans
    (acceptedStageEnvelope_singleton_budget (gate t) b hw (hc t) (hb t) A)

end

end Kolmogorov.PointToSet
