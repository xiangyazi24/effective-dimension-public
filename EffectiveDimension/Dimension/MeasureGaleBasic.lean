/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.MeasureKraft

/-!
# Strongly positive measures on `Σ^∞` and the metric `ρ_ν`

Lutz–Mayordomo, *Dimensions of points in self-similar fractals*, Section 3.
A probability measure `ν` on `Σ^∞` (given by its cylinder values on `Σ*`)
is strongly positive if some `δ > 0` has `ν(wa) > δ ν(w)` for all `w, a`.
The metric is `ρ_ν(S, T) = inf {ν(w) | w ⊑ S and w ⊑ T}`; for `S ≠ T` it is
`ν` of the longest common prefix.  `dim^ν_H(X)` is the Hausdorff dimension of
`X` in `(Σ^∞, ρ_ν)`, i.e. Mathlib's `dimH` on the type `NuSpace μ`.
-/

open scoped ENNReal BigOperators

namespace Kolmogorov
namespace LutzMayordomo

section Prefix

variable {α : Type*}

/-- `S[0..n-1]`. -/
def seqPrefix (S : ℕ → α) (n : ℕ) : List α := (List.range n).map S

@[simp] theorem seqPrefix_length (S : ℕ → α) (n : ℕ) : (seqPrefix S n).length = n := by
  simp [seqPrefix]

theorem seqPrefix_succ (S : ℕ → α) (n : ℕ) :
    seqPrefix S (n + 1) = seqPrefix S n ++ [S n] := by
  simp [seqPrefix, List.range_succ]

@[simp] theorem seqPrefix_zero (S : ℕ → α) : seqPrefix S 0 = [] := rfl

theorem seqPrefix_take (S : ℕ → α) {m n : ℕ} (h : m ≤ n) :
    (seqPrefix S n).take m = seqPrefix S m := by
  simp only [seqPrefix]; rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem seqPrefix_prefix (S : ℕ → α) {m n : ℕ} (h : m ≤ n) :
    seqPrefix S m <+: seqPrefix S n := by
  rw [← seqPrefix_take S h]; exact List.take_prefix _ _

theorem eq_seqPrefix_of_prefix {S : ℕ → α} {n : ℕ} {v : List α}
    (h : v <+: seqPrefix S n) : v = seqPrefix S v.length := by
  have hl : v.length ≤ n := by simpa using h.length_le
  rw [List.prefix_iff_eq_take.mp h, seqPrefix_take S hl]
  simp

theorem seqPrefix_eq_iff {S T : ℕ → α} {k : ℕ} :
    seqPrefix S k = seqPrefix T k ↔ ∀ i < k, S i = T i := by
  constructor
  · intro h i hi
    have := congrArg (fun l : List α => l[i]?) h
    simpa [seqPrefix, List.getElem?_map, List.getElem?_range hi] using this
  · intro h
    simp only [seqPrefix]
    apply List.map_congr_left
    intro i hi
    exact h i (List.mem_range.mp hi)

/-- The cylinder `C_w = {S | w ⊑ S}`. -/
def cyl (w : List α) : Set (ℕ → α) := {S | seqPrefix S w.length = w}

end Prefix

variable {α : Type*} [Fintype α]

/-- Strong positivity (Lutz–Mayordomo, Section 3). -/
def IsStronglyPositive (ν : List α → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ w a, δ * ν w < ν (w ++ [a])

/-- A strongly positive probability measure on `Σ^∞`, bundled so that the
metric `ρ_ν` can be an instance. -/
structure StronglyPositiveMeasure (α : Type*) [Fintype α] where
  ν : List α → ℝ
  isProb : IsWordProbabilityMeasure ν
  strong : IsStronglyPositive ν

namespace StronglyPositiveMeasure

variable (μ : StronglyPositiveMeasure α)

theorem nonneg (w : List α) : 0 ≤ μ.ν w := (μ.isProb.1 w).1

theorem root : μ.ν [] = 1 := μ.isProb.2.1

theorem child_le (w : List α) (a : α) : μ.ν (w ++ [a]) ≤ μ.ν w := by
  rw [μ.isProb.2.2 w]
  exact Finset.single_le_sum (fun b _ => μ.nonneg (w ++ [b])) (Finset.mem_univ a)

theorem pos (w : List α) : 0 < μ.ν w := by
  obtain ⟨δ, hδ, h⟩ := μ.strong
  induction w using List.reverseRecOn with
  | nil => rw [μ.root]; norm_num
  | append_singleton w a ih => exact lt_of_le_of_lt (mul_pos hδ ih).le (h w a)

theorem append_le (u v : List α) : μ.ν (u ++ v) ≤ μ.ν u := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v a ih =>
    rw [← List.append_assoc]; exact (μ.child_le _ a).trans ih

theorem le_of_prefix {u v : List α} (h : u <+: v) : μ.ν v ≤ μ.ν u := by
  obtain ⟨t, rfl⟩ := h; exact μ.append_le u t

theorem seqPrefix_anti (S : ℕ → α) {m n : ℕ} (h : m ≤ n) :
    μ.ν (seqPrefix S n) ≤ μ.ν (seqPrefix S m) :=
  μ.le_of_prefix (seqPrefix_prefix S h)

/-- A uniform decay rate `1 - δ` with `0 < δ < 1`. -/
theorem exists_decay [Nontrivial α] :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ w, δ ^ w.length ≤ μ.ν w ∧ μ.ν w ≤ (1 - δ) ^ w.length := by
  obtain ⟨δ, hδ, h⟩ := μ.strong
  have hsplit : ∀ w (a : α), μ.ν (w ++ [a]) ≤ (1 - δ) * μ.ν w := by
    intro w a
    obtain ⟨b, hb⟩ := exists_ne a
    have hsum : μ.ν (w ++ [a]) + μ.ν (w ++ [b]) ≤ μ.ν w := by
      classical
      rw [μ.isProb.2.2 w, ← Finset.sum_pair (f := fun c => μ.ν (w ++ [c])) hb.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun c _ _ => μ.nonneg _)
    have := h w b
    linarith
  have hδ1 : δ < 1 := by
    obtain ⟨a⟩ := (inferInstance : Nonempty α)
    have h1 := hsplit [] a
    have h2 := h [] a
    simp only [List.nil_append, μ.root] at h1 h2
    linarith
  refine ⟨δ, hδ, hδ1, fun w => ?_⟩
  induction w using List.reverseRecOn with
  | nil => simp [μ.root]
  | append_singleton w a ih =>
    simp only [List.length_append, List.length_singleton, pow_succ]
    constructor
    · nlinarith [h w a, ih.1, pow_pos hδ w.length]
    · nlinarith [hsplit w a, ih.2]

end StronglyPositiveMeasure

/-- The extended-real cylinder weight. -/
noncomputable def nuE (ν : List α → ℝ) (w : List α) : ℝ≥0∞ := ENNReal.ofReal (ν w)

open Classical in
/-- `ρ_ν(S, T)`: `ν` of the longest common prefix, `0` on the diagonal. -/
noncomputable def nuDist (ν : List α → ℝ) (S T : ℕ → α) : ℝ≥0∞ :=
  if h : ∃ n, S n ≠ T n then nuE ν (seqPrefix S (Nat.find h)) else 0

/-- The space `Σ^∞` with the metric `ρ_ν`. -/
def NuSpace (_μ : StronglyPositiveMeasure α) : Type _ := ℕ → α

namespace StronglyPositiveMeasure

variable (μ : StronglyPositiveMeasure α)

theorem nuDist_le_of_agree {S T : ℕ → α} {k : ℕ} (h : ∀ i < k, S i = T i) :
    nuDist μ.ν S T ≤ nuE μ.ν (seqPrefix S k) := by
  classical
  unfold nuDist
  split_ifs with hd
  · have hk : k ≤ Nat.find hd := by
      by_contra hlt
      push Not at hlt
      exact Nat.find_spec hd (h _ hlt)
    exact ENNReal.ofReal_le_ofReal (μ.seqPrefix_anti S hk)
  · exact zero_le

theorem nuDist_eq {S T : ℕ → α} (hd : ∃ n, S n ≠ T n) :
    ∃ k, (∀ i < k, S i = T i) ∧ S k ≠ T k ∧ nuDist μ.ν S T = nuE μ.ν (seqPrefix S k) := by
  classical
  refine ⟨Nat.find hd, fun i hi => ?_, Nat.find_spec hd, by simp [nuDist, hd]⟩
  by_contra hne
  exact Nat.find_min hd hi hne

theorem nuDist_comm_le (S T : ℕ → α) : nuDist μ.ν S T ≤ nuDist μ.ν T S := by
  by_cases hd : ∃ n, T n ≠ S n
  · obtain ⟨k, hk, -, heq⟩ := μ.nuDist_eq hd
    rw [heq]
    have := μ.nuDist_le_of_agree (S := S) (T := T) (k := k) (fun i hi => (hk i hi).symm)
    rwa [(seqPrefix_eq_iff.mpr fun i hi => (hk i hi).symm : seqPrefix S k = seqPrefix T k)]
      at this
  · push Not at hd
    have : S = T := funext fun n => (hd n).symm
    subst this; exact le_rfl

noncomputable instance instEMetric : EMetricSpace (NuSpace μ) where
  edist := nuDist μ.ν
  edist_self S := by simp [nuDist]
  edist_comm S T := le_antisymm (μ.nuDist_comm_le S T) (μ.nuDist_comm_le T S)
  edist_triangle S T U := by
    by_cases hST : ∃ n, S n ≠ T n
    · by_cases hTU : ∃ n, T n ≠ U n
      · obtain ⟨k1, hk1, -, he1⟩ := μ.nuDist_eq hST
        obtain ⟨k2, hk2, -, he2⟩ := μ.nuDist_eq hTU
        rcases le_total k1 k2 with hle | hle
        · have : nuDist μ.ν S U ≤ nuE μ.ν (seqPrefix S k1) :=
            μ.nuDist_le_of_agree fun i hi => (hk1 i hi).trans (hk2 i (by omega))
          exact this.trans (he1 ▸ le_self_add)
        · have : nuDist μ.ν S U ≤ nuE μ.ν (seqPrefix S k2) :=
            μ.nuDist_le_of_agree fun i hi => (hk1 i (by omega)).trans (hk2 i hi)
          have hp : seqPrefix S k2 = seqPrefix T k2 :=
            seqPrefix_eq_iff.mpr fun i hi => hk1 i (by omega)
          rw [hp] at this
          exact this.trans (he2 ▸ le_add_self)
      · push Not at hTU
        have : T = U := funext hTU
        subst this; exact le_self_add
    · push Not at hST
      have : S = T := funext hST
      subst this; exact le_add_self
  eq_of_edist_eq_zero {S T} h := by
    by_contra hne
    have hd : ∃ n, S n ≠ T n := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    obtain ⟨k, -, -, heq⟩ := μ.nuDist_eq hd
    change nuDist μ.ν S T = 0 at h
    rw [heq, nuE, ENNReal.ofReal_eq_zero] at h
    exact absurd h (not_le.mpr (μ.pos _))

theorem edist_def (S T : NuSpace μ) : edist S T = nuDist μ.ν S T := rfl

/-- The cylinder `C_w` as a subset of `NuSpace μ`. -/
def nuCyl (w : List α) : Set (NuSpace μ) := cyl w

theorem mem_nuCyl {w : List α} {S : NuSpace μ} :
    S ∈ μ.nuCyl w ↔ seqPrefix (S : ℕ → α) w.length = w := Iff.rfl

/-- The diameter of a cylinder is at most its weight. -/
theorem ediam_cyl_le (w : List α) :
    Metric.ediam (μ.nuCyl w) ≤ nuE μ.ν w := by
  refine Metric.ediam_le fun (S : NuSpace μ) hS (T : NuSpace μ) hT => ?_
  rw [edist_def]
  have hST : seqPrefix S w.length = seqPrefix T w.length := hS.trans hT.symm
  have := μ.nuDist_le_of_agree (S := S) (T := T) (seqPrefix_eq_iff.mp hST)
  rwa [show seqPrefix S w.length = w from hS] at this

/-- Every set with two distinct points lies in a cylinder whose weight is at
most the set's diameter. -/
theorem exists_cyl_of_nontrivial (E : Set (NuSpace μ)) (hE : E.Nontrivial) :
    ∃ w : List α, E ⊆ μ.nuCyl w ∧ nuE μ.ν w ≤ Metric.ediam E := by
  classical
  obtain ⟨S, hS, T₀, hT₀, hne⟩ := hE
  -- the first index where some point of `E` leaves `S`
  have hex : ∃ n, ∃ T ∈ E, (T : ℕ → α) n ≠ (S : ℕ → α) n := by
    have hd : ∃ n, (T₀ : ℕ → α) n ≠ (S : ℕ → α) n := by
      by_contra hc; push Not at hc; exact hne (funext hc).symm
    obtain ⟨n, hn⟩ := hd
    exact ⟨n, T₀, hT₀, hn⟩
  let m := Nat.find hex
  obtain ⟨T, hT, hTm⟩ := Nat.find_spec hex
  refine ⟨seqPrefix S m, ?_, ?_⟩
  · intro U hU
    have hl : (seqPrefix (S : ℕ → α) m).length = m := seqPrefix_length _ _
    rw [mem_nuCyl, hl]
    apply seqPrefix_eq_iff.mpr
    intro i hi
    by_contra hc
    exact Nat.find_min hex hi ⟨U, hU, hc⟩
  · have hagree : ∀ i < m, (S : ℕ → α) i = (T : ℕ → α) i := by
      intro i hi
      by_contra hc
      exact Nat.find_min hex hi ⟨T, hT, fun h => hc h.symm⟩
    have hd : ∃ n, (S : ℕ → α) n ≠ (T : ℕ → α) n := ⟨m, fun h => hTm h.symm⟩
    obtain ⟨k, hk, hkne, heq⟩ := μ.nuDist_eq hd
    have hkm : k = m := by
      apply le_antisymm
      · by_contra h; push Not at h; exact hTm (hk m h).symm
      · by_contra h; push Not at h; exact hkne (hagree k h)
    calc nuE μ.ν (seqPrefix S m) = edist S T := by rw [edist_def, heq, hkm]
      _ ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem hS hT

end StronglyPositiveMeasure

end LutzMayordomo
end Kolmogorov
