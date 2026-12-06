/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchRecords

/-!
# Orponen–Shmerkin, Proposition 8.1: from disjoint intervals to a block decomposition

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, proof of Proposition 8.1 (text l. 2021–2085).

A finite family `W` of pairwise non-overlapping integer intervals in `[0, m]`, each carrying a
slope `σ_w` for which the branching function `f` is structured on the interval
(`OSGoodInterval`), is completed by the gaps between consecutive intervals and at the two ends to a
partition `0 = e 0 < e 1 < … < e n = m` of `[0, m]`. The structured blocks `S` are the intervals of
`W`; every other block is bad. No two bad blocks are adjacent, the bad blocks have total length at
most the uncovered length, and `f m - f 0` is bounded by the structured gains plus twice the bad
length.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- On `[a, b]` the integer function `f` lies above the line of slope `σ` through `(a, f a)` up to
`θ (b - a)`, gains at most `(σ + θ)(b - a)`, and is within `θ (b - a)` of that line when
`σ > s`; the slope satisfies `s ≤ σ ≤ 2`. -/
def OSGoodInterval (f : ℕ → ℝ) (s θ σ : ℝ) (a b : ℕ) : Prop :=
  s ≤ σ ∧ σ ≤ 2 ∧
  (∀ x : ℕ, a ≤ x → x ≤ b → f a + σ * ((x : ℝ) - a) - θ * ((b : ℝ) - a) ≤ f x) ∧
  f b - f a ≤ (σ + θ) * ((b : ℝ) - a) ∧
  (s < σ → ∀ x : ℕ, a ≤ x → x ≤ b →
    |f x - f a - σ * ((x : ℝ) - a)| ≤ θ * ((b : ℝ) - a))

/-- A function with increments at most `2` gains at most twice the length. -/
theorem os_gain_le {f : ℕ → ℝ} {m : ℕ} (hinc : ∀ i < m, f (i + 1) - f i ≤ 2) {a b : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) : f b - f a ≤ 2 * ((b : ℝ) - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih (by omega)
    have h2 := hinc b (by omega)
    push_cast
    linarith

/-- **Blocks from intervals.** -/
theorem os_blocks_of_intervals {f : ℕ → ℝ} {m : ℕ} {s θ L B : ℝ} (hs2 : s ≤ 2)
    (hinc : ∀ i < m, f (i + 1) - f i ≤ 2)
    (W : Finset (ℕ × ℕ)) (σf : ℕ × ℕ → ℝ)
    (hW : ∀ w ∈ W, w.1 < w.2 ∧ w.2 ≤ m ∧ L ≤ (w.2 : ℝ) - w.1 ∧
      OSGoodInterval f s θ (σf w) w.1 w.2)
    (hdisj : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1)
    (hcover : (m : ℝ) - ∑ w ∈ W, ((w.2 : ℝ) - w.1) ≤ B) :
    ∃ (n : ℕ) (e : ℕ → ℕ) (S : Finset ℕ) (σ : ℕ → ℝ),
      e 0 = 0 ∧ e n = m ∧ (∀ j < n, e j < e (j + 1)) ∧ S ⊆ range n ∧
      (∀ j < n, s ≤ σ j ∧ σ j ≤ 2) ∧
      (∀ j ∈ S, L ≤ (e (j + 1) : ℝ) - e j ∧ OSGoodInterval f s θ (σ j) (e j) (e (j + 1))) ∧
      ∑ j ∈ range n \ S, ((e (j + 1) : ℝ) - e j) ≤ B ∧
      f m - f 0 ≤ ∑ j ∈ S, (σ j + θ) * ((e (j + 1) : ℝ) - e j) + 2 * B ∧
      (∀ j, j + 1 < n → j ∉ S → j + 1 ∈ S) := by
  classical
  have hW12 : ∀ w ∈ W, w.1 < w.2 ∧ w.2 ≤ m := fun w hw => ⟨(hW w hw).1, (hW w hw).2.1⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset ℕ,
      E = insert 0 (insert m (W.image Prod.fst ∪ W.image Prod.snd)) := ⟨_, rfl⟩
  have hmemE : ∀ x, x ∈ E ↔ x = 0 ∨ x = m ∨ (∃ w ∈ W, w.1 = x) ∨ (∃ w ∈ W, w.2 = x) := by
    intro x
    rw [hE]
    simp only [mem_insert, mem_union, mem_image]
  have hE0 : 0 ∈ E := (hmemE 0).2 (Or.inl rfl)
  have hEm : m ∈ E := (hmemE m).2 (Or.inr (Or.inl rfl))
  have hw1E : ∀ w ∈ W, w.1 ∈ E := fun w hw =>
    (hmemE _).2 (Or.inr (Or.inr (Or.inl ⟨w, hw, rfl⟩)))
  have hw2E : ∀ w ∈ W, w.2 ∈ E := fun w hw =>
    (hmemE _).2 (Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩)))
  have hEle : ∀ x ∈ E, x ≤ m := by
    intro x hx
    rcases (hmemE x).1 hx with h | h | ⟨w, hw, h⟩ | ⟨w, hw, h⟩
    · omega
    · omega
    · have := hW12 w hw
      omega
    · have := hW12 w hw
      omega
  obtain ⟨n, e, -, he0, hen, hmono, heE, hnext, hEex⟩ := os_finset_seq E m hE0 hEm hEle
  have hstep : ∀ j < n, e j < e (j + 1) := fun j hj => hmono j (j + 1) (by omega) (by omega)
  have hinj : ∀ a b, a ≤ n → b ≤ n → e a = e b → a = b := by
    intro a b ha hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono a b h hb
      omega
    · have := hmono b a h ha
      omega
  have hem : ∀ j, j ≤ n → e j ≤ m := by
    intro j hj
    rcases hj.eq_or_lt with h | h
    · rw [h, hen]
    · have := hmono j n h le_rfl
      omega
  have hgap : ∀ w ∈ W, ∀ y ∈ E, ¬ (w.1 < y ∧ y < w.2) := by
    intro w hw y hy hy'
    have hw12 := hW12 w hw
    rcases (hmemE y).1 hy with h | h | ⟨v, hv, h⟩ | ⟨v, hv, h⟩
    · omega
    · omega
    · have hv12 := hW12 v hv
      by_cases hvw : v = w
      · subst hvw
        omega
      · rcases hdisj v hv w hw hvw with h' | h' <;> omega
    · have hv12 := hW12 v hv
      by_cases hvw : v = w
      · subst hvw
        omega
      · rcases hdisj v hv w hw hvw with h' | h' <;> omega
  have hblock : ∀ w ∈ W, ∃ j, j < n ∧ e j = w.1 ∧ e (j + 1) = w.2 := by
    intro w hw
    have hw12 := hW12 w hw
    obtain ⟨j, hjn, hj⟩ := hEex w.1 (hw1E w hw)
    have hlt : j < n := by
      rcases Nat.lt_or_ge j n with h | h
      · exact h
      · have hjn' : j = n := le_antisymm hjn h
        rw [hjn'] at hj
        omega
    refine ⟨j, hlt, hj, le_antisymm ?_ ?_⟩
    · exact hnext j hlt w.2 (hw2E w hw) (by omega)
    · by_contra hc
      have hc' := not_le.mp hc
      have hs := hstep j hlt
      exact hgap w hw (e (j + 1)) (heE (j + 1) (by omega)) ⟨by omega, hc'⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (range n).filter fun j => (e j, e (j + 1)) ∈ W :=
    ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun j =>
      if (e j, e (j + 1)) ∈ W then σf (e j, e (j + 1)) else s := ⟨_, rfl⟩
  have hSmem : ∀ j, j ∈ S ↔ j < n ∧ (e j, e (j + 1)) ∈ W := by
    intro j
    rw [hS]
    simp only [mem_filter, mem_range]
  have hSsub : S ⊆ range n := by
    rw [hS]
    exact filter_subset _ _
  have hσW : ∀ j, (e j, e (j + 1)) ∈ W → σ j = σf (e j, e (j + 1)) := by
    intro j h
    simp only [hσ, h, ↓reduceIte]
  have hσN : ∀ j, (e j, e (j + 1)) ∉ W → σ j = s := by
    intro j h
    simp only [hσ, h, ↓reduceIte]
  have hsumS : ∑ j ∈ S, ((e (j + 1) : ℝ) - e j) = ∑ w ∈ W, ((w.2 : ℝ) - w.1) := by
    refine sum_bij (fun j _ => (e j, e (j + 1))) ?_ ?_ ?_ ?_
    · intro j hj
      exact ((hSmem j).1 hj).2
    · intro a ha b hb hab
      have ha' := ((hSmem a).1 ha).1
      have hb' := ((hSmem b).1 hb).1
      exact hinj a b ha'.le hb'.le (Prod.mk.inj hab).1
    · intro w hw
      obtain ⟨j, hjn, h1, h2⟩ := hblock w hw
      have hp : (e j, e (j + 1)) = w := Prod.ext h1 h2
      exact ⟨j, (hSmem j).2 ⟨hjn, by rw [hp]; exact hw⟩, hp⟩
    · intro j _
      rfl
  have hsumAll : ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) = m := by
    rw [sum_range_sub (fun i => (e i : ℝ)) n, hen, he0]
    push_cast
    ring
  have hsdiff : ∑ j ∈ range n \ S, ((e (j + 1) : ℝ) - e j) +
      ∑ j ∈ S, ((e (j + 1) : ℝ) - e j) = ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) :=
    sum_sdiff hSsub
  have hnotS : ∑ j ∈ range n \ S, ((e (j + 1) : ℝ) - e j) ≤ B := by
    linarith
  have hgainAll : f m - f 0 = ∑ j ∈ range n, (f (e (j + 1)) - f (e j)) := by
    rw [sum_range_sub (fun i => f (e i)) n, hen, he0]
  have hsplit : ∑ j ∈ range n \ S, (f (e (j + 1)) - f (e j)) +
      ∑ j ∈ S, (f (e (j + 1)) - f (e j)) = ∑ j ∈ range n, (f (e (j + 1)) - f (e j)) :=
    sum_sdiff hSsub
  have hS_le : ∑ j ∈ S, (f (e (j + 1)) - f (e j)) ≤
      ∑ j ∈ S, (σ j + θ) * ((e (j + 1) : ℝ) - e j) := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hjn, hjW⟩ := (hSmem j).1 hj
    rw [hσW j hjW]
    obtain ⟨-, -, -, hG⟩ := hW _ hjW
    obtain ⟨-, -, -, hgain, -⟩ := hG
    exact hgain
  have hN_le : ∑ j ∈ range n \ S, (f (e (j + 1)) - f (e j)) ≤
      ∑ j ∈ range n \ S, 2 * ((e (j + 1) : ℝ) - e j) := by
    refine sum_le_sum fun j hj => ?_
    have hjn := mem_range.mp (mem_sdiff.mp hj).1
    exact os_gain_le hinc (hstep j hjn).le (hem (j + 1) (by omega))
  rw [← mul_sum] at hN_le
  refine ⟨n, e, S, σ, he0, hen, hstep, hSsub, ?_, ?_, hnotS, ?_, ?_⟩
  · intro j _
    by_cases h : (e j, e (j + 1)) ∈ W
    · rw [hσW j h]
      obtain ⟨-, -, -, hG⟩ := hW _ h
      obtain ⟨h1, h2, -⟩ := hG
      exact ⟨h1, h2⟩
    · rw [hσN j h]
      exact ⟨le_rfl, hs2⟩
  · intro j hj
    obtain ⟨hjn, hjW⟩ := (hSmem j).1 hj
    rw [hσW j hjW]
    obtain ⟨-, -, hL, hG⟩ := hW _ hjW
    exact ⟨hL, hG⟩
  · linarith
  · intro j hj1 hjS
    have hs := hstep j (by omega)
    have hx0 : 0 < e (j + 1) := by omega
    have hxm : e (j + 1) < m := by
      have := hmono (j + 1) n hj1 le_rfl
      omega
    rcases (hmemE (e (j + 1))).1 (heE (j + 1) (by omega)) with h | h | ⟨v, hv, h⟩ | ⟨v, hv, h⟩
    · omega
    · omega
    · obtain ⟨j', hj'n, h1, h2⟩ := hblock v hv
      have hjj : j' = j + 1 := hinj j' (j + 1) hj'n.le (by omega) (by omega)
      rw [hjj] at h1 h2
      have hp : (e (j + 1), e (j + 1 + 1)) = v := Prod.ext h1 h2
      exact (hSmem _).2 ⟨hj1, by rw [hp]; exact hv⟩
    · exfalso
      obtain ⟨j', hj'n, h1, h2⟩ := hblock v hv
      have hjj : j' + 1 = j + 1 := hinj _ _ (by omega) (by omega) (by omega)
      have hj'j : j' = j := by omega
      rw [hj'j] at h1 h2
      have hp : (e j, e (j + 1)) = v := Prod.ext h1 h2
      exact hjS ((hSmem _).2 ⟨by omega, by rw [hp]; exact hv⟩)

end

end Kolmogorov.PointToSet
