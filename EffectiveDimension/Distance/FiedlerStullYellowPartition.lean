/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Fiedler–Stull (2309.11701), Proposition 23: an all-yellow partition

Write `φ(u) = K_u(y) - u`. If `φ(⌈u/2⌉) ≤ φ(u)` at every large `u` (which is
what `Dim(y) < 2 dim(y) - 1` gives), then the leftmost minimiser `m` of `φ` on
`[⌈b/2⌉, b]` is below `b`, so `[m, b]` is a yellow interval of ratio at most
two. Two such steps reach a point below `⌈b/2⌉`, and the slack `δ b` of the
pieces sums to `O(δ r)`.

The statement is about arbitrary functions `X` and `φ`; the yellow piece
estimate is the hypothesis `hY`.

Printed version: the paper takes `r_{i+1}` as the last intersection of `K_s(y)`
with the line of slope one through `(r_i/2, K_{r_i/2}(y))`, which needs an
intermediate value theorem for a step function; the leftmost minimiser avoids it.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- Leftmost minimiser of `φ` on `[h, b]`. -/
private theorem yellowPartition_leftmostMin (φ : ℕ → ℝ) {h b : ℕ} (hhb : h ≤ b) :
    ∃ m : ℕ, h ≤ m ∧ m ≤ b ∧ (∀ u, h ≤ u → u ≤ b → φ m ≤ φ u) ∧
      (∀ u, h ≤ u → u < m → φ m < φ u) := by
  classical
  obtain ⟨m₀, hm₀, hmin₀⟩ := (Finset.Icc h b).exists_min_image φ
    ⟨h, Finset.mem_Icc.mpr ⟨le_rfl, hhb⟩⟩
  let Q : ℕ → Prop := fun s => h ≤ s ∧ s ≤ b ∧ ∀ u, h ≤ u → u ≤ b → φ s ≤ φ u
  have hQ : ∃ s, Q s := ⟨m₀, (Finset.mem_Icc.mp hm₀).1, (Finset.mem_Icc.mp hm₀).2,
    fun u hu hu' => hmin₀ u (Finset.mem_Icc.mpr ⟨hu, hu'⟩)⟩
  obtain ⟨hm1, hm2, hm3⟩ := Nat.find_spec hQ
  refine ⟨Nat.find hQ, hm1, hm2, hm3, ?_⟩
  intro u hu hum
  have hnot : ¬ Q u := Nat.find_min hQ hum
  have hub : u ≤ b := (le_of_lt hum).trans hm2
  simp only [Q, not_and, not_forall, not_le] at hnot
  obtain ⟨v, hv, hv', hlt⟩ := hnot hu hub
  exact lt_of_le_of_lt (hm3 v hv hv') hlt

/-- A strict leftmost minimiser on `[⌈b/2⌉, b]` is below `b`. -/
private theorem yellowPartition_min_lt (φ : ℕ → ℝ) {b m : ℕ} (hb : 2 ≤ b)
    (hhalf : φ ((b + 1) / 2) ≤ φ b) (hmb : m ≤ b)
    (hstrict : ∀ u, (b + 1) / 2 ≤ u → u < m → φ m < φ u) : m < b := by
  rcases lt_or_eq_of_le hmb with h | h
  · exact h
  · subst h
    exact absurd hhalf (not_le.mpr (hstrict _ le_rfl (by omega)))

/-- Fiedler–Stull, Proposition 23, summation: with the yellow piece estimate
and `φ(⌈u/2⌉) ≤ φ(u)` above `L/2`, `X(b) ≤ D + Λ + φ(b) + 4 δ b` for every
`b ≤ r`. -/
theorem fiedlerStull_yellowPartition_sum (X φ : ℕ → ℝ) (r L : ℕ) (δ D Λ : ℝ)
    (hδ : 0 ≤ δ) (hL : 4 ≤ L)
    (hbase : ∀ u, u ≤ L → X u ≤ D)
    (hΛ : ∀ u, -Λ ≤ φ u)
    (hhalf : ∀ u, L ≤ 2 * u → φ ((u + 1) / 2) ≤ φ u)
    (hY : ∀ a b, L ≤ 2 * b → b ≤ r → 1 ≤ a → a < b → b ≤ 2 * a →
      (∀ s, a ≤ s → s ≤ b → φ a ≤ φ s) → X b ≤ X a + φ b - φ a + δ * b) :
    ∀ b, b ≤ r → X b ≤ D + Λ + φ b + 4 * δ * b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hbr
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  by_cases hsmall : b ≤ L
  · have := hbase b hsmall
    have := hΛ b
    nlinarith
  push Not at hsmall
  have hL2 : L ≤ 2 * b := by omega
  obtain ⟨m, hm1, hm2, hmmin, hmstrict⟩ :=
    yellowPartition_leftmostMin φ (h := (b + 1) / 2) (b := b) (by omega)
  have hmb : m < b := yellowPartition_min_lt φ (by omega) (hhalf b hL2) hm2 hmstrict
  have hyel : X b ≤ X m + φ b - φ m + δ * b :=
    hY m b hL2 hbr (by omega) hmb (by omega) (fun s hs hs' => hmmin s (by omega) hs')
  have hLm : L ≤ 2 * m := by omega
  obtain ⟨m', hm'1, hm'2, hm'min, hm'strict⟩ :=
    yellowPartition_leftmostMin φ (h := (m + 1) / 2) (b := m) (by omega)
  have hm'm : m' < m := yellowPartition_min_lt φ (by omega) (hhalf m hLm) hm'2 hm'strict
  have hm'h : m' < (b + 1) / 2 := by
    by_contra hge
    push Not at hge
    have h1 := hmstrict m' hge hm'm
    have h2 := hm'min m (by omega) le_rfl
    linarith
  have hyel' : X m ≤ X m' + φ m - φ m' + δ * m :=
    hY m' m hLm (hm2.trans hbr) (by omega) hm'm (by omega)
      (fun s hs hs' => hm'min s (by omega) hs')
  have hIH := ih m' (by omega) (by omega)
  have hmR : (m : ℝ) ≤ b := by exact_mod_cast hm2
  have hm'b : 2 * (m' : ℝ) ≤ b := by
    have : 2 * m' ≤ b := by omega
    exact_mod_cast this
  nlinarith

end

end Kolmogorov.PointToSet
