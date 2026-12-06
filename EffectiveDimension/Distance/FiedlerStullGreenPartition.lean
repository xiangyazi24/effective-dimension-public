/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Fiedler–Stull (2309.11701), §6: summing over yellow and long green intervals

This is the combinatorial core of Fiedler–Stull, Theorem 43. Write
`φ(u) = K_u(y) - u`. Starting from the right endpoint `b`, take the leftmost
minimiser `m` of `φ` on `[⌈b/2⌉, b]`.

* If `m < b`, then `[m, b]` is a yellow interval of ratio at most two.
* If `m = b`, let `a'` be the least `s` with `φ ≥ φ(b)` on `[s, b]`. Then
  `[a', b]` is teal and, because `φ(a' - 1) < φ(b)`, approximately green:
  `φ(a') ≤ φ(b) + jump`. Lemma 41 makes `a'` a fixed fraction of `b`.

Two such steps always reach a point at most `⌈b/2⌉`, so the slack `δ b` of the
pieces sums to `O(δ r)`. Yellow pieces pay `φ(b) - φ(a)`, green pieces pay
nothing beyond the slack, and the total is `φ(r)` up to the slack.

The statement is about arbitrary functions `X` and `φ`; the local estimates are
hypotheses (`hY` for yellow pieces, `hT` for teal pieces).

Printed version: the paper first takes all yellow intervals and then the green
step; both describe the same downward greedy partition.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- Leftmost minimiser of `φ` on `[h, b]`. -/
private theorem greenPartition_leftmostMin (φ : ℕ → ℝ) {h b : ℕ} (hhb : h ≤ b) :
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

/-- The green step from a strict leftmost minimiser: the least `a'` with
`φ ≥ φ(m)` on `[a', m]`. -/
private theorem greenPartition_greenStep (φ : ℕ → ℝ) {m : ℕ} (δ θ : ℝ)
    (hθ : 0 < θ) (hδθ : 2 * δ ≤ θ) (hm : 1 ≤ m)
    (hlow : θ * m ≤ φ m)
    (hup : ∀ u, u ≤ m → φ u ≤ u + δ * m)
    (hjump : ∀ u, u < m → φ (u + 1) ≤ φ u + δ * m)
    (hstrict : ∀ u, (m + 1) / 2 ≤ u → u < m → φ m < φ u) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ (m + 1) / 2 ∧ θ * m ≤ 2 * a ∧
      (∀ s, a ≤ s → s ≤ m → φ m ≤ φ s) ∧ φ a ≤ φ m + δ * m := by
  classical
  let P : ℕ → Prop := fun s => s ≤ m ∧ ∀ u, s ≤ u → u ≤ m → φ m ≤ φ u
  have hhalf : P ((m + 1) / 2) := by
    refine ⟨by omega, fun u hu hu' => ?_⟩
    rcases lt_or_eq_of_le hu' with h | h
    · exact (hstrict u hu h).le
    · rw [h]
  have hP : ∃ s, P s := ⟨_, hhalf⟩
  let a := Nat.find hP
  obtain ⟨ham, haφ⟩ : P a := Nat.find_spec hP
  have hah : a ≤ (m + 1) / 2 := Nat.find_min' hP hhalf
  -- Lemma 41: `a` is a fixed fraction of `m`.
  have hφa : φ m ≤ φ a := haφ a le_rfl ham
  have hupa := hup a ham
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hfrac : θ * m ≤ 2 * (a : ℝ) := by nlinarith
  have ha1 : 1 ≤ a := by
    by_contra h0
    have h0' : a = 0 := by omega
    rw [h0'] at hfrac
    push_cast at hfrac
    nlinarith
  refine ⟨a, ha1, hah, hfrac, haφ, ?_⟩
  -- approximately green: `φ(a - 1) < φ(m)`.
  have hprev : ¬ P (a - 1) := Nat.find_min hP (by omega)
  have hle : a - 1 ≤ m := by omega
  simp only [P, not_and, not_forall, not_le] at hprev
  obtain ⟨u, hu, hu', hlt⟩ := hprev hle
  have hu_eq : u = a - 1 := by
    by_contra hne
    have : a ≤ u := by omega
    exact (not_lt.mpr (haφ u this hu')) hlt
  rw [hu_eq] at hlt
  have hj := hjump (a - 1) (by omega)
  rw [show a - 1 + 1 = a by omega] at hj
  linarith

/-- Fiedler–Stull, Theorem 43, summation: with yellow and teal piece
estimates, `X(b) ≤ D + Λ + φ(b) + 20 δ b` for every `b ≤ r`. -/
theorem fiedlerStull_greenPartition_sum (X φ : ℕ → ℝ) (r L C₀ : ℕ) (δ θ D Λ : ℝ)
    (hδ : 0 ≤ δ) (hθ : 0 < θ) (hδθ : 2 * δ ≤ θ) (hC₀ : 2 ≤ θ * C₀) (hL : 4 ≤ L)
    (hbase : ∀ u, u ≤ L → X u ≤ D)
    (hΛ : ∀ u, -Λ ≤ φ u)
    (hlow : ∀ u, L ≤ 2 * u → θ * u ≤ φ u)
    (hup : ∀ u m, L ≤ 2 * m → u ≤ m → φ u ≤ u + δ * m)
    (hjump : ∀ u m, L ≤ 2 * m → u < m → φ (u + 1) ≤ φ u + δ * m)
    (hY : ∀ a b, L ≤ 2 * b → b ≤ r → 1 ≤ a → a < b → b ≤ 2 * a →
      (∀ s, a ≤ s → s ≤ b → φ a ≤ φ s) → X b ≤ X a + φ b - φ a + δ * b)
    (hT : ∀ a b, L ≤ 2 * b → b ≤ r → 1 ≤ a → a < b → b ≤ C₀ * a →
      (∀ s, a ≤ s → s ≤ b → φ b ≤ φ s) → X b ≤ X a + δ * b) :
    ∀ b, b ≤ r → X b ≤ D + Λ + φ b + 20 * δ * b := by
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
  -- A green step from a strict leftmost minimiser `m ≥ ⌈b/2⌉`.
  have green : ∀ m, (b + 1) / 2 ≤ m → m ≤ b →
      (∀ u, (m + 1) / 2 ≤ u → u < m → φ m < φ u) →
      ∃ a, a ≤ (b + 1) / 2 ∧ X m ≤ X a + δ * m ∧ φ a ≤ φ m + δ * m := by
    intro m hm hmb hstrict
    have hLm : L ≤ 2 * m := by omega
    obtain ⟨a, ha1, hah, hfrac, hteal, hgreen⟩ := greenPartition_greenStep φ δ θ hθ hδθ
      (by omega) (hlow m hLm) (fun u hu => hup u m hLm hu)
      (fun u hu => hjump u m hLm hu) hstrict
    have hma : m ≤ C₀ * a := by
      have h1 : (m : ℝ) ≤ C₀ * a := by
        have hθm : θ * m * C₀ ≤ 2 * a * C₀ :=
          mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) a]
      exact_mod_cast h1
    refine ⟨a, by omega, hT a m hLm (hmb.trans hbr) ha1 (by omega) hma hteal, hgreen⟩
  obtain ⟨m, hm1, hm2, hmmin, hmstrict⟩ :=
    greenPartition_leftmostMin φ (h := (b + 1) / 2) (b := b) (by omega)
  have hmR : (m : ℝ) ≤ b := by exact_mod_cast hm2
  have hm2R : (b : ℝ) ≤ 2 * m := by
    have : b ≤ 2 * m := by omega
    exact_mod_cast this
  rcases lt_or_eq_of_le hm2 with hmb | hmb
  · -- Yellow `[m, b]`.
    have hyel : X b ≤ X m + φ b - φ m + δ * b :=
      hY m b hL2 hbr (by omega) hmb (by omega)
        (fun s hs hs' => hmmin s (by omega) hs')
    obtain ⟨m', hm'1, hm'2, hm'min, hm'strict⟩ :=
      greenPartition_leftmostMin φ (h := (m + 1) / 2) (b := m) (by omega)
    rcases lt_or_eq_of_le hm'2 with hm'm | hm'm
    · -- A second yellow `[m', m]`, ending below `⌈b/2⌉`.
      have hm'h : m' < (b + 1) / 2 := by
        by_contra hge
        push Not at hge
        have h1 := hmstrict m' hge hm'm
        have h2 := hm'min m (by omega) le_rfl
        linarith
      have hyel' : X m ≤ X m' + φ m - φ m' + δ * m :=
        hY m' m (by omega) (hm2.trans hbr) (by omega) hm'm (by omega)
          (fun s hs hs' => hm'min s (by omega) hs')
      have hIH := ih m' (by omega) (by omega)
      have hm'b : 2 * (m' : ℝ) ≤ b := by
        have : 2 * m' ≤ b := by omega
        exact_mod_cast this
      nlinarith
    · -- Green from `m`.
      subst hm'm
      obtain ⟨a, hab, hXa, hφa⟩ := green m' hm1 hm2 hm'strict
      have hIH := ih a (by omega) (by omega)
      have hab' : 2 * (a : ℝ) ≤ b + 1 := by
        have : 2 * a ≤ b + 1 := by omega
        exact_mod_cast this
      have hb4 : (4 : ℝ) ≤ b := by
        have : 4 ≤ b := by omega
        exact_mod_cast this
      nlinarith
  · -- Green from `b`.
    subst hmb
    obtain ⟨a, hab, hXa, hφa⟩ := green m hm1 le_rfl hmstrict
    have hIH := ih a (by omega) (by omega)
    have hab' : 2 * (a : ℝ) ≤ m + 1 := by
      have : 2 * a ≤ m + 1 := by omega
      exact_mod_cast this
    have hb4 : (4 : ℝ) ≤ m := by
      have : 4 ≤ m := by omega
      exact_mod_cast this
    nlinarith

end

end Kolmogorov.PointToSet
