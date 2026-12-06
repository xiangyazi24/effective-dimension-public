/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Fiedler–Stull (2309.11701), §4.3: summing over yellow and teal intervals

This is the combinatorial core of Fiedler–Stull, Theorem 32. Write
`φ(u) = F(u) - u` for the profile `F(u) = K_u(y)`. Starting from the right
endpoint `b`, take the leftmost minimiser `m` of `φ` on `[⌈b/2⌉, b]`.

* If `m < b`, then `[m, b]` is a yellow interval of ratio at most two.
* If `m = b`, every `[u, b]` with `u ≥ ⌈b/2⌉` is strictly teal at the top, and
  the step goes to the least `a` such that a condition `G b s` (in the paper,
  the two conditions defining `r_{i+1} = max{t_i, t'_i}` in (10)–(11)) holds for
  all `s ∈ [a, b]`. The hypothesis `hhalf` (Lemma 25) puts `a ≤ ⌈b/2⌉`.

Two steps always reach a point at most `⌈b/2⌉`, so the slack `δ b` of the
pieces sums to `O(δ r)`. Along the way the lemma tracks the total yellow
length `L` and the total profile increment `Y` on yellow pieces.

The local estimates are hypotheses: `hY` (yellow pieces, Lemma 27) and `hT`
(teal pieces: Lemma 31 for the distance, Lemma 28 for the growth of `F`).

Printed version: the paper takes a maximal union of doubling yellow intervals
in one step; the leftmost minimiser gives the same partition up to grouping.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- Leftmost minimiser of `φ` on `[h, b]`. -/
private theorem tealPartition_leftmostMin (φ : ℕ → ℝ) {h b : ℕ} (hhb : h ≤ b) :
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

/-- The teal step: the least `a` with `G` on `[a, b]`; it is at most `h` when
`G` holds on `[h, b]`, and `G` fails at `a - 1`. -/
private theorem tealPartition_tealStep (G : ℕ → Prop) {h b : ℕ} (hhb : h ≤ b)
    (hhalf : ∀ s, h ≤ s → s ≤ b → G s) :
    ∃ a, a ≤ h ∧ (∀ s, a ≤ s → s ≤ b → G s) ∧ (a = 0 ∨ ¬ G (a - 1)) := by
  classical
  let P : ℕ → Prop := fun u => u ≤ b ∧ ∀ s, u ≤ s → s ≤ b → G s
  have hP : ∃ u, P u := ⟨h, hhb, hhalf⟩
  obtain ⟨hab, haG⟩ : P (Nat.find hP) := Nat.find_spec hP
  refine ⟨Nat.find hP, Nat.find_min' hP ⟨hhb, hhalf⟩, haG, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · exact Or.inl h0
  · right
    intro hG
    have hnot : ¬ P (Nat.find hP - 1) := Nat.find_min hP (by omega)
    apply hnot
    refine ⟨by omega, fun s hs hs' => ?_⟩
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h]; exact hG
    · exact haG s (by omega) hs'

/-- The induction invariant at `b`: yellow length `L`, yellow increment `Y`. -/
def TealPartitionInvariant (X F : ℕ → ℝ) (δ ρ Dc Λ : ℝ) (b : ℕ) : Prop :=
  ∃ L Y : ℝ, 0 ≤ L ∧ L ≤ b ∧ Y ≤ 2 * L + 20 * δ * b ∧
    ρ * ((b : ℝ) - L) - Λ - 20 * δ * b ≤ F b - Y ∧ X b ≤ Dc + Y - L + 20 * δ * b

/-- Fiedler–Stull, Theorem 32, summation. -/
theorem fiedlerStull_tealPartition_sum (X F : ℕ → ℝ) (G : ℕ → ℕ → Prop) (r L : ℕ)
    (δ ρ Dc Λ : ℝ) (hδ : 0 ≤ δ) (hL : 4 ≤ L)
    (hbase : ∀ u, u ≤ L → X u ≤ Dc ∧ ρ * u - Λ ≤ F u)
    (hhalf : ∀ b, L ≤ 2 * b → b ≤ r →
      (∀ u, (b + 1) / 2 ≤ u → u < b → F b - b < F u - u) →
      ∀ s, (b + 1) / 2 ≤ s → s ≤ b → G b s)
    (hY : ∀ a b, L ≤ 2 * b → b ≤ r → a < b → b ≤ 2 * a →
      (∀ s, a ≤ s → s ≤ b → F a - a ≤ F s - s) →
      X b ≤ X a + (F b - F a) - ((b : ℝ) - a) + δ * b ∧ F b - F a ≤ 2 * ((b : ℝ) - a) + δ * b)
    (hT : ∀ a b, L ≤ 2 * b → b ≤ r → a ≤ (b + 1) / 2 →
      (∀ s, a ≤ s → s ≤ b → G b s) → (a = 0 ∨ ¬ G b (a - 1)) →
      X b ≤ X a + δ * b ∧ ρ * ((b : ℝ) - a) - δ * b ≤ F b - F a) :
    ∀ b, b ≤ r → TealPartitionInvariant X F δ ρ Dc Λ b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hbr
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  by_cases hsmall : b ≤ L
  · obtain ⟨hX, hF⟩ := hbase b hsmall
    refine ⟨0, 0, le_rfl, hbR, by positivity, ?_, ?_⟩ <;> nlinarith
  push Not at hsmall
  have hL2 : L ≤ 2 * b := by omega
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast (show 4 ≤ b by omega)
  -- a teal step from `m ≥ ⌈b/2⌉` with `φ` strict at the top
  have teal : ∀ m, (b + 1) / 2 ≤ m → m ≤ b →
      (∀ u, (m + 1) / 2 ≤ u → u < m → F m - m < F u - u) →
      ∃ a, a ≤ (b + 1) / 2 ∧ 2 * (a : ℝ) ≤ m + 1 ∧
        X m ≤ X a + δ * m ∧ ρ * ((m : ℝ) - a) - δ * m ≤ F m - F a := by
    intro m hm hmb hstrict
    have hLm : L ≤ 2 * m := by omega
    obtain ⟨a, ha, haG, hprev⟩ := tealPartition_tealStep (G m) (h := (m + 1) / 2) (b := m)
      (by omega) (hhalf m hLm (hmb.trans hbr) hstrict)
    obtain ⟨hX, hF⟩ := hT a m hLm (hmb.trans hbr) ha haG hprev
    refine ⟨a, by omega, ?_, hX, hF⟩
    exact_mod_cast (show 2 * a ≤ m + 1 by omega)
  let φ : ℕ → ℝ := fun u => F u - u
  obtain ⟨m, hm1, hm2, hmmin, hmstrict⟩ :=
    tealPartition_leftmostMin φ (h := (b + 1) / 2) (b := b) (by omega)
  have hmR : (m : ℝ) ≤ b := by exact_mod_cast hm2
  rcases lt_or_eq_of_le hm2 with hmb | hmb
  · -- Yellow `[m, b]`.
    obtain ⟨hyX, hyF⟩ := hY m b hL2 hbr hmb (by omega) (fun s hs hs' => hmmin s (by omega) hs')
    obtain ⟨m', hm'1, hm'2, hm'min, hm'strict⟩ :=
      tealPartition_leftmostMin φ (h := (m + 1) / 2) (b := m) (by omega)
    rcases lt_or_eq_of_le hm'2 with hm'm | hm'm
    · -- A second yellow `[m', m]`, ending below `⌈b/2⌉`.
      have hm'h : m' < (b + 1) / 2 := by
        by_contra hge
        push Not at hge
        have h1 := hmstrict m' hge hm'm
        have h2 := hm'min m (by omega) le_rfl
        linarith
      obtain ⟨hyX', hyF'⟩ := hY m' m (by omega) (hm2.trans hbr) hm'm (by omega)
        (fun s hs hs' => hm'min s (by omega) hs')
      obtain ⟨L₀, Y₀, hL0, hL0b, hY0, hF0, hX0⟩ := ih m' (by omega) (by omega)
      have hm'b : 2 * (m' : ℝ) ≤ b := by exact_mod_cast (show 2 * m' ≤ b by omega)
      have hm'm' : (m' : ℝ) ≤ m := by exact_mod_cast hm'm.le
      refine ⟨L₀ + ((b : ℝ) - m'), Y₀ + (F b - F m'), by linarith, by linarith, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
    · -- Teal from `m`.
      subst hm'm
      obtain ⟨a, hab, ham, hXa, hFa⟩ := teal m' hm1 hm2 hm'strict
      obtain ⟨L₀, Y₀, hL0, hL0a, hY0, hF0, hX0⟩ := ih a (by omega) (by omega)
      have hab' : 2 * (a : ℝ) ≤ b + 1 := by exact_mod_cast (show 2 * a ≤ b + 1 by omega)
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have ham' : (a : ℝ) ≤ m' := by exact_mod_cast (show a ≤ m' by omega)
      refine ⟨L₀ + ((b : ℝ) - m'), Y₀ + (F b - F m'), by linarith, by linarith, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
  · -- Teal from `b`.
    subst hmb
    obtain ⟨a, hab, ham, hXa, hFa⟩ := teal m hm1 le_rfl hmstrict
    obtain ⟨L₀, Y₀, hL0, hL0a, hY0, hF0, hX0⟩ := ih a (by omega) (by omega)
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    refine ⟨L₀, Y₀, hL0, by linarith, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith

/-- An *all yellow* interval `[a, b]` (Fiedler–Stull, before Lemma 35): a chain
`a = c₀ < c₁ < ⋯ < c_k = b` of yellow pieces of ratio at most two, where `[c, c']` is
yellow when `F s - s ≥ F c - c` on it. -/
inductive FiedlerStullAllYellow (F : ℕ → ℝ) (a : ℕ) : ℕ → Prop
  | refl : FiedlerStullAllYellow F a a
  | snoc {m b : ℕ} : FiedlerStullAllYellow F a m → m < b → b ≤ 2 * m →
      (∀ s, m ≤ s → s ≤ b → F m - m ≤ F s - s) → FiedlerStullAllYellow F a b

/-- The bookkeeping for `fiedlerStull_allYellow_sum`: the pieces are merged while
they stay of ratio two, so the merged right endpoints at least double every two
steps and the slacks `δ b` sum to `O(δ b)`. -/
private theorem fiedlerStull_allYellow_aux (X F : ℕ → ℝ) (T r : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hY : ∀ a b, T ≤ a → a < b → b ≤ r → b ≤ 2 * a →
      (∀ s, a ≤ s → s ≤ b → F a - a ≤ F s - s) →
      X b ≤ X a + (F b - F a) - ((b : ℝ) - a) + δ * b)
    {a b : ℕ} (ha : T ≤ a) (ha0 : 0 < a) (h : FiedlerStullAllYellow F a b) :
    b ≤ r → ∃ p q : ℕ, a ≤ p ∧ p ≤ b ∧ 2 * q < b ∧
      (p = b ∨ (p < b ∧ b ≤ 2 * p ∧ ∀ s, p ≤ s → s ≤ b → F p - p ≤ F s - s)) ∧
      X p ≤ X a + (F p - p) - (F a - a) + δ * (2 * (p : ℝ) + 2 * q) := by
  induction h with
  | refl =>
    intro _
    refine ⟨a, 0, le_rfl, le_rfl, by omega, Or.inl rfl, ?_⟩
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  | @snoc m c hm hmc hc2 hyel ih =>
    intro hcr
    obtain ⟨p, q, hap, hpm, hqm, hpy, hXp⟩ := ih (by omega)
    have hφpm : F p - p ≤ F m - m := by
      rcases hpy with h | ⟨-, -, h⟩
      · subst h; exact le_rfl
      · exact h m hpm le_rfl
    by_cases hcp : c ≤ 2 * p
    · refine ⟨p, q, hap, by omega, by omega, Or.inr ⟨by omega, hcp, ?_⟩, hXp⟩
      intro s hs hsc
      rcases le_total s m with hsm | hsm
      · rcases hpy with h | ⟨-, -, h⟩
        · subst h
          have : s = p := le_antisymm hsm hs
          subst this; exact le_rfl
        · exact h s hs hsm
      · exact hφpm.trans (hyel s hsm hsc)
    · push Not at hcp
      refine ⟨m, p, hap.trans hpm, hmc.le, hcp, Or.inr ⟨hmc, hc2, hyel⟩, ?_⟩
      have hq : 2 * (q : ℝ) < m := by exact_mod_cast hqm
      have hpmR : (p : ℝ) ≤ m := by exact_mod_cast hpm
      rcases hpy with h | ⟨hpm', hm2, h⟩
      · subst h; nlinarith
      · have hX := hY p m (ha.trans hap) hpm' (by omega) hm2 h
        nlinarith

/-- Summing over an all yellow interval: the complement complexity `X` grows by
at most the increment of `F(s) - s`, up to `5 δ b`. -/
theorem fiedlerStull_allYellow_sum (X F : ℕ → ℝ) (T r : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hY : ∀ a b, T ≤ a → a < b → b ≤ r → b ≤ 2 * a →
      (∀ s, a ≤ s → s ≤ b → F a - a ≤ F s - s) →
      X b ≤ X a + (F b - F a) - ((b : ℝ) - a) + δ * b)
    {a b : ℕ} (ha : T ≤ a) (ha0 : 0 < a) (h : FiedlerStullAllYellow F a b) (hbr : b ≤ r) :
    X b ≤ X a + (F b - b) - (F a - a) + 5 * δ * b := by
  obtain ⟨p, q, hap, hpb, hqb, hpy, hXp⟩ :=
    fiedlerStull_allYellow_aux X F T r δ hδ hY ha ha0 h hbr
  have hq : 2 * (q : ℝ) < b := by exact_mod_cast hqb
  have hpbR : (p : ℝ) ≤ b := by exact_mod_cast hpb
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases hpy with h | ⟨hpb', hb2, h⟩
  · subst h; nlinarith
  · have hX := hY p b (ha.trans hap) hpb' hbr hb2 h
    nlinarith

end

end Kolmogorov.PointToSet
