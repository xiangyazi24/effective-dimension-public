/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Fiedler–Stull (2408.00889), §4.2: summing over σ-yellow and teal intervals

The combinatorial core of Theorem 31. Write `φ(u) = F(u) - σ u` for the profile
`F(u) = K^A_u(y)`. Starting from the right endpoint `b`, take the leftmost minimiser `m`
of `φ` on `[⌈b/2⌉, b]`.

* If `m < b`, then `[m, b]` is a σ-yellow interval of ratio at most two.
* If `m = b`, every `[u, b]` with `u ≥ ⌈b/2⌉` is strictly σ-teal at the top, and the step
  goes to the least `a` such that the teal condition `G b s` (the two conditions behind
  `r_{i+1} = max{t_i, t'_i}` in (17)–(18)) holds for all `s ∈ [a, b]`; the hypothesis
  `hhalf` (Lemma 26) puts `a ≤ ⌈b/2⌉`.

Two steps always reach a point at most `⌈b/2⌉`, so the slacks `δ b` sum to `O(δ r)`.
The invariant tracks the total yellow length `L` and the profile increment `Y` on yellow
pieces, with the two bounds on the complement complexity `X` used in the proof of
Theorem 31: `X ≤ Y - σ L` (Lemma 21) and `X ≤ L` (Lemma 22).

The paper takes a maximal union of doubling yellow intervals in one step; the leftmost
minimiser gives the same partition up to grouping.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- Leftmost minimiser of `φ` on `[h, b]`. -/
private theorem fs2408Partition_leftmostMin (φ : ℕ → ℝ) {h b : ℕ} (hhb : h ≤ b) :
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
private theorem fs2408Partition_tealStep (G : ℕ → Prop) {h b : ℕ} (hhb : h ≤ b)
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

/-- Fiedler–Stull (2408.00889v2), (17)–(18), in the integer partition: the ordinary
teal chord `F b ≤ F s + σ (b - s)`, and the enhanced chord on the integer lower half
(`2 s ≤ b + 1`, which includes the rounded midpoint). -/
def FS2408TealCondition (F : ℕ → ℝ) (σ κ : ℝ) (b s : ℕ) : Prop :=
  F b ≤ F s + σ * ((b : ℝ) - s) ∧
    (2 * s ≤ b + 1 →
      F b - σ * ((b : ℝ) - s) + κ * ((b : ℝ) - 2 * s) ≤ F s)

/-- Fiedler–Stull (2408.00889v2), §4.1 and the integer partition used in Theorem 31:
the left endpoint `a` of a teal step with right endpoint `b` is the first integer of the
terminal suffix `[a, b]` on which the teal condition `G b` holds. This records the
selection data (the half bound, the suffix, and failure just before `a`), not the
Lemma 27 ratio. -/
def FS2408PartitionTealStep (G : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  a ≤ (b + 1) / 2 ∧
    (∀ s : ℕ, a ≤ s → s ≤ b → G b s) ∧
    (a = 0 ∨ ¬ G b (a - 1))

/-- Two teal-step left endpoints for the same right endpoint cannot be strictly ordered. -/
private theorem fs2408Partition_tealStep_not_lt {G : ℕ → ℕ → Prop} {a c b : ℕ}
    (ha : FS2408PartitionTealStep G a b) (hc : FS2408PartitionTealStep G c b)
    (hac : a < c) : False := by
  obtain ⟨ha1, ha2, -⟩ := ha
  obtain ⟨hc1, -, hc3⟩ := hc
  rcases hc3 with h0 | hnot
  · omega
  · exact hnot (ha2 (c - 1) (by omega) (by omega))

/-- Fiedler–Stull (2408.00889v2), §4.1–4.2: the finite terminal-suffix selector used by
both teal branches of the partition. When the teal condition holds on the upper half
`[⌈b/2⌉, b]`, there is exactly one integer `a` satisfying the selection data. -/
theorem fs2408_partition_teal_step_exists (G : ℕ → ℕ → Prop) (b : ℕ)
    (hhalf : ∀ s : ℕ, (b + 1) / 2 ≤ s → s ≤ b → G b s) :
    ∃! a : ℕ, FS2408PartitionTealStep G a b := by
  obtain ⟨a, ha, hG, hprev⟩ := fs2408Partition_tealStep (G b) (h := (b + 1) / 2) (b := b)
    (by omega) hhalf
  refine ⟨a, ⟨ha, hG, hprev⟩, fun c hc => ?_⟩
  rcases lt_trichotomy c a with h | h | h
  · exact (fs2408Partition_tealStep_not_lt hc ⟨ha, hG, hprev⟩ h).elim
  · exact h
  · exact (fs2408Partition_tealStep_not_lt ⟨ha, hG, hprev⟩ hc h).elim

/-- Fiedler–Stull (2408.00889v2), Lemma 26 (no yellow suffix case), integer form: if the
profile tilted by `σ` is strictly smaller at `b` than at every integer of `[⌈b/2⌉, b)`,
then both teal conditions of (17)–(18) hold at every `s ∈ [⌈b/2⌉, b]` (the enhanced
term has the sign of `κ (b - 2 s) ≤ 0`). -/
theorem fs2408_teal_condition_half (F : ℕ → ℝ) (σ κ : ℝ) (hκ : 0 ≤ κ) (b : ℕ)
    (hstrict : ∀ u : ℕ, (b + 1) / 2 ≤ u → u < b → F b - σ * b < F u - σ * u) :
    ∀ s : ℕ, (b + 1) / 2 ≤ s → s ≤ b → FS2408TealCondition F σ κ b s := by
  intro s hs hsb
  have h2s : (b : ℝ) ≤ 2 * s := by
    have : b ≤ 2 * s := by omega
    exact_mod_cast this
  have hP1 : F b ≤ F s + σ * ((b : ℝ) - s) := by
    rcases eq_or_lt_of_le hsb with h | h
    · subst h; linarith
    · have := hstrict s hs h; linarith
  refine ⟨hP1, fun _ => ?_⟩
  have : κ * ((b : ℝ) - 2 * s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ (by linarith)
  linarith

/-- Fiedler–Stull (2408.00889v2), §4.1: at an integer endpoint `b` where the profile tilted
by `σ` is strictly smaller at `b` than on the rest of the upper half, the partition's teal
selection produces a unique left endpoint. No claim is made that every large endpoint is
teal. -/
theorem fs2408_partition_teal_step_at_endpoint (F : ℕ → ℝ) (σ κ : ℝ) (hκ : 0 ≤ κ) (b : ℕ)
    (hstrict : ∀ u : ℕ, (b + 1) / 2 ≤ u → u < b → F b - σ * b < F u - σ * u) :
    ∃! a : ℕ, FS2408PartitionTealStep (FS2408TealCondition F σ κ) a b :=
  fs2408_partition_teal_step_exists _ b (fs2408_teal_condition_half F σ κ hκ b hstrict)

/-- The induction invariant at `b`: yellow length `L`, yellow increment `Y`. -/
def SigmaPartitionInvariant (X F : ℕ → ℝ) (σ δ ρ Dc Λ : ℝ) (b : ℕ) : Prop :=
  ∃ L Y : ℝ, 0 ≤ L ∧ L ≤ b ∧
    ρ * ((b : ℝ) - L) - Λ - 20 * δ * b ≤ F b - Y ∧
    X b ≤ Dc + Y - σ * L + 20 * δ * b ∧ X b ≤ Dc + L + 20 * δ * b

/-- Fiedler–Stull (2408.00889), proof of Theorem 31: summation over the partition. -/
theorem fiedlerStull2408_partition_sum (X F : ℕ → ℝ) (G : ℕ → ℕ → Prop) (r L : ℕ)
    (σ δ ρ Dc Λ : ℝ) (hδ : 0 ≤ δ) (hL : 4 ≤ L)
    (hbase : ∀ u, u ≤ L → X u ≤ Dc ∧ ρ * u - Λ ≤ F u)
    (hhalf : ∀ b, L ≤ 2 * b → b ≤ r →
      (∀ u, (b + 1) / 2 ≤ u → u < b → F b - σ * b < F u - σ * u) →
      ∀ s, (b + 1) / 2 ≤ s → s ≤ b → G b s)
    (hY : ∀ a b, L ≤ 2 * b → b ≤ r → a < b → b ≤ 2 * a →
      (∀ s, a ≤ s → s ≤ b → F a - σ * a ≤ F s - σ * s) →
      X b ≤ X a + (F b - F a) - σ * ((b : ℝ) - a) + δ * b ∧
        X b ≤ X a + ((b : ℝ) - a) + δ * b)
    (hT : ∀ a b, L ≤ 2 * b → b ≤ r → a ≤ (b + 1) / 2 →
      (∀ s, a ≤ s → s ≤ b → G b s) → (a = 0 ∨ ¬ G b (a - 1)) →
      X b ≤ X a + δ * b ∧ ρ * ((b : ℝ) - a) - δ * b ≤ F b - F a) :
    ∀ b, b ≤ r → SigmaPartitionInvariant X F σ δ ρ Dc Λ b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hbr
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  by_cases hsmall : b ≤ L
  · obtain ⟨hX, hF⟩ := hbase b hsmall
    refine ⟨0, 0, le_rfl, hbR, ?_, ?_, ?_⟩ <;> nlinarith
  push Not at hsmall
  have hL2 : L ≤ 2 * b := by omega
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast (show 4 ≤ b by omega)
  have teal : ∀ m, (b + 1) / 2 ≤ m → m ≤ b →
      (∀ u, (m + 1) / 2 ≤ u → u < m → F m - σ * m < F u - σ * u) →
      ∃ a, a ≤ (b + 1) / 2 ∧ 2 * (a : ℝ) ≤ m + 1 ∧
        X m ≤ X a + δ * m ∧ ρ * ((m : ℝ) - a) - δ * m ≤ F m - F a := by
    intro m hm hmb hstrict
    have hLm : L ≤ 2 * m := by omega
    obtain ⟨a, ⟨ha, haG, hprev⟩, -⟩ :=
      fs2408_partition_teal_step_exists G m (hhalf m hLm (hmb.trans hbr) hstrict)
    obtain ⟨hX, hF⟩ := hT a m hLm (hmb.trans hbr) ha haG hprev
    refine ⟨a, by omega, ?_, hX, hF⟩
    exact_mod_cast (show 2 * a ≤ m + 1 by omega)
  let φ : ℕ → ℝ := fun u => F u - σ * u
  obtain ⟨m, hm1, hm2, hmmin, hmstrict⟩ :=
    fs2408Partition_leftmostMin φ (h := (b + 1) / 2) (b := b) (by omega)
  have hmR : (m : ℝ) ≤ b := by exact_mod_cast hm2
  rcases lt_or_eq_of_le hm2 with hmb | hmb
  · -- σ-yellow `[m, b]`.
    obtain ⟨hyX, hyL⟩ := hY m b hL2 hbr hmb (by omega)
      (fun s hs hs' => hmmin s (by omega) hs')
    obtain ⟨m', hm'1, hm'2, hm'min, hm'strict⟩ :=
      fs2408Partition_leftmostMin φ (h := (m + 1) / 2) (b := m) (by omega)
    rcases lt_or_eq_of_le hm'2 with hm'm | hm'm
    · -- A second σ-yellow `[m', m]`, ending below `⌈b/2⌉`.
      have hm'h : m' < (b + 1) / 2 := by
        by_contra hge
        push Not at hge
        have h1 := hmstrict m' hge hm'm
        have h2 := hm'min m (by omega) le_rfl
        linarith
      obtain ⟨hyX', hyL'⟩ := hY m' m (by omega) (hm2.trans hbr) hm'm (by omega)
        (fun s hs hs' => hm'min s (by omega) hs')
      obtain ⟨L₀, Y₀, hL0, hL0b, hF0, hX0, hX0'⟩ := ih m' (by omega) (by omega)
      have hm'b : 2 * (m' : ℝ) ≤ b := by exact_mod_cast (show 2 * m' ≤ b by omega)
      have hm'm' : (m' : ℝ) ≤ m := by exact_mod_cast hm'm.le
      refine ⟨L₀ + ((b : ℝ) - m'), Y₀ + (F b - F m'), by linarith, by linarith, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
    · -- Teal from `m`.
      subst hm'm
      obtain ⟨a, hab, ham, hXa, hFa⟩ := teal m' hm1 hm2 hm'strict
      obtain ⟨L₀, Y₀, hL0, hL0a, hF0, hX0, hX0'⟩ := ih a (by omega) (by omega)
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
    obtain ⟨L₀, Y₀, hL0, hL0a, hF0, hX0, hX0'⟩ := ih a (by omega) (by omega)
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    refine ⟨L₀, Y₀, hL0, by linarith, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith

end

end Kolmogorov.PointToSet
