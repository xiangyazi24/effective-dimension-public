/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionInteger

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

private abbrev ShortYellow (f : ℝ → ℝ) (t a b : ℝ) :=
  b - a ≤ t ∧ Yellow f a b

private def separated {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortYellow f t) a b n) : Prop :=
  match p with
  | .nil _ => True
  | .cons _ _ (.nil _) => True
  | .cons (a := a) _ _ (tail@(.cons (b := c) _ _ _)) =>
    t < c - a ∧ separated tail

private theorem Chain.start_le_end {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (p : Chain P a b n) : a ≤ b := by
  induction p with
  | nil => exact le_rfl
  | cons h _ _ ih => exact h.le.trans ih

private theorem normalizeYellow {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortYellow f t) a b n) :
    ∃ m ≤ n, ∃ q : Chain (ShortYellow f t) a b m, separated q := by
  induction p with
  | nil => exact ⟨0, le_rfl, .nil _, trivial⟩
  | @cons a b c n hab hAB p ih =>
    obtain ⟨m, hm, q, hq⟩ := ih
    cases q with
    | nil => exact ⟨1, by omega, .cons hab hAB (.nil b), trivial⟩
    | @cons _ d _ k hbd hBD tail =>
      by_cases hshort : d - a ≤ t
      · have hy : Yellow f a d := yellow_join hab.le hAB.2 hBD.2
        refine ⟨k + 1, by omega, .cons (hab.trans hbd) ⟨hshort, hy⟩ tail, ?_⟩
        cases tail with
        | nil => trivial
        | @cons _ e _ _ he hDE rest =>
          change t < e - b ∧ separated (.cons he hDE rest) at hq
          change t < e - a ∧ separated (.cons he hDE rest)
          exact ⟨by linarith [hq.1], hq.2⟩
      · exact ⟨k + 2, by omega, .cons hab hAB (.cons hbd hBD tail),
          lt_of_not_ge hshort, hq⟩

private theorem separated_count {f : ℝ → ℝ} {t : ℝ} (_ht : 0 ≤ t)
    (C : ℕ) {a b : ℝ} {n : ℕ} (p : Chain (ShortYellow f t) a b n)
    (hsep : separated p) (hspan : b - a ≤ (C : ℝ) * t) : n ≤ 2 * C := by
  induction C generalizing a b n with
  | zero =>
    cases p with
    | nil => simp
    | cons h _ tail =>
      have he := tail.start_le_end
      push_cast at hspan
      simp only [zero_mul] at hspan
      linarith
  | succ C ih =>
    cases p with
    | nil => omega
    | @cons a d b n h hd tail =>
      cases tail with
      | nil => omega
      | @cons _ e _ m he hde rest =>
        change t < e - a ∧ separated (.cons he hde rest) at hsep
        have hrest : separated rest := by
          cases rest with
          | nil => trivial
          | cons => exact hsep.2.2
        have hb : b - e ≤ (C : ℝ) * t := by
          rw [Nat.cast_succ, add_mul, one_mul] at hspan
          linarith [hsep.1]
        have hn := ih rest hrest hb
        omega

private def intoAdmissible {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortYellow f t) a b n) : Chain (Admissible f t) a b n :=
  p.mapPred (fun _ _ h => ⟨h.1, Or.inl h.2⟩)

private theorem yellow_sum_zero {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortYellow f t) a b n) : (intoAdmissible p).sum (nonYellow f) = 0 := by
  induction p with
  | nil => rfl
  | cons _ h _ ih => simpa [intoAdmissible, Chain.mapPred, Chain.sum, nonYellow, h.2] using ih

private theorem red_to_shortYellow {f : ℝ → ℝ} {t a b : ℝ} (ht : 0 < t)
    (hab : a < b) (h : Red f a b) :
    ∃ n, Nonempty (Chain (ShortYellow f t) a b n) := by
  let C := ⌈(b - a) / t⌉₊
  have hC : b - a ≤ (C : ℝ) * t :=
    (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hm : MonotoneOn (fun x => f x - x) (Icc a b) := h.monotoneOn
  suffices H : ∀ (k : ℕ) (x z : ℝ), x ≤ z →
      z - x ≤ (k : ℝ) * t → MonotoneOn (fun j => f j - j) (Icc x z) →
      ∃ n, Nonempty (Chain (ShortYellow f t) x z n) from H C a b hab.le hC hm
  intro k
  induction k with
  | zero =>
    intro x z hx hlen _
    have : z = x := by push_cast at hlen; linarith
    subst z
    exact ⟨0, ⟨.nil x⟩⟩
  | succ k ih =>
    intro x z hx hlen H
    by_cases hEq : x = z
    · subst z
      exact ⟨0, ⟨.nil x⟩⟩
    let v := min z (x + t)
    have hv : v ≤ z := min_le_left ..
    have hxv : x < v := lt_min (lt_of_le_of_ne hx hEq) (by linarith)
    have hxt : v - x ≤ t := by
      have h := min_le_right z (x+t)
      dsimp only [v]
      linarith
    have hvlen : z - v ≤ (k : ℝ) * t := by
      rcases le_total z (x+t) with h | h
      · rw [show v = z from min_eq_left h]
        exact sub_self z ▸ mul_nonneg (Nat.cast_nonneg k) ht.le
      · rw [show v = x+t from min_eq_right h]
        rw [Nat.cast_succ, add_mul, one_mul] at hlen
        linarith
    obtain ⟨n, ⟨q⟩⟩ := ih v z hv hvlen (fun _ ha _ hb hc =>
      H ⟨hxv.le.trans ha.1, ha.2⟩ ⟨hxv.le.trans hb.1, hb.2⟩ hc)
    exact ⟨n+1, ⟨.cons hxv ⟨hxt, fun _ hj =>
      H ⟨le_rfl, hx⟩ ⟨hj.1,hj.2.trans hv⟩ hj.1⟩ q⟩⟩

private theorem tail_to_yellow {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ} (ht : 0 < t)
    (p : Chain (fun a b => Red f a b ∨ Green f t a b) a b n) :
    ∃ k, Nonempty (Chain (ShortYellow f t) a b k) := by
  induction p with
  | nil => exact ⟨0, ⟨.nil _⟩⟩
  | cons h col _ ih =>
    obtain ⟨k, ⟨q⟩⟩ := ih
    rcases col with hr | hg
    · obtain ⟨k', ⟨q'⟩⟩ := red_to_shortYellow ht h hr
      exact ⟨k+k', ⟨q'.append q⟩⟩
    · exact ⟨k+1, ⟨.cons h ⟨hg.2.1, hg.1⟩ q⟩⟩

/-- Lemma 21's non-yellow bound follows from a short prefix and a red/green
tail. No pointwise monotonicity on a green piece is assumed. -/
theorem lemma21_of_red_green_tail {f : ℝ → ℝ} {a r t s : ℝ}
    (C : ℕ) (hC : 2 ≤ C) (hf : Continuous f)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : 0 < t)
    (hlen : r ≤ (C : ℝ) * t) (hs : a ≤ s)
    {n : ℕ} (tail : Chain (fun a b => Red f a b ∨ Green f t a b) a r n) :
    ∃ n ≤ 3*C, ∃ p : Chain (Admissible f t) 0 r n,
      p.sum (nonYellow f) ≤ s := by
  obtain ⟨_, ⟨q⟩⟩ := tail_to_yellow ht tail
  obtain ⟨j, _, q', hq'⟩ := normalizeYellow q
  have hj := separated_count ht.le C q' hq' (by linarith : r - a ≤ (C:ℝ)*t)
  obtain ⟨i, hi, ⟨p⟩⟩ := two_pieces hf ha (by linarith : a - 0 ≤ t)
  refine ⟨j+i, by omega, p.append (intoAdmissible q'), ?_⟩
  rw [Chain.sum_append, yellow_sum_zero, add_zero]
  have hpre := p.sum_le_span (nonYellow f) (nonYellow_le f)
  linarith


end EffectiveDimension.Distance.ProfilePartitionInteger
