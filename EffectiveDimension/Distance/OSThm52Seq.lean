/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Orponen–Shmerkin 2301.10199, Theorem 5.2: bookkeeping for the iteration

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Theorem 5.2, (5.18)–(5.27)
(text l. 2280–2531).

Abstract tools for the `J`-step construction in the proof of Theorem 5.2:

* `exists_seq_of_step`: a sequence of configurations built by repeated choice from a one-step lemma;
* `exists_chain`: the nested squares `q_J ⊇ q_{J-1} ⊇ … ⊇ q_0`, chosen from the top down;
* `telescope_le`: the product of the one-step inequalities (S6), i.e. (5.26);
* `prod_ge_of_exceptional`: the exceptional set `E = {j : N_{j+1} > X N_j}` has at most `E₀`
  elements once `X^{E₀+1}` beats the total growth `c^J B` permitted by (5.22), so all but `E₀ + 1`
  factors gain `G` ((5.23)–(5.27)).
-/

namespace Kolmogorov.PointToSet

open Finset

/-- A sequence built by repeated choice from a one-step lemma. -/
theorem exists_seq_of_step {α β : Type*} (Inv : ℕ → α → Prop) (Spec : ℕ → α → β → Prop)
    (next : ℕ → β → α) (a0 : α) (h0 : Inv 0 a0)
    (hstep : ∀ j a, Inv j a → ∃ b, Spec j a b ∧ Inv (j + 1) (next j b)) :
    ∃ (a : ℕ → α) (b : ℕ → β), a 0 = a0 ∧
      ∀ j, Inv j (a j) ∧ Spec j (a j) (b j) ∧ a (j + 1) = next j (b j) := by
  let f : (j : ℕ) → {x // Inv j x} := fun j =>
    Nat.rec (motive := fun j => {x // Inv j x}) ⟨a0, h0⟩
      (fun j x => ⟨next j (Classical.choose (hstep j x.1 x.2)),
        (Classical.choose_spec (hstep j x.1 x.2)).2⟩) j
  exact ⟨fun j => (f j).1, fun j => Classical.choose (hstep j (f j).1 (f j).2), rfl,
    fun j => ⟨(f j).2, (Classical.choose_spec (hstep j (f j).1 (f j).2)).1, rfl⟩⟩

/-- A chain chosen from the top down: `q_J` first, then `q_j` from `q_{j+1}`. -/
theorem exists_chain {γ : Type*} : ∀ (J : ℕ) (A : ℕ → γ → Prop) (R : ℕ → γ → γ → Prop),
    (∃ y, A J y) → (∀ j < J, ∀ y, A (j + 1) y → ∃ x, A j x ∧ R j x y) →
    ∃ q : ℕ → γ, A J (q J) ∧ ∀ j < J, A j (q j) ∧ R j (q j) (q (j + 1))
  | 0, _, _, ⟨y, hy⟩, _ => ⟨fun _ => y, hy, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | J + 1, A, R, hJ, hs => by
    obtain ⟨q', hq'J, hq'⟩ := exists_chain J (fun j => A (j + 1)) (fun j => R (j + 1)) hJ
      (fun j hj y hy => hs (j + 1) (by omega) y hy)
    have h0 : A 1 (q' 0) := by
      rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
      · subst hJ0; exact hq'J
      · exact (hq' 0 hJ0).1
    obtain ⟨x, hx, hxR⟩ := hs 0 (by omega) (q' 0) h0
    refine ⟨fun j => Nat.casesOn j x q', hq'J, fun j hj => ?_⟩
    rcases j with _ | k
    · exact ⟨hx, hxR⟩
    · exact hq' k (by omega)

/-- The product of the one-step inequalities `τ_{j+1} A_j μ_j ≤ c τ_j μ_{j+1} B_j`. -/
theorem telescope_le {τ μ A B : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ∀ J : ℕ, (∀ j ≤ J, 0 < μ j) → (∀ j < J, 0 < B j) → (∀ j < J, 0 ≤ A j) →
    (∀ j < J, τ (j + 1) * A j * μ j ≤ c * τ j * μ (j + 1) * B j) →
    τ J / μ J * ∏ j ∈ range J, (A j / B j) ≤ c ^ J * (τ 0 / μ 0)
  | 0, _, _, _, _ => by simp
  | J + 1, hμ, hB, hA, hs => by
    have ih := telescope_le hc J (fun j hj => hμ j (by omega)) (fun j hj => hB j (by omega))
      (fun j hj => hA j (by omega)) (fun j hj => hs j (by omega))
    have hμJ := hμ J (by omega)
    have hμJ1 := hμ (J + 1) le_rfl
    have hBJ := hB J (by omega)
    have h1 : τ (J + 1) / μ (J + 1) * (A J / B J) ≤ c * (τ J / μ J) := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      have := hs J (by omega)
      have e : c * (τ J / μ J) * (μ (J + 1) * B J) * μ J = c * τ J * μ (J + 1) * B J := by
        field_simp
      have hle : τ (J + 1) * A J * μ J ≤ c * (τ J / μ J) * (μ (J + 1) * B J) * μ J := by
        rw [e]; exact this
      exact le_of_mul_le_mul_right (by linarith [hle]) hμJ
    have hP : 0 ≤ ∏ j ∈ range J, (A j / B j) :=
      prod_nonneg fun j hj => div_nonneg (hA j (by simp at hj; omega)) (hB j (by simp at hj; omega)).le
    rw [prod_range_succ, pow_succ]
    calc τ (J + 1) / μ (J + 1) * ((∏ j ∈ range J, (A j / B j)) * (A J / B J))
        = (τ (J + 1) / μ (J + 1) * (A J / B J)) * ∏ j ∈ range J, (A j / B j) := by ring
      _ ≤ (c * (τ J / μ J)) * ∏ j ∈ range J, (A j / B j) := mul_le_mul_of_nonneg_right h1 hP
      _ = c * (τ J / μ J * ∏ j ∈ range J, (A j / B j)) := by ring
      _ ≤ c * (c ^ J * (τ 0 / μ 0)) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ J * c * (τ 0 / μ 0) := by ring

theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i :=
  prod_induction f (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl h

/-- **The exceptional set** ((5.23)–(5.27)). Write `b_i = N_{i+1}` and `a_i` for the gain at the
index `i + 1`. If `b_i ≤ c b_{i+1}` always ((5.22)) and `a_i ≥ G` whenever `b_{i+1} ≤ X b_i`, then,
as soon as `c^J B < X^{E₀+1}` with `b_0 ≥ 1` and `b_{J-1} ≤ B`, at most `E₀` indices are exceptional
and `∏ a_i ≥ G^{J-1-E₀}`. -/
theorem prod_ge_of_exceptional {J E0 : ℕ} {a b : ℕ → ℝ} {c X B G : ℝ} (hc : 1 ≤ c) (hX : 1 < X)
    (hG : 1 ≤ G) (ha : ∀ i < J, 1 ≤ a i) (hb0 : 1 ≤ b 0) (hbn : ∀ i < J, 0 ≤ b i)
    (hJ : 1 ≤ J) (hbJ : b (J - 1) ≤ B)
    (hdec : ∀ i, i + 1 < J → b i ≤ c * b (i + 1))
    (hgood : ∀ i, i + 1 < J → b (i + 1) ≤ X * b i → G ≤ a i)
    (hE : c ^ J * B < X ^ (E0 + 1)) :
    G ^ (J - 1 - E0) ≤ ∏ i ∈ range J, a i := by
  classical
  set E := (range (J - 1)).filter fun i => X * b i < b (i + 1) with hEdef
  have hc0 : 0 ≤ c := by linarith
  have hX0 : 0 ≤ X := by linarith
  -- `X^{|E ∩ [0,k)|} b_0 ≤ c^k b_k`
  have key : ∀ k, k ≤ J - 1 →
      X ^ ((range k).filter fun i => X * b i < b (i + 1)).card * b 0 ≤ c ^ k * b k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hbk1 := hbn (k + 1) (by omega)
      have hck : 0 ≤ c ^ k := pow_nonneg hc0 k
      rw [range_add_one, filter_insert]
      by_cases hk' : X * b k < b (k + 1)
      · rw [ite_eq_left hk', card_insert_of_notMem (by simp), pow_succ]
        calc X ^ ((range k).filter fun i => X * b i < b (i + 1)).card * X * b 0
            = X * (X ^ ((range k).filter fun i => X * b i < b (i + 1)).card * b 0) := by ring
          _ ≤ X * (c ^ k * b k) := mul_le_mul_of_nonneg_left ih' hX0
          _ = c ^ k * (X * b k) := by ring
          _ ≤ c ^ k * b (k + 1) := mul_le_mul_of_nonneg_left hk'.le hck
          _ ≤ c ^ k * c * b (k + 1) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hbk1 hc) hck
          _ = c ^ (k + 1) * b (k + 1) := by ring
      · rw [ite_eq_right hk']
        calc X ^ ((range k).filter fun i => X * b i < b (i + 1)).card * b 0 ≤ c ^ k * b k := ih'
          _ ≤ c ^ k * (c * b (k + 1)) := mul_le_mul_of_nonneg_left (hdec k (by omega)) hck
          _ = c ^ (k + 1) * b (k + 1) := by ring
  have hEc : X ^ E.card ≤ c ^ J * B := by
    have h := key (J - 1) le_rfl
    have hXe : 0 ≤ X ^ E.card := pow_nonneg hX0 _
    have hbJ1 := hbn (J - 1) (by omega)
    calc X ^ E.card ≤ X ^ E.card * b 0 := le_mul_of_one_le_right hXe hb0
      _ ≤ c ^ (J - 1) * b (J - 1) := h
      _ ≤ c ^ J * b (J - 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) hbJ1
      _ ≤ c ^ J * B := mul_le_mul_of_nonneg_left hbJ (pow_nonneg hc0 J)
  have hEle : E.card ≤ E0 := by
    have : X ^ E.card < X ^ (E0 + 1) := lt_of_le_of_lt hEc hE
    have := (pow_lt_pow_iff_right₀ hX).mp this
    omega
  set S := range (J - 1) \ E with hSdef
  have hSsub : S ⊆ range J := fun i hi => by
    simp only [hSdef, mem_sdiff, mem_range] at hi ⊢; omega
  have hScard : J - 1 - E0 ≤ S.card := by
    have : S.card = J - 1 - E.card := by
      rw [hSdef, card_sdiff_of_subset (filter_subset _ _), card_range]
    omega
  have hSG : ∀ i ∈ S, G ≤ a i := by
    intro i hi
    simp only [hSdef, hEdef, mem_sdiff, mem_range, mem_filter, not_and, not_lt] at hi
    exact hgood i (by omega) (hi.2 hi.1)
  have hrest : 1 ≤ ∏ i ∈ range J \ S, a i :=
    one_le_prod_of_one_le _ fun i hi => ha i (by simp at hi; omega)
  have hSprod : G ^ S.card ≤ ∏ i ∈ S, a i := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by linarith) hSG
  calc G ^ (J - 1 - E0) ≤ G ^ S.card := pow_le_pow_right₀ hG hScard
    _ ≤ ∏ i ∈ S, a i := hSprod
    _ ≤ (∏ i ∈ range J \ S, a i) * ∏ i ∈ S, a i :=
        le_mul_of_one_le_left (le_trans (by positivity) hSprod) hrest
    _ = ∏ i ∈ range J, a i := prod_sdiff hSsub

end Kolmogorov.PointToSet
