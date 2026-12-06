/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm52Iter
import EffectiveDimension.Geometry.OSKaufmanAverage
import EffectiveDimension.Geometry.OSBranchDict

/-!
# Orponen–Shmerkin 2301.10199, Theorem 5.2: running the iteration

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Theorem 5.2, (5.18)–(5.27)
(text l. 2280–2531).

`os52_iter` runs the construction for `J` steps from `(P, T, M)`, chooses the nested squares
`q_J ⊇ ⋯ ⊇ q_0` from the top down, and multiplies the one-step inequalities (S6) along the chain
((5.26)). With `a_i = |T_{q_{i+1}}| / N_{i+1}` and `b_i = N_{i+1}` (`N_{j} = M_{q_j}`):

* `M ∏_{i<J} a_i ≤ A^J |T|`;
* every `a_i ≥ 1`, `b_0 ≥ 1`, `b_{J-1} ≤ 2^{h+4}`;
* (5.22): `b_i ≤ A b_{i+1}`;
* (5.24): if `b_{i+1} ≤ X b_i`, then `2^{vh} ≤ A² X a_i`.

The counting core (5.24) at level `h` (`os_theorem52_quasiProduct`) enters as the hypothesis `H524`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **The iteration in the proof of Theorem 5.2**, for `J` steps of size `h`. -/
theorem os52_iter {n h J K : ℕ} {N : ℕ → ℕ} (hN0 : N 0 = n)
    (hNs : ∀ j < J, N j = N (j + 1) + h) (hNJ : h ≤ N J) (hJ : 1 ≤ J)
    {s t v ε C00 A X : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (hC00 : 1 ≤ C00)
    (hA : 2 ^ 21 * ((K : ℝ) + 1) ^ 7 * C00 ≤ A) (hX : 1 ≤ X)
    (hAJ : A ^ (J + 2) ≤ (2 : ℝ) ^ (ε * h)) (hAX : A * X ≤ (2 : ℝ) ^ (ε * h))
    (H524 : ∀ (B TQ : Finset (ℤ × ℤ)) (Θ : Finset ℤ) (Fam : ℤ × ℤ → Finset (ℤ × ℤ)) (R : ℝ),
      (∀ p ∈ B, OSUnitCell h p) → OSRegW h t ((2 : ℝ) ^ (ε * h)) B →
      (2 : ℝ) ^ (t * h) ≤ (2 : ℝ) ^ (ε * h) * B.card →
      IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) s ((2 : ℝ) ^ (ε * h)) Θ →
      (∀ θ ∈ Θ, OSSlopeOK h (θ, 0)) → 1 ≤ R → R ≤ (2 : ℝ) ^ (ε * h) →
      (∀ p ∈ B, Fam p ⊆ TQ ∧ (∀ U ∈ Fam p, OSSlopeOK h U ∧ osMeets h p U ∧ U.1 ∈ Θ) ∧
        (Θ.card : ℝ) ≤ R * ((Fam p).image Prod.fst).card) →
      (Θ.card : ℝ) * (2 : ℝ) ^ (v * h) ≤ 128 * R * TQ.card)
    {P0 : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)} {M : ℕ}
    (hP0u : ∀ p ∈ P0, OSUnitCell n p) (hreg : OSRegular n t C00 P0)
    (hTf : ∀ p ∈ P0, IsDyadicNonconcentrated n s C00 (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T) (hM : 0 < M)
    (hPK : P0.card ≤ 2 ^ K) (hTK : (P0.biUnion Tf).card ≤ 2 ^ K) :
    ∃ a b : ℕ → ℝ, (∀ i < J, 1 ≤ a i) ∧ 1 ≤ b 0 ∧ (∀ i < J, 0 ≤ b i) ∧
      b (J - 1) ≤ (2 : ℝ) ^ (h + 4) ∧ (∀ i, i + 1 < J → b i ≤ A * b (i + 1)) ∧
      (∀ i, i + 1 < J → b (i + 1) ≤ X * b i → (2 : ℝ) ^ (v * h) ≤ A ^ 2 * X * a i) ∧
      (M : ℝ) * ∏ i ∈ range J, a i ≤ A ^ J * (P0.biUnion Tf).card := by
  classical
  obtain ⟨hA1, -, -, -, -, hA12, hA2688, hA9, hA896⟩ := os52_consts hC00 hA
  have hA0 : 0 ≤ A := by linarith
  have hup := hreg.2
  have hreg0 : OSRegW n t (9 * C00) P0 := OSRegW.of_upper ht0 (by linarith) hP0u hup
  have hAJ1 : A ≤ A ^ (J + 2) := le_self_pow₀ hA1 (by omega)
  -- stage `0`
  have hInv0 : os52Inv n J K N s t C00 A P0 0 ⟨P0, Tf, M⟩ := by
    intro _
    dsimp only
    rw [hN0]
    refine ⟨hP0u, fun p hp => mem_image.mpr ⟨p, hp, osAnc_self n p⟩, ?_,
      ⟨C00, hC00, by simp, hTf⟩, hM, hPK, hTK⟩
    have h1 := one_le_nonconc_mul hreg.1
    rw [side_rpow_eq_two_rpow] at h1
    have e : (2 : ℝ) ^ (t * n) * (2 : ℝ) ^ (-(t * n)) = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (t * n) := by positivity
    have hP0c : (0 : ℝ) ≤ P0.card := Nat.cast_nonneg _
    calc (2 : ℝ) ^ (t * (n : ℝ)) ≤ (2 : ℝ) ^ (t * n) * (C00 * (2 : ℝ) ^ (-(t * n)) * P0.card) :=
          le_mul_of_one_le_right hpos.le h1
      _ = C00 * P0.card * ((2 : ℝ) ^ (t * n) * (2 : ℝ) ^ (-(t * n))) := by ring
      _ = C00 * P0.card := by rw [e, mul_one]
      _ ≤ A ^ (0 + 1) * P0.card := by
          rw [zero_add, pow_one]
          exact mul_le_mul_of_nonneg_right (by linarith) hP0c
  obtain ⟨a, y, ha0, hall⟩ := exists_seq_of_step (os52Inv n J K N s t C00 A P0)
    (os52Spec h J K N t A) (os52Next N) ⟨P0, Tf, M⟩ hInv0
    (fun j x hx => os52_inv_step hN0 hNs hNJ hs1 hC00 hA hP0u hup j x hx)
  have hPeq : ∀ j, (a (j + 1)).P = (y j).Ph.image (osAnc (N (j + 1)) (N j)) := fun j => by
    rw [(hall j).2.2]; rfl
  have hTfeq : ∀ j, (a (j + 1)).Tf = (y j).TΔf := fun j => by rw [(hall j).2.2]; rfl
  have hMeq : ∀ j, (a (j + 1)).M = (y j).MΔ := fun j => by rw [(hall j).2.2]; rfl
  -- the nested squares
  have hPne : (a J).P.Nonempty := by
    obtain ⟨-, -, hlow, -⟩ := (hall J).1 le_rfl
    have h0 : (0 : ℝ) < A ^ (J + 1) * (a J).P.card := lt_of_lt_of_le (by positivity) hlow
    exact card_pos.mp (by exact_mod_cast pos_of_mul_pos_right h0 (pow_nonneg hA0 _))
  obtain ⟨q, hqJ, hq⟩ := exists_chain J (fun j z => z ∈ (a j).P ∧ (j < J → z ∈ (y j).Ph))
    (fun j z w => osAnc (N (j + 1)) (N j) z = w)
    ⟨hPne.choose, hPne.choose_spec, fun h' => absurd h' (lt_irrefl _)⟩ (fun j hj w hw => by
      have hw1 := hw.1
      rw [hPeq j] at hw1
      obtain ⟨z, hz, hzw⟩ := mem_image.mp hw1
      exact ⟨z, ⟨((hall j).2.1 hj).1 hz, fun _ => hz⟩, hzw⟩)
  have hqimg : ∀ i < J, q (i + 1) ∈ (y i).Ph.image (osAnc (N (i + 1)) (N i)) := fun i hi =>
    mem_image.mpr ⟨q i, (hq i hi).1.2 hi, (hq i hi).2⟩
  -- the factors
  have hMQ : ∀ i < J, 0 < (y i).MQ (q (i + 1)) ∧ ((y i).MQ (q (i + 1)) : ℝ) ≤ ((y i).TQ (q (i + 1))).card ∧
      ((y i).MQ (q (i + 1)) : ℝ) ≤ (2 : ℝ) ^ (h + 4) := by
    intro i hi
    obtain ⟨-, -, -, -, -, hMQi, -⟩ := (hall i).2.1 hi
    obtain ⟨hpos, hF⟩ := hMQi (q (i + 1)) (hqimg i hi)
    obtain ⟨F, hFsub, hFcard, hFU, -⟩ := hF (q i) ((hq i hi).1.2 hi) (hq i hi).2
    refine ⟨hpos, by rw [← hFcard]; exact_mod_cast card_le_card hFsub, ?_⟩
    have hu := osResc_unitCell (hq i hi).2
    rw [show N i - N (i + 1) = h by have := hNs i hi; omega] at hu
    have := card_tubes_through_le hu fun U hU => ⟨(hFU U hU).1, (hFU U hU).2.1⟩
    rw [← hFcard]; exact_mod_cast this
  set a' : ℕ → ℝ := fun i => (((y i).TQ (q (i + 1))).card : ℝ) / ((y i).MQ (q (i + 1)) : ℝ)
    with ha'
  set b' : ℕ → ℝ := fun i => ((y i).MQ (q (i + 1)) : ℝ) with hb'
  -- (5.22) and (5.24) at the index `i + 1`
  have hgood : ∀ i, i + 1 < J → b' i ≤ A * b' (i + 1) ∧
      (b' (i + 1) ≤ X * b' i → (2 : ℝ) ^ (v * h) ≤ A ^ 2 * X * a' i) := by
    intro i hi1
    have hi : i < J := by omega
    obtain ⟨hPhsub, hunif, hlowq, -, hanc, hMQi, -⟩ := (hall i).2.1 hi
    obtain ⟨-, -, -, hTp1, -, hMQ1, -⟩ := (hall (i + 1)).2.1 hi1
    obtain ⟨hPu1, -, -, ⟨C1, hC1, hC1le, hTf1⟩, -, -, -⟩ := (hall (i + 1)).1 hi1.le
    obtain ⟨-, hPsub0, -, -⟩ := (hall i).1 hi.le
    have hqi1 : q (i + 1) ∈ (y (i + 1)).Ph := (hq (i + 1) hi1).1.2 hi1
    have hqP1 : q (i + 1) ∈ (a (i + 1)).P := (hq (i + 1) hi1).1.1
    have hN0' := hNs i hi
    have hN1' := hNs (i + 1) hi1
    have hh1 : h ≤ N (i + 1) := by omega
    have hNn : N i ≤ n := hN0 ▸ os52_level_anti hNs 0 i (Nat.zero_le _) hi.le
    obtain ⟨hTfq, hTcard, hTT⟩ := hTf1 (q (i + 1)) hqP1
    obtain ⟨hTpsub, hTpM⟩ := hTp1 (q (i + 1)) hqi1
    rw [hTfeq i] at hTfq hTcard hTT hTpsub
    obtain ⟨-, hF1⟩ := hMQ1 (q (i + 1 + 1)) (hqimg (i + 1) hi1)
    obtain ⟨F1, -, -, -, hF1img⟩ := hF1 (q (i + 1)) hqi1 (hq (i + 1) hi1).2
    have hN'eq : N (i + 1) - h = N (i + 1 + 1) := by omega
    have G := os52_good (n := n) (K := K) hN0' hh1 hNn hs0 hs1 hC1 hX H524 hreg0
      (hPhsub.trans hPsub0) (hqimg i hi) (hlowq _ (hqimg i hi))
      (fun p hp hpq => by
        obtain ⟨F, hFs, hFc, hFU, -⟩ := (hMQi _ (hqimg i hi)).2 p hp hpq
        exact ⟨F, hFs, hFc, hFU⟩)
      hanc (hPu1 _ hqP1) ⟨hTfq, hTcard, hTT⟩ (hunif _ (hqimg i hi)) hTpsub hTpM
      (by rw [hN'eq]; exact hF1img)
    obtain ⟨G1, G2⟩ := G
    refine ⟨G1.trans (mul_le_mul_of_nonneg_right hA12 (Nat.cast_nonneg _)), fun hb => ?_⟩
    have hC1' : 6 * (448 * C1) ≤ (2 : ℝ) ^ (ε * h) := by
      have hAi : 0 ≤ A ^ (i + 1) := pow_nonneg hA0 _
      calc 6 * (448 * C1) = 2688 * C1 := by ring
        _ ≤ 2688 * (A ^ (i + 1) * C00) := by linarith
        _ = A ^ (i + 1) * (2688 * C00) := by ring
        _ ≤ A ^ (i + 1) * A := mul_le_mul_of_nonneg_left hA2688 hAi
        _ = A ^ (i + 2) := by ring
        _ ≤ A ^ (J + 2) := pow_le_pow_right₀ hA1 (by omega)
        _ ≤ _ := hAJ
    have hκX : 1229312 * ((K : ℝ) + 1) ^ 5 * X ≤ (2 : ℝ) ^ (ε * h) :=
      (mul_le_mul_of_nonneg_right hA12 (by linarith)).trans hAX
    have H := G2 hb (by linarith) ((pow_le_pow_right₀ hA1 (by omega)).trans hAJ) hC1' hκX
    have hMQp : (0 : ℝ) < ((y i).MQ (q (i + 1)) : ℝ) := by exact_mod_cast (hMQ i hi).1
    have hT0 : (0 : ℝ) ≤ (((y i).TQ (q (i + 1))).card : ℝ) := Nat.cast_nonneg _
    show (2 : ℝ) ^ (v * h) ≤ A ^ 2 * X * ((((y i).TQ (q (i + 1))).card : ℝ) /
      ((y i).MQ (q (i + 1)) : ℝ))
    rw [mul_div_assoc', le_div_iff₀ hMQp]
    have h896 : 896 * (1229312 * ((K : ℝ) + 1) ^ 5) ≤ A * A :=
      mul_le_mul hA896 hA12 (by positivity) hA0
    calc (2 : ℝ) ^ (v * h) * ((y i).MQ (q (i + 1)) : ℝ)
        = ((y i).MQ (q (i + 1)) : ℝ) * (2 : ℝ) ^ (v * h) := by ring
      _ ≤ 896 * (1229312 * ((K : ℝ) + 1) ^ 5 * X) * ((y i).TQ (q (i + 1))).card := H
      _ = (896 * (1229312 * ((K : ℝ) + 1) ^ 5)) * (X * ((y i).TQ (q (i + 1))).card) := by ring
      _ ≤ (A * A) * (X * ((y i).TQ (q (i + 1))).card) :=
          mul_le_mul_of_nonneg_right h896 (by positivity)
      _ = A ^ 2 * X * ((y i).TQ (q (i + 1))).card := by ring
  -- (5.26): the product of the one-step inequalities
  have htel := telescope_le (τ := fun j => (((a j).P.biUnion (a j).Tf).card : ℝ))
    (μ := fun j => ((a j).M : ℝ)) (A := fun j => (((y j).TQ (q (j + 1))).card : ℝ)) (B := b')
    hA0 J (fun j hj => by exact_mod_cast ((hall j).1 hj).2.2.2.2.1)
    (fun j hj => by show (0 : ℝ) < ((y j).MQ (q (j + 1)) : ℝ); exact_mod_cast (hMQ j hj).1)
    (fun j _ => Nat.cast_nonneg _)
    (fun j hj => by
      obtain ⟨-, -, -, -, -, -, hS6⟩ := (hall j).2.1 hj
      have h6 := hS6 (q (j + 1)) (hqimg j hj)
      rw [(hall j).2.2]
      exact h6)
  rw [ha0] at htel
  have hJ1 : (1 : ℝ) ≤ (((a J).P.biUnion (a J).Tf).card : ℝ) / ((a J).M : ℝ) := by
    obtain ⟨-, -, -, ⟨C, -, -, hTfJ⟩, hMJ, -, -⟩ := (hall J).1 le_rfl
    have hMJ' : (0 : ℝ) < ((a J).M : ℝ) := by exact_mod_cast hMJ
    rw [one_le_div hMJ']
    have hsub : (a J).Tf (q J) ⊆ (a J).P.biUnion (a J).Tf := subset_biUnion_of_mem _ hqJ.1
    rw [← (hTfJ (q J) hqJ.1).2.1]
    exact_mod_cast card_le_card hsub
  have hprod : 0 ≤ ∏ i ∈ range J, a' i :=
    prod_nonneg fun i hi => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  refine ⟨a', b', fun i hi => ?_, Nat.one_le_cast.mpr (hMQ 0 (by omega)).1,
    fun i _ => Nat.cast_nonneg _, ?_, fun i hi => (hgood i hi).1, fun i hi => (hgood i hi).2, ?_⟩
  · rw [ha', one_le_div (by exact_mod_cast (hMQ i hi).1)]
    exact (hMQ i hi).2.1
  · exact (hMQ (J - 1) (by omega)).2.2
  · have key : ∏ i ∈ range J, a' i ≤ A ^ J * (((P0.biUnion Tf).card : ℝ) / M) :=
      le_trans (le_mul_of_one_le_left hprod hJ1) htel
    calc (M : ℝ) * ∏ i ∈ range J, a' i ≤ M * (A ^ J * (((P0.biUnion Tf).card : ℝ) / M)) :=
          mul_le_mul_of_nonneg_left key hMpos.le
      _ = A ^ J * (P0.biUnion Tf).card := by field_simp

end

end Kolmogorov.PointToSet
