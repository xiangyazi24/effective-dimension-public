/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm52Good
import EffectiveDimension.Distance.OSThm52Seq

/-!
# Orponen–Shmerkin 2301.10199, Theorem 5.2: the configurations of the iteration

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Theorem 5.2, (5.18)–(5.21)
(text l. 2280–2400).

The construction runs through the levels `N_0 = n > N_1 > ⋯ > N_J` with `N_j = N_{j+1} + h`. At
stage `j` it holds a configuration `(P_j, T_j, M_j)` (`os52Inv`): unit cells of level `N_j` below
`P`, the lower bound `2^{t N_j} ≤ A^{j+1} |P_j|`, `(s, C_j)`-nonconcentrated tube families of
constant cardinality `M_j` with `C_j ≤ A^j C`, and the size bound `2^K`. One step of the
construction (`os52_step`) produces the data `os52Spec` and the next configuration `os52Next`.
All polynomial losses are absorbed into one constant `A ≥ 2^{21}(K+1)^7 C`.

Lemma 5.15 of the paper (the `t`-regularity of the `P_j`) is not used: the lower bound on `|P_j|`
and the upper regularity of `P` itself suffice for every later step.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- A configuration `(P_j, T_j, M_j)` of the iteration. -/
structure OS52Cfg where
  P : Finset (ℤ × ℤ)
  Tf : ℤ × ℤ → Finset (ℤ × ℤ)
  M : ℕ

/-- The data produced by one step of the iteration. -/
structure OS52Out where
  Ph : Finset (ℤ × ℤ)
  Tp : ℤ × ℤ → Finset (ℤ × ℤ)
  TΔf : ℤ × ℤ → Finset (ℤ × ℤ)
  TQ : ℤ × ℤ → Finset (ℤ × ℤ)
  MΔ : ℕ
  k : ℕ
  MQ : ℤ × ℤ → ℕ

/-- The invariant of the configuration at stage `j ≤ J` (level `N j`). -/
def os52Inv (n J K : ℕ) (N : ℕ → ℕ) (s t C00 A : ℝ) (P0 : Finset (ℤ × ℤ)) (j : ℕ)
    (x : OS52Cfg) : Prop :=
  j ≤ J → (∀ p ∈ x.P, OSUnitCell (N j) p) ∧ x.P ⊆ P0.image (osAnc (N j) n) ∧
    (2 : ℝ) ^ (t * (N j : ℝ)) ≤ A ^ (j + 1) * x.P.card ∧
    (∃ C : ℝ, 1 ≤ C ∧ C ≤ A ^ j * C00 ∧ ∀ p ∈ x.P, IsDyadicNonconcentrated (N j) s C (x.Tf p) ∧
      (x.Tf p).card = x.M ∧ ∀ T ∈ x.Tf p, OSSlopeOK (N j) T ∧ osMeets (N j) p T) ∧
    0 < x.M ∧ x.P.card ≤ 2 ^ K ∧ (x.P.biUnion x.Tf).card ≤ 2 ^ K

/-- The data of the step `j < J`, from the level `N j` to the level `N (j + 1)`. -/
def os52Spec (h J K : ℕ) (N : ℕ → ℕ) (t A : ℝ) (j : ℕ) (x : OS52Cfg) (y : OS52Out) : Prop :=
  j < J → y.Ph ⊆ x.P ∧
    (∀ Q ∈ y.Ph.image (osAnc (N (j + 1)) (N j)), ∀ V ∈ (y.TΔf Q).image (osAnc h (N (j + 1))),
      osFib h (N (j + 1)) (y.TΔf Q) V = 2 ^ y.k) ∧
    (∀ Q ∈ y.Ph.image (osAnc (N (j + 1)) (N j)), (2 : ℝ) ^ (t * h) ≤
      A ^ (j + 2) * (y.Ph.filter fun p => osAnc (N (j + 1)) (N j) p = Q).card) ∧
    (∀ p ∈ y.Ph, y.Tp p ⊆ x.Tf p ∧ (x.M : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 5 * (y.Tp p).card) ∧
    (∀ p ∈ y.Ph, ∀ T ∈ y.Tp p,
      osAnc (N (j + 1)) (N j) T ∈ y.TΔf (osAnc (N (j + 1)) (N j) p)) ∧
    (∀ Q ∈ y.Ph.image (osAnc (N (j + 1)) (N j)), 0 < y.MQ Q ∧ ∀ p ∈ y.Ph,
      osAnc (N (j + 1)) (N j) p = Q → ∃ F ⊆ y.TQ Q, F.card = y.MQ Q ∧
        (∀ U ∈ F, OSSlopeOK h U ∧ osMeets h (osResc (N (j + 1)) (N j) Q p) U ∧
          U.1 ∈ (y.Tp p).image (fun T => T.1 / 2 ^ N (j + 1))) ∧
        ((y.Tp p).image (fun T => T.1 / 2 ^ N (j + 1))).card ≤ 98 * y.MQ Q) ∧
    ∀ Q ∈ y.Ph.image (osAnc (N (j + 1)) (N j)),
      (((y.Ph.image (osAnc (N (j + 1)) (N j))).biUnion y.TΔf).card : ℝ) * (y.TQ Q).card * x.M ≤
        A * (x.P.biUnion x.Tf).card * y.MΔ * y.MQ Q

/-- The next configuration `(P̂_j^{Δ}, T_{Δ}, M_Δ)`. -/
def os52Next (N : ℕ → ℕ) (j : ℕ) (y : OS52Out) : OS52Cfg :=
  ⟨y.Ph.image (osAnc (N (j + 1)) (N j)), y.TΔf, y.MΔ⟩

/-- The levels are decreasing. -/
theorem os52_level_anti {J h : ℕ} {N : ℕ → ℕ} (hNs : ∀ j < J, N j = N (j + 1) + h) :
    ∀ i j, i ≤ j → j ≤ J → N j ≤ N i := by
  intro i j hij hjJ
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := hNs j (by omega)
    have := ih (by omega)
    omega

/-- The constants of one step are absorbed into `A`. -/
theorem os52_consts {K : ℕ} {C00 A : ℝ} (hC00 : 1 ≤ C00)
    (hA : 2 ^ 21 * ((K : ℝ) + 1) ^ 7 * C00 ≤ A) :
    1 ≤ A ∧ 8 * ((K : ℝ) + 1) ^ 5 * C00 ≤ A ∧ 64 * ((K : ℝ) + 1) ^ 4 ≤ A ∧
      512 * ((K : ℝ) + 1) ^ 7 * C00 ≤ A ∧ 186368 * ((K : ℝ) + 1) ^ 5 ≤ A ∧
      1229312 * ((K : ℝ) + 1) ^ 5 ≤ A ∧ 2688 * C00 ≤ A ∧ 9 * C00 ≤ A ∧ (896 : ℝ) ≤ A := by
  have hκ : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h4 : ((K : ℝ) + 1) ^ 4 ≤ ((K : ℝ) + 1) ^ 7 := pow_le_pow_right₀ hκ (by norm_num)
  have h5 : ((K : ℝ) + 1) ^ 5 ≤ ((K : ℝ) + 1) ^ 7 := pow_le_pow_right₀ hκ (by norm_num)
  have h7 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 7 := one_le_pow₀ hκ
  have hp4 : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ 4 := by positivity
  have hp5 : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ 5 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **One step of the construction**, in terms of the invariant `os52Inv`. -/
theorem os52_inv_step {n h J K : ℕ} {N : ℕ → ℕ} (hN0 : N 0 = n)
    (hNs : ∀ j < J, N j = N (j + 1) + h) (hNJ : h ≤ N J)
    {s t C00 A : ℝ} (hs1 : s ≤ 1) (hC00 : 1 ≤ C00) (hA : 2 ^ 21 * ((K : ℝ) + 1) ^ 7 * C00 ≤ A)
    {P0 : Finset (ℤ × ℤ)} (hP0u : ∀ p ∈ P0, OSUnitCell n p)
    (hup : ∀ l l', l ≤ l' → l' ≤ n → ∀ Q : ℤ × ℤ,
      ((((P0.filter fun p => osAnc l n p = Q).image (osAnc l' n)).card : ℕ) : ℝ) ≤
        C00 * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ)))
    (j : ℕ) (x : OS52Cfg) (hx : os52Inv n J K N s t C00 A P0 j x) :
    ∃ y, os52Spec h J K N t A j x y ∧ os52Inv n J K N s t C00 A P0 (j + 1) (os52Next N j y) := by
  classical
  by_cases hj : j < J
  swap
  · exact ⟨⟨∅, fun _ => ∅, fun _ => ∅, fun _ => ∅, 0, 0, fun _ => 0⟩, fun h' => absurd h' hj,
      fun h' => absurd h' (by omega)⟩
  obtain ⟨hPu, hPsub, hPlow, ⟨C, hC1, hCle, hTf⟩, hM, hPK, hTK⟩ := hx hj.le
  obtain ⟨hA1, hA8, hA64, hA512, hA186, -, -, -, -⟩ := os52_consts hC00 hA
  have hA0 : 0 ≤ A := by linarith
  have hNj := hNs j hj
  have hh : h ≤ N (j + 1) := hNJ.trans (os52_level_anti hNs (j + 1) J hj le_rfl)
  have hNn : N j ≤ n := hN0 ▸ os52_level_anti hNs 0 j (Nat.zero_le _) hj.le
  have hL : (0 : ℝ) ≤ A ^ (j + 1) := pow_nonneg hA0 _
  obtain ⟨Ph, hPhsub, Tp, TΔf, TQ, MΔ, k, MQ, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12,
    o13⟩ := os52_step (m := N (j + 1)) (K := K) hh hNj hNn hs1 hC1 hL hP0u hup hPu hPsub hPlow hTf
      hM hPK hTK
  have hstep : 8 * ((K : ℝ) + 1) ^ 5 * C00 * A ^ (j + 1) ≤ A ^ (j + 2) := by
    rw [show A ^ (j + 2) = A * A ^ (j + 1) by ring]
    exact mul_le_mul_of_nonneg_right hA8 hL
  have hstep' : 512 * ((K : ℝ) + 1) ^ 7 * C00 * A ^ (j + 1) ≤ A ^ (j + 2) := by
    rw [show A ^ (j + 2) = A * A ^ (j + 1) by ring]
    exact mul_le_mul_of_nonneg_right hA512 hL
  refine ⟨⟨Ph, Tp, TΔf, TQ, MΔ, k, MQ⟩, fun _ => ⟨hPhsub, o8, ?_, o10, o11, o12, ?_⟩,
    fun _ => ⟨o1, o2, ?_, ⟨64 * ((K : ℝ) + 1) ^ 4 * C, ?_, ?_, o4⟩, o5, o6, o7⟩⟩
  · intro Q hQ
    exact (o9 Q hQ).trans (mul_le_mul_of_nonneg_right hstep' (Nat.cast_nonneg _))
  · intro Q hQ
    refine (o13 Q hQ).trans ?_
    have h0 : (0 : ℝ) ≤ ((x.P.biUnion x.Tf).card : ℝ) * MΔ * MQ Q := by positivity
    calc 186368 * ((K : ℝ) + 1) ^ 5 * (x.P.biUnion x.Tf).card * MΔ * MQ Q
        = 186368 * ((K : ℝ) + 1) ^ 5 * (((x.P.biUnion x.Tf).card : ℝ) * MΔ * MQ Q) := by ring
      _ ≤ A * (((x.P.biUnion x.Tf).card : ℝ) * MΔ * MQ Q) := mul_le_mul_of_nonneg_right hA186 h0
      _ = _ := by ring
  · show (2 : ℝ) ^ (t * (N (j + 1) : ℝ)) ≤ A ^ (j + 1 + 1) * (Ph.image (osAnc (N (j + 1)) (N j))).card
    rw [show j + 1 + 1 = j + 2 by ring]
    exact o3.trans (mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _))
  · have h64 : (1 : ℝ) ≤ 64 * ((K : ℝ) + 1) ^ 4 :=
      by nlinarith [one_le_pow₀ (n := 4) (show (1 : ℝ) ≤ (K : ℝ) + 1 by
        linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])]
    nlinarith
  · have hκ : (0 : ℝ) ≤ 64 * ((K : ℝ) + 1) ^ 4 := by positivity
    calc 64 * ((K : ℝ) + 1) ^ 4 * C ≤ 64 * ((K : ℝ) + 1) ^ 4 * (A ^ j * C00) :=
          mul_le_mul_of_nonneg_left hCle hκ
      _ ≤ A * (A ^ j * C00) :=
          mul_le_mul_of_nonneg_right hA64 (mul_nonneg (pow_nonneg hA0 _) (by linarith))
      _ = A ^ (j + 1) * C00 := by ring

end

end Kolmogorov.PointToSet
