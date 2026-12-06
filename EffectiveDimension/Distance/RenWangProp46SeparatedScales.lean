/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW46Pigeon

/-!
# Ren–Wang, Proposition 4.6: the main case with explicit losses

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Proposition 4.6 (text l. 723–787).

At `Δ = 2^{-ν · 4L0}` the chain is: `P` uniform at the levels `νk` (`rw46_uniform`, loss `Λ₀ = (4n+2)^{4L0+1}`),
the refinement `rw46_refine` (loss `4Λ`), the parity class (`rw46_parity`, loss `4`), `P` uniform at the levels `4νk`
(loss `(4n+2)^{L0+1}`), item (1) of Lemma 4.8 (`rw46_item1`, under the numeric condition `hbig`), and the pigeonholes
`rw46_pigeon`. The output is the three-way bound with one explicit polynomial loss `rw46W`:
`|P| M ≤ W |T|`, `M 2^{n - 2n/L0} ≤ W |T|` or `|P| M³ ≤ W 2^{5n/L0} |T|²`.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- The loss of the first uniformization. -/
def rw46Λ0 (n L0 : ℕ) : ℝ := (4 * (n : ℝ) + 2) ^ (4 * L0 + 1)

/-- `|P| ≤ rw46Lt · |P6|`. -/
def rw46Lt (n K L0 : ℕ) : ℝ := rw46Λ0 n L0 * (16 * rw46Λ K L0 * (4 * (n : ℝ) + 2) ^ (L0 + 1))

/-- The total polynomial loss. -/
def rw46W (n K L0 : ℕ) (C C5 : ℝ) : ℝ :=
  rw46Lt n K L0 * (4 * rw46Λ K L0) ^ 3 *
    (4 * rw46B n K L0 (rw46Λ0 n L0 * C) * (2 * (n : ℝ) + 1) ^ 3) ^ 3 * max C5 1

theorem rw46Λ0_ge (n L0 : ℕ) : 1 ≤ rw46Λ0 n L0 := by
  unfold rw46Λ0
  exact one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

theorem rw46Lt_ge (n K L0 : ℕ) : 1 ≤ rw46Lt n K L0 := by
  unfold rw46Lt
  have h1 := rw46Λ0_ge n L0
  have h2 := rw46Λ_ge K L0
  have h3 : (1 : ℝ) ≤ (4 * (n : ℝ) + 2) ^ (L0 + 1) :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have : (1 : ℝ) ≤ 16 * rw46Λ K L0 * (4 * (n : ℝ) + 2) ^ (L0 + 1) := by nlinarith
  nlinarith

theorem rw46B_ge {n K L0 : ℕ} {C : ℝ} : 1 ≤ rw46B n K L0 C := by
  unfold rw46B
  have h2 := rw46Λ_ge K L0
  have : (0 : ℝ) ≤ 10800 * n * (2 * rw46Λ K L0 * C) ^ 2 := by positivity
  nlinarith

/-- The three factors of `rw46W` are `≥ 1`. -/
theorem rw46W_parts {n K L0 : ℕ} {C : ℝ} :
    1 ≤ 4 * rw46Λ K L0 ∧ 1 ≤ 4 * rw46B n K L0 (rw46Λ0 n L0 * C) * (2 * (n : ℝ) + 1) ^ 3 := by
  have h2 := rw46Λ_ge K L0
  have hB := rw46B_ge (n := n) (K := K) (L0 := L0) (C := rw46Λ0 n L0 * C)
  have hN : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 3 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  constructor
  · linarith
  · nlinarith

private theorem rw46_lift_bounds
    {p q M m t Tc L Λ B N Y C5 W E2 E5 : ℝ}
    (hP6pos : 0 < q) (hm : 0 < m) (ht : 0 ≤ t)
    (hT0 : 0 ≤ Tc) (hLt : 1 ≤ L) (hW1 : 1 ≤ 4 * Λ)
    (hB1 : 1 ≤ B) (hN1 : 1 ≤ N) (hW2 : 1 ≤ Y)
    (hC5 : 0 < C5) (hE50 : 0 ≤ E5)
    (hY : Y = 4 * B * N ^ 3)
    (hW : W = L * (4 * Λ) ^ 3 * Y ^ 3 * max C5 1)
    (hPLt : p ≤ L * q) (hmM : M = 4 * Λ * m) (hT6 : t ≤ Tc)
    (hpg : q * m ≤ Y * t ∨ m * E2 ≤ 2 * B * N ^ 3 * t ∨
      (q * m) ^ 3 ≤ (2 * B * N ^ 2) ^ 3 * (C5 * N ^ 3 * q ^ 2 * E5) * t ^ 2) :
    p * M ≤ W * Tc ∨ M * E2 ≤ W * Tc ∨ p * M ^ 3 ≤ W * E5 * Tc ^ 2 := by
  have hΛg : 0 ≤ Λ := by linarith
  have hC51 : 1 ≤ max C5 1 := le_max_right _ _
  have hC5m : C5 ≤ max C5 1 := le_max_left _ _
  rcases hpg with hi | hi | hi
  · left
    calc p * M ≤ L * q * (4 * Λ * m) := by rw [hmM]; gcongr
      _ = L * (4 * Λ) * (q * m) := by ring
      _ ≤ L * (4 * Λ) * (Y * Tc) := by
          refine mul_le_mul_of_nonneg_left (hi.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hT6 (by positivity)
      _ = L * (4 * Λ) * Y * 1 * Tc := by ring
      _ ≤ L * (4 * Λ) ^ 3 * Y ^ 3 * max C5 1 * Tc := by
          gcongr
          · exact le_self_pow₀ hW1 (by norm_num)
          · exact le_self_pow₀ hW2 (by norm_num)
      _ = W * Tc := by rw [hW]
  · right; left
    calc M * E2 = 4 * Λ * (m * E2) := by
          rw [hmM]; ring
      _ ≤ 4 * Λ * (Y * Tc) := by
          refine mul_le_mul_of_nonneg_left (hi.trans ?_) (by positivity)
          have h0 : 0 ≤ B * N ^ 3 := by positivity
          have h2Y : 2 * B * N ^ 3 ≤ Y := by
            rw [hY]; linarith [show 2 * B * N ^ 3 = 2 * (B * N ^ 3) by ring,
              show 4 * B * N ^ 3 = 4 * (B * N ^ 3) by ring]
          exact (mul_le_mul_of_nonneg_left hT6 (by positivity)).trans
            (mul_le_mul_of_nonneg_right h2Y hT0)
      _ = 1 * (4 * Λ) * Y * 1 * Tc := by ring
      _ ≤ L * (4 * Λ) ^ 3 * Y ^ 3 * max C5 1 * Tc := by
          gcongr
          · exact le_self_pow₀ hW1 (by norm_num)
          · exact le_self_pow₀ hW2 (by norm_num)
      _ = W * Tc := by rw [hW]
  · right; right
    -- `|P6| m³ ≤ (2BN²)³ C5 N³ E5 |T|²`
    have hcube : q * m ^ 3 ≤ (2 * B * N ^ 2) ^ 3 * (C5 * N ^ 3 * E5) * Tc ^ 2 := by
      have h' : q ^ 2 * (q * m ^ 3) ≤
          q ^ 2 * ((2 * B * N ^ 2) ^ 3 * (C5 * N ^ 3 * E5) * Tc ^ 2) := by
        calc q ^ 2 * (q * m ^ 3) = (q * m) ^ 3 := by ring
          _ ≤ (2 * B * N ^ 2) ^ 3 * (C5 * N ^ 3 * q ^ 2 * E5) *
              t ^ 2 := hi
          _ ≤ (2 * B * N ^ 2) ^ 3 * (C5 * N ^ 3 * q ^ 2 * E5) * Tc ^ 2 := by gcongr
          _ = q ^ 2 * ((2 * B * N ^ 2) ^ 3 * (C5 * N ^ 3 * E5) * Tc ^ 2) := by ring
      exact le_of_mul_le_mul_left h' (by positivity)
    have hYc : (2 * B * N ^ 2) ^ 3 * N ^ 3 ≤ Y ^ 3 := by
      rw [hY, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have h0 : 0 ≤ B * N ^ 3 := by positivity
      linarith [show 2 * B * N ^ 2 * N = 2 * (B * N ^ 3) by ring, show 4 * B * N ^ 3 = 4 * (B * N ^ 3) by ring]
    calc p * M ^ 3 ≤ L * q * (4 * Λ * m) ^ 3 := by rw [hmM]; gcongr
      _ = L * (4 * Λ) ^ 3 * (q * m ^ 3) := by ring
      _ ≤ L * (4 * Λ) ^ 3 * ((2 * B * N ^ 2) ^ 3 * (C5 * N ^ 3 * E5) * Tc ^ 2) := by gcongr
      _ = L * (4 * Λ) ^ 3 * ((2 * B * N ^ 2) ^ 3 * N ^ 3) * C5 * E5 * Tc ^ 2 := by ring
      _ ≤ L * (4 * Λ) ^ 3 * Y ^ 3 * max C5 1 * E5 * Tc ^ 2 := by gcongr
      _ = W * E5 * Tc ^ 2 := by rw [hW]

/-- **Proposition 4.6, main case**, with the losses explicit. -/
theorem renWang_prop46_separatedScales {L0 : ℕ} (hL0 : 2 ≤ L0) : ∃ C5 : ℝ, 0 < C5 ∧
    ∀ (n ν a K : ℕ) (s C : ℝ) (M : ℕ) (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
    1 ≤ ν → ν * (4 * L0) + 5 ≤ n → 3 ≤ a → a ≤ ν → 14 * (ν * (4 * L0)) ≤ (2 ^ a - 5) ^ 2 →
    0 ≤ s → s ≤ 1 → 1 ≤ C → (∀ p ∈ P, OSUnitCell n p) → P.Nonempty →
    (∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T) →
    RWSemiWellSpaced n (ν * (4 * L0)) s C P → P.card ≤ 2 ^ K → (P.biUnion Tf).card ≤ 2 ^ K →
    rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * (rw46Λ0 n L0 * C)) ^ 2 *
      (32 * rw46Λ K L0 * (4 * (n : ℝ) + 2) ^ (L0 + 1)) ≤ 2 ^ (3 * ν) →
    (P.card : ℝ) * M ≤ rw46W n K L0 C C5 * (P.biUnion Tf).card ∨
    (M : ℝ) * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) ≤ rw46W n K L0 C C5 * (P.biUnion Tf).card ∨
    (P.card : ℝ) * (M : ℝ) ^ 3 ≤
      rw46W n K L0 C C5 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) * ((P.biUnion Tf).card : ℝ) ^ 2 := by
  obtain ⟨C5, hC5, hpig⟩ := rw46_pigeon hL0
  refine ⟨C5, hC5, ?_⟩
  intro n ν a K s C M P Tf hν hn ha haν h14 hs hs1 hC hP hne hTf hsp hPK hTK hbig
  have hln : ν * (4 * L0) ≤ n := by omega
  have hl : 4 * ν * L0 = ν * (4 * L0) := by ring
  set Λ0 := rw46Λ0 n L0 with hΛ0
  set Λ := rw46Λ K L0 with hΛ
  have hΛ0g : 1 ≤ Λ0 := rw46Λ0_ge n L0
  have hΛg : 1 ≤ Λ := rw46Λ_ge K L0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- first uniformization
  obtain ⟨Pu, hPuP, hPune, hUu, hPu⟩ := rw46_uniform (μ := ν) (L0 := 4 * L0) hln hne
  have hspu : RWSemiWellSpaced n (ν * (4 * L0)) s (Λ0 * C) Pu :=
    hsp.subset hPuP hΛ0g (by linarith) hPu
  have hCu : 1 ≤ Λ0 * C := by nlinarith
  -- refinement
  obtain ⟨PΔ, P4, T4, hP4, hPΔ, hT4, hP4Δ, hcard4, hM4, hmult, hnear⟩ :=
    rw46_refine (a := a) (K := K) hln (by omega) haν
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)) h14 hs hs1 hCu
      (fun p hp => hP p (hPuP hp)) hPune
      (fun p hp => ⟨(hTf p (hPuP hp)).1.mono_const (by nlinarith), (hTf p (hPuP hp)).2⟩) hspu
      ((card_le_card hPuP).trans hPK)
      ((card_le_card (biUnion_subset_biUnion_of_subset_left _ hPuP)).trans hTK)
  -- parity
  obtain ⟨P5, hP5, hcard5, hsep5⟩ := rw46_parity (ν * (4 * L0)) n P4
  have hPupos : (0 : ℝ) < Pu.card := by exact_mod_cast hPune.card_pos
  have hP5ne : P5.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < P5.card := by nlinarith
    exact_mod_cast this
  -- second uniformization
  obtain ⟨P6, hP6, hP6ne, hU6, hcard6⟩ :=
    rw46_uniform (μ := 4 * ν) (L0 := L0) (n := n) (hl.trans_le hln) hP5ne
  have hP6P4 : P6 ⊆ P4 := hP6.trans hP5
  have hP6Pu : P6 ⊆ Pu := hP6P4.trans hP4
  have hP6P : P6 ⊆ P := hP6Pu.trans hPuP
  set Nn : ℝ := (4 * (n : ℝ) + 2) ^ (L0 + 1) with hNn
  have hNn1 : 1 ≤ Nn := one_le_pow₀ (by linarith)
  have hPu6 : (Pu.card : ℝ) ≤ 16 * Λ * Nn * P6.card := by
    calc (Pu.card : ℝ) ≤ 4 * Λ * P4.card := hcard4
      _ ≤ 4 * Λ * (4 * P5.card) := by gcongr
      _ ≤ 4 * Λ * (4 * (Nn * P6.card)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard6 (by norm_num)) (by linarith)
      _ = 16 * Λ * Nn * P6.card := by ring
  have hPLt : (P.card : ℝ) ≤ rw46Lt n K L0 * P6.card := by
    calc (P.card : ℝ) ≤ Λ0 * Pu.card := hPu
      _ ≤ Λ0 * (16 * Λ * Nn * P6.card) := by gcongr
      _ = rw46Lt n K L0 * P6.card := by rw [rw46Lt]; ring
  -- `M ≥ 1`
  obtain ⟨p0, hp0⟩ := hne
  have hM1 : (1 : ℝ) ≤ M := by
    have := (hTf p0 hp0).1.1.card_pos
    rw [(hTf p0 hp0).2.1] at this
    exact_mod_cast this
  have h4Λ : (0 : ℝ) < 4 * Λ := by linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = M / (4 * Λ) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact div_pos (by linarith) h4Λ
  have hmT : ∀ p ∈ P6, m ≤ ((T4 p).card : ℝ) := fun p hp => by
    have := hM4 p (hP6P4 hp)
    rw [hmdef, div_le_iff₀ h4Λ]; linarith
  have hmM : (M : ℝ) = 4 * Λ * m := by rw [hmdef]; field_simp
  clear hmdef
  set B := rw46B n K L0 (Λ0 * C) with hB
  -- item (1)
  have hX : ∀ X : ℝ, X = rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * (Λ0 * C)) ^ 2 * 2 ^ ν →
      X * (2 * Pu.card) ≤ 2 ^ (4 * ν) * P6.card := by
    intro X hXd
    have hG : 0 ≤ rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * (Λ0 * C)) ^ 2 :=
      mul_nonneg (pow_nonneg (le_trans zero_le_one (rw44Γ_ge a K).1) _) (sq_nonneg _)
    have hbig' : rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * (Λ0 * C)) ^ 2 *
        (32 * Λ * Nn) ≤ 2 ^ (3 * ν) := hbig
    rw [hXd]
    calc rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * (Λ0 * C)) ^ 2 * 2 ^ ν * (2 * Pu.card)
        ≤ rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * (Λ0 * C)) ^ 2 * 2 ^ ν *
          (2 * (16 * Λ * Nn * P6.card)) := by gcongr
      _ = rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * (Λ0 * C)) ^ 2 * (32 * Λ * Nn) *
          (2 ^ ν * P6.card) := by ring
      _ ≤ 2 ^ (3 * ν) * (2 ^ ν * P6.card) := by gcongr
      _ = 2 ^ (4 * ν) * P6.card := by
          rw [show 4 * ν = 3 * ν + ν by ring, pow_add]; ring
  have h1 : ∀ p ∈ P6, ∀ T ∈ T4 p, ∀ k, 1 ≤ k → k ≤ L0 → RWItem1 (4 * ν) (4 * ν * k) n P6 id T := by
    intro p hp T hT k hk1 hk
    have e : 4 * ν * k = ν * (4 * k) := by ring
    rw [e]
    exact rw46_item1 (k' := 4 * k) ha (by omega) hln hP6Pu hP6ne hPΔ
      (fun q hq => hP4Δ q (hP6P4 hq)) (hUu (4 * k) (by omega))
      (hnear (4 * k) (by omega) (by omega) p (hP6P4 hp) T hT) (hX _ rfl)
  -- the pigeonholes
  have hpg := hpig (4 * ν) n P6 T4 B m (by omega) (by rw [hl]; omega) hP6ne
    (fun p hp => hP p (hP6P hp)) (fun k hk1 hk => hU6 k hk)
    (by rw [hl]; exact fun i hi i' hi' h => hsep5 i (hP6 hi) i' (hP6 hi') h)
    (fun p hp T hT => (hTf p (hP6P hp)).2.2 T (hT4 p (hP6P4 hp) hT)) h1
    (by
      intro T Q
      rw [hl]
      refine le_trans ?_ (hmult T Q)
      exact_mod_cast card_le_card (filter_subset_filter _ hP6P4))
    hm hmT
  -- back to `P`, `M`, `T`
  set Tc : ℝ := ((P.biUnion Tf).card : ℝ) with hTc
  have hT6 : ((P6.biUnion T4).card : ℝ) ≤ Tc := by
    have : P6.biUnion T4 ⊆ P.biUnion Tf := by
      intro T hT
      obtain ⟨p, hp, hTp⟩ := mem_biUnion.mp hT
      exact mem_biUnion.mpr ⟨p, hP6P hp, hT4 p (hP6P4 hp) hTp⟩
    rw [hTc]; exact_mod_cast card_le_card this
  set N : ℝ := 2 * (n : ℝ) + 1 with hN
  obtain ⟨hW1, hW2⟩ := rw46W_parts (n := n) (K := K) (L0 := L0) (C := C)
  have hLt := rw46Lt_ge n K L0
  set Y : ℝ := 4 * B * N ^ 3 with hY
  have hW : rw46W n K L0 C C5 = rw46Lt n K L0 * (4 * Λ) ^ 3 * Y ^ 3 * max C5 1 := rfl
  have hT0 : 0 ≤ Tc := Nat.cast_nonneg _
  have hB1 : 1 ≤ B := rw46B_ge
  have hN1 : 1 ≤ N := by rw [hN]; linarith
  exact rw46_lift_bounds (by exact_mod_cast hP6ne.card_pos)
    hm (Nat.cast_nonneg _) hT0 hLt hW1 hB1 hN1 hW2 hC5
    (by positivity) hY hW hPLt hmM hT6 hpg

end

end Kolmogorov.PointToSet
