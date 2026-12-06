/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSProp75Block

/-!
# Orponen–Shmerkin, Proposition 7.5: combining incidence estimates from multiple scales

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Proposition 7.5 and its proof
(text l. 1585–1835).

`os_prop_75`: let `P` be a nonempty set of level-`N` squares of `[0,1)²`, uniform for the scales
`0 = k 0 ≤ k 1 ≤ ⋯ ≤ k n = N`, with blocks that are normal (an `(s, CB_i)`-set between the scales),
good (`(t_i, CB_i, CB_i)`-regular for some `t_i ∈ [t, 2]`, of even length `≥ 2 h₀`, with
`D^{E(n)} C_T CB_i ≤ (Δ_{j-1}/Δ_j)^{c}`) or bad, and let `(P, T)` be an `(δ, s, C_T, M)`-nice
configuration. Then
`M ∏_j (Δ_{j-1}/Δ_j)^{g_j} ≤ D^{E(n)} C_T^n (∏_{j normal} CB_j) |T|`
with `g_j = s, s + c, 0` on normal, good, bad blocks, `E(n) = (n + 11)³` and any
`D ≥ 2^{25} (K + 1)`, `K ≥ 2N + 4`. This is (7.3): the losses `D^{E(n)} C_T^n` are the paper's
`[log(1/δ)]^{-C} δ^{C'λ}` (with `C_T = δ^{-λ}`), and normal blocks with
`CB_j = [log(1/δ)]^{C_P} (Δ_{j-1}/Δ_j)^{ϵ_N}` give the paper's `δ^{ϵ_N}`; bad blocks gain `0`
instead of the paper's `s - 1`.

The proof is the paper's induction on `n` (§7.2), done from the top block down, for a set inside one
cell of level `k r` (so no rescaling of `P` is needed): Proposition 5.2 (`os_induction_scales`) at
the scale `k (r+1)`, the coarse estimate `os75_coarse` ((7.11)–(7.13)), the uniformisation lemma
(`os_uniformisation`) inside one cell `Q̃` of level `k (r+1)`, the induction hypothesis for the fine
configuration, and (5.3). Unlike the paper we need no separate case `{2, …, n} ⊆ B` and no smallness
of `δ̄` (the losses are tracked in `D`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The exponent of the loss after `d` blocks. -/
def osE (d : ℕ) : ℕ := (d + 11) ^ 3

theorem osE_step (d : ℕ) : 6 + osE d + 4 * d + (d + 5) * d + 4 ≤ osE (d + 1) := by
  unfold osE; ring_nf; nlinarith [Nat.zero_le (d ^ 2), Nat.zero_le (d ^ 3), Nat.zero_le d]

theorem osE_step' (d : ℕ) : osE d + 4 + (d + 5) ≤ osE (d + 1) := by
  unfold osE; ring_nf; nlinarith [Nat.zero_le (d ^ 2), Nat.zero_le (d ^ 3), Nat.zero_le d]

theorem three_le_osE (d : ℕ) : 3 ≤ osE d := by
  unfold osE
  calc 3 ≤ 11 ^ 3 := by norm_num
    _ ≤ (d + 11) ^ 3 := Nat.pow_le_pow_left (by omega) 3

/-- The arithmetic of the induction step: (7.17) and (5.3). -/
theorem os75_combine {M MΔ MQ G1 Gt A B U0 Tc ℓ Y0 Y' CT CQ D W : ℝ} {d : ℕ}
    (hM : 0 ≤ M) (hMΔ : 0 < MΔ) (hMQ : 0 < MQ) (hGt : 0 ≤ Gt) (hA : 0 ≤ A)
    (hℓ : 0 ≤ ℓ) (hY0 : 0 ≤ Y0) (hY' : 0 ≤ Y') (hCT : 1 ≤ CT) (hCQ0 : 0 ≤ CQ)
    (hD : 1 ≤ D)
    (hcoarse : MΔ * G1 ≤ D ^ 6 * CT * ℓ * A)
    (hIH : MQ * Gt ≤ D ^ osE d * CQ ^ d * Y' * B)
    (h53 : A * B * M ≤ W * U0 * MΔ * MQ)
    (hW : W ≤ D ^ 4) (hCQ : CQ ≤ D ^ 4 * CT) (hY : Y' ≤ D ^ ((d + 5) * d) * Y0)
    (hU0 : U0 ≤ Tc) (hU00 : 0 ≤ U0) (hW0 : 0 ≤ W) :
    M * (G1 * Gt) ≤ D ^ osE (d + 1) * CT ^ (d + 1) * (ℓ * Y0) * Tc := by
  have hD0 : 0 ≤ D := by linarith
  have hCT0 : 0 ≤ CT := by linarith
  set Z := D ^ 6 * CT * ℓ * (D ^ osE d * CQ ^ d * Y') with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have h1 : M * (G1 * Gt) * (MΔ * MQ) ≤ Z * W * U0 * (MΔ * MQ) := by
    calc M * (G1 * Gt) * (MΔ * MQ) = M * ((MΔ * G1) * (MQ * Gt)) := by ring
      _ ≤ M * ((D ^ 6 * CT * ℓ * A) * (D ^ osE d * CQ ^ d * Y' * B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcoarse hIH (by positivity) (by positivity)) hM
      _ = Z * (A * B * M) := by rw [hZ]; ring
      _ ≤ Z * (W * U0 * MΔ * MQ) := mul_le_mul_of_nonneg_left h53 hZ0
      _ = Z * W * U0 * (MΔ * MQ) := by ring
  have h2 : M * (G1 * Gt) ≤ Z * W * U0 := le_of_mul_le_mul_right h1 (by positivity)
  have hCQd : CQ ^ d ≤ (D ^ 4 * CT) ^ d := pow_le_pow_left₀ hCQ0 hCQ d
  have hZle : Z ≤ D ^ (6 + osE d + 4 * d + (d + 5) * d) * CT ^ (d + 1) * (ℓ * Y0) := by
    calc Z = D ^ 6 * CT * ℓ * D ^ osE d * CQ ^ d * Y' := by rw [hZ]; ring
      _ ≤ D ^ 6 * CT * ℓ * D ^ osE d * (D ^ 4 * CT) ^ d * (D ^ ((d + 5) * d) * Y0) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hCQd (by positivity)) hY hY'
            (by positivity)
      _ = D ^ (6 + osE d + 4 * d + (d + 5) * d) * CT ^ (d + 1) * (ℓ * Y0) := by
          rw [mul_pow, ← pow_mul]; ring
  calc M * (G1 * Gt) ≤ Z * W * U0 := h2
    _ ≤ (D ^ (6 + osE d + 4 * d + (d + 5) * d) * CT ^ (d + 1) * (ℓ * Y0)) * D ^ 4 * Tc := by
        apply mul_le_mul (mul_le_mul hZle hW hW0 (by positivity)) hU0 hU00 (by positivity)
    _ = D ^ (6 + osE d + 4 * d + (d + 5) * d + 4) * CT ^ (d + 1) * (ℓ * Y0) * Tc := by
        rw [pow_add D _ 4]; ring
    _ ≤ D ^ osE (d + 1) * CT ^ (d + 1) * (ℓ * Y0) * Tc := by
        apply mul_le_mul_of_nonneg_right _ (hU00.trans hU0)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ hD (osE_step d)

/-- The statement of Proposition 7.5 for the blocks `r ≤ i < n = r + d`, for a set inside one
level-`k r` cell `R`. -/
def OS75Claim (s t c : ℝ) (h₀ n N : ℕ) (k : ℕ → ℕ) (ty : ℕ → OSBlockType) (tb : ℕ → ℝ) (D : ℝ)
    (d r : ℕ) : Prop :=
  ∀ (CB : ℕ → ℝ) (R : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (Nf : ℕ → ℕ) (CT : ℝ) (T : Finset (ℤ × ℤ))
    (M : ℕ), (∀ i, 1 ≤ CB i) → P.Nonempty → (∀ p ∈ P, osAnc (k r) N p = R) →
    OSUniformOn k Nf r n N P →
    (∀ i, r ≤ i → i < n → OSBlockHyp k N s t c h₀ ty tb CB (D ^ osE d * CT) P i) →
    1 ≤ CT → OSNice (N - k r) s CT M (P.image (osResc (k r) N R)) T →
    (M : ℝ) * ∏ i ∈ Ico r n, FrostmanDyadic.side (k (i + 1) - k i) ^ (-osGain s c (ty i)) ≤
      D ^ osE d * CT ^ d * (∏ i ∈ Ico r n, osLoss (ty i) (CB i)) * (T.card : ℝ)

theorem os75_base {s t c : ℝ} {h₀ n N : ℕ} {k : ℕ → ℕ} {ty : ℕ → OSBlockType} {tb : ℕ → ℝ}
    {D : ℝ} (hD : 1 ≤ D) : OS75Claim s t c h₀ n N k ty tb D 0 n := by
  intro CB R P Nf CT T M hCB hne hR hU hB hCT hNice
  rw [Ico_self, prod_empty, prod_empty, pow_zero, mul_one, mul_one, mul_one]
  obtain ⟨p, hp⟩ := hne
  obtain ⟨Tp, hTpT, -, hcard, -⟩ := hNice _ (mem_image_of_mem _ hp)
  have hMT : (M : ℝ) ≤ T.card := by rw [← hcard]; exact_mod_cast card_le_card hTpT
  have : 1 ≤ D ^ osE 0 := one_le_pow₀ hD
  nlinarith [Nat.cast_nonneg (α := ℝ) T.card]

/-- Uniformisation inflates the block constants by at most `D^(d+5)`. -/
private theorem os75_uniformisation_loss {n N K d r : ℕ} {k : ℕ → ℕ} {D F X : ℝ}
    (hk : Monotone k) (hkn : k n = N) (hNK : 2 * N + 4 ≤ K)
    (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) (hr : r + (d + 1) = n)
    (hF : F = ∏ j ∈ Ico (r + 1) n, (4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2))
    (hX : X = 64 * ((K : ℝ) + 1) ^ 5 * F) :
    1 ≤ X ∧ X ≤ D ^ (d + 5) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) K]
  have hcardIco : (Ico (r + 1) n).card = d := by rw [Nat.card_Ico]; omega
  have hfac : ∀ j ∈ Ico (r + 1) n, 1 ≤ 4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2 ∧
      4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2 ≤ D := by
    intro j hj
    obtain ⟨-, hj2⟩ := mem_Ico.mp hj
    have hkj : k (j + 1) ≤ N := hkn ▸ hk (by omega : j + 1 ≤ n)
    have h1 : ((k (j + 1) - k j : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : k (j + 1) - k j ≤ K)
    have h0 := Nat.cast_nonneg (α := ℝ) (k (j + 1) - k j)
    refine ⟨by linarith only [h0], ?_⟩
    linarith only [hD, h1, hK1]
  have hF1 : 1 ≤ F := by
    rw [hF]
    calc (1 : ℝ) = ∏ j ∈ Ico (r + 1) n, (1 : ℝ) := prod_const_one.symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun j hj => (hfac j hj).1
  have hFD : F ≤ D ^ d := by
    rw [hF, ← hcardIco, ← prod_const]
    exact prod_le_prod₀ (fun j hj => zero_le_one.trans (hfac j hj).1) fun j hj => (hfac j hj).2
  have h64 : 64 * ((K : ℝ) + 1) ^ 5 ≤ D ^ 5 := by
    have h4 : 4 * ((K : ℝ) + 1) ≤ D := by linarith only [hD, hK1]
    calc 64 * ((K : ℝ) + 1) ^ 5 ≤ 1024 * ((K : ℝ) + 1) ^ 5 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (4 * ((K : ℝ) + 1)) ^ 5 := by ring
      _ ≤ D ^ 5 := pow_le_pow_left₀ (by positivity) h4 5
  have hX1 : 1 ≤ X := by
    have : 1 ≤ 64 * ((K : ℝ) + 1) ^ 5 := by
      have : 1 ≤ ((K : ℝ) + 1) ^ 5 := one_le_pow₀ hK1
      linarith only [this]
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le this hF1
  have hXD : X ≤ D ^ (d + 5) := by
    rw [hX, pow_add, mul_comm (D ^ d)]
    exact mul_le_mul h64 hFD (zero_le_one.trans hF1)
      ((show 0 ≤ 64 * ((K : ℝ) + 1) ^ 5 by positivity).trans h64)
  exact ⟨hX1, hXD⟩

/-- The fine tube constant and the (5.3) loss fit within the induction budget. -/
private theorem os75_fine_costs {K d : ℕ} {D CT X CQ : ℝ}
    (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) (hCT : 1 ≤ CT)
    (hX1 : 1 ≤ X) (hXD : X ≤ D ^ (d + 5))
    (hCQ : CQ = 98 * (4704 * (64 * ((K : ℝ) + 1) ^ 3) * ((K : ℝ) + 1) * CT)) :
    CQ ≤ D ^ 4 * CT ∧ 1 ≤ CQ ∧
    D ^ osE d * CQ * X ≤ D ^ osE (d + 1) * CT ∧
    46592 * ((K : ℝ) + 1) ^ 4 ≤ D ^ 4 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) K]
  have hDK : (K : ℝ) + 1 ≤ D := by linarith only [hD, hK1]
  have hD1 : 1 ≤ D := hK1.trans hDK
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hCT0 : 0 ≤ CT := zero_le_one.trans hCT
  have hCQle : CQ ≤ D ^ 4 * CT := by
    have h1 : 29503488 * ((K : ℝ) + 1) ≤ D := by linarith only [hD, hK1]
    have h2 : ((K : ℝ) + 1) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) hDK 3
    have h3 : 0 ≤ ((K : ℝ) + 1) ^ 3 := by positivity
    calc CQ = (29503488 * ((K : ℝ) + 1)) * ((K : ℝ) + 1) ^ 3 * CT := by rw [hCQ]; ring
      _ ≤ D * D ^ 3 * CT := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 hD0) hCT0
      _ = D ^ 4 * CT := by ring
  have hCQ1 : 1 ≤ CQ := by
    have h4 : 1 ≤ ((K : ℝ) + 1) ^ 4 * CT := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) hCT
    have e : CQ = 29503488 * (((K : ℝ) + 1) ^ 4 * CT) := by rw [hCQ]; ring
    rw [e]; linarith only [h4]
  have hΛ : D ^ osE d * CQ * X ≤ D ^ osE (d + 1) * CT := by
    calc D ^ osE d * CQ * X ≤ D ^ osE d * (D ^ 4 * CT) * D ^ (d + 5) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hCQle (by positivity)) hXD (zero_le_one.trans hX1)
            (by positivity)
      _ = D ^ (osE d + 4 + (d + 5)) * CT := by rw [pow_add, pow_add]; ring
      _ ≤ D ^ osE (d + 1) * CT :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (osE_step' d)) hCT0
  have hW : 46592 * ((K : ℝ) + 1) ^ 4 ≤ D ^ 4 := by
    have h1 : 46592 * ((K : ℝ) + 1) ≤ D := by linarith only [hD, hK1]
    have h2 : ((K : ℝ) + 1) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) hDK 3
    calc 46592 * ((K : ℝ) + 1) ^ 4 = (46592 * ((K : ℝ) + 1)) * ((K : ℝ) + 1) ^ 3 := by ring
      _ ≤ D * D ^ 3 := mul_le_mul h1 h2 (by positivity) hD0
      _ = D ^ 4 := by ring
  exact ⟨hCQle, hCQ1, hΛ, hW⟩

/-- Passing to the uniformly selected fine squares multiplies the total block loss by at most
`D^((d+5)*d)`. -/
private theorem os75_fine_loss_product {r n d : ℕ} {ty : ℕ → OSBlockType} {CB : ℕ → ℝ}
    {X D : ℝ} (hr : r + (d + 1) = n) (hCB : ∀ i, 1 ≤ CB i) (hX1 : 1 ≤ X)
    (hXD : X ≤ D ^ (d + 5)) :
    ∏ i ∈ Ico (r + 1) n, osLoss (ty i) (X * CB i) ≤
      D ^ ((d + 5) * d) * ∏ i ∈ Ico (r + 1) n, osLoss (ty i) (CB i) := by
  have hcardIco : (Ico (r + 1) n).card = d := by rw [Nat.card_Ico]; omega
  calc ∏ i ∈ Ico (r + 1) n, osLoss (ty i) (X * CB i)
      ≤ ∏ i ∈ Ico (r + 1) n, (X * osLoss (ty i) (CB i)) :=
        prod_le_prod₀ (fun i _ => zero_le_one.trans (one_le_osLoss (ty := ty i)
          (one_le_mul_of_one_le_of_one_le hX1 (hCB i))))
          fun i _ => osLoss_mul_le hX1
    _ = X ^ d * ∏ i ∈ Ico (r + 1) n, osLoss (ty i) (CB i) := by
        rw [prod_mul_distrib, prod_const, hcardIco]
    _ ≤ (D ^ (d + 5)) ^ d * ∏ i ∈ Ico (r + 1) n, osLoss (ty i) (CB i) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hX1) hXD d)
          (prod_nonneg fun i _ => zero_le_one.trans (one_le_osLoss (ty := ty i) (hCB i)))
    _ = D ^ ((d + 5) * d) * ∏ i ∈ Ico (r + 1) n, osLoss (ty i) (CB i) := by rw [← pow_mul]

/-- Pulling a selected coarse cell back to the original coordinates preserves its two square
fibres and identifies the fine rescaling inside that cell. -/
private theorem os75_fine_cell {a b m N : ℕ} {R Q Qt q1 : ℤ × ℤ}
    {P P0 P1 PQ S : Finset (ℤ × ℤ)}
    (hab : a + m = b) (hbN : b ≤ N)
    (hP0 : P0 = P.image (osResc a N R)) (hP1P0 : P1 ⊆ P0) (hq1 : q1 ∈ P1)
    (hQdef : Q = osAnc m (N - a) q1) (hQt : Qt = osUnresc m R Q)
    (hPQ : PQ = P.filter (fun p => osAnc b N p = Qt))
    (hS : S = P.filter (fun p => osResc a N R p ∈ P1 ∧ osAnc b N p = Qt))
    (hcomm : ∀ p, osAnc m (N - a) (osResc a N R p) = osResc a b R (osAnc b N p)) :
    P0.filter (fun q => osAnc m (N - a) q = Q) = PQ.image (osResc a N R) ∧
    P1.filter (fun q => osAnc m (N - a) q = Q) = S.image (osResc a N R) ∧
    S ⊆ PQ ∧ S.Nonempty ∧
    (∀ p, osResc m (N - a) Q (osResc a N R p) = osResc b N Qt p) := by
  classical
  have hP1image : P1 ⊆ P.image (osResc a N R) := hP0 ▸ hP1P0
  have hQtQ : osResc a b R Qt = Q := by
    rw [hQt, ← hab, osResc_osUnresc]
  have hcomp : ∀ p, osResc m (N - a) Q (osResc a N R p) = osResc b N Qt p := by
    intro p
    have habN : a + m ≤ N := hab.symm ▸ hbN
    have h := osResc_osResc (a := a) (m := m) (N := N) habN R Q p
    simpa only [hab, hQt] using h
  have hiff : ∀ p, osAnc m (N - a) (osResc a N R p) = Q ↔ osAnc b N p = Qt := by
    intro p
    rw [hcomm, ← hQtQ]
    exact (osResc_injective _ _ R).eq_iff
  have he1 : P0.filter (fun q => osAnc m (N - a) q = Q) = PQ.image (osResc a N R) := by
    rw [hP0, filter_image, hPQ]
    congr 1
    exact filter_congr fun p _ => hiff p
  have he2 : P1.filter (fun q => osAnc m (N - a) q = Q) = S.image (osResc a N R) := by
    rw [hS]
    ext q
    constructor
    · intro hq
      obtain ⟨hqP1, hqQ⟩ := mem_filter.mp hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hP1image hqP1)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, hqP1, (hiff p).mp hqQ⟩)
    · intro hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      obtain ⟨-, hp1, hpQ⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp1, (hiff p).mpr hpQ⟩
  have hSPQ : S ⊆ PQ := by
    rw [hS, hPQ]
    intro p hp
    obtain ⟨hpP, -, hpQ⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpP, hpQ⟩
  have hSne : S.Nonempty := by
    rw [hS]
    obtain ⟨p1, hp1, hp1q⟩ := mem_image.mp (hP1image hq1)
    refine ⟨p1, mem_filter.mpr ⟨hp1, hp1q ▸ hq1, (hiff p1).mp ?_⟩⟩
    rw [hp1q, hQdef]
  exact ⟨he1, he2, hSPQ, hSne, hcomp⟩

/-- **The induction step of §7.2.** -/
theorem os75_step {s t c : ℝ} {h₀ n N K : ℕ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t)
    (hG : OSGoodScale s t c h₀) {k : ℕ → ℕ} (hk : Monotone k) (hkn : k n = N)
    {ty : ℕ → OSBlockType} {tb : ℕ → ℝ} {D : ℝ} (hNK : 2 * N + 4 ≤ K)
    (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) {d r : ℕ} (hr : r + (d + 1) = n)
    (IH : OS75Claim s t c h₀ n N k ty tb D d (r + 1)) :
    OS75Claim s t c h₀ n N k ty tb D (d + 1) r := by
  classical
  intro CB R P Nf CT T M hCB hne hR hU hB hCT hNice
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hDK : (K : ℝ) + 1 ≤ D := by linarith only [hD, hK1]
  have hD1 : 1 ≤ D := hK1.trans hDK
  have hCT0 : 0 ≤ CT := zero_le_one.trans hCT
  have hlossnn : ∀ (S : Finset ℕ) (G : ℕ → ℝ), (∀ i, 1 ≤ G i) →
      0 ≤ ∏ i ∈ S, osLoss (ty i) (G i) :=
    fun S G hG' => prod_nonneg fun i _ => zero_le_one.trans (one_le_osLoss (ty := ty i) (hG' i))
  have hgnn : ∀ (S : Finset ℕ), 0 ≤ ∏ i ∈ S,
      FrostmanDyadic.side (k (i + 1) - k i) ^ (-osGain s c (ty i)) :=
    fun S => prod_nonneg fun i _ => side_rpow_nonneg _ _
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · subst hM0
    rw [Nat.cast_zero, zero_mul]
    have := hlossnn (Ico r n) CB hCB
    positivity
  have hrn : r < n := by omega
  have hk01 : k r ≤ k (r + 1) := hk (Nat.le_succ r)
  have hk1N : k (r + 1) ≤ N := hkn ▸ hk (by omega : r + 1 ≤ n)
  set m := k (r + 1) - k r with hm
  have hmN : m ≤ N - k r := by omega
  -- the configuration at level `N - k r`
  set P0 := P.image (osResc (k r) N R) with hP0
  have hP0u : ∀ q ∈ P0, OSUnitCell (N - k r) q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact osResc_unitCell (hR p hp)
  have hP0ne : P0.Nonempty := hne.image _
  choose! Tp hTpT hTp using hNice
  set T0 := P0.biUnion Tp with hT0
  have hT0T : T0 ⊆ T := biUnion_subset.mpr fun q hq => hTpT q hq
  have hT0K : T0.card ≤ 2 ^ K := by
    refine (card_tubes_union_le (n := N - k r) (S := T0) fun T' hT' => ?_).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    obtain ⟨q, hq, hT'q⟩ := mem_biUnion.mp hT'
    exact ⟨q, hP0u q hq, (hTp q hq).2.2 T' hT'q⟩
  have hP0K : P0.card ≤ 2 ^ K :=
    (card_unitCells_le hP0u).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨P1, hP1P0, -, TΔf, TQ, MΔ, MQ, hP1ne, hi1, hi2, -, hMΔ, hiii, -, hiv, h53⟩ :=
    os_induction_scales (m := m) (n := N - k r) (K := K) hmN hs1.le hCT hM P0 T0 hP0ne hP0u Tp
      (fun q hq => ⟨subset_biUnion_of_mem _ hq, (hTp q hq).1, (hTp q hq).2.1, (hTp q hq).2.2⟩)
      hP0K hT0K
  obtain ⟨q1, hq1⟩ := hP1ne
  set Q := osAnc m (N - k r) q1 with hQdef
  have hQ : Q ∈ P1.image (osAnc m (N - k r)) := mem_image_of_mem _ hq1
  have hcomm : ∀ p, osAnc m (N - k r) (osResc (k r) N R p) =
      osResc (k r) (k (r + 1)) R (osAnc (k (r + 1)) N p) := by
    intro p
    have := osAnc_osResc (m := k r) (a' := m) (N := N) (by omega) R p
    rwa [show k r + m = k (r + 1) by omega] at this
  /- the coarse configuration -/
  set PΔ := P1.image (osAnc m (N - k r)) with hPΔ
  set Pb := (P.image (osAnc (k (r + 1)) N)).image (osResc (k r) (k (r + 1)) R) with hPb
  have hP0Pb : P0.image (osAnc m (N - k r)) = Pb := by
    rw [hP0, hPb, image_image, image_image]
    exact image_congr fun p _ => hcomm p
  have hsubΔ : PΔ ⊆ Pb := hP0Pb ▸ image_subset_image hP1P0
  have hPbcard : (Pb.card : ℝ) ≤ 4 * ((K : ℝ) + 1) ^ 2 * PΔ.card := by
    rw [← hP0Pb]; exact_mod_cast hi1
  have hcellΔ : ∀ q ∈ PΔ, OSUnitCell m q := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
    exact OSUnitCell_ancestor hmN (hP0u q' (hP1P0 hq'))
  have hBr := hB r le_rfl hrn
  have hCBr0 : 0 ≤ CB r := zero_le_one.trans (hCB r)
  have hNr : ty r = .normal → 1 ≤ m ∧ IsDyadicNonconcentrated m s (CB r) Pb := by
    intro hty
    have h := hBr
    unfold OSBlockHyp at h
    rw [hty] at h
    exact ⟨h.1, h.2.nonconc_resc hk01 hs0.le hCBr0 hR hne⟩
  have hGr : ty r = .good → ∃ h, h₀ ≤ h ∧ m = 2 * h ∧ t ≤ tb r ∧ tb r ≤ 2 ∧
      IsDyadicNonconcentrated m (tb r) (CB r) Pb ∧
      ((Pb.image (osAnc h m)).card : ℝ) ≤ CB r * FrostmanDyadic.side m ^ (-(tb r / 2)) ∧
      D ^ 3 * CT * CB r ≤ FrostmanDyadic.side m ^ (-c) := by
    intro hty
    have h := hBr
    unfold OSBlockHyp at h
    rw [hty] at h
    obtain ⟨⟨h, hh, hkh⟩, ht1, ht2, hreg, hΛ⟩ := h
    refine ⟨h, hh, by omega, ht1, ht2, hreg.1.nonconc_resc hk01 (by linarith) hCBr0 hR hne,
      hreg.card_mid_resc hkh hR hne hk1N, ?_⟩
    refine le_trans ?_ hΛ
    apply mul_le_mul_of_nonneg_right _ hCBr0
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (three_le_osE _)) hCT0
  have hcoarse := os75_coarse hs0 hs1 hG (ty r) hD (by omega : m ≤ K + 1) hCT (hCB r) hsubΔ
    hPbcard ⟨Q, hQ⟩ hcellΔ (fun q hq => hiii q hq) hMΔ hNr hGr
  /- the fine configuration inside `Q̃` -/
  set Qt := osUnresc m R Q with hQt
  set PQ := P.filter (fun p => osAnc (k (r + 1)) N p = Qt) with hPQ
  set S := P.filter (fun p => osResc (k r) N R p ∈ P1 ∧ osAnc (k (r + 1)) N p = Qt) with hS
  obtain ⟨he1, he2, hSPQ, hSne, hcomp⟩ :=
    os75_fine_cell (show k r + m = k (r + 1) by omega) hk1N
      hP0 hP1P0 hq1 hQdef hQt hPQ hS hcomm
  have hcardQ : (PQ.card : ℝ) ≤ 64 * ((K : ℝ) + 1) ^ 5 * S.card := by
    have := hi2 Q hQ
    rw [he1, he2, card_image_of_injective _ (osResc_injective _ _ R),
      card_image_of_injective _ (osResc_injective _ _ R)] at this
    exact_mod_cast this
  have hRootPQ : ∀ p ∈ PQ, osAnc (k (r + 1)) N p = Qt := fun p hp => (mem_filter.mp hp).2
  have hUPQ : OSUniformOn k Nf (r + 1) n N PQ := hU.filter hk hkn (Nat.le_succ r) Qt
  obtain ⟨S'', hS''S, hS''ne, Nf'', hU'', hNf⟩ :=
    os_uniformisation hk hkn (by omega : r + 1 ≤ n) hRootPQ hUPQ hSPQ hSne hcardQ
  set F := ∏ j ∈ Ico (r + 1) n, (4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2) with hF
  set X := 64 * ((K : ℝ) + 1) ^ 5 * F with hX
  have hS''PQ : S'' ⊆ PQ := hS''S.trans hSPQ
  obtain ⟨hX1, hXD⟩ := os75_uniformisation_loss hk hkn hNK hD hr hF hX
  set CQ := 98 * (4704 * (64 * ((K : ℝ) + 1) ^ 3) * ((K : ℝ) + 1) * CT) with hCQ
  obtain ⟨hCQle, hCQ1, hΛ, hW⟩ := os75_fine_costs hD hCT hX1 hXD hCQ
  have hB'' : ∀ i, r + 1 ≤ i → i < n →
      OSBlockHyp k N s t c h₀ ty tb (fun j => X * CB j) (D ^ osE d * CQ) S'' i := by
    intro i hi1 hi2
    have hki : k (r + 1) ≤ k i := hk hi1
    have hkiN : k i ≤ N := hkn ▸ hk hi2.le
    refine (hB i (by omega) hi2).transfer (fun u C hC hb => ?_) (fun u C hC hb => ?_)
      (zero_le_one.trans (hCB i)) hΛ
    · exact (hb.filter hki hkiN Qt).of_uniform_subset hUPQ hU'' hS''PQ hi1 hi2 hC (hNf i hi1 hi2)
    · exact (hb.filter hki hkiN Qt).of_uniform_subset hUPQ hU'' hS''PQ hi1 hi2 hC hX1
        (hNf i hi1 hi2)
  obtain ⟨hMQ, hNiceQ⟩ := hiv Q hQ
  have hNice'' : OSNice (N - k (r + 1)) s CQ (MQ Q) (S''.image (osResc (k (r + 1)) N Qt))
      (TQ Q) := by
    rw [show N - k r - m = N - k (r + 1) by omega, he2, image_image] at hNiceQ
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    have := hNiceQ (osResc m (N - k r) Q (osResc (k r) N R p)) (mem_image.mpr ⟨p, hS''S hp, rfl⟩)
    rwa [hcomp] at this
  have hCB'' : ∀ i, 1 ≤ X * CB i :=
    fun i => one_le_mul_of_one_le_of_one_le hX1 (hCB i)
  have hIH := IH (fun j => X * CB j) Qt S'' Nf'' CQ (TQ Q) (MQ Q) hCB'' hS''ne
    (fun p hp => hRootPQ p (hS''PQ hp)) hU'' hB'' hCQ1 hNice''
  -- the losses of the fine configuration
  have hY := os75_fine_loss_product (ty := ty) hr hCB hX1 hXD
  have hU0 : (T0.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hT0T
  have key := os75_combine (M := (M : ℝ)) (MΔ := (MΔ : ℝ)) (MQ := (MQ Q : ℝ)) (d := d)
    (Nat.cast_nonneg _) (by exact_mod_cast hMΔ) (by exact_mod_cast hMQ)
    (hgnn _) (Nat.cast_nonneg _)
    (zero_le_one.trans (one_le_osLoss (ty := ty r) (hCB r))) (hlossnn _ CB hCB)
    (hlossnn _ (fun j => X * CB j) hCB'') hCT (zero_le_one.trans hCQ1) hD1 hcoarse hIH (h53 Q hQ) hW
    hCQle hY hU0 (Nat.cast_nonneg _) (by positivity)
  rw [prod_eq_prod_Ico_succ_bot hrn, prod_eq_prod_Ico_succ_bot hrn]
  exact key

theorem os75_claim {s t c : ℝ} {h₀ n N K : ℕ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t)
    (hG : OSGoodScale s t c h₀) {k : ℕ → ℕ} (hk : Monotone k) (hkn : k n = N)
    {ty : ℕ → OSBlockType} {tb : ℕ → ℝ} {D : ℝ} (hNK : 2 * N + 4 ≤ K)
    (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) : ∀ d r, r + d = n → OS75Claim s t c h₀ n N k ty tb D d r := by
  have hD1 : 1 ≤ D := by have := Nat.cast_nonneg (α := ℝ) K; nlinarith
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [add_zero] at hr
    subst hr
    exact os75_base hD1
  | succ d ih =>
    intro r hr
    exact os75_step hs0 hs1 hst hG hk hkn hNK hD hr (ih (r + 1) (by omega))

/-- **Proposition 7.5 (Orponen–Shmerkin)**, in the form described in the module docstring. -/
theorem os_prop_75 {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ, ∀ (n N K : ℕ) (k : ℕ → ℕ) (ty : ℕ → OSBlockType) (tb CB : ℕ → ℝ)
      (D CT : ℝ) (P T : Finset (ℤ × ℤ)) (Nf : ℕ → ℕ) (M : ℕ),
      Monotone k → k 0 = 0 → k n = N → 2 * N + 4 ≤ K → 2 ^ 25 * ((K : ℝ) + 1) ≤ D →
      (∀ i, 1 ≤ CB i) → P.Nonempty → (∀ p ∈ P, OSUnitCell N p) → OSUniformOn k Nf 0 n N P →
      (∀ i < n, OSBlockHyp k N s t c h₀ ty tb CB (D ^ osE n * CT) P i) →
      1 ≤ CT → OSNice N s CT M P T →
      (M : ℝ) * ∏ i ∈ range n, FrostmanDyadic.side (k (i + 1) - k i) ^ (-osGain s c (ty i)) ≤
        D ^ osE n * CT ^ n * (∏ i ∈ range n, osLoss (ty i) (CB i)) * (T.card : ℝ) := by
  obtain ⟨c, hc, h₀, hG⟩ := exists_osGoodScale hs0 hs1 hst ht2
  refine ⟨c, hc, h₀, fun n N K k ty tb CB D CT P T Nf M hk hk0 hkn hNK hD hCB hne hcell hU hB hCT
    hNice => ?_⟩
  have hR : ∀ p ∈ P, osAnc (k 0) N p = (0, 0) := fun p hp => by
    rw [hk0]; exact osAnc_zero_of_unitCell (hcell p hp)
  have hid : P.image (osResc (k 0) N (0, 0)) = P := by
    rw [show P.image (osResc (k 0) N (0, 0)) = P.image id from image_congr fun p _ => by
      simp [osResc]]
    exact image_id
  have h := os75_claim hs0 hs1 hst hG hk hkn hNK hD n 0 (zero_add n) CB (0, 0) P Nf CT T M hCB hne
    hR hU (fun i _ hi => hB i hi) hCT (by rw [hid, hk0, Nat.sub_zero]; exact hNice)
  rwa [range_eq_Ico]

end

end Kolmogorov.PointToSet
