/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSProp75

/-!
# Ren–Wang, Proposition 6.7: the multiscale product for an abstract family of blocks

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Proposition 6.7 (text l. 1311–1330), which is
Orponen–Shmerkin arXiv:2301.10199, Corollary 5.37 (not in `papers/`). We do not state the
decomposition itself: as in OS 2106.03338 Proposition 7.5 (`os_prop_75`), the product formula is used
only through the one-block lower bounds, so we prove the product lower bound directly by the
induction of OS §7.2, with the one-block estimate abstracted.

`RWBlockFamily s N K k D` packages, for the blocks `k i ≤ k (i+1)`,

* a hypothesis `Hyp i Λ C P` on a set `P` of level-`N` cells (between the levels `k i` and
  `k (i+1)`, with constant `C` and allowance `Λ`),
* a gain `g i` and a loss `ls i C`,

together with the three facts the induction needs: `Hyp` passes to the part of `P` in a cell
(`filter`) and to uniform subsets with the constant multiplied by the loss factor (`sub`), and it
gives the coarse estimate `M_Δ (Δ_{j-1}/Δ_j)^{g} ≤ D^6 C_T ls |T_Δ|` for every configuration produced
by OS Proposition 5.2 (`coarse`). Then (`rw_prop_67`)

  `M ∏_j (Δ_{j-1}/Δ_j)^{g_j} ≤ D^{E(n)} C_T^n (∏_j ls_j(CB_j)) |T|`,

with `E(n) = (n + 11)³`. OS Proposition 7.5 is the instance with normal, good and bad blocks; the
Ren–Wang instance (tent blocks via `rw_cor_47`, linear blocks via RW Theorem 6.1) is in `RW67Blocks`.
The proof is `os75_step` with the block types replaced by the family.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- An abstract family of block hypotheses for the multiscale induction. -/
structure RWBlockFamily (s : ℝ) (N K : ℕ) (k : ℕ → ℕ) (D : ℝ) where
  /-- The hypothesis on block `i`, with allowance `Λ` and constant `C`. -/
  Hyp : ℕ → ℝ → ℝ → Finset (ℤ × ℤ) → Prop
  /-- The exponent gained on block `i`. -/
  g : ℕ → ℝ
  /-- The loss paid on block `i` with constant `C`. -/
  ls : ℕ → ℝ → ℝ
  one_le_ls : ∀ i C, 1 ≤ C → 1 ≤ ls i C
  ls_mul : ∀ i X C, 1 ≤ X → 1 ≤ C → ls i (X * C) ≤ X * ls i C
  filter : ∀ {i : ℕ} {Λ C : ℝ} {P : Finset (ℤ × ℤ)} {m : ℕ} (R : ℤ × ℤ), m ≤ k i → k i ≤ N →
    Hyp i Λ C P → Hyp i Λ C (P.filter fun p => osAnc m N p = R)
  sub : ∀ {i r n' : ℕ} {Nf Nf'' : ℕ → ℕ} {P P'' : Finset (ℤ × ℤ)} {Λ Λ' C X : ℝ},
    OSUniformOn k Nf r n' N P → OSUniformOn k Nf'' r n' N P'' → P'' ⊆ P → r ≤ i → i < n' →
    1 ≤ X → (Nf i : ℝ) ≤ X * Nf'' i → 1 ≤ C → Λ' * X ≤ Λ → Hyp i Λ C P → Hyp i Λ' (X * C) P''
  coarse : ∀ {i : ℕ} {Λ CT C : ℝ} {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} {PΔ : Finset (ℤ × ℤ)}
    {TΔf : ℤ × ℤ → Finset (ℤ × ℤ)} {MΔ : ℕ}, 1 ≤ CT → 1 ≤ C → D ^ 3 * CT ≤ Λ → P.Nonempty →
    (∀ p ∈ P, osAnc (k i) N p = R) → k i ≤ k (i + 1) → k (i + 1) ≤ N →
    k (i + 1) - k i ≤ K + 1 → Hyp i Λ C P →
    PΔ ⊆ (P.image (osAnc (k (i + 1)) N)).image (osResc (k i) (k (i + 1)) R) →
    ((((P.image (osAnc (k (i + 1)) N)).image (osResc (k i) (k (i + 1)) R)).card : ℝ) ≤
      4 * ((K : ℝ) + 1) ^ 2 * PΔ.card) → PΔ.Nonempty →
    (∀ p ∈ PΔ, OSUnitCell (k (i + 1) - k i) p) →
    (∀ p ∈ PΔ, (TΔf p).card = MΔ ∧
      IsDyadicNonconcentrated (k (i + 1) - k i) s (16 * ((K : ℝ) + 1) ^ 3 * CT) (TΔf p) ∧
      ∀ U ∈ TΔf p, OSSlopeOK (k (i + 1) - k i) U ∧ osMeets (k (i + 1) - k i) p U) → 0 < MΔ →
    (MΔ : ℝ) * FrostmanDyadic.side (k (i + 1) - k i) ^ (-g i) ≤
      D ^ 6 * CT * ls i C * ((PΔ.biUnion TΔf).card : ℝ)

/-- The multiscale estimate for the blocks `r ≤ i < n = r + d`, for a set inside one level-`k r`
cell `R`. -/
def RW67Claim {s : ℝ} {N K : ℕ} {k : ℕ → ℕ} {D : ℝ} (F : RWBlockFamily s N K k D) (n d r : ℕ) :
    Prop :=
  ∀ (CB : ℕ → ℝ) (R : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (Nf : ℕ → ℕ) (CT : ℝ) (T : Finset (ℤ × ℤ))
    (M : ℕ), (∀ i, 1 ≤ CB i) → P.Nonempty → (∀ p ∈ P, osAnc (k r) N p = R) →
    OSUniformOn k Nf r n N P →
    (∀ i, r ≤ i → i < n → F.Hyp i (D ^ osE d * CT) (CB i) P) →
    1 ≤ CT → OSNice (N - k r) s CT M (P.image (osResc (k r) N R)) T →
    (M : ℝ) * ∏ i ∈ Ico r n, FrostmanDyadic.side (k (i + 1) - k i) ^ (-F.g i) ≤
      D ^ osE d * CT ^ d * (∏ i ∈ Ico r n, F.ls i (CB i)) * (T.card : ℝ)

theorem rw67_base {s : ℝ} {N K : ℕ} {k : ℕ → ℕ} {D : ℝ} (F : RWBlockFamily s N K k D)
    (hD : 1 ≤ D) (n : ℕ) : RW67Claim F n 0 n := by
  intro CB R P Nf CT T M hCB hne hR hU hB hCT hNice
  rw [Ico_self, prod_empty, prod_empty, pow_zero, mul_one, mul_one, mul_one]
  obtain ⟨p, hp⟩ := hne
  obtain ⟨Tp, hTpT, -, hcard, -⟩ := hNice _ (mem_image_of_mem _ hp)
  have hMT : (M : ℝ) ≤ T.card := by rw [← hcard]; exact_mod_cast card_le_card hTpT
  have : 1 ≤ D ^ osE 0 := one_le_pow₀ hD
  nlinarith [Nat.cast_nonneg (α := ℝ) T.card]

private theorem rw67_uniformisation_bounds {n r d N K : ℕ} {k : ℕ → ℕ} {D CT : ℝ}
    (hk : Monotone k) (hkn : k n = N) (hNK : 2 * N + 4 ≤ K)
    (hr : r + (d + 1) = n) (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D)
    (hCT : 1 ≤ CT) :
    let X := 64 * ((K : ℝ) + 1) ^ 5 *
      (∏ j ∈ Ico (r + 1) n, (4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2))
    let CQ := 98 * (4704 * (64 * ((K : ℝ) + 1) ^ 3) * ((K : ℝ) + 1) * CT)
    1 ≤ X ∧ X ≤ D ^ (d + 5) ∧ CQ ≤ D ^ 4 * CT ∧ 1 ≤ CQ ∧
      D ^ osE d * CQ * X ≤ D ^ osE (d + 1) * CT := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hDK : (K : ℝ) + 1 ≤ D := by nlinarith only [hK1, hD]
  have hD1 : 1 ≤ D := hK1.trans hDK
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hCT0 : 0 ≤ CT := zero_le_one.trans hCT
  set Fp := ∏ j ∈ Ico (r + 1) n, (4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2) with hFp
  set X := 64 * ((K : ℝ) + 1) ^ 5 * Fp with hX
  have hcardIco : (Ico (r + 1) n).card = d := by rw [Nat.card_Ico]; omega
  have hfac : ∀ j ∈ Ico (r + 1) n, 1 ≤ 4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2 ∧
      4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2 ≤ D := by
    intro j hj
    obtain ⟨-, hj2⟩ := mem_Ico.mp hj
    have hkj : k (j + 1) ≤ N := hkn ▸ hk (by omega : j + 1 ≤ n)
    have h1 : ((k (j + 1) - k j : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : k (j + 1) - k j ≤ K)
    have h0 := Nat.cast_nonneg (α := ℝ) (k (j + 1) - k j)
    refine ⟨by linarith only [h0], ?_⟩
    nlinarith only [h1, hD, hK1]
  have hF1 : 1 ≤ Fp := by
    rw [hFp]
    calc (1 : ℝ) = ∏ j ∈ Ico (r + 1) n, (1 : ℝ) := prod_const_one.symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun j hj => (hfac j hj).1
  have hFD : Fp ≤ D ^ d := by
    rw [hFp, ← hcardIco, ← prod_const]
    exact prod_le_prod₀ (fun j hj => zero_le_one.trans (hfac j hj).1) fun j hj => (hfac j hj).2
  have h64 : 64 * ((K : ℝ) + 1) ^ 5 ≤ D ^ 5 := by
    have h4 : 4 * ((K : ℝ) + 1) ≤ D := by nlinarith only [hD, hK1]
    have : (4 * ((K : ℝ) + 1)) ^ 5 ≤ D ^ 5 := pow_le_pow_left₀ (by positivity) h4 5
    have h5 : 0 ≤ ((K : ℝ) + 1) ^ 5 := by positivity
    nlinarith only [this, h5]
  have hX1 : 1 ≤ X := by
    have : 1 ≤ 64 * ((K : ℝ) + 1) ^ 5 := by
      have : 1 ≤ ((K : ℝ) + 1) ^ 5 := one_le_pow₀ hK1
      linarith only [this]
    rw [hX]; exact one_le_mul_of_one_le_of_one_le this hF1
  have hXD : X ≤ D ^ (d + 5) := by
    rw [hX, pow_add, mul_comm (D ^ d)]
    exact mul_le_mul h64 hFD (zero_le_one.trans hF1) (by positivity)
  set CQ := 98 * (4704 * (64 * ((K : ℝ) + 1) ^ 3) * ((K : ℝ) + 1) * CT) with hCQ
  have hCQle : CQ ≤ D ^ 4 * CT := by
    have h1 : 29503488 * ((K : ℝ) + 1) ≤ D := by nlinarith only [hD, hK1]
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
  exact ⟨hX1, hXD, hCQle, hCQ1, hΛ⟩

private theorem rw67_fine_estimate {s D CT : ℝ} {n N K r d : ℕ} {k Nf : ℕ → ℕ}
    (F : RWBlockFamily s N K k D) (hk : Monotone k) (hkn : k n = N)
    (hr : r + (d + 1) = n) (IH : RW67Claim F n d (r + 1))
    {CB : ℕ → ℝ} (hCB : ∀ i, 1 ≤ CB i)
    {P P0 P1 TQ : Finset (ℤ × ℤ)} {R Q q1 : ℤ × ℤ} {m MQ : ℕ}
    (hm : m = k (r + 1) - k r) (hP0 : P0 = P.image (osResc (k r) N R))
    (hP1P0 : P1 ⊆ P0) (hq1 : q1 ∈ P1) (hQdef : Q = osAnc m (N - k r) q1)
    (hU : OSUniformOn k Nf r n N P)
    (hB : ∀ i, r ≤ i → i < n → F.Hyp i (D ^ osE (d + 1) * CT) (CB i) P)
    (hcomm : ∀ p, osAnc m (N - k r) (osResc (k r) N R p) =
      osResc (k r) (k (r + 1)) R (osAnc (k (r + 1)) N p))
    (hi2 : (P0.filter fun p => osAnc m (N - k r) p = Q).card ≤
      64 * (K + 1) ^ 5 * (P1.filter fun p => osAnc m (N - k r) p = Q).card)
    {X CQ : ℝ}
    (hX : X = 64 * ((K : ℝ) + 1) ^ 5 *
      (∏ j ∈ Ico (r + 1) n, (4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2)))
    (hX1 : 1 ≤ X) (hCQ1 : 1 ≤ CQ)
    (hΛ : D ^ osE d * CQ * X ≤ D ^ osE (d + 1) * CT)
    (hNiceQ : OSNice (N - k r - m) s CQ MQ
      ((P1.filter fun p => osAnc m (N - k r) p = Q).image (osResc m (N - k r) Q)) TQ) :
    (MQ : ℝ) * ∏ i ∈ Ico (r + 1) n, FrostmanDyadic.side (k (i + 1) - k i) ^ (-F.g i) ≤
      D ^ osE d * CQ ^ d * (∏ i ∈ Ico (r + 1) n, F.ls i (X * CB i)) * (TQ.card : ℝ) := by
  classical
  have hk01 : k r ≤ k (r + 1) := hk (Nat.le_succ r)
  have hk1N : k (r + 1) ≤ N := hkn ▸ hk (by omega : r + 1 ≤ n)
  set Qt := osUnresc m R Q with hQt
  have hQtQ : osResc (k r) (k (r + 1)) R Qt = Q := by
    have := osResc_osUnresc (k r) m R Q
    rwa [show k r + m = k (r + 1) by omega] at this
  have hcomp : ∀ p, osResc m (N - k r) Q (osResc (k r) N R p) = osResc (k (r + 1)) N Qt p := by
    intro p
    have := osResc_osResc (a := k r) (m := m) (N := N) (by omega) R Q p
    rwa [show k r + m = k (r + 1) by omega] at this
  have hiff : ∀ p, osAnc m (N - k r) (osResc (k r) N R p) = Q ↔ osAnc (k (r + 1)) N p = Qt := by
    intro p
    rw [hcomm, ← hQtQ]
    exact (osResc_injective _ _ R).eq_iff
  set PQ := P.filter (fun p => osAnc (k (r + 1)) N p = Qt) with hPQ
  set S := P.filter (fun p => osResc (k r) N R p ∈ P1 ∧ osAnc (k (r + 1)) N p = Qt) with hS
  have he1 : P0.filter (fun q => osAnc m (N - k r) q = Q) = PQ.image (osResc (k r) N R) := by
    rw [hP0, filter_image, hPQ]
    congr 1
    exact filter_congr fun p _ => hiff p
  have he2 : P1.filter (fun q => osAnc m (N - k r) q = Q) = S.image (osResc (k r) N R) := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqP1, hqQ⟩ := mem_filter.mp hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hP0 ▸ hP1P0 hqP1)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, hqP1, (hiff p).mp hqQ⟩)
    · intro hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      obtain ⟨-, hp1, hpQ⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp1, (hiff p).mpr hpQ⟩
  have hSPQ : S ⊆ PQ := fun p hp => by
    obtain ⟨hpP, -, hpQ⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpP, hpQ⟩
  have hSne : S.Nonempty := by
    obtain ⟨p1, hp1, hp1q⟩ := mem_image.mp (hP0 ▸ hP1P0 hq1)
    refine ⟨p1, mem_filter.mpr ⟨hp1, hp1q ▸ hq1, (hiff p1).mp ?_⟩⟩
    rw [hp1q, hQdef]
  have hcardQ : (PQ.card : ℝ) ≤ 64 * ((K : ℝ) + 1) ^ 5 * S.card := by
    have := hi2
    rw [he1, he2, card_image_of_injective _ (osResc_injective _ _ R),
      card_image_of_injective _ (osResc_injective _ _ R)] at this
    exact_mod_cast this
  have hRootPQ : ∀ p ∈ PQ, osAnc (k (r + 1)) N p = Qt := fun p hp => (mem_filter.mp hp).2
  have hUPQ : OSUniformOn k Nf (r + 1) n N PQ := hU.filter hk hkn (Nat.le_succ r) Qt
  obtain ⟨S'', hS''S, hS''ne, Nf'', hU'', hNf⟩ :=
    os_uniformisation hk hkn (by omega : r + 1 ≤ n) hRootPQ hUPQ hSPQ hSne hcardQ
  have hS''PQ : S'' ⊆ PQ := hS''S.trans hSPQ
  have hB'' : ∀ i, r + 1 ≤ i → i < n → F.Hyp i (D ^ osE d * CQ) (X * CB i) S'' := by
    intro i hi1 hi2
    have hki : k (r + 1) ≤ k i := hk hi1
    have hkiN : k i ≤ N := hkn ▸ hk hi2.le
    exact F.sub hUPQ hU'' hS''PQ hi1 hi2 hX1 (by rw [hX]; exact hNf i hi1 hi2) (hCB i) hΛ
      (F.filter Qt hki hkiN (hB i (by omega) hi2))
  have hNice'' : OSNice (N - k (r + 1)) s CQ MQ (S''.image (osResc (k (r + 1)) N Qt))
      TQ := by
    rw [show N - k r - m = N - k (r + 1) by omega, he2, image_image] at hNiceQ
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    have := hNiceQ (osResc m (N - k r) Q (osResc (k r) N R p)) (mem_image.mpr ⟨p, hS''S hp, rfl⟩)
    rwa [hcomp] at this
  have hCB'' : ∀ i, 1 ≤ X * CB i := fun i => one_le_mul_of_one_le_of_one_le hX1 (hCB i)
  exact IH (fun j => X * CB j) Qt S'' Nf'' CQ TQ MQ hCB'' hS''ne
    (fun p hp => hRootPQ p (hS''PQ hp)) hU'' hB'' hCQ1 hNice''

/-- **The induction step** (OS §7.2 for an abstract block family). -/
theorem rw67_step {s : ℝ} {n N K : ℕ} {k : ℕ → ℕ} {D : ℝ} (F : RWBlockFamily s N K k D)
    (hs1 : s ≤ 1) (hk : Monotone k) (hkn : k n = N) (hNK : 2 * N + 4 ≤ K)
    (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) {d r : ℕ} (hr : r + (d + 1) = n)
    (IH : RW67Claim F n d (r + 1)) : RW67Claim F n (d + 1) r := by
  classical
  intro CB R P Nf CT T M hCB hne hR hU hB hCT hNice
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hDK : (K : ℝ) + 1 ≤ D := by nlinarith only [hD, hK1]
  have hD1 : 1 ≤ D := hK1.trans hDK
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hCT0 : 0 ≤ CT := zero_le_one.trans hCT
  have hlossnn : ∀ (S : Finset ℕ) (G : ℕ → ℝ), (∀ i, 1 ≤ G i) → 0 ≤ ∏ i ∈ S, F.ls i (G i) :=
    fun S G hG' => prod_nonneg fun i _ => zero_le_one.trans (F.one_le_ls i (G i) (hG' i))
  have hgnn : ∀ (S : Finset ℕ), 0 ≤ ∏ i ∈ S, FrostmanDyadic.side (k (i + 1) - k i) ^ (-F.g i) :=
    fun S => prod_nonneg fun i _ => side_rpow_nonneg _ _
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · subst hM0
    rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD0 _) (pow_nonneg hCT0 _))
      (hlossnn (Ico r n) CB hCB)) (Nat.cast_nonneg _)
  have hrn : r < n := by omega
  have hk01 : k r ≤ k (r + 1) := hk (Nat.le_succ r)
  have hk1N : k (r + 1) ≤ N := hkn ▸ hk (by omega : r + 1 ≤ n)
  set m := k (r + 1) - k r with hm
  have hmN : m ≤ N - k r := by omega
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
    os_induction_scales (m := m) (n := N - k r) (K := K) hmN hs1 hCT hM P0 T0 hP0ne hP0u Tp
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
  have hΛ3 : D ^ 3 * CT ≤ D ^ osE (d + 1) * CT :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (three_le_osE _)) hCT0
  have hcoarse := F.coarse hCT (hCB r) hΛ3 hne hR hk01 hk1N (by omega) (hB r le_rfl hrn) hsubΔ
    hPbcard ⟨Q, hQ⟩ hcellΔ (fun q hq => hiii q hq) hMΔ
  /- the fine configuration inside `Q̃` -/
  set Fp := ∏ j ∈ Ico (r + 1) n, (4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2) with hFp
  set X := 64 * ((K : ℝ) + 1) ^ 5 * Fp with hX
  have hcardIco : (Ico (r + 1) n).card = d := by rw [Nat.card_Ico]; omega
  set CQ := 98 * (4704 * (64 * ((K : ℝ) + 1) ^ 3) * ((K : ℝ) + 1) * CT) with hCQ
  have hb : 1 ≤ X ∧ X ≤ D ^ (d + 5) ∧ CQ ≤ D ^ 4 * CT ∧ 1 ≤ CQ ∧
      D ^ osE d * CQ * X ≤ D ^ osE (d + 1) * CT :=
    rw67_uniformisation_bounds hk hkn hNK hr hD hCT
  obtain ⟨hX1, hXD, hCQle, hCQ1, hΛ⟩ := hb
  obtain ⟨hMQ, hNiceQ⟩ := hiv Q hQ
  have hIH := rw67_fine_estimate F hk hkn hr IH hCB hm hP0 hP1P0 hq1 hQdef hU hB
    hcomm (hi2 Q hQ) (X := X) (CQ := CQ) (by rw [hX, hFp]) hX1 hCQ1 hΛ hNiceQ
  have hCB'' : ∀ i, 1 ≤ X * CB i := fun i => one_le_mul_of_one_le_of_one_le hX1 (hCB i)
  have hY : ∏ i ∈ Ico (r + 1) n, F.ls i (X * CB i) ≤
      D ^ ((d + 5) * d) * ∏ i ∈ Ico (r + 1) n, F.ls i (CB i) := by
    calc ∏ i ∈ Ico (r + 1) n, F.ls i (X * CB i)
        ≤ ∏ i ∈ Ico (r + 1) n, (X * F.ls i (CB i)) :=
          prod_le_prod₀ (fun i _ => zero_le_one.trans (F.one_le_ls i _ (hCB'' i)))
            fun i _ => F.ls_mul i X (CB i) hX1 (hCB i)
      _ = X ^ d * ∏ i ∈ Ico (r + 1) n, F.ls i (CB i) := by
          rw [prod_mul_distrib, prod_const, hcardIco]
      _ ≤ (D ^ (d + 5)) ^ d * ∏ i ∈ Ico (r + 1) n, F.ls i (CB i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hX1) hXD d)
            (hlossnn _ CB hCB)
      _ = D ^ ((d + 5) * d) * ∏ i ∈ Ico (r + 1) n, F.ls i (CB i) := by rw [← pow_mul]
  have hW : 46592 * ((K : ℝ) + 1) ^ 4 ≤ D ^ 4 := by
    have h1 : 46592 * ((K : ℝ) + 1) ≤ D := by nlinarith only [hD, hK1]
    have h2 : ((K : ℝ) + 1) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) hDK 3
    calc 46592 * ((K : ℝ) + 1) ^ 4 = (46592 * ((K : ℝ) + 1)) * ((K : ℝ) + 1) ^ 3 := by ring
      _ ≤ D * D ^ 3 := mul_le_mul h1 h2 (by positivity) hD0
      _ = D ^ 4 := by ring
  have hU0 : (T0.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hT0T
  have key := os75_combine (M := (M : ℝ)) (MΔ := (MΔ : ℝ)) (MQ := (MQ Q : ℝ)) (d := d)
    (Nat.cast_nonneg _) (by exact_mod_cast hMΔ) (by exact_mod_cast hMQ)
    (hgnn _) (Nat.cast_nonneg _)
    (zero_le_one.trans (F.one_le_ls r _ (hCB r))) (hlossnn _ CB hCB)
    (hlossnn _ (fun j => X * CB j) hCB'') hCT (zero_le_one.trans hCQ1) hD1 hcoarse hIH (h53 Q hQ) hW
    hCQle hY hU0 (Nat.cast_nonneg _) (by positivity)
  rw [prod_eq_prod_Ico_succ_bot hrn, prod_eq_prod_Ico_succ_bot hrn]
  exact key

theorem rw67_claim {s : ℝ} {n N K : ℕ} {k : ℕ → ℕ} {D : ℝ} (F : RWBlockFamily s N K k D)
    (hs1 : s ≤ 1) (hk : Monotone k) (hkn : k n = N) (hNK : 2 * N + 4 ≤ K)
    (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) : ∀ d r, r + d = n → RW67Claim F n d r := by
  have hD1 : 1 ≤ D := by have := Nat.cast_nonneg (α := ℝ) K; nlinarith
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [add_zero] at hr
    subst hr
    exact rw67_base F hD1 r
  | succ d ih =>
    intro r hr
    exact rw67_step F hs1 hk hkn hNK hD hr (ih (r + 1) (by omega))

/-- **Ren–Wang, Proposition 6.7** (= OS 2301.10199, Corollary 5.37), in the lower-bound form used in
the proof of RW Theorem 4.1: for a uniform `P` whose blocks satisfy the hypotheses of the family `F`,
`M ∏_j (Δ_{j-1}/Δ_j)^{g_j} ≤ D^{E(n)} C_T^n (∏_j ls_j(CB_j)) |T|`. -/
theorem rw_prop_67 {s : ℝ} {n N K : ℕ} {k : ℕ → ℕ} {D : ℝ} (F : RWBlockFamily s N K k D)
    (hs1 : s ≤ 1) (hk : Monotone k) (hk0 : k 0 = 0) (hkn : k n = N) (hNK : 2 * N + 4 ≤ K)
    (hD : 2 ^ 25 * ((K : ℝ) + 1) ≤ D) {CB : ℕ → ℝ} {CT : ℝ} {P T : Finset (ℤ × ℤ)}
    {Nf : ℕ → ℕ} {M : ℕ} (hCB : ∀ i, 1 ≤ CB i) (hne : P.Nonempty)
    (hcell : ∀ p ∈ P, OSUnitCell N p) (hU : OSUniformOn k Nf 0 n N P)
    (hB : ∀ i < n, F.Hyp i (D ^ osE n * CT) (CB i) P) (hCT : 1 ≤ CT) (hNice : OSNice N s CT M P T) :
    (M : ℝ) * ∏ i ∈ range n, FrostmanDyadic.side (k (i + 1) - k i) ^ (-F.g i) ≤
      D ^ osE n * CT ^ n * (∏ i ∈ range n, F.ls i (CB i)) * (T.card : ℝ) := by
  have hR : ∀ p ∈ P, osAnc (k 0) N p = (0, 0) := fun p hp => by
    rw [hk0]; exact osAnc_zero_of_unitCell (hcell p hp)
  have hid : P.image (osResc (k 0) N (0, 0)) = P := by
    rw [show P.image (osResc (k 0) N (0, 0)) = P.image id from image_congr fun p _ => by
      simp [osResc]]
    exact image_id
  have h := rw67_claim F hs1 hk hkn hNK hD n 0 (zero_add n) CB (0, 0) P Nf CT T M hCB hne hR hU
    (fun i _ hi => hB i hi) hCT (by rw [hid, hk0, Nat.sub_zero]; exact hNice)
  rwa [range_eq_Ico]

end

end Kolmogorov.PointToSet
