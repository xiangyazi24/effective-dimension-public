/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSInductionCoarseU
import EffectiveDimension.Geometry.OSInductionScales

/-!
# Orponen–Shmerkin, Proposition 5.2 with Remark 5.5 and the slopes of the blow-ups

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Proposition 5.2 and Remark 5.5, as used in
arXiv:2301.10199, proof of Theorem 5.2 (text l. 2228–2290): properties (i)–(v), (5.10), (5.11)
and the uniformity (5.12).

`os_induction_scales_unif` is `os_induction_scales` built from `os_induction_coarse_unif` and
`os_induction_fine_slopes`. Besides (i)–(iv) and (5.3) it gives
* (5.12): the families `T_Δ(Q)` have exact fibres `2^k` at a level `h ≤ m`, `k` independent of `Q`;
* (5.11), in the form used in the proof of (5.24): for `p ∈ P ∩ Q` a subfamily `F ⊆ T_Q` of `M_Q`
  tubes through `S_Q(p)` whose slope indices are slope indices of `T(p)` at level `n - m`, and
  `T(p)` has at most `98 M_Q` slope indices at that level.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Orponen–Shmerkin, Proposition 5.2 with Remark 5.5 and (5.11)** (losses in `L = K + 1`). -/
theorem os_induction_scales_unif {h m n K : ℕ} (hhm : h ≤ m) (hmn : m ≤ n) {s C₁ : ℝ} (hs1 : s ≤ 1)
    (hC₁ : 1 ≤ C₁) {M : ℕ} (hM : 0 < M) (P0 T0 : Finset (ℤ × ℤ)) (hP0 : P0.Nonempty)
    (hP0u : ∀ p ∈ P0, OSUnitCell n p) (T0f : ℤ × ℤ → Finset (ℤ × ℤ))
    (hT0f : ∀ p ∈ P0, T0f p ⊆ T0 ∧ IsDyadicNonconcentrated n s C₁ (T0f p) ∧ (T0f p).card = M ∧
      ∀ T ∈ T0f p, OSSlopeOK n T ∧ osMeets n p T)
    (hP0K : P0.card ≤ 2 ^ K) (hT0K : T0.card ≤ 2 ^ K) :
    ∃ P ⊆ P0, ∃ Tp TΔf TQ : ℤ × ℤ → Finset (ℤ × ℤ), ∃ MΔ k : ℕ, ∃ MQ : ℤ × ℤ → ℕ,
      P.Nonempty ∧
      -- (i)
      (P0.image (osAnc m n)).card ≤ 4 * (K + 1) ^ 4 * (P.image (osAnc m n)).card ∧
      (∀ Q ∈ P.image (osAnc m n), (P0.filter fun p => osAnc m n p = Q).card ≤
        256 * (K + 1) ^ 6 * (P.filter fun p => osAnc m n p = Q).card) ∧
      -- (ii)
      (∀ p ∈ P, Tp p ⊆ T0f p ∧ (M : ℝ) ≤ 256 * (K + 1) ^ 5 * (Tp p).card) ∧
      -- (iii), (5.1) and (5.12)
      0 < MΔ ∧
      (∀ Q ∈ P.image (osAnc m n), (TΔf Q).card = MΔ ∧
        IsDyadicNonconcentrated m s (64 * (K + 1) ^ 4 * C₁) (TΔf Q) ∧
        (∀ U ∈ TΔf Q, OSSlopeOK m U ∧ osMeets m Q U) ∧
        TΔf Q ⊆ T0.image (osAnc m n) ∧
        ∀ V ∈ (TΔf Q).image (osAnc h m), osFib h m (TΔf Q) V = 2 ^ k) ∧
      (∀ p ∈ P, ∀ T ∈ Tp p, osAnc m n T ∈ TΔf (osAnc m n p)) ∧
      -- (iv) and (5.11)
      (∀ Q ∈ P.image (osAnc m n), 0 < MQ Q ∧
        OSNice (n - m) s (98 * (4704 * (256 * (K + 1) ^ 4) * (K + 1) * C₁)) (MQ Q)
          ((P.filter fun p => osAnc m n p = Q).image (osResc m n Q)) (TQ Q) ∧
        ∀ p ∈ P, osAnc m n p = Q → ∃ F ⊆ TQ Q, F.card = MQ Q ∧
          IsDyadicNonconcentrated (n - m) s (98 * (4704 * (256 * (K + 1) ^ 4) * (K + 1) * C₁)) F ∧
          (∀ U ∈ F, OSSlopeOK (n - m) U ∧ osMeets (n - m) (osResc m n Q p) U ∧
            U.1 ∈ (Tp p).image (fun T => T.1 / 2 ^ m)) ∧
          ((Tp p).image (fun T => T.1 / 2 ^ m)).card ≤ 98 * MQ Q) ∧
      -- (5.3)
      ∀ Q ∈ P.image (osAnc m n), (((P.image (osAnc m n)).biUnion TΔf).card : ℝ) * (TQ Q).card * M ≤
        186368 * (K + 1) ^ 5 * T0.card * MΔ * MQ Q := by
  classical
  obtain ⟨Q2, TΔf, Pc, MΔ, N, k, hQ2, hQ2card, hMΔ, hN, hQ⟩ :=
    os_induction_coarse_unif (h := h) (m := m) (n := n) (K := K) hhm hmn P0 T0 hP0 T0f hT0f hP0K
      hT0K
  have hMK : M ≤ 2 ^ K := by
    obtain ⟨p, hp⟩ := hP0
    rw [← (hT0f p hp).2.2.1]; exact (card_le_card (hT0f p hp).1).trans hT0K
  have hc₀ : (0 : ℝ) < 256 * ((K : ℝ) + 1) ^ 4 := by positivity
  -- the fine part for each `Q ∈ Q₂`
  have hF : ∀ Q ∈ Q2, ∃ PQ ⊆ Pc Q, ∃ Tfin : ℤ × ℤ → Finset (ℤ × ℤ), ∃ TQ' : Finset (ℤ × ℤ),
      ∃ MQ' : ℕ, (Pc Q).card ≤ (K + 1) * PQ.card ∧ 0 < MQ' ∧
      (∀ p ∈ PQ, Tfin p ⊆ (T0f p).filter (fun T => osAnc m n T ∈ TΔf Q) ∧
        (M : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 4 * (K + 1) * (Tfin p).card) ∧
      OSNice (n - m) s (98 * (4704 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * C₁)) MQ'
        (PQ.image (osResc m n Q)) TQ' ∧
      (TQ'.card : ℝ) * M ≤ 364 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * MQ' *
        (PQ.biUnion Tfin).card ∧
      ∀ p ∈ PQ, ∃ F ⊆ TQ', F.card = MQ' ∧
        IsDyadicNonconcentrated (n - m) s (98 * (4704 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * C₁)) F ∧
        (∀ U ∈ F, OSSlopeOK (n - m) U ∧ osMeets (n - m) (osResc m n Q p) U ∧
          U.1 ∈ (Tfin p).image (fun T => T.1 / 2 ^ m)) ∧
        ((Tfin p).image (fun T => T.1 / 2 ^ m)).card ≤ 98 * MQ' := by
    intro Q hQQ
    obtain ⟨hPc, hPcard, -, -, -, -, -, hPM⟩ := hQ Q hQQ
    have hPcne : (Pc Q).Nonempty := by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hQ2 hQQ)
      rw [← card_pos]
      have : 0 < (P0.filter fun p' => osAnc m n p' = osAnc m n p).card :=
        card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
      by_contra h; push Not at h
      rw [Nat.le_zero.mp h, mul_zero] at hPcard; omega
    refine os_induction_fine_slopes hmn hs1 hC₁ hc₀ hM hMK Q (Pc Q) hPcne T0f
      (fun p => (T0f p).filter (fun T => osAnc m n T ∈ TΔf Q)) fun p hp => ?_
    have hp0 := (mem_filter.mp (hPc hp)).1
    obtain ⟨-, h2, h3, h4⟩ := hT0f p hp0
    exact ⟨hP0u p hp0, (mem_filter.mp (hPc hp)).2, filter_subset _ _, h2, h3, h4, hPM p hp⟩
  choose! PQ hPQsub Tfin TQ MQ hPQcard hMQ hTfin hnice h512 hslope using hF
  set P := Q2.biUnion PQ with hPdef
  have hPfib : ∀ Q ∈ Q2, ∀ p ∈ PQ Q, p ∈ P0 ∧ osAnc m n p = Q := fun Q hQQ p hp =>
    mem_filter.mp ((hQ Q hQQ).1 (hPQsub Q hQQ hp))
  have hPQne : ∀ Q ∈ Q2, (PQ Q).Nonempty := by
    intro Q hQQ
    obtain ⟨hPc, hPcard, -⟩ := hQ Q hQQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hQ2 hQQ)
    have h1 : 0 < (P0.filter fun p' => osAnc m n p' = osAnc m n p).card :=
      card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
    rw [← card_pos]; by_contra h; push Not at h
    have h2 := hPQcard _ hQQ
    rw [Nat.le_zero.mp h, mul_zero] at h2
    rw [Nat.le_zero.mp h2, mul_zero] at hPcard; omega
  have hPimg : P.image (osAnc m n) = Q2 := by
    ext Q; constructor
    · intro hQQ
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hQQ
      obtain ⟨Q', hQ', hpQ'⟩ := mem_biUnion.mp hp
      rw [(hPfib Q' hQ' p hpQ').2]; exact hQ'
    · intro hQQ
      obtain ⟨p, hp⟩ := hPQne Q hQQ
      exact mem_image.mpr ⟨p, mem_biUnion.mpr ⟨Q, hQQ, hp⟩, (hPfib Q hQQ p hp).2⟩
  have hPfilter : ∀ Q ∈ Q2, (P.filter fun p => osAnc m n p = Q) = PQ Q := by
    intro Q hQQ; ext p; constructor
    · intro hp
      obtain ⟨hpP, hpQ⟩ := mem_filter.mp hp
      obtain ⟨Q', hQ', hpQ'⟩ := mem_biUnion.mp hpP
      have := (hPfib Q' hQ' p hpQ').2
      rw [hpQ] at this; rw [this]; exact hpQ'
    · intro hp
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q, hQQ, hp⟩, (hPfib Q hQQ p hp).2⟩
  have hPsub : P ⊆ P0 := fun p hp => by
    obtain ⟨Q, hQQ, hpQ⟩ := mem_biUnion.mp hp; exact (hPfib Q hQQ p hpQ).1
  set Tp : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => Tfin (osAnc m n p) p with hTp
  have hTpQ : ∀ Q ∈ Q2, ∀ p ∈ PQ Q, Tp p = Tfin Q p := fun Q hQQ p hp => by
    simp only [hTp, (hPfib Q hQQ p hp).2]
  set TΔ := Q2.biUnion TΔf with hTΔ
  -- (5.10): `N |T_Δ| ≤ |T₀|`
  have h510 : N * TΔ.card ≤ T0.card := by
    calc N * TΔ.card = ∑ _U ∈ TΔ, N := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ U ∈ TΔ, osFib m n T0 U := sum_le_sum fun U hU => by
          obtain ⟨Q, hQQ, hUQ⟩ := mem_biUnion.mp hU
          exact ((hQ Q hQQ).2.2.2.2.2.2.1 U hUQ).2.2.1
      _ ≤ T0.card := sum_osFib_le_card m n T0 TΔ
  -- (5.11): `|T(Q)| ≤ 2 N M_Δ`
  have h511 : ∀ Q ∈ Q2, ((PQ Q).biUnion (Tfin Q)).card ≤ 2 * N * MΔ := by
    intro Q hQQ
    have hsub : (PQ Q).biUnion (Tfin Q) ⊆ T0.filter (fun T => osAnc m n T ∈ TΔf Q) := by
      intro T hT
      obtain ⟨p, hp, hTp'⟩ := mem_biUnion.mp hT
      have h1 := (hTfin Q hQQ p hp).1 hTp'
      obtain ⟨h2, h3⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨(hT0f p (hPfib Q hQQ p hp).1).1 h2, h3⟩
    refine (card_le_card hsub).trans ?_
    rw [card_filter_anc_mem]
    calc ∑ U ∈ TΔf Q, osFib m n T0 U ≤ ∑ _U ∈ TΔf Q, 2 * N :=
          sum_le_sum fun U hU => ((hQ Q hQQ).2.2.2.2.2.2.1 U hU).2.2.2.le
      _ = 2 * N * MΔ := by rw [sum_const, smul_eq_mul, (hQ Q hQQ).2.2.2.1, mul_comm]
  refine ⟨P, hPsub, Tp, TΔf, TQ, MΔ, k, MQ, ?_, ?_, ?_, ?_, hMΔ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hP0
    obtain ⟨Q, hQQ⟩ : Q2.Nonempty := by
      rw [← card_pos]
      have : 0 < (P0.image (osAnc m n)).card := card_pos.mpr ⟨_, mem_image_of_mem _ hp⟩
      by_contra h; push Not at h
      rw [Nat.le_zero.mp h, mul_zero] at hQ2card; omega
    obtain ⟨p', hp'⟩ := hPQne Q hQQ
    exact ⟨p', mem_biUnion.mpr ⟨Q, hQQ, hp'⟩⟩
  · rw [hPimg]; exact hQ2card
  · intro Q hQQ
    rw [hPimg] at hQQ
    rw [hPfilter Q hQQ]
    have h1 := (hQ Q hQQ).2.1
    have h2 := hPQcard Q hQQ
    calc (P0.filter fun p => osAnc m n p = Q).card ≤ 256 * (K + 1) ^ 5 * (Pc Q).card := h1
      _ ≤ 256 * (K + 1) ^ 5 * ((K + 1) * (PQ Q).card) := Nat.mul_le_mul_left _ h2
      _ = 256 * (K + 1) ^ 6 * (PQ Q).card := by ring
  · intro p hp
    obtain ⟨Q, hQQ, hpQ⟩ := mem_biUnion.mp hp
    rw [hTpQ Q hQQ p hpQ]
    obtain ⟨h1, h2⟩ := hTfin Q hQQ p hpQ
    refine ⟨h1.trans (filter_subset _ _), ?_⟩
    calc (M : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 4 * (K + 1) * (Tfin Q p).card := h2
      _ = 256 * ((K : ℝ) + 1) ^ 5 * (Tfin Q p).card := by ring
  · intro Q hQQ
    rw [hPimg] at hQQ
    obtain ⟨-, -, h0, h1, h2, hu, h3, -⟩ := hQ Q hQQ
    exact ⟨h1, h2, fun U hU => ⟨(h3 U hU).1, (h3 U hU).2.1⟩, h0, hu⟩
  · intro p hp T hT
    obtain ⟨Q, hQQ, hpQ⟩ := mem_biUnion.mp hp
    rw [hTpQ Q hQQ p hpQ] at hT
    rw [(hPfib Q hQQ p hpQ).2]
    exact (mem_filter.mp ((hTfin Q hQQ p hpQ).1 hT)).2
  · intro Q hQQ
    rw [hPimg] at hQQ
    rw [hPfilter Q hQQ]
    refine ⟨hMQ Q hQQ, by exact_mod_cast hnice Q hQQ, fun p hp hpQ => ?_⟩
    have hpQ' : p ∈ PQ Q := by
      rw [← hPfilter Q hQQ]; exact mem_filter.mpr ⟨hp, hpQ⟩
    rw [hTpQ Q hQQ p hpQ']
    obtain ⟨F, hF, h1, h2, h3, h4⟩ := hslope Q hQQ p hpQ'
    exact ⟨F, hF, h1, by exact_mod_cast h2, h3, h4⟩
  · intro Q hQQ
    rw [hPimg] at hQQ ⊢
    have hA : (TQ Q).card * (M : ℝ) ≤ 364 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * MQ Q *
        (2 * N * MΔ) := by
      refine (h512 Q hQQ).trans ?_
      have : (((PQ Q).biUnion (Tfin Q)).card : ℝ) ≤ 2 * N * MΔ := by exact_mod_cast h511 Q hQQ
      have hc : (0 : ℝ) ≤ 364 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * MQ Q := by positivity
      exact mul_le_mul_of_nonneg_left this hc
    have hB : (N : ℝ) * TΔ.card ≤ T0.card := by exact_mod_cast h510
    have hTΔ0 : (0 : ℝ) ≤ TΔ.card := by positivity
    have hc2 : (0 : ℝ) ≤ 728 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * MQ Q * MΔ := by positivity
    calc (TΔ.card : ℝ) * (TQ Q).card * M = TΔ.card * ((TQ Q).card * M) := by ring
      _ ≤ TΔ.card * (364 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * MQ Q * (2 * N * MΔ)) :=
          mul_le_mul_of_nonneg_left hA hTΔ0
      _ = 728 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * MQ Q * MΔ * (N * TΔ.card) := by ring
      _ ≤ 728 * (256 * ((K : ℝ) + 1) ^ 4) * (K + 1) * MQ Q * MΔ * T0.card :=
          mul_le_mul_of_nonneg_left hB hc2
      _ = 186368 * ((K : ℝ) + 1) ^ 5 * T0.card * MΔ * MQ Q := by ring

end

end Kolmogorov.PointToSet
