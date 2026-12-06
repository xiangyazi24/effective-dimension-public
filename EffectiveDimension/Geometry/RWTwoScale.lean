/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSInductionCoarse

/-!
# Ren–Wang, Proposition 4.3: two-scale refinement of a nice configuration

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Definition 4.2 and Proposition 4.3 with its proof (text l. 432–511),
a variant of Orponen–Shmerkin [30, Proposition 4.1]. Levels `m ≤ n` (`Δ = 2^{-m}`, `δ = 2^{-n}`),
`|P₀|, |T₀| ≤ 2^K`, `L = K + 1`; the `≈_δ` losses of the paper become powers of `L`.

`rw_prop_43`: from a `(δ, s, C₁, M)`-nice configuration `(P₀, T₀)` with chosen families `T₀(p)` of `M` tubes, there
are a set `Q₁` of `Δ`-squares, sets `P̄_Q ⊆ P₀ ∩ Q`, `Δ`-families `T_Δ(Q)` and numbers `M_Δ, H, 2^k` with
* (mass) `|P₀| ≤ 2 L⁴ Σ_{Q ∈ Q₁} |P̄_Q|`;
* (uniformity at `Δ`) `2^k ≤ |P̄_Q| < 2^{k+1}`;
* (conclusion (1)) `T_Δ(Q)` is a `(Δ, s, 8 L² C₁)`-set of exactly `M_Δ` tubes meeting `Q`;
* (conclusion (2), covering) every `U ∈ T_Δ(Q)` contains at least `H` of the incidences
  `{(p, T) : p ∈ P̄_Q, T ∈ T₀(p)}`, and `H M_Δ ≤ M |P̄_Q| ≤ 32 L² H M_Δ`.

`rw_prop_43_cover` is conclusion (2) in the paper's form: for any `Q' ⊆ Q₁` and `T'(Q) ⊆ T_Δ(Q)`, the restricted
incidences `Σ_{Q ∈ Q'} Σ_{p ∈ P̄_Q} |{T ∈ T₀(p) : T^Δ ∈ T'(Q)}|` are at least `H Σ_{Q ∈ Q'} |T'(Q)|`.

The proof: Proposition 4.1 of [30] in every `Δ`-square (`os_thick_cover`), then three weighted pigeonholes (by
`|T^Δ(Q)|`, by `H_Q` and by `|P̄_Q|`, each weighted by `|P₀ ∩ Q|`), then trimming `T^Δ(Q)` to the common size.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Ren–Wang, Proposition 4.3** (with explicit losses in `L = K + 1`). -/
theorem rw_prop_43 {m n K : ℕ} (hmn : m ≤ n) {s C₁ : ℝ} {M : ℕ}
    (P0 T0 : Finset (ℤ × ℤ)) (hP0 : P0.Nonempty) (T0f : ℤ × ℤ → Finset (ℤ × ℤ))
    (hT0f : ∀ p ∈ P0, T0f p ⊆ T0 ∧ IsDyadicNonconcentrated n s C₁ (T0f p) ∧ (T0f p).card = M ∧
      ∀ T ∈ T0f p, OSSlopeOK n T ∧ osMeets n p T)
    (hP0K : P0.card ≤ 2 ^ K) (hT0K : T0.card ≤ 2 ^ K) :
    ∃ Q1 : Finset (ℤ × ℤ), ∃ Pb TΔf : ℤ × ℤ → Finset (ℤ × ℤ), ∃ MΔ H k : ℕ,
      Q1 ⊆ P0.image (osAnc m n) ∧ Q1.Nonempty ∧ 0 < MΔ ∧ 0 < H ∧
      (P0.card : ℝ) ≤ 2 * ((K : ℝ) + 1) ^ 4 * ∑ Q ∈ Q1, ((Pb Q).card : ℝ) ∧
      ∀ Q ∈ Q1, Pb Q ⊆ P0.filter (fun p => osAnc m n p = Q) ∧
        2 ^ k ≤ (Pb Q).card ∧ (Pb Q).card < 2 * 2 ^ k ∧
        TΔf Q ⊆ T0.image (osAnc m n) ∧ (TΔf Q).card = MΔ ∧
        IsDyadicNonconcentrated m s (8 * ((K : ℝ) + 1) ^ 2 * C₁) (TΔf Q) ∧
        (∀ U ∈ TΔf Q, OSSlopeOK m U ∧ osMeets m Q U ∧ H ≤ ∑ p ∈ Pb Q, osFib m n (T0f p) U) ∧
        (M : ℝ) * (Pb Q).card ≤ 32 * ((K : ℝ) + 1) ^ 2 * H * MΔ ∧
        (H : ℝ) * MΔ ≤ M * (Pb Q).card := by
  classical
  set L : ℕ := K + 1 with hL
  have hLK : ((L : ℕ) : ℝ) = (K : ℝ) + 1 := by simp [hL]
  have hLr : (1 : ℝ) ≤ L := by rw [hLK]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  set D0 := P0.image (osAnc m n) with hD0
  set PQ : ℤ × ℤ → Finset (ℤ × ℤ) := fun Q => P0.filter (fun p => osAnc m n p = Q) with hPQ
  have hPQne : ∀ Q ∈ D0, (PQ Q).Nonempty := by
    intro Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
    exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  have hPQsub : ∀ Q, PQ Q ⊆ P0 := fun Q => filter_subset _ _
  obtain ⟨p₀, hp₀⟩ := hP0
  have hMpos : 0 < M := by
    rw [← (hT0f p₀ hp₀).2.2.1]; exact (hT0f p₀ hp₀).2.1.1.card_pos
  have hMK : M ≤ 2 ^ K := by
    rw [← (hT0f p₀ hp₀).2.2.1]; exact (card_le_card (hT0f p₀ hp₀).1).trans hT0K
  -- Step A: Proposition 4.1 of [30] in every `Δ`-square.
  have hA : ∀ Q ∈ D0, ∃ P' ⊆ PQ Q, ∃ TΔ : Finset (ℤ × ℤ), ∃ H : ℕ,
      (PQ Q).card ≤ (K + 1) * P'.card ∧
      IsDyadicNonconcentrated m s (4 * (K + 1) ^ 2 * C₁) TΔ ∧ 0 < H ∧
      (M : ℝ) * P'.card ≤ 8 * (K + 1) ^ 2 * H * TΔ.card ∧
      (H : ℝ) * TΔ.card ≤ M * P'.card ∧
      (∀ U ∈ TΔ, H ≤ ∑ p ∈ P', osFib m n (T0f p) U) ∧
      ∀ U ∈ TΔ, ∃ p ∈ P', ∃ T ∈ T0f p, osAnc m n T = U := by
    intro Q hQ
    exact os_thick_cover hmn (PQ Q) (hPQne Q hQ) T0f
      (fun p hp => (hT0f p (hPQsub Q hp)).2.1)
      (fun p hp => by rw [(hT0f p (hPQsub Q hp)).2.2.1]; have : (0 : ℝ) ≤ M := by positivity
                      linarith)
      (fun p hp => by rw [(hT0f p (hPQsub Q hp)).2.2.1])
      (fun p hp => (card_le_card (hT0f p (hPQsub Q hp)).1).trans hT0K)
      ((card_le_card (hPQsub Q)).trans hP0K)
  choose! Pbar hPbarsub TD HQ hPbar hTD hHpos hMH hHM hHcount hTDanc using hA
  have hTDimg : ∀ Q ∈ D0, TD Q ⊆ T0.image (osAnc m n) := by
    intro Q hQ U hU
    obtain ⟨p, hp, T, hT, rfl⟩ := hTDanc Q hQ U hU
    exact mem_image_of_mem _ ((hT0f p (hPQsub Q (hPbarsub Q hQ hp))).1 hT)
  have hTDgeom : ∀ Q ∈ D0, ∀ U ∈ TD Q, OSSlopeOK m U ∧ osMeets m Q U := by
    intro Q hQ U hU
    obtain ⟨p, hp, T, hT, rfl⟩ := hTDanc Q hQ U hU
    have hpP := hPbarsub Q hQ hp
    have hpQ : osAnc m n p = Q := (mem_filter.mp hpP).2
    have hTT := (hT0f p (hPQsub Q hpP)).2.2.2 T hT
    refine ⟨OSSlopeOK_ancestor hmn hTT.1, ?_⟩
    rw [← hpQ]; exact osMeets_ancestor hmn hTT.2
  have hTDK : ∀ Q ∈ D0, (TD Q).card ≤ 2 ^ K := fun Q hQ =>
    (card_le_card (hTDimg Q hQ)).trans (card_image_le.trans hT0K)
  have hPbK : ∀ Q ∈ D0, (Pbar Q).card ≤ 2 ^ K := fun Q hQ =>
    (card_le_card ((hPbarsub Q hQ).trans (hPQsub Q))).trans hP0K
  have hHK : ∀ Q ∈ D0, HQ Q ≤ 2 ^ (2 * K) := by
    intro Q hQ
    have h1 := hHM Q hQ
    have hTDpos : (1 : ℝ) ≤ (TD Q).card := by exact_mod_cast (hTD Q hQ).1.card_pos
    have h2 : (HQ Q : ℝ) ≤ M * (Pbar Q).card := by
      have : (0 : ℝ) ≤ HQ Q := by positivity
      nlinarith
    have h3 : ((M * (Pbar Q).card : ℕ) : ℝ) ≤ ((2 ^ K * 2 ^ K : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hMK (hPbK Q hQ)
    have : (HQ Q : ℝ) ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := by
      rw [two_mul, pow_add]; push_cast at h3 ⊢; linarith
    exact_mod_cast this
  -- Step B: three weighted pigeonholes, weights `|P₀ ∩ Q|`.
  set c : ℤ × ℤ → ℕ := fun Q => (PQ Q).card with hc
  obtain ⟨i, -, hi⟩ := exists_large_weighted_class D0 c (fun Q => Nat.log 2 (TD Q).card) K
    (fun Q hQ => log_two_le_of_le_two_pow (hTDK Q hQ))
  set D1 := D0.filter (fun Q => Nat.log 2 (TD Q).card = i) with hD1
  have hD1D : D1 ⊆ D0 := filter_subset _ _
  obtain ⟨j, -, hj⟩ := exists_large_weighted_class D1 c (fun Q => Nat.log 2 (HQ Q)) (2 * K)
    (fun Q hQ => log_two_le_of_le_two_pow (hHK Q (hD1D hQ)))
  set D2 := D1.filter (fun Q => Nat.log 2 (HQ Q) = j) with hD2
  have hD2D : D2 ⊆ D1 := filter_subset _ _
  obtain ⟨k, -, hk⟩ := exists_large_weighted_class D2 c (fun Q => Nat.log 2 (Pbar Q).card) K
    (fun Q hQ => log_two_le_of_le_two_pow (hPbK Q (hD1D (hD2D hQ))))
  set Q1 := D2.filter (fun Q => Nat.log 2 (Pbar Q).card = k) with hQ1
  have hQ1D2 : Q1 ⊆ D2 := filter_subset _ _
  have hQ1D : Q1 ⊆ D0 := hQ1D2.trans (hD2D.trans hD1D)
  have hQ1i : ∀ Q ∈ Q1, 2 ^ i ≤ (TD Q).card ∧ (TD Q).card < 2 * 2 ^ i := by
    intro Q hQ
    have h := (mem_filter.mp (hD2D (hQ1D2 hQ))).2
    rw [← h]; exact pow_log_bounds (hTD Q (hQ1D hQ)).1.card_pos.ne'
  have hQ1j : ∀ Q ∈ Q1, 2 ^ j ≤ HQ Q ∧ HQ Q < 2 * 2 ^ j := by
    intro Q hQ
    have h := (mem_filter.mp (hQ1D2 hQ)).2
    rw [← h]; exact pow_log_bounds (hHpos Q (hQ1D hQ)).ne'
  have hQ1k : ∀ Q ∈ Q1, 2 ^ k ≤ (Pbar Q).card ∧ (Pbar Q).card < 2 * 2 ^ k := by
    intro Q hQ
    have h := (mem_filter.mp hQ).2
    rw [← h]
    refine pow_log_bounds ?_
    have h1 := hPbar Q (hQ1D hQ)
    have h2 := (hPQne Q (hQ1D hQ)).card_pos
    intro h0; rw [h0, mul_zero] at h1; omega
  -- mass
  have hsumD0 : P0.card = ∑ Q ∈ D0, c Q := card_eq_sum_card_image (osAnc m n) P0
  have hmass : (P0.card : ℝ) ≤ 2 * ((K : ℝ) + 1) ^ 4 * ∑ Q ∈ Q1, ((Pbar Q).card : ℝ) := by
    have h1 : (P0.card : ℝ) ≤ L * (2 * K + 1) * L * ∑ Q ∈ Q1, (c Q : ℝ) := by
      have : P0.card ≤ (K + 1) * ((2 * K + 1) * ((K + 1) * ∑ Q ∈ Q1, c Q)) := by
        rw [hsumD0]
        exact hi.trans (Nat.mul_le_mul_left _ (hj.trans (Nat.mul_le_mul_left _ hk)))
      have h' : (P0.card : ℝ) ≤ ((K + 1) * ((2 * K + 1) * ((K + 1) * ∑ Q ∈ Q1, c Q) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h'; rw [hLK]; linarith
    have h2 : ∑ Q ∈ Q1, (c Q : ℝ) ≤ L * ∑ Q ∈ Q1, ((Pbar Q).card : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun Q hQ => ?_
      have := hPbar Q (hQ1D hQ)
      rw [hLK]; exact_mod_cast this
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hS : (0 : ℝ) ≤ ∑ Q ∈ Q1, ((Pbar Q).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [hLK] at h1 h2
    calc (P0.card : ℝ) ≤ (K + 1) * (2 * K + 1) * (K + 1) * ∑ Q ∈ Q1, (c Q : ℝ) := h1
      _ ≤ (K + 1) * (2 * K + 1) * (K + 1) * ((K + 1) * ∑ Q ∈ Q1, ((Pbar Q).card : ℝ)) := by gcongr
      _ ≤ 2 * ((K : ℝ) + 1) ^ 4 * ∑ Q ∈ Q1, ((Pbar Q).card : ℝ) := by
          have : (K + 1) * (2 * (K : ℝ) + 1) * (K + 1) * (K + 1) ≤ 2 * ((K : ℝ) + 1) ^ 4 := by
            have h3 : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := by positivity
            have := mul_le_mul_of_nonneg_right (show 2 * (K : ℝ) + 1 ≤ 2 * ((K : ℝ) + 1) by linarith) h3
            calc (K + 1) * (2 * (K : ℝ) + 1) * (K + 1) * (K + 1) = (2 * (K : ℝ) + 1) * ((K : ℝ) + 1) ^ 3 := by
                  ring
              _ ≤ 2 * ((K : ℝ) + 1) * ((K : ℝ) + 1) ^ 3 := this
              _ = 2 * ((K : ℝ) + 1) ^ 4 := by ring
          calc (K + 1) * (2 * (K : ℝ) + 1) * (K + 1) * ((K + 1) * ∑ Q ∈ Q1, ((Pbar Q).card : ℝ))
              = (K + 1) * (2 * (K : ℝ) + 1) * (K + 1) * (K + 1) * ∑ Q ∈ Q1, ((Pbar Q).card : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this hS
  have hQ1ne : Q1.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    rw [h, sum_empty, mul_zero] at hmass
    have : (0 : ℝ) < P0.card := by exact_mod_cast card_pos.mpr ⟨p₀, hp₀⟩
    linarith
  -- Step C: trimming to `M_Δ = 2^i`.
  have hE : ∀ Q ∈ Q1, ∃ F ⊆ TD Q, F.card = 2 ^ i := fun Q hQ =>
    exists_subset_card_eq (hQ1i Q hQ).1
  choose! TΔf hTΔfsub hTΔfcard using hE
  refine ⟨Q1, Pbar, TΔf, 2 ^ i, 2 ^ j, k, hQ1D, hQ1ne, by positivity, by positivity, hmass,
    fun Q hQ => ?_⟩
  have hQD := hQ1D hQ
  have hFne : (TΔf Q).Nonempty := by
    rw [← card_pos, hTΔfcard Q hQ]; positivity
  have hnc : IsDyadicNonconcentrated m s (8 * ((K : ℝ) + 1) ^ 2 * C₁) (TΔf Q) := by
    have h := (hTD Q hQD).of_subset (hTΔfsub Q hQ) hFne (r := 2) (by
      rw [hTΔfcard Q hQ]
      have := (hQ1i Q hQ).2
      push_cast; exact_mod_cast this.le)
    rwa [show (2 : ℝ) * (4 * ((K : ℝ) + 1) ^ 2 * C₁) = 8 * ((K : ℝ) + 1) ^ 2 * C₁ by ring] at h
  have hHj := hQ1j Q hQ
  have hTi := hQ1i Q hQ
  refine ⟨hPbarsub Q hQD, (hQ1k Q hQ).1, (hQ1k Q hQ).2, (hTΔfsub Q hQ).trans (hTDimg Q hQD),
    hTΔfcard Q hQ, hnc, fun U hU => ?_, ?_, ?_⟩
  · have hU' := hTΔfsub Q hQ hU
    exact ⟨(hTDgeom Q hQD U hU').1, (hTDgeom Q hQD U hU').2,
      hHj.1.trans (hHcount Q hQD U hU')⟩
  · have h1 := hMH Q hQD
    have hH : (HQ Q : ℝ) ≤ 2 * 2 ^ j := by exact_mod_cast hHj.2.le
    have hT : ((TD Q).card : ℝ) ≤ 2 * 2 ^ i := by exact_mod_cast hTi.2.le
    push_cast
    calc (M : ℝ) * (Pbar Q).card ≤ 8 * (K + 1) ^ 2 * HQ Q * (TD Q).card := h1
      _ ≤ 8 * (K + 1) ^ 2 * (2 * 2 ^ j) * (2 * 2 ^ i) := by gcongr
      _ = 32 * ((K : ℝ) + 1) ^ 2 * 2 ^ j * 2 ^ i := by ring
  · have h1 := hHM Q hQD
    have hH : (2 : ℝ) ^ j ≤ HQ Q := by exact_mod_cast hHj.1
    have hT : (2 : ℝ) ^ i ≤ (TD Q).card := by exact_mod_cast hTi.1
    push_cast
    calc (2 : ℝ) ^ j * 2 ^ i ≤ HQ Q * (TD Q).card := by gcongr
      _ ≤ _ := h1

/-- **Conclusion (2) of Proposition 4.3**: refinements of the coarse configuration cover the fine one. -/
theorem rw_prop_43_cover {m n : ℕ} (T0f Pb TΔf : ℤ × ℤ → Finset (ℤ × ℤ)) {H : ℕ} {Q1 : Finset (ℤ × ℤ)}
    (hcov : ∀ Q ∈ Q1, ∀ U ∈ TΔf Q, H ≤ ∑ p ∈ Pb Q, osFib m n (T0f p) U)
    (Q' : Finset (ℤ × ℤ)) (hQ' : Q' ⊆ Q1) (T' : ℤ × ℤ → Finset (ℤ × ℤ)) (hT' : ∀ Q ∈ Q', T' Q ⊆ TΔf Q) :
    H * ∑ Q ∈ Q', (T' Q).card ≤
      ∑ Q ∈ Q', ∑ p ∈ Pb Q, ((T0f p).filter (fun T => osAnc m n T ∈ T' Q)).card := by
  rw [mul_sum]
  refine sum_le_sum fun Q hQ => ?_
  calc H * (T' Q).card = ∑ _U ∈ T' Q, H := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ U ∈ T' Q, ∑ p ∈ Pb Q, osFib m n (T0f p) U :=
        sum_le_sum fun U hU => hcov Q (hQ' hQ) U (hT' Q hQ hU)
    _ = ∑ p ∈ Pb Q, ∑ U ∈ T' Q, osFib m n (T0f p) U := sum_comm
    _ = _ := sum_congr rfl fun p _ => (card_filter_anc_mem m n (T0f p) (T' Q)).symm

end

end Kolmogorov.PointToSet
