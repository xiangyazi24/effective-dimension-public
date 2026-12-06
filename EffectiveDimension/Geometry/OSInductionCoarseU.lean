/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSUnifTrim

/-!
# Orponen–Shmerkin, Proposition 5.2 with Remark 5.5: the coarse scale

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Proposition 5.2 and Remark 5.5, and
arXiv:2301.10199, (5.12) (text l. 2270–2280).

`os_induction_coarse_unif` is `os_induction_coarse` with one more pigeonholing step (Remark 5.5):
the families `T_Δ(Q)` have exact fibres `2^k` at a level `h ≤ m`, with `k` independent of `Q`
(`exists_exact_fibres_family`). This costs a factor `(K+1)²` in the number of `Δ`-squares and `4(K+1)`
in the sizes of `T_Δ(Q)`; the Markov step (5.8) is unchanged up to constants.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Orponen–Shmerkin, Proposition 5.2, coarse part, with Remark 5.5**: the families `T_Δ(Q)`
have exact fibres `2^k` at the level `h ≤ m`. The hypothesis `h ≤ m` is not needed. -/
theorem os_induction_coarse_unif {h m n K : ℕ} (_hhm : h ≤ m) (hmn : m ≤ n) {s C₁ : ℝ} {M : ℕ}
    (P0 T0 : Finset (ℤ × ℤ)) (hP0 : P0.Nonempty) (T0f : ℤ × ℤ → Finset (ℤ × ℤ))
    (hT0f : ∀ p ∈ P0, T0f p ⊆ T0 ∧ IsDyadicNonconcentrated n s C₁ (T0f p) ∧ (T0f p).card = M ∧
      ∀ T ∈ T0f p, OSSlopeOK n T ∧ osMeets n p T)
    (hP0K : P0.card ≤ 2 ^ K) (hT0K : T0.card ≤ 2 ^ K) :
    ∃ Q2 : Finset (ℤ × ℤ), ∃ TΔf Pc : ℤ × ℤ → Finset (ℤ × ℤ), ∃ MΔ N k : ℕ,
      Q2 ⊆ P0.image (osAnc m n) ∧
      (P0.image (osAnc m n)).card ≤ 4 * (K + 1) ^ 4 * Q2.card ∧
      0 < MΔ ∧ 0 < N ∧
      ∀ Q ∈ Q2, Pc Q ⊆ P0.filter (fun p => osAnc m n p = Q) ∧
        (P0.filter (fun p => osAnc m n p = Q)).card ≤ 256 * (K + 1) ^ 5 * (Pc Q).card ∧
        TΔf Q ⊆ T0.image (osAnc m n) ∧ (TΔf Q).card = MΔ ∧
        IsDyadicNonconcentrated m s (64 * (K + 1) ^ 4 * C₁) (TΔf Q) ∧
        (∀ V ∈ (TΔf Q).image (osAnc h m), osFib h m (TΔf Q) V = 2 ^ k) ∧
        (∀ U ∈ TΔf Q, OSSlopeOK m U ∧ osMeets m Q U ∧ N ≤ osFib m n T0 U ∧
          osFib m n T0 U < 2 * N) ∧
        ∀ p ∈ Pc Q, (M : ℝ) ≤
          256 * (K + 1) ^ 4 * ((T0f p).filter (fun T => osAnc m n T ∈ TΔf Q)).card := by
  classical
  set L : ℕ := K + 1 with hL
  have hL1 : 1 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLK : ((L : ℕ) : ℝ) = (K : ℝ) + 1 := by simp [hL]
  set D0 := P0.image (osAnc m n) with hD0
  set PQ : ℤ × ℤ → Finset (ℤ × ℤ) := fun Q => P0.filter (fun p => osAnc m n p = Q) with hPQ
  have hPQne : ∀ Q ∈ D0, (PQ Q).Nonempty := by
    intro Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
    exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  have hPQsub : ∀ Q, PQ Q ⊆ P0 := fun Q => filter_subset _ _
  -- `M > 0`
  obtain ⟨p₀, hp₀⟩ := hP0
  have hMpos : 0 < M := by
    rw [← (hT0f p₀ hp₀).2.2.1]; exact (hT0f p₀ hp₀).2.1.1.card_pos
  -- Step A: Proposition 4.1 for every `Q`.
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
  choose! Pbar hPbarsub TD H hPbar hTD hHpos hMH hHM hHcount hTDanc using hA
  -- Properties of `T^Δ(Q)`.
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
  -- Step B: pigeonhole `|T^Δ(Q)| ~ 2^i`.
  obtain ⟨i, -, hi⟩ := exists_large_weighted_class D0 (fun _ => 1)
    (fun Q => Nat.log 2 (TD Q).card) K (fun Q hQ => log_two_le_of_le_two_pow (hTDK Q hQ))
  simp only [sum_const, smul_eq_mul, mul_one] at hi
  set Q1 := D0.filter (fun Q => Nat.log 2 (TD Q).card = i) with hQ1
  have hQ1D : Q1 ⊆ D0 := filter_subset _ _
  have hQ1size : ∀ Q ∈ Q1, 2 ^ i ≤ (TD Q).card ∧ (TD Q).card < 2 * 2 ^ i := by
    intro Q hQ
    obtain ⟨hQD, hQi⟩ := mem_filter.mp hQ
    rw [← hQi]; exact pow_log_bounds (hTD Q hQD).1.card_pos.ne'
  -- Step C: pigeonhole the tubes by `|T₀ ∩ U| ~ N`, weighted by multiplicity.
  set A := Q1.biUnion TD with hA
  set cQ : ℤ × ℤ → ℕ := fun U => (Q1.filter fun Q => U ∈ TD Q).card with hcQ
  have hAimg : ∀ U ∈ A, U ∈ T0.image (osAnc m n) := by
    intro U hU
    obtain ⟨Q, hQ, hUQ⟩ := mem_biUnion.mp hU
    exact hTDimg Q (hQ1D hQ) hUQ
  have hfibK : ∀ U ∈ A, Nat.log 2 (osFib m n T0 U) ≤ K := fun U _ =>
    log_two_le_of_le_two_pow (((sum_osFib_le_card m n T0 {U}).trans_eq' (by simp)).trans hT0K)
  obtain ⟨jN, -, hjN⟩ := exists_large_weighted_class A cQ (fun U => Nat.log 2 (osFib m n T0 U)) K
    hfibK
  set N := 2 ^ jN with hN
  set T' : ℤ × ℤ → Finset (ℤ × ℤ) := fun Q => (TD Q).filter
    (fun U => Nat.log 2 (osFib m n T0 U) = jN) with hT'
  have hT'sub : ∀ Q, T' Q ⊆ TD Q := fun Q => filter_subset _ _
  have hT'fib : ∀ Q ∈ Q1, ∀ U ∈ T' Q, N ≤ osFib m n T0 U ∧ osFib m n T0 U < 2 * N := by
    intro Q hQ U hU
    obtain ⟨hUQ, hUj⟩ := mem_filter.mp hU
    obtain ⟨T, hT, rfl⟩ := mem_image.mp (hTDimg Q (hQ1D hQ) hUQ)
    rw [hN, ← hUj]
    exact pow_log_bounds (osFib_ne_zero (mem_image_of_mem _ hT))
  -- (5.4): `Σ_Q |T^Δ(Q)| ≤ L Σ_Q |T'(Q)|`
  have hsumA : ∑ U ∈ A, cQ U = ∑ Q ∈ Q1, (TD Q).card := by
    rw [sum_card_filter_mem]
    refine sum_congr rfl fun Q hQ => ?_
    congr 1
    ext U; simp only [mem_filter, hA, mem_biUnion]
    exact ⟨fun h => h.2, fun h => ⟨⟨Q, hQ, h⟩, h⟩⟩
  have hsumA' : ∑ U ∈ A.filter (fun U => Nat.log 2 (osFib m n T0 U) = jN), cQ U =
      ∑ Q ∈ Q1, (T' Q).card := by
    rw [sum_card_filter_mem]
    refine sum_congr rfl fun Q hQ => ?_
    congr 1
    ext U; simp only [mem_filter, hA, mem_biUnion, hT']
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨Q, hQ, h.1⟩, h.2⟩, h.1⟩⟩
  have h54 : ∑ Q ∈ Q1, (TD Q).card ≤ L * ∑ Q ∈ Q1, (T' Q).card := by
    rw [← hsumA, ← hsumA']; exact hjN
  -- Step D: keep the `Q` whose class keeps a `1/(2L)` fraction ((5.6)).
  set θ : ℝ := (2 ^ i : ℝ) / (2 * L) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set Q2 := Q1.filter (fun Q => θ ≤ ((T' Q).card : ℝ)) with hQ2
  have hQ2Q1 : Q2 ⊆ Q1 := filter_subset _ _
  have hQ2bound : (Q1.card : ℝ) ≤ 4 * L * Q2.card := by
    have hmk := sum_le_filter_add Q1 (fun Q => ((T' Q).card : ℝ)) (B := 2 * 2 ^ i) hθ0
      (fun Q hQ => by
        have := (card_le_card (hT'sub Q)).trans (hQ1size Q hQ).2.le
        exact_mod_cast this)
    have hlow : (Q1.card : ℝ) * 2 ^ i ≤ L * ∑ Q ∈ Q1, ((T' Q).card : ℝ) := by
      have h1 : Q1.card * 2 ^ i ≤ ∑ Q ∈ Q1, (TD Q).card := by
        calc Q1.card * 2 ^ i = ∑ _Q ∈ Q1, 2 ^ i := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum fun Q hQ => (hQ1size Q hQ).1
      have h2 := h1.trans h54
      have : ((Q1.card * 2 ^ i : ℕ) : ℝ) ≤ ((L * ∑ Q ∈ Q1, (T' Q).card : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at this; exact this
    have hLpos : (0 : ℝ) < L := by linarith
    have e : θ * Q1.card * L = Q1.card * 2 ^ i / 2 := by
      rw [hθ]; field_simp
    have hp : (0 : ℝ) < 2 ^ i := by positivity
    have : (Q1.card : ℝ) * 2 ^ i ≤ L * (2 * 2 ^ i * Q2.card + θ * Q1.card) := by
      have := mul_le_mul_of_nonneg_left hmk hLpos.le
      linarith
    nlinarith
  have hD0Q1 : (D0.card : ℝ) ≤ L * Q1.card := by exact_mod_cast hi
  have hD0Q2 : D0.card ≤ 4 * L ^ 2 * Q2.card := by
    have : (D0.card : ℝ) ≤ 4 * L ^ 2 * Q2.card := by
      have hLpos : (0 : ℝ) ≤ L := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hQ2bound hLpos]
    exact_mod_cast this
  have hD0pos : 0 < D0.card := card_pos.mpr ⟨_, mem_image_of_mem _ hp₀⟩
  have hQ2ne : Q2.Nonempty := by
    rw [← card_pos]; by_contra h; push Not at h
    rw [Nat.le_zero.mp h, mul_zero] at hD0Q2; omega
  -- Step E (Remark 5.5): exact fibres `2^k` at level `h`, common size `M_Δ = 2^k F`.
  have hT'ne : ∀ Q ∈ Q2, (T' Q).Nonempty ∧ (T' Q).card ≤ 2 ^ K := by
    intro Q hQ
    have h1 : θ ≤ ((T' Q).card : ℝ) := (mem_filter.mp hQ).2
    have hθpos : (0 : ℝ) < θ := by positivity
    refine ⟨?_, (card_le_card (hT'sub Q)).trans (hTDK Q (hQ1D (hQ2Q1 hQ)))⟩
    rw [← card_pos]; exact_mod_cast hθpos.trans_le h1
  obtain ⟨Q3, hQ3Q2, TΔf, k, F, hQ3c, hFpos, hQ3⟩ :=
    exists_exact_fibres_family h m Q2 hQ2ne T' hT'ne
  set MΔ := 2 ^ k * F with hMΔ
  have hMΔpos : 0 < MΔ := Nat.mul_pos (Nat.two_pow_pos k) hFpos
  have hTΔfsub : ∀ Q ∈ Q3, TΔf Q ⊆ T' Q := fun Q hQ => (hQ3 Q hQ).1
  have hTΔfcard : ∀ Q ∈ Q3, (TΔf Q).card = MΔ := fun Q hQ => (hQ3 Q hQ).2.1
  have hTDle : ∀ Q ∈ Q3, ((TD Q).card : ℝ) ≤ 16 * L ^ 2 * MΔ := by
    intro Q hQ
    have hQ2m := hQ3Q2 hQ
    have h1 : ((TD Q).card : ℝ) < 2 * 2 ^ i := by exact_mod_cast (hQ1size Q (hQ2Q1 hQ2m)).2
    have hLpos : (0 : ℝ) < L := by linarith
    have h2 : θ ≤ ((T' Q).card : ℝ) := (mem_filter.mp hQ2m).2
    have h3 : ((T' Q).card : ℝ) ≤ 4 * L * MΔ := by
      have := (hQ3 Q hQ).2.2.1; rw [hTΔfcard Q hQ] at this
      have h' : ((T' Q).card : ℝ) ≤ 4 * ((K : ℝ) + 1) * MΔ := by exact_mod_cast this
      rw [← hLK] at h'; exact h'
    have h4 : (2 : ℝ) ^ i = 2 * L * θ := by rw [hθ]; field_simp
    nlinarith
  have hD0Q3 : D0.card ≤ 4 * L ^ 4 * Q3.card := by
    calc D0.card ≤ 4 * L ^ 2 * Q2.card := hD0Q2
      _ ≤ 4 * L ^ 2 * (L ^ 2 * Q3.card) := Nat.mul_le_mul_left _ hQ3c
      _ = 4 * L ^ 4 * Q3.card := by ring
  have hTΔfTD : ∀ Q ∈ Q3, TΔf Q ⊆ TD Q := fun Q hQ => (hTΔfsub Q hQ).trans (hT'sub Q)
  -- Step F: Markov for (5.8).
  set Tp : ℤ × ℤ → ℤ × ℤ → Finset (ℤ × ℤ) := fun Q p =>
    (T0f p).filter (fun T => osAnc m n T ∈ TΔf Q) with hTp
  set Pc : ℤ × ℤ → Finset (ℤ × ℤ) := fun Q =>
    (Pbar Q).filter (fun p => (M : ℝ) ≤ 256 * L ^ 4 * (Tp Q p).card) with hPc
  have hF : ∀ Q ∈ Q3, (Pbar Q).card ≤ 256 * L ^ 4 * (Pc Q).card := by
    intro Q hQ
    have hQD := hQ1D (hQ2Q1 (hQ3Q2 hQ))
    have hLpos : (0 : ℝ) < L := by linarith
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    -- `Σ_p |T(p)| ≥ M_Δ H_Q`
    have hsum : MΔ * H Q ≤ ∑ p ∈ Pbar Q, (Tp Q p).card := by
      calc MΔ * H Q = ∑ _U ∈ TΔf Q, H Q := by rw [sum_const, smul_eq_mul, hTΔfcard Q hQ]
        _ ≤ ∑ U ∈ TΔf Q, ∑ p ∈ Pbar Q, osFib m n (T0f p) U :=
            sum_le_sum fun U hU => hHcount Q hQD U (hTΔfTD Q hQ hU)
        _ = ∑ p ∈ Pbar Q, ∑ U ∈ TΔf Q, osFib m n (T0f p) U := sum_comm
        _ = ∑ p ∈ Pbar Q, (Tp Q p).card :=
            sum_congr rfl fun p _ => (card_filter_anc_mem m n (T0f p) (TΔf Q)).symm
    have hsum' : (MΔ : ℝ) * H Q ≤ ∑ p ∈ Pbar Q, ((Tp Q p).card : ℝ) := by exact_mod_cast hsum
    -- `M |P̄_Q| ≤ 32 L³ H_Q M_Δ`
    have hMP : (M : ℝ) * (Pbar Q).card ≤ 128 * L ^ 4 * H Q * MΔ := by
      have h1 := hMH Q hQD
      rw [← hLK] at h1
      have h2 := hTDle Q hQ
      have hH0 : (0 : ℝ) ≤ H Q := by positivity
      calc (M : ℝ) * (Pbar Q).card ≤ 8 * L ^ 2 * H Q * (TD Q).card := h1
        _ ≤ 8 * L ^ 2 * H Q * (16 * L ^ 2 * MΔ) := by gcongr
        _ = 128 * L ^ 4 * H Q * MΔ := by ring
    have hmk := sum_le_filter_add (Pbar Q) (fun p => ((Tp Q p).card : ℝ)) (B := M)
      (θ := M / (256 * L ^ 4)) (by positivity) (fun p hp => by
        have h1 := card_le_card (filter_subset (fun T => osAnc m n T ∈ TΔf Q) (T0f p))
        rw [(hT0f p (hPQsub Q (hPbarsub Q hQD hp))).2.2.1] at h1
        exact_mod_cast h1)
    have efilt : (Pbar Q).filter (fun p => M / (256 * L ^ 4) ≤ ((Tp Q p).card : ℝ)) = Pc Q := by
      refine filter_congr fun p _ => ?_
      rw [div_le_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
    rw [efilt] at hmk
    have key : (M : ℝ) * (Pbar Q).card ≤ 256 * L ^ 4 * M * (Pc Q).card := by
      have e : 128 * L ^ 4 * H Q * MΔ = 128 * L ^ 4 * ((MΔ : ℝ) * H Q) := by ring
      have hL3 : (0 : ℝ) < 128 * L ^ 4 := by positivity
      have h3 : (M : ℝ) * (Pbar Q).card ≤ 128 * L ^ 4 * (M * (Pc Q).card +
          M / (256 * L ^ 4) * (Pbar Q).card) := by
        calc (M : ℝ) * (Pbar Q).card ≤ 128 * L ^ 4 * ((MΔ : ℝ) * H Q) := e ▸ hMP
          _ ≤ 128 * L ^ 4 * ∑ p ∈ Pbar Q, ((Tp Q p).card : ℝ) := by gcongr
          _ ≤ _ := by gcongr
      have e2 : 128 * (L : ℝ) ^ 4 * (M / (256 * L ^ 4) * (Pbar Q).card) = M * (Pbar Q).card / 2 := by
        field_simp; ring
      nlinarith
    have : ((Pbar Q).card : ℝ) ≤ 256 * L ^ 4 * (Pc Q).card := by
      have := le_of_mul_le_mul_left (a := (M : ℝ)) (by linarith) hMr
      nlinarith
    exact_mod_cast this
  refine ⟨Q3, TΔf, Pc, MΔ, N, k, (hQ3Q2.trans (hQ2Q1.trans hQ1D)), hD0Q3, hMΔpos, by positivity, ?_⟩
  intro Q hQ
  have hQ1m := hQ2Q1 (hQ3Q2 hQ)
  have hQD := hQ1D hQ1m
  refine ⟨(filter_subset _ _).trans (hPbarsub Q hQD), ?_, (hTΔfTD Q hQ).trans (hTDimg Q hQD),
    hTΔfcard Q hQ, ?_, (hQ3 Q hQ).2.2.2, ?_, ?_⟩
  · have h1 := hPbar Q hQD
    have h2 := hF Q hQ
    calc (PQ Q).card ≤ L * (Pbar Q).card := h1
      _ ≤ L * (256 * L ^ 4 * (Pc Q).card) := Nat.mul_le_mul_left _ h2
      _ = 256 * L ^ 5 * (Pc Q).card := by ring
  · -- `T_Δ(Q)` is a `(Δ, s, 16 L³ C₁)`-set
    have hne : (TΔf Q).Nonempty := by rw [← card_pos, hTΔfcard Q hQ]; exact hMΔpos
    have := (hTD Q hQD).of_subset (hTΔfTD Q hQ) hne (r := 16 * L ^ 2)
      (by rw [hTΔfcard Q hQ]; exact hTDle Q hQ)
    rw [← hLK] at this ⊢
    convert this using 1; ring
  · intro U hU
    have hUTD := hTΔfTD Q hQ hU
    obtain ⟨g1, g2⟩ := hTDgeom Q hQD U hUTD
    exact ⟨g1, g2, hT'fib Q hQ1m U (hTΔfsub Q hQ hU)⟩
  · intro p hp
    have := (mem_filter.mp hp).2
    rw [← hLK]; exact this

end

end Kolmogorov.PointToSet
