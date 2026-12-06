/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSTheorem52QuasiProduct

/-!
# Orponen–Shmerkin 2301.10199, Theorem 5.2: one step of the recursive construction

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Theorem 5.2 (text l. 2196–2276).

`os52_step` passes from the configuration `(P_j, T_j)` at level `N` (scale `Δ_j`) to
`(P_{j+1}, T_{j+1})` at level `m = N - h` (scale `Δ_{j+1} = Δ_j / Δ`):

* `P̄_j ⊆ P_j` with exact fibres `|P̄_j ∩ q| = A_j` over level `m` (property (b));
* the uniform form of [OS 2106, Prop 5.2] (`os_induction_scales_unif`) applied to `P̄_j`, at the
  levels `m ≤ N`, with uniformity of the coarse families at level `h` ((5.12)).

Instead of Lemma 5.15 (`P_j` is a `(Δ_j, t)`-set) we only carry the lower bound
`2^{tN} ≤ L |P_j|` (the `Δ_j`-cell case of the Frostman condition), together with the upper
regularity bounds of `P_0`. This is all that Corollary 5.16 uses: the lower bound
`|P̂_j ∩ q| ≳ A_j ≳ Δ^{-t}` for the blow-ups follows from `|P̄_j| = |D_{Δ_{j+1}}(P̄_j)| A_j` and
the upper bound `|D_{Δ_{j+1}}(P_0)| ≤ C₀ Δ_{j+1}^{-t}`; and the lower bound for `P_{j+1}` follows
from `A_j ≤ C₀ Δ^{-t}` and property (i).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem two_rpow_mul_natCast_add (t : ℝ) (a b : ℕ) :
    (2 : ℝ) ^ (t * ((a + b : ℕ) : ℝ)) = (2 : ℝ) ^ (t * (a : ℝ)) * (2 : ℝ) ^ (t * (b : ℝ)) := by
  rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring

private theorem os52_ancestor_fibre_bound {n N m h : ℕ} (hmN : m ≤ N) (hNn : N ≤ n)
    (hNm : N - m = h) {t C0 : ℝ} {P0 P : Finset (ℤ × ℤ)}
    (hup : ∀ l l', l ≤ l' → l' ≤ n → ∀ Q : ℤ × ℤ,
      ((((P0.filter fun p => osAnc l n p = Q).image (osAnc l' n)).card : ℕ) : ℝ) ≤
        C0 * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ)))
    (hPsub : P ⊆ P0.image (osAnc N n)) (V : ℤ × ℤ) :
    (((P.filter fun p => osAnc m N p = V).card : ℕ) : ℝ) ≤
      C0 * (2 : ℝ) ^ (t * (h : ℝ)) := by
  have hsub : (P.filter fun p => osAnc m N p = V) ⊆
      (P0.filter fun p => osAnc m n p = V).image (osAnc N n) := by
    intro p hp
    obtain ⟨hpP, hpV⟩ := mem_filter.mp hp
    obtain ⟨p0, hp0, rfl⟩ := mem_image.mp (hPsub hpP)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp0, by rw [← osAnc_comp hmN hNn]; exact hpV⟩)
  have h1 := hup m N hmN hNn V
  rw [hNm] at h1
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans h1

private theorem os52_ancestor_count_bound {n N m : ℕ} (hmN : m ≤ N) (hNn : N ≤ n)
    {t C0 : ℝ} {P0 P : Finset (ℤ × ℤ)} (hP0u : ∀ p ∈ P0, OSUnitCell n p)
    (hup : ∀ l l', l ≤ l' → l' ≤ n → ∀ Q : ℤ × ℤ,
      ((((P0.filter fun p => osAnc l n p = Q).image (osAnc l' n)).card : ℕ) : ℝ) ≤
        C0 * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ)))
    (hPsub : P ⊆ P0.image (osAnc N n)) :
    (((P.image (osAnc m N)).card : ℕ) : ℝ) ≤ C0 * (2 : ℝ) ^ (t * (m : ℝ)) := by
  have hsub : P.image (osAnc m N) ⊆
      (P0.filter fun p => osAnc 0 n p = (0, 0)).image (osAnc m n) := by
    intro x hx
    obtain ⟨p, hpP, rfl⟩ := mem_image.mp hx
    obtain ⟨p0, hp0, rfl⟩ := mem_image.mp (hPsub hpP)
    obtain ⟨h1, h2, h3, h4⟩ := hP0u p0 hp0
    exact mem_image.mpr ⟨p0, mem_filter.mpr ⟨hp0, (osAnc_zero_eq_zero_iff n p0).mpr
      ⟨⟨h1, h2⟩, h3, h4⟩⟩, (osAnc_comp hmN hNn p0).symm⟩
  have h1 := hup 0 m (Nat.zero_le _) (hmN.trans hNn) (0, 0)
  rw [Nat.sub_zero] at h1
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans h1

private theorem os52_coarse_lower_bound {X Y L C0 D A B : ℝ} {K : ℕ}
    (hL : 0 ≤ L) (hY : 0 < Y) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hlow : X * Y ≤ L * (2 * ((K : ℝ) + 1)) * (D * A))
    (hD : D ≤ 4 * ((K : ℝ) + 1) ^ 4 * B) (hAf : A ≤ C0 * Y) :
    X ≤ 8 * ((K : ℝ) + 1) ^ 5 * C0 * L * B := by
  have hK : 0 ≤ (K : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hLK : 0 ≤ L * (2 * ((K : ℝ) + 1)) :=
    mul_nonneg hL (mul_nonneg (by norm_num) hK)
  apply le_of_mul_le_mul_right _ hY
  calc X * Y ≤ L * (2 * ((K : ℝ) + 1)) * (D * A) := hlow
    _ ≤ L * (2 * ((K : ℝ) + 1)) * ((4 * ((K : ℝ) + 1) ^ 4 * B) * (C0 * Y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hD hAf hA
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK _)) hB)) hLK
    _ = _ := by ring

private theorem os52_fine_lower_bound {X Y L C0 D A B : ℝ} {K : ℕ}
    (hL : 0 ≤ L) (hC0 : 0 ≤ C0) (hX : 0 < X) (hA : 0 ≤ A)
    (hlow : X * Y ≤ L * (2 * ((K : ℝ) + 1)) * (D * A))
    (hD : D ≤ C0 * X) (hAf : A ≤ 256 * ((K : ℝ) + 1) ^ 6 * B) :
    Y ≤ 512 * ((K : ℝ) + 1) ^ 7 * C0 * L * B := by
  have hK : 0 ≤ (K : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hLK : 0 ≤ L * (2 * ((K : ℝ) + 1)) :=
    mul_nonneg hL (mul_nonneg (by norm_num) hK)
  apply le_of_mul_le_mul_left _ hX
  calc X * Y ≤ L * (2 * ((K : ℝ) + 1)) * (D * A) := hlow
    _ ≤ L * (2 * ((K : ℝ) + 1)) * ((C0 * X) * (256 * ((K : ℝ) + 1) ^ 6 * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hD hAf hA (mul_nonneg hC0 hX.le)) hLK
    _ = _ := by ring

/-- **One step** of the construction in the proof of Theorem 5.2. -/
theorem os52_step {n N m h K : ℕ} (hhm : h ≤ m) (hNm : N = m + h) (hNn : N ≤ n)
    {s t C0 C L : ℝ} (hs1 : s ≤ 1) (hC : 1 ≤ C) (hL : 0 ≤ L)
    {P0 : Finset (ℤ × ℤ)} (hP0u : ∀ p ∈ P0, OSUnitCell n p)
    (hup : ∀ l l', l ≤ l' → l' ≤ n → ∀ Q : ℤ × ℤ,
      ((((P0.filter fun p => osAnc l n p = Q).image (osAnc l' n)).card : ℕ) : ℝ) ≤
        C0 * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ)))
    {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)} {M : ℕ}
    (hPu : ∀ p ∈ P, OSUnitCell N p) (hPsub : P ⊆ P0.image (osAnc N n))
    (hPlow : (2 : ℝ) ^ (t * N) ≤ L * P.card)
    (hTf : ∀ p ∈ P, IsDyadicNonconcentrated N s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK N T ∧ osMeets N p T)
    (hM : 0 < M) (hPK : P.card ≤ 2 ^ K) (hTK : (P.biUnion Tf).card ≤ 2 ^ K) :
    ∃ Ph ⊆ P, ∃ Tp TΔf TQ : ℤ × ℤ → Finset (ℤ × ℤ), ∃ MΔ k : ℕ, ∃ MQ : ℤ × ℤ → ℕ,
      (∀ Q ∈ Ph.image (osAnc m N), OSUnitCell m Q) ∧
      Ph.image (osAnc m N) ⊆ P0.image (osAnc m n) ∧
      (2 : ℝ) ^ (t * m) ≤ 8 * ((K : ℝ) + 1) ^ 5 * C0 * L * (Ph.image (osAnc m N)).card ∧
      (∀ Q ∈ Ph.image (osAnc m N), IsDyadicNonconcentrated m s (64 * ((K : ℝ) + 1) ^ 4 * C) (TΔf Q) ∧
        (TΔf Q).card = MΔ ∧ ∀ U ∈ TΔf Q, OSSlopeOK m U ∧ osMeets m Q U) ∧
      0 < MΔ ∧ (Ph.image (osAnc m N)).card ≤ 2 ^ K ∧
      ((Ph.image (osAnc m N)).biUnion TΔf).card ≤ 2 ^ K ∧
      (∀ Q ∈ Ph.image (osAnc m N), ∀ V ∈ (TΔf Q).image (osAnc h m), osFib h m (TΔf Q) V = 2 ^ k) ∧
      (∀ Q ∈ Ph.image (osAnc m N), (2 : ℝ) ^ (t * h) ≤
        512 * ((K : ℝ) + 1) ^ 7 * C0 * L * (Ph.filter fun p => osAnc m N p = Q).card) ∧
      (∀ p ∈ Ph, Tp p ⊆ Tf p ∧ (M : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 5 * (Tp p).card) ∧
      (∀ p ∈ Ph, ∀ T ∈ Tp p, osAnc m N T ∈ TΔf (osAnc m N p)) ∧
      (∀ Q ∈ Ph.image (osAnc m N), 0 < MQ Q ∧ ∀ p ∈ Ph, osAnc m N p = Q → ∃ F ⊆ TQ Q,
          F.card = MQ Q ∧
          (∀ U ∈ F, OSSlopeOK h U ∧ osMeets h (osResc m N Q p) U ∧
            U.1 ∈ (Tp p).image (fun T => T.1 / 2 ^ m)) ∧
          ((Tp p).image (fun T => T.1 / 2 ^ m)).card ≤ 98 * MQ Q) ∧
      ∀ Q ∈ Ph.image (osAnc m N),
        (((Ph.image (osAnc m N)).biUnion TΔf).card : ℝ) * (TQ Q).card * M ≤
          186368 * ((K : ℝ) + 1) ^ 5 * (P.biUnion Tf).card * MΔ * MQ Q := by
  classical
  have hmN : m ≤ N := by omega
  have hNm' : N - m = h := by omega
  have hC0 : 0 ≤ C0 := by
    have := hup 0 0 le_rfl (Nat.zero_le _) (1, 1)
    have h0 : (0 : ℝ) ≤ ((((P0.filter fun p => osAnc 0 n p = (1, 1)).image (osAnc 0 n)).card : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at this
    exact h0.trans this
  have hth : (0 : ℝ) < (2 : ℝ) ^ (t * (h : ℝ)) := by positivity
  have htm : (0 : ℝ) < (2 : ℝ) ^ (t * (m : ℝ)) := by positivity
  have htN : (2 : ℝ) ^ (t * (N : ℝ)) = (2 : ℝ) ^ (t * (m : ℝ)) * (2 : ℝ) ^ (t * (h : ℝ)) := by
    rw [hNm]; exact two_rpow_mul_natCast_add t m h
  -- `P` is nonempty
  have hPne : P.Nonempty := by
    rw [← card_pos]; by_contra h0; push Not at h0
    have h1 : (P.card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
    rw [h1, mul_zero] at hPlow
    have : (0 : ℝ) < (2 : ℝ) ^ (t * (N : ℝ)) := by positivity
    exact (not_lt_of_ge hPlow) this
  -- upper bounds inherited from `P₀`
  have hfibP := os52_ancestor_fibre_bound hmN hNn hNm' hup hPsub
  have hancP := os52_ancestor_count_bound hmN hNn hP0u hup hPsub
  -- exact fibres (property (b))
  obtain ⟨Pb, hPbP, k₀, hPbcard, hPbfib⟩ := exists_exact_fibres m N P hPK
  have hPbne : Pb.Nonempty := by
    rw [← card_pos]; by_contra h0; push Not at h0
    rw [Nat.le_zero.mp h0, mul_zero] at hPbcard
    have := hPne.card_pos; omega
  have hPbeq : Pb.card = (Pb.image (osAnc m N)).card * 2 ^ k₀ :=
    card_eq_image_mul_of_constFibre fun V hV => hPbfib V hV
  have hA : ((2 ^ k₀ : ℕ) : ℝ) ≤ C0 * (2 : ℝ) ^ (t * (h : ℝ)) := by
    obtain ⟨p, hp⟩ := hPbne
    have e := hPbfib _ (mem_image_of_mem (osAnc m N) hp)
    unfold osFib at e
    rw [← e]
    exact le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ hPbP)) (hfibP _)
  have hancPb : (((Pb.image (osAnc m N)).card : ℕ) : ℝ) ≤ C0 * (2 : ℝ) ^ (t * (m : ℝ)) :=
    le_trans (by exact_mod_cast card_le_card (image_subset_image hPbP)) hancP
  have hPPb : (2 : ℝ) ^ (t * (N : ℝ)) ≤ L * (2 * ((K : ℝ) + 1)) * Pb.card := by
    have h1 : (P.card : ℝ) ≤ 2 * ((K : ℝ) + 1) * Pb.card := by exact_mod_cast hPbcard
    calc (2 : ℝ) ^ (t * (N : ℝ)) ≤ L * P.card := hPlow
      _ ≤ L * (2 * ((K : ℝ) + 1) * Pb.card) := mul_le_mul_of_nonneg_left h1 hL
      _ = _ := by ring
  have hPbR : (Pb.card : ℝ) = (Pb.image (osAnc m N)).card * ((2 ^ k₀ : ℕ) : ℝ) := by
    exact_mod_cast hPbeq
  have htrimlow : (2 : ℝ) ^ (t * (m : ℝ)) * (2 : ℝ) ^ (t * (h : ℝ)) ≤
      L * (2 * ((K : ℝ) + 1)) * ((Pb.image (osAnc m N)).card * ((2 ^ k₀ : ℕ) : ℝ)) := by
    rw [← htN, ← hPbR]
    exact hPPb
  -- the uniform form of [OS 2106, Prop 5.2]
  obtain ⟨Ph, hPhPb, Tp, TΔf, TQ, MΔ, k, MQ, -, hanc, hfib, hTp, hMΔ, hTΔ, hTpanc, hTQ, hprod⟩ :=
    os_induction_scales_unif hhm hmN hs1 hC hM Pb (P.biUnion Tf) hPbne (fun p hp => hPu p (hPbP hp)) Tf
      (fun p hp => ⟨subset_biUnion_of_mem Tf (hPbP hp), hTf p (hPbP hp)⟩)
      ((card_le_card hPbP).trans hPK) hTK
  have hPhP : Ph ⊆ P := hPhPb.trans hPbP
  refine ⟨Ph, hPhP, Tp, TΔf, TQ, MΔ, k, MQ, ?_, ?_, ?_, ?_, hMΔ, ?_, ?_, ?_, ?_, hTp, hTpanc, ?_, hprod⟩
  · intro Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
    exact OSUnitCell_ancestor hmN (hPu p (hPhP hp))
  · intro x hx
    obtain ⟨p, hpP, rfl⟩ := mem_image.mp hx
    obtain ⟨p0, hp0, rfl⟩ := mem_image.mp (hPsub (hPhP hpP))
    exact mem_image.mpr ⟨p0, hp0, (osAnc_comp hmN hNn p0).symm⟩
  · -- the lower bound for `P_{j+1}`
    have h1 : ((Pb.image (osAnc m N)).card : ℝ) ≤ 4 * ((K : ℝ) + 1) ^ 4 * (Ph.image (osAnc m N)).card := by
      exact_mod_cast hanc
    exact os52_coarse_lower_bound (K := K) hL hth (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) htrimlow h1 hA
  · intro Q hQ
    obtain ⟨h1, h2, h3, -, -⟩ := hTΔ Q hQ
    exact ⟨h2, h1, h3⟩
  · exact card_image_le.trans ((card_le_card hPhP).trans hPK)
  · refine le_trans (card_le_card (t := (P.biUnion Tf).image (osAnc m N)) ?_)
      (card_image_le.trans hTK)
    exact biUnion_subset.mpr fun Q hQ => (hTΔ Q hQ).2.2.2.1
  · intro Q hQ; exact (hTΔ Q hQ).2.2.2.2
  · -- the lower bound for the blow-ups (Corollary 5.16)
    intro Q hQ
    have hQb : Q ∈ Pb.image (osAnc m N) := image_subset_image hPhPb hQ
    have e := hPbfib Q hQb
    unfold osFib at e
    have h1 : ((2 ^ k₀ : ℕ) : ℝ) ≤ 256 * ((K : ℝ) + 1) ^ 6 * (Ph.filter fun p => osAnc m N p = Q).card := by
      have := hfib Q hQ
      rw [e] at this; exact_mod_cast this
    exact os52_fine_lower_bound (K := K) hL hC0 htm (Nat.cast_nonneg _) htrimlow hancPb h1
  · intro Q hQ
    obtain ⟨hMQ, -, hF⟩ := hTQ Q hQ
    refine ⟨hMQ, fun p hp hpQ => ?_⟩
    obtain ⟨F, hFsub, hFcard, -, hFU, hFc⟩ := hF p hp hpQ
    refine ⟨F, hFsub, hFcard, fun U hU => ?_, hFc⟩
    obtain ⟨h1, h2, h3⟩ := hFU U hU
    rw [hNm'] at h1 h2
    exact ⟨h1, h2, h3⟩

end

end Kolmogorov.PointToSet
