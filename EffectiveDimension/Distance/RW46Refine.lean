/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangProp46LargeCoarseScale
import EffectiveDimension.Distance.RWProp44

/-!
# Ren–Wang, Proposition 4.6: refining the configuration

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Proposition 4.6 (text l. 723–751).

With `Δ = 2^{-l}`, `l = ν · 4L0` (so `ν` is the spacing of Proposition 4.4 and `4ν` that of Lemma 4.8), and
`L = K + 1` where `|P|, |⋃ T(p)| ≤ 2^K`:

* `rw46_coarse`: Proposition 4.3 at `Δ` (`rw_prop_43`), `D_Δ(P)` a `(Δ, 2 - s, 4L⁴C)`-set from (14)
  (`nonconc_coarse_of_blocks_le`), Proposition 4.4 on the `Δ`-configuration with `4L0` steps (`rw_prop_44`), then
  `P2 = ⋃_{Q ∈ Q_Δ} P̄_Q`, `T2(p) = {T ∈ T(p) : T^Δ ∈ T_Δ(p^Δ)}` and `P3 = {p : |T2(p)| ≥ M/(2Λ)}`, with
  `Λ = rw46Λ K L0 = 128 L⁶ (128 L⁷)^{4L0-1}`: `|P| ≤ 2Λ|P3|`, and for `T ∈ T2(p)` the bound
  `|c(T^w) ∩ D_w(Q_Δ)| ≤ Γ^{4L0} C0² 2^ν |D_w(Q_Δ)| w` at `w = 2^{-νk}`, `C0 = 8L⁴C`, `c = 2^a`;
* `rw411_cells`: Lemma 4.11 in each `Δ`-square, glued (the paper's (17));
* `rw46_refine`: both, `|P| ≤ 4Λ|P4|`, `M ≤ 4Λ|T4(p)|`, multiplicity `≤ rw46B n K L0 C` in each `Δ`-square.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- The mass loss `Λ = 128 L⁶ (128 L⁷)^{4L0-1}` of steps 1–4. -/
def rw46Λ (K L0 : ℕ) : ℝ := 128 * ((K : ℝ) + 1) ^ 6 * (128 * ((K : ℝ) + 1) ^ 7) ^ (4 * L0 - 1)

/-- The multiplicity bound (17): Lemma 4.11 with `m₀ = M/(2Λ)` and constant `2ΛC`. -/
def rw46B (n K L0 : ℕ) (C : ℝ) : ℝ :=
  16 * (2 * rw46Λ K L0) ^ 2 * (1 + 10800 * n * (2 * rw46Λ K L0 * C) ^ 2)

theorem rw46Λ_ge (K L0 : ℕ) : 1 ≤ rw46Λ K L0 := by
  unfold rw46Λ
  have hL : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h6 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 6 := one_le_pow₀ hL
  have h7 : (1 : ℝ) ≤ 128 * ((K : ℝ) + 1) ^ 7 := by nlinarith [one_le_pow₀ (n := 7) hL]
  have hp : (1 : ℝ) ≤ (128 * ((K : ℝ) + 1) ^ 7) ^ (4 * L0 - 1) := one_le_pow₀ h7
  nlinarith

/-- **Lemma 4.11 in each `Δ`-square, glued** (the paper's (17)). -/
theorem rw411_cells {n l : ℕ} {P3 : Finset (ℤ × ℤ)} {T3 : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P3, OSUnitCell n p) (hT : ∀ p ∈ P3, ∀ T ∈ T3 p, OSSlopeOK n T ∧ osMeets n p T)
    {s K m₀ M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hK : 1 ≤ K)
    (hKT : ∀ Q, IsDyadicKatzTao n s K (P3.filter fun p => osAnc l n p = Q))
    (hTnc : ∀ p ∈ P3, IsDyadicNonconcentrated n s K (T3 p)) (hm0 : 0 < m₀)
    (hm : ∀ p ∈ P3, m₀ ≤ ((T3 p).card : ℝ)) (hM : ∀ p ∈ P3, ((T3 p).card : ℝ) ≤ M) :
    ∃ P4 ⊆ P3, ∃ T4 : ℤ × ℤ → Finset (ℤ × ℤ), (∀ p, T4 p ⊆ T3 p) ∧ (P3.card : ℝ) ≤ 2 * P4.card ∧
      (∀ p ∈ P4, ((T3 p).card : ℝ) ≤ 2 * (T4 p).card) ∧
      ∀ T Q, ((P4.filter (fun p => osAnc l n p = Q ∧ T ∈ T4 p)).card : ℝ) ≤
        16 * (M / m₀) ^ 2 * (1 + 10800 * n * K ^ 2) := by
  classical
  have key : ∀ Q, ∃ P' ⊆ P3.filter (fun p => osAnc l n p = Q), ∃ T' : ℤ × ℤ → Finset (ℤ × ℤ),
      (∀ p, T' p ⊆ T3 p) ∧ ((P3.filter (fun p => osAnc l n p = Q)).card : ℝ) ≤ 2 * P'.card ∧
      (∀ p ∈ P', ((T3 p).card : ℝ) ≤ 2 * (T' p).card) ∧
      ∀ T, ((P'.filter (fun p => T ∈ T' p)).card : ℝ) ≤ 16 * (M / m₀) ^ 2 * (1 + 10800 * n * K ^ 2) :=
    fun Q => rw_lemma_411 (fun p hp => hP p (mem_filter.mp hp).1) (fun p hp => hT p (mem_filter.mp hp).1)
      hs hs1 hK (hKT Q) (fun p hp => hTnc p (mem_filter.mp hp).1) hm0
      (fun p hp => hm p (mem_filter.mp hp).1) (fun p hp => hM p (mem_filter.mp hp).1)
  choose Pc hPc Tc hTc hcard hbig hmult using key
  set D := P3.image (osAnc l n) with hD
  have hanc : ∀ Q, ∀ p ∈ Pc Q, osAnc l n p = Q := fun Q p hp => (mem_filter.mp (hPc Q hp)).2
  have hdisj : (D : Set (ℤ × ℤ)).PairwiseDisjoint Pc := by
    intro Q _ Q' _ hne
    refine disjoint_left.mpr fun p hp hp' => hne ?_
    rw [← hanc Q p hp, ← hanc Q' p hp']
  refine ⟨D.biUnion Pc, ?_, fun p => Tc (osAnc l n p) p, fun p => hTc _ p, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨Q, -, hpQ⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp (hPc Q hpQ)).1
  · rw [card_biUnion hdisj]
    have e : P3.card = ∑ Q ∈ D, (P3.filter (fun p => osAnc l n p = Q)).card :=
      card_eq_sum_card_image _ _
    rw [e]; push_cast
    rw [mul_sum]
    exact sum_le_sum fun Q _ => hcard Q
  · intro p hp
    obtain ⟨Q, -, hpQ⟩ := mem_biUnion.mp hp
    show ((T3 p).card : ℝ) ≤ 2 * (Tc (osAnc l n p) p).card
    rw [hanc Q p hpQ]
    exact hbig Q p hpQ
  · intro T Q
    have hsub : (D.biUnion Pc).filter (fun p => osAnc l n p = Q ∧ T ∈ Tc (osAnc l n p) p) ⊆
        (Pc Q).filter (fun p => T ∈ Tc Q p) := by
      intro p hp
      obtain ⟨hp1, hpQ, hT⟩ := mem_filter.mp hp
      obtain ⟨Q', -, hpQ'⟩ := mem_biUnion.mp hp1
      have hQ' : Q' = Q := (hanc Q' p hpQ').symm.trans hpQ
      subst hQ'
      rw [hpQ] at hT
      exact mem_filter.mpr ⟨hpQ', hT⟩
    refine le_trans ?_ (hmult Q T)
    exact_mod_cast card_le_card hsub

/-- **Steps 1–4: Propositions 4.3 and 4.4 at `Δ = 2^{-ν·4L0}`.** -/
theorem rw46_coarse {n ν L0 a K : ℕ} (hln : ν * (4 * L0) ≤ n) (hL0 : 1 ≤ L0) (haν : a ≤ ν)
    (ha5 : 5 ≤ 2 ^ a) (h14 : 14 * (ν * (4 * L0)) ≤ (2 ^ a - 5) ^ 2) {s C : ℝ} (hs1 : s ≤ 1)
    (hC : 1 ≤ C) {M : ℕ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell n p)
    (hne : P.Nonempty)
    (hTf : ∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    (hsp : RWSemiWellSpaced n (ν * (4 * L0)) s C P) (hPK : P.card ≤ 2 ^ K)
    (hTK : (P.biUnion Tf).card ≤ 2 ^ K) :
    ∃ PΔ P3 : Finset (ℤ × ℤ), ∃ T3 : ℤ × ℤ → Finset (ℤ × ℤ), P3 ⊆ P ∧
      PΔ ⊆ P.image (osAnc (ν * (4 * L0)) n) ∧ (∀ p ∈ P3, T3 p ⊆ Tf p) ∧
      (∀ p ∈ P3, osAnc (ν * (4 * L0)) n p ∈ PΔ) ∧ (P.card : ℝ) ≤ 2 * rw46Λ K L0 * P3.card ∧
      (∀ p ∈ P3, (M : ℝ) ≤ 2 * rw46Λ K L0 * (T3 p).card) ∧
      ∀ k, 1 ≤ k → k ≤ 4 * L0 → ∀ p ∈ P3, ∀ T ∈ T3 p,
        (((PΔ.image (osAnc (ν * k) (ν * (4 * L0)))).filter
            (fun q => osNear (ν * k) (2 ^ a) q (osAnc (ν * k) n T))).card : ℝ) ≤
          rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * C) ^ 2 * 2 ^ ν *
            (PΔ.image (osAnc (ν * k) (ν * (4 * L0)))).card / 2 ^ (ν * k) := by
  classical
  set l := ν * (4 * L0) with hl
  set L : ℝ := (K : ℝ) + 1 with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  set C0 : ℝ := 8 * L ^ 4 * C with hC0
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hL4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  obtain ⟨p₀, hp₀⟩ := hne
  have hMpos : 0 < M := by rw [← (hTf p₀ hp₀).2.1]; exact (hTf p₀ hp₀).1.1.card_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  -- Proposition 4.3 at `Δ`
  obtain ⟨Q1, Pb, TΔf, MΔ, H, k, hQ1sub, hQ1ne, hMΔ, hH, hmass, hQd⟩ :=
    rw_prop_43 (m := l) (K := K) hln P (P.biUnion Tf) ⟨p₀, hp₀⟩ Tf
      (fun p hp => ⟨subset_biUnion_of_mem Tf hp, (hTf p hp).1, (hTf p hp).2.1, (hTf p hp).2.2⟩) hPK hTK
  -- `Q1` is a `(Δ, 2 - s)`-set
  have hQ1nc : IsDyadicNonconcentrated l (2 - s) C0 Q1 := by
    have h := nonconc_coarse_of_blocks_le (n' := l) (N := n) hln (t := 2 - s) (by linarith)
      (by linarith : (0 : ℝ) ≤ C) hsp.1 hQ1ne (A := 2 * L ^ 4) (by positivity) hmass
      (fun Q hQ => ⟨(hQd Q hQ).1, (hQd Q hQ).2.1, (hQd Q hQ).2.2.1⟩)
    exact h.mono_const (by rw [hC0]; nlinarith)
  have hQ1unit : ∀ Q ∈ Q1, OSUnitCell l Q := by
    intro Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hQ1sub hQ)
    exact OSUnitCell_ancestor hln (hP p hp)
  have hQ1K : Q1.card ≤ 2 ^ K := (card_le_card hQ1sub).trans (card_image_le.trans hPK)
  have hTΔK : (Q1.biUnion TΔf).card ≤ 2 ^ K := by
    have : Q1.biUnion TΔf ⊆ (P.biUnion Tf).image (osAnc l n) := by
      intro U hU
      obtain ⟨Q, hQ, hUQ⟩ := mem_biUnion.mp hU
      exact (hQd Q hQ).2.2.2.1 hUQ
    exact (card_le_card this).trans (card_image_le.trans hTK)
  -- Proposition 4.4 on the `Δ`-configuration
  obtain ⟨PΔ, hPΔsub, TfΔ, hTfΔsub, hmassΔ, hnear⟩ :=
    rw_prop_44 (m := ν) (a := a) (K := K) haν ha5 (s := s) (t := 2 - s) hs1 (by linarith) (4 * L0)
      (by omega) h14 C0 MΔ Q1 (Q1.biUnion TΔf) TΔf hQ1unit hQ1nc
      (fun Q hQ => ⟨subset_biUnion_of_mem _ hQ,
        (hQd Q hQ).2.2.2.2.2.1.mono_const (by rw [hC0]; nlinarith), (hQd Q hQ).2.2.2.2.1,
        fun U hU => ⟨((hQd Q hQ).2.2.2.2.2.2.1 U hU).1, ((hQd Q hQ).2.2.2.2.2.2.1 U hU).2.1⟩⟩)
      hQ1K hTΔK
  -- `P2`, `T2`
  have hanc : ∀ Q ∈ Q1, ∀ p ∈ Pb Q, osAnc l n p = Q := fun Q hQ p hp =>
    (mem_filter.mp ((hQd Q hQ).1 hp)).2
  set P2 := PΔ.biUnion Pb with hP2
  set T2 : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => (Tf p).filter (fun T => osAnc l n T ∈ TfΔ (osAnc l n p))
    with hT2
  have hP2P : P2 ⊆ P := by
    intro p hp
    obtain ⟨Q, hQ, hpQ⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp ((hQd Q (hPΔsub hQ)).1 hpQ)).1
  have hdisj : (PΔ : Set (ℤ × ℤ)).PairwiseDisjoint Pb := by
    intro Q hQ Q' hQ' hne
    refine disjoint_left.mpr fun p hp hp' => hne ?_
    rw [← hanc Q (hPΔsub hQ) p hp, ← hanc Q' (hPΔsub hQ') p hp']
  have hcov := rw_prop_43_cover (m := l) (n := n) Tf Pb TΔf (Q1 := Q1)
    (fun Q hQ U hU => ((hQd Q hQ).2.2.2.2.2.2.1 U hU).2.2) PΔ hPΔsub TfΔ hTfΔsub
  have hsumP2 : ((H * ∑ Q ∈ PΔ, (TfΔ Q).card : ℕ) : ℝ) ≤ ∑ p ∈ P2, ((T2 p).card : ℝ) := by
    have e : ∑ Q ∈ PΔ, ∑ p ∈ Pb Q, ((Tf p).filter (fun T => osAnc l n T ∈ TfΔ Q)).card =
        ∑ p ∈ P2, (T2 p).card := by
      rw [sum_biUnion hdisj]
      refine sum_congr rfl fun Q hQ => sum_congr rfl fun p hp => ?_
      simp only [hT2, hanc Q (hPΔsub hQ) p hp]
    rw [e] at hcov
    exact_mod_cast hcov
  -- the mass bound `|P| M ≤ Λ Σ_{P2} |T2|`
  obtain ⟨Q₀, hQ₀⟩ := hQ1ne
  have hk1 := (hQd Q₀ hQ₀).2.1
  have hHM := (hQd Q₀ hQ₀).2.2.2.2.2.2.2.1
  have hsumPb : ∑ Q ∈ Q1, ((Pb Q).card : ℝ) ≤ 2 * 2 ^ k * Q1.card := by
    have : ∑ Q ∈ Q1, (Pb Q).card ≤ ∑ _Q ∈ Q1, 2 * 2 ^ k := sum_le_sum fun Q hQ => (hQd Q hQ).2.2.1.le
    rw [sum_const, smul_eq_mul] at this
    have h' : ((∑ Q ∈ Q1, (Pb Q).card : ℕ) : ℝ) ≤ ((Q1.card * (2 * 2 ^ k) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'; linarith
  have hk1r : (2 : ℝ) ^ k ≤ (Pb Q₀).card := by exact_mod_cast hk1
  have hPM : (P.card : ℝ) * M ≤ 128 * L ^ 6 * (H * MΔ * Q1.card) := by
    have h1 : (P.card : ℝ) ≤ 2 * L ^ 4 * (2 * 2 ^ k * Q1.card) :=
      hmass.trans (mul_le_mul_of_nonneg_left hsumPb (by positivity))
    have h2 : (M : ℝ) * 2 ^ k ≤ 32 * L ^ 2 * H * MΔ :=
      (mul_le_mul_of_nonneg_left hk1r hMr.le).trans hHM
    have hQc : (0 : ℝ) ≤ Q1.card := Nat.cast_nonneg _
    calc (P.card : ℝ) * M ≤ 2 * L ^ 4 * (2 * 2 ^ k * Q1.card) * M := by gcongr
      _ = 4 * L ^ 4 * Q1.card * (M * 2 ^ k) := by ring
      _ ≤ 4 * L ^ 4 * Q1.card * (32 * L ^ 2 * H * MΔ) := by gcongr
      _ = 128 * L ^ 6 * (H * MΔ * Q1.card) := by ring
  set Λ := rw46Λ K L0 with hΛ
  have hΛ1 : 1 ≤ Λ := rw46Λ_ge K L0
  have hΛe : Λ = 128 * L ^ 6 * (128 * L ^ 7) ^ (4 * L0 - 1) := rfl
  have hmass2 : (P.card : ℝ) * M ≤ Λ * ∑ p ∈ P2, ((T2 p).card : ℝ) := by
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    have h3 : (H : ℝ) * MΔ * Q1.card ≤ H * ((128 * L ^ 7) ^ (4 * L0 - 1) *
        ∑ Q ∈ PΔ, ((TfΔ Q).card : ℝ)) := by
      rw [mul_assoc, mul_comm (MΔ : ℝ)]
      exact mul_le_mul_of_nonneg_left hmassΔ hH0
    have h4 : (H : ℝ) * ∑ Q ∈ PΔ, ((TfΔ Q).card : ℝ) ≤ ∑ p ∈ P2, ((T2 p).card : ℝ) := by
      push_cast at hsumP2; exact hsumP2
    have h6 : (0 : ℝ) ≤ 128 * L ^ 6 := by positivity
    have h7 : (0 : ℝ) ≤ (128 * L ^ 7) ^ (4 * L0 - 1) := by positivity
    calc (P.card : ℝ) * M ≤ 128 * L ^ 6 * (H * MΔ * Q1.card) := hPM
      _ ≤ 128 * L ^ 6 * (H * ((128 * L ^ 7) ^ (4 * L0 - 1) * ∑ Q ∈ PΔ, ((TfΔ Q).card : ℝ))) := by
          gcongr
      _ = Λ * (H * ∑ Q ∈ PΔ, ((TfΔ Q).card : ℝ)) := by rw [hΛe]; ring
      _ ≤ Λ * ∑ p ∈ P2, ((T2 p).card : ℝ) := by gcongr
  -- `P3`
  set P3 := P2.filter (fun p => (M : ℝ) ≤ 2 * Λ * (T2 p).card) with hP3
  have hT2M : ∀ p ∈ P2, ((T2 p).card : ℝ) ≤ M := by
    intro p hp
    rw [← (hTf p (hP2P hp)).2.1]
    exact_mod_cast card_le_card (filter_subset _ _)
  have hsplit := sum_filter_add_sum_filter_not P2 (fun p => (M : ℝ) ≤ 2 * Λ * (T2 p).card)
    (fun p => ((T2 p).card : ℝ))
  have hbad : ∑ p ∈ P2.filter (fun p => ¬ (M : ℝ) ≤ 2 * Λ * (T2 p).card), ((T2 p).card : ℝ) ≤
      P.card * (M / (2 * Λ)) := by
    have hΛ0 : 0 < 2 * Λ := by linarith
    calc ∑ p ∈ P2.filter (fun p => ¬ (M : ℝ) ≤ 2 * Λ * (T2 p).card), ((T2 p).card : ℝ)
        ≤ ∑ _p ∈ P2.filter (fun p => ¬ (M : ℝ) ≤ 2 * Λ * (T2 p).card), M / (2 * Λ) := by
          refine sum_le_sum fun p hp => ?_
          have := (mem_filter.mp hp).2
          push Not at this
          rw [le_div_iff₀ hΛ0]; linarith
      _ = (P2.filter _).card * (M / (2 * Λ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ P.card * (M / (2 * Λ)) := by
          have : ((P2.filter (fun p => ¬ (M : ℝ) ≤ 2 * Λ * (T2 p).card)).card : ℝ) ≤ P.card := by
            exact_mod_cast card_le_card ((filter_subset _ _).trans hP2P)
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hgood : ∑ p ∈ P3, ((T2 p).card : ℝ) ≤ P3.card * M := by
    calc ∑ p ∈ P3, ((T2 p).card : ℝ) ≤ ∑ _p ∈ P3, (M : ℝ) :=
          sum_le_sum fun p hp => hT2M p (mem_filter.mp hp).1
      _ = P3.card * M := by rw [sum_const, nsmul_eq_mul]
  have hP3card : (P.card : ℝ) ≤ 2 * Λ * P3.card := by
    have hΛ0 : 0 < Λ := by linarith
    have h1 : (P.card : ℝ) * M ≤ Λ * (P3.card * M + P.card * (M / (2 * Λ))) := by
      calc (P.card : ℝ) * M ≤ Λ * ∑ p ∈ P2, ((T2 p).card : ℝ) := hmass2
        _ = Λ * (∑ p ∈ P3, ((T2 p).card : ℝ) +
            ∑ p ∈ P2.filter (fun p => ¬ (M : ℝ) ≤ 2 * Λ * (T2 p).card), ((T2 p).card : ℝ)) := by
          rw [hsplit]
        _ ≤ Λ * (P3.card * M + P.card * (M / (2 * Λ))) := by gcongr
    have e : Λ * (P3.card * M + P.card * (M / (2 * Λ))) = Λ * P3.card * M + P.card * M / 2 := by
      field_simp
    rw [e] at h1
    have h2 : (P.card : ℝ) * M ≤ 2 * Λ * P3.card * M := by linarith
    exact le_of_mul_le_mul_right (by linarith) hMr
  refine ⟨PΔ, P3, T2, (filter_subset _ _).trans hP2P, hPΔsub.trans hQ1sub, fun p _ => filter_subset _ _, ?_,
    hP3card,
    fun p hp => (mem_filter.mp hp).2, ?_⟩
  · intro p hp
    obtain ⟨Q, hQ, hpQ⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    rw [hanc Q (hPΔsub hQ) p hpQ]; exact hQ
  · intro k' hk1' hk' p hp T hT
    obtain ⟨Q, hQ, hpQ⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    have hpa := hanc Q (hPΔsub hQ) p hpQ
    have hTU : osAnc l n T ∈ TfΔ Q := by
      have := (mem_filter.mp hT).2
      rw [hpa] at this; exact this
    have h := hnear k' hk1' hk' Q hQ (osAnc l n T) hTU
    have hc : osAnc (ν * k') l (osAnc l n T) = osAnc (ν * k') n T :=
      osAnc_comp (Nat.mul_le_mul_left ν hk') hln T
    rw [hc] at h
    exact h


/-- **Steps 1–5 of the main case.** -/
theorem rw46_refine {n ν L0 a K : ℕ} (hln : ν * (4 * L0) ≤ n) (hL0 : 1 ≤ L0) (haν : a ≤ ν)
    (ha5 : 5 ≤ 2 ^ a) (h14 : 14 * (ν * (4 * L0)) ≤ (2 ^ a - 5) ^ 2) {s C : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hC : 1 ≤ C) {M : ℕ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell n p)
    (hne : P.Nonempty)
    (hTf : ∀ p ∈ P, IsDyadicNonconcentrated n s C (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    (hsp : RWSemiWellSpaced n (ν * (4 * L0)) s C P) (hPK : P.card ≤ 2 ^ K)
    (hTK : (P.biUnion Tf).card ≤ 2 ^ K) :
    ∃ PΔ P4 : Finset (ℤ × ℤ), ∃ T4 : ℤ × ℤ → Finset (ℤ × ℤ), P4 ⊆ P ∧
      PΔ ⊆ P.image (osAnc (ν * (4 * L0)) n) ∧ (∀ p ∈ P4, T4 p ⊆ Tf p) ∧
      (∀ p ∈ P4, osAnc (ν * (4 * L0)) n p ∈ PΔ) ∧ (P.card : ℝ) ≤ 4 * rw46Λ K L0 * P4.card ∧
      (∀ p ∈ P4, (M : ℝ) ≤ 4 * rw46Λ K L0 * (T4 p).card) ∧
      (∀ T Q, ((P4.filter (fun p => osAnc (ν * (4 * L0)) n p = Q ∧ T ∈ T4 p)).card : ℝ) ≤
        rw46B n K L0 C) ∧
      ∀ k, 1 ≤ k → k ≤ 4 * L0 → ∀ p ∈ P4, ∀ T ∈ T4 p,
        (((PΔ.image (osAnc (ν * k) (ν * (4 * L0)))).filter
            (fun q => osNear (ν * k) (2 ^ a) q (osAnc (ν * k) n T))).card : ℝ) ≤
          rw44Γ a K ^ (4 * L0) * (8 * ((K : ℝ) + 1) ^ 4 * C) ^ 2 * 2 ^ ν *
            (PΔ.image (osAnc (ν * k) (ν * (4 * L0)))).card / 2 ^ (ν * k) := by
  classical
  obtain ⟨PΔ, P3, T3, hP3P, hPΔP, hT3, hP3Δ, hP3card, hT3big, hnear⟩ :=
    rw46_coarse hln hL0 haν ha5 h14 hs1 hC hP hne hTf hsp hPK hTK
  set Λ := rw46Λ K L0 with hΛ
  have hΛ1 : 1 ≤ Λ := rw46Λ_ge K L0
  obtain ⟨p₀, hp₀⟩ := hne
  have hMpos : 0 < M := by rw [← (hTf p₀ hp₀).2.1]; exact (hTf p₀ hp₀).1.1.card_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hKT : ∀ Q, IsDyadicKatzTao n s (2 * Λ * C) (P3.filter fun p => osAnc (ν * (4 * L0)) n p = Q) := by
    intro Q m hm R
    have h := hsp.katzTao_cell hln hs Q m hm R
    have hsub : dyadicDescendants m n (P3.filter fun p => osAnc (ν * (4 * L0)) n p = Q) R ⊆
        dyadicDescendants m n (P.filter fun p => osAnc (ν * (4 * L0)) n p = Q) R :=
      filter_subset_filter _ (filter_subset_filter _ hP3P)
    have h1 : ((dyadicDescendants m n (P3.filter fun p => osAnc (ν * (4 * L0)) n p = Q) R).card : ℝ) ≤
        (dyadicDescendants m n (P.filter fun p => osAnc (ν * (4 * L0)) n p = Q) R).card := by
      exact_mod_cast card_le_card hsub
    refine h1.trans (h.trans ?_)
    have := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le s
    have := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
    gcongr; nlinarith
  have hT3ne : ∀ p ∈ P3, (T3 p).Nonempty := by
    intro p hp
    rw [← card_pos]
    have h := hT3big p hp
    by_contra h0; push Not at h0
    have : ((T3 p).card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
    rw [this, mul_zero] at h; linarith
  have hTnc : ∀ p ∈ P3, IsDyadicNonconcentrated n s (2 * Λ * C) (T3 p) := by
    intro p hp
    have h := (hTf p (hP3P hp)).1.of_subset (hT3 p hp) (hT3ne p hp)
      (by rw [(hTf p (hP3P hp)).2.1]; exact hT3big p hp)
    exact h
  have hΛ0 : (0 : ℝ) < 2 * Λ := by linarith
  obtain ⟨P4, hP43, T4, hT4, hP34, hT34, hmult⟩ :=
    rw411_cells (l := ν * (4 * L0)) (fun p hp => hP p (hP3P hp))
      (fun p hp T hT => (hTf p (hP3P hp)).2.2 T (hT3 p hp hT)) hs hs1 (K := 2 * Λ * C) (by nlinarith)
      hKT hTnc (m₀ := M / (2 * Λ)) (M := M) (by positivity)
      (fun p hp => by rw [div_le_iff₀ hΛ0]; linarith [hT3big p hp])
      (fun p hp => by
        rw [← (hTf p (hP3P hp)).2.1]; exact_mod_cast card_le_card (hT3 p hp))
  have hB : 16 * ((M : ℝ) / (M / (2 * Λ))) ^ 2 * (1 + 10800 * n * (2 * Λ * C) ^ 2) = rw46B n K L0 C := by
    unfold rw46B; rw [← hΛ]; field_simp
  refine ⟨PΔ, P4, T4, hP43.trans hP3P, hPΔP, fun p _ => (hT4 p).trans (hT3 p (hP43 ‹_›)), fun p hp =>
    hP3Δ p (hP43 hp), by nlinarith, fun p hp => by nlinarith [hT3big p (hP43 hp), hT34 p hp],
    fun T Q => hB ▸ hmult T Q, fun k hk1 hk p hp T hT => hnear k hk1 hk p (hP43 hp) T (hT4 p hT)⟩

end

end Kolmogorov.PointToSet
