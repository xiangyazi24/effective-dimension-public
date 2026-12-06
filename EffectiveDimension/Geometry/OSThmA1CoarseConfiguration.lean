/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1Heavy
import EffectiveDimension.Geometry.OSInductionFine

/-!
# Orponen–Shmerkin, Theorem A.1: considerations at scale `Δ = δ^{1/2}` (§A.3)

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A, §A.2–A.3 (text l. 2280–2423).

Levels: `δ = 2^{-2m}` (level `n = 2m`), `Δ = 2^{-m}` (level `m`), with `m ≥ 1`.
The losses in the estimates proved here are written explicitly using
`Λ ≥ 2^{20} (n + 5)` (in the application `Λ = δ^{-ε}`).

`os_A1_coarseConfiguration` is a coarse-scale preparation for Theorem A.1, not a
formalization of every intermediate normalization or selection in §A.3.
Assume `0 < s < 1`, `s < t`, the unit-cell, slope, incidence and
nonconcentration hypotheses of the theorem, the coarse point count
`|D_Δ(P)| ≤ Λ Δ^{-t}`, and the counter-assumption bounds (A.5)
`|T| ≤ Λ δ^{-2s}`, `|T|_Δ ≤ Λ δ^{-s}`, where `T = ⋃_{p ∈ P} T(p)`.
The conclusion supplies:

* a positive common size `M` with `M/2 ≤ |T(p)| ≤ M` on the selected points;
* a `(Δ, t, Λ⁷)`-set `Qs` of selected coarse squares and, for each `Q ∈ Qs`,
  a nonempty `P_Q ⊆ P ∩ Q` whose rescaling `S_Q(P_Q)` is a
  `(Δ, t, Λ⁴)`-set (the relative heavy-square and rescaling steps
  corresponding to (A.8) and (A.13));
* `(Δ, s, Λ³)`-families `T_Δ(Q)` of coarse tubes meeting `Q`, with
  `M̄/2 ≤ |T_Δ(Q)| ≤ M̄` ((H1), (A.10)) and
  `Λ⁻³ Δ^{-s} ≤ M̄ ≤ Λ¹¹ Δ^{-s}` ((A.11)–(A.12)), satisfying (H2) as
  `M |P_Q| ≤ Λ² M̄ Σ_{p ∈ P_Q} |T(p) ∩ U|` for each `U ∈ T_Δ(Q)`,
  where `|T(p) ∩ U|` counts fine tubes with coarse ancestor `U`;
* subfamilies `F(Q) ⊆ T_Δ(Q)` with `2 |F(Q)| ≥ |T_Δ(Q)|`, whose
  members belong to the coarse ancestor set of `T` and each have at most
  `Λ¹⁵ Δ^{-2s}` fine tubes of `T` with that ancestor (the upper-bound
  part of (A.15)/(G2)).

For (A.8), the proof uses relative heavy-square selection after the first
cardinality pigeonhole. If `P₀ ⊆ P` is the selected point family and
`Q₀ = D_Δ(P₀)`, the initial heavy squares satisfy
`|P₀| ≤ 2 |Q₀| |P₀ ∩ Q|`. Together with the relative size retained by
the per-square selection, this gives an internal mass comparison used
to prove the rescaled nonconcentration. Neither the absolute normalization
(A.4) of the paper nor a separate two-sided estimate for `|P_Q|` is
required as an input or exported as a conclusion here.

For (A.15)/(G2), Chebyshev's inequality and Lemma A.5
(`exists_good_squares`) remove coarse tubes having too many fine
descendants, retaining at least half the coarse tubes at each selected
square. This proves the individual upper-bound part of (A.15)/(G2)
sufficient for the downstream incidence argument. It does not reproduce
the paper's full common multiplicity band: no single `N` with
`|T ∩ U|` comparable to `N` for all retained coarse tubes is asserted
or constructed by this selection. The subsequent fine-scale and final
incidence arguments of Theorem A.1 are separate.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Squaring the scale in Orponen–Shmerkin, Theorem A.1, §A.3 multiplies the real
exponent by two when passing from the level m to the level 2m. -/
theorem side_two_mul_rpow (m : ℕ) (x : ℝ) :
    FrostmanDyadic.side (2 * m) ^ x = FrostmanDyadic.side m ^ (2 * x) := by
  have h : FrostmanDyadic.side (2 * m) = FrostmanDyadic.side m ^ (2 : ℕ) := by
    unfold FrostmanDyadic.side; rw [← pow_mul, mul_comm]
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (FrostmanDyadic.side_pos m).le]
  norm_num

/-- Positive scale powers cancel with their negative powers, as in the
scale estimates of Orponen–Shmerkin, Theorem A.1, §A.3. -/
theorem rpow_neg_mul_self {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) : Δ ^ x * Δ ^ (-x) = 1 := by
  rw [← Real.rpow_add hΔ]; simp


-- The unweighted case of the existing weighted pigeonhole lemma, with
-- the two-sided bounds on every positive cardinality in the selected class.
private theorem exists_positive_cardinality_band {ι : Type*} (A : Finset ι)
    (c : ι → ℕ) (K : ℕ) (hA : A.Nonempty)
    (hc : ∀ a ∈ A, 0 < c a) (hK : ∀ a ∈ A, c a ≤ 2 ^ K) :
    ∃ (M : ℝ) (A' : Finset ι), 0 < M ∧ A' ⊆ A ∧ A'.Nonempty ∧
      (A.card : ℝ) ≤ ((K : ℝ) + 1) * A'.card ∧
      ∀ a ∈ A', M ≤ 2 * (c a : ℝ) ∧ (c a : ℝ) ≤ M := by
  classical
  obtain ⟨j, -, hj⟩ := exists_large_weighted_class A (fun _ => 1)
    (fun a => Nat.log 2 (c a)) K
    (fun a ha => log_two_le_of_le_two_pow (hK a ha))
  let A' := A.filter fun a => Nat.log 2 (c a) = j
  simp only [sum_const, smul_eq_mul, mul_one] at hj
  change A.card ≤ (K + 1) * A'.card at hj
  have hA'ne : A'.Nonempty := by
    rw [← card_pos]
    by_contra h
    push Not at h
    have hpos := hA.card_pos
    rw [Nat.le_zero.mp h, mul_zero] at hj
    omega
  let M : ℝ := 2 ^ (j + 1)
  refine ⟨M, A', by dsimp [M]; positivity, filter_subset _ _, hA'ne, ?_, ?_⟩
  · exact_mod_cast hj
  · intro a ha
    obtain ⟨haA, haj⟩ := mem_filter.mp ha
    have h1 := Nat.pow_log_le_self 2 (ne_of_gt (hc a haA))
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (c a)
    rw [haj] at h1 h2
    have h1' : ((2 ^ j : ℕ) : ℝ) ≤ (c a : ℝ) := by exact_mod_cast h1
    have h2' : (c a : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    constructor
    · change (2 : ℝ) ^ (j + 1) ≤ 2 * (c a : ℝ)
      rw [pow_succ]
      linarith only [h1']
    · exact h2'.le

-- Absorb the dyadic class losses and the absolute constants in Lemma A.5.
private theorem stageA_scale_losses (m : ℕ) {Λ : ℝ}
    (hΛ : 2 ^ 20 * (((2 * m : ℕ) : ℝ) + 5) ≤ Λ) :
    2 ≤ Λ ∧ 86400 * (m : ℝ) ≤ Λ ∧ 1382400 * (m : ℝ) < Λ ^ 2 ∧
      ((2 * (2 * m) + 4 : ℕ) : ℝ) + 1 ≤ Λ ∧
      8 * (((2 * (2 * m) + 4 : ℕ) : ℝ) + 1) ^ 2 ≤ Λ ^ 2 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hh := hΛ
  push_cast at hh
  norm_num at hh
  have h2 : (2 : ℝ) ≤ Λ := by linarith only [hh, hm0]
  have h86 : 86400 * (m : ℝ) ≤ Λ := by linarith only [hh, hm0]
  have hstrict : 1382400 * (m : ℝ) < Λ := by linarith only [hh, hm0]
  have hΛ0 : 0 ≤ Λ := by linarith only [h2]
  have hΛm : 0 ≤ Λ - 1 := by linarith only [h2]
  have hΛsq : Λ ≤ Λ ^ 2 := by nlinarith only [mul_nonneg hΛ0 hΛm]
  let L : ℝ := ((2 * (2 * m) + 4 : ℕ) : ℝ) + 1
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have h4 : 4 * L ≤ Λ := by
    dsimp [L]
    push_cast
    linarith only [hh, hm0]
  have hsquare := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 * L by positivity) h4 2
  have hLΛ : L ≤ Λ := by linarith only [h4, hL0]
  have hL2 : 8 * L ^ 2 ≤ Λ ^ 2 := by nlinarith only [hsquare, sq_nonneg L]
  exact ⟨h2, h86, hstrict.trans_le hΛsq, hLΛ, hL2⟩

-- Heavy squares after the first cardinality selection, with the
-- coarse nonconcentration loss paid by the global ancestor count.
private theorem stageA_heavy_squares {m n : ℕ} (hmn : m ≤ n)
    {t Λ L : ℝ} (hΛ0 : 0 ≤ Λ) (hL2 : 8 * L ^ 2 ≤ Λ ^ 2)
    {P P0 : Finset (ℤ × ℤ)} (hP0sub : P0 ⊆ P)
    (hP0nc : IsDyadicNonconcentrated n t (L * Λ) P0)
    (hPΔ : ((P.image (osAnc m n)).card : ℝ) ≤ Λ * FrostmanDyadic.side m ^ (-t)) :
    ∃ Qh ⊆ P0.image (osAnc m n),
      (∀ Q ∈ Qh, (P0.card : ℝ) ≤ 2 * (P0.image (osAnc m n)).card * osFib m n P0 Q) ∧
      IsDyadicNonconcentrated m t (Λ ^ 5) Qh ∧
      ((P0.image (osAnc m n)).card : ℝ) * FrostmanDyadic.side m ^ t ≤ Λ := by
  classical
  obtain ⟨Qh, hQhsub, -, hheavy, hQhnc⟩ := os_heavy_squares hmn hP0nc
  let Δ := FrostmanDyadic.side m
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  have hΔt : Δ ^ t * Δ ^ (-t) = 1 := rpow_neg_mul_self hΔ0 t
  have hΔtpos : 0 < Δ ^ t := Real.rpow_pos_of_pos hΔ0 t
  let Q0 := P0.image (osAnc m n)
  have hQ0card : (Q0.card : ℝ) ≤ Λ * Δ ^ (-t) := by
    refine le_trans ?_ hPΔ
    exact_mod_cast card_le_card (image_subset_image hP0sub)
  have hQ0Δ : (Q0.card : ℝ) * Δ ^ t ≤ Λ := by
    calc
      (Q0.card : ℝ) * Δ ^ t ≤ Λ * Δ ^ (-t) * Δ ^ t :=
        mul_le_mul_of_nonneg_right hQ0card hΔtpos.le
      _ = Λ := by rw [mul_assoc, mul_comm (Δ ^ (-t)), hΔt, mul_one]
  have h4L : 4 * L ^ 2 ≤ Λ ^ 2 := by nlinarith only [hL2, sq_nonneg L]
  have hQhnc5 : IsDyadicNonconcentrated m t (Λ ^ 5) Qh := by
    apply hQhnc.mono_const
    change 4 * (L * Λ) ^ 2 * Q0.card * Δ ^ t ≤ Λ ^ 5
    calc
      4 * (L * Λ) ^ 2 * Q0.card * Δ ^ t =
          (4 * L ^ 2) * Λ ^ 2 * ((Q0.card : ℝ) * Δ ^ t) := by ring
      _ ≤ Λ ^ 2 * Λ ^ 2 * ((Q0.card : ℝ) * Δ ^ t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h4L (sq_nonneg Λ)) (by positivity)
      _ ≤ Λ ^ 2 * Λ ^ 2 * Λ :=
        mul_le_mul_of_nonneg_left hQ0Δ (mul_nonneg (pow_nonneg hΛ0 2) (pow_nonneg hΛ0 2))
      _ = Λ ^ 5 := by ring
  exact ⟨Qh, hQhsub, hheavy, hQhnc5, hQ0Δ⟩

-- The mass comparison needed for nonconcentration after rescaling a
-- selected heavy-square fibre.
private theorem stageA_rescaled_mass_bound {Λ L d p q c : ℝ}
    (hΛ0 : 0 ≤ Λ) (hd : 0 ≤ d) (hc : 0 < c)
    (hL2 : 8 * L ^ 2 ≤ Λ ^ 2)
    (hP : p ≤ 2 * L ^ 2 * q * c) (hQ : q * d ≤ Λ) :
    Λ * d * p / c ≤ Λ ^ 4 := by
  have h2L : 2 * L ^ 2 ≤ Λ ^ 2 := by nlinarith only [hL2, sq_nonneg L]
  apply (div_le_iff₀ hc).mpr
  calc
    Λ * d * p ≤ Λ * d * (2 * L ^ 2 * q * c) :=
      mul_le_mul_of_nonneg_left hP (mul_nonneg hΛ0 hd)
    _ = ((2 * L ^ 2) * Λ * (q * d)) * c := by ring
    _ ≤ ((2 * L ^ 2) * Λ * Λ) * c :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ (by positivity)) hc.le
    _ ≤ ((Λ ^ 2) * Λ * Λ) * c :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2L hΛ0) hΛ0)
        hc.le
    _ = Λ ^ 4 * c := by ring

-- Proposition 4.1 inside one heavy square. All comparisons use the
-- original point set and the original fine tube families.
private theorem stageA_square_cover {m K : ℕ} {s t Λ M : ℝ}
    (hΛ0 : 0 ≤ Λ) (hL2 : 8 * ((K : ℝ) + 1) ^ 2 ≤ Λ ^ 2)
    {P P0 : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hPnc : IsDyadicNonconcentrated (2 * m) t Λ P)
    (hP0sub : P0 ⊆ P) (hPP0 : (P.card : ℝ) ≤ ((K : ℝ) + 1) * P0.card)
    (hPK : P.card ≤ 2 ^ K)
    (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s Λ (Tf p))
    (hTK : ∀ p ∈ P, (Tf p).card ≤ 2 ^ K)
    (hMp : ∀ p ∈ P0, M ≤ 2 * ((Tf p).card : ℝ) ∧ ((Tf p).card : ℝ) ≤ M)
    (hQ0Δ : ((P0.image (osAnc m (2 * m))).card : ℝ) * FrostmanDyadic.side m ^ t ≤ Λ)
    (Q : ℤ × ℤ) (hQ : Q ∈ P0.image (osAnc m (2 * m)))
    (hheavy : (P0.card : ℝ) ≤ 2 * (P0.image (osAnc m (2 * m))).card * osFib m (2 * m) P0 Q) :
    ∃ Pq Tq : Finset (ℤ × ℤ), Pq ⊆ P ∧ Pq.Nonempty ∧
      (∀ p ∈ Pq, osAnc m (2 * m) p = Q ∧ M ≤ 2 * ((Tf p).card : ℝ) ∧ ((Tf p).card : ℝ) ≤ M) ∧
      IsDyadicNonconcentrated m t (Λ ^ 4) (Pq.image (osResc m (2 * m) Q)) ∧
      IsDyadicNonconcentrated m s (Λ ^ 3) Tq ∧
      (∀ U ∈ Tq, OSSlopeOK m U ∧ osMeets m Q U) ∧
      (∀ U ∈ Tq, M * Pq.card ≤ Λ ^ 2 * Tq.card *
        ∑ p ∈ Pq, (osFib m (2 * m) (Tf p) U : ℝ)) ∧
      ∀ U ∈ Tq, U ∈ (P.biUnion Tf).image (osAnc m (2 * m)) := by
  classical
  have hmn : m ≤ 2 * m := by omega
  let L : ℝ := (K : ℝ) + 1
  let Q0 := P0.image (osAnc m (2 * m))
  let Pc := P0.filter fun p => osAnc m (2 * m) p = Q
  have hPcne : Pc.Nonempty := by
    obtain ⟨p, hp, hpQ⟩ := mem_image.mp hQ
    exact ⟨p, mem_filter.mpr ⟨hp, hpQ⟩⟩
  have hPc0 : Pc ⊆ P0 := filter_subset _ _
  have hPcP : Pc ⊆ P := hPc0.trans hP0sub
  obtain ⟨Pq, hPqsub, Tq, H, hPQcard, hTqnc, -, hMH, -, hHsum, hcover⟩ :=
    os_thick_cover (K := K) hmn Pc hPcne Tf
      (fun p hp => hTnc p (hPcP hp))
      (fun p hp => (hMp p (hPc0 hp)).1) (fun p hp => (hMp p (hPc0 hp)).2)
      (fun p hp => hTK p (hPcP hp)) ((card_le_card hPcP).trans hPK)
  have hPqne : Pq.Nonempty := by
    rw [← card_pos]
    by_contra h
    push Not at h
    have hpos := hPcne.card_pos
    rw [Nat.le_zero.mp h, mul_zero] at hPQcard
    omega
  have hPqP : Pq ⊆ P := hPqsub.trans hPcP
  have hPqmem : ∀ p ∈ Pq, p ∈ P0 ∧ osAnc m (2 * m) p = Q :=
    fun p hp => mem_filter.mp (hPqsub hp)
  have hPQmass : (osFib m (2 * m) P0 Q : ℝ) ≤ L * Pq.card := by
    change (Pc.card : ℝ) ≤ ((K : ℝ) + 1) * Pq.card
    exact_mod_cast hPQcard
  have hPbig : (P.card : ℝ) ≤ 2 * L ^ 2 * Q0.card * Pq.card := by
    calc
      (P.card : ℝ) ≤ L * P0.card := hPP0
      _ ≤ L * (2 * Q0.card * osFib m (2 * m) P0 Q) :=
        mul_le_mul_of_nonneg_left hheavy (by dsimp [L]; positivity)
      _ ≤ L * (2 * Q0.card * (L * Pq.card)) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [L]; positivity)
        exact mul_le_mul_of_nonneg_left hPQmass (by positivity)
      _ = 2 * L ^ 2 * Q0.card * Pq.card := by ring
  have hresc : IsDyadicNonconcentrated m t (Λ ^ 4) (Pq.image (osResc m (2 * m) Q)) := by
    have h := nonconc_resc hmn hPnc hPqP Q hPqne
    rw [show 2 * m - m = m by omega] at h
    apply h.mono_const
    exact stageA_rescaled_mass_bound hΛ0
      (Real.rpow_nonneg (FrostmanDyadic.side_pos m).le t)
      (by exact_mod_cast hPqne.card_pos) hL2 hPbig hQ0Δ
  have hTqnc3 : IsDyadicNonconcentrated m s (Λ ^ 3) Tq := by
    apply hTqnc.mono_const
    change 4 * L ^ 2 * Λ ≤ Λ ^ 3
    have h4L : 4 * L ^ 2 ≤ Λ ^ 2 := by nlinarith only [hL2, sq_nonneg L]
    calc
      4 * L ^ 2 * Λ ≤ Λ ^ 2 * Λ := mul_le_mul_of_nonneg_right h4L hΛ0
      _ = Λ ^ 3 := by ring
  refine ⟨Pq, Tq, hPqP, hPqne, ?_, hresc, hTqnc3, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨(hPqmem p hp).2, hMp p (hPqmem p hp).1⟩
  · intro U hU
    obtain ⟨p, hp, T, hT', rfl⟩ := hcover U hU
    have h := hT p (hPqP hp) T hT'
    refine ⟨OSSlopeOK_ancestor hmn h.1, ?_⟩
    have hmeet := osMeets_ancestor hmn h.2
    rwa [(hPqmem p hp).2] at hmeet
  · intro U hU
    have hHsumR : (H : ℝ) ≤ ∑ p ∈ Pq, (osFib m (2 * m) (Tf p) U : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hHsum U hU
    calc
      M * Pq.card ≤ 8 * L ^ 2 * H * Tq.card := hMH
      _ ≤ Λ ^ 2 * H * Tq.card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hL2 (Nat.cast_nonneg H)) (Nat.cast_nonneg Tq.card)
      _ = Λ ^ 2 * Tq.card * H := by ring
      _ ≤ Λ ^ 2 * Tq.card * ∑ p ∈ Pq, (osFib m (2 * m) (Tf p) U : ℝ) :=
        mul_le_mul_of_nonneg_left hHsumR (by positivity)
  · intro U hU
    obtain ⟨p, hp, T, hT', rfl⟩ := hcover U hU
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨p, hPqP hp, hT'⟩)

-- Select comparable coarse tube counts, then use Lemma A.5 and the
-- global coarse union bound to control the selected common size.
private theorem stageA_coarse_band {m K : ℕ} (hm : 1 ≤ m) (hK : m + 4 ≤ K)
    {s t Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t)
    (hΛ2 : 2 ≤ Λ) (h86 : 86400 * (m : ℝ) ≤ Λ)
    (hLΛ : (K : ℝ) + 1 ≤ Λ)
    (Qh S : Finset (ℤ × ℤ)) (TΔ : ℤ × ℤ → Finset (ℤ × ℤ))
    (hQhnc : IsDyadicNonconcentrated m t (Λ ^ 5) Qh)
    (hQhunit : ∀ Q ∈ Qh, OSUnitCell m Q)
    (hTΔnc : ∀ Q ∈ Qh, IsDyadicNonconcentrated m s (Λ ^ 3) (TΔ Q))
    (hTΔmeet : ∀ Q ∈ Qh, ∀ U ∈ TΔ Q, OSSlopeOK m U ∧ osMeets m Q U)
    (hTΔimg : ∀ Q ∈ Qh, TΔ Q ⊆ S)
    (hS : (S.card : ℝ) ≤ Λ * FrostmanDyadic.side m ^ (-(2 * s))) :
    ∃ (Mb : ℝ) (Q3 : Finset (ℤ × ℤ)), 0 < Mb ∧ Q3 ⊆ Qh ∧
      IsDyadicNonconcentrated m t (Λ ^ 6) Q3 ∧
      1 ≤ Λ ^ 3 * FrostmanDyadic.side m ^ s * Mb ∧
      Mb ≤ Λ ^ 11 * FrostmanDyadic.side m ^ (-s) ∧
      ∀ Q ∈ Q3, Mb ≤ 2 * ((TΔ Q).card : ℝ) ∧ ((TΔ Q).card : ℝ) ≤ Mb := by
  classical
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ2]
  have hTΔK : ∀ Q ∈ Qh, (TΔ Q).card ≤ 2 ^ K := fun Q hQ =>
    (card_tubes_through_le (hQhunit Q hQ) (hTΔmeet Q hQ)).trans
      (pow_le_pow_right₀ (by norm_num) hK)
  obtain ⟨Mb, Q3, hMb0, hQ3sub, hQ3ne, hQ34, hMbQ⟩ :=
    exists_positive_cardinality_band Qh (fun Q => (TΔ Q).card) K hQhnc.1
      (fun Q hQ => (hTΔnc Q hQ).1.card_pos) hTΔK
  have hQ3nc : IsDyadicNonconcentrated m t (Λ ^ 6) Q3 := by
    apply (hQhnc.of_subset hQ3sub hQ3ne hQ34).mono_const
    calc
      ((K : ℝ) + 1) * Λ ^ 5 ≤ Λ * Λ ^ 5 := mul_le_mul_of_nonneg_right hLΛ (by positivity)
      _ = Λ ^ 6 := by ring
  let Δ := FrostmanDyadic.side m
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  have hMblow : 1 ≤ Λ ^ 3 * Δ ^ s * Mb := by
    obtain ⟨Q, hQ⟩ := hQ3ne
    calc
      (1 : ℝ) ≤ Λ ^ 3 * Δ ^ s * (TΔ Q).card := one_le_nonconc_mul (hTΔnc Q (hQ3sub hQ))
      _ ≤ Λ ^ 3 * Δ ^ s * Mb :=
        mul_le_mul_of_nonneg_left (hMbQ Q hQ).2 (by positivity)
  have hA5 := os_lemma_A5 (k := m) (P := Q3) (Tf := TΔ) (t := min t 1)
    (CP := Λ ^ 6) (CF := Λ ^ 3) (R := 2) (mlo := Mb / 2) hm hs0.le hs1
    (le_min hst.le hs1.le) (min_le_right t 1)
    (one_le_pow₀ hΛ1 (n := 3)) (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith only [hMb0] : 0 < Mb / 2)
    (fun Q hQ => hQhunit Q (hQ3sub hQ))
    (fun Q hQ => hTΔmeet Q (hQ3sub hQ))
    (hQ3nc.of_le_exp (le_trans hs0.le (le_min hst.le hs1.le)) (min_le_left t 1))
    (fun Q hQ => hTΔnc Q (hQ3sub hQ))
    (fun Q hQ => by linarith only [(hMbQ Q hQ).1])
    (fun Q hQ => by linarith only [(hMbQ Q hQ).2])
  have hsubU : Q3.biUnion TΔ ⊆ S :=
    biUnion_subset.mpr fun Q hQ => hTΔimg Q (hQ3sub hQ)
  have hcard : ((Q3.biUnion TΔ).card : ℝ) ≤ Λ * Δ ^ (-(2 * s)) :=
    le_trans (by exact_mod_cast card_le_card hsubU) hS
  have e2 : Δ ^ s * Δ ^ (-(2 * s)) = Δ ^ (-s) := by
    rw [← Real.rpow_add hΔ0]
    ring_nf
  have hMbup : Mb ≤ Λ ^ 11 * Δ ^ (-s) := by
    calc
      Mb = 2 * (Mb / 2) := by ring
      _ ≤ 2 * (21600 * m * Λ ^ 6 * Λ ^ 3 * 2 * Δ ^ s * (Q3.biUnion TΔ).card) :=
        mul_le_mul_of_nonneg_left hA5 (by norm_num)
      _ ≤ 2 * (21600 * m * Λ ^ 6 * Λ ^ 3 * 2 * Δ ^ s * (Λ * Δ ^ (-(2 * s)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (by positivity)) (by norm_num)
      _ = (86400 * m) * Λ ^ 10 * (Δ ^ s * Δ ^ (-(2 * s))) := by ring
      _ ≤ Λ * Λ ^ 10 * (Δ ^ s * Δ ^ (-(2 * s))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h86 (by positivity)) (by positivity)
      _ = Λ ^ 11 * Δ ^ (-s) := by rw [e2]; ring
  exact ⟨Mb, Q3, hMb0, hQ3sub, hQ3nc, hMblow, hMbup, hMbQ⟩

-- The fibre-count bound for the heavy tubes, expressed only in the
-- positive scale and the numerical loss parameter.
private theorem stageA_heavy_count_bound {Δ Λ s b Mb : ℝ}
    (hΔ0 : 0 < Δ) (hΛ0 : 0 < Λ)
    (hB : b * (Λ ^ 15 * Δ ^ (-(2 * s))) ≤ Λ * Δ ^ (-(4 * s)))
    (hMblow : 1 ≤ Λ ^ 3 * Δ ^ s * Mb) :
    Δ ^ s * b * Λ ^ 11 ≤ Mb := by
  have e1 : Δ ^ (-(2 * s)) * Δ ^ (3 * s) = Δ ^ s := by
    rw [← Real.rpow_add hΔ0]
    ring_nf
  have e2 : Δ ^ (-(4 * s)) * Δ ^ (3 * s) = Δ ^ (-s) := by
    rw [← Real.rpow_add hΔ0]
    ring_nf
  have h3s : 0 < Δ ^ (3 * s) := Real.rpow_pos_of_pos hΔ0 _
  have hA : b * Λ ^ 14 * Δ ^ s ≤ Δ ^ (-s) := by
    have h' : Λ * (b * Λ ^ 14 * Δ ^ s) ≤ Λ * Δ ^ (-s) := by
      calc
        Λ * (b * Λ ^ 14 * Δ ^ s) =
            b * (Λ ^ 15 * Δ ^ (-(2 * s))) * Δ ^ (3 * s) := by rw [← e1]; ring
        _ ≤ Λ * Δ ^ (-(4 * s)) * Δ ^ (3 * s) :=
          mul_le_mul_of_nonneg_right hB h3s.le
        _ = Λ * Δ ^ (-s) := by rw [mul_assoc, e2]
    exact le_of_mul_le_mul_left h' hΛ0
  have hB' : Δ ^ (-s) ≤ Λ ^ 3 * Mb := by
    calc
      Δ ^ (-s) = 1 * Δ ^ (-s) := by ring
      _ ≤ Λ ^ 3 * Δ ^ s * Mb * Δ ^ (-s) :=
        mul_le_mul_of_nonneg_right hMblow (Real.rpow_nonneg hΔ0.le (-s))
      _ = Λ ^ 3 * Mb * (Δ ^ s * Δ ^ (-s)) := by ring
      _ = Λ ^ 3 * Mb := by rw [rpow_neg_mul_self hΔ0 s, mul_one]
  have hΛ3 : 0 < Λ ^ 3 := by positivity
  have h' : Λ ^ 3 * (Δ ^ s * b * Λ ^ 11) ≤ Λ ^ 3 * Mb := by
    calc
      Λ ^ 3 * (Δ ^ s * b * Λ ^ 11) = b * Λ ^ 14 * Δ ^ s := by ring
      _ ≤ Λ ^ 3 * Mb := hA.trans hB'
  exact le_of_mul_le_mul_left h' hΛ3

-- The strict threshold needed by the existing good-square lemma.
private theorem stageA_heavy_threshold (m : ℕ) {Δ Λ s b Mb : ℝ}
    (hMb0 : 0 < Mb)
    (hΛ2m : 1382400 * (m : ℝ) < Λ ^ 2)
    (hBsmall : Δ ^ s * b * Λ ^ 11 ≤ Mb) :
    16 * 21600 * (m : ℝ) * Λ ^ 6 * Λ ^ 3 * 2 * Δ ^ s * b < Mb / 2 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hkey : Λ ^ 2 * (16 * 21600 * (m : ℝ) * Λ ^ 6 * Λ ^ 3 * 2 * Δ ^ s * b)
      ≤ 691200 * (m : ℝ) * Mb := by
    calc
      Λ ^ 2 * (16 * 21600 * (m : ℝ) * Λ ^ 6 * Λ ^ 3 * 2 * Δ ^ s * b) =
          (691200 * (m : ℝ)) * (Δ ^ s * b * Λ ^ 11) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBsmall (mul_nonneg (by norm_num) hm0)
  have hstrict := mul_lt_mul_of_pos_right hΛ2m hMb0
  have hlt : 691200 * (m : ℝ) * Mb < Λ ^ 2 * (Mb / 2) := by
    nlinarith only [hstrict]
  exact lt_of_mul_lt_mul_left (hkey.trans_lt hlt) (sq_nonneg Λ)

-- Remove heavy coarse tubes while keeping a nonempty, nonconcentrated
-- set of squares, and retain at least half the tubes at each square.
private theorem stageA_light_tube_selection {m : ℕ} (hm : 1 ≤ m) {s t Λ Mb : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t)
    (hΛ2 : 2 ≤ Λ) (hΛ2m : 1382400 * (m : ℝ) < Λ ^ 2)
    (hMb0 : 0 < Mb) (hMblow : 1 ≤ Λ ^ 3 * FrostmanDyadic.side m ^ s * Mb)
    (Q3 T : Finset (ℤ × ℤ)) (TΔ : ℤ × ℤ → Finset (ℤ × ℤ))
    (hQ3nc : IsDyadicNonconcentrated m t (Λ ^ 6) Q3)
    (hQ3unit : ∀ Q ∈ Q3, OSUnitCell m Q)
    (hTΔnc : ∀ Q ∈ Q3, IsDyadicNonconcentrated m s (Λ ^ 3) (TΔ Q))
    (hTΔmeet : ∀ Q ∈ Q3, ∀ U ∈ TΔ Q, OSSlopeOK m U ∧ osMeets m Q U)
    (hTΔimg : ∀ Q ∈ Q3, TΔ Q ⊆ T.image (osAnc m (2 * m)))
    (hMbQ : ∀ Q ∈ Q3, Mb ≤ 2 * ((TΔ Q).card : ℝ) ∧ ((TΔ Q).card : ℝ) ≤ Mb)
    (hU1 : (T.card : ℝ) ≤ Λ * FrostmanDyadic.side m ^ (-(4 * s))) :
    ∃ (Q4 : Finset (ℤ × ℤ)) (F : ℤ × ℤ → Finset (ℤ × ℤ)), Q4 ⊆ Q3 ∧
      IsDyadicNonconcentrated m t (Λ ^ 7) Q4 ∧
      ∀ Q ∈ Q4, F Q ⊆ TΔ Q ∧ ((TΔ Q).card : ℝ) ≤ 2 * (F Q).card ∧
        ∀ U ∈ F Q, U ∈ T.image (osAnc m (2 * m)) ∧
          (osFib m (2 * m) T U : ℝ) ≤ Λ ^ 15 * FrostmanDyadic.side m ^ (-(2 * s)) := by
  classical
  let Δ := FrostmanDyadic.side m
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  have hΛ0 : 0 < Λ := by linarith only [hΛ2]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ2]
  let lN : ℝ := Λ ^ 15 * Δ ^ (-(2 * s))
  let B := (T.image (osAnc m (2 * m))).filter fun U => lN < (osFib m (2 * m) T U : ℝ)
  have hBcheb : (B.card : ℝ) * lN ≤ T.card := by
    have h1 : (B.card : ℝ) * lN ≤ ∑ U ∈ B, (osFib m (2 * m) T U : ℝ) := by
      have h := card_nsmul_le_sum B (fun U => (osFib m (2 * m) T U : ℝ)) lN
        (fun U hU => (mem_filter.mp hU).2.le)
      rwa [nsmul_eq_mul] at h
    have h2 : ∑ U ∈ B, (osFib m (2 * m) T U : ℝ) ≤ T.card := by
      rw [← Nat.cast_sum]
      exact_mod_cast sum_osFib_le_card m (2 * m) T B
    exact h1.trans h2
  have hBsmall : Δ ^ s * B.card * Λ ^ 11 ≤ Mb :=
    stageA_heavy_count_bound hΔ0 hΛ0 (hBcheb.trans hU1) hMblow
  have hthreshold : 16 * 21600 * (m : ℝ) * Λ ^ 6 * Λ ^ 3 * 2 * Δ ^ s * B.card < Mb / 2 :=
    stageA_heavy_threshold m hMb0 hΛ2m hBsmall
  obtain ⟨Q4, hQ4sub, hQ34, hQ4good⟩ :=
    exists_good_squares (k := m) (Q := Q3) (F := TΔ) (t := min t 1)
      (CQ := Λ ^ 6) (CF := Λ ^ 3) (R := 2) (mlo := Mb / 2) hm hs0.le hs1
      (le_min hst.le hs1.le) (min_le_right t 1) (one_le_pow₀ hΛ1 (n := 3))
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hMb0] : 0 < Mb / 2)
      hQ3unit hTΔmeet
      (hQ3nc.of_le_exp (le_trans hs0.le (le_min hst.le hs1.le)) (min_le_left t 1)) hTΔnc
      (fun Q hQ => by linarith only [(hMbQ Q hQ).1])
      (fun Q hQ => by linarith only [(hMbQ Q hQ).2]) B hthreshold
  have hQ4ne : Q4.Nonempty := by
    rw [← card_pos]
    by_contra h
    push Not at h
    have hQ3pos : (0 : ℝ) < Q3.card := by exact_mod_cast hQ3nc.1.card_pos
    rw [Nat.le_zero.mp h] at hQ34
    push_cast at hQ34
    linarith only [hQ34, hQ3pos]
  have hQ4nc : IsDyadicNonconcentrated m t (Λ ^ 7) Q4 := by
    apply (hQ3nc.of_subset hQ4sub hQ4ne hQ34).mono_const
    calc
      2 * Λ ^ 6 ≤ Λ * Λ ^ 6 := mul_le_mul_of_nonneg_right hΛ2 (by positivity)
      _ = Λ ^ 7 := by ring
  refine ⟨Q4, fun Q => (TΔ Q).filter fun U => U ∉ B, hQ4sub, hQ4nc, ?_⟩
  intro Q hQ
  refine ⟨filter_subset _ _, hQ4good Q hQ, ?_⟩
  intro U hU
  obtain ⟨hUT, hUB⟩ := mem_filter.mp hU
  have hUimg := hTΔimg Q (hQ4sub hQ) hUT
  refine ⟨hUimg, ?_⟩
  by_contra hc
  push Not at hc
  exact hUB (mem_filter.mpr ⟨hUimg, hc⟩)


/-- **Stage A of Theorem A.1** (Orponen–Shmerkin, arXiv:2106.03338v3, §A.3,
(A.8)–(A.15)): select a nonconcentrated family of coarse squares and
nonempty rescaled nonconcentrated point fibres, comparable fine tube counts
on the selected points, and comparable coarse tube families satisfying
(H1)–(H2). The (A.8) step is implemented by relative heavy-square selection
and rescaled nonconcentration, without the normalization (A.4) or a
separately exported two-sided cardinality estimate for `|P_Q|`.
For each selected square, at least half of its coarse tube family can be
retained with at most `Λ^15 * Δ^(-2s)` fine tubes of the original union
having each retained tube as ancestor. This is the upper-bound part of
(A.15)/(G2) needed for the downstream incidence argument, not the printed
common multiplicity band with one `N` and `|T ∩ U|` comparable to `N`
for all retained coarse tubes. This theorem is the coarse-scale
preparation only; it does not establish that full band, the separate
two-sided point-fibre estimate, or the subsequent fine-scale and final
incidence arguments. -/
theorem os_A1_coarseConfiguration {m : ℕ} (hm : 1 ≤ m) {s t Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t)
    (hΛ : 2 ^ 20 * (((2 * m : ℕ) : ℝ) + 5) ≤ Λ)
    {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell (2 * m) p)
    (hPnc : IsDyadicNonconcentrated (2 * m) t Λ P)
    (hPΔ : ((P.image (osAnc m (2 * m))).card : ℝ) ≤ Λ * FrostmanDyadic.side m ^ (-t))
    {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s Λ (Tf p))
    (hU1 : ((P.biUnion Tf).card : ℝ) ≤ Λ * FrostmanDyadic.side m ^ (-(4 * s)))
    (hU2 : (((P.biUnion Tf).image (osAnc m (2 * m))).card : ℝ) ≤
      Λ * FrostmanDyadic.side m ^ (-(2 * s))) :
    ∃ (M Mb : ℝ) (Qs : Finset (ℤ × ℤ)) (PQ TΔ F : ℤ × ℤ → Finset (ℤ × ℤ)),
      0 < M ∧ 1 ≤ Λ ^ 3 * FrostmanDyadic.side m ^ s * Mb ∧
      Mb ≤ Λ ^ 11 * FrostmanDyadic.side m ^ (-s) ∧
      (∀ Q ∈ Qs, OSUnitCell m Q) ∧ IsDyadicNonconcentrated m t (Λ ^ 7) Qs ∧
      ∀ Q ∈ Qs, PQ Q ⊆ P ∧ (PQ Q).Nonempty ∧
        (∀ p ∈ PQ Q, osAnc m (2 * m) p = Q ∧ M ≤ 2 * ((Tf p).card : ℝ) ∧ ((Tf p).card : ℝ) ≤ M) ∧
        IsDyadicNonconcentrated m t (Λ ^ 4) ((PQ Q).image (osResc m (2 * m) Q)) ∧
        IsDyadicNonconcentrated m s (Λ ^ 3) (TΔ Q) ∧ (∀ U ∈ TΔ Q, OSSlopeOK m U ∧ osMeets m Q U) ∧
        Mb ≤ 2 * ((TΔ Q).card : ℝ) ∧ ((TΔ Q).card : ℝ) ≤ Mb ∧
        (∀ U ∈ TΔ Q, M * (PQ Q).card ≤ Λ ^ 2 * Mb * ∑ p ∈ PQ Q, (osFib m (2 * m) (Tf p) U : ℝ)) ∧
        F Q ⊆ TΔ Q ∧ ((TΔ Q).card : ℝ) ≤ 2 * (F Q).card ∧
        ∀ U ∈ F Q, U ∈ (P.biUnion Tf).image (osAnc m (2 * m)) ∧
          (osFib m (2 * m) (P.biUnion Tf) U : ℝ) ≤ Λ ^ 15 * FrostmanDyadic.side m ^ (-(2 * s)) := by
  classical
  let K : ℕ := 2 * (2 * m) + 4
  have hmn : m ≤ 2 * m := by omega
  obtain ⟨hΛ2, h86, hΛ2m, hLΛ, hL2⟩ := stageA_scale_losses m hΛ
  change (K : ℝ) + 1 ≤ Λ at hLΛ
  change 8 * ((K : ℝ) + 1) ^ 2 ≤ Λ ^ 2 at hL2
  have hΛ0 : 0 ≤ Λ := by linarith only [hΛ2]
  have hTK : ∀ p ∈ P, (Tf p).card ≤ 2 ^ K := fun p hp =>
    (card_tubes_through_le (hP p hp) (hT p hp)).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp [K]; omega))
  have hPK : P.card ≤ 2 ^ K :=
    (card_unitCells_le hP).trans (pow_le_pow_right₀ (by norm_num) (by dsimp [K]; omega))
  obtain ⟨M, P0, hM0, hP0sub, hP0ne, hPP0, hMp⟩ :=
    exists_positive_cardinality_band P (fun p => (Tf p).card) K hPnc.1
      (fun p hp => (hTnc p hp).1.card_pos) hTK
  have hP0nc : IsDyadicNonconcentrated (2 * m) t (((K : ℝ) + 1) * Λ) P0 :=
    hPnc.of_subset hP0sub hP0ne hPP0
  obtain ⟨Qh, hQhsub, hheavy, hQhnc5, hQ0Δ⟩ :=
    stageA_heavy_squares hmn hΛ0 hL2 hP0sub hP0nc hPΔ
  have hQhunit : ∀ Q ∈ Qh, OSUnitCell m Q := by
    intro Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hQhsub hQ)
    exact OSUnitCell_ancestor hmn (hP p (hP0sub hp))
  have hTC := fun Q (hQ : Q ∈ Qh) =>
    stageA_square_cover hΛ0 hL2 hPnc hP0sub hPP0 hPK hT hTnc hTK hMp
      hQ0Δ Q (hQhsub hQ) (hheavy Q hQ)
  choose! PQ TΔ hPQP hPQne hMpQ hresc hTΔnc hTΔmeet hH2 hTΔimg using hTC
  obtain ⟨Mb, Q3, hMb0, hQ3sub, hQ3nc, hMblow, hMbup, hMbQ⟩ :=
    stageA_coarse_band (K := K) hm (by dsimp [K]; omega) hs0 hs1 hst
      hΛ2 h86 hLΛ Qh ((P.biUnion Tf).image (osAnc m (2 * m))) TΔ hQhnc5
      hQhunit hTΔnc hTΔmeet hTΔimg hU2
  obtain ⟨Q4, F, hQ4sub, hQ4nc, hF⟩ :=
    stageA_light_tube_selection hm hs0 hs1 hst hΛ2 hΛ2m hMb0 hMblow
      Q3 (P.biUnion Tf) TΔ hQ3nc
      (fun Q hQ => hQhunit Q (hQ3sub hQ))
      (fun Q hQ => hTΔnc Q (hQ3sub hQ))
      (fun Q hQ => hTΔmeet Q (hQ3sub hQ))
      (fun Q hQ => hTΔimg Q (hQ3sub hQ)) hMbQ hU1
  refine ⟨M, Mb, Q4, PQ, TΔ, F, hM0, hMblow, hMbup,
    fun Q hQ => hQhunit Q (hQ3sub (hQ4sub hQ)), hQ4nc, ?_⟩
  intro Q hQ
  have hQ3 := hQ4sub hQ
  have hQh := hQ3sub hQ3
  obtain ⟨hFsub, hFcard, hFlight⟩ := hF Q hQ
  refine ⟨hPQP Q hQh, hPQne Q hQh, hMpQ Q hQh, hresc Q hQh,
    hTΔnc Q hQh, hTΔmeet Q hQh, (hMbQ Q hQ3).1, (hMbQ Q hQ3).2,
    ?_, hFsub, hFcard, hFlight⟩
  intro U hU
  have hsum : 0 ≤ ∑ p ∈ PQ Q, (osFib m (2 * m) (Tf p) U : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    M * (PQ Q).card ≤ Λ ^ 2 * (TΔ Q).card *
        ∑ p ∈ PQ Q, (osFib m (2 * m) (Tf p) U : ℝ) := hH2 Q hQh U hU
    _ ≤ Λ ^ 2 * Mb * ∑ p ∈ PQ Q, (osFib m (2 * m) (Tf p) U : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMbQ Q hQ3).2 (sq_nonneg Λ)) hsum

end

end Kolmogorov.PointToSet
