/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RenWangFromThm61
import EffectiveDimension.Distance.RWThm61OS
import EffectiveDimension.Distance.OSWLemma28MeasureSelection

/-!
# Normalized dyadic incidences

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 2.1. The exponent controlling
nonconcentration is uniform in the fixed constants comparing fibre sizes.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

open Classical in
/-- The normalized ball-counting condition of equation (5) for a family of
half-open cells. The same predicate applies in the physical and dual planes. -/
def IsDyadicCellNonconcentrated (k : ℕ) (s C : ℝ) (P : Finset DyadicCellAddress) : Prop :=
  P.Nonempty ∧ ∀ (x : PlanePoint) (r : ℝ), FrostmanDyadic.side k ≤ r → r ≤ 1 →
    ((P.filter fun Q => (dyadicPointCell k Q ∩ Metric.ball x r).Nonempty).card : ℝ) ≤
      C * r ^ s * (P.card : ℝ)

/-- The lower corner of a half-open cell belongs to the cell. -/
theorem dyadicPointCell_lowerCorner_mem (k : ℕ) (Q : DyadicCellAddress) :
    lineParameters ((Q.1 : ℝ) * FrostmanDyadic.side k)
      ((Q.2 : ℝ) * FrostmanDyadic.side k) ∈ dyadicPointCell k Q := by
  have hside := (FrostmanDyadic.side_pos k).ne'
  change FrostmanDyadic.label k _ = Q
  apply Prod.ext
  · simp [FrostmanDyadic.label, FrostmanDyadic.coord, hside]
  · simp [FrostmanDyadic.label, FrostmanDyadic.coord, hside]

/-- The normalized ball bound implies the normalized ancestor bound with a
factor of nine for exponents in the planar range. -/
theorem IsDyadicCellNonconcentrated.to_ancestor {k : ℕ} {s C : ℝ}
    {P : Finset DyadicCellAddress} (hP : IsDyadicCellNonconcentrated k s C P)
    (hs : 0 ≤ s) (hs₂ : s ≤ 2) (hC : 1 ≤ C) :
    IsDyadicNonconcentrated k s (9 * C) P := by
  classical
  refine ⟨hP.1, hs, mul_nonneg (by norm_num) (zero_le_one.trans hC), ?_⟩
  intro m hm Q
  have hside := FrostmanDyadic.side_pos m
  have hmono : FrostmanDyadic.side k ≤ FrostmanDyadic.side m := by
    simpa only [FrostmanDyadic.side, dyadicRadius, one_div] using (dyadicRadius_antitone hm)
  have h3 : (3 : ℝ) ^ s ≤ 9 := by
    calc
      _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs₂
      _ = _ := by norm_num
  by_cases hr : 3 * FrostmanDyadic.side m ≤ 1
  · let z := lineParameters ((Q.1 : ℝ) * FrostmanDyadic.side m)
        ((Q.2 : ℝ) * FrostmanDyadic.side m)
    have hz : z ∈ dyadicPointCell m Q := dyadicPointCell_lowerCorner_mem m Q
    have hsub : dyadicDescendants m k P Q ⊆
        P.filter (fun A => (dyadicPointCell k A ∩
          Metric.ball z (3 * FrostmanDyadic.side m)).Nonempty) := by
      intro A hA
      obtain ⟨hAP, hAQ⟩ := mem_filter.mp hA
      let y := lineParameters ((A.1 : ℝ) * FrostmanDyadic.side k)
          ((A.2 : ℝ) * FrostmanDyadic.side k)
      have hy : y ∈ dyadicPointCell k A := dyadicPointCell_lowerCorner_mem k A
      have hyQ := dyadicPointCell_subset_ancestor m k hm A hy
      rw [hAQ] at hyQ
      exact mem_filter.mpr ⟨hAP, y, hy, cell_subset_ball hz hyQ⟩
    calc
      _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ C * (3 * FrostmanDyadic.side m) ^ s * (P.card : ℝ) :=
        hP.2 z _ (hmono.trans (by linarith)) hr
      _ = (3 : ℝ) ^ s * (C * FrostmanDyadic.side m ^ s * (P.card : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hside.le]
        ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h3
          (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hside.le _))
            (Nat.cast_nonneg P.card))
  · have hpow : 1 ≤ 9 * C * FrostmanDyadic.side m ^ s := by
      have hpow' : (1 : ℝ) ≤ (3 * FrostmanDyadic.side m) ^ s :=
        Real.one_le_rpow (le_of_not_ge hr) hs
      rw [Real.mul_rpow (by norm_num) hside.le] at hpow'
      exact hpow'.trans (mul_le_mul_of_nonneg_right (h3.trans (by linarith))
        (Real.rpow_nonneg hside.le _))
    calc
      _ ≤ (P.card : ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) hpow

/-- A fixed factor is eventually bounded by every positive exponential in the
dyadic resolution. -/
theorem dyadic_eventually_le_exp (B κ : ℝ) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ k ≥ N, B ≤ (2 : ℝ) ^ (κ * k) := by
  obtain ⟨N, hN⟩ := os_poly_le_exp 0 ⌈B⌉₊ (κ := κ) hκ
  refine ⟨N, fun k hk => ?_⟩
  have h := hN k hk
  rw [pow_zero, one_mul] at h
  have hB : (⌈B⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈B⌉₊ := by
    exact_mod_cast (Nat.lt_two_pow_self (n := ⌈B⌉₊)).le
  exact (Nat.le_ceil B).trans (hB.trans h)

/-- Ren–Wang's dyadic incidence estimate with a uniform nonconcentration
exponent, a fixed factor in the nonconcentration bound, and any fixed
coefficient in the conclusion. -/
theorem csornyeiStull_incidence_ancestors (ε s t : ℝ) (hε : 0 < ε)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht₀ : 0 < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ (C cmin cmax D : ℝ), 1 ≤ C → 0 < cmin → cmin ≤ cmax →
      ∃ N : ℕ, ∀ k ≥ N, ∀ (M : ℕ) (P : Finset DyadicCellAddress)
        (T : DyadicCellAddress → Finset DyadicCellAddress),
        IsUnitDyadicIncidence k P T →
        IsDyadicNonconcentrated k t (C * FrostmanDyadic.side k ^ (-η)) P →
        (∀ Q ∈ P, IsDyadicNonconcentrated k s (C * FrostmanDyadic.side k ^ (-η)) (T Q) ∧
          cmin * (M : ℝ) ≤ (T Q).card ∧ (T Q).card ≤ cmax * (M : ℝ) ∧
          ∀ L ∈ T Q, DyadicTubeMeetsPointCell k Q L) →
        D * FrostmanDyadic.side k ^ (-renWangExponent s t + ε) * (M : ℝ) ≤
          (activeDyadicTubes P T).card := by
  classical
  obtain ⟨η, hη, N₀, h41⟩ := rw_thm_41_os hs₀.le hs₁ ht₀.le
    (fun _ he => rw_thm_61 hs₀ hs₁ he) (ε := ε / 2) (by positivity)
  refine ⟨η / 2, by positivity, fun C cmin cmax D hC hcmin hcc => ?_⟩
  obtain ⟨N₁, hN₁⟩ := dyadic_eventually_le_exp ((cmax / cmin) * C) (η / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := dyadic_eventually_le_exp (D / cmin) (ε / 2) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun k hk M P T hunit hPnc hTQ => ?_⟩
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst M
    simp
  have hk₀ := le_of_max_le_left hk
  have hk₁ := le_of_max_le_left (le_of_max_le_right hk)
  have hk₂ := le_of_max_le_right (le_of_max_le_right hk)
  have hr : 1 ≤ cmax / cmin := (le_div_iff₀ hcmin).mpr (by simpa using hcc)
  have hC' : (cmax / cmin) * (C * (2 : ℝ) ^ (η / 2 * k)) ≤ (2 : ℝ) ^ (η * k) := by
    rw [← mul_assoc, show η * (k : ℝ) = η / 2 * k + η / 2 * k by ring,
      Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_right (hN₁ k hk₁) (by positivity)
  have hC'' : C * (2 : ℝ) ^ (η / 2 * k) ≤ (2 : ℝ) ^ (η * k) :=
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hC) (by positivity)) hr).trans hC'
  rw [side_neg_rpow_eq] at hPnc
  let m : ℕ := ⌈cmin * (M : ℝ)⌉₊
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hchoose : ∀ Q ∈ P, ∃ F ⊆ T Q, F.card = m :=
    fun Q hQ => exists_subset_card_eq (Nat.ceil_le.mpr (hTQ Q hQ).2.1)
  choose! F hF hFm using hchoose
  have hmain := h41 k hk₀ P F m hunit.1 (hPnc.mono_const hC'') (fun Q hQ => by
    obtain ⟨hnc, -, hhi, hmeet⟩ := hTQ Q hQ
    rw [side_neg_rpow_eq] at hnc
    have hFne : (F Q).Nonempty := by rw [← card_pos, hFm Q hQ]; exact hm
    have hrr : ((T Q).card : ℝ) ≤ (cmax / cmin) * (F Q).card := by
      rw [hFm Q hQ]
      calc
        _ ≤ cmax * (M : ℝ) := hhi
        _ = (cmax / cmin) * (cmin * (M : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (zero_le_one.trans hr)
    exact ⟨(hnc.of_subset (hF Q hQ) hFne hrr).mono_const hC', hFm Q hQ,
      fun L hL => ⟨hunit.2 Q hQ L (hF Q hQ hL), osMeets_of_tubeMeets (hmeet L (hF Q hQ hL))⟩⟩)
  have hcard : ((P.biUnion F).card : ℝ) ≤ (activeDyadicTubes P T).card :=
    Nat.cast_le.mpr (card_le_card (biUnion_mono fun Q hQ => hF Q hQ))
  have hD : D ≤ (2 : ℝ) ^ (ε / 2 * k) * cmin := (div_le_iff₀ hcmin).mp (hN₂ k hk₂)
  rw [show -renWangExponent s t + ε = -(renWangExponent s t - ε) by ring, side_neg_rpow_eq]
  calc
    _ ≤ ((2 : ℝ) ^ (ε / 2 * k) * cmin) *
        (2 : ℝ) ^ ((renWangExponent s t - ε) * k) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) (Nat.cast_nonneg _)
    _ = (cmin * (M : ℝ)) * (2 : ℝ) ^ ((renWangExponent s t - ε / 2) * k) := by
      rw [show (renWangExponent s t - ε / 2) * (k : ℝ) =
        ε / 2 * k + (renWangExponent s t - ε) * k by ring, Real.rpow_add (by norm_num)]
      ring
    _ ≤ (m : ℝ) * (2 : ℝ) ^ ((renWangExponent s t - ε / 2) * k) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    _ ≤ _ := hmain.trans hcard

/-- **Csörnyei–Stull, Theorem 2.1.** For point and dual cells in the unit
square, with the ball normalization (5), the exponent `η` is independent of
the comparison constants and the desired fixed coefficient. In particular
the coefficient can be one, or the logarithmic coefficient in (6) whenever
that coefficient is positive. -/
theorem csornyeiStull_theorem2_1 (ε s t : ℝ) (hε : 0 < ε)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht₀ : 0 < t) (ht₂ : t ≤ 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (cmin cmax D : ℝ), 0 < cmin → cmin ≤ cmax →
      ∃ N : ℕ, ∀ k ≥ N, ∀ (M : ℕ) (P : Finset DyadicCellAddress)
        (T : DyadicCellAddress → Finset DyadicCellAddress),
        (∀ Q ∈ P, OSUnitCell k Q) →
        IsDyadicCellNonconcentrated k t (FrostmanDyadic.side k ^ (-η)) P →
        (∀ Q ∈ P, IsDyadicCellNonconcentrated k s (FrostmanDyadic.side k ^ (-η)) (T Q) ∧
          cmin * (M : ℝ) ≤ (T Q).card ∧ (T Q).card ≤ cmax * (M : ℝ) ∧
          ∀ L ∈ T Q, OSUnitCell k L ∧ DyadicTubeMeetsPointCell k Q L) →
        D * FrostmanDyadic.side k ^ (-renWangExponent s t + ε) * (M : ℝ) ≤
          (activeDyadicTubes P T).card := by
  obtain ⟨η, hη, H⟩ := csornyeiStull_incidence_ancestors ε s t hε hs₀ hs₁ ht₀
  refine ⟨η, hη, fun cmin cmax D hcmin hcc => ?_⟩
  obtain ⟨N, HN⟩ := H 9 cmin cmax D (by norm_num) hcmin hcc
  refine ⟨N, fun k hk M P T hPu hP hT => ?_⟩
  have hC : 1 ≤ FrostmanDyadic.side k ^ (-η) := by
    rw [side_neg_rpow_eq]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  refine HN k hk M P T ⟨hPu, ?_⟩ (hP.to_ancestor ht₀.le ht₂ hC) ?_
  · intro Q hQ L hL
    have h := ((hT Q hQ).2.2.2 L hL).1
    exact ⟨(neg_nonpos.mpr (by positivity)).trans h.1, h.2.1⟩
  · intro Q hQ
    obtain ⟨hnc, hlo, hhi, hinc⟩ := hT Q hQ
    exact ⟨hnc.to_ancestor hs₀.le (hs₁.trans (by norm_num)) hC, hlo, hhi,
      fun L hL => (hinc L hL).2⟩

end

end Kolmogorov.PointToSet
