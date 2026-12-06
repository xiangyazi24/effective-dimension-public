/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RenWangTheorem41BlockScales
import EffectiveDimension.Distance.RW41Ends
import EffectiveDimension.Geometry.OSThm91

/-!
# Ren–Wang, Theorem 4.1, all scales and all ranges

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Theorem 4.1 (text l. 1330–1400).

* `rw41_mid`: the middle range `s < t < 2 - s` at every scale `δ = 2^{-N}`. The core case
  `renWang_theorem41_middle_blockScales` works at the scales `2^{-ℓ m}`; `N` is rounded down to `N' = ℓ ⌊N/ℓ⌋` by passing
  to the ancestors at level `N'` (as in `os_thm_91`), and the tube families are trimmed back to a
  common size `⌈M / 4^ℓ⌉`.
* `rw_thm_41_os`: Theorem 4.1 in the encoding of Orponen–Shmerkin (squares in `[0,1)²`, tubes with
  slopes in `[-1,1)`): `|⋃ T(p)| ≥ δ^{-min(t, (s+t)/2, 1) + ε} M`. Theorem 6.1 (`RWThm61`) is the
  only hypothesis, and it is used only in the middle range.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Passing to the ancestors at level `N' ≤ N` divides a family by at most `4^{N - N'}`. -/
theorem card_le_four_pow_mul_card_image_anc {N' N : ℕ} (hN'N : N' ≤ N) (S : Finset (ℤ × ℤ)) :
    S.card ≤ 4 ^ (N - N') * (S.image (osAnc N' N)).card := by
  classical
  refine card_le_mul_card_image S _ fun q _ => ?_
  have e : (S.filter fun p => osAnc N' N p = q) = osChildren N' N N S q := by
    unfold osChildren
    rw [image_congr (g := id) (fun p _ => osAnc_self N p), image_id]
  rw [e]; exact card_osChildren_le hN'N le_rfl S q

private theorem four_pow_eq_two_rpow (ℓ : ℕ) :
    (4 : ℝ) ^ ℓ = (2 : ℝ) ^ ((2 * ℓ : ℕ) : ℝ) := by
  rw [Real.rpow_natCast, pow_mul]
  norm_num

private theorem ancestor_constant_le {η₀ η : ℝ} {N N' ℓ : ℕ}
    (hη : 0 ≤ η) (hηeq : η = η₀ / 4)
    (hNR : (N : ℝ) ≤ N' + ℓ)
    (hbudget : 7 * (ℓ : ℝ) + ⌈η * ℓ⌉₊ ≤ (3 * η₀ / 4) * N') :
    (4 : ℝ) ^ ℓ * ((4 : ℝ) ^ ℓ * (2 : ℝ) ^ (η * N)) ≤
      (2 : ℝ) ^ (η₀ * N') := by
  have h1 := mul_le_mul_of_nonneg_left hNR hη
  have h2 := Nat.le_ceil (η * ℓ)
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  rw [four_pow_eq_two_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast
  rw [hηeq] at h1 h2 hbudget ⊢
  linarith only [h1, h2, hbudget, hℓ]

private theorem rounded_exponent_le {a ε : ℝ} {N N' ℓ : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hε : 0 ≤ ε)
    (hNR : (N : ℝ) ≤ N' + ℓ) (hN'NR : (N' : ℝ) ≤ N)
    (hbudget : 3 * (ℓ : ℝ) ≤ ε / 2 * N') :
    (4 : ℝ) ^ ℓ * (2 : ℝ) ^ ((a - ε) * N) ≤
      (2 : ℝ) ^ ((a - ε / 2) * N') := by
  rw [four_pow_eq_two_rpow, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hgap : (N : ℝ) - N' ≤ ℓ := by
    rw [sub_le_iff_le_add, add_comm]
    exact hNR
  have h1 : a * ((N : ℝ) - N') ≤ 1 * ℓ :=
    (mul_le_mul_of_nonneg_left hgap ha0).trans
      (mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg ℓ))
  have h2 := mul_le_mul_of_nonneg_left hN'NR hε
  push_cast
  linarith only [h1, h2, hbudget]

private theorem ancestor_trim_card {N N' ℓ M : ℕ} (hN'N : N' ≤ N)
    (hgap : N - N' ≤ ℓ) (S : Finset (ℤ × ℤ)) (hS : S.card = M) :
    ⌈(M : ℝ) / 4 ^ ℓ⌉₊ ≤ (S.image (osAnc N' N)).card := by
  have hc := card_le_four_pow_mul_card_image_anc hN'N S
  rw [hS] at hc
  have hc' : (M : ℝ) ≤ (4 : ℝ) ^ (N - N') * (S.image (osAnc N' N)).card := by
    exact_mod_cast hc
  have hp : (4 : ℝ) ^ (N - N') ≤ (4 : ℝ) ^ ℓ :=
    pow_le_pow_right₀ (by norm_num) hgap
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ ℓ), mul_comm]
  exact hc'.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))

private theorem ancestor_trim_configuration {s t C C₀ : ℝ} {N N' ℓ M : ℕ}
    (hN'N : N' ≤ N) (hgap : N - N' ≤ ℓ) (hC : 0 ≤ C)
    (hCbig : (4 : ℝ) ^ ℓ * ((4 : ℝ) ^ ℓ * C) ≤ C₀)
    (hMpos : 0 < M) (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ))
    (hP : ∀ p ∈ P, OSUnitCell N p)
    (hPnc : IsDyadicNonconcentrated N t C P)
    (hT : ∀ p ∈ P, IsDyadicNonconcentrated N s C (Tf p) ∧ (Tf p).card = M ∧
        ∀ T ∈ Tf p, OSSlopeOK N T ∧ osMeets N p T) :
    ∃ Q U : Finset (ℤ × ℤ), Q.Nonempty ∧ (∀ q ∈ Q, OSUnitCell N' q) ∧
      IsDyadicNonconcentrated N' t C₀ Q ∧
      OSNice N' s C₀ ⌈(M : ℝ) / 4 ^ ℓ⌉₊ Q U ∧ U.card ≤ (P.biUnion Tf).card := by
  classical
  have h4N : (4 : ℝ) ^ (N - N') ≤ (4 : ℝ) ^ ℓ :=
    pow_le_pow_right₀ (by norm_num) hgap
  have hd := mul_le_mul_of_nonneg_right h4N hC
  set P' := P.image (osAnc N' N)
  have hP'nc : IsDyadicNonconcentrated N' t C₀ P' := by
    refine ((hPnc.image_anc hN'N).mono_const hd).mono_const ?_
    exact (le_mul_of_one_le_left (mul_nonneg (by positivity) hC)
      (one_le_pow₀ (by norm_num))).trans hCbig
  have hne' : P'.Nonempty := hP'nc.1
  have hcell' : ∀ q ∈ P', OSUnitCell N' q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact OSUnitCell_ancestor hN'N (hP p hp)
  have hrep : ∀ q ∈ P', ∃ p ∈ P, osAnc N' N p = q := fun q hq => mem_image.mp hq
  choose! rep hrepP hrepq using hrep
  -- Step 2: the tubes at level `N'`, trimmed to a common size
  set M' : ℕ := ⌈(M : ℝ) / 4 ^ ℓ⌉₊
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have h4ℓ : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
  have hMM' : (M : ℝ) ≤ (4 : ℝ) ^ ℓ * M' := by
    have := Nat.le_ceil ((M : ℝ) / 4 ^ ℓ)
    rw [div_le_iff₀ h4ℓ, mul_comm] at this
    exact this
  have hM'pos : 0 < M' := Nat.ceil_pos.mpr (by positivity)
  have himg : ∀ q ∈ P', M' ≤ ((Tf (rep q)).image (osAnc N' N)).card := by
    intro q hq
    exact ancestor_trim_card hN'N hgap _ (hT (rep q) (hrepP q hq)).2.1
  have hsub : ∀ q ∈ P', ∃ F ⊆ (Tf (rep q)).image (osAnc N' N), F.card = M' :=
    fun q hq => exists_subset_card_eq (himg q hq)
  choose! Tp hTpsub hTpcard using hsub
  have hNice : OSNice N' s C₀ M' P' (P'.biUnion Tp) := by
    intro q hq
    have hTq := hT (rep q) (hrepP q hq)
    refine ⟨Tp q, subset_biUnion_of_mem _ hq, ?_, hTpcard q hq, fun T hT' => ?_⟩
    · have hnc := (hTq.1.image_anc hN'N).mono_const hd
      have hFne : (Tp q).Nonempty := by
        rw [← card_pos, hTpcard q hq]; exact hM'pos
      have hr : (((Tf (rep q)).image (osAnc N' N)).card : ℝ) ≤ (4 : ℝ) ^ ℓ * (Tp q).card := by
        rw [hTpcard q hq]
        have : (((Tf (rep q)).image (osAnc N' N)).card : ℝ) ≤ M := by
          have := card_image_le (s := Tf (rep q)) (f := osAnc N' N)
          rw [hTq.2.1] at this; exact_mod_cast this
        exact this.trans hMM'
      exact (hnc.of_subset (hTpsub q hq) hFne hr).mono_const hCbig
    · obtain ⟨T₀, hT₀, rfl⟩ := mem_image.mp (hTpsub q hq hT')
      obtain ⟨h1, h2⟩ := hTq.2.2 T₀ hT₀
      refine ⟨OSSlopeOK_ancestor hN'N h1, ?_⟩
      have := osMeets_ancestor hN'N h2
      rwa [hrepq q hq] at this
  have hsubU : P'.biUnion Tp ⊆ (P.biUnion Tf).image (osAnc N' N) := by
    intro T hT'
    obtain ⟨q, hq, hTq⟩ := mem_biUnion.mp hT'
    obtain ⟨T₀, hT₀, rfl⟩ := mem_image.mp (hTpsub q hq hTq)
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨rep q, hrepP q hq, hT₀⟩)
  exact ⟨P', P'.biUnion Tp, hne', hcell', hP'nc, hNice,
    (card_le_card hsubU).trans card_image_le⟩

/-- **Theorem 4.1, middle range, all scales**, assuming Theorem 6.1. -/
theorem rw41_mid {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hst : s < t) (ht2 : t < 2 - s)
    (H61 : ∀ ε₁ : ℝ, 0 < ε₁ → ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ m₁ : ℕ, RWThm61 s ε₁ η₁ m₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ))
      (M : ℕ), (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t ((2 : ℝ) ^ (η * N)) P →
      (∀ p ∈ P, IsDyadicNonconcentrated N s ((2 : ℝ) ^ (η * N)) (Tf p) ∧ (Tf p).card = M ∧
        ∀ T ∈ Tf p, OSSlopeOK N T ∧ osMeets N p T) →
      (M : ℝ) * (2 : ℝ) ^ (((s + t) / 2 - ε) * N) ≤ ((P.biUnion Tf).card : ℝ) := by
  classical
  obtain ⟨η₀, hη₀, ℓ, hℓ, m₀, hcore⟩ := renWang_theorem41_middle_blockScales hs0 hs1 hst ht2 H61 (ε := ε / 2)
    (by positivity)
  let η : ℝ := η₀ / 4
  have hη : 0 < η := div_pos hη₀ (by norm_num)
  let κ : ℝ := min (ε / 2) (3 * η₀ / 4)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  let B : ℕ := 7 * ℓ + ⌈η * ℓ⌉₊
  obtain ⟨N₁, hN₁⟩ := os_poly_le_exp 0 B (κ := κ) hκ
  refine ⟨η, hη, (N₁ + m₀ + 1) * ℓ + ℓ, fun N hN P Tf M hP hPnc hT => ?_⟩
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    simp only [Nat.cast_zero, zero_mul, Nat.cast_nonneg]
  let m := N / ℓ
  let N' := ℓ * m
  have hN'N : N' ≤ N := by
    dsimp only [N', m]
    rw [mul_comm]
    exact Nat.div_mul_le_self N ℓ
  have hNN' : N < N' + ℓ := by
    simpa only [N', m, mul_comm ℓ (N / ℓ)] using Nat.lt_div_mul_add (a := N) hℓ
  have hm : N₁ + m₀ + 1 ≤ m := (Nat.le_div_iff_mul_le hℓ).mpr (by omega)
  have hmm₀ : m₀ ≤ m := by omega
  have hN'N₁ : N₁ ≤ N' := by
    have h := Nat.le_mul_of_pos_left m hℓ
    change m ≤ N' at h
    omega
  have hpoly := hN₁ N' hN'N₁
  rw [pow_zero, one_mul, ← Real.rpow_natCast] at hpoly
  have hBκ := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpoly
  have hB : (B : ℝ) = 7 * ℓ + ⌈η * ℓ⌉₊ := by
    dsimp only [B]
    push_cast
    rfl
  rw [hB] at hBκ
  have hNR : (N : ℝ) ≤ N' + ℓ := by exact_mod_cast hNN'.le
  have hN'NR : (N' : ℝ) ≤ N := by exact_mod_cast hN'N
  have hN'R : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
  have hCbig := ancestor_constant_le hη.le (rfl : η = η₀ / 4) hNR
    (hBκ.trans (mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (3 * η₀ / 4)) hN'R))
  obtain ⟨Q, U, hQ, hcell, hnc, hNice, hcard⟩ :=
    ancestor_trim_configuration hN'N (by omega : N - N' ≤ ℓ) (by positivity) hCbig
      hMpos P Tf hP hPnc hT
  have hmain := hcore m hmm₀ Q U _ hQ hcell hnc hNice
  have hBε := hBκ.trans (mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (3 * η₀ / 4)) hN'R)
  have hB2 : 3 * (ℓ : ℝ) ≤ ε / 2 * N' := by
    linarith only [hBε, Nat.cast_nonneg (α := ℝ) (⌈η * ℓ⌉₊ : ℕ), Nat.cast_nonneg (α := ℝ) ℓ]
  have hexp := rounded_exponent_le (a := (s + t) / 2) (by linarith only [hs0, hst])
    (by linarith only [ht2]) hε.le hNR hN'NR hB2
  let M' := ⌈(M : ℝ) / 4 ^ ℓ⌉₊
  have hMM' := Nat.le_ceil ((M : ℝ) / 4 ^ ℓ)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ ℓ), mul_comm] at hMM'
  calc
    (M : ℝ) * (2 : ℝ) ^ (((s + t) / 2 - ε) * N) ≤
        ((4 : ℝ) ^ ℓ * M') * (2 : ℝ) ^ (((s + t) / 2 - ε) * N) :=
      mul_le_mul_of_nonneg_right hMM' (by positivity)
    _ = M' * ((4 : ℝ) ^ ℓ * (2 : ℝ) ^ (((s + t) / 2 - ε) * N)) := by
      rw [mul_comm ((4 : ℝ) ^ ℓ), mul_assoc]
    _ ≤ M' * (2 : ℝ) ^ (((s + t) / 2 - ε / 2) * N') :=
      mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
    _ ≤ (U.card : ℝ) := hmain
    _ ≤ ((P.biUnion Tf).card : ℝ) := by exact_mod_cast hcard

/-- **Ren–Wang, Theorem 4.1** (Orponen–Shmerkin encoding), assuming Theorem 6.1 at the tube
exponent `s`. -/
theorem rw_thm_41_os {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (H61 : ∀ ε₁ : ℝ, 0 < ε₁ → ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ m₁ : ℕ, RWThm61 s ε₁ η₁ m₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ))
      (M : ℕ), (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t ((2 : ℝ) ^ (η * N)) P →
      (∀ p ∈ P, IsDyadicNonconcentrated N s ((2 : ℝ) ^ (η * N)) (Tf p) ∧ (Tf p).card = M ∧
        ∀ T ∈ Tf p, OSSlopeOK N T ∧ osMeets N p T) →
      (M : ℝ) * (2 : ℝ) ^ ((min t (min ((s + t) / 2) 1) - ε) * N) ≤
        ((P.biUnion Tf).card : ℝ) := by
  rcases le_or_gt t s with hts | hst
  · have e : min t (min ((s + t) / 2) 1) = t :=
      min_eq_left (le_min (by linarith) (by linarith))
    rw [e]
    exact ⟨ε / 4, by positivity, rw41_low hs1 ht0 hts hε |>.choose_spec.2⟩
  rcases lt_or_ge t (2 - s) with ht2 | ht2
  · have e : min t (min ((s + t) / 2) 1) = (s + t) / 2 := by
      rw [min_eq_left (show (s + t) / 2 ≤ 1 by linarith)]
      exact min_eq_right (by linarith)
    rw [e]
    exact rw41_mid hs0 hs1 hst ht2 H61 hε
  · have e : min t (min ((s + t) / 2) 1) = 1 := by
      rw [min_eq_right (show 1 ≤ (s + t) / 2 by linarith)]
      exact min_eq_right (by linarith)
    rw [e]
    exact rw41_high hs0 hs1 ht2 hε

end

end Kolmogorov.PointToSet
