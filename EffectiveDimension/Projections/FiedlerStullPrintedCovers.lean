/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullPrintedSets

/-!
# Covers of the printed direction sets

Fiedler--Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Lemmas 18 and 19,
first sentences. The set of directions with erased blocks `[r_n, u n)` is covered by
`4 · 2^(r_n)` balls of radius `2^(-(u n - 1))`, because the retained digits below `u n`
are the first `r_n` digits and the integer part of the angle is below four.
For `D_0` the lower box dimension is `0`; for `D_s` it is at most `s`.
-/

namespace Kolmogorov.PointToSet

open Classical
open scoped ENNReal Computability

noncomputable section

theorem fiedlerStullSparsePrecision_le_end (n : ℕ) :
    fiedlerStullSparsePrecision n ≤ fiedlerStullSparseEnd n := by
  unfold fiedlerStullSparseEnd
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)

theorem fiedlerStull_retained_card_le (u : ℕ → ℕ) (n : ℕ) :
    ((Finset.range (u n)).filter
      (fun i => i ∈ (fiedlerStullBlockErasure u)ᶜ)).card ≤ fiedlerStullSparsePrecision n := by
  have hsub : (Finset.range (u n)).filter (fun i => i ∈ (fiedlerStullBlockErasure u)ᶜ) ⊆
      Finset.range (fiedlerStullSparsePrecision n) := by
    intro i hi
    obtain ⟨hir, him⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_range.mpr
    by_contra! h
    exact him ⟨n, h, Finset.mem_range.mp hir⟩
  simpa only [Finset.card_range] using Finset.card_le_card hsub

/-- Covers of the direction set with erased blocks `[r_n, u n)`: at scale `u n - 1` there are
`4 · 2^(r_n)` balls. -/
theorem fiedlerStullDirectionSet_lowerBox {u : ℕ → ℕ}
    (hau : ∀ n, fiedlerStullSparsePrecision n ≤ u n) {ε : ℝ}
    (hrate : ∀ δ : ℝ, ε < δ → ∃ N : ℕ, ∀ n ≥ N,
      (fiedlerStullSparsePrecision n : ℝ) + 2 ≤ δ * ((u n : ℝ) - 1)) :
    HasLowerBoxDimensionAtMost (fiedlerStullDirectionSet u) ε := by
  intro δ hδ N₀
  obtain ⟨N, hN⟩ := hrate δ hδ
  have hnN : N ≤ max N N₀ := le_max_left _ _
  have hn0 : N₀ ≤ max N N₀ := le_max_right _ _
  obtain ⟨n, hn⟩ : ∃ n, n = max N N₀ := ⟨_, rfl⟩
  rw [← hn] at hnN hn0
  have ha2 : n + 2 ≤ fiedlerStullSparsePrecision n := fsPrecision_ge n
  have hab : fiedlerStullSparsePrecision n ≤ u n := hau n
  obtain ⟨r, hbr⟩ : ∃ r : ℕ, u n = r + 1 := ⟨u n - 1, by omega⟩
  have hrN : N₀ ≤ r := by omega
  have hrR : (u n : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hbr
  obtain ⟨L, hL, W, hW, hcover, -⟩ := binaryImage_level_cover (fiedlerStullBlockErasure u)ᶜ (u n)
  choose d hd using hW
  let S : Finset PlanePoint :=
    Finset.univ.image (fun p : Fin 4 × Fin L => stullProjectionAngle (((p.1 : ℕ) : ℝ) + d p.2))
  have hcard : S.card ≤ 4 * 2 ^ fiedlerStullSparsePrecision n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin 4 × Fin L)).card := Finset.card_image_le
      _ = 4 * L := by simp
      _ ≤ 4 * 2 ^ fiedlerStullSparsePrecision n :=
        Nat.mul_le_mul_left 4 (hL.trans (Nat.pow_le_pow_right (by norm_num)
          (by convert fiedlerStull_retained_card_le u n)))
  have hexp : (fiedlerStullSparsePrecision n : ℝ) + 2 ≤ δ * (r : ℝ) := by
    have h := hN n hnN
    rw [hrR] at h
    simpa using h
  refine ⟨r, hrN, S, ?_, ?_⟩
  · calc
      (S.card : ℝ) ≤ ((4 * 2 ^ fiedlerStullSparsePrecision n : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (2 : ℝ) ^ (fiedlerStullSparsePrecision n + 2) := by push_cast; ring
      _ = (2 : ℝ) ^ (((fiedlerStullSparsePrecision n + 2 : ℕ) : ℝ)) :=
        (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (δ * (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  · have hzpow : (2 : ℝ) ^ (-(r : ℤ)) = dyadicRadius r := by
      simp [dyadicRadius, zpow_neg, inv_pow]
    have hrad : dyadicRadius (u n) < dyadicRadius r := by
      rw [hbr]
      change ((2 : ℝ)⁻¹) ^ (r + 1) < ((2 : ℝ)⁻¹) ^ r
      rw [pow_succ]
      have hp : 0 < ((2 : ℝ)⁻¹) ^ r := by positivity
      calc
        _ < ((2 : ℝ)⁻¹) ^ r * 1 := mul_lt_mul_of_pos_left (by norm_num) hp
        _ = _ := mul_one _
    rw [hzpow]
    rintro e ⟨θ, ⟨h0, hπ, -⟩, rfl⟩
    have hfl0 : 0 ≤ ⌊θ⌋ := Int.floor_nonneg.mpr h0.le
    have hfl4 : ⌊θ⌋ < 4 := by
      rw [Int.floor_lt]
      push_cast
      linarith [Real.pi_lt_four]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hfl0
    have hk4 : k < 4 := by omega
    have ht : binaryReal (fun i => if i ∈ fiedlerStullBlockErasure u then false
        else signedBinaryBit θ i) ∈ binaryImage (fiedlerStullBlockErasure u)ᶜ := by
      refine ⟨signedBinaryBit θ, ?_⟩
      apply congrArg binaryReal
      funext i
      by_cases hi : i ∈ fiedlerStullBlockErasure u <;> simp [hi]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover ht)
    rw [hd j] at hj
    have hang : fiedlerStullMaskedAngle (fiedlerStullBlockErasure u) θ =
        (k : ℝ) + binaryReal (fun i => if i ∈ fiedlerStullBlockErasure u then false
          else signedBinaryBit θ i) := by
      unfold fiedlerStullMaskedAngle
      rw [hk]
      simp
    apply Set.mem_iUnion₂.mpr
    refine ⟨stullProjectionAngle (((k : ℕ) : ℝ) + d j),
      Finset.mem_image.mpr ⟨(⟨k, hk4⟩, j), Finset.mem_univ _, rfl⟩, ?_⟩
    apply Metric.mem_ball.mpr
    rw [hang]
    refine (fsAngle_forward _ _).trans_lt ?_
    have hdist : dist ((k : ℝ) + binaryReal (fun i => if i ∈ fiedlerStullBlockErasure u then false
        else signedBinaryBit θ i)) ((k : ℝ) + d j) ≤ dyadicRadius (u n) := by
      rw [Real.dist_eq, add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr hj.1)]
      have h2 := hj.2
      change _ - d j ≤ (2 : ℝ)⁻¹ ^ (u n)
      linarith
    exact hdist.trans_lt hrad

/-- The lower box dimension of the printed `D_0` is zero (Lemma 18, first sentence). -/
theorem fiedlerStullD0_lowerBox : HasLowerBoxDimensionAtMost fiedlerStullD0 0 := by
  refine fiedlerStullDirectionSet_lowerBox fiedlerStullSparsePrecision_le_end ?_
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp (hN.trans_le hnR)
  have ha := fsPrecision_ge n
  have haR : (n : ℝ) + 2 ≤ (fiedlerStullSparsePrecision n : ℝ) := by exact_mod_cast ha
  have hend : (fiedlerStullSparseEnd n : ℝ) = ((n : ℝ) + 1) * fiedlerStullSparsePrecision n := by
    unfold fiedlerStullSparseEnd
    push_cast
    ring
  rw [hend]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 2 * (fiedlerStullSparsePrecision n : ℝ) ≤
      (n : ℝ) * δ * fiedlerStullSparsePrecision n :=
    mul_le_mul_of_nonneg_right h2.le (by linarith)
  have h3 : 0 ≤ δ * ((fiedlerStullSparsePrecision n : ℝ) - 1) :=
    mul_nonneg hδ.le (by linarith)
  nlinarith [h1, h3]

theorem fiedlerStullDs_precision_le_floor {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) :
    fiedlerStullSparsePrecision n ≤ ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ hs]
  have h0 : (0 : ℝ) ≤ fiedlerStullSparsePrecision n := Nat.cast_nonneg _
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hs1)]

/-- The lower box dimension of the printed `D_s` is at most `s` (Lemma 19, first sentence). -/
theorem fiedlerStullDs_lowerBox_atMost {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    HasLowerBoxDimensionAtMost (fiedlerStullDs s) s := by
  refine fiedlerStullDirectionSet_lowerBox
    (u := fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊)
    (fiedlerStullDs_precision_le_floor hs hs1.le) ?_
  intro δ hδ
  have hη : 0 < δ / s - 1 := by
    rw [sub_pos, one_lt_div hs]
    exact hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * δ + 2) / (δ / s - 1))
  refine ⟨N, fun n hn => ?_⟩
  show (fiedlerStullSparsePrecision n : ℝ) + 2 ≤
    δ * (((⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊ : ℕ) : ℝ) - 1)
  have hδ0 : 0 < δ := hs.trans hδ
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have haR : (n : ℝ) + 2 ≤ (fiedlerStullSparsePrecision n : ℝ) := by
    exact_mod_cast fsPrecision_ge n
  have hlarge : 2 * δ + 2 < (δ / s - 1) * (fiedlerStullSparsePrecision n : ℝ) := by
    have h1 := (div_lt_iff₀ hη).mp (hN.trans_le hnR)
    have h2 : (n : ℝ) * (δ / s - 1) ≤ (fiedlerStullSparsePrecision n : ℝ) * (δ / s - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hη.le
    nlinarith
  have hq := Nat.lt_floor_add_one ((fiedlerStullSparsePrecision n : ℝ) / s)
  have hmul : δ * ((fiedlerStullSparsePrecision n : ℝ) / s - 2) ≤
      δ * (((⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊ : ℕ) : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ0.le
  have hexp : δ * ((fiedlerStullSparsePrecision n : ℝ) / s - 2) =
      (fiedlerStullSparsePrecision n : ℝ) * (δ / s) - 2 * δ := by ring
  nlinarith [hmul, hexp, hlarge]

end

end Kolmogorov.PointToSet
