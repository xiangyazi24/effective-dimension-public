/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW46Refine
import EffectiveDimension.Distance.RW51Scale

/-!
# Ren–Wang, Proposition 4.6: uniformity, separation and item (1) of Lemma 4.8

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Proposition 4.6 (text l. 723–773).

* `rw46_uniform`: Lemma 3.6 at the levels `0, μ, …, μL0, n` (`os_uniform_subset`): a subset `P' ⊆ P` with equal
  cell counts at each level `μk` (`RWUniform`) and `|P| ≤ (4n+2)^{L0+1} |P'|`;
* `rw46_parity`: keep the parity class of the `Δ`-squares with the most points (`|P4| ≤ 4|P5|`); distinct
  `Δ`-squares of one class are at distance `≥ 2Δ` (the paper's `D_Δ^{x,y}`);
* `rw46_item1`: item (1) of Lemma 4.8 for `P6 ⊆ P`, from the coarse bound of Proposition 4.4 on `Q_Δ ⊇ D_Δ(P6)`
  and the uniformity of `P` at `w = 2^{-μk}`: `|D_w(Q_Δ)| ≤ |D_w(P)| ≤ 2 (|P|/|P6|) |D_w(P6)|`.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- **Lemma 3.6 at the levels `μk`.** -/
theorem rw46_uniform {μ L0 n : ℕ} (hn : μ * L0 ≤ n) {P : Finset (ℤ × ℤ)} (hne : P.Nonempty) :
    ∃ P' ⊆ P, P'.Nonempty ∧ (∀ k, k ≤ L0 → RWUniform (μ * k) n P' id) ∧
      (P.card : ℝ) ≤ (4 * n + 2 : ℝ) ^ (L0 + 1) * P'.card := by
  classical
  set kf : ℕ → ℕ := fun i => if i ≤ L0 then μ * i else n with hkf
  have hk : Monotone kf := by
    intro i j hij
    simp only [hkf]
    split_ifs with hi hj hj
    · exact Nat.mul_le_mul_left μ hij
    · exact (Nat.mul_le_mul_left μ hi).trans hn
    · omega
    · exact le_rfl
  have hkn : kf (L0 + 1) = n := by simp [hkf]
  obtain ⟨P', hP'P, hP'ne, Nf, hU, hcard⟩ := os_uniform_subset hk hkn hne
  refine ⟨P', hP'P, hP'ne, fun k hk' => ?_, hcard.trans ?_⟩
  · have hkk : kf k = μ * k := by simp [hkf, hk']
    have hcnt : ∀ i ∈ P', rwCnt (μ * k) n P' id (osAnc (μ * k) n (id i)) = ∏ j ∈ Ico k (L0 + 1), Nf j := by
      intro i hi
      have h := card_filter_of_uniform hk hkn (L0 + 1 - k) k (by omega) (hU.mono_lo (Nat.zero_le k))
        (osAnc (kf k) n i) (mem_image_of_mem _ hi)
      rw [hkk] at h
      exact h
    intro i hi i' hi'
    rw [hcnt i hi, hcnt i' hi']
    omega
  · have hP0 : (0 : ℝ) ≤ P'.card := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_right _ hP0
    calc ∏ i ∈ range (L0 + 1), (4 * ((kf (i + 1) - kf i : ℕ) : ℝ) + 2)
        ≤ ∏ _i ∈ range (L0 + 1), (4 * n + 2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i hi => ?_)
          have : kf (i + 1) - kf i ≤ n := by
            have : kf (i + 1) ≤ n := hkn ▸ hk (by have := mem_range.mp hi; omega : i + 1 ≤ L0 + 1)
            omega
          have : ((kf (i + 1) - kf i : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          linarith
      _ = (4 * n + 2 : ℝ) ^ (L0 + 1) := by rw [prod_const, card_range]

/-- **Separation of the `Δ`-squares.** -/
theorem rw46_parity (l n : ℕ) (P4 : Finset (ℤ × ℤ)) :
    ∃ P5 ⊆ P4, (P4.card : ℝ) ≤ 4 * P5.card ∧ ∀ i ∈ P5, ∀ i' ∈ P5, osAnc l n i ≠ osAnc l n i' →
      2 ≤ osDist (osAnc l n i) (osAnc l n i') := by
  classical
  set c : ℤ × ℤ → ℤ × ℤ := fun p => ((osAnc l n p).1 % 2, (osAnc l n p).2 % 2) with hc
  set I := P4.image c with hI
  have hIsub : I ⊆ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := mem_image.mp hx
    simp only [hc, mem_product, mem_insert, mem_singleton]
    omega
  have hIc : I.card ≤ 4 := (card_le_card hIsub).trans (by simp)
  rcases P4.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  obtain ⟨x, hxI, hxmax⟩ := exists_max_image I (fun x => (P4.filter fun p => c p = x).card) (hne.image c)
  refine ⟨P4.filter fun p => c p = x, filter_subset _ _, ?_, ?_⟩
  · have e : P4.card = ∑ y ∈ I, (P4.filter fun p => c p = y).card := card_eq_sum_card_image _ _
    have h1 : P4.card ≤ I.card * (P4.filter fun p => c p = x).card := by
      rw [e]
      calc ∑ y ∈ I, (P4.filter fun p => c p = y).card ≤ ∑ _y ∈ I, (P4.filter fun p => c p = x).card :=
            sum_le_sum hxmax
        _ = _ := by rw [sum_const, smul_eq_mul]
    have h2 : P4.card ≤ 4 * (P4.filter fun p => c p = x).card :=
      h1.trans (Nat.mul_le_mul_right _ hIc)
    exact_mod_cast h2
  · intro i hi i' hi' hne'
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hi').2
    set Q := osAnc l n i
    set Q' := osAnc l n i'
    have e1 : Q.1 % 2 = Q'.1 % 2 := by
      have := congrArg Prod.fst (h1.trans h2.symm); simpa [hc] using this
    have e2 : Q.2 % 2 = Q'.2 % 2 := by
      have := congrArg Prod.snd (h1.trans h2.symm); simpa [hc] using this
    unfold osDist
    by_cases h12 : Q.1 = Q'.1
    · have h22 : Q.2 ≠ Q'.2 := fun h => hne' (Prod.ext h12 h)
      refine le_max_of_le_right (le_abs.mpr ?_)
      omega
    · refine le_max_of_le_left (le_abs.mpr ?_)
      omega

/-- **Item (1) of Lemma 4.8** for `P6 ⊆ P` at the level `r = ν·k'` (`k' ≤ 4L0`), from the coarse bound of
Proposition 4.4 and the uniformity of `P` at `r`. -/
theorem rw46_item1 {n ν L0 a μ k' : ℕ} (ha : 3 ≤ a) (hk' : k' ≤ 4 * L0) (hln : ν * (4 * L0) ≤ n)
    {P P6 PΔ : Finset (ℤ × ℤ)} (hP6 : P6 ⊆ P) (hP6ne : P6.Nonempty)
    (hPΔ : PΔ ⊆ P.image (osAnc (ν * (4 * L0)) n)) (hP6Δ : ∀ p ∈ P6, osAnc (ν * (4 * L0)) n p ∈ PΔ)
    (hU : RWUniform (ν * k') n P id) {T : ℤ × ℤ} {X : ℝ}
    (hnear : (((PΔ.image (osAnc (ν * k') (ν * (4 * L0)))).filter
            (fun q => osNear (ν * k') (2 ^ a) q (osAnc (ν * k') n T))).card : ℝ) ≤
          X * (PΔ.image (osAnc (ν * k') (ν * (4 * L0)))).card / 2 ^ (ν * k'))
    (hX : X * (2 * P.card) ≤ 2 ^ μ * P6.card) :
    RWItem1 μ (ν * k') n P6 id T := by
  classical
  set r := ν * k' with hr
  set l := ν * (4 * L0) with hl
  have hrl : r ≤ l := Nat.mul_le_mul_left ν hk'
  have hrn : r ≤ n := hrl.trans hln
  set A := (rwD r n P6 id).filter fun Q => osNear r 6 Q (osAnc r n T) with hA
  set DΔ := PΔ.image (osAnc r l) with hDΔ
  have hAsub : A ⊆ DΔ.filter (fun q => osNear r (2 ^ a) q (osAnc r n T)) := by
    intro Q hQ
    obtain ⟨hQD, hQn⟩ := mem_filter.mp hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQD
    refine mem_filter.mpr ⟨mem_image.mpr ⟨osAnc l n p, hP6Δ p hp, ?_⟩, ?_⟩
    · exact osAnc_comp hrl hln p
    · have h6 : 6 ≤ 2 ^ a := by
        calc 6 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      exact osNear_mono h6 hQn
  have hDsub : DΔ ⊆ rwD r n P id := by
    intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := mem_image.mp hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hPΔ hQ')
    exact mem_image.mpr ⟨p, hp, (osAnc_comp hrl hln p).symm⟩
  -- `|D_r(P)| |P6| ≤ 2 |P| |D_r(P6)|`
  have hcntle : ∀ Q ∈ rwD r n P6 id, (rwD r n P id).card * rwCnt r n P id Q ≤ 2 * P.card := by
    intro Q hQ
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
    exact rwD_card_mul_cnt_le hU (hP6 hi)
  have hP6le : P6.card ≤ ∑ Q ∈ rwD r n P6 id, rwCnt r n P id Q := by
    rw [rw_card_eq_sum_cnt r n P6 id]
    refine sum_le_sum fun Q _ => card_le_card (filter_subset_filter _ hP6)
  have hcomp : (rwD r n P id).card * P6.card ≤ 2 * P.card * (rwD r n P6 id).card := by
    calc (rwD r n P id).card * P6.card ≤ (rwD r n P id).card * ∑ Q ∈ rwD r n P6 id, rwCnt r n P id Q :=
          Nat.mul_le_mul_left _ hP6le
      _ = ∑ Q ∈ rwD r n P6 id, (rwD r n P id).card * rwCnt r n P id Q := by rw [mul_sum]
      _ ≤ ∑ _Q ∈ rwD r n P6 id, 2 * P.card := sum_le_sum hcntle
      _ = 2 * P.card * (rwD r n P6 id).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcompR : ((rwD r n P id).card : ℝ) * P6.card ≤ 2 * P.card * (rwD r n P6 id).card := by
    exact_mod_cast hcomp
  have hP6pos : (0 : ℝ) < P6.card := by exact_mod_cast hP6ne.card_pos
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hDpos : (0 : ℝ) < DΔ.card := by
    obtain ⟨p, hp⟩ := hP6ne
    exact_mod_cast card_pos.mpr ⟨osAnc r l (osAnc l n p), mem_image_of_mem _ (hP6Δ p hp)⟩
  have hX0 : 0 ≤ X := by
    by_contra h; push Not at h
    have h1 : X * DΔ.card / 2 ^ r < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hDpos) h2r
    have h0 : (0 : ℝ) ≤ ((DΔ.filter (fun q => osNear r (2 ^ a) q (osAnc r n T))).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hAr : (A.card : ℝ) ≤ X * DΔ.card / 2 ^ r :=
    (by exact_mod_cast card_le_card hAsub : (A.card : ℝ) ≤ _).trans hnear
  have hDr : (DΔ.card : ℝ) ≤ (rwD r n P id).card := by exact_mod_cast card_le_card hDsub
  have key : (A.card : ℝ) * 2 ^ r * P6.card ≤ 2 ^ μ * (rwD r n P6 id).card * P6.card := by
    have h1 : (A.card : ℝ) * 2 ^ r ≤ X * (rwD r n P id).card := by
      rw [le_div_iff₀ h2r] at hAr
      nlinarith
    calc (A.card : ℝ) * 2 ^ r * P6.card ≤ X * (rwD r n P id).card * P6.card := by gcongr
      _ = X * (((rwD r n P id).card : ℝ) * P6.card) := by ring
      _ ≤ X * (2 * P.card * (rwD r n P6 id).card) := by gcongr
      _ = X * (2 * P.card) * (rwD r n P6 id).card := by ring
      _ ≤ 2 ^ μ * P6.card * (rwD r n P6 id).card := by gcongr
      _ = 2 ^ μ * (rwD r n P6 id).card * P6.card := by ring
  have hfin : (A.card : ℝ) * 2 ^ r ≤ 2 ^ μ * (rwD r n P6 id).card := le_of_mul_le_mul_right key hP6pos
  unfold RWItem1
  exact_mod_cast hfin

end

end Kolmogorov.PointToSet
