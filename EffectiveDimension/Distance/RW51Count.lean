/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWProp44

/-!
# Ren–Wang, Lemma 5.1: counting tools and tubelets

Source: K. Ren, H. Wang, arXiv:2308.08819v3, §5 (Steps 4–5 and Lemma 5.2).

* `card_int_le_of_abs_mul_sub_lt`: integers `A` with `|A k − c| < L` number at most `2L/|k| + 1`.
* `abs_ediv_sub_ediv_le_one`: floor quotients of integers at distance `< K` differ by at most `1`.
* Tubelets: a pair `(𝐓, u)` of a level-`(n-j)` tube and a level-`j` cell in
  the coordinates of `𝐓`; `rwRow n j 𝐓 p` is the rescaled row of the square `p`.
* `card_tubelets_two_le`: the tubelets of bounded height containing two squares at distance `d ≥ 2(2c+1)` number
  `≤ (10c+6)(2R+2c+5)(2c+1) 2^{n-j}/d` (the count behind Lemma 5.2: `≈ 1/ρ` tubes through two points at
  distance `ρ`, after rescaling the `w`-square to the unit square).
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

/-- Integers `A` with `|A k − c| < L` number at most `2L/|k| + 1`. -/
theorem card_int_le_of_abs_mul_sub_lt {S : Finset ℤ} {k c L : ℤ} (hk : k ≠ 0) (hL : 0 ≤ L)
    (h : ∀ A ∈ S, |A * k - c| < L) : (S.card : ℝ) ≤ 2 * L / |(k : ℝ)| + 1 := by
  have hk' : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  set a0 := S.min' hne
  set a1 := S.max' hne
  have hsub : S ⊆ Icc a0 a1 := fun A hA => mem_Icc.mpr ⟨min'_le S A hA, le_max' S A hA⟩
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  have h0 := h a0 (min'_mem S hne)
  have h1 := h a1 (max'_mem S hne)
  have hle : a0 ≤ a1 := min'_le S _ (max'_mem S hne)
  have hdiff : (a1 - a0) * |k| < 2 * L := by
    rw [abs_lt] at h0 h1
    rcases le_or_gt 0 k with hk0 | hk0
    · rw [abs_of_nonneg hk0]
      have e : (a1 - a0) * k = a1 * k - a0 * k := by ring
      rw [e]; linarith
    · rw [abs_of_neg hk0]
      have e : (a1 - a0) * -k = a0 * k - a1 * k := by ring
      rw [e]; linarith
  have hcZ : (S.card : ℤ) ≤ a1 - a0 + 1 := by
    have h2 : (S.card : ℤ) ≤ ((a1 + 1 - a0).toNat : ℤ) := by exact_mod_cast hc
    rw [Int.toNat_of_nonneg (by omega)] at h2
    linarith
  have hcR : (S.card : ℝ) ≤ ((a1 - a0 : ℤ) : ℝ) + 1 := by exact_mod_cast hcZ
  have hdR : ((a1 - a0 : ℤ) : ℝ) * |(k : ℝ)| < 2 * L := by
    rw [← Int.cast_abs]; exact_mod_cast hdiff
  have : ((a1 - a0 : ℤ) : ℝ) < 2 * L / |(k : ℝ)| := by rw [lt_div_iff₀ hk']; exact hdR
  linarith

/-- Floor quotients of integers at distance `< K` differ by at most `1`. -/
theorem abs_ediv_sub_ediv_le_one {x y K : ℤ} (hK : 0 < K) (h : |x - y| < K) :
    |x / K - y / K| ≤ 1 := by
  have h1 := Int.ediv_mul_le x hK.ne'
  have h2 := Int.lt_ediv_add_one_mul_self x hK
  have h3 := Int.ediv_mul_le y hK.ne'
  have h4 := Int.lt_ediv_add_one_mul_self y hK
  rw [abs_lt] at h
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    have hc' : x / K + 2 ≤ y / K := by linarith
    have := mul_le_mul_of_nonneg_right hc' hK.le
    nlinarith
  · by_contra hc
    push Not at hc
    have hc' : y / K + 2 ≤ x / K := by linarith
    have := mul_le_mul_of_nonneg_right hc' hK.le
    nlinarith

/-- Ancestors of squares at distance `< 2^{n-r}` are adjacent (or equal). -/
theorem osAnc_adjacent {r n : ℕ} {p q : ℤ × ℤ} (h : osDist p q < 2 ^ (n - r)) :
    |(osAnc r n q).1 - (osAnc r n p).1| ≤ 1 ∧ |(osAnc r n q).2 - (osAnc r n p).2| ≤ 1 := by
  simp only [osAnc_eq]
  have hK : (0 : ℤ) < 2 ^ (n - r) := by positivity
  unfold osDist at h
  exact ⟨abs_ediv_sub_ediv_le_one hK ((le_max_left _ _).trans_lt h),
    abs_ediv_sub_ediv_le_one hK ((le_max_right _ _).trans_lt h)⟩

/-! ### Tubelets -/

/-- The rescaled row of the level-`n` square `p` in the strip of the level-`(n-j)` tube `B`. -/
def rwRow (n j : ℕ) (B p : ℤ × ℤ) : ℤ :=
  (p.2 * 2 ^ (n - j) - B.1 * p.1 - B.2 * 2 ^ n) / 2 ^ (n - j)

/-- The square `p` lies in the `c`-thickened tubelet `τ = (𝐓, u)`: same level-`j` column, rescaled row within
`c` of `u₂`. -/
def rwInTubelet (n j c : ℕ) (τ : (ℤ × ℤ) × (ℤ × ℤ)) (p : ℤ × ℤ) : Prop :=
  p.1 / 2 ^ (n - j) = τ.2.1 ∧ |rwRow n j τ.1 p - τ.2.2| ≤ c

instance (n j c : ℕ) (τ : (ℤ × ℤ) × (ℤ × ℤ)) (p : ℤ × ℤ) : Decidable (rwInTubelet n j c τ p) := by
  unfold rwInTubelet; infer_instance

/-- An admissible tubelet: the strip has slope in `[-1, 1)` and the rescaled row is in the range met by
level-`j` tubes `(α, β)` with `0 ≤ α, β < 2^j` over `[0, 1)` (up to `R`). -/
def RWTubeletOK (n j R : ℕ) (τ : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  OSSlopeOK (n - j) τ.1 ∧ -(R : ℤ) ≤ τ.2.2 ∧ τ.2.2 ≤ 2 * 2 ^ j + R

theorem rwRow_eq {n j : ℕ} (hjn : j ≤ n) (B p : ℤ × ℤ) :
    rwRow n j B p = (p.2 * 2 ^ (n - j) - B.1 * p.1) / 2 ^ (n - j) - B.2 * 2 ^ j := by
  unfold rwRow
  have hM : (2 : ℤ) ^ (n - j) ≠ 0 := by positivity
  have e : p.2 * 2 ^ (n - j) - B.1 * p.1 - B.2 * 2 ^ n =
      (p.2 * 2 ^ (n - j) - B.1 * p.1) + (-(B.2 * 2 ^ j)) * 2 ^ (n - j) := by
    rw [show (2 : ℤ) ^ n = 2 ^ j * 2 ^ (n - j) by rw [← pow_add]; congr 1; omega]; ring
  rw [e, Int.add_mul_ediv_right _ _ hM]; ring

/-- Rows within `2c`: the strip slope `B₁` nearly matches the direction from `q` to `p`. -/
theorem rwRow_close {n j : ℕ} {c : ℤ} (B p q : ℤ × ℤ) (h : |rwRow n j B p - rwRow n j B q| ≤ 2 * c) :
    |(p.2 - q.2) * 2 ^ (n - j) - B.1 * (p.1 - q.1)| < (2 * c + 1) * 2 ^ (n - j) := by
  set M : ℤ := 2 ^ (n - j)
  have hM : 0 < M := by positivity
  set Xp := p.2 * M - B.1 * p.1 - B.2 * 2 ^ n
  set Xq := q.2 * M - B.1 * q.1 - B.2 * 2 ^ n
  have hp1 := Int.ediv_mul_le Xp hM.ne'
  have hp2 := Int.lt_ediv_add_one_mul_self Xp hM
  have hq1 := Int.ediv_mul_le Xq hM.ne'
  have hq2 := Int.lt_ediv_add_one_mul_self Xq hM
  have e : (p.2 - q.2) * M - B.1 * (p.1 - q.1) = Xp - Xq := by simp only [Xp, Xq]; ring
  rw [e]
  have hr : rwRow n j B p = Xp / M := rfl
  have hr' : rwRow n j B q = Xq / M := rfl
  rw [hr, hr', abs_le] at h
  rw [abs_lt]
  constructor
  · have := mul_le_mul_of_nonneg_right (show Xq / M - Xp / M ≤ 2 * c by linarith) hM.le
    nlinarith
  · have := mul_le_mul_of_nonneg_right (show Xp / M - Xq / M ≤ 2 * c by linarith) hM.le
    nlinarith

/-- **Tubelets through two squares.** -/
theorem card_tubelets_two_le {n j c R : ℕ} (hjn : j ≤ n) {p q : ℤ × ℤ}
    (hd : 2 * (2 * (c : ℤ) + 1) ≤ osDist p q) (U : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hU : ∀ τ ∈ U, RWTubeletOK n j R τ) :
    ((U.filter fun τ => rwInTubelet n j c τ p ∧ rwInTubelet n j c τ q).card : ℝ) ≤
      (10 * c + 6) * (2 * R + 2 * c + 5) * (2 * c + 1) * 2 ^ (n - j) / osDist p q := by
  classical
  set F := U.filter fun τ => rwInTubelet n j c τ p ∧ rwInTubelet n j c τ q with hF
  set M : ℤ := 2 ^ (n - j) with hM
  have hM0 : 0 < M := by positivity
  have hMR : ((M : ℤ) : ℝ) = 2 ^ (n - j) := by rw [hM]; push_cast; ring
  set d := osDist p q with hd'
  have hd0 : (0 : ℤ) < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hmemF : ∀ τ ∈ F, RWTubeletOK n j R τ ∧ rwInTubelet n j c τ p ∧ rwInTubelet n j c τ q :=
    fun τ hτ => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hτ
      exact ⟨hU τ h1, h2⟩
  -- fibres over the slope of the strip
  have hfib : ∀ A ∈ F.image (fun τ => τ.1.1),
      (F.filter fun τ => τ.1.1 = A).card ≤ (2 * R + 2 * c + 5) * (2 * c + 1) := by
    intro A _
    set G := F.filter fun τ => τ.1.1 = A with hG
    have hmemG : ∀ τ ∈ G, τ.1.1 = A ∧ RWTubeletOK n j R τ ∧ rwInTubelet n j c τ p ∧
        rwInTubelet n j c τ q := fun τ hτ => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hτ
      exact ⟨h2, hmemF τ h1⟩
    have hfib2 : ∀ B ∈ G.image (fun τ => τ.1.2), (G.filter fun τ => τ.1.2 = B).card ≤ 2 * c + 1 := by
      intro B _
      set r := rwRow n j (A, B) p
      have hle : (G.filter fun τ => τ.1.2 = B).card ≤ (Icc (r - c) (r + c)).card := by
        refine card_le_card_of_injOn (fun τ => τ.2.2) ?_ ?_
        · intro τ hτ
          obtain ⟨hτG, hB⟩ := mem_filter.mp hτ
          obtain ⟨hA, -, ⟨-, hrow⟩, -⟩ := hmemG τ hτG
          have e : τ.1 = (A, B) := Prod.ext hA hB
          rw [e] at hrow
          rw [coe_Icc, Set.mem_Icc]
          rw [abs_le] at hrow
          constructor <;> linarith
        · intro τ hτ τ' hτ' h
          obtain ⟨hτG, hB⟩ := mem_filter.mp hτ
          obtain ⟨hτG', hB'⟩ := mem_filter.mp hτ'
          obtain ⟨hA, -, ⟨hc1, -⟩, -⟩ := hmemG τ hτG
          obtain ⟨hA', -, ⟨hc1', -⟩, -⟩ := hmemG τ' hτG'
          exact Prod.ext (Prod.ext (hA.trans hA'.symm) (hB.trans hB'.symm))
            (Prod.ext (hc1.symm.trans hc1') h)
      rw [Int.card_Icc] at hle
      omega
    have hB : (G.image fun τ => τ.1.2).card ≤ 2 * R + 2 * c + 5 := by
      set Y := (p.2 * M - A * p.1) / M
      have h2j : (0 : ℤ) < 2 ^ j := by positivity
      have hbd : ∀ B ∈ G.image (fun τ => τ.1.2),
          |B * 2 ^ j - (Y - 2 ^ j)| < 2 ^ j + R + c + 1 := by
        intro B hBm
        obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hBm
        obtain ⟨hA, ⟨-, hR1, hR2⟩, ⟨-, hrow⟩, -⟩ := hmemG τ hτ
        have e : rwRow n j τ.1 p = Y - τ.1.2 * 2 ^ j := by
          rw [rwRow_eq hjn, hA]
        rw [e, abs_le] at hrow
        rw [abs_lt]; constructor <;> linarith
      have h := card_int_le_of_abs_mul_sub_lt (S := G.image fun τ => τ.1.2) h2j.ne'
        (by positivity) hbd
      have h2jR : (1 : ℝ) ≤ |((2 ^ j : ℤ) : ℝ)| := by
        push_cast; rw [abs_of_pos (by positivity)]; exact one_le_pow₀ (by norm_num)
      have hR : (G.image fun τ => τ.1.2).card ≤ (2 * R + 2 * c + 5 : ℝ) := by
        refine h.trans ?_
        have e2 : (((2 ^ j + R + c + 1 : ℤ) : ℝ)) = 2 ^ j + R + c + 1 := by push_cast; ring
        rw [e2]
        have hpos : (0 : ℝ) < |((2 ^ j : ℤ) : ℝ)| := by positivity
        have habs : |((2 ^ j : ℤ) : ℝ)| = 2 ^ j := by push_cast; exact abs_of_pos (by positivity)
        rw [habs]
        have h2 : (0 : ℝ) < 2 ^ j := by positivity
        rw [div_add_one h2.ne', div_le_iff₀ h2]
        have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      exact_mod_cast hR
    calc G.card ≤ (2 * c + 1) * (G.image fun τ => τ.1.2).card := card_le_mul_card_image G _ hfib2
      _ ≤ (2 * c + 1) * (2 * R + 2 * c + 5) := Nat.mul_le_mul_left _ hB
      _ = _ := by ring
  -- the slopes of the strips
  have hA : ((F.image fun τ => τ.1.1).card : ℝ) ≤ (10 * c + 6) * 2 ^ (n - j) / d := by
    rcases (F.image fun τ => τ.1.1).eq_empty_or_nonempty with he | hne
    · rw [he, card_empty, Nat.cast_zero]; positivity
    obtain ⟨A0, hA0⟩ := hne
    obtain ⟨τ0, hτ0, rfl⟩ := mem_image.mp hA0
    obtain ⟨⟨⟨hs1, hs2⟩, -, -⟩, ⟨hcp, hrp⟩, ⟨hcq, hrq⟩⟩ := hmemF τ0 hτ0
    set E : ℤ := 2 * c + 1 with hE
    have hcol : |p.1 - q.1| < M := abs_sub_lt_of_ediv_eq hM0 (hcp.trans hcq.symm)
    have hclose : ∀ τ ∈ F, |(p.2 - q.2) * M - τ.1.1 * (p.1 - q.1)| < E * M := by
      intro τ hτ
      obtain ⟨-, ⟨-, hr1⟩, ⟨-, hr2⟩⟩ := hmemF τ hτ
      refine rwRow_close (n := n) (j := j) (c := c) τ.1 p q ?_
      rw [abs_le] at hr1 hr2 ⊢; constructor <;> linarith
    have h0 := hclose τ0 hτ0
    have hAabs : |τ0.1.1| ≤ M := by rw [abs_le]; constructor <;> linarith
    have hprod : |τ0.1.1 * (p.1 - q.1)| ≤ M * |p.1 - q.1| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hAabs (abs_nonneg _)
    have hd2M : |p.2 - q.2| * M < (|p.1 - q.1| + E) * M := by
      have : |(p.2 - q.2) * M| ≤ |(p.2 - q.2) * M - τ0.1.1 * (p.1 - q.1)| +
          |τ0.1.1 * (p.1 - q.1)| := by
        have := abs_add_le ((p.2 - q.2) * M - τ0.1.1 * (p.1 - q.1)) (τ0.1.1 * (p.1 - q.1))
        rwa [sub_add_cancel] at this
      rw [abs_mul, abs_of_pos hM0] at this
      nlinarith
    have hd2 : |p.2 - q.2| < |p.1 - q.1| + E := lt_of_mul_lt_mul_right hd2M hM0.le
    have hdmax : d = max |q.1 - p.1| |q.2 - p.2| := rfl
    rw [abs_sub_comm q.1, abs_sub_comm q.2] at hdmax
    have hd1 : d ≤ 2 * |p.1 - q.1| := by
      rcases le_total |p.1 - q.1| |p.2 - q.2| with hh | hh
      · rw [max_eq_right hh] at hdmax; omega
      · rw [max_eq_left hh] at hdmax; omega
    have hdM : d < M + E := by
      rcases le_total |p.1 - q.1| |p.2 - q.2| with hh | hh
      · rw [max_eq_right hh] at hdmax; omega
      · rw [max_eq_left hh] at hdmax; omega
    have hs0 : p.1 - q.1 ≠ 0 := by
      intro h; rw [h, abs_zero] at hd1; omega
    have hcnt := card_int_le_of_abs_mul_sub_lt (S := F.image fun τ => τ.1.1) (k := p.1 - q.1)
      (c := (p.2 - q.2) * M) (L := E * M) hs0 (by positivity) (by
        intro A hAm
        obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hAm
        rw [abs_sub_comm]; exact hclose τ hτ)
    refine hcnt.trans ?_
    have hsR : (d : ℝ) ≤ 2 * |((p.1 - q.1 : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hd1
    have hdMR : (d : ℝ) < M + E := by exact_mod_cast hdM
    have hER : ((E : ℤ) : ℝ) = 2 * c + 1 := by rw [hE]; push_cast; ring
    rw [hMR] at hdMR
    push_cast at hdMR ⊢
    rw [hER] at hdMR ⊢
    rw [hMR]
    have hspos : (0 : ℝ) < |((p.1 : ℝ) - q.1)| := by
      rw [abs_pos]; exact_mod_cast hs0
    have hM1 : (1 : ℝ) ≤ 2 ^ (n - j) := one_le_pow₀ (by norm_num)
    have hEM : (0 : ℝ) ≤ (2 * c + 1) * 2 ^ (n - j) := by positivity
    have hcR : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have k1 : 2 * ((2 * c + 1) * 2 ^ (n - j)) / |((p.1 : ℝ) - q.1)| ≤
        4 * ((2 * c + 1) * 2 ^ (n - j)) / d := by
      rw [div_le_div_iff₀ hspos hdR]
      push_cast at hsR
      nlinarith
    have k2 : (1 : ℝ) ≤ (2 * c + 2) * 2 ^ (n - j) / d := by
      rw [le_div_iff₀ hdR]; nlinarith
    calc 2 * ((2 * c + 1) * 2 ^ (n - j)) / |((p.1 : ℝ) - q.1)| + 1
        ≤ 4 * ((2 * c + 1) * 2 ^ (n - j)) / d + (2 * c + 2) * 2 ^ (n - j) / d := add_le_add k1 k2
      _ = (10 * c + 6) * 2 ^ (n - j) / d := by ring
  have hmain : F.card ≤ (2 * R + 2 * c + 5) * (2 * c + 1) * (F.image fun τ => τ.1.1).card :=
    card_le_mul_card_image F _ hfib
  have hmainR : (F.card : ℝ) ≤ ((2 * R + 2 * c + 5) * (2 * c + 1) : ℝ) *
      (F.image fun τ => τ.1.1).card := by exact_mod_cast hmain
  refine hmainR.trans ?_
  have h0 : (0 : ℝ) ≤ (2 * R + 2 * c + 5) * (2 * c + 1) := by positivity
  calc ((2 * R + 2 * c + 5) * (2 * c + 1) : ℝ) * (F.image fun τ => τ.1.1).card
      ≤ (2 * R + 2 * c + 5) * (2 * c + 1) * ((10 * c + 6) * 2 ^ (n - j) / d) :=
        mul_le_mul_of_nonneg_left hA h0
    _ = _ := by ring

end

end Kolmogorov.PointToSet
