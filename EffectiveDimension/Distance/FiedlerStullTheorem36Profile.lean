/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Fiedler–Stull (2309.11701), Theorem 36: yellow intervals

For a nondecreasing precision profile with eventual slope bound two, we select a
doubling yellow interval with a small deficit at its left endpoint. When
`D ≤ 4/3`, the left endpoint minimises the excess profile on a tail. When
`D > 4/3`, it is the last crossing of a level below the excess at a high
precision.
-/

namespace Kolmogorov.PointToSet

/-- A profile with eventual normalised value bounded below by `d > 1`
attains a minimum of its excess over slope one on every tail. -/
private theorem fiedlerStull_excess_tail_min
    {F : ℕ → ℝ} {d : ℝ} (hd : 1 < d)
    (hlower : ∀ᶠ r : ℕ in Filter.atTop, d * (r : ℝ) ≤ F r) (N : ℕ) :
    ∃ a : ℕ, N ≤ a ∧ 0 ≤ F a - (a : ℝ) ∧
      ∀ j : ℕ, a ≤ j → F a - (a : ℝ) ≤ F j - (j : ℝ) := by
  let φ (j : ℕ) := F j - (j : ℝ)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hlower
  let L := max N M
  have hML : M ≤ L := le_max_right _ _
  have hφlower {j : ℕ} (hj : L ≤ j) : (d - 1) * (j : ℝ) ≤ φ j := by
    have h := hM j (hML.trans hj)
    dsimp [φ]
    linarith only [h]
  have hd' : 0 < d - 1 := sub_pos.mpr hd
  obtain ⟨K, hK⟩ := exists_nat_ge (φ L / (d - 1))
  have hK' := (div_le_iff₀ hd').mp hK
  let U := max L K
  have hLU : L ≤ U := le_max_left _ _
  obtain ⟨a, ha, hmin⟩ := (Finset.Icc L U).exists_min_image φ
    ⟨L, Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩⟩
  have hLa := (Finset.mem_Icc.mp ha).1
  have ha₀ : 0 ≤ φ a := (mul_nonneg hd'.le (Nat.cast_nonneg a)).trans (hφlower hLa)
  refine ⟨a, (le_max_left N M).trans hLa, ha₀, ?_⟩
  intro j haj
  by_cases hj : j ≤ U
  · exact hmin j (Finset.mem_Icc.mpr ⟨hLa.trans haj, hj⟩)
  · have hKj : K ≤ j := (le_max_right L K).trans (le_of_not_ge hj)
    have hKj' : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hKj
    calc
      φ a ≤ φ L := hmin L (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩)
      _ ≤ (K : ℝ) * (d - 1) := hK'
      _ ≤ (j : ℝ) * (d - 1) := mul_le_mul_of_nonneg_right hKj' hd'.le
      _ ≤ φ j := by rw [mul_comm]; exact hφlower (hLa.trans haj)

/-- Select a yellow interval by taking the last crossing of the excess level
`F r - 4*r/3` and extending up to the smaller of `2*a` and `r + r/3`. -/
private theorem fiedlerStull_yellow_profile_large
    {F : ℕ → ℝ} {D : ℝ} (hDlow : 4 / 3 < D) (hD : D ≤ 2) (hmono : Monotone F)
    (hnear : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ (D - δ) * (r : ℝ) ≤ F r)
    (hgrowth : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℕ in Filter.atTop,
      ∀ a : ℕ, a ≤ r → F r - F a ≤ 2 * ((r : ℝ) - (a : ℝ)) + δ * (r : ℝ))
    {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ a ≤ b ∧ b ≤ 2 * a ∧
      (∀ j : ℕ, a ≤ j → j ≤ b → F a - (a : ℝ) ≤ F j - (j : ℝ)) ∧
      2 * (a : ℝ) - F a ≤ (3 / 4 * (2 - D) + η) * (b : ℝ) := by
  classical
  let φ (j : ℕ) := F j - (j : ℝ)
  let g := D - 4 / 3
  let C := 3 / 4 * (2 - D)
  have hg : 0 < g := sub_pos.mpr hDlow
  have hg' : g ≤ 2 / 3 := by dsimp [g]; linarith only [hD]
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sub_nonneg.mpr hD)
  have hC' : C ≤ 1 := by dsimp [C]; linarith only [hDlow]
  let δ := min (g / 8) (η / 10)
  have hδ : 0 < δ := lt_min (div_pos hg (by norm_num)) (div_pos hη (by norm_num))
  have hδg : δ ≤ g / 8 := min_le_left _ _
  have hδη : δ ≤ η / 10 := min_le_right _ _
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hgrowth δ hδ)
  let L := max N M
  obtain ⟨K, hK⟩ := exists_nat_ge (max 1 (φ L) / δ)
  obtain ⟨r, hr, hrnear⟩ := hnear δ hδ (max (L + 1) K)
  have hrL : L < r := by have := (le_max_left (L + 1) K).trans hr; omega
  have hKrc : (K : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (le_max_right (L + 1) K).trans hr
  have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hscale : max 1 (φ L) ≤ δ * (r : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hK.trans hKrc)
  have hδr : 1 ≤ δ * (r : ℝ) := (le_max_left _ _).trans hscale
  have hgr : 8 * (δ * (r : ℝ)) ≤ g * (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hδg hr₀
    linarith only [h]
  have hηr : 10 * (δ * (r : ℝ)) ≤ η * (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hδη hr₀
    linarith only [h]
  let T := φ r - (r : ℝ) / 3
  have hT : g * (r : ℝ) - δ * (r : ℝ) ≤ T := by
    dsimp [g, T, φ]
    linarith only [hrnear]
  let P (j : ℕ) := L ≤ j ∧ φ j ≤ T
  have hPL : P L := by
    have hφL := (le_max_right (1 : ℝ) (φ L)).trans hscale
    exact ⟨le_rfl, by linarith only [hφL, hT, hgr, hδr]⟩
  let a := Nat.findGreatest P r
  have haP : P a := Nat.findGreatest_spec hrL.le hPL
  have har : a ≤ r := Nat.findGreatest_le _
  have haLt : a < r := by
    refine lt_of_le_of_ne har ?_
    intro heq
    have haT := haP.2
    rw [heq] at haT
    change φ r ≤ φ r - (r : ℝ) / 3 at haT
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    linarith only [haT, hrpos]
  have hlast {j : ℕ} (haj : a < j) (hjr : j ≤ r) : T < φ j := by
    refine lt_of_not_ge (fun hj => ?_)
    have hjP : P j := ⟨haP.1.trans haj.le, hj⟩
    exact (not_le_of_gt haj) (Nat.le_findGreatest hjr hjP)
  have hMar : M ≤ a := (le_max_right N M).trans haP.1
  have hstep := hM (a + 1) (by omega) a (by omega)
  have hstep' : φ (a + 1) ≤ φ a + 1 + δ * (r : ℝ) := by
    have hacast : ((a + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show a + 1 ≤ r by omega)
    have h := mul_le_mul_of_nonneg_left hacast hδ.le
    dsimp [φ]
    push_cast at hstep h ⊢
    linarith only [hstep, h]
  have hφa : g * (r : ℝ) - 3 * (δ * (r : ℝ)) ≤ φ a := by
    have h := hlast (show a < a + 1 by omega) (show a + 1 ≤ r by omega)
    linarith only [h, hstep', hT, hδr]
  have hslope := hM r (hMar.trans har) a har
  have haT := haP.2
  change φ a ≤ φ r - (r : ℝ) / 3 at haT
  have hasize : (a : ℝ) ≤ (2 / 3 : ℝ) * (r : ℝ) + δ * (r : ℝ) := by
    dsimp [φ] at haT
    linarith only [haT, hslope]
  let B := r + r / 3
  have hBr : r ≤ B := by dsimp [B]; omega
  have hBup : (B : ℝ) ≤ (4 / 3 : ℝ) * (r : ℝ) := by
    have h : (3 : ℝ) * ((r / 3 : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show 3 * (r / 3) ≤ r by omega)
    dsimp [B]
    push_cast
    linarith only [h]
  have hBdown : (4 / 3 : ℝ) * (r : ℝ) - 1 ≤ (B : ℝ) := by
    have h : (r : ℝ) ≤ 3 * ((r / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show r ≤ 3 * (r / 3) + 2 by omega)
    dsimp [B]
    push_cast
    linarith only [h]
  let b := min (2 * a) B
  refine ⟨a, b, (le_max_left N M).trans haP.1, le_min (by omega) (har.trans hBr),
    min_le_left _ _, ?_, ?_⟩
  · intro j haj hjb
    change φ a ≤ φ j
    rcases eq_or_lt_of_le haj with rfl | haj'
    · exact le_rfl
    by_cases hjr : j ≤ r
    · exact haP.2.trans (hlast haj' hjr).le
    · have hjB : j ≤ B := hjb.trans (min_le_right _ _)
      have hjBc : (j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hjB
      have h := hmono (le_of_not_ge hjr)
      dsimp [φ] at haT ⊢
      linarith only [h, haT, hjBc, hBup]
  · rw [show 2 * (a : ℝ) - F a = (a : ℝ) - φ a by dsimp [φ]; ring]
    change (a : ℝ) - φ a ≤ (C + η) * (b : ℝ)
    dsimp only [b]
    by_cases hb : 2 * a ≤ B
    · rw [min_eq_left hb, Nat.cast_mul, Nat.cast_ofNat]
      let q := (3 / 2 : ℝ) * g - 2 * η
      have hq : q * (a : ℝ) ≤ φ a := by
        by_cases hq₀ : 0 ≤ q
        · have hq₁ : q ≤ 1 := by dsimp [q]; linarith only [hg', hη]
          have hqa := mul_le_mul_of_nonneg_left hasize hq₀
          have hqδ := mul_le_mul_of_nonneg_right hq₁ (mul_nonneg hδ.le hr₀)
          have hqeq : (2 / 3 : ℝ) * q = g - (4 / 3) * η := by dsimp [q]; ring
          have hqexpand :
              q * ((2 / 3 : ℝ) * (r : ℝ) + δ * (r : ℝ)) =
                g * (r : ℝ) - (4 / 3) * (η * (r : ℝ)) + q * (δ * (r : ℝ)) := by
            calc
              _ = ((2 / 3 : ℝ) * q) * (r : ℝ) + q * (δ * (r : ℝ)) := by ring
              _ = _ := by rw [hqeq]; ring
          rw [hqexpand] at hqa
          linarith only [hqa, hqδ, hηr, hδr, hφa]
        · have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq₀) (Nat.cast_nonneg a)
          linarith only [hz, hgr, hφa, hδr]
      have hcoef : q = 1 - 2 * (C + η) := by dsimp [q, g, C]; ring
      rw [hcoef] at hq
      linarith only [hq]
    · rw [min_eq_right (le_of_not_ge hb)]
      have hBrc : (r : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBr
      have hCfloor := mul_le_mul_of_nonneg_left hBdown hC
      have hηfloor := mul_le_mul_of_nonneg_left hBrc hη.le
      have hCexpand :
          C * ((4 / 3 : ℝ) * (r : ℝ) - 1) = (2 - D) * (r : ℝ) - C := by
        dsimp [C]
        ring
      rw [hCexpand] at hCfloor
      have hdeficit : (a : ℝ) - φ a ≤ (2 - D) * (r : ℝ) + 4 * (δ * (r : ℝ)) := by
        dsimp [g] at hφa
        linarith only [hφa, hasize]
      linarith only [hCfloor, hηfloor, hdeficit, hC', hδr, hηr]

/-- At arbitrarily high precisions, a doubling yellow interval attains the
deficit bound needed for Fiedler–Stull's Theorem 36. -/
theorem fiedlerStull_theorem36_yellow_profile
    {F : ℕ → ℝ} {d D : ℝ} (hd : 1 < d) (hD : D ≤ 2) (hmono : Monotone F)
    (hlower : ∀ᶠ r : ℕ in Filter.atTop, d * (r : ℝ) ≤ F r)
    (hnear : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ (D - δ) * (r : ℝ) ≤ F r)
    (hgrowth : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℕ in Filter.atTop,
      ∀ a : ℕ, a ≤ r → F r - F a ≤ 2 * ((r : ℝ) - (a : ℝ)) + δ * (r : ℝ))
    {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ a ≤ b ∧ b ≤ 2 * a ∧
      (∀ j : ℕ, a ≤ j → j ≤ b → F a - (a : ℝ) ≤ F j - (j : ℝ)) ∧
      2 * (a : ℝ) - F a ≤ (3 / 4 * (2 - D) + η) * (b : ℝ) := by
  by_cases hsmall : D ≤ 4 / 3
  · obtain ⟨a, haN, hφa, hmin⟩ := fiedlerStull_excess_tail_min hd hlower N
    refine ⟨a, 2 * a, haN, by omega, le_rfl, fun j haj _ => hmin j haj, ?_⟩
    have hcoef : (1 : ℝ) / 2 ≤ 3 / 4 * (2 - D) + η := by
      linarith only [hsmall, hη]
    have h := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (2 * a))
    push_cast at h ⊢
    linarith only [h, hφa]
  · exact fiedlerStull_yellow_profile_large (lt_of_not_ge hsmall) hD hmono hnear hgrowth hη N

end Kolmogorov.PointToSet
