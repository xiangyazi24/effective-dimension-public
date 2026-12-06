/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullGappedWindows

/-!
# The printed point with all-zero copy words

Stull, arXiv:2102.00134v3, Section 5.2. The printed construction takes the
bits of a relatively random `y` on the fresh intervals `[h_{j-1}, floor(s h_j))`
and a word `z_j` of length `h_j - floor(s h_j)` on the copy intervals. The
all-zero word is the string `x_0` of the printed family `(*)`. This file
defines that point, shows its bit stream is an indexed block stream with all
copy lengths zero, and records the geometry of the scales.
-/

namespace Kolmogorov.PointToSet

open Classical in
/-- The bits of Stull's point with the all-zero word at every stage `j > 0`:
zero on each copy interval `[max (h_{j-1}) (floor(s h_j)), h_j)`, the bits of `u`
elsewhere. -/
noncomputable def gapZeroBits (s : ℝ) (h : ℕ → ℕ) (u : ℕ → Bool) (i : ℕ) : Bool :=
  if ∃ j, 0 < j ∧ h (j - 1) ≤ i ∧ Nat.floor (s * (h j : ℝ)) ≤ i ∧ i < h j then false else u i

theorem gapZeroBits_copy (s : ℝ) (h : ℕ → ℕ) (u : ℕ → Bool) (j i : ℕ) (hj : 0 < j)
    (h₀ : h (j - 1) ≤ i) (h₁ : Nat.floor (s * (h j : ℝ)) ≤ i) (h₂ : i < h j) :
    gapZeroBits s h u i = false := by
  classical
  have hex : ∃ j, 0 < j ∧ h (j - 1) ≤ i ∧ Nat.floor (s * (h j : ℝ)) ≤ i ∧ i < h j :=
    ⟨j, hj, h₀, h₁, h₂⟩
  unfold gapZeroBits
  simp only [hex, ↓reduceIte]

theorem gapZeroBits_fresh (s : ℝ) (hs : 0 ≤ s) (h : ℕ → ℕ) (hmono : StrictMono h)
    (u : ℕ → Bool) (j i : ℕ) (hj : 0 < j) (h₁ : h (j - 1) ≤ i)
    (h₂ : i < Nat.floor (s * (h j : ℝ))) : gapZeroBits s h u i = u i := by
  classical
  have hn : ¬∃ j, 0 < j ∧ h (j - 1) ≤ i ∧ Nat.floor (s * (h j : ℝ)) ≤ i ∧ i < h j := by
    rintro ⟨j', hj', hc₀, hc₁, hc₂⟩
    rcases Nat.lt_or_ge j' j with hlt | hge
    · have : h j' ≤ h (j - 1) := hmono.monotone (by omega)
      omega
    · have hfl : Nat.floor (s * (h j : ℝ)) ≤ Nat.floor (s * (h j' : ℝ)) := by
        apply Nat.floor_mono
        apply mul_le_mul_of_nonneg_left _ hs
        exact_mod_cast hmono.monotone hge
      omega
  unfold gapZeroBits
  simp only [hn, ↓reduceIte]

theorem gapZeroBits_initial (s : ℝ) (h : ℕ → ℕ) (hmono : StrictMono h) (u : ℕ → Bool)
    (i : ℕ) (hi : i < h 0) : gapZeroBits s h u i = u i := by
  classical
  have hn : ¬∃ j, 0 < j ∧ h (j - 1) ≤ i ∧ Nat.floor (s * (h j : ℝ)) ≤ i ∧ i < h j := by
    rintro ⟨j, hj, hc₀, -, -⟩
    have := hmono.monotone (Nat.zero_le (j - 1))
    omega
  unfold gapZeroBits
  simp only [hn, ↓reduceIte]

/-- The zero-continuation bits form an indexed block stream (with copy length
zero at every stage) on the tail of the scales beginning at `K ≥ 1`. -/
theorem gapZeroBits_stream (β s : ℝ) (hs : 0 < s) (h : ℕ → ℕ) (hmono : StrictMono h)
    (K : ℕ) (hK : 1 ≤ K) (rate : ℕ → ℚ)
    (hFixed : ∀ j, highDimensionIndexedCut rate (fun j => h (K + j)) j =
      Nat.floor (s * (h (K + j) : ℝ)))
    (hover : ∀ j, h (K + j) < Nat.floor (s * (h (K + (j + 1)) : ℝ)))
    (y u : ℕ → Bool) (hu₁ : ∀ i < h K, u i = gapZeroBits s h y i)
    (hu₂ : ∀ i, h K ≤ i → u i = y i) :
    IsIndexedReciprocalBlockStream β rate (fun j => h (K + j)) (fun _ => 0) u
      (gapZeroBits s h y) := by
  refine ⟨fun i hi => (hu₁ i hi).symm, ?_⟩
  intro j hj
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · intro i hi₁ hi₂
    rw [hFixed j] at hi₂
    have hi₁' : h (K + (j - 1)) ≤ i := hi₁
    have hge : h K ≤ i := (hmono.monotone (by omega : K ≤ K + (j - 1))).trans hi₁'
    rw [hu₂ i hge]
    have hKj : K + j - 1 = K + (j - 1) := by omega
    exact gapZeroBits_fresh s hs.le h hmono y (K + j) i (by omega) (by rw [hKj]; exact hi₁') hi₂
  · intro i hi₁ hi₂
    rw [hFixed j] at hi₁
    have hprev : h (K + j - 1) < Nat.floor (s * (h (K + j) : ℝ)) := by
      have := hover (j - 1)
      have e : j - 1 + 1 = j := by omega
      have e2 : K + (j - 1) = K + j - 1 := by omega
      rw [e, e2] at this
      exact this
    rw [gapZeroBits_copy s h y (K + j) i (by omega) (by omega) hi₁ hi₂]
    simp [reciprocalContinuationWord_zero]

private theorem two_pow_ge (n : ℕ) (hn : 20 ≤ n) : 1024 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have : 1024 ≤ 2 ^ n := by
        calc 1024 = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]
      omega

/-- Geometry of the printed scales for the cut `floor(h/1024)`: from some
index on the cuts are positive, interleave the scales and are square-large. -/
theorem stull2102_gapped_geometry (h : ℕ → ℕ) (hpow : ∀ j, 2 ^ (j + 1) ≤ h j) (J : ℕ)
    (hgrow : ∀ m ≥ J, 2 ^ h m ≤ h (m + 1)) :
    ∃ K : ℕ, J ≤ K ∧ 1 ≤ K ∧ ∀ j ≥ K,
      0 < h j / 1024 ∧ h j / 1024 < h j ∧ h j < h (j + 1) / 1024 ∧
        h j ≤ (h j / 1024) ^ 2 := by
  refine ⟨max J 21, le_max_left _ _, by omega, ?_⟩
  intro j hj
  have hj21 : 21 ≤ j := (le_max_right J 21).trans hj
  have hjJ : J ≤ j := (le_max_left J 21).trans hj
  have hbig : 2 ^ 22 ≤ h j := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hpow j)
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  rw [h22] at hbig
  have hnext := hgrow j hjJ
  have h20 : 20 ≤ h j := by omega
  have hp := two_pow_ge (h j) h20
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hq : 4096 ≤ h j / 1024 := by omega
  have hsq : 4096 * (h j / 1024) ≤ (h j / 1024) * (h j / 1024) := Nat.mul_le_mul_right _ hq
  rw [pow_two]
  omega

/-- The real cut `floor(s h)` for `s = 1/1024` is the natural quotient. -/
theorem gapped_floor_cut (n : ℕ) : Nat.floor ((1 / 1024 : ℝ) * (n : ℝ)) = n / 1024 := by
  rw [one_div, inv_mul_eq_div]
  exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 1024

end Kolmogorov.PointToSet
