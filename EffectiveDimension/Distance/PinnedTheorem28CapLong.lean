/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28ChordCutoff
import EffectiveDimension.Distance.PinnedTheorem28CapParameter
import EffectiveDimension.Distance.PinnedTheorem28Noninterference
import EffectiveDimension.Distance.PinnedTheorem28Growth
import EffectiveDimension.Distance.PinnedIntervals

namespace Kolmogorov.PointToSet

noncomputable section

private theorem capLong_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) r])

private theorem capLong_log_mono (r : ℕ) (a b : ℝ) (hab : a ≤ b) :
    pinned28Log a r ≤ pinned28Log b r :=
  add_le_add (mul_le_mul_of_nonneg_right hab (capLong_log_nonneg r)) hab

/-- The outer competitors whose annular index is at most half the fine
precision. The conclusion is the stronger bound eta*r + epsilon*r.
The coarse-ball crossing, rather than a lower-dimension bound at
half precision, supplies the advised baseline uniformly on this branch. -/
theorem pinned28CapLong_of_projection
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h : PinnedConditions d A x y) (h13 : StullProjectionUniform A x)
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (ε : ℚ) (hε : 0 < ε) (hεsmall : ε < 1/40) :
    ∃ N : ℕ, ∀ (r t : ℕ), N ≤ r → t + 1 < r →
      (d / 4) * (r : ℝ) - pinned28Log c₀ r ≤ (t : ℝ) →
      (d / 2) * (r : ℝ) < pinned28PointK A y (t + 1) →
      ∀ (z : PlanePoint) (hyz : y ≠ z) (hsmall : dist y z < 1)
        (hrz : dyadicRadius r ≤ dist y z),
        dist z y < stullRadius t → dist x z = dist x y →
        2 * pinnedChordDyadicPrecision y z hyz r hsmall hrz ≤ r →
        let η := pinned28CapParameter d ε r
        let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) r
        (η : ℝ) * (r : ℝ) + (ε : ℝ) * (r : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A z r σ : ℝ) := by
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  have hεs : (ε : ℝ) < 1 / 40 := by
    have hh : (ε : ℝ) < ((1 / 40 : ℚ) : ℝ) := Rat.cast_lt.mpr hεsmall
    norm_num at hh ⊢
    exact hh
  obtain ⟨k, C, _, hdir⟩ := pinned28ChordPrefix_of_C2 A x y h.1.1 h.1.2.2.1
  let B : ℕ := C + 16
  have hB : 0 < B := by dsimp [B]; omega
  obtain ⟨a, ha, N₁, hlong⟩ := pinned28LongChord_of_projection A x y h13 h.1.2.1 ε hε B hB
  obtain ⟨c, hc, N₂, hmix⟩ := pinned28AdvisedMixedNoninterference A x y h.1.2.2.2.2
  obtain ⟨g, hg, hgrow⟩ := pinned28ProfileRows_proved A y
  obtain ⟨p, hp, hprofile⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  let b := c + (k : ℝ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let E := a + 2 * b + g + p
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨N₃, hN₃⟩ := pinnedLemma31LogAbsorption_proved E E (ε : ℝ) hE hE hεr
  obtain ⟨N₄, hN₄⟩ := pinnedLemma31LogAbsorption_proved c₀ c₀ (1 / 8) hc₀ hc₀ (by norm_num)
  refine ⟨max (16*k) (max (2*N₁) (max N₂ (max N₃ N₄))), ?_⟩
  intro r t hr ht hscale hcross z hyz hsmall hrz hball heq hs η σ
  let s := pinnedChordDyadicPrecision y z hyz r hsmall hrz
  let R := r - s
  let T := s - k
  have hsr : s ≤ r := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).1
  have hts : t ≤ s := by
    by_contra! hbad
    have hRadius : dyadicRadius t ≤ dyadicRadius (s + 1) := dyadicRadius_antitone (by omega)
    have hAnn := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hrz).2.1
    rw [dist_comm z y] at hball
    change dist y z < dyadicRadius t at hball
    linarith only [hRadius, hAnn, hball]
  have hr0 : 0 < r := by omega
  obtain ⟨hη0, _, hηtop⟩ := pinned28CapParameter_bounds d ε r hd hεsmall hr0
  change 0 ≤ η at hη0
  change (η : ℝ) * (r : ℝ) ≤ _ at hηtop
  have hηr : (0 : ℝ) ≤ η := by exact_mod_cast hη0
  have h₀ := hN₄ r (by omega)
  change pinned28Log c₀ r ≤ (1 / 8) * (r : ℝ) at h₀
  have htmin : (r : ℝ) / 8 ≤ (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α := ℝ) r)
    linarith only [hscale, h₀, hmul]
  have htmin' : r ≤ 8 * t := by
    exact_mod_cast (show (r : ℝ) ≤ (↑(8 * t) : ℝ) by push_cast; linarith only [htmin])
  have hsmin : r ≤ 8 * s := by omega
  have hrk : 16 * k ≤ r := by omega
  have hk : k ≤ s := by omega
  have hRmin : N₁ ≤ R := by dsimp [R]; omega
  have hTR : T ≤ R := by dsimp [T, R]; omega
  have hRT' : R ≤ B * T := by
    have hRT16 : R ≤ 16 * T := by dsimp [R, T]; omega
    exact hRT16.trans (Nat.mul_le_mul_right _ (by dsimp [B]; omega))
  have hLogB : ∀ u : ℕ, u ≤ T →
      (u : ℝ) - (B : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        pinned28PointK (oracleJoin A (pointOracle x)) (pinnedChordDirection y z) u := by
    intro u hu
    have hCB : (C : ℝ) ≤ B := by exact_mod_cast (show C ≤ B by dsimp [B]; omega)
    have hmul := mul_le_mul_of_nonneg_right hCB (capLong_log_nonneg u)
    exact (by linarith only [hmul] : (u : ℝ) - (B : ℝ) * _ ≤ (u : ℝ) - (C : ℝ) * _).trans
      (hdir z hyz heq.symm r hsmall hrz u hu)
  have hRT : (r : ℝ) ≤ (R : ℝ) + (T : ℝ) + 2 * pinned28Log b r := by
    have hId : R + T + k = r := by dsimp [R, T]; omega
    have hId' : (R : ℝ) + (T : ℝ) + (k : ℝ) = (r : ℝ) := by exact_mod_cast hId
    have hbc : (k : ℝ) ≤ b := by dsimp [b]; linarith only [hc]
    have hlogn := mul_nonneg hb (capLong_log_nonneg r)
    unfold pinned28Log
    linarith only [hId', hbc, hlogn, Nat.cast_nonneg (α := ℝ) k]
  have hMix := hmix (η : ℝ) hηr R r (by omega) (Nat.sub_le _ _)
  have hLogMix := capLong_log_mono r c b (by dsimp [b]; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hMix' : pinned28PointK A x R - pinned28Log b r ≤
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y R r σ : ℝ) := by
    change _ ≤ (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y R r σ : ℝ) at hMix
    linarith only [hLogMix, hMix]
  have hLong := hlong z σ r T hyz heq.symm hsmall hrz hRmin hTR hRT' hLogB b hb hRT hMix'
  have hGrow := (hgrow r t (by omega)).1
  have hMono : pinned28PointK A y t ≤ pinned28PointK A y s :=
    pinnedDistancePrecisionProfile_monotone A y hts
  have hBase : (d / 2) * (r : ℝ) - pinned28Log g r ≤ pinned28PointK A y s := by
    linarith only [hcross, hGrow, hMono]
  have hProf := (abs_le.mp ((hprofile (η : ℝ) hηr r).2 s hsr)).1
  change -pinned28Log p r ≤ (advisedPrecisionComplexityNat 2 A y s σ : ℝ) -
    min ((η : ℝ) * (r : ℝ)) (pinned28PointK A y s) at hProf
  have hErr := hN₃ r (by omega)
  change pinned28Log E r ≤ (ε : ℝ) * (r : ℝ) at hErr
  have hLogE : pinned28Log E r = pinned28Log a r + 2 * pinned28Log b r +
      pinned28Log g r + pinned28Log p r := by dsimp [E, pinned28Log]; ring
  rw [hLogE] at hErr
  have hLogs : 0 ≤ pinned28Log g r := by
    unfold pinned28Log
    exact add_nonneg (mul_nonneg hg (capLong_log_nonneg r)) hg
  have hδ := mul_le_mul_of_nonneg_right (show 3 * (ε : ℝ) ≤ 1/2 by linarith only [hεs])
    (Nat.cast_nonneg (α := ℝ) r)
  rcases le_total ((η : ℝ) * (r : ℝ)) (pinned28PointK A y s) with hmin | hmin
  · rw [min_eq_left hmin] at hProf
    linarith only [hProf, hLong, hErr, hδ, hLogs]
  · rw [min_eq_right hmin] at hProf
    linarith only [hProf, hLong, hErr, hBase, hηtop,
      mul_nonneg hεr.le (Nat.cast_nonneg (α := ℝ) r)]

end

end Kolmogorov.PointToSet
