/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedAngularRefinement
import EffectiveDimension.Distance.PinnedTheorem28CapOuter
import EffectiveDimension.Distance.PinnedTheorem28CapLong
import EffectiveDimension.Distance.PinnedTheorem28CapShort

namespace Kolmogorov.PointToSet

noncomputable section

/-- Assemble both annular branches for the exact outer competitor
row. The only hypotheses beyond C1--C5 are the direction-uniform
projection row and the explicitly named finite short-chord steps. -/
theorem pinned28CapOuterSeparation_of_chordRows
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h : PinnedConditions d A x y) (h13 : StullProjectionUniform A x)
    (hC5 : Pinned28MixedC5 A x y) (hShort : Pinned28ShortChordCoding A x y) :
    Pinned28CapOuterSeparation d A x y := by
  intro c₀ hc₀ ε hε hεsmall
  obtain ⟨N₁, hLong⟩ := pinned28CapLong_of_projection d A x y hd h h13 c₀ hc₀ ε hε hεsmall
  obtain ⟨N₂, hShort'⟩ := pinned28CapShort_of_coding d A x y hd h.1.2.2.2.1 hC5 hShort ε hε hεsmall
  refine ⟨max N₁ N₂, ?_⟩
  intro r t hr ht hscale _hcross0 hcross1 z hzy hball heq hdepth _hnear η σ
  have hyz : y ≠ z := hzy.symm
  have hs : dist y z < 1 := by
    rw [dist_comm]
    have ht' : stullRadius t ≤ 1 := by
      change dyadicRadius t ≤ 1
      simpa [dyadicRadius] using dyadicRadius_antitone (Nat.zero_le t)
    exact hball.trans_le ht'
  have hrz : dyadicRadius r ≤ dist y z := by
    by_contra! hbad
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (dist_pos.mpr hyz) hbad
    rw [dist_comm z y] at hdepth
    linarith only [hlog, hdepth, neg_logb_dyadicRadius r]
  let s := pinnedChordDyadicPrecision y z hyz r hs hrz
  by_cases hlong : 2*s ≤ r
  · have hl := hLong r t ((le_max_left _ _).trans hr) ht hscale hcross1
      z hyz hs hrz hball heq hlong
    change (η : ℝ) * (r : ℝ) + (ε : ℝ) * (r : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A z r σ : ℝ) at hl
    have hm := min_le_left ((ε : ℝ) * (r : ℝ))
      ((r : ℝ) + Real.logb 2 (dist z y) - (ε : ℝ) * (r : ℝ))
    linarith only [hl, hm]
  · exact hShort' r ((le_max_right _ _).trans hr) z hyz hs hrz heq (by omega)

/-- The two exact residual premises for the cap outer separation:
the native direction-uniform projection row and the finite-advice
short-chord code. Mixed C5 is proved from the original diagonal C5. -/
theorem pinned28CapOuterSeparation_of_projection_and_shortCoding
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h : PinnedConditions d A x y) (h13 : StullProjectionUniform A x)
    (hShort : Pinned28ShortChordCoding A x y) :
    Pinned28CapOuterSeparation d A x y :=
  pinned28CapOuterSeparation_of_chordRows d A x y hd h h13
    (pinnedConditionC5_mixed_lower h.radialDirection_unit h.2) hShort

end

end Kolmogorov.PointToSet
