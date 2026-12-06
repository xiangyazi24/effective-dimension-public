/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28CapCoding
import EffectiveDimension.Distance.PinnedTheorem28CapData

namespace Kolmogorov.PointToSet

noncomputable section

/-- The exact all-competitor row needed from the short- and long-chord
arguments at every sufficiently fine qualifying crossing. The cap and
the advice are selected by the same rational rounding at every crossing. -/
def Pinned28CapSeparation (d : ℝ) (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∀ c₀ : ℝ, 0 ≤ c₀ → ∀ ε : ℚ, 0 < ε → ε < 1 / 40 → ∃ N : ℕ,
    ∀ r t : ℕ, N ≤ r → t + 1 < r →
      (d / 4) * (r : ℝ) - pinned28Log c₀ r ≤ (t : ℝ) →
      pinned28PointK A y t ≤ (d / 2) * (r : ℝ) →
      (d / 2) * (r : ℝ) < pinned28PointK A y (t + 1) →
      let η := pinned28CapParameter d ε r
      StullCircleSeparation A x y r t ε η
        (advisedCapAdvice 2 (by decide) A y (η : ℝ) r)

private theorem capSeparationLog_mono {c c' : ℝ} (h : c ≤ c') (r : ℕ) :
    pinned28Log c r ≤ pinned28Log c' r := by
  have hl := Real.logb_nonneg (b := 2) (by norm_num)
    (show 1 ≤ (r : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) r])
  unfold pinned28Log
  exact add_le_add (mul_le_mul_of_nonneg_right h hl) h

/-- The certificate consumes no separate parameter coding, cap upper
bound, or retention assumption: C3 and C4 supply these for the same
rounded cap that the circle-competitor row uses. -/
theorem pinned28CapCertificate_of_separation
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint) (hd : 1 < d)
    (h3 : PinnedConditionC3 d A y) (h4 : PinnedConditionC4 A x y)
    (hsep : Pinned28CapSeparation d A x y) :
    Pinned28CapCertificate d A x y := by
  intro c₀ hc₀ ε hε hεsmall
  obtain ⟨cD, hcD, ND, hND⟩ :=
    pinned28CapParameter_adviceBounds d A x y hd h3 h4 ε hε hεsmall
  obtain ⟨cK, hcK, hK⟩ := pinned28CapParameter_codeBound d ε hd hεsmall
  obtain ⟨NS, hNS⟩ := hsep c₀ hc₀ ε hε hεsmall
  let C := max cD cK
  refine ⟨C, hcD.trans (le_max_left _ _), max ND NS, ?_⟩
  intro r t hr ht hscale h0 h1
  have hrD : ND ≤ r := (le_max_left _ _).trans hr
  have hrS : NS ≤ r := (le_max_right _ _).trans hr
  have hrpos : 0 < r := by omega
  obtain ⟨hη, hlower, hupper⟩ := pinned28CapParameter_bounds d ε r hd hεsmall hrpos
  obtain ⟨hFine, hRet, hCoarse⟩ := hND r t hrD (by omega)
  have hw := (hK r hrpos).trans (capSeparationLog_mono (le_max_right cD cK) r)
  have hlog := capSeparationLog_mono (le_max_left cD cK) r
  refine ⟨pinned28CapParameter d ε r, hη, ⟨hlower, hupper⟩, hw, hFine,
    hNS r t hrS ht hscale h0 h1, ?_, hCoarse.trans (add_le_add le_rfl hlog)⟩
  exact (sub_le_sub le_rfl hlog).trans hRet

end

end Kolmogorov.PointToSet
