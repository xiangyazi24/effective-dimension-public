/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWStripMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! A single through-pin tube covers nearby signed slope-chart sections. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Vertical-residual tube with signed chart parameter `a` (geometric slope `-a`). -/
def oswThroughPinTube (x : ℝ × ℝ) (a w : ℝ) : Set (ℝ × ℝ) :=
  {y | |(y.2 + a * y.1) - (x.2 + a * x.1)| ≤ w}

/-- In the product Borel space this residual sublevel set is measurable. -/
theorem measurableSet_oswThroughPinTube (x : ℝ × ℝ) (a w : ℝ) :
    MeasurableSet (oswThroughPinTube x a w) := by
  let g := fun y : ℝ × ℝ => (y.2 + a * y.1) - (x.2 + a * x.1)
  have hg : Measurable g :=
    (measurable_snd.add (measurable_const.mul measurable_fst)).sub measurable_const
  change MeasurableSet {y | |g y| ≤ w}
  simp only [abs_le, Set.ofPred_and]
  exact (measurableSet_le measurable_const hg).inter (measurableSet_le hg measurable_const)

/-- Use a second slope within one mesh of the centre of each strip, and
put the strip centre within the chosen radius of the reference slope.
The resulting tube uses the actual pin, not the rounded intercept. -/
theorem mem_oswThroughPinTube_of_near_slopes
    (x y : ℝ × ℝ) (a ai a' L R r ρ : ℝ)
    (hL : 0 ≤ L) (hr : r ≤ ρ)
    (hnear : |ai-a| ≤ ρ) (hmesh : |a'-ai| ≤ r)
    (horiz : |y.1-x.1| ≤ 2*R)
    (hstrip : |(y.2+a'*y.1)-(x.2+a'*x.1)| ≤ L*r) :
    y ∈ oswThroughPinTube x a ((L+4*R)*ρ) := by
  have hs : |a-a'| ≤ 2*ρ := by
    rw [abs_sub_comm]
    calc
      |a'-a| = |(a'-ai) + (ai-a)| := by congr 1; ring
      _ ≤ |a'-ai| + |ai-a| := abs_add_le _ _
      _ ≤ 2*ρ := by linarith only [hnear, hmesh, hr]
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hnear
  change |(y.2+a*y.1)-(x.2+a*x.1)| ≤ _
  rw [show (y.2+a*y.1)-(x.2+a*x.1) =
    ((y.2+a'*y.1)-(x.2+a'*x.1)) + (a-a')*(y.1-x.1) by ring]
  calc
    _ ≤ |(y.2+a'*y.1)-(x.2+a'*x.1)| + |(a-a')*(y.1-x.1)| := abs_add_le _ _
    _ ≤ L*ρ + (2*ρ)*(2*R) := by
      rw [abs_mul]
      exact add_le_add (hstrip.trans (mul_le_mul_of_nonneg_left hr hL))
        (mul_le_mul hs horiz (abs_nonneg _) (mul_nonneg (by norm_num) hρ))
    _ = _ := by ring

open Classical in
/-- Charging finitely many nearby heavy-strip sections to the single tube
requires only the geometric width and the actual pointwise overlap bound.
The tube-mass input can be chosen separately for each fixed pin. -/
theorem sum_stripSectionWeight_le_of_near_slopes
    {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (ν : Measure β)
    (E : ι → Set (α × β)) (I : Finset ι) (x : α)
    (xp : ℝ × ℝ) (yp : β → ℝ × ℝ) (hy : Measurable yp)
    (a L R r ρ : ℝ) (ai : ι → ℝ) (N : ℕ) (W : ℝ≥0∞)
    (hL : 0 ≤ L) (hr : r ≤ ρ)
    (hE : ∀ i ∈ I, MeasurableSet (E i))
    (hnear : ∀ i ∈ I, |ai i-a| ≤ ρ)
    (hsec : ∀ i ∈ I, ∀ y, (x,y) ∈ E i →
      |(yp y).1-xp.1| ≤ 2*R ∧ ∃ a' : ℝ, |a'-ai i| ≤ r ∧
        |((yp y).2+a'*(yp y).1)-(xp.2+a'*xp.1)| ≤ L*r)
    (hover : ∀ y, (I.filter fun i => (x,y) ∈ E i).card ≤ N)
    (hmass : ν (yp ⁻¹' oswThroughPinTube xp a ((L+4*R)*ρ)) ≤ W) :
    ∑ i ∈ I, stripSectionWeight ν (E i) x ≤ (N : ℝ≥0∞)*W := by
  apply le_trans (sum_stripSectionWeight_le_of_overlap ν E I x
    (yp ⁻¹' oswThroughPinTube xp a ((L+4*R)*ρ)) N hE
      (hy (measurableSet_oswThroughPinTube _ _ _)) _ hover)
  · gcongr
  · intro i hi y hy
    obtain ⟨hx, a', ha', hs⟩ := hsec i hi y hy
    exact mem_oswThroughPinTube_of_near_slopes xp (yp y) a (ai i) a' L R r ρ hL hr
      (hnear i hi) ha' hx hs

end Kolmogorov.PointToSet
