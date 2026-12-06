/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareDigits
import EffectiveDimension.Hamel.CantorSliceDimension
import EffectiveDimension.Optimal.OneDimensionalOptimalTransport
import EffectiveDimension.Products.ProductDimensions

/-!
# Planar fibers of a sparse binary parameter

Stull, arXiv:2207.12501v2, Lemma 30. A continuous binary encoder
places the parameter digits at square positions in the second
coordinate and leaves the first coordinate unconstrained.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Set
open scoped ENNReal Topology

noncomputable section

local instance : TopologicalSpace BitString := ⊥
local instance : DiscreteTopology BitString := ⟨rfl⟩

private theorem continuous_pinnedCantorPrefix (n : ℕ) :
    Continuous (fun w : CantorSeq => cantorPrefix w n) := by
  induction n with
  | zero =>
    exact continuous_const
  | succ n ih =>
    let appendDigit (p : BitString × Bool) := p.1 ++ [p.2]
    have happend : Continuous appendDigit := continuous_of_discreteTopology
    simpa only [appendDigit, Function.comp_def, cantorPrefix_succ] using
      happend.comp (ih.prodMk (continuous_apply n))

private theorem continuous_pinnedSquareTarget (n : ℕ) :
    Continuous (fun w : CantorSeq => pinnedSquareTarget w n) := by
  let target (p : BitString) := ⌊(n : ℝ) * (1/4 + (dyLeft p : ℝ) / 4)⌋₊
  have htarget : Continuous target := continuous_of_discreteTopology
  exact htarget.comp (continuous_pinnedCantorPrefix _)

private theorem continuous_pinnedSquareFreeCount (n : ℕ) :
    Continuous (fun w : CantorSeq => pinnedSquareFreeCount (pinnedSquareTarget w) n) := by
  induction n with
  | zero =>
    exact continuous_const
  | succ n ih =>
    let incr (p : ℕ × ℕ) := if p.1 < p.2 then p.1+1 else p.1
    have hincr : Continuous incr := continuous_of_discreteTopology
    by_cases h : pinnedSquareDigit (n+1)
    · simpa only [pinnedSquareFreeCount, ite_eq_left h] using ih
    · simpa only [pinnedSquareFreeCount, ite_eq_right h, incr, Function.comp_def] using
        hincr.comp (ih.prodMk (continuous_pinnedSquareTarget (n+1)))

/-- A finite prefix determines the finitely many output bits at the
same depth, and the fibre map is continuous on the two binary streams. -/
theorem continuous_pinnedSquareFibreDigits :
    Continuous (fun p : CantorSeq × CantorSeq => pinnedSquareFibreDigits p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : pinnedSquareDigit (i+1)
  · simpa only [pinnedSquareFibreDigits, ite_eq_left h, Function.comp_def] using
      (continuous_apply (Nat.sqrt (i+1)-1) :
        Continuous (fun w : CantorSeq => w (Nat.sqrt (i+1)-1))).comp
          (continuous_fst : Continuous (Prod.fst : CantorSeq × CantorSeq → CantorSeq))
  · let write (p : ℕ × ℕ × Bool) := if p.1 < p.2.1 then p.2.2 else false
    have hwrite : Continuous write := continuous_of_discreteTopology
    have hdata := ((continuous_pinnedSquareFreeCount i).comp continuous_fst).prodMk
      (((continuous_pinnedSquareTarget (i+1)).comp continuous_fst).prodMk
        ((continuous_apply i : Continuous (fun w : CantorSeq => w i)).comp continuous_snd))
    simpa only [pinnedSquareFibreDigits, ite_eq_right h, write, Function.comp_def] using hwrite.comp hdata

private theorem continuous_pinnedCantorReal : Continuous cantorReal := by
  simpa only [Set.mem_univ, ite_true, binaryReal_eq_cantorReal] using
    continuous_binaryReal_suppressed (Set.univ : Set ℕ)

/-- The planar point encoded by a parameter and the two free streams. -/
def pinnedSquareFibrePoint (parameter first second : CantorSeq) : PlanePoint :=
  WithLp.toLp 2 ![cantorReal first, cantorReal (pinnedSquareFibreDigits parameter second)]

private abbrev SquareFibreInput := CantorSeq × CantorSeq × CantorSeq

private theorem continuous_squareFibreSecondDigits :
    Continuous (fun p : SquareFibreInput => pinnedSquareFibreDigits p.1 p.2.2) := by
  let project : SquareFibreInput → CantorSeq × CantorSeq := fun p => (p.1, p.2.2)
  have hp : Continuous project :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  exact Continuous.comp' (f := project)
    (g := fun p : CantorSeq × CantorSeq => pinnedSquareFibreDigits p.1 p.2)
    continuous_pinnedSquareFibreDigits hp

private theorem continuous_squareFibreSecond :
    Continuous (fun p : SquareFibreInput => cantorReal (pinnedSquareFibreDigits p.1 p.2.2)) :=
  Continuous.comp' (f := fun p : SquareFibreInput => pinnedSquareFibreDigits p.1 p.2.2)
    (g := cantorReal) continuous_pinnedCantorReal continuous_squareFibreSecondDigits

/-- The planar fibre encoder is continuous in each of its three binary streams. -/
theorem continuous_pinnedSquareFibrePoint :
    Continuous (fun p : CantorSeq × CantorSeq × CantorSeq =>
      pinnedSquareFibrePoint p.1 p.2.1 p.2.2) := by
  let coord (p : SquareFibreInput) : Fin 2 → ℝ :=
    ![cantorReal p.2.1, cantorReal (pinnedSquareFibreDigits p.1 p.2.2)]
  have hc : Continuous coord := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : SquareFibreInput => cantorReal p.2.1)
      have hfirst : Continuous (fun p : SquareFibreInput => p.2.1) :=
        continuous_fst.comp continuous_snd
      exact continuous_pinnedCantorReal.comp' hfirst
    · change Continuous (fun p : SquareFibreInput => cantorReal (pinnedSquareFibreDigits p.1 p.2.2))
      exact continuous_squareFibreSecond
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hc

private theorem pinnedCantorReal_dist_le_of_prefix (r : ℕ) {a b : CantorSeq}
    (h : ∀ i < r, a i = b i) :
    dist (cantorReal a) (cantorReal b) ≤ dyadicRadius r := by
  have hprefix : cantorPrefix a r = cantorPrefix b r := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hir : i < r := by simpa only [cantorPrefix_length] using hi
      simpa only [cantorPrefix_getElem] using h i hir
  have ha := cantorReal_mem_binaryClosedInterval a r
  have hb := cantorReal_mem_binaryClosedInterval b r
  rw [← hprefix] at hb
  rw [binaryClosedInterval_eq_Icc_dy] at ha hb
  have hwidth : ((dyRight (cantorPrefix a r) : ℚ) : ℝ) -
      ((dyLeft (cantorPrefix a r) : ℚ) : ℝ) = dyadicRadius r := by
    simpa only [cantorPrefix_length, dyadicRadius] using dyRight_sub_dyLeft (cantorPrefix a r)
  rw [Real.dist_eq, abs_le, ← hwidth]
  exact ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩

/-- Matching the two output prefixes fixes a fibre point to within
twice the dyadic radius at that depth. -/
theorem pinnedSquareFibrePoint_dist_le_of_coordinate_prefix (r : ℕ)
    {p p' x x' y y' : CantorSeq}
    (hx : ∀ i < r, x i = x' i)
    (hy : ∀ i < r, pinnedSquareFibreDigits p y i = pinnedSquareFibreDigits p' y' i) :
    dist (pinnedSquareFibrePoint p x y) (pinnedSquareFibrePoint p' x' y') ≤
      2 * dyadicRadius r := by
  let a := pinnedSquareFibrePoint p x y
  let b := pinnedSquareFibrePoint p' x' y'
  have h₀ : dist (a 0) (b 0) ≤ dyadicRadius r :=
    pinnedCantorReal_dist_le_of_prefix r hx
  have h₁ : dist (a 1) (b 1) ≤ dyadicRadius r :=
    pinnedCantorReal_dist_le_of_prefix r hy
  have hSq₀ := pow_le_pow_left₀ dist_nonneg h₀ 2
  have hSq₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have hdist := PiLp.dist_sq_eq_of_L2 a b
  rw [Fin.sum_univ_two] at hdist
  change dist a b ≤ _
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) (dyadicRadius_pos r).le)).mp
  nlinarith only [hSq₀, hSq₁, hdist, sq_nonneg (dyadicRadius r)]

/-- The first square-root many parameter digits and the two depth-`r`
free prefixes approximate the whole fibre point at dyadic scale. -/
theorem pinnedSquareFibrePoint_dist_le_of_prefix (r : ℕ)
    {p p' x x' y y' : CantorSeq}
    (hp : ∀ i < Nat.sqrt r, p i = p' i) (hx : ∀ i < r, x i = x' i)
    (hy : ∀ i < r, y i = y' i) :
    dist (pinnedSquareFibrePoint p x y) (pinnedSquareFibrePoint p' x' y') ≤
      2 * dyadicRadius r :=
  pinnedSquareFibrePoint_dist_le_of_coordinate_prefix r hx
    (pinnedSquareFibreDigits_eq_of_prefix hp hy)

/-- The planar fibre when the parameter is fixed. -/
def pinnedSquareParameterFibre (parameter : CantorSeq) : Set PlanePoint :=
  Set.range (fun p : CantorSeq × CantorSeq => pinnedSquareFibrePoint parameter p.1 p.2)

/-- Each fixed-parameter fibre is compact. -/
theorem isCompact_pinnedSquareParameterFibre (parameter : CantorSeq) :
    IsCompact (pinnedSquareParameterFibre parameter) :=
  isCompact_range (continuous_pinnedSquareFibrePoint.comp
    (continuous_const.prodMk continuous_id))

/-- The compact source consists of all fibres up to the parameter cutoff. -/
def pinnedSquareFibreSet (cutoff : ℝ) : Set PlanePoint :=
  (fun p : CantorSeq × CantorSeq × CantorSeq =>
    pinnedSquareFibrePoint p.1 p.2.1 p.2.2) '' {p | cantorReal p.1 ≤ cutoff}

/-- A closed sublevel of the binary parameter gives a compact planar image. -/
theorem isCompact_pinnedSquareFibreSet (cutoff : ℝ) :
    IsCompact (pinnedSquareFibreSet cutoff) := by
  have hclosed : IsClosed {p : CantorSeq × CantorSeq × CantorSeq | cantorReal p.1 ≤ cutoff} :=
    isClosed_le (continuous_pinnedCantorReal.comp continuous_fst) continuous_const
  exact hclosed.isCompact.image continuous_pinnedSquareFibrePoint

/-- The fixed part of a pin coordinate, with half the digit positions
reserved for the parameter. -/
def pinnedInterleavedParameter (parameter : CantorSeq) : ℝ := by
  classical
  exact cantorReal (fun i => if i ∈ hamelCantorMask (1/2) then false else parameter (i / 2))

/-- Pins that retain a free interval coordinate and half the digits
of the parameter-bearing coordinate. -/
def pinnedInterleavedPinSet (parameter : CantorSeq) : Set PlanePoint :=
  euclideanProductSet 1 1
    (euclideanOne '' ((fun t : ℝ => t + pinnedInterleavedParameter parameter) ''
      hamelCantorSet (1/2)))
    (euclideanOne '' Set.Icc (0 : ℝ) 1)

/-- There are more than one Hausdorff dimension of pins when every
other digit of the first coordinate is fixed and the second coordinate
ranges over the unit interval. -/
theorem dimH_pinnedInterleavedPinSet_gt_one (parameter : CantorSeq) :
    (1 : ℝ≥0∞) < dimH (pinnedInterleavedPinSet parameter) := by
  let t := pinnedInterleavedParameter parameter
  let E := euclideanOne '' ((fun z : ℝ => z + t) '' hamelCantorSet (1/2))
  let F := euclideanOne '' Set.Icc (0 : ℝ) 1
  have htr : Isometry (fun z : ℝ => z + t) :=
    Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
  have hE : dimH E = ENNReal.ofReal (1/2) := by
    change dimH (euclideanOne '' _) = _
    rw [euclideanOne_dimH_image, htr.dimH_image, dimH_hamelCantorSet (by norm_num) (by norm_num)]
  have hF : dimH F = (1 : ℝ≥0∞) := by
    change dimH (euclideanOne '' Set.Icc (0 : ℝ) 1) = _
    rw [euclideanOne_dimH_image, Real.dimH_of_nonempty_interior (by simp)]
    simp
  have hEn : E.Nonempty := ⟨euclideanOne (0 + t), Set.mem_image_of_mem _
    (Set.mem_image_of_mem _ (zero_mem_binaryImage (hamelCantorMask (1/2))))⟩
  have hFn : F.Nonempty := ⟨euclideanOne 0, Set.mem_image_of_mem _ (by simp)⟩
  have hp := euclideanProduct_dimension_lower 1 1 (by norm_num) (by norm_num) E F hEn hFn
  rw [hE, hF] at hp
  refine lt_of_lt_of_le ?_ hp
  rw [show ENNReal.ofReal (1/2) + 1 = ENNReal.ofReal (1/2 + 1) by
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one]]
  norm_num

end

end Kolmogorov.PointToSet
