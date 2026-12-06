/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Line.Intersection
import EffectiveDimension.Oracle.BudgetedSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Enumeration of rational lines through an approximate point

The rational incidence test is independent of the ambient oracle, and
the selected program is run on the fixed optimal oracle-prefix machine,
with arbitrary finite advice supplied only as its condition.

Reference: N. Lutz and D. M. Stull, "Bounding the dimension of points
on a line", Information and Computation 275 (2020), Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

private def lineEnumerationRadius (w : BitString) : ℚ :=
  ((2 : ℚ) ^ decodeBits (decodeSecond w))⁻¹

private def lineEnumerationIncidenceError (w y : BitString) : ℚ :=
  let z := rationalEuclideanVectorDecode 2 (decodeFirst w)
  let u := rationalEuclideanVectorDecode 2 y
  u 0 * z 0 + u 1 - z 1

/-- A rational incidence test for an approximate point and a line.
The line coordinates are in slope/intercept order; the point
coordinates are in abscissa/ordinate order. The first four tests
enclose the line around a rational parameter center, and the last
two impose a dyadic incidence tolerance.
See Lutz–Stull (2020), Lemma 3.1, proof. -/
def lineEnumerationTest
    (p₀ : Fin 2 → ℚ) (M : ℚ) (w y : BitString) : Bool :=
  let u := rationalEuclideanVectorDecode 2 y
  let e := M * lineEnumerationRadius w
  decide (p₀ 0 - 1 / 2 ≤ u 0) &&
    decide (u 0 ≤ p₀ 0 + 1 / 2) &&
    decide (p₀ 1 - 1 / 2 ≤ u 1) &&
    decide (u 1 ≤ p₀ 1 + 1 / 2) &&
    decide (-e ≤ lineEnumerationIncidenceError w y) &&
    decide (lineEnumerationIncidenceError w y ≤ e)

/-- The dyadic line-incidence test is computable by rational
arithmetic and rational order decisions. It does not query the
ambient oracle or the finite advice condition.
See Lutz–Stull (2020), Lemma 3.1, proof. -/
theorem lineEnumerationTest_computable (p₀ : Fin 2 → ℚ) (M : ℚ) :
    Computable
      (fun wy : BitString × BitString =>
        lineEnumerationTest p₀ M wy.1 wy.2) := by
  have hfst : Computable (fun wy : BitString × BitString => wy.1) :=
    Computable.fst
  have hsnd : Computable (fun wy : BitString × BitString => wy.2) :=
    Computable.snd
  have hline : Computable
      (fun wy : BitString × BitString =>
        rationalEuclideanVectorDecode 2 wy.2) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp hsnd
    exact h
  have hpoint : Computable
      (fun wy : BitString × BitString =>
        rationalEuclideanVectorDecode 2 (decodeFirst wy.1)) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp (decodeFirst_computable.comp hfst)
    exact h
  have hu₀ : Computable
      (fun wy : BitString × BitString =>
        rationalEuclideanVectorDecode 2 wy.2 0) := by
    have h := Computable.fin_app.comp hline (Computable.const (0 : Fin 2))
    exact h
  have hu₁ : Computable
      (fun wy : BitString × BitString =>
        rationalEuclideanVectorDecode 2 wy.2 1) := by
    have h := Computable.fin_app.comp hline (Computable.const (1 : Fin 2))
    exact h
  have hz₀ : Computable
      (fun wy : BitString × BitString =>
        rationalEuclideanVectorDecode 2 (decodeFirst wy.1) 0) := by
    have h := Computable.fin_app.comp hpoint (Computable.const (0 : Fin 2))
    exact h
  have hz₁ : Computable
      (fun wy : BitString × BitString =>
        rationalEuclideanVectorDecode 2 (decodeFirst wy.1) 1) := by
    have h := Computable.fin_app.comp hpoint (Computable.const (1 : Fin 2))
    exact h
  have hmul := computable₂_ratMul.comp hu₀ hz₀
  have hadd := computable₂_ratAdd.comp hmul hu₁
  have hres : Computable
      (fun wy : BitString × BitString =>
        lineEnumerationIncidenceError wy.1 wy.2) := by
    have h := (computable₂_ratSub.comp hadd hz₁)
    exact h.of_eq (fun _ => rfl)
  have hexponent : Computable
      (fun wy : BitString × BitString =>
        decodeBits (decodeSecond wy.1)) := by
    have h := decodeBits_computable.comp (decodeSecond_computable.comp hfst)
    exact h
  have hradius : Computable
      (fun wy : BitString × BitString =>
        lineEnumerationRadius wy.1) := by
    have h := (computable_rational_dyadic_unit.comp hexponent)
    exact h.of_eq (fun _ => rfl)
  have htolerance : Computable
      (fun wy : BitString × BitString =>
        M * lineEnumerationRadius wy.1) := by
    have h := computable₂_ratMul.comp (Computable.const M) hradius
    exact h
  have hnegative : Computable
      (fun wy : BitString × BitString =>
        -(M * lineEnumerationRadius wy.1)) := by
    have h := Kolmogorov.ComputableReals.computable_ratNeg.comp htolerance
    exact h
  have hle : Computable
      (fun ab : ℚ × ℚ => decide (ab.1 ≤ ab.2)) := by
    have h := Kolmogorov.ComputableReals.primrec_ratLe.decide.to_comp
    exact h
  have h₀ : Computable
      (fun wy : BitString × BitString =>
        decide (p₀ 0 - 1 / 2 ≤
          rationalEuclideanVectorDecode 2 wy.2 0)) := by
    have h := hle.comp ((Computable.const (p₀ 0 - 1 / 2 : ℚ)).pair hu₀)
    exact h
  have h₁ : Computable
      (fun wy : BitString × BitString =>
        decide (rationalEuclideanVectorDecode 2 wy.2 0 ≤
          p₀ 0 + 1 / 2)) := by
    have h := hle.comp (hu₀.pair (Computable.const (p₀ 0 + 1 / 2 : ℚ)))
    exact h
  have h₂ : Computable
      (fun wy : BitString × BitString =>
        decide (p₀ 1 - 1 / 2 ≤
          rationalEuclideanVectorDecode 2 wy.2 1)) := by
    have h := hle.comp ((Computable.const (p₀ 1 - 1 / 2 : ℚ)).pair hu₁)
    exact h
  have h₃ : Computable
      (fun wy : BitString × BitString =>
        decide (rationalEuclideanVectorDecode 2 wy.2 1 ≤
          p₀ 1 + 1 / 2)) := by
    have h := hle.comp (hu₁.pair (Computable.const (p₀ 1 + 1 / 2 : ℚ)))
    exact h
  have h₄ : Computable
      (fun wy : BitString × BitString =>
        decide (-(M * lineEnumerationRadius wy.1) ≤
          lineEnumerationIncidenceError wy.1 wy.2)) := by
    have h := hle.comp (hnegative.pair hres)
    exact h
  have h₅ : Computable
      (fun wy : BitString × BitString =>
        decide (lineEnumerationIncidenceError wy.1 wy.2 ≤
          M * lineEnumerationRadius wy.1)) := by
    have h := hle.comp (hres.pair htolerance)
    exact h
  have hand : Computable₂ (fun a b : Bool => a && b) :=
    Primrec.and.to_comp.to₂
  have h₀₁ := hand.comp h₀ h₁
  have h₀₁₂ := hand.comp h₀₁ h₂
  have h₀₁₂₃ := hand.comp h₀₁₂ h₃
  have h₀₁₂₃₄ := hand.comp h₀₁₂₃ h₄
  have hall := hand.comp h₀₁₂₃₄ h₅
  exact hall.of_eq (fun _ => rfl)

/-- Expanding the incidence test at a rational point-grid code
reveals the four enclosure inequalities and the two signed
incidence inequalities. The line output need not be a canonical
code: its rational decoder is used in the statement.
See Lutz–Stull (2020), Lemma 3.1, proof. -/
theorem lineEnumerationTest_at_grid
    (p₀ z : Fin 2 → ℚ) (M : ℚ) (r : ℕ) (y : BitString) :
    lineEnumerationTest p₀ M
        (pairCode (rationalEuclideanVectorCode 2 z) (natBits r)) y = true ↔
      let u := rationalEuclideanVectorDecode 2 y
      p₀ 0 - 1 / 2 ≤ u 0 ∧
      u 0 ≤ p₀ 0 + 1 / 2 ∧
      p₀ 1 - 1 / 2 ≤ u 1 ∧
      u 1 ≤ p₀ 1 + 1 / 2 ∧
      -(M * ((2 : ℚ) ^ r)⁻¹) ≤ u 0 * z 0 + u 1 - z 1 ∧
      u 0 * z 0 + u 1 - z 1 ≤ M * ((2 : ℚ) ^ r)⁻¹ := by
  simp [lineEnumerationTest, lineEnumerationIncidenceError,
    lineEnumerationRadius, natBits, decodeBits_natBits, and_assoc,
    decodeFirst_pairCode, decodeSecond_pairCode]

/-- Acceptance bounds the absolute rational incidence error
at the encoded positive dyadic precision.
See Lutz–Stull (2020), Lemma 3.1, proof. -/
theorem lineEnumerationTest_incidence
    (p₀ z : Fin 2 → ℚ) (M : ℚ) (r : ℕ) (y : BitString)
    (htest :
      lineEnumerationTest p₀ M
        (pairCode (rationalEuclideanVectorCode 2 z) (natBits r)) y = true) :
    let u := rationalEuclideanVectorDecode 2 y
    |u 0 * z 0 + u 1 - z 1| ≤ M * ((2 : ℚ) ^ r)⁻¹ := by
  rcases (lineEnumerationTest_at_grid p₀ z M r y).mp htest with
    ⟨_, _, _, _, hlo, hhi⟩
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Acceptance places both rational line parameters within one
half of the rational enclosure center in each coordinate.
See Lutz–Stull (2020), Lemma 3.1, proof. -/
theorem lineEnumerationTest_enclosure
    (p₀ z : Fin 2 → ℚ) (M : ℚ) (r : ℕ) (y : BitString)
    (htest :
      lineEnumerationTest p₀ M
        (pairCode (rationalEuclideanVectorCode 2 z) (natBits r)) y = true) :
    let u := rationalEuclideanVectorDecode 2 y
    |u 0 - p₀ 0| ≤ (1 / 2 : ℚ) ∧
      |u 1 - p₀ 1| ≤ (1 / 2 : ℚ) := by
  rcases (lineEnumerationTest_at_grid p₀ z M r y).mp htest with
    ⟨h₀, h₁, h₂, h₃, _, _⟩
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The minimum finite-advice complexity at positive dyadic precision
is attained by a rational center of the Euclidean presentation,
whose output is its canonical rational-vector code.
See Lutz–Stull (2020), Lemma 3.1, proof. -/
theorem lineEnumeration_advised_center_attained
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d))
    (r : ℕ) (σ : BitString) :
    ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
      advisedPrecisionComplexityNat d A z r σ =
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ := by
  classical
  let S : Set ℕ :=
    {k | ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ = k}
  let i₀ : ℕ := euclideanPointIndex z r
  have hi₀ :
      dist ((euclideanPresentation d).ι i₀) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  have hS : S.Nonempty := by
    refine ⟨_, i₀, hi₀, rfl⟩
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := S) hS
  have hleast (j : ℕ)
      (hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius r) :
      oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ ≤
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d j)) σ := by
    rw [hmin]
    exact Nat.sInf_le ⟨j, hj, rfl⟩
  have hvalue :
      advisedPrecisionComplexity d A z r σ =
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ : ENat) := by
    apply le_antisymm
    · unfold advisedPrecisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    · unfold advisedPrecisionComplexity
      refine le_iInf fun j => le_iInf fun hj => ?_
      exact_mod_cast hleast j hj
  refine ⟨i, hi, ?_⟩
  change (advisedPrecisionComplexity d A z r σ).toNat =
    oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex d i)) σ
  rw [hvalue]
  rfl

/-- If every admissible minimum-complexity line center passes
the rational incidence test, then the fixed-oracle bounded search
terminates with the original advice string as its condition.
No logarithmic increase in the program-length budget is needed.
See Lutz–Stull (2020), Lemma 3.1, enumeration step. -/
theorem lineEnumeration_search_of_accepted_centers
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (a b : ℝ) (σ w : BitString) (r budget : ℕ)
    (hbudget :
      advisedPrecisionComplexityNat 2 A (lineParameters a b) r σ ≤ budget)
    (haccepted :
      ∀ i : ℕ,
        dist ((euclideanPresentation 2).ι i)
          (lineParameters a b) < dyadicRadius r →
        lineEnumerationTest p₀ M w
          (natBits (euclideanCanonicalIndex 2 i)) = true) :
    (budgetedSearchOutput A (lineEnumerationTest p₀ M)
      (lineEnumerationTest_computable p₀ M) σ w budget).Dom := by
  obtain ⟨i, hi, hmin⟩ :=
    lineEnumeration_advised_center_attained
      2 A (lineParameters a b) r σ
  let y : BitString := natBits (euclideanCanonicalIndex 2 i)
  have hcost : oraclePrefixComplexityNat A y σ ≤ budget := by
    dsimp only [y]
    rw [← hmin]
    exact hbudget
  apply budgetedSearchOutput_exists A (lineEnumerationTest p₀ M)
    (lineEnumerationTest_computable p₀ M) σ w budget
  refine ⟨shortestConditionalProgram A σ y, y, ?_, ?_, ?_⟩
  · simpa only [shortestConditionalProgram_length] using hcost
  · exact shortestConditionalProgram_produces A σ y
  · exact haccepted i hi

/-- Any selected line passes the rational incidence test and its
output string has conditional prefix complexity at most the
specified budget, relative to the one fixed oracle.
See Lutz–Stull (2020), Lemma 3.1, enumeration step. -/
theorem lineEnumeration_search_sound
    (A : Set ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (σ w : BitString) (budget : ℕ) (y : BitString)
    (hy :
      y ∈ budgetedSearchOutput A (lineEnumerationTest p₀ M)
        (lineEnumerationTest_computable p₀ M) σ w budget) :
    lineEnumerationTest p₀ M w y = true ∧
      oraclePrefixComplexityNat A y σ ≤ budget :=
  budgetedSearchOutput_sound A (lineEnumerationTest p₀ M)
    (lineEnumerationTest_computable p₀ M) σ w budget y hy

/-- The line with a prescribed slope through the point
(x, a*x+b) has intercept a*x+b-u*x.
See Lutz–Stull (2020), Lemma 3.1, proof. -/
theorem lineEnumeration_line_incidence (a b x u : ℝ) :
    u * x + (a * x + b - u * x) = a * x + b := by
  ring

private theorem lineEnumeration_same_slope_distance (u v w : ℝ) :
    dist (lineParameters u v) (lineParameters u w) = |v - w| := by
  have hsq :
      dist (lineParameters u v) (lineParameters u w) ^ 2 =
        (v - w) ^ 2 := by
    simpa using lineParameters_dist_sq u v u w
  have hd : 0 ≤ dist (lineParameters u v) (lineParameters u w) := dist_nonneg
  have ha := abs_nonneg (v - w)
  nlinarith only [hsq, hd, ha, sq_abs (v - w)]

/-- Perturbing a rationally described line that approximately
contains a nearby point gives a nearby line containing the exact
point (x, a*x+b). The slope remains unchanged.
See Lutz–Stull (2020), Lemma 3.1, geometric step. -/
theorem lineEnumeration_incidence_stability
    (a b x u v ξ ζ κ h : ℝ)
    (hξ : |ξ - x| ≤ h)
    (hζ : |ζ - (a * x + b)| ≤ h)
    (hfit : |u * ξ + v - ζ| ≤ κ * h) :
    dist (lineParameters u (a * x + b - u * x))
      (lineParameters u v) ≤ (κ + |u| + 1) * h := by
  rw [lineEnumeration_same_slope_distance]
  have hrearrange :
      (a * x + b - u * x) - v =
        ((a * x + b) - ζ) +
          (ζ - (u * ξ + v)) + u * (ξ - x) := by
    ring
  have hfirst : |(a * x + b) - ζ| ≤ h := by
    simpa only [abs_sub_comm] using hζ
  have hsecond : |ζ - (u * ξ + v)| ≤ κ * h := by
    simpa only [abs_sub_comm] using hfit
  have hthird : |u * (ξ - x)| ≤ |u| * h := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hξ (abs_nonneg u)
  calc
    |(a * x + b - u * x) - v| =
        |((a * x + b) - ζ) + (ζ - (u * ξ + v)) +
          u * (ξ - x)| := by rw [hrearrange]
    _ ≤ |((a * x + b) - ζ) + (ζ - (u * ξ + v))| +
          |u * (ξ - x)| := abs_add_le _ _
    _ ≤ (|(a * x + b) - ζ| + |ζ - (u * ξ + v)|) +
          |u * (ξ - x)| := by
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ h + κ * h + |u| * h := by
      linarith only [hfirst, hsecond, hthird]
    _ = (κ + |u| + 1) * h := by ring

/-- The squared parameter-space distance of a line through
(x, a*x+b) from the original line is the squared slope difference
times 1+x². See Lutz–Stull (2020), Lemma 3.1, geometry. -/
theorem lineEnumeration_incidence_distance_sq (a b x u : ℝ) :
    dist (lineParameters u (a * x + b - u * x))
      (lineParameters a b) ^ 2 =
        (u - a) ^ 2 * (1 + x ^ 2) := by
  rw [lineParameters_dist_sq]
  ring

/-- A rational plane vector is exactly the slope/intercept
Euclidean parameter vector of its two coordinates.
See Lutz–Stull (2020), Lemma 3.1, coordinate convention. -/
theorem lineEnumeration_rational_parameters (u : Fin 2 → ℚ) :
    rationalEuclideanPoint u =
      lineParameters (u 0 : ℝ) (u 1 : ℝ) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp

/-- A passing rational incidence test yields the corresponding
real Euclidean incidence bound at dyadic precision.
See Lutz–Stull (2020), Lemma 3.1, geometric step. -/
theorem lineEnumerationTest_incidence_real
    (p₀ z : Fin 2 → ℚ) (M : ℚ) (r : ℕ) (y : BitString)
    (htest :
      lineEnumerationTest p₀ M
        (pairCode (rationalEuclideanVectorCode 2 z) (natBits r)) y = true) :
    let u := rationalEuclideanVectorDecode 2 y
    |(u 0 : ℝ) * (z 0 : ℝ) + (u 1 : ℝ) - (z 1 : ℝ)| ≤
      (M : ℝ) * dyadicRadius r := by
  have hrat := lineEnumerationTest_incidence p₀ z M r y htest
  have hcast :
      (((|((rationalEuclideanVectorDecode 2 y) 0) * z 0 +
          ((rationalEuclideanVectorDecode 2 y) 1) - z 1|) : ℚ) : ℝ) ≤
        ((M * ((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ) := by
    exact_mod_cast hrat
  simpa [dyadicRadius, inv_pow] using hcast

/-- If the test accepts a line given the r-grid of a point,
the exact line of the selected rational slope through that point
is within O(2⁻ʳ) of the rational line, with an explicit constant
independent of the oracle and advice string.
See Lutz–Stull (2020), Lemma 3.1, geometric step. -/
theorem lineEnumerationTest_near_incident_line
    (p₀ : Fin 2 → ℚ) (M : ℚ) (a b x : ℝ)
    (r : ℕ) (y : BitString)
    (htest :
      lineEnumerationTest p₀ M
        (pairCode
          (rationalEuclideanVectorCode 2
            (realDyadicGrid (linePoint a b x) r))
          (natBits r)) y = true) :
    let u := rationalEuclideanVectorDecode 2 y
    dist (lineParameters (u 0 : ℝ)
        (a * x + b - (u 0 : ℝ) * x))
      (rationalEuclideanPoint u) ≤
        ((M : ℝ) + |(u 0 : ℝ)| + 1) * dyadicRadius r := by
  let z := realDyadicGrid (linePoint a b x) r
  let u := rationalEuclideanVectorDecode 2 y
  have hfit :
      |(u 0 : ℝ) * (z 0 : ℝ) + (u 1 : ℝ) - (z 1 : ℝ)| ≤
        (M : ℝ) * dyadicRadius r := by
    exact lineEnumerationTest_incidence_real p₀ z M r y htest
  have hxFloor : |(realDyadicFloor x r : ℝ) - x| ≤ dyadicRadius r := by
    obtain ⟨h₀, h₁⟩ := realDyadicFloor_error x r
    rw [abs_sub_comm, abs_of_nonneg h₀]
    exact h₁.le
  have hyFloor :
      |(realDyadicFloor (a * x + b) r : ℝ) - (a * x + b)| ≤
        dyadicRadius r := by
    obtain ⟨h₀, h₁⟩ := realDyadicFloor_error (a * x + b) r
    rw [abs_sub_comm, abs_of_nonneg h₀]
    exact h₁.le
  have hξ : |(z 0 : ℝ) - x| ≤ dyadicRadius r := by
    simpa only [z, realDyadicGrid, linePoint_zero] using hxFloor
  have hζ : |(z 1 : ℝ) - (a * x + b)| ≤ dyadicRadius r := by
    simpa only [z, realDyadicGrid, linePoint_one] using hyFloor
  have hgeometry := lineEnumeration_incidence_stability
    a b x (u 0 : ℝ) (u 1 : ℝ)
    (z 0 : ℝ) (z 1 : ℝ) (M : ℝ) (dyadicRadius r)
    hξ hζ hfit
  simpa only [lineEnumeration_rational_parameters] using hgeometry

/-- Comparing an upper complexity estimate for an incident line
with the separation hypothesis cancels the η-contribution and
leaves 2εr plus the coding overhead.
See Lutz–Stull (2020), Lemma 3.1, localization inequality. -/
theorem lineEnumeration_complexity_squeeze
    (η ε δ E K d : ℝ) (r : ℕ)
    (hupper : K ≤ (η + ε) * (r : ℝ) + E)
    (hlower :
      (η - ε) * (r : ℝ) +
        δ * ((r : ℝ) + Real.logb 2 d) ≤ K) :
    δ * ((r : ℝ) + Real.logb 2 d) ≤
      2 * ε * (r : ℝ) + E := by
  linarith only [hupper, hlower]

end Kolmogorov.PointToSet
