/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationTheorem
import EffectiveDimension.Line.IntersectionInformation
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Oracle.BudgetedSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Localized enumeration of rational lines with finite advice

A rational line-incidence test is restricted to a dyadic
neighborhood supplied in a finite input word. The fixed oracle
is unchanged, and the original advice remains the machine
condition. The geometric separation argument only requires
information inequalities for incident lines in the prescribed
neighborhood.

Reference: D. M. Stull, "The Dimension Spectrum Conjecture for
Planar Lines", ICALP (2022), Lemma 6; N. Lutz and D. M. Stull,
"Bounding the Dimension of Points on a Line" (2020), Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- The rational incidence test with a dyadic coordinate enclosure.
The first input field is the point-grid word and the second
contains a rational parameter-center code and the scale.
The enclosure scale is three bits finer than the supplied scale.
Stull (2022), Lemma 6, localized enumeration step. -/
def localizedLineTest (p₀ : Fin 2 → ℚ) (M : ℚ)
    (w y : BitString) : Bool :=
  let t := decodeSecond w
  let center := rationalEuclideanVectorDecode 2 (decodeFirst t)
  let u := rationalEuclideanVectorDecode 2 y
  let radius : ℚ :=
    ((2 : ℚ) ^ (decodeBits (decodeSecond t) + 3))⁻¹
  lineEnumerationTest p₀ M (decodeFirst w) y &&
    decide (center 0 - radius ≤ u 0) &&
    decide (u 0 ≤ center 0 + radius) &&
    decide (center 1 - radius ≤ u 1) &&
    decide (u 1 ≤ center 1 + radius)

/-- The localized incidence test is one computable predicate
independent of the parameter-center code, scale, advice, and
ambient oracle. Stull (2022), Lemma 6. -/
theorem localizedLineTest_computable
    (p₀ : Fin 2 → ℚ) (M : ℚ) :
    Computable (fun wy : BitString × BitString =>
      localizedLineTest p₀ M wy.1 wy.2) := by
  have hf : Computable (@Prod.fst BitString BitString) :=
    Computable.fst
  have hs : Computable (@Prod.snd BitString BitString) :=
    Computable.snd
  have htail : Computable (fun wy : BitString × BitString =>
      decodeSecond wy.1) := by
    have h := decodeSecond_computable.comp hf
    exact h
  have hpoint : Computable (fun wy : BitString × BitString =>
      decodeFirst wy.1) := by
    have h := decodeFirst_computable.comp hf
    exact h
  have hcenterCode : Computable (fun wy : BitString × BitString =>
      decodeFirst (decodeSecond wy.1)) := by
    have h := decodeFirst_computable.comp htail
    exact h
  have hscaleCode : Computable (fun wy : BitString × BitString =>
      decodeSecond (decodeSecond wy.1)) := by
    have h := decodeSecond_computable.comp htail
    exact h
  have hscale : Computable (fun wy : BitString × BitString =>
      decodeBits (decodeSecond (decodeSecond wy.1))) := by
    have h := decodeBits_computable.comp hscaleCode
    exact h
  have hplus : Computable (fun wy : BitString × BitString =>
      decodeBits (decodeSecond (decodeSecond wy.1)) + 3) := by
    have h := Primrec.nat_add.to_comp.to₂.comp
      hscale (Computable.const (3 : ℕ))
    exact h
  have hradius : Computable (fun wy : BitString × BitString =>
      ((2 : ℚ) ^
        (decodeBits (decodeSecond (decodeSecond wy.1)) + 3))⁻¹) := by
    have h := computable_rational_dyadic_unit.comp hplus
    exact h
  have hcenter : Computable (fun wy : BitString × BitString =>
      rationalEuclideanVectorDecode 2
        (decodeFirst (decodeSecond wy.1))) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp
      hcenterCode
    exact h
  have hu : Computable (fun wy : BitString × BitString =>
      rationalEuclideanVectorDecode 2 wy.2) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp hs
    exact h
  have hc₀ : Computable (fun wy : BitString × BitString =>
      rationalEuclideanVectorDecode 2
        (decodeFirst (decodeSecond wy.1)) 0) := by
    have h := Computable.fin_app.comp hcenter
      (Computable.const (0 : Fin 2))
    exact h
  have hc₁ : Computable (fun wy : BitString × BitString =>
      rationalEuclideanVectorDecode 2
        (decodeFirst (decodeSecond wy.1)) 1) := by
    have h := Computable.fin_app.comp hcenter
      (Computable.const (1 : Fin 2))
    exact h
  have hu₀ : Computable (fun wy : BitString × BitString =>
      rationalEuclideanVectorDecode 2 wy.2 0) := by
    have h := Computable.fin_app.comp hu
      (Computable.const (0 : Fin 2))
    exact h
  have hu₁ : Computable (fun wy : BitString × BitString =>
      rationalEuclideanVectorDecode 2 wy.2 1) := by
    have h := Computable.fin_app.comp hu
      (Computable.const (1 : Fin 2))
    exact h
  have hlow₀ := computable₂_ratSub.comp hc₀ hradius
  have hhigh₀ := computable₂_ratAdd.comp hc₀ hradius
  have hlow₁ := computable₂_ratSub.comp hc₁ hradius
  have hhigh₁ := computable₂_ratAdd.comp hc₁ hradius
  have hle : Computable (fun z : ℚ × ℚ =>
      decide (z.1 ≤ z.2)) :=
    Kolmogorov.ComputableReals.primrec_ratLe.decide.to_comp
  have hp₀ : Computable (fun wy : BitString × BitString =>
      decide
        (rationalEuclideanVectorDecode 2
          (decodeFirst (decodeSecond wy.1)) 0 -
            ((2 : ℚ) ^
              (decodeBits (decodeSecond (decodeSecond wy.1)) + 3))⁻¹ ≤
          rationalEuclideanVectorDecode 2 wy.2 0)) := by
    have h := hle.comp (hlow₀.pair hu₀)
    exact h
  have hp₁ : Computable (fun wy : BitString × BitString =>
      decide
        (rationalEuclideanVectorDecode 2 wy.2 0 ≤
          rationalEuclideanVectorDecode 2
            (decodeFirst (decodeSecond wy.1)) 0 +
              ((2 : ℚ) ^
                (decodeBits (decodeSecond (decodeSecond wy.1)) + 3))⁻¹)) := by
    have h := hle.comp (hu₀.pair hhigh₀)
    exact h
  have hp₂ : Computable (fun wy : BitString × BitString =>
      decide
        (rationalEuclideanVectorDecode 2
          (decodeFirst (decodeSecond wy.1)) 1 -
            ((2 : ℚ) ^
              (decodeBits (decodeSecond (decodeSecond wy.1)) + 3))⁻¹ ≤
          rationalEuclideanVectorDecode 2 wy.2 1)) := by
    have h := hle.comp (hlow₁.pair hu₁)
    exact h
  have hp₃ : Computable (fun wy : BitString × BitString =>
      decide
        (rationalEuclideanVectorDecode 2 wy.2 1 ≤
          rationalEuclideanVectorDecode 2
            (decodeFirst (decodeSecond wy.1)) 1 +
              ((2 : ℚ) ^
                (decodeBits (decodeSecond (decodeSecond wy.1)) + 3))⁻¹)) := by
    have h := hle.comp (hu₁.pair hhigh₁)
    exact h
  have hpointTest : Computable (fun wy : BitString × BitString =>
      lineEnumerationTest p₀ M (decodeFirst wy.1) wy.2) := by
    have hargs : Computable (fun wy : BitString × BitString =>
        (decodeFirst wy.1, wy.2)) := hpoint.pair hs
    have h := (lineEnumerationTest_computable p₀ M).comp hargs
    exact h
  have hand : Computable₂ (fun a b : Bool => a && b) :=
    Primrec.and.to_comp.to₂
  have h₁ := hand.comp hpointTest hp₀
  have h₂ := hand.comp h₁ hp₁
  have h₃ := hand.comp h₂ hp₂
  have h₄ := hand.comp h₃ hp₃
  exact h₄.of_eq (fun _ => rfl)

/-- A passing local test satisfies the original incidence test
and lies in the coordinate box centered at its rational
localization input. Stull (2022), Lemma 6. -/
theorem localizedLineTest_bounds
    (p₀ : Fin 2 → ℚ) (M : ℚ)
    (pointWord centerCode y : BitString) (m : ℕ)
    (h :
      localizedLineTest p₀ M
        (pairCode pointWord (pairCode centerCode (natBits m))) y = true) :
    lineEnumerationTest p₀ M pointWord y = true ∧
      (let center := rationalEuclideanVectorDecode 2 centerCode
       let u := rationalEuclideanVectorDecode 2 y
       let radius : ℚ := ((2 : ℚ) ^ (m + 3))⁻¹
       center 0 - radius ≤ u 0 ∧
       u 0 ≤ center 0 + radius ∧
       center 1 - radius ≤ u 1 ∧
       u 1 ≤ center 1 + radius) := by
  have hm : decodeBits (natBits m) = m := decodeBits_natBits m
  simpa only [localizedLineTest, decodeFirst_pairCode,
    decodeSecond_pairCode, hm, and_assoc,
    Bool.and_eq_true, decide_eq_true_eq] using h

/-- If a computable local test accepts every rational r-center
of the target line and every passing code gives a nearby
incident line, the fixed-oracle bounded search selects a
line of complexity no larger than its integer budget.
Stull (2022), Lemma 6, enumeration step. -/
theorem localizedLine_search_choice
    (A : Set ℕ) (a b x : ℝ)
    (p₀ : Fin 2 → ℚ) (M : ℚ)
    (σ w : BitString) (r m budget : ℕ)
    (hbudget :
      advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r σ ≤ budget)
    (haccepted : ∀ i : ℕ,
      dist ((euclideanPresentation 2).ι i)
        (lineParameters a b) < dyadicRadius r →
      localizedLineTest p₀ M w
        (natBits (euclideanCanonicalIndex 2 i)) = true)
    (hlocal : ∀ y : BitString,
      localizedLineTest p₀ M w y = true →
      dist
        (lineParameters
          (rationalEuclideanVectorDecode 2 y 0 : ℝ)
          (a * x + b -
            (rationalEuclideanVectorDecode 2 y 0 : ℝ) * x))
        (lineParameters a b) < dyadicRadius m) :
    ∃ y : BitString,
      y ∈ budgetedSearchOutput A
        (localizedLineTest p₀ M)
        (localizedLineTest_computable p₀ M)
        σ w budget ∧
      localizedLineTest p₀ M w y = true ∧
      oraclePrefixComplexityNat A y σ ≤ budget ∧
      dist
        (lineParameters
          (rationalEuclideanVectorDecode 2 y 0 : ℝ)
          (a * x + b -
            (rationalEuclideanVectorDecode 2 y 0 : ℝ) * x))
        (lineParameters a b) < dyadicRadius m := by
  obtain ⟨i, hi, hmin⟩ :=
    lineEnumeration_advised_center_attained
      2 A (lineParameters a b) r σ
  let y₀ : BitString := natBits (euclideanCanonicalIndex 2 i)
  have hcost : oraclePrefixComplexityNat A y₀ σ ≤ budget := by
    change oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex 2 i)) σ ≤ budget
    rw [← hmin]
    exact hbudget
  have hdom :
      (budgetedSearchOutput A
        (localizedLineTest p₀ M)
        (localizedLineTest_computable p₀ M)
        σ w budget).Dom := by
    apply budgetedSearchOutput_exists A
      (localizedLineTest p₀ M)
      (localizedLineTest_computable p₀ M)
      σ w budget
    refine ⟨shortestConditionalProgram A σ y₀, y₀, ?_, ?_, ?_⟩
    · simpa only [shortestConditionalProgram_length] using hcost
    · exact shortestConditionalProgram_produces A σ y₀
    · exact haccepted i hi
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨htest, hcost'⟩ :=
    budgetedSearchOutput_sound A
      (localizedLineTest p₀ M)
      (localizedLineTest_computable p₀ M)
      σ w budget y hy
  exact ⟨y, hy, htest, hcost', hlocal y htest⟩

/-- Encoding the rate cutoff by the single integer
ceil((η+ε)r) suffices for searching and grows linearly in r
whenever η+ε is bounded by M.
Stull (2022), Lemma 6, integer budget coding. -/
theorem localizedLine_budget_bound
    (A : Set ℕ) (a b : ℝ) (σ : BitString)
    (r : ℕ) (η ε M : ℝ)
    (hη : 0 ≤ η) (hε : 0 < ε)
    (hM : η + ε ≤ M)
    (hcost :
      (advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r σ : ℝ) ≤
          (η + ε) * (r : ℝ)) :
    advisedPrecisionComplexityNat 2 A
        (lineParameters a b) r σ ≤
      Nat.ceil ((η + ε) * (r : ℝ)) ∧
    ((Nat.ceil ((η + ε) * (r : ℝ)) : ℝ) + 2) ≤
      (M + 2) * ((r : ℝ) + 2) := by
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hηε : 0 ≤ η + ε := add_nonneg hη hε.le
  have hm : 0 ≤ M := hηε.trans hM
  have hvalue : 0 ≤ (η + ε) * (r : ℝ) :=
    mul_nonneg hηε hr
  have hceil :
      (η + ε) * (r : ℝ) ≤
        (Nat.ceil ((η + ε) * (r : ℝ)) : ℝ) :=
    Nat.le_ceil _
  have hceilUpper :
      (Nat.ceil ((η + ε) * (r : ℝ)) : ℝ) <
        (η + ε) * (r : ℝ) + 1 :=
    Nat.ceil_lt_add_one hvalue
  have hrate :
      (η + ε) * (r : ℝ) ≤ M * (r : ℝ) :=
    mul_le_mul_of_nonneg_right hM hr
  constructor
  · have hreal :
        (advisedPrecisionComplexityNat 2 A
          (lineParameters a b) r σ : ℝ) ≤
            (Nat.ceil ((η + ε) * (r : ℝ)) : ℝ) :=
      hcost.trans hceil
    exact_mod_cast hreal
  · have hpositive : 0 ≤ 2 * M + 2 * (r : ℝ) + 1 := by
      positivity
    nlinarith only [hceilUpper, hrate, hpositive]

private theorem localizedLine_dyadicScale
    (r : ℕ) (V d : ℝ)
    (hd : 0 < d) (hdOne : d < 1)
    (hbound : (r : ℝ) + Real.logb 2 d ≤ V) :
    let s := r - min r (Nat.ceil V)
    d ≤ dyadicRadius s := by
  let k := min r (Nat.ceil V)
  let s := r - k
  change d ≤ dyadicRadius s
  by_cases hlarge : r ≤ Nat.ceil V
  · have hk : k = r := min_eq_left hlarge
    have hs : s = 0 := by
      dsimp [s]
      rw [hk]
      omega
    rw [hs]
    have hrad : dyadicRadius 0 = (1 : ℝ) := by
      norm_num [dyadicRadius]
    linarith only [hdOne, hrad]
  · have hsmall : Nat.ceil V ≤ r := by omega
    have hk : k = Nat.ceil V := min_eq_right hsmall
    have hsr : s + k = r := by
      dsimp [s]
      omega
    have hcast : (s : ℝ) + (k : ℝ) = (r : ℝ) := by
      exact_mod_cast hsr
    have hceil : V ≤ (k : ℝ) := by
      rw [hk]
      exact Nat.le_ceil V
    have hlog : Real.logb 2 d ≤ -(s : ℝ) := by
      linarith only [hbound, hceil, hcast]
    have hradlog :
        Real.logb 2 (dyadicRadius s) = -(s : ℝ) := by
      have h := neg_logb_dyadicRadius s
      linarith only [h]
    apply (Real.logb_le_logb
      (by norm_num : (1 : ℝ) < 2) hd (dyadicRadius_pos s)).mp
    linarith only [hlog, hradlog]

/-- A complexity separation hypothesis restricted to the
dyadic ball around the target line still forces any cheap
incident line inside that ball to lie in a finer dyadic
neighborhood. The constant and loss are uniform in the
finite advice, precision, radius and complexity rate.
Stull (2022), Lemma 6, localization inequality. -/
theorem localizedLine_complexity_localization
    (A : Set ℕ) (a b x δ B c : ℝ)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∀ (σ : BitString) (r m : ℕ) (η ε : ℝ)
      (y : BitString),
      m ≤ r → 0 < ε →
      let u := rationalEuclideanVectorDecode 2 y
      let q := lineParameters (u 0 : ℝ)
        (a * x + b - (u 0 : ℝ) * x)
      dist q (lineParameters a b) < dyadicRadius m →
      dist (rationalEuclideanPoint u) q ≤
        B * dyadicRadius r →
      (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
        (η + ε) * (r : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c →
      (∀ v w : ℝ, v * x + w = a * x + b →
        dyadicRadius r ≤
          dist (lineParameters v w) (lineParameters a b) →
        dist (lineParameters v w) (lineParameters a b) <
          dyadicRadius m →
        (η - ε) * (r : ℝ) +
          δ * ((r : ℝ) +
            Real.logb 2
              (dist (lineParameters v w) (lineParameters a b))) ≤
          (advisedPrecisionComplexityNat 2 A
            (lineParameters v w) r σ : ℝ)) →
      let E := c * Real.logb 2 ((r : ℝ) + 2) + c
      let V := (2 * ε * (r : ℝ) + E) / δ
      let s := r - min r (Nat.ceil V)
      s ≤ r ∧
        dist (rationalEuclideanPoint u) (lineParameters a b) ≤
          (B + 1) * dyadicRadius s ∧
        2 * ((r : ℝ) - (s : ℝ)) ≤
          (4 * ε / δ) * (r : ℝ) +
            (2 / δ) * E + 2 := by
  intro σ r m η ε y hmr hε
  dsimp only
  intro hwithin hnear hupper hSep
  let u : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 y
  let q : PlanePoint := lineParameters (u 0 : ℝ)
    (a * x + b - (u 0 : ℝ) * x)
  let p : PlanePoint := lineParameters a b
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let E : ℝ := c * L + c
  let V : ℝ := (2 * ε * (r : ℝ) + E) / δ
  let k : ℕ := min r (Nat.ceil V)
  let s : ℕ := r - k
  change s ≤ r ∧
    dist (rationalEuclideanPoint u) p ≤
      (B + 1) * dyadicRadius s ∧
    2 * ((r : ℝ) - (s : ℝ)) ≤
      (4 * ε / δ) * (r : ℝ) + (2 / δ) * E + 2
  have hL : 0 ≤ L :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by
        have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith only [hr])
  have hE : 0 ≤ E := by
    dsimp [E]
    exact add_nonneg (mul_nonneg hc hL) hc
  have hεr : 0 ≤ ε * (r : ℝ) :=
    mul_nonneg hε.le (Nat.cast_nonneg r)
  have hV : 0 ≤ V := by
    dsimp [V]
    exact div_nonneg (by linarith only [hεr, hE]) hδ.le
  have hs : s ≤ r := Nat.sub_le r k
  have hradius : dyadicRadius r ≤ dyadicRadius s :=
    dyadicRadius_antitone hs
  have hradiusOne : dyadicRadius m ≤ (1 : ℝ) := by
    have h := dyadicRadius_antitone (Nat.zero_le m)
    simpa only [dyadicRadius, pow_zero, inv_one] using h
  have hdOne : dist q p < 1 := by
    exact hwithin.trans_le hradiusOne
  have hdistance : dist q p ≤ dyadicRadius s := by
    by_cases hclose : dist q p < dyadicRadius r
    · exact hclose.le.trans hradius
    · have haway : dyadicRadius r ≤ dist q p :=
        le_of_not_gt hclose
      have hd : 0 < dist q p :=
        (dyadicRadius_pos r).trans_le haway
      have hseparation :
          (η - ε) * (r : ℝ) +
            δ * ((r : ℝ) + Real.logb 2 (dist q p)) ≤
          (advisedPrecisionComplexityNat 2 A q r σ : ℝ) := by
        exact hSep (u 0 : ℝ)
          (a * x + b - (u 0 : ℝ) * x)
          (lineEnumeration_line_incidence a b x (u 0 : ℝ))
          (by simpa only [p, q] using haway)
          (by simpa only [p, q] using hwithin)
      have hupperQ :
          (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
            (η + ε) * (r : ℝ) + E := by
        show (advisedPrecisionComplexityNat 2 A q r σ : ℝ) ≤
          (η + ε) * (r : ℝ) + (c * Real.logb 2 ((r : ℝ) + 2) + c)
        rw [← add_assoc]
        exact hupper
      have hlog :=
        lineEnumeration_complexity_squeeze
          η ε δ E
          (advisedPrecisionComplexityNat 2 A q r σ : ℝ)
          (dist q p) r hupperQ hseparation
      have hupperV :
          (r : ℝ) + Real.logb 2 (dist q p) ≤ V := by
        apply (le_div_iff₀ hδ).2
        change ((r : ℝ) + Real.logb 2 (dist q p)) * δ ≤
          2 * ε * (r : ℝ) + E
        nlinarith only [hlog]
      exact localizedLine_dyadicScale r V (dist q p)
        hd hdOne hupperV
  have hNearCoarse :
      B * dyadicRadius r ≤ B * dyadicRadius s :=
    mul_le_mul_of_nonneg_left hradius hB
  have hgeometric :
      dist (rationalEuclideanPoint u) p ≤
        (B + 1) * dyadicRadius s := by
    have ht := dist_triangle (rationalEuclideanPoint u) q p
    have hpos := dyadicRadius_pos s
    nlinarith only [ht, hnear, hdistance, hNearCoarse, hpos]
  have hMin : k ≤ Nat.ceil V := min_le_right r (Nat.ceil V)
  have hMinReal : (k : ℝ) ≤ (Nat.ceil V : ℝ) := by
    exact_mod_cast hMin
  have hCeil : (Nat.ceil V : ℝ) ≤ V + 1 :=
    (Nat.ceil_lt_add_one hV).le
  have hsK : s + k = r := by
    dsimp [s]
    omega
  have hDiff : ((r : ℝ) - (s : ℝ)) = (k : ℝ) := by
    have hh : (s : ℝ) + (k : ℝ) = (r : ℝ) := by
      exact_mod_cast hsK
    linarith only [hh]
  have hRatio :
      2 * V = (4 * ε / δ) * (r : ℝ) +
        (2 / δ) * E := by
    dsimp [V]
    field_simp [ne_of_gt hδ]
    ring
  refine ⟨hs, hgeometric, ?_⟩
  linarith only [hMinReal, hCeil, hDiff, hRatio]

/-- A rational parameter code lying in a dyadic s-neighborhood
refines to precision r at a cost of two bits per lost scale
and one logarithmic precision overhead. The condition string
is arbitrary and is not promoted to an oracle.
Stull (2022), Lemma 6; Lutz–Stull (2020), Lemma 3.1. -/
theorem localizedLine_refinement_from_code
    (A : Set ℕ) (B : ℝ) :
    ∃ c : ℝ, ∀ (condition : BitString)
      (p : PlanePoint) (q : Fin 2 → ℚ)
      (r s : ℕ) (D : ℝ),
      s ≤ r →
      dist (rationalEuclideanPoint q) p ≤
        B * dyadicRadius s →
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 q) condition : ℝ) ≤ D →
      (advisedPrecisionComplexityNat 2 A p r condition : ℝ) ≤
        D + 2 * ((r : ℝ) - (s : ℝ)) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ :=
    advisedPrecisionComplexityNat_le_coarse_rationalCode
      2 (by decide) A B
  refine ⟨c, ?_⟩
  intro condition p q r s D hsr hnear hcost
  have hrefine := hc condition p q r s hsr hnear
  norm_num at hrefine ⊢
  linarith only [hrefine, hcost]

end Kolmogorov.PointToSet
