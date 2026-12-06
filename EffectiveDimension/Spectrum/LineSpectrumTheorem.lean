/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.HighDimensionIndexedRates
import EffectiveDimension.Spectrum.LowDimensionSpectrum
import EffectiveDimension.Spectrum.LineSpectrumEndpoints
import EffectiveDimension.Spectrum.SparseScales
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Lower dimension spectra of planar lines

The indexed rate construction supplies the higher-parameter
interior spectrum. Relative randomness gives the dimension-two
endpoint; the lower-dimensional spectrum supplies the other case.
Stull (2022), Theorems 9 and 14;
Lutz–Stull (2020), Theorem 1.1.
-/

namespace Kolmogorov.PointToSet

open Filter Topology Kolmogorov
open scoped Topology ENNReal Computability BigOperators
open Kolmogorov.Gale
  (natRate frequently_real_lt_of_liminf_natRate_lt)

/-- The dyadic lower point dimension is the liminf of natural
precision complexities divided by precision.
Lutz–Stull (2020), Section 3. -/
private theorem highSpectrum_dimension_eq_natRate
    (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation n) A z).1 =
      liminf (natRate (fun r : ℕ =>
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius r))) atTop := by
  rw [staticPointDimension_dyadic_succ_liminf]
  calc
    liminf (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
        ((r + 1 : ℕ) : ℝ≥0∞)) atTop =
      liminf (fun r : ℕ =>
        natRate (fun k : ℕ =>
          precisionComplexityNat (euclideanPresentation n) A z
            (dyadicRadius k)) (r + 1)) atTop := rfl
    _ = liminf (natRate (fun k : ℕ =>
      precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius k))) atTop :=
      liminf_nat_add _ 1

/-- Eventual linear lower complexity bounds imply the
corresponding lower effective point dimension.
Lutz–Stull (2020), Section 3; Stull (2022), Theorem 9. -/
private theorem highSpectrum_dimension_ge_of_rate
    (A : Set ℕ) (z : RealPoint) (s : ℝ)
    (hlow : ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (s - ζ) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A z
          (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal s ≤
      (staticPointDimensions (euclideanPresentation 1) A z).1 := by
  by_contra hnot
  have hlt :
      (staticPointDimensions (euclideanPresentation 1) A z).1 <
        ENNReal.ofReal s := lt_of_not_ge hnot
  obtain ⟨t, ht0, hbelow, habove⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp hlt
  have ht : t < s :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mp habove
  let ζ : ℝ := (s - t) / 2
  have hζ : 0 < ζ := by
    dsimp only [ζ]
    linarith only [ht]
  have htζ : t < s - ζ := by
    dsimp only [ζ]
    linarith only [ht]
  let f : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 1) A z
      (dyadicRadius r)
  have hlim :
      liminf (natRate f) atTop < ENNReal.ofReal t := by
    rw [← highSpectrum_dimension_eq_natRate 1 A z]
    exact hbelow
  have hf :
      ∃ᶠ r : ℕ in atTop, (f r : ℝ) < t * (r : ℝ) :=
    frequently_real_lt_of_liminf_natRate_lt f t hlim
  obtain ⟨R, hR⟩ := hlow ζ hζ
  have hevent :
      ∀ᶠ r : ℕ in atTop,
        (s - ζ) * (r : ℝ) ≤ (f r : ℝ) := by
    filter_upwards [eventually_ge_atTop R] with r hr
    exact hR r hr
  obtain ⟨r, ⟨hrlow, hrhigh, hrpos⟩⟩ :=
    (hf.and_eventually
      (hevent.and (eventually_ge_atTop (1 : ℕ)))).exists
  have hr : 0 < (r : ℝ) := by
    have hnat : 0 < r := by omega
    exact_mod_cast hnat
  have hmul : t * (r : ℝ) < (s - ζ) * (r : ℝ) :=
    mul_lt_mul_of_pos_right htζ hr
  linarith only [hrlow, hrhigh, hmul]

/-- A relatively prefix-random one-coordinate point has lower
effective dimension at least one relative to its oracle.
Stull (2022), Section 4, relative random endpoint. -/
private theorem highSpectrum_relativeRandom_dimension
    (A : Set ℕ) (z : RealPoint)
    (hz : IsRelativePrefixRandom A z) :
    (1 : ℝ≥0∞) ≤
      (staticPointDimensions (euclideanPresentation 1) A z).1 := by
  obtain ⟨_, _, C, _hC, hLower⟩ := hz
  have hrate : ∀ ζ : ℝ, 0 < ζ →
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (1 - ζ) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A z
          (dyadicRadius r) : ℝ) := by
    intro ζ hζ
    obtain ⟨R, hR⟩ :=
      eventually_logarithmic_precision_bound C ζ hζ
    refine ⟨R, ?_⟩
    intro r hr
    have hlog := hR r hr
    have hh := hLower r
    linarith only [hlog, hh]
  simpa only [ENNReal.ofReal_one] using
    highSpectrum_dimension_ge_of_rate A z 1 hrate

/-- A fixed zero first coordinate and a rational integer
translation of a finite binary word define a computable
rational code for a vertical line parameter point.
Lutz–Lutz (2018), Section 4, rational-grid coding. -/
private def highSpectrum_verticalCode
    (q : ℚ) (w : BitString) : BitString :=
  rationalEuclideanVectorCode 2
    (fun j : Fin 2 => if j = 0 then 0 else q + Kolmogorov.bitsValue w)

private theorem highSpectrum_verticalCode_computable (q : ℚ) :
    Computable (highSpectrum_verticalCode q) := by
  have hbits : Computable (fun w : BitString =>
      Kolmogorov.bitsValue w) :=
    Kolmogorov.computable_bitsValue
  have hshift : Computable (fun w : BitString =>
      q + Kolmogorov.bitsValue w) := by
    have h := computable₂_ratAdd.comp (Computable.const q) hbits
    exact h
  have hcoord (j : Fin 2) :
      Computable (fun w : BitString =>
        if j = 0 then (0 : ℚ) else q + Kolmogorov.bitsValue w) := by
    fin_cases j
    · exact (Computable.const (0 : ℚ)).of_eq (fun w => by simp)
    · exact hshift.of_eq (fun w => by simp)
  have hvec : Computable (fun w : BitString =>
      fun j : Fin 2 =>
        if j = 0 then (0 : ℚ) else q + Kolmogorov.bitsValue w) :=
    computable_rational_coordinates _ hcoord
  have h := (rationalEuclideanVectorCode_computable 2).comp hvec
  exact h

/-- Coding a parameter vector with rational first coordinate zero
costs at most its finite binary second-coordinate prefix, up to
two logarithms and a constant.
Lutz–Lutz (2018), Theorem 3, rational precision coding. -/
private theorem highSpectrum_vertical_precision_upper (b : ℝ) :
    ∃ C : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters 0 b) (dyadicRadius r) : ℝ) ≤
      (r : ℝ) + 2 * Real.logb 2 ((r : ℝ) + 1) + C := by
  let m : ℤ := ⌊b⌋
  let t : ℝ := b - (m : ℝ)
  let u : ℕ → Bool := signedBinaryBit t
  have ht0 : 0 ≤ t := by
    dsimp only [t, m]
    exact sub_nonneg.mpr (Int.floor_le b)
  have ht1 : t < 1 := by
    dsimp only [t, m]
    have h := Int.lt_floor_add_one b
    linarith only [h]
  have hcan : HasCanonicalBinaryExpansion u :=
    signedBinaryBit_canonical t
  have hreal : binaryReal u = t :=
    binaryReal_signedBinaryBit t ht0 ht1
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_map_le ∅
      (highSpectrum_verticalCode (m : ℚ))
      (highSpectrum_verticalCode_computable (m : ℚ))
  obtain ⟨cLit, hLit⟩ := oracleComplexity_le_length_add_log ∅
  refine ⟨cLit + (cMap : ℝ), ?_⟩
  intro r
  let w : BitString := binaryPrefix u r
  let p : Fin 2 → ℚ :=
    fun j => if j = 0 then 0 else (m : ℚ) + Kolmogorov.bitsValue w
  have hlow :=
    (slopeRecovery_binary_prefix_bounds u r).1
  have hhigh := binaryReal_prefix_strict_upper u hcan r
  have hlow' :
      0 ≤ t - ((Kolmogorov.bitsValue w : ℚ) : ℝ) := by
    simpa only [hreal, w] using sub_nonneg.mpr hlow
  have hhigh' :
      t - ((Kolmogorov.bitsValue w : ℚ) : ℝ) <
        dyadicRadius r := by
    have hradius :
        (1 : ℝ) / (2 : ℝ) ^ r = dyadicRadius r := by
      simp [dyadicRadius, inv_pow]
    rw [hreal, hradius] at hhigh
    dsimp only [w]
    linarith only [hhigh]
  have herror :
      |(((m : ℚ) + Kolmogorov.bitsValue w : ℚ) : ℝ) - b| <
        dyadicRadius r := by
    have heq :
        (((m : ℚ) + Kolmogorov.bitsValue w : ℚ) : ℝ) - b =
          ((Kolmogorov.bitsValue w : ℚ) : ℝ) - t := by
      dsimp only [t]
      push_cast
      ring
    rw [heq, abs_sub_comm, abs_of_nonneg hlow']
    exact hhigh'
  have hdistSq :
      dist (rationalEuclideanPoint p) (lineParameters 0 b) ^ 2 =
        ((((m : ℚ) + Kolmogorov.bitsValue w : ℚ) : ℝ) - b) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [p, rationalEuclideanPoint_apply,
      lineParameters_zero, lineParameters_one,
      Real.dist_eq, sq_abs]
  have herrorSq :
      ((((m : ℚ) + Kolmogorov.bitsValue w : ℚ) : ℝ) - b) ^ 2 <
        (dyadicRadius r) ^ 2 := by
    have hsq :=
      (sq_lt_sq₀ (abs_nonneg _) (dyadicRadius_pos r).le).mpr herror
    simpa only [sq_abs] using hsq
  have hnear :
      dist (rationalEuclideanPoint p) (lineParameters 0 b) <
        dyadicRadius r := by
    have hnonneg : 0 ≤ dist (rationalEuclideanPoint p)
        (lineParameters 0 b) := dist_nonneg
    have hpos : 0 < dyadicRadius r := dyadicRadius_pos r
    nlinarith only [hdistSq, herrorSq, hnonneg, hpos]
  have hPrecision :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters 0 b) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity ∅ (highSpectrum_verticalCode (m : ℚ) w) : ℝ) := by
    exact_mod_cast (euclideanPrecisionComplexity_le_rationalVectorCode
      ∅ 2 (lineParameters 0 b) r p (by simpa only [p] using hnear))
  have hMapNat :
      oracleComplexity ∅ (highSpectrum_verticalCode (m : ℚ) w) ≤
        oracleComplexity ∅ w + cMap := by
    simpa only [oracleComplexity] using hMap w []
  have hMapReal :
      (oracleComplexity ∅ (highSpectrum_verticalCode (m : ℚ) w) : ℝ) ≤
        (oracleComplexity ∅ w : ℝ) + (cMap : ℝ) := by
    exact_mod_cast hMapNat
  have hLiteral :
      (oracleComplexity ∅ w : ℝ) ≤
        (r : ℝ) + 2 * Real.logb 2 ((r : ℝ) + 1) + cLit := by
    simpa only [w, binaryPrefix_length, Nat.cast_add, Nat.cast_one]
      using hLit w
  linarith only [hPrecision, hMapReal, hLiteral]

/-- A vector with one constant rational coordinate has
lower dimension at most one: a finite binary word describes
its other coordinate with negligible logarithmic overhead.
Lutz–Lutz (2018), Section 4, one-coordinate coding. -/
private theorem highSpectrum_zeroSlope_dimension_le_one
    (b d : ℝ) (hd : 1 < d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters 0 b)).1 = ENNReal.ofReal d) : False := by
  obtain ⟨C, hUpper⟩ := highSpectrum_vertical_precision_upper b
  let ε : ℝ := (d - 1) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith only [hd]
  have hdNonneg : 0 ≤ d := by linarith only [hd]
  obtain ⟨cLower, hLower⟩ :=
    staticPointDimension_linear_lower
      2 ∅ (lineParameters 0 b) d hdNonneg
      (by rw [hDim]) ε hε
  let δ : ℝ := (d - 1) / 4
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith only [hd]
  let E : ℝ := |C| + |cLower| + 10
  have _hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  obtain ⟨R, hR⟩ :=
    eventually_logarithmic_precision_bound E δ hδ
  let r : ℕ := max R 1
  have hrR : R ≤ r := le_max_left _ _
  have hrPos : (0 : ℝ) < (r : ℝ) := by
    have hh : 0 < r := by
      dsimp only [r]
      omega
    exact_mod_cast hh
  have hLogPos :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hLogMono :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    linarith
  have hCoeff : 2 ≤ E := by
    dsimp only [E]
    linarith only [abs_nonneg C, abs_nonneg cLower]
  have hScale :=
    mul_le_mul_of_nonneg_right hCoeff hLogPos
  have hLogMult :=
    mul_le_mul_of_nonneg_left hLogMono
      (by norm_num : (0 : ℝ) ≤ 2)
  have hConst : C + cLower ≤ E := by
    dsimp only [E]
    linarith only [le_abs_self C, le_abs_self cLower]
  have hBudget := hR r hrR
  have hUpperR := hUpper r
  have hLowerR := hLower r
  have hgap := mul_pos hδ hrPos
  dsimp only [ε, δ] at hLowerR hBudget hgap
  linarith only [hUpperR, hLowerR, hBudget,
    hScale, hLogMult, hConst, hrPos, hgap]

/-- When the line-parameter dimension exceeds one, its
lower-dimensional line spectrum realizes every 1+s for
0 ≤ s < 1 by indexed rational copying rates.
Stull (2022), Theorem 14, high-dimension interior spectrum. -/
theorem highDimension_lineSpectrum_of_limit
    (a b d s : ℝ) (hd : 1 < d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 ≤ s ∧ s < 1) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal (1 + s) := by
  have ha : a ≠ 0 := by
    intro hz
    subst a
    exact highSpectrum_zeroSlope_dimension_le_one b d hd hDim
  have hdNonneg : 0 ≤ d := by linarith only [hd]
  obtain ⟨d', hd'0, hd'2, hd'Eq⟩ :=
    lineParameterDimension_finite ∅ a b
  have hdEq : ENNReal.ofReal d = ENNReal.ofReal d' := by
    calc
      ENNReal.ofReal d = lineParameterLowerDimension ∅ a b := hDim.symm
      _ = ENNReal.ofReal d' := hd'Eq
  have hdRealEq : d = d' := by
    have hh := congrArg ENNReal.toReal hdEq
    simpa only [ENNReal.toReal_ofReal hdNonneg,
      ENNReal.toReal_ofReal hd'0] using hh
  have hd2 : d ≤ 2 := by
    rw [hdRealEq]
    exact hd'2
  have haAbs : 0 < |a| := abs_pos.mpr ha
  obtain ⟨k, hK⟩ :=
    reciprocalRecovery_threshold (|a| / 2) (half_pos haAbs)
  let β : ℝ := dyadicRadius k / |a|
  let lam : ℝ := a * β
  have hβPos : 0 < β := by
    dsimp only [β]
    exact div_pos (dyadicRadius_pos k) haAbs
  have hβSmall : β < 1 / 8 := by
    have hEight : 8 * dyadicRadius k < |a| := by
      linarith only [hK]
    have hh : dyadicRadius k < (1 / 8 : ℝ) * |a| := by
      linarith only [hEight]
    exact (div_lt_iff₀ haAbs).mpr hh
  have hβ : 0 < β ∧ β < 1 / 8 := ⟨hβPos, hβSmall⟩
  have hlam : a * β = lam := rfl
  have hrad : dyadicRadius k = ((2 : ℝ) ^ k)⁻¹ := by
    simp only [dyadicRadius, inv_pow]
  have hDyadic : ∃ e : ℤ, ∃ j : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
    by_cases hapos : 0 < a
    · have hl : lam = dyadicRadius k := by
        dsimp only [lam, β]
        rw [abs_of_pos hapos]
        field_simp [ha]
      refine ⟨1, k, ?_⟩
      rw [hl, hrad]
      norm_num
    · have haneg : a < 0 := by
        have hle : a ≤ 0 := le_of_not_gt hapos
        exact lt_of_le_of_ne hle ha
      have hl : lam = -dyadicRadius k := by
        dsimp only [lam, β]
        rw [abs_of_neg haneg]
        field_simp [ha]
      refine ⟨-1, k, ?_⟩
      rw [hl, hrad]
      norm_num
  obtain ⟨base, hbase, hgap, hProfile⟩ :=
    exists_highDimensionIndexedRate s hs
  let rate : ℕ → ℚ := highDimensionIndexedRate s base
  let gamma : ℕ → ℚ := highDimensionFreshTolerance
  let tau : ℕ → ℚ := highDimensionCopyTolerance
  let A : Set ℕ := lineParameterOracle ∅ a b
  obtain ⟨y, hRandom⟩ := exists_isRelativePrefixRandom A
  obtain ⟨h, x, e, hmono, heNonneg, heZero, hLower, hWitness⟩ :=
    highDimension_indexed_rates
      a b d β lam s ⟨hd, hd2⟩ hDim ha hβ hlam hDyadic
      rate gamma tau hProfile y
      (by simpa only [A] using hRandom)
  refine ⟨x, ?_⟩
  apply highDimension_indexed_liminf a b s rate h x e
    hProfile.2.2.1 heZero hmono
  · refine ⟨1, ?_⟩
    intro j hj r hrPrev hrH
    exact hLower j (by omega) r hrPrev hrH
  · exact hWitness

/-- Every line with parameter lower dimension greater than one
contains a point of lower effective dimension exactly one.
Stull (2022), Theorem 14, zero-copying limit. -/
theorem highDimension_lineSpectrum_zero
    (a b d : ℝ) (hd : 1 < d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal 1 := by
  simpa only [add_zero] using
    (highDimension_lineSpectrum_of_limit a b d 0 hd hDim
      (by constructor <;> norm_num))

/-- Relative prefix randomness yields a point of lower effective
dimension two on every line whose parameter lower dimension
is strictly larger than one.
Stull (2022), Theorem 14, full-random endpoint;
Lutz–Stull (2020), Theorem 1.1. -/
theorem highDimension_lineSpectrum_fullRandom
    (a b d : ℝ) (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal 2 := by
  let A : Set ℕ := lineParameterOracle ∅ a b
  obtain ⟨y, hy⟩ := exists_isRelativePrefixRandom A
  have hOne : (1 : ℝ≥0∞) ≤
      (staticPointDimensions (euclideanPresentation 1) A y).1 :=
    highSpectrum_relativeRandom_dimension A y hy
  have hY : euclideanOne (y 0) = y := by
    apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := Fin.eq_zero j
    subst j
    rfl
  have hRelative :
      (1 : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation 1) A
          (euclideanOne (y 0))).1 := by
    rw [hY]
    exact hOne
  have hParameter :
      (1 : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation 2) ∅
          (lineParameters a b)).1 := by
    rw [hDim]
    have hh : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal d :=
      ENNReal.ofReal_le_ofReal hd.1.le
    simpa only [ENNReal.ofReal_one] using hh
  have hLower :=
    linePoint_dimension_lower_unrelativized a b (y 0)
  have hMin :
      (1 : ℝ≥0∞) ≤
        min (staticPointDimensions (euclideanPresentation 2) ∅
          (lineParameters a b)).1
          (staticPointDimensions (euclideanPresentation 1) A
            (euclideanOne (y 0))).1 :=
    le_min hParameter hRelative
  have hTwo :
      (2 : ℝ≥0∞) ≤
        (staticPointDimensions (euclideanPresentation 2) ∅
          (linePoint a b (y 0))).1 := by
    calc
      (2 : ℝ≥0∞) = (1 : ℝ≥0∞) + 1 := by norm_num
      _ ≤ (staticPointDimensions (euclideanPresentation 1) A
          (euclideanOne (y 0))).1 +
          min (staticPointDimensions (euclideanPresentation 2) ∅
            (lineParameters a b)).1
            (staticPointDimensions (euclideanPresentation 1) A
              (euclideanOne (y 0))).1 :=
        add_le_add hRelative hMin
      _ ≤ (staticPointDimensions (euclideanPresentation 2) ∅
          (linePoint a b (y 0))).1 := hLower
  have hUpper :=
    spectrum_plane_lowerDimension_le_two ∅ (linePoint a b (y 0))
  refine ⟨y 0, ?_⟩
  exact le_antisymm (by simpa only [ENNReal.ofReal_ofNat] using hUpper)
    (by simpa only [ENNReal.ofReal_ofNat] using hTwo)


/-- Every value between one and two is attained on a line whose
parameter dimension exceeds one; the upper endpoint is given
by relative prefix randomness.
Stull (2022), Theorem 14. -/
theorem highDimension_lineSpectrum
    (a b d s : ℝ) (hd : 1 < d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 ≤ s ∧ s ≤ 1) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal (1 + s) := by
  rcases lt_or_eq_of_le hs.2 with hslt | hsone
  · exact highDimension_lineSpectrum_of_limit
      a b d s hd.1 hDim ⟨hs.1, hslt⟩
  · subst s
    simpa only [one_add_one_eq_two] using
      highDimension_lineSpectrum_fullRandom a b d hd hDim

/-- The minimum of the parameter dimension and one commutes
with the nonnegative-real inclusion into extended nonnegative
reals. Stull (2022), Theorems 9 and 14, spectrum endpoint. -/
private theorem highSpectrum_ofReal_min_one
    (d : ℝ) :
    ENNReal.ofReal (min d 1) =
      min (ENNReal.ofReal d) (1 : ℝ≥0∞) := by
  by_cases hle : d ≤ 1
  · have hle' :
        ENNReal.ofReal d ≤ (1 : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_le_ofReal hle)
    rw [min_eq_left hle, min_eq_left hle']
  · have hge : 1 ≤ d := le_of_not_ge hle
    have hge' :
        (1 : ℝ≥0∞) ≤ ENNReal.ofReal d := by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_le_ofReal hge)
    rw [min_eq_right hge, min_eq_right hge',
      ENNReal.ofReal_one]

/-- If the line parameter dimension is a finite real d between
zero and two, the line realizes min(d,1)+s for every s∈[0,1].
Stull (2022), main spectrum assertion; Theorems 9 and 14. -/
theorem lineSpectrum_contains_unit_interval_real
    (a b d s : ℝ) (hd : 0 ≤ d ∧ d ≤ 2)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 ≤ s ∧ s ≤ 1) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal (min d 1 + s) := by
  by_cases hle : d ≤ 1
  · obtain ⟨x, hx⟩ :=
      lowDimension_lineSpectrum a b d s ⟨hd.1, hle⟩ hDim hs
    refine ⟨x, ?_⟩
    simpa only [min_eq_left hle] using hx
  · have hgt : 1 < d := lt_of_not_ge hle
    obtain ⟨x, hx⟩ :=
      highDimension_lineSpectrum a b d s ⟨hgt, hd.2⟩ hDim hs
    refine ⟨x, ?_⟩
    simpa only [min_eq_right hgt.le] using hx

/-- Every planar affine line contains the unit interval of
effective dimensions beginning at min(dim(a,b),1).
Stull (2022), spectrum conjecture following Theorems 9 and 14. -/
theorem lineSpectrum_contains_unit_interval
    (a b s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 =
      min (lineParameterLowerDimension ∅ a b) (1 : ℝ≥0∞) +
        ENNReal.ofReal s := by
  obtain ⟨d, hd0, hd2, hDim⟩ :=
    lineParameterDimension_finite ∅ a b
  have hParam :
      (staticPointDimensions (euclideanPresentation 2) ∅
        (lineParameters a b)).1 = ENNReal.ofReal d := by
    simpa only [lineParameterLowerDimension] using hDim
  obtain ⟨x, hx⟩ :=
    lineSpectrum_contains_unit_interval_real
      a b d s ⟨hd0, hd2⟩ hParam hs
  have hBase : 0 ≤ min d 1 :=
    le_min hd0 (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨x, ?_⟩
  rw [hx, ENNReal.ofReal_add hBase hs.1]
  have hmin := highSpectrum_ofReal_min_one d
  simpa only [hDim] using congrArg
    (fun q : ℝ≥0∞ => q + ENNReal.ofReal s) hmin

/-- The entire closed unit interval is included in the
lower effective-dimension spectrum of the line.
Stull (2022), spectrum interval following Theorems 9 and 14. -/
theorem lineSpectrum_unit_interval_subset (a b : ℝ) :
    Set.Icc
      (min (lineParameterLowerDimension ∅ a b) (1 : ℝ≥0∞))
      (min (lineParameterLowerDimension ∅ a b) (1 : ℝ≥0∞) +
        (1 : ℝ≥0∞)) ⊆
      lineDimensionSpectrum a b := by
  intro q hq
  obtain ⟨d, hd0, hd2, hDim⟩ :=
    lineParameterDimension_finite ∅ a b
  let base : ℝ := min d 1
  have hb0 : 0 ≤ base := by
    dsimp only [base]
    exact le_min hd0 (by norm_num : (0 : ℝ) ≤ 1)
  have hbase :
      ENNReal.ofReal base =
        min (lineParameterLowerDimension ∅ a b) (1 : ℝ≥0∞) := by
    rw [hDim]
    simpa only [base] using highSpectrum_ofReal_min_one d
  have hstart : ENNReal.ofReal base ≤ q := by
    calc
      ENNReal.ofReal base =
          min (lineParameterLowerDimension ∅ a b) (1 : ℝ≥0∞) :=
        hbase
      _ ≤ q := (Set.mem_Icc.mp hq).1
  have hstop : q ≤ ENNReal.ofReal (base + 1) := by
    calc
      q ≤ min (lineParameterLowerDimension ∅ a b)
            (1 : ℝ≥0∞) + (1 : ℝ≥0∞) :=
        (Set.mem_Icc.mp hq).2
      _ = ENNReal.ofReal base + ENNReal.ofReal (1 : ℝ) := by
        rw [← hbase, ENNReal.ofReal_one]
      _ = ENNReal.ofReal (base + 1) :=
        (ENNReal.ofReal_add hb0 (by norm_num : (0 : ℝ) ≤ 1)).symm
  have hqTop : q ≠ ⊤ := by
    have hlimit : ENNReal.ofReal (base + 1) < ⊤ := by simp
    exact (lt_of_le_of_lt hstop hlimit).ne
  have hlowReal : base ≤ q.toReal := by
    have hh := ENNReal.toReal_mono hqTop hstart
    simpa only [ENNReal.toReal_ofReal hb0] using hh
  have hhighReal : q.toReal ≤ base + 1 := by
    have hh := ENNReal.toReal_mono
      (by simp : ENNReal.ofReal (base + 1) ≠ ⊤) hstop
    have hnonneg : 0 ≤ base + 1 := by linarith only [hb0]
    simpa only [ENNReal.toReal_ofReal hnonneg] using hh
  let s : ℝ := q.toReal - base
  have hs : 0 ≤ s ∧ s ≤ 1 := by
    dsimp only [s]
    constructor <;> linarith only [hlowReal, hhighReal]
  have hrep : ENNReal.ofReal (base + s) = q := by
    have heq : base + s = q.toReal := by
      dsimp only [s]
      ring
    rw [heq]
    exact ENNReal.ofReal_toReal hqTop
  obtain ⟨x, hx⟩ :=
    lineSpectrum_contains_unit_interval a b s hs
  have htarget :
      min (lineParameterLowerDimension ∅ a b) (1 : ℝ≥0∞) +
        ENNReal.ofReal s = q := by
    calc
      min (lineParameterLowerDimension ∅ a b) (1 : ℝ≥0∞) +
          ENNReal.ofReal s =
        ENNReal.ofReal base + ENNReal.ofReal s := by rw [← hbase]
      _ = ENNReal.ofReal (base + s) :=
        (ENNReal.ofReal_add hb0 hs.1).symm
      _ = q := hrep
  change ∃ x : ℝ,
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b x)).1 = q
  exact ⟨x, hx.trans htarget⟩

end Kolmogorov.PointToSet
