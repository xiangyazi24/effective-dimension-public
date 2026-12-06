/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Kakeya.IncidenceDimension
import EffectiveDimension.Products.ConditionalUpperChain
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Euclidean.RationalTranslation

/-!
# Lutz–Lutz, Lemma 6, in the printed finite-complexity form

J. H. Lutz and N. Lutz, *Algorithmic information, plane Kakeya sets, and
conditional dimension* (arXiv:1511.00442v4; ACM TOCT 2018), Lemma 6:
for `m ∈ [0,1]` and every real `b`, for almost every `x ∈ [0,1]`,

  `liminf_{r→∞} (K_r(m, b, x) − K_r(b | m)) / r ≤ dim(x, mx + b)`.

`kakeyaIncidence_printed_ae` proves this relative to an arbitrary oracle
`A`. The left side is written with `ENNReal.ofReal` applied to the ratio;
`ofReal` is monotone and continuous, so this is the printed real liminf
truncated at `0`. The triple is the repository's `kakeyaTriplePoint m b x`,
whose coordinates are listed in the order `(x, b, m)`; precision complexity
is invariant under coordinate permutations up to an additive constant.

The proof bounds the left side by `dim(m) + 1` (two applications of the
finite-precision chain rule and the trivial bound on `K_r(x)`), and the
already formalized incidence inequality gives `dim(m) + 1 ≤ dim(x, mx+b)`
for almost every `x`. The intercept is reduced to `[0,1)` by an integer
translation, which does not change effective dimensions.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

private theorem kakeyaPlanePoint_intTranslate (x y : ℝ) (k : ℤ) :
    kakeyaPlanePoint x (y + k) =
      kakeyaPlanePoint x y + rationalTranslationVector ![(0 : ℚ), (k : ℚ)] := by
  ext j
  fin_cases j
  · simp [kakeyaPlanePoint, euclideanAppend, euclideanOne,
      rationalTranslationVector, Fin.append, Fin.addCases]
  · simp [kakeyaPlanePoint, euclideanAppend, euclideanOne,
      rationalTranslationVector, Fin.append, Fin.addCases]

/-- For every intercept, almost every `x ∈ [0,1]` satisfies
`dim^A(m) + 1 ≤ dim^A(x, mx + b)`. -/
theorem kakeyaIncidence_slope_add_one_ae
    (A : Set ℕ) (m b : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
      (staticPointDimensions (euclideanPresentation 1) A
          (euclideanOne m)).1 + 1 ≤
        (staticPointDimensions (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b))).1 := by
  have hb' : Int.fract b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩
  filter_upwards [kakeyaIncidence_dimension_ae A m (Int.fract b) hm hb',
    euclideanOne_point_dimensions_ae (kakeyaParameterOracle A m (Int.fract b))]
    with x hinc hpar
  have hpar1 : (staticPointDimensions (euclideanPresentation 1)
      (kakeyaParameterOracle A m (Int.fract b)) (euclideanOne x)).1 = 1 := by
    rw [hpar]
  rw [hpar1] at hinc
  have htrans : kakeyaPlanePoint x (m * x + b) =
      kakeyaPlanePoint x (m * x + Int.fract b) +
        rationalTranslationVector ![(0 : ℚ), ((⌊b⌋ : ℤ) : ℚ)] := by
    rw [← kakeyaPlanePoint_intTranslate]
    congr 1
    have h := Int.fract_add_floor b
    linarith
  rw [htrans, staticPointDimensions_rationalTranslation]
  exact hinc

/-- **Lutz–Lutz (2018), Lemma 6**, oracle-relative: for `m ∈ [0,1]`, every
real `b` and almost every `x ∈ [0,1]`,
`liminf (K_r(m,b,x) − K_r(b|m)) / r ≤ dim(x, mx + b)`. -/
theorem kakeyaIncidence_printed_ae
    (A : Set ℕ) (m b : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
      liminf (fun r : ℕ => ENNReal.ofReal
        (((precisionComplexityNat (euclideanPresentation 3) A
            (kakeyaTriplePoint m b x) (dyadicRadius r) : ℝ) -
          (conditionalPrecisionComplexityNat 1 1 one_pos one_pos A
            (euclideanOne b) (euclideanOne m) r r : ℝ)) / (r : ℝ))) atTop ≤
        (staticPointDimensions (euclideanPresentation 2) A
          (kakeyaPlanePoint x (m * x + b))).1 := by
  filter_upwards [kakeyaIncidence_slope_add_one_ae A m b hm,
    ae_restrict_mem measurableSet_Icc] with x hlow hxI
  refine le_trans ?_ hlow
  obtain ⟨c₁, hc₁⟩ := euclideanPointChain 1 2 one_pos two_pos A
    (euclideanOne x) (kakeyaParameterPoint m b)
  obtain ⟨c₂, hc₂⟩ := euclideanPointChain 1 1 one_pos one_pos A
    (euclideanOne b) (euclideanOne m)
  obtain ⟨c₃, hc₃⟩ :=
    conditionalPrecisionComplexityNat_le_precisionComplexityNat 1 2 one_pos two_pos A
  obtain ⟨C₄, hC₄, hc₄⟩ := euclidean_box_precision_upper 1 A
  have hx1 : ∀ j : Fin 1, (euclideanOne x) j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    simp only [euclideanOne, PiLp.toLp_apply, Set.mem_Icc]
    constructor <;> linarith [hxI.1, hxI.2]
  let E : ℝ := 36 + C₄
  let K₀ : ℝ := |c₁| + |c₂| + (c₃ : ℝ) + C₄
  let T : ℕ → ℝ := fun r =>
    (precisionComplexityNat (euclideanPresentation 3) A
      (kakeyaTriplePoint m b x) (dyadicRadius r) : ℝ)
  let Q : ℕ → ℝ := fun r =>
    (conditionalPrecisionComplexityNat 1 1 one_pos one_pos A
      (euclideanOne b) (euclideanOne m) r r : ℝ)
  let M : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 1) A (euclideanOne m)
      (dyadicRadius r)
  have hbound : ∀ r : ℕ,
      T r - Q r ≤ (M r : ℝ) + r + (E * Real.logb 2 ((r : ℝ) + 2) + K₀) := by
    intro r
    have h1 := (hc₁ r).1
    have h2 := (hc₂ r).1
    have h3 : (conditionalPrecisionComplexityNat 1 2 one_pos two_pos A
        (euclideanOne x) (kakeyaParameterPoint m b) r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne x)
          (dyadicRadius r) : ℝ) + c₃ := by
      exact_mod_cast hc₃ (euclideanOne x) (kakeyaParameterPoint m b) r
    have h4 := hc₄ (euclideanOne x) hx1 r
    have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith)
    change (precisionComplexityNat (euclideanPresentation (1 + 2)) A
        (euclideanAppend (euclideanOne x) (kakeyaParameterPoint m b))
          (dyadicRadius r) : ℝ) -
      (conditionalPrecisionComplexityNat 1 1 one_pos one_pos A
        (euclideanOne b) (euclideanOne m) r r : ℝ) ≤ _
    change (precisionComplexityNat (euclideanPresentation 2) A
        (kakeyaParameterPoint m b) (dyadicRadius r) : ℝ) ≤ _ at h2
    simp only [Nat.cast_one, one_mul] at h4
    have hc1 := le_abs_self c₁
    have hc2 := le_abs_self c₂
    simp only [E, K₀, M]
    nlinarith
  let F : ℕ → ℝ≥0∞ := fun k =>
    (M (k + 1) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)
  let D : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal
      ((E * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + K₀) / ((k + 1 : ℕ) : ℝ))
  let S : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal ((T r - Q r) / (r : ℝ))
  have hAt : ∀ k : ℕ, S (k + 1) ≤ (F k + 1) + D k := by
    intro k
    have hrpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiv : (T (k + 1) - Q (k + 1)) / ((k + 1 : ℕ) : ℝ) ≤
        (M (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) + 1 +
          (E * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + K₀) / ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hrpos]
      have h := hbound (k + 1)
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hrpos.ne'
      calc T (k + 1) - Q (k + 1)
          ≤ (M (k + 1) : ℝ) + ((k + 1 : ℕ) : ℝ) +
              (E * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + K₀) := h
        _ = ((M (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) + 1 +
              (E * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + K₀) /
                ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) := by
            field_simp
    have hF : ENNReal.ofReal ((M (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)) = F k := by
      simp only [F]
      rw [ENNReal.ofReal_div_of_pos hrpos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    calc S (k + 1)
        = ENNReal.ofReal ((T (k + 1) - Q (k + 1)) / ((k + 1 : ℕ) : ℝ)) := rfl
      _ ≤ ENNReal.ofReal ((M (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) + 1 +
            (E * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + K₀) /
              ((k + 1 : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hdiv
      _ ≤ ENNReal.ofReal ((M (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) + 1) + D k :=
          ENNReal.ofReal_add_le
      _ ≤ (ENNReal.ofReal ((M (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)) +
            ENNReal.ofReal 1) + D k := by
          gcongr
          exact ENNReal.ofReal_add_le
      _ = (F k + 1) + D k := by rw [hF, ENNReal.ofReal_one]
  have hZero : Tendsto D atTop (𝓝 (0 : ℝ≥0∞)) :=
    ConditionalUpperChain.overhead_succ_tendsto E K₀
  calc liminf S atTop
      = liminf (fun k => S (k + 1)) atTop := (liminf_nat_add S 1).symm
    _ ≤ liminf (fun k => (F k + 1) + D k) atTop :=
        liminf_le_liminf (Eventually.of_forall hAt)
          (by isBoundedDefault) (by isBoundedDefault)
    _ = liminf (fun k => F k + 1) atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero hZero _
    _ ≤ liminf F atTop + limsup (fun _ : ℕ => (1 : ℝ≥0∞)) atTop :=
        ConditionalUpperChain.liminf_add_le_liminf_add_limsup F _
    _ = (staticPointDimensions (euclideanPresentation 1) A
          (euclideanOne m)).1 + 1 := by
        rw [limsup_const, staticPointDimension_dyadic_succ_liminf]

end

end Kolmogorov.PointToSet
