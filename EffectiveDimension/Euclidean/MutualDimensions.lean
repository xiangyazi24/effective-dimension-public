/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionalDimensionRobustness
import EffectiveDimension.Euclidean.PrecisionOutputSensitivity
import EffectiveDimension.Euclidean.MutualLemmaEight
import EffectiveDimension.Euclidean.PointChainComparison
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Mutual-dimension inequalities for Euclidean points

The lower and upper mutual dimensions are the liminf and limsup of the finite signed mutual
information at precision r, divided by r. The lower mutual dimension is at least the lower
dimension of x minus the upper conditional dimension of x given y. The upper mutual dimension
is at most the upper dimension of x minus the lower conditional dimension. Both follow from a
logarithmic-error comparison of finite information with the difference of precision
complexities; the unrelativized case takes the empty oracle.

J. H. Lutz and N. Lutz, Algorithmic information, plane Kakeya sets, and conditional
dimension, Theorem 9.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

private theorem payloadLog_succ_tendsto :
    Tendsto (fun k : ℕ => Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) /
      ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) + 2) atTop atTop := by
    convert (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3) using 1
    funext k
    simp only [Function.comp_def]
    push_cast
    ring
  have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2)
    1 (-2) 1 one_ne_zero).comp hr
  convert h using 1
  funext k
  simp

private theorem bounded_normalized_precision
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ B : ℝ, ∀ᶠ k : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation d) A z (dyadicRadius (k + 1)) : ℝ) /
        ((k + 1 : ℕ) : ℝ) ≤ B := by
  obtain ⟨c, hc⟩ := fixedConditionPrecisionComplexity_output_sensitivity d A
  obtain ⟨b, hb⟩ := oracleNatComplexity_log_bound A
  let K₀ := fixedConditionPrecisionComplexityNat d A z 0 []
  refine ⟨d + 1, ?_⟩
  let H := fun k : ℕ =>
    (6 * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + (K₀ : ℝ) + c + b) /
      ((k + 1 : ℕ) : ℝ)
  have hH : Tendsto H atTop (𝓝 0) := by
    have hconst := (tendsto_const_div_atTop_nhds_zero_nat ((K₀ : ℝ) + c + b)).comp
      (tendsto_add_atTop_nat 1)
    have hs := ((tendsto_const_nhds (x := (6 : ℝ))).mul payloadLog_succ_tendsto).add hconst
    simp only [mul_zero, add_zero] at hs
    convert hs using 1
    funext k
    simp only [H, Function.comp_def, add_div]
    ring
  filter_upwards [hH.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with k hk
  let r := k + 1
  obtain ⟨q, hq, heq⟩ := fixedConditionPrecisionComplexityNat_attained d A z r []
  have hp : (precisionComplexityNat (euclideanPresentation d) A z (dyadicRadius r) : ℝ) ≤
      fixedConditionPrecisionComplexityNat d A z r [] := by
    rw [heq]
    exact_mod_cast euclideanPrecisionComplexity_le_rationalVectorCode A d z r q hq
  have ht : Nat.pair 0 r + 1 ≤ (r + 2) ^ 2 := by
    have hp' := Nat.succ_le_of_lt (Nat.pair_lt_max_add_one_sq 0 r)
    exact hp'.trans (Nat.pow_le_pow_left (by omega) _)
  have ht' : (Nat.pair 0 r : ℝ) + 1 ≤ ((r : ℝ) + 2) ^ 2 := by exact_mod_cast ht
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < (Nat.pair 0 r : ℝ) + 1 by positivity) ht'
  rw [Real.logb_pow] at hlog
  norm_num at hlog
  have hlog' : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hfixed := (hc z 0 r []).2
  simp only [Nat.zero_add] at hfixed
  have hbound : (precisionComplexityNat (euclideanPresentation d) A z (dyadicRadius r) : ℝ) ≤
      (d : ℝ) * r + (6 * Real.logb 2 ((r : ℝ) + 2) + (K₀ : ℝ) + c + b) := by
    linarith [hb (Nat.pair 0 r)]
  have hpos : (0 : ℝ) < r := by dsimp [r]; positivity
  have hdiv := (div_le_div_iff_of_pos_right hpos).2 hbound
  rw [add_div, mul_div_cancel_right₀ _ hpos.ne'] at hdiv
  exact hdiv.trans (add_le_add_right hk.le _)

private theorem limits_of_mutual_error (a b u e : ℕ → ℝ)
    (ha₀ : IsBoundedUnder (· ≥ ·) atTop a)
    (ha₁ : IsBoundedUnder (· ≤ ·) atTop a)
    (hb₀ : IsBoundedUnder (· ≥ ·) atTop b)
    (hb₁ : IsBoundedUnder (· ≤ ·) atTop b)
    (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ᶠ k in atTop, |u k - (a k - b k)| ≤ e k) :
    liminf a atTop - limsup b atTop ≤ liminf u atTop ∧
      limsup u atTop ≤ limsup a atTop - liminf b atTop := by
  have he₀ : IsBoundedUnder (· ≥ ·) atTop e :=
    isBoundedUnder_of_eventually_ge
      (((tendsto_const_nhds (x := (-1 : ℝ))).eventually_lt he (by norm_num)).mono
        fun _ h => h.le)
  have he₁ : IsBoundedUnder (· ≤ ·) atTop e :=
    isBoundedUnder_of_eventually_le ((he.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono
      fun _ h => h.le)
  obtain ⟨A₀, hA₀⟩ := ha₀
  obtain ⟨A₁, hA₁⟩ := ha₁
  obtain ⟨B₀, hB₀⟩ := hb₀
  obtain ⟨B₁, hB₁⟩ := hb₁
  have hlu : ∀ᶠ k in atTop, A₀ - B₁ - 1 ≤ u k := by
    filter_upwards [hA₀, hB₁, herr, he.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with k hA hB h hu
    dsimp at hA hB
    linarith [(abs_le.mp h).1]
  have huu : ∀ᶠ k in atTop, u k ≤ A₁ - B₀ + 1 := by
    filter_upwards [hA₁, hB₀, herr, he.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with k hA hB h hu
    dsimp at hA hB
    linarith [(abs_le.mp h).2]
  have hu₀ := isBoundedUnder_of_eventually_ge hlu
  have hu₁ := isBoundedUnder_of_eventually_le huu
  have ha₀ : IsBoundedUnder (· ≥ ·) atTop a := ⟨A₀, hA₀⟩
  have ha₁ : IsBoundedUnder (· ≤ ·) atTop a := ⟨A₁, hA₁⟩
  have hb₀ : IsBoundedUnder (· ≥ ·) atTop b := ⟨B₀, hB₀⟩
  have hb₁ : IsBoundedUnder (· ≤ ·) atTop b := ⟨B₁, hB₁⟩
  have hleft : ∀ᶠ k in atTop, a k ≤ (b + (e + u)) k :=
    herr.mono fun k hk => by dsimp; linarith [(abs_le.mp hk).1]
  have hright : ∀ᶠ k in atTop, (u + b) k ≤ (a + e) k :=
    herr.mono fun k hk => by dsimp; linarith [(abs_le.mp hk).2]
  have hlow₁ := liminf_le_liminf hleft ha₀
    (isBoundedUnder_le_add hb₁ (isBoundedUnder_le_add he₁ hu₁)).isCoboundedUnder_ge
  have hlow₂ := liminf_add_le hb₀ hb₁ (isBoundedUnder_ge_add he₀ hu₀)
    (isBoundedUnder_le_add he₁ hu₁).isCoboundedUnder_ge
  have hlow₃ := liminf_add_le he₀ he₁ hu₀ hu₁.isCoboundedUnder_ge
  rw [he.limsup_eq, zero_add] at hlow₃
  have hup₁ := le_limsup_add hu₁ hu₀.isCoboundedUnder_le hb₁ hb₀
  have hup₂ := limsup_le_limsup hright
    (isBoundedUnder_ge_add hu₀ hb₀).isCoboundedUnder_le (isBoundedUnder_le_add ha₁ he₁)
  have hup₃ := limsup_add_le ha₀ ha₁ he₀.isCoboundedUnder_le he₁
  rw [he.limsup_eq, add_zero] at hup₃
  constructor <;> linarith

/-- Lower and upper signed mutual dimensions, with the first point the
condition and the second the output. -/
noncomputable def euclideanMutualDimensions
    (m n : ℕ) (A : Set ℕ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  let u := fun k : ℕ =>
    (euclideanMutualInformation m n A y x (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)
  (liminf u atTop, limsup u atTop)


private theorem euclidean_dimension_dyadic_succ (d : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let f := fun k : ℕ =>
      (precisionComplexityNat (euclideanPresentation d) A x (dyadicRadius (k + 1)) : ℝ≥0∞) /
        ((k + 1 : ℕ) : ℝ≥0∞)
    (staticPointDimensions (euclideanPresentation d) A x).1 = liminf f atTop ∧
    (staticPointDimensions (euclideanPresentation d) A x).2 = limsup f atTop := by
  let g := fun r : ℕ => normalizedPrecisionComplexity (euclideanPresentation d) A x
    (dyadicRadius r)
  have hzero : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl := dimension_along_scales (euclideanPresentation d) A x dyadicRadius
    dyadicRadius_pos hzero tendsto_log_dyadicRadius_succ_div
  have hu := dimension_along_scales_upper (euclideanPresentation d) A x dyadicRadius
    dyadicRadius_pos hzero tendsto_log_dyadicRadius_succ_div
  have hg (r : ℕ) : g (r + 1) =
      (precisionComplexityNat (euclideanPresentation d) A x (dyadicRadius (r + 1)) : ℝ≥0∞) /
        ((r + 1 : ℕ) : ℝ≥0∞) := by
    dsimp [g]
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div _ _ _ _ (by omega),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  constructor
  · rw [hl, ← liminf_nat_add g 1]
    exact liminf_congr (Eventually.of_forall hg)
  · rw [hu, ← limsup_nat_add g 1]
    exact limsup_congr (Eventually.of_forall hg)

private theorem enatRealRatio_le (p : ℕ → ℕ) {B : ℝ}
    (hB : ∀ᶠ k : ℕ in atTop, (p k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ B) :
    ∀ᶠ k : ℕ in atTop, (p k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal B := by
  filter_upwards [hB] with k hk
  have hr : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  simpa only [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal hk

/-- Finite-information approximation with logarithmic error suffices for
both signed mutual-dimension inequalities. -/
theorem euclideanMutualDimensions_inequalities_of_log_error
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (happrox : ∃ C D : ℝ, ∀ᶠ r : ℕ in atTop,
      |(euclideanMutualInformation m n A x y r : ℝ) -
        ((precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius r) : ℝ) -
          (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ))| ≤
        C * Real.logb 2 ((r : ℝ) + 2) + D) :
    (staticPointDimensions (euclideanPresentation m) A x).1.toReal -
        (conditionalPrecisionDiagonalDimensions m n A x y).2.toReal ≤
      (euclideanMutualDimensions m n A x y).1 ∧
    (euclideanMutualDimensions m n A x y).2 ≤
      (staticPointDimensions (euclideanPresentation m) A x).2.toReal -
        (conditionalPrecisionDiagonalDimensions m n A x y).1.toReal := by
  let p := fun k : ℕ => precisionComplexityNat (euclideanPresentation m) A x (dyadicRadius (k + 1))
  let q := fun k : ℕ => conditionalPrecisionComplexityNat m n hm hn A x y (k + 1) (k + 1)
  let a := fun k : ℕ => (p k : ℝ) / ((k + 1 : ℕ) : ℝ)
  let b := fun k : ℕ => (q k : ℝ) / ((k + 1 : ℕ) : ℝ)
  let u := fun k : ℕ =>
    (euclideanMutualInformation m n A x y (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)
  let aE := fun k : ℕ => (p k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)
  let bE := fun k : ℕ => (q k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)
  obtain ⟨B, hB⟩ := bounded_normalized_precision m A x
  have ha₁ : ∀ᶠ k : ℕ in atTop, a k ≤ B := hB
  obtain ⟨c, hc⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat m n hm hn A
  have hb₁ : ∀ᶠ k : ℕ in atTop, b k ≤ B + (c : ℝ) := by
    filter_upwards [ha₁] with k hk
    have hnum : (q k : ℝ) ≤ (p k : ℝ) + c := by
      exact_mod_cast hc x y (k + 1)
    have hdenom : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ k + 1 by omega)
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hz := (div_le_div_iff_of_pos_right hpos).2 hnum
    rw [add_div] at hz
    have hdiv : (c : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ c :=
      div_le_self (by positivity) hdenom
    change (q k : ℝ) / _ ≤ B + (c : ℝ)
    exact hz.trans (add_le_add hk hdiv)
  obtain ⟨C, D, hCD⟩ := happrox
  let e := fun k : ℕ =>
    (C * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 2) + D) / ((k + 1 : ℕ) : ℝ)
  have he : Tendsto e atTop (𝓝 0) := by
    have hconst := (tendsto_const_div_atTop_nhds_zero_nat D).comp (tendsto_add_atTop_nat 1)
    have hs := ((tendsto_const_nhds (x := C)).mul payloadLog_succ_tendsto).add hconst
    simp only [mul_zero, add_zero] at hs
    simpa only [e, Function.comp_def, add_div, mul_div_assoc] using hs
  have herr : ∀ᶠ k in atTop, |u k - (a k - b k)| ≤ e k := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hCD] with k hk
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp [u, a, b, e, p, q]
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hpos]
    exact (div_le_div_iff_of_pos_right hpos).2 hk
  have ha₀ : IsBoundedUnder (· ≥ ·) atTop a :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => by
      dsimp [a]; positivity)
  have hb₀ : IsBoundedUnder (· ≥ ·) atTop b :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => by
      dsimp [b]; positivity)
  obtain ⟨hl, hu⟩ := limits_of_mutual_error a b u e ha₀
    (isBoundedUnder_of_eventually_le ha₁) hb₀ (isBoundedUnder_of_eventually_le hb₁) he herr
  have hau : ∀ᶠ k : ℕ in atTop, aE k ≤ ENNReal.ofReal B :=
    enatRealRatio_le p ha₁
  have hbu : ∀ᶠ k : ℕ in atTop, bE k ≤ ENNReal.ofReal (B + c) :=
    enatRealRatio_le q hb₁
  have haR : (fun k => (aE k).toReal) = a := by
    funext k
    simp only [aE, a, ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hbR : (fun k => (bE k).toReal) = b := by
    funext k
    simp only [bE, b, ENNReal.toReal_div, ENNReal.toReal_natCast]
  have haL := ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top hau
  have haU := ENNReal.limsup_toReal_eq ENNReal.ofReal_ne_top hau
  have hbL := ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top hbu
  have hbU := ENNReal.limsup_toReal_eq ENNReal.ofReal_ne_top hbu
  rw [haR] at haL haU
  rw [hbR] at hbL hbU
  obtain ⟨hdL, hdU⟩ := euclidean_dimension_dyadic_succ m A x
  have hpair := conditionalPrecisionDiagonalDimensions_eq m n hm hn A x y
  change conditionalPrecisionDiagonalDimensions m n A x y = (liminf bE atTop, limsup bE atTop)
    at hpair
  rw [hdL, hdU, hpair]
  simpa only [aE, euclideanMutualDimensions, u, haL, haU, hbL, hbU] using And.intro hl hu


/-- Lower mutual dimension is bounded below by lower point dimension
minus upper conditional dimension, and the dual upper bound also holds. -/
theorem euclideanMutualDimensions_inequalities
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation m) A x).1.toReal -
        (conditionalPrecisionDiagonalDimensions m n A x y).2.toReal ≤
      (euclideanMutualDimensions m n A x y).1 ∧
    (euclideanMutualDimensions m n A x y).2 ≤
      (staticPointDimensions (euclideanPresentation m) A x).2.toReal -
        (conditionalPrecisionDiagonalDimensions m n A x y).1.toReal := by
  obtain ⟨C, hC⟩ := euclideanMutualInformation_precision_compare A m n hm hn x y
  exact euclideanMutualDimensions_inequalities_of_log_error m n hm hn A x y
    ⟨28, C, Eventually.of_forall hC⟩

/-- The ordinary, unrelativized inequalities. -/
theorem euclideanMutualDimensions_inequalities_empty
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation m) ∅ x).1.toReal -
        (conditionalPrecisionDiagonalDimensions m n ∅ x y).2.toReal ≤
      (euclideanMutualDimensions m n ∅ x y).1 ∧
    (euclideanMutualDimensions m n ∅ x y).2 ≤
      (staticPointDimensions (euclideanPresentation m) ∅ x).2.toReal -
        (conditionalPrecisionDiagonalDimensions m n ∅ x y).1.toReal :=
  euclideanMutualDimensions_inequalities m n hm hn ∅ x y

end Kolmogorov.PointToSet
