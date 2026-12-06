/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DaviesSelector
import EffectiveDimension.Optimal.DilutionScale
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Projections.LineSupported
import EffectiveDimension.Kakeya.SegmentGeometry

/-!
# A fibre inequality for vertical projections

For a planar set whose points `(x, z)` satisfy `x ∈ [0, 1]` and
`z ∈ [-1, 1]`, the Hausdorff dimension is at most one more than the
Hausdorff dimension of the set of second coordinates. The proof is
pointwise: the chain rule gives `K_r(x, z) ≤ K_r(z) + K_r(x) + O(log r)`,
and a bounded real has `K_r(x) ≤ r + O(log r)`. The point-to-set principle
turns the pointwise bound into the set bound.

This is the upper half of Stull's Lemma 28 (`dimH E ≤ 1 + s`): combined with
Lemma 27 for the direction `θ = π/2`, it bounds the dimension of the set.
The printed proof of the upper half uses an unproved step
`K(z | x) ≤ K(p_θ(x, z)) + o(r)`.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 28.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-! ### Lower dimension from frequent linear bounds -/

/-- If the precision complexity is frequently at most `t·r`, the lower point
dimension is at most `t`. -/
theorem lowerDimension_le_of_frequently_dyadic
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X)
    (t : ℝ) (h : ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤ t * r) :
    (staticPointDimensions P A x).1 ≤ ENNReal.ofReal t := by
  have hz : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [dimension_along_scales P A x dyadicRadius dyadicRadius_pos hz
    tendsto_log_dyadicRadius_succ_div]
  apply liminf_le_of_frequently_le'
  refine h.mono fun r hr => ?_
  rw [normalizedPrecisionComplexity, neg_logb_dyadicRadius]
  apply ENNReal.div_le_of_le_mul
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [← ENNReal.ofReal_mul' hr0, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hr

/-- Below a positive real strictly above the lower dimension, the precision
complexity is frequently at most that real times the precision. -/
theorem frequently_dyadic_lt_of_lowerDimension_lt
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X)
    (t : ℝ) (ht : 0 < t)
    (h : (staticPointDimensions P A x).1 < ENNReal.ofReal t) :
    ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ) < t * r := by
  have hz : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [dimension_along_scales P A x dyadicRadius dyadicRadius_pos hz
    tendsto_log_dyadicRadius_succ_div] at h
  refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) h).and_eventually
    (eventually_gt_atTop 0)).mono fun r ⟨hr, hrpos⟩ => ?_
  rw [normalizedPrecisionComplexity, neg_logb_dyadicRadius] at hr
  have hrne : ENNReal.ofReal (r : ℝ) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact_mod_cast hrpos
  have hlt := (ENNReal.div_lt_iff (Or.inl hrne)
    (Or.inl ENNReal.ofReal_ne_top)).1 hr
  rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_natCast] at hlt
  exact ((ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1)

/-! ### Bounded reals and plane points -/

/-- A real in `[0, 1]` has precision-`r` complexity at most `r` plus
logarithmic overhead. -/
theorem davies_unit_precision_upper (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne x)
        (dyadicRadius r) : ℝ) ≤ (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, h⟩ := davies_dyadic_precision_upper A
  refine ⟨C, hC, fun x hx0 hx1 r => ?_⟩
  set N : ℕ := ⌊(2 : ℝ) ^ (r + 1) * (x + 1)⌋₊ with hN
  have hp : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  have hnonneg : 0 ≤ (2 : ℝ) ^ (r + 1) * (x + 1) := by positivity
  have hfl1 : (N : ℝ) ≤ 2 ^ (r + 1) * (x + 1) := Nat.floor_le hnonneg
  have hfl2 : 2 ^ (r + 1) * (x + 1) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  apply h r r N x
  · have hNle : (N : ℝ) ≤ 2 ^ (r + 2) := by
      have : (2 : ℝ) ^ (r + 2) = 2 ^ (r + 1) * 2 := by ring
      nlinarith
    have : (N : ℝ) < 2 ^ (r + 3) := by
      have : (2 : ℝ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by ring
      have h2 : (0 : ℝ) < 2 ^ (r + 2) := by positivity
      linarith
    exact_mod_cast this
  · have hrad : dyadicRadius r = 2 / 2 ^ (r + 1) := by
      rw [dyadicRadius, inv_pow, pow_succ]
      field_simp
    rw [hrad, abs_lt]
    have e : x - ((N : ℝ) / 2 ^ (r + 1) - 1) =
        ((2 : ℝ) ^ (r + 1) * (x + 1) - N) / 2 ^ (r + 1) := by
      field_simp
      ring
    rw [e]
    constructor
    · rw [lt_div_iff₀ hp]
      have : -(2 / (2 : ℝ) ^ (r + 1)) * 2 ^ (r + 1) = -2 := by field_simp
      linarith
    · rw [div_lt_div_iff_of_pos_right hp]
      linarith

private theorem davies_euclideanOne_apply (z : ℝ) (j : Fin 1) :
    (euclideanOne z) j = z := rfl

/-- Pointwise fibre bound: `K_r(x, z) ≤ K_r(z) + r + O(log r)` for
`x ∈ [0, 1]` and `z ∈ [-1, 1]`. -/
theorem davies_planePoint_precision_upper (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x z : ℝ), 0 ≤ x → x ≤ 1 → -1 ≤ z → z ≤ 1 → ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) A (kakeyaPlanePoint x z)
        (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne z)
          (dyadicRadius r) : ℝ) + (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c₁, hc₁⟩ := euclideanPointChain_bounded_condition 1 1
    (by norm_num) (by norm_num) A
  obtain ⟨c₂, hc₂⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat
    1 1 (by norm_num) (by norm_num) A
  obtain ⟨C₃, hC₃, hc₃⟩ := davies_unit_precision_upper A
  refine ⟨18 + C₃ + |c₁| + c₂, by positivity, ?_⟩
  intro x z hx0 hx1 hz0 hz1 r
  have hy : ∀ j : Fin 1, (euclideanOne z) j ∈ Set.Icc (-1 : ℝ) 1 := fun j => by
    rw [davies_euclideanOne_apply]; exact ⟨hz0, hz1⟩
  have hchain := (hc₁ (euclideanOne x) (euclideanOne z) hy r).1
  have hcond : (conditionalPrecisionComplexityNat 1 1 (by norm_num) (by norm_num) A
      (euclideanOne x) (euclideanOne z) r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne x)
        (dyadicRadius r) : ℝ) + c₂ := by
    exact_mod_cast hc₂ (euclideanOne x) (euclideanOne z) r
  have hx := hc₃ x hx0 hx1 r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
  have hpt : kakeyaPlanePoint x z = euclideanAppend (euclideanOne x) (euclideanOne z) := rfl
  rw [hpt]
  have hc1 : c₁ ≤ |c₁| := le_abs_self c₁
  have hlogc : |c₁| * Real.logb 2 ((r : ℝ) + 2) ≥ 0 := by positivity
  have hlogc2 : (c₂ : ℝ) * Real.logb 2 ((r : ℝ) + 2) ≥ 0 := by positivity
  nlinarith

/-- Pointwise fibre inequality for lower dimensions. -/
theorem davies_planePoint_dimension_le (A : Set ℕ) {x z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    (staticPointDimensions (euclideanPresentation 2) A (kakeyaPlanePoint x z)).1 ≤
      (staticPointDimensions (euclideanPresentation 1) A (euclideanOne z)).1 + 1 := by
  obtain ⟨C, hC, hbound⟩ := davies_planePoint_precision_upper A
  set d := (staticPointDimensions (euclideanPresentation 1) A (euclideanOne z)).1
  by_cases hdtop : d = ⊤
  · rw [hdtop, top_add]; exact le_top
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  set t : ℝ := d.toReal + (ε : ℝ) / 2 with ht
  have hεr : (0 : ℝ) < ε := hε
  have htpos : 0 < t := by
    have := ENNReal.toReal_nonneg (a := d); simp only [ht]; linarith
  have hdt : d < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hdtop]
    exact (ENNReal.ofReal_lt_ofReal_iff htpos).2 (by simp only [ht]; linarith)
  have hfreq := frequently_dyadic_lt_of_lowerDimension_lt
    (euclideanPresentation 1) A (euclideanOne z) t htpos hdt
  have hlog := dilution_logError_eventually C ((ε : ℝ) / 2) (by positivity)
  have hw : ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 2) A (kakeyaPlanePoint x z)
        (dyadicRadius r) : ℝ) ≤ (d.toReal + 1 + ε) * r := by
    refine (hfreq.and_eventually hlog).mono fun r ⟨h1, h2⟩ => ?_
    have h3 := hbound x z hx0 hx1 hz0 hz1 r
    have : t * r = d.toReal * r + (ε : ℝ) / 2 * r := by simp only [ht]; ring
    nlinarith
  have hdim := lowerDimension_le_of_frequently_dyadic
    (euclideanPresentation 2) A (kakeyaPlanePoint x z) _ hw
  refine hdim.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) hεr.le, ENNReal.ofReal_add ENNReal.toReal_nonneg
    zero_le_one, ENNReal.ofReal_toReal hdtop, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

/-! ### The set inequality -/

/-- **Fibre inequality for the vertical projection.** If every point of a planar
set is `(x, z)` with `x ∈ [0, 1]` and `z ∈ [-1, 1]`, its Hausdorff dimension is
at most one more than that of its set of second coordinates. -/
theorem davies_dimH_le_snd_add_one (S : Set (ℝ × ℝ))
    (hS : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1) :
    dimH ((fun q : ℝ × ℝ => kakeyaPlanePoint q.1 q.2) '' S) ≤
      dimH (Prod.snd '' S) + 1 := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle realPresentation (Prod.snd '' S)
  refine (hausdorffLeSupPointDimension (euclideanPresentation 2) _ A).trans ?_
  refine iSup₂_le fun w hw => ?_
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨h1, h2, h3, h4⟩ := hS q hq
  refine (davies_planePoint_dimension_le A h1 h2 h3 h4).trans ?_
  rw [staticPointDimensions_real_euclideanOne]
  gcongr
  exact (le_iSup₂ (f := fun z (_ : z ∈ Prod.snd '' S) =>
    (staticPointDimensions realPresentation A z).1) q.2 ⟨q, hq, rfl⟩).trans hA

/-! ### Fibres of a projection in a general direction -/

/-- The linear map `(u, v) ↦ (u, (2v − c u)/s)`, which undoes the shear
`(x, z) ↦ (x, (c x + s z)/2)`. -/
noncomputable def daviesUnshear (c s : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun w := kakeyaPlanePoint (w 0) ((2 * w 1 - c * w 0) / s)
  map_add' u v := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, kakeyaPlanePoint_one, PiLp.add_apply]
      ring
  map_smul' a u := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, kakeyaPlanePoint_one, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      ring

theorem daviesUnshear_lipschitz (c s : ℝ) :
    ∃ K, LipschitzWith K (daviesUnshear c s) :=
  ⟨_, (LinearMap.toContinuousLinearMap (daviesUnshear c s)).lipschitzWith⟩

/-- Points of a set of plane points in `[0, 1]²` have the dimension of the
set at most one more than the dimension of its projection in any direction
`(c, s)` with `|c| ≤ 1` and `1/2 ≤ s ≤ 1`. -/
theorem davies_dimH_le_proj_add_one (c s : ℝ) (hc : |c| ≤ 1) (hs : 1 / 2 ≤ s)
    (hs1 : s ≤ 1) (S : Set (ℝ × ℝ))
    (hS : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) :
    dimH ((fun q : ℝ × ℝ => kakeyaPlanePoint q.1 q.2) '' S) ≤
      dimH ((fun q : ℝ × ℝ => c * q.1 + s * q.2) '' S) + 1 := by
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => kakeyaPlanePoint q.1 q.2
  set g : ℝ × ℝ → ℝ := fun q => c * q.1 + s * q.2
  set F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, g q / 2)
  have hs0 : s ≠ 0 := by linarith
  have hT : ∀ q ∈ F '' S, 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hS q hq
    have hcx : |c * q.1| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h1]
      nlinarith [abs_nonneg c]
    have := abs_le.1 hcx
    refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [F, g] <;> nlinarith
  have hsub : P '' S ⊆ daviesUnshear c s '' (P '' (F '' S)) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨P (F q), ⟨F q, ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
    ext i
    fin_cases i
    · simp [P, F, daviesUnshear]
    · simp only [P, F, g, daviesUnshear, LinearMap.coe_mk, AddHom.coe_mk, Fin.mk_one,
        kakeyaPlanePoint_one, kakeyaPlanePoint_zero]
      field_simp
      ring
  obtain ⟨K, hK⟩ := daviesUnshear_lipschitz c s
  have hhalf : LipschitzWith 1 (fun t : ℝ => t / 2) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div,
      abs_two]
    linarith [abs_nonneg (a - b)]
  have hsnd : Prod.snd '' (F '' S) = (fun t : ℝ => t / 2) '' (g '' S) := by
    rw [Set.image_image, Set.image_image]
  calc dimH (P '' S)
      ≤ dimH (daviesUnshear c s '' (P '' (F '' S))) := dimH_mono hsub
    _ ≤ dimH (P '' (F '' S)) := hK.dimH_image_le _
    _ ≤ dimH (Prod.snd '' (F '' S)) + 1 := davies_dimH_le_snd_add_one _ hT
    _ ≤ dimH (g '' S) + 1 := by
      rw [hsnd]
      exact add_le_add (hhalf.dimH_image_le _) le_rfl

/-- The scalar projection onto `(c, s)` of a plane point. -/
theorem projectionScalar_kakeyaPlanePoint (c s x z : ℝ) :
    projectionScalar (kakeyaPlanePoint c s) (kakeyaPlanePoint x z) = c * x + s * z := by
  simp only [projectionScalar, PiLp.inner_apply, Fin.sum_univ_two, kakeyaPlanePoint_zero,
    Fin.isValue, kakeyaPlanePoint_one, RCLike.inner_apply, conj_trivial]
  ring

end Kolmogorov.PointToSet
