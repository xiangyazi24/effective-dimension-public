/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma35
import EffectiveDimension.Distance.FiedlerStullTheorem5
import EffectiveDimension.Distance.FiedlerStullTheorem7
import EffectiveDimension.Distance.PinnedMeasureGridOracle
import EffectiveDimension.Dimension.PackingLipschitz
import EffectiveDimension.Projections.ProjectionOracleOrder
import EffectiveDimension.Projections.OptimalPackingOracle

/-!
# Fiedler–Stull (2309.11701), Theorem 4, weakened to `√2 - 1/2`

**Theorem 4 as printed.** If `E ⊆ ℝ²` is analytic with `dim_H E > 1`, then
`dim_P(Δ_x E) ≥ (12 - √2)/(8√2) ≈ 0.9357` for some `x ∈ E`.

The printed proof takes the minimum over `D` of the bound of Theorem 36, and the
second case of the proof of Theorem 36 is incomplete. What the paper
does prove is (32) of Lemma 35 at maximal precisions, which gives
`Dim^{A,x,B}(|x - y|) ≥ (D² - D + 2)/(2D) ≥ √2 - 1/2` with `D = Dim^A(y)`. With the
paper's reduction (§5.2) this proves

  `dim_P(Δ_x E) ≥ √2 - 1/2 ≈ 0.9142` for some `x ∈ E`

(`fiedlerStull_pinnedPacking_ge_sqrt_two_sub_half`).

**The effective step.** The packing oracle `B` of `Δ_x E` depends on the pin, so the
distance bound is needed relative to `Z = (A, x, B)`. Theorem 32's pair of bounds is
proved in conditional form (`fiedlerStull_theorem32_pair_conditional`) and holds
relative to every `Z` above `(A, x)` that does not lower the complexity of `y`
(`PinnedRetains A Z y`, the paper's (C3) of §4.5). `fiedlerStullLemma35_oracle` and
`fiedlerStullLemma35_packing_oracle` are (32) and its packing form for such `Z`.

**The reduction.** A compact Frostman piece `K ⊆ E` of exponent `t > 1` is split into
two Frostman measures `m₀, m₁` with disjoint supports. One oracle `A` makes every
retention statement co-null for `m₀ + m₁`, for every oracle `J` at once
(`pinnedRetains_ae_all`). The paper chooses a pin `x` with "minimal or nearly
minimal" `Dim^A(x)` so that `{y : Dim^A(x) ≤ Dim^A(y)}` has positive measure; that
such an `x` exists is `exists_pin_le_of_two_measures` (pins from the support of one
measure, targets from the other, so that Orponen's radial theorem applies). Given any
oracle `B`, almost every target `y` then satisfies C1–C4, C5 (Lemma 31 of Stull) and
the retention of `y` by `Z = (A, x, B)`, and `fiedlerStullLemma35_packing_oracle`
applies with `D = Dim^A(y) ≥ Dim^A(x)`. The point-to-set principle for packing
dimension (`projection_dimP_ge_of_oracles`) finishes the proof.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-! ### The effective bound relative to an extra oracle -/

/-- **Lemma 35, (32), relative to an extra oracle.** If `Z` is above `(A, x)` and
retains `y`, then at precisions where `K^A_r(y) ≥ (D - ε) r`,
`K^Z_r(|x - y|) ≥ ((D² - D + 2)/(2D) - ε) r`, for all large `r`. -/
theorem fiedlerStullLemma35_oracle (A Z : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z)
    (hZ : PinnedRetains A Z y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (D - ε) * r ≤ pinnedDistancePrecisionProfile A y r →
      ((D ^ 2 - D + 2) / (2 * D) - ε) * r ≤
        (precisionComplexityNat (euclideanPresentation 1) Z
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  have hD : 0 < D := by linarith
  obtain ⟨κ, hκ, hκgap, hρ⟩ := fiedlerStull_exists_slack_rate hd hdD hD2
  obtain ⟨R, hR⟩ := fiedlerStull_theorem32_pair_oracle A Z x y hxy hAZ hZ hc2 hc4 hC5 hd hdD
    hD2 hdimx hDimx hdimy hDimy hκ hκgap (ε / 2) (by positivity)
  refine ⟨R, fun r hr hmax => ?_⟩
  obtain ⟨L', hL0, hLr, hK1, hK2⟩ := hR r r hr le_rfl .refl
  simp only [sub_self, zero_add] at hK1 hK2
  set K := (precisionComplexityNat (euclideanPresentation 1) Z
    (euclideanOne (dist x y)) (dyadicRadius r) : ℝ)
  set F := pinnedDistancePrecisionProfile A y r
  set ρ := min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))
  have hrL : 0 ≤ (r : ℝ) - L' := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hD1 : 0 < D + 1 := by linarith
  have hρ' : 2 * ((r : ℝ) - L') ≤ (D + 1) * (ρ * ((r : ℝ) - L')) := by
    have h := mul_le_mul_of_nonneg_right hρ hrL
    rw [div_mul_eq_mul_div, div_le_iff₀ hD1] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left hK1 (show (0 : ℝ) ≤ D - 1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hK2 hD1.le
  have hsum : (D - 1) * F + 2 * r - D * ε * r ≤ 2 * D * K := by nlinarith
  have hF := mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ D - 1 by linarith)
  have hgoal : (D ^ 2 - D + 2 - 2 * D * ε) * r ≤ 2 * D * K := by
    have : 0 ≤ ε * (r : ℝ) := by positivity
    nlinarith
  have hcoef : ((D ^ 2 - D + 2) / (2 * D) - ε) = (D ^ 2 - D + 2 - 2 * D * ε) / (2 * D) := by
    field_simp
  rw [hcoef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 35, packing form, relative to an extra oracle.** If `Z` is above `(A, x)`,
retains `y`, and `Dim^A x ≤ Dim^A y = D`, then `Dim^Z(|x - y|) ≥ (D² - D + 2)/(2D)`. -/
theorem fiedlerStullLemma35_packing_oracle (A Z : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z)
    (hZ : PinnedRetains A Z y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 = ENNReal.ofReal D) :
    ENNReal.ofReal ((D ^ 2 - D + 2) / (2 * D)) ≤
      (staticPointDimensions (euclideanPresentation 1) Z (euclideanOne (dist x y))).2 := by
  apply upperDimension_of_precisionDyadic_frequently_ge
  intro ε hε
  obtain ⟨R, hR⟩ := fiedlerStullLemma35_oracle A Z x y hxy hAZ hZ hc2 hc4 hC5 hd hdD hD2
    hdimx hDimx hdimy hDimy.le ε hε
  have hfreq := precisionDyadic_frequently_of_ofReal_le_upper (euclideanPresentation 2) A y
    hDimy.ge ε hε
  apply (hfreq.and_eventually (eventually_ge_atTop R)).mono
  intro r ⟨hmax, hr⟩
  exact hR r hr hmax

/-! ### Retention for every extra oracle at once -/

/-- Grid weights dominated by the complexity relative to `A` make every oracle `J`
retain almost every point, up to `O(log r)`. -/
theorem pinnedRetains_ae_of_gridWeights (μ : Measure PlanePoint)
    (A J : Set ℕ) (pad tail : ℕ → ℕ)
    (hdom : ∀ r w, μ {y : PlanePoint |
      rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - pad r))
    (htail : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ tail r) < ⊤)
    (hlog : ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℕ,
      (pad r : ℝ) + (tail r : ℝ) ≤ c * Real.logb 2 ((r : ℝ) + 2) + c) :
    ∀ᵐ y ∂μ, PinnedRetains A J y := by
  let code (r : ℕ) (y : PlanePoint) :=
    rationalEuclideanVectorCode 2 (realDyadicGrid y r)
  obtain ⟨cp, hcp, hp⟩ := hlog
  obtain ⟨cA, hA⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨cJ, hJ⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv J 2
  filter_upwards [pinnedMeasureDeficit_ae μ A J code pad tail hdom htail] with y hy
  obtain ⟨R, hR⟩ := hy
  refine ⟨8 + cp + |cA| + |cJ|, by positivity, R, ?_⟩
  intro r hr
  have h₁ := (hA y r).1
  have h₂ := (hJ y r).2
  have h₃ : (oracleComplexity A (code r y) : ℝ) ≤
      (oracleComplexity J (code r y) : ℝ) + ((pad r : ℝ) + (tail r : ℝ)) := by
    exact_mod_cast hR r hr
  change (oracleComplexity A (rationalEuclideanVectorCode 2 (realDyadicGrid y r)) : ℝ)
    ≤ (oracleComplexity J (rationalEuclideanVectorCode 2 (realDyadicGrid y r)) : ℝ) +
      ((pad r : ℝ) + (tail r : ℝ)) at h₃
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  nlinarith only [h₁,h₂,h₃,hp r,hL,le_abs_self cA,le_abs_self cJ,
    mul_nonneg (abs_nonneg cA) hL, mul_nonneg (abs_nonneg cJ) hL]

/-- For a subprobability measure, one oracle above any base makes every oracle `J`
retain almost every point. The oracle is chosen before `J`. -/
theorem pinnedRetains_ae_all_of_le_one (μ : Measure PlanePoint) (hμ : μ Set.univ ≤ 1)
    (A₀ : Set ℕ) : ∃ A : Set ℕ, charOracle A₀ ≤ᵀ charOracle A ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, PinnedRetains A J y := by
  obtain ⟨A, hA₀A, b, hdom⟩ := pinnedMeasureGridWeights μ hμ A₀
  refine ⟨A, hA₀A, fun J => pinnedRetains_ae_of_gridWeights μ A J
    (fun r => pinnedMeasureScale r + b) pinnedMeasureScale hdom pinnedMeasureScale_mass ?_⟩
  refine ⟨4 + b, by positivity, fun r => ?_⟩
  push_cast
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  nlinarith only [pinnedMeasureScale_log r, mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL]

/-- The same for every finite measure, by normalisation. -/
theorem pinnedRetains_ae_all (μ : Measure PlanePoint) [IsFiniteMeasure μ] (A₀ : Set ℕ) :
    ∃ A : Set ℕ, charOracle A₀ ≤ᵀ charOracle A ∧
      ∀ J : Set ℕ, ∀ᵐ y ∂μ, PinnedRetains A J y := by
  by_cases hzero : μ = 0
  · exact pinnedRetains_ae_all_of_le_one μ (by simp [hzero]) A₀
  · let c : ℝ≥0∞ := (μ Set.univ)⁻¹
    have hmass : μ Set.univ ≠ 0 := fun he => hzero (Measure.measure_univ_eq_zero.mp he)
    have hfinite : μ Set.univ ≠ ⊤ := (measure_lt_top μ _).ne
    have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr hfinite
    let ν : Measure PlanePoint := c • μ
    have hν : ν Set.univ = 1 := by
      change (c • μ) Set.univ = 1
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hmass hfinite
    obtain ⟨A, hA₀A, hA⟩ := pinnedRetains_ae_all_of_le_one ν hν.le A₀
    have hμν : μ ≪ ν := Measure.absolutelyContinuous_smul hc
    exact ⟨A, hA₀A, fun J => hμν.ae_le (hA J)⟩

/-! ### Choosing the pin -/

/-- If no point of `P` is below a `ν`-positive set of values of `f`, then `f` is
`ν`-almost everywhere at most its infimum over `P`. -/
theorem ae_le_biInf_of_null {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞)
    (ν : Measure α) (P : Set α) (hne : P.Nonempty)
    (h : ∀ x ∈ P, ν {y | f x ≤ f y} = 0) :
    ∀ᵐ y ∂ν, f y ≤ ⨅ x ∈ P, f x := by
  obtain ⟨u, -, -, hu, huS⟩ :=
    (isGLB_biInf (s := P) (f := f)).exists_seq_antitone_tendsto (hne.image f)
  choose xs hxsP hxs using huS
  have hsub : {y | ¬ f y ≤ ⨅ x ∈ P, f x} ⊆ ⋃ n, {y | f (xs n) ≤ f y} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, not_le] at hy
    obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds hy)).exists
    exact Set.mem_iUnion.mpr ⟨n, by simp only [Set.mem_ofPred_eq]; rw [hxs n]; exact hn.le⟩
  rw [ae_iff]
  exact measure_mono_null hsub (measure_iUnion_null fun n => h _ (hxsP n))

/-- **The choice of the pin in Theorem 4.** Let `ν₀, ν₁` be nonzero measures and let
almost every point of `νᵢ` lie in `Pᵢ`. Then some `x ∈ P₀` has `f x ≤ f y` on a
`ν₁`-positive set, or some `x ∈ P₁` has `f x ≤ f y` on a `ν₀`-positive set.
No measurability of `f` is needed. -/
theorem exists_pin_le_of_two_measures {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞)
    (ν₀ ν₁ : Measure α) (h₀ : ν₀ ≠ 0) (h₁ : ν₁ ≠ 0) (P₀ P₁ : Set α)
    (hP₀ : ∀ᵐ y ∂ν₀, y ∈ P₀) (hP₁ : ∀ᵐ y ∂ν₁, y ∈ P₁) :
    (∃ x ∈ P₀, ν₁ {y | f x ≤ f y} ≠ 0) ∨ (∃ x ∈ P₁, ν₀ {y | f x ≤ f y} ≠ 0) := by
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_not] at hcon
  obtain ⟨hA, hB⟩ := hcon
  have hne₁ : P₁.Nonempty := by
    have : NeBot (ae ν₁) := ae_neBot.mpr h₁
    obtain ⟨y, hy⟩ := hP₁.exists
    exact ⟨y, hy⟩
  have hle := ae_le_biInf_of_null f ν₀ P₁ hne₁ hB
  have : NeBot (ae ν₀) := ae_neBot.mpr h₀
  obtain ⟨y₀, hy₀P, hy₀le⟩ := (hP₀.and hle).exists
  have hnull := hA y₀ hy₀P
  have hcompl : ν₁ {y | f y₀ ≤ f y}ᶜ = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hP₁)
    intro y hy hyP
    exact hy (hy₀le.trans (iInf₂_le y hyP))
  have huniv : ν₁ Set.univ = 0 := by
    have := measure_union_null hnull hcompl
    rwa [Set.union_compl_self] at this
  exact h₁ (Measure.measure_univ_eq_zero.mp huniv)

/-! ### The reduction -/

/-- The packing dimension of a pinned distance set is at least `c` if for every oracle
`B` some distance has upper dimension at least `c` relative to `B`. -/
theorem pinnedDistanceSet_packing_ge_of_oracles (x : PlanePoint) (E : Set PlanePoint)
    (c : ℝ≥0∞)
    (h : ∀ B : Set ℕ, ∃ y ∈ E,
      c ≤ (staticPointDimensions (euclideanPresentation 1) B (euclideanOne (dist x y))).2) :
    c ≤ metricPackingDimension (pinnedDistanceSet x E) := by
  have hiso : Isometry euclideanOne := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [EuclideanSpace.dist_eq]
    simp [euclideanOne]
  rw [← Kolmogorov.PointToSet.Isometry.metricPackingDimension_image hiso (pinnedDistanceSet x E),
    pinnedDistanceSet, Set.image_image]
  apply projection_dimP_ge_of_oracles (euclideanPresentation 1) E
    (fun y => euclideanOne (dist x y)) c
  intro B
  obtain ⟨y, hyE, hy⟩ := h B
  exact hy.trans (le_iSup₂ (f := fun z (_ : z ∈ E) =>
    (staticPointDimensions (euclideanPresentation 1) B (euclideanOne (dist x z))).2) y hyE)

section PackingBound

variable {c : ℝ≥0∞}
  (hbound : ∀ (A Z : Set ℕ) (x y : PlanePoint),
    x ≠ y →
    charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z →
    PinnedRetains A Z y →
    PinnedConditionC2 A x y →
    PinnedConditionC4 A x y →
    PinnedConditionC5 A (pinnedRadialDirection x y) y →
    ∀ {d D : ℝ}, 1 < d → d ≤ D → D ≤ 2 →
    ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1 →
    (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D →
    ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1 →
    (staticPointDimensions (euclideanPresentation 2) A y).2 = ENNReal.ofReal D →
    c ≤ (staticPointDimensions (euclideanPresentation 1) Z (euclideanOne (dist x y))).2)

include hbound

/-- Transfer a pointwise packing bound to the pinned distance set when
`x` is off the support of a Frostman measure `m` on `K`,
the radial projection of `m` from `x` is absolutely continuous, `dim^A x ≥ d`, every
oracle retains `m`-almost every point relative to `A`, and `Dim^A x ≤ Dim^A y` on an
`m`-positive set. -/
theorem fiedlerStull_pinnedPacking_ge_of_pointwise {K E : Set PlanePoint} (hKE : K ⊆ E)
    {t : ℝ≥0} {d : ℝ}
    {A : Set ℕ} (m : FrostmanMeasureWitness K t) (hd1 : 1 < d) (hd : ENNReal.ofReal d ≤ (t : ℝ≥0∞))
    (x : PlanePoint) (hx : x ∉ m.measure.support)
    (hdimx : PinnedConditionC3 d A x)
    (hproj : radialPushforward m.measure x ≪ planarArcLength)
    (hret : ∀ J : Set ℕ, ∀ᵐ y ∂m.measure, PinnedRetains A J y)
    (hpos : m.measure {y | (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
      (staticPointDimensions (euclideanPresentation 2) A y).2} ≠ 0) :
    c ≤ metricPackingDimension (pinnedDistanceSet x E) := by
  apply pinnedDistanceSet_packing_ge_of_oracles
  intro B
  set Z := oracleJoin (oracleJoin A (pointOracle x)) B with hZdef
  have hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z := oracle_joins _ _
  have hBZ : charOracle B ≤ᵀ charOracle Z := oracle_joins_right _ _
  have hC1 : PinnedConditionC1 A x := by
    have h : (1 : ℝ≥0∞) < ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hd1
    exact h.trans_le hdimx
  have hw := pinnedConditionsC1C4_ae_oneMeasure m hd pinnedArcDirectionConull x hx hC1
    hproj (hret (oracleJoin A (pointOracle x)))
  have hT : ∀ᵐ y ∂m.measure, (y ∈ K ∧ PinnedConditionsC1C4 d A x y) ∧ PinnedRetains A Z y :=
    hw.and (hret Z)
  set S := {y | (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
    (staticPointDimensions (euclideanPresentation 2) A y).2}
  obtain ⟨y, hyS, ⟨hyK, hC⟩, hZ⟩ : ∃ y ∈ S, (y ∈ K ∧ PinnedConditionsC1C4 d A x y) ∧
      PinnedRetains A Z y := by
    by_contra hnone
    push Not at hnone
    apply hpos
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hT)
    exact fun hgood => hnone y hy hgood.1 hgood.2
  refine ⟨y, hKE hyK, ?_⟩
  have hPC := pinned28Lemma31_of_projection hC (stullProjectionUniform A x)
  obtain ⟨hxy, -, hc2, hdimy, hc4⟩ := hC
  -- `D = Dim^A y`
  have hDim2 : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ 2 := by
    exact_mod_cast euclidean_upper_relative_dimension_le_ambient 2 A y
  have hfin : (staticPointDimensions (euclideanPresentation 2) A y).2 ≠ ⊤ :=
    (hDim2.trans_lt (by norm_num)).ne
  set D := ((staticPointDimensions (euclideanPresentation 2) A y).2).toReal with hDdef
  have hDeq : (staticPointDimensions (euclideanPresentation 2) A y).2 = ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal hfin).symm
  have hD2 : D ≤ 2 := by
    have h := hDim2
    rw [hDeq, ← ENNReal.ofReal_ofNat] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  have hdD : d ≤ D := by
    have h : ENNReal.ofReal d ≤ ENNReal.ofReal D :=
      hdimy.trans ((staticPointDimensions_fst_le_snd_plane A y).trans hDeq.le)
    exact (ENNReal.ofReal_le_ofReal_iff (by rw [hDdef]; exact ENNReal.toReal_nonneg)).mp h
  have hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D :=
    hyS.trans hDeq.le
  have hdist := hbound A Z x y hxy hAZ hZ hc2 hc4 hPC.2 hd1 hdD
    hD2 hdimx hDimx hdimy hDeq
  exact hdist.trans (packingRet_dim_mono (euclideanPresentation 1) hBZ _)

/-- The Frostman reduction of Fiedler–Stull (2309.11701), §5.2. A uniform pointwise
packing bound gives the same packing bound for the distance set of some pin of an analytic
planar set of Hausdorff dimension greater than one. -/
theorem fiedlerStull_exists_pinnedPacking_ge_of_pointwise (E : Set PlanePoint) (hE : AnalyticSet E)
    (hE1 : 1 < dimH E) :
    ∃ x ∈ E, c ≤ metricPackingDimension (pinnedDistanceSet x E) := by
  have hfin : dimH E ≠ ⊤ := ((plane_dimH_le_two E).trans_lt (by norm_num)).ne
  set sE : ℝ := (dimH E).toReal with hsE_def
  have hsEE : dimH E = ENNReal.ofReal sE := (ENNReal.ofReal_toReal hfin).symm
  have hs1 : 1 < sE := by
    by_contra hc
    push Not at hc
    have : ENNReal.ofReal sE ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hc
    rw [← hsEE, ENNReal.ofReal_one] at this
    exact absurd this (not_le.mpr hE1)
  have hs2 : sE ≤ 2 := by
    have h := plane_dimH_le_two E
    rw [hsEE, ← ENNReal.ofReal_ofNat] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  set d : ℝ := (1 + sE) / 2 with hd_def
  have hd1 : 1 < d := by rw [hd_def]; linarith
  let t : ℝ≥0 := ⟨(d + sE) / 2, by rw [hd_def]; linarith⟩
  have ht₁ : 1 < (t : ℝ) := by change 1 < (d + sE) / 2; rw [hd_def]; linarith
  have ht₂ : (t : ℝ) ≤ 2 := by change (d + sE) / 2 ≤ 2; rw [hd_def]; linarith
  have htpos : 0 < t := by exact_mod_cast (show (0 : ℝ) < t by linarith)
  have htdef : (t : ℝ≥0∞) = ENNReal.ofReal ((d + sE) / 2) :=
    (ENNReal.ofReal_coe_nnreal (p := t)).symm
  have htE : (t : ℝ≥0∞) < dimH E := by
    rw [htdef, hsEE]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by rw [hd_def]; linarith)
  have hdt : ENNReal.ofReal d ≤ (t : ℝ≥0∞) := by
    rw [htdef]; exact ENNReal.ofReal_le_ofReal (by rw [hd_def]; linarith)
  obtain ⟨K, hKE, hK, _, hμ⟩ := exists_compact_frostman_of_analytic hE htpos htE
  obtain ⟨m₀, m₁, h₀, h₁, hdis⟩ := pinnedFrostman_disjoint_supports hK hμ
  have : IsFiniteMeasure m₀.measure := m₀.finite
  have : IsFiniteMeasure m₁.measure := m₁.finite
  let μ := m₀.measure + m₁.measure
  have : IsFiniteMeasure μ := inferInstance
  obtain ⟨A, -, hA⟩ := pinnedRetains_ae_all μ ∅
  have hle₀ : m₀.measure ≤ μ := by
    intro s
    change m₀.measure s ≤ (m₀.measure + m₁.measure) s
    rw [Measure.add_apply]
    exact le_add_right le_rfl
  have hle₁ : m₁.measure ≤ μ := by
    intro s
    change m₁.measure s ≤ (m₀.measure + m₁.measure) s
    rw [Measure.add_apply]
    exact le_add_left le_rfl
  have hret₀ : ∀ J : Set ℕ, ∀ᵐ y ∂m₀.measure, PinnedRetains A J y :=
    fun J => (ae_mono hle₀) (hA J)
  have hret₁ : ∀ J : Set ℕ, ∀ᵐ y ∂m₁.measure, PinnedRetains A J y :=
    fun J => (ae_mono hle₁) (hA J)
  obtain ⟨B₀, _, hB₀, hp₀⟩ := orponen_radial_exceptional_frostman m₀.measure h₀
    m₀.growth ht₁ ht₂
  obtain ⟨B₁, _, hB₁, hp₁⟩ := orponen_radial_exceptional_frostman m₁.measure h₁
    m₁.growth ht₁ ht₂
  have hsmall : ENNReal.ofReal (2 - (t : ℝ)) < (t : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  -- pins from the support of one measure, targets from the other
  let f : PlanePoint → ℝ≥0∞ := fun z => (staticPointDimensions (euclideanPresentation 2) A z).2
  let P₀ : Set PlanePoint := {z | z ∈ K ∧ z ∈ m₀.measure.support ∧ z ∉ B₁ ∧
    PinnedConditionC3 d A z}
  let P₁ : Set PlanePoint := {z | z ∈ K ∧ z ∈ m₁.measure.support ∧ z ∉ B₀ ∧
    PinnedConditionC3 d A z}
  have hP₀ : ∀ᵐ z ∂m₀.measure, z ∈ P₀ := by
    have hk : ∀ᵐ z ∂m₀.measure, z ∈ K := mem_ae_iff.mpr m₀.supported
    have hs : ∀ᵐ z ∂m₀.measure, z ∈ m₀.measure.support := Measure.support_mem_ae
    have hb : ∀ᵐ z ∂m₀.measure, z ∉ B₁ :=
      measure_eq_zero_iff_ae_notMem.mp (m₀.growth.measure_zero_of_dimH_lt (hB₁.trans_lt hsmall))
    have h3 := pinnedConditionC3_ae_of_frostman m₀.growth hdt A
    filter_upwards [hk, hs, hb, h3] with z hk hs hb h3
    exact ⟨hk, hs, hb, h3⟩
  have hP₁ : ∀ᵐ z ∂m₁.measure, z ∈ P₁ := by
    have hk : ∀ᵐ z ∂m₁.measure, z ∈ K := mem_ae_iff.mpr m₁.supported
    have hs : ∀ᵐ z ∂m₁.measure, z ∈ m₁.measure.support := Measure.support_mem_ae
    have hb : ∀ᵐ z ∂m₁.measure, z ∉ B₀ :=
      measure_eq_zero_iff_ae_notMem.mp (m₁.growth.measure_zero_of_dimH_lt (hB₀.trans_lt hsmall))
    have h3 := pinnedConditionC3_ae_of_frostman m₁.growth hdt A
    filter_upwards [hk, hs, hb, h3] with z hk hs hb h3
    exact ⟨hk, hs, hb, h3⟩
  rcases exists_pin_le_of_two_measures f m₀.measure m₁.measure m₀.nonzero m₁.nonzero P₀ P₁
    hP₀ hP₁ with ⟨x, ⟨hxK, hxs, hxB, hx3⟩, hpos⟩ | ⟨x, ⟨hxK, hxs, hxB, hx3⟩, hpos⟩
  · have hns : x ∉ m₁.measure.support := fun h => Set.disjoint_left.mp hdis hxs h
    refine ⟨x, hKE hxK, ?_⟩
    have hproj := hp₁ x (fun h => h.elim (fun hB => hxB hB) hns)
    exact fiedlerStull_pinnedPacking_ge_of_pointwise hbound hKE m₁ hd1 hdt x hns hx3 hproj hret₁ hpos
  · have hns : x ∉ m₀.measure.support := fun h => Set.disjoint_left.mp hdis h hxs
    refine ⟨x, hKE hxK, ?_⟩
    have hproj := hp₀ x (fun h => h.elim (fun hB => hxB hB) hns)
    exact fiedlerStull_pinnedPacking_ge_of_pointwise hbound hKE m₀ hd1 hdt x hns hx3 hproj hret₀ hpos

end PackingBound

/-- Lemma 35 supplies the uniform pointwise bound `√2 - 1/2` after minimization. -/
private theorem fiedlerStull_pointwisePacking_ge_sqrt_two_sub_half
    (A Z : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hAZ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle Z)
    (hZ : PinnedRetains A Z y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hdimy : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 = ENNReal.ofReal D) :
    ENNReal.ofReal (Real.sqrt 2 - 1 / 2) ≤
      (staticPointDimensions (euclideanPresentation 1) Z (euclideanOne (dist x y))).2 :=
  (ENNReal.ofReal_le_ofReal (fiedlerStull_lemma35_bound_ge (D := D) (by linarith))).trans
    (fiedlerStullLemma35_packing_oracle A Z x y hxy hAZ hZ hc2 hc4 hC5 hd hdD
      hD2 hdimx hDimx hdimy hDimy)

/-- One pin of Theorem 4: `x` is off the support of a Frostman measure `m` on `K`,
the radial projection of `m` from `x` is absolutely continuous, `dim^A x ≥ d`, every
oracle retains `m`-almost every point relative to `A`, and `Dim^A x ≤ Dim^A y` on an
`m`-positive set. Then `dim_P(Δ_x E) ≥ √2 - 1/2` for every `E ⊇ K`. -/
theorem fiedlerStull_theorem4_pin {K E : Set PlanePoint} (hKE : K ⊆ E) {t : ℝ≥0} {d : ℝ}
    {A : Set ℕ} (m : FrostmanMeasureWitness K t) (hd1 : 1 < d) (hd : ENNReal.ofReal d ≤ (t : ℝ≥0∞))
    (x : PlanePoint) (hx : x ∉ m.measure.support)
    (hdimx : PinnedConditionC3 d A x)
    (hproj : radialPushforward m.measure x ≪ planarArcLength)
    (hret : ∀ J : Set ℕ, ∀ᵐ y ∂m.measure, PinnedRetains A J y)
    (hpos : m.measure {y | (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
      (staticPointDimensions (euclideanPresentation 2) A y).2} ≠ 0) :
    ENNReal.ofReal (Real.sqrt 2 - 1 / 2) ≤ metricPackingDimension (pinnedDistanceSet x E) :=
  fiedlerStull_pinnedPacking_ge_of_pointwise fiedlerStull_pointwisePacking_ge_sqrt_two_sub_half
    hKE m hd1 hd x hx hdimx hproj hret hpos

/-- **Fiedler–Stull (2309.11701), Theorem 4 with the bound from Lemma 35.** If `E ⊆ ℝ²`
is analytic with `dim_H E > 1`, then some `x ∈ E` has `dim_P(Δ_x E) ≥ √2 - 1/2`. -/
theorem fiedlerStull_pinnedPacking_ge_sqrt_two_sub_half (E : Set PlanePoint) (hE : AnalyticSet E)
    (hE1 : 1 < dimH E) :
    ∃ x ∈ E, ENNReal.ofReal (Real.sqrt 2 - 1 / 2) ≤
      metricPackingDimension (pinnedDistanceSet x E) :=
  fiedlerStull_exists_pinnedPacking_ge_of_pointwise fiedlerStull_pointwisePacking_ge_sqrt_two_sub_half
    E hE hE1

end

end Kolmogorov.PointToSet
