/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DilutionOptimality
import EffectiveDimension.Optimal.EpochMaskCount
import EffectiveDimension.Optimal.MaskedPointSupply
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Projections.OptimalHausdorffOracle
import EffectiveDimension.Projections.OptimalPackingOracle

/-!
# Level sets of prescribed lower and upper dimension

For `0 ≤ α < β ≤ 1`, the set of reals in `(0,1)` whose lower dimension is `α`
and whose upper dimension is `β` has Hausdorff dimension `α`, packing
dimension `β`, and admits an optimal Hausdorff oracle and an optimal packing
oracle; the empty oracle is optimal for both.

Reference: D. M. Stull (2022), Lemma 37.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal

/-- Precision complexity of a real at dyadic precision `r`, in the real
presentation. -/
noncomputable def realPrecision (A : Set ℕ) (x : ℝ) (r : ℕ) : ℝ :=
  (precisionComplexityNat realPresentation A x (dyadicRadius r) : ℝ)

/-- The reals in `(0,1)` of lower dimension `α` and upper dimension `β`.
Stull (2022), Lemma 37. -/
def dimensionLevelSet (α β : ℝ) : Set ℝ :=
  {x | 0 < x ∧ x < 1 ∧
    (staticPointDimensions realPresentation ∅ x).1 = ENNReal.ofReal α ∧
    (staticPointDimensions realPresentation ∅ x).2 = ENNReal.ofReal β}

theorem mem_dimensionLevelSet {α β x : ℝ} :
    x ∈ dimensionLevelSet α β ↔ 0 < x ∧ x < 1 ∧
      (staticPointDimensions realPresentation ∅ x).1 = ENNReal.ofReal α ∧
      (staticPointDimensions realPresentation ∅ x).2 = ENNReal.ofReal β :=
  Iff.rfl

private theorem emptyCharOracle_reducible (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  have h : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
    funext n
    simp [charOracle]
  rw [h]
  exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn

private theorem logb_nonneg_cast (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)

/-- A complexity profile bounded below by the count `M` up to a logarithmic
error gives lower dimension at least `α` and upper dimension at least `β`. -/
theorem dims_ge_of_profile {α β : ℝ} {M : ℕ → ℕ} (hP : MaskProfile α β M)
    (A : Set ℕ) (z C : ℝ)
    (hK : ∀ r : ℕ, (M r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
      eucPrecision A z r) :
    ENNReal.ofReal α ≤
        (staticPointDimensions (euclideanPresentation 1) A (euclideanOne z)).1 ∧
      ENNReal.ofReal β ≤
        (staticPointDimensions (euclideanPresentation 1) A (euclideanOne z)).2 := by
  constructor
  · refine pinnedDyadicLowerDimension_of_eventual _ A _ α ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hP.lower_eventually (ε / 2) (half_pos hε)).and
        (dilution_logError_eventually C (ε / 2) (half_pos hε)))
    refine ⟨N, fun r hr => ?_⟩
    obtain ⟨h1, h2⟩ := hN r hr
    have h3 := hK r
    unfold eucPrecision at h3
    linarith only [h1, h2, h3]
  · refine upperDimension_of_precisionDyadic_frequently_ge _ A _ β ?_
    intro ε hε
    have hf := (hP.upper_frequently (ε / 2) (half_pos hε)).and_eventually
      (dilution_logError_eventually C (ε / 2) (half_pos hε))
    refine hf.mono fun r hr => ?_
    obtain ⟨h1, h2⟩ := hr
    have h3 := hK r
    unfold eucPrecision at h3
    linarith only [h1, h2, h3]

/-- A complexity profile bounded above by the count `M` up to a logarithmic
error gives lower dimension at most `α` and upper dimension at most `β`. -/
theorem dims_le_of_profile {α β : ℝ} {M : ℕ → ℕ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hP : MaskProfile α β M) (A : Set ℕ) (z C : ℝ)
    (hK : ∀ r : ℕ, eucPrecision A z r ≤
      (M r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) :
    (staticPointDimensions (euclideanPresentation 1) A (euclideanOne z)).1 ≤
        ENNReal.ofReal α ∧
      (staticPointDimensions (euclideanPresentation 1) A (euclideanOne z)).2 ≤
        ENNReal.ofReal β := by
  constructor
  · refine ennreal_le_ofReal_of_forall_add hα0 fun ε hε => ?_
    refine lowerDimension_le_of_precisionDyadic_frequently_le _ A _ (α + ε) ?_
    have hf := (hP.lower_frequently (ε / 2) (half_pos hε)).and_eventually
      (dilution_logError_eventually C (ε / 2) (half_pos hε))
    refine hf.mono fun r hr => ?_
    obtain ⟨h1, h2⟩ := hr
    have h3 := hK r
    unfold eucPrecision at h3
    linarith only [h1, h2, h3]
  · refine ennreal_le_ofReal_of_forall_add hβ0 fun ε hε => ?_
    refine upperDimension_le_of_precisionDyadic_eventually_le _ A _ (β + ε) ?_
    filter_upwards [hP.upper_eventually (ε / 2) (half_pos hε),
      dilution_logError_eventually C (ε / 2) (half_pos hε)] with r h1 h2
    have h3 := hK r
    unfold eucPrecision at h3
    linarith only [h1, h2, h3]

/-- The real zero has upper dimension zero relative to every oracle. -/
theorem not_dims_ge_zero {β : ℝ} (hβ : 0 < β) (A : Set ℕ)
    (h : ENNReal.ofReal β ≤
      (staticPointDimensions (euclideanPresentation 1) A (euclideanOne 0)).2) :
    False := by
  obtain ⟨c0, -, hz⟩ := precisionComplexity_zero_le A
  have h1 := upperDimension_le_of_precisionDyadic_eventually_le
    (euclideanPresentation 1) A (euclideanOne 0) (β / 2)
    ((dilution_const_eventually c0 (β / 2) (half_pos hβ)).mono
      fun r hr => (hz r).trans hr)
  have h2 : ENNReal.ofReal (β / 2) < ENNReal.ofReal β :=
    (ENNReal.ofReal_lt_ofReal_iff hβ).2 (by linarith)
  exact absurd (h.trans h1) (not_le.2 h2)

/-- For every oracle `B` there is a point of the level set whose `B`-relative
lower and upper dimensions are at least `α` and `β`, and whose complexity
without oracle is at most its `B`-relative complexity up to a logarithmic
error. -/
theorem level_point {α β : ℝ} {M : ℕ → ℕ} (hα0 : 0 ≤ α) (hβ0 : 0 < β)
    (hP : MaskProfile α β M) (hsup : MaskPointSupply M) (B : Set ℕ) :
    ∃ x ∈ dimensionLevelSet α β,
      ENNReal.ofReal α ≤ (staticPointDimensions realPresentation B x).1 ∧
      ENNReal.ofReal β ≤ (staticPointDimensions realPresentation B x).2 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
        realPrecision ∅ x r ≤ realPrecision B x r +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨x, hx0, hx1, C, hC, hx⟩ := hsup B
  have hBlow : ∀ r : ℕ, (M r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
      eucPrecision B x r := fun r => (hx r).2
  obtain ⟨hB1, hB2⟩ := dims_ge_of_profile hP B x C hBlow
  have hxne : x ≠ 0 := by
    rintro rfl
    exact not_dims_ge_zero hβ0 B hB2
  obtain ⟨c, hcb⟩ := packingRet_precision_bound (euclideanPresentation 1)
    (emptyCharOracle_reducible B)
  have hEmptyLow : ∀ r : ℕ, (M r : ℝ) - (C + c) * Real.logb 2 ((r : ℝ) + 2) -
      (C + c) ≤ eucPrecision ∅ x r := by
    intro r
    have h1 := hcb (euclideanOne x) (dyadicRadius r) (dyadicRadius_pos r)
    have h2 := hBlow r
    unfold eucPrecision at h2 ⊢
    have h3 : (precisionComplexityNat (euclideanPresentation 1) B (euclideanOne x)
        (dyadicRadius r) : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 1) ∅
        (euclideanOne x) (dyadicRadius r) : ℝ) + c := by exact_mod_cast h1
    have hcL : 0 ≤ (c : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _) (logb_nonneg_cast r)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    linarith only [h2, h3, hcL, hc0]
  obtain ⟨hE1, hE2⟩ := dims_ge_of_profile hP ∅ x (C + c) hEmptyLow
  obtain ⟨hF1, hF2⟩ := dims_le_of_profile hα0 hβ0.le hP ∅ x C (fun r => (hx r).1)
  rw [staticPointDimensions_real_euclideanOne] at hB1 hB2 hE1 hE2 hF1 hF2
  obtain ⟨c1, hc1⟩ := precisionComplexityNat_real_euclideanOne_equiv (∅ : Set ℕ)
  obtain ⟨c2, hc2⟩ := precisionComplexityNat_real_euclideanOne_equiv B
  refine ⟨x, ?_, hB1, hB2, 2 * C + c1 + c2, by positivity, fun r => ?_⟩
  · exact ⟨lt_of_le_of_ne hx0 (Ne.symm hxne), hx1, le_antisymm hF1 hE1,
      le_antisymm hF2 hE2⟩
  · have a1 := (hc1 x r).1
    have a2 := (hc2 x r).2
    have a1' : realPrecision ∅ x r ≤ eucPrecision ∅ x r + c1 := by
      unfold realPrecision eucPrecision; exact_mod_cast a1
    have a2' : eucPrecision B x r ≤ realPrecision B x r + c2 := by
      unfold realPrecision eucPrecision; exact_mod_cast a2
    have h1 := (hx r).1
    have h2 := hBlow r
    have hL := logb_nonneg_cast r
    have p1 : 0 ≤ (c1 : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _) hL
    have p2 : 0 ≤ (c2 : ℝ) * Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _) hL
    have q1 : (0 : ℝ) ≤ c1 := Nat.cast_nonneg _
    have q2 : (0 : ℝ) ≤ c2 := Nat.cast_nonneg _
    linarith only [a1', a2', h1, h2, p1, p2, q1, q2]

/-- A set of reals whose points have lower dimension `α` and upper dimension
`β`, with the complexity profile `M` supplied at every oracle, has Hausdorff
dimension `α`, packing dimension `β`, and the empty oracle is optimal for both. -/
theorem dimensionLevelSet_optimal_of_profile {α β : ℝ} {M : ℕ → ℕ}
    (hα0 : 0 ≤ α) (hβ0 : 0 < β) (hP : MaskProfile α β M)
    (hsup : MaskPointSupply M) :
    _root_.dimH (dimensionLevelSet α β) = ENNReal.ofReal α ∧
    metricPackingDimension (dimensionLevelSet α β) = ENNReal.ofReal β ∧
    OptimalHausdorffOracle realPresentation (dimensionLevelSet α β) ∅ ∧
    OptimalPackingOracle realPresentation (dimensionLevelSet α β) ∅ := by
  have hsup1 : (⨆ x ∈ dimensionLevelSet α β,
      (staticPointDimensions realPresentation ∅ x).1) = ENNReal.ofReal α := by
    apply le_antisymm
    · exact iSup₂_le fun x hx => (mem_dimensionLevelSet.1 hx).2.2.1.le
    · obtain ⟨x, hx, -⟩ := level_point hα0 hβ0 hP hsup ∅
      exact le_iSup₂_of_le x hx (mem_dimensionLevelSet.1 hx).2.2.1.ge
  have hsup2 : (⨆ x ∈ dimensionLevelSet α β,
      (staticPointDimensions realPresentation ∅ x).2) = ENNReal.ofReal β := by
    apply le_antisymm
    · exact iSup₂_le fun x hx => (mem_dimensionLevelSet.1 hx).2.2.2.le
    · obtain ⟨x, hx, -⟩ := level_point hα0 hβ0 hP hsup ∅
      exact le_iSup₂_of_le x hx (mem_dimensionLevelSet.1 hx).2.2.2.ge
  have hH : _root_.dimH (dimensionLevelSet α β) = ENNReal.ofReal α := by
    apply le_antisymm
    · exact (hausdorffLeSupPointDimension realPresentation (dimensionLevelSet α β)
        ∅).trans hsup1.le
    · obtain ⟨A, hA⟩ := hausdorffAchievingOracle realPresentation
        (dimensionLevelSet α β)
      obtain ⟨x, hx, h1, -⟩ := level_point hα0 hβ0 hP hsup A
      refine h1.trans (le_trans ?_ hA)
      exact le_iSup₂ (f := fun x (_ : x ∈ dimensionLevelSet α β) =>
        (staticPointDimensions realPresentation A x).1) x hx
  have hPk : metricPackingDimension (dimensionLevelSet α β) = ENNReal.ofReal β := by
    apply le_antisymm
    · exact (packingLeSupPointDimension realPresentation (dimensionLevelSet α β)
        ∅).trans hsup2.le
    · obtain ⟨A, hA⟩ := packingAchievingOracle realPresentation
        (dimensionLevelSet α β)
      obtain ⟨x, hx, -, h2, -⟩ := level_point hα0 hβ0 hP hsup A
      refine h2.trans (le_trans ?_ hA)
      exact le_iSup₂ (f := fun x (_ : x ∈ dimensionLevelSet α β) =>
        (staticPointDimensions realPresentation A x).2) x hx
  refine ⟨hH, hPk, ⟨hsup1.trans hH.symm, fun B ε hε => ?_⟩,
    ⟨hsup2.trans hPk.symm, fun B ε hε => ?_⟩⟩
  · obtain ⟨x, hx, h1, -, C, -, hret⟩ := level_point hα0 hβ0 hP hsup (oracleJoin ∅ B)
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hH]
      exact h1.trans le_self_add
    · filter_upwards [dilution_logError_eventually C ε hε] with r hr
      have h3 := hret r
      unfold realPrecision at h3
      linarith only [h3, hr]
  · obtain ⟨x, hx, -, h2, C, -, hret⟩ := level_point hα0 hβ0 hP hsup (oracleJoin ∅ B)
    refine ⟨x, ⟨hx, ?_⟩, ?_⟩
    · filter_upwards [dilution_logError_eventually C ε hε] with r hr
      have h3 := hret r
      unfold realPrecision at h3
      linarith only [h3, hr]
    · rw [hPk]
      exact h2.trans le_self_add

/-- **Stull, Lemma 37.** For `0 ≤ α < β ≤ 1`, the reals in `(0,1)` of lower
dimension `α` and upper dimension `β` form a set of Hausdorff dimension `α`
and packing dimension `β` for which the empty oracle is optimal, for both
kinds. -/
theorem dimensionLevelSet_optimal {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β ≤ 1) :
    _root_.dimH (dimensionLevelSet α β) = ENNReal.ofReal α ∧
    metricPackingDimension (dimensionLevelSet α β) = ENNReal.ofReal β ∧
    OptimalHausdorffOracle realPresentation (dimensionLevelSet α β) ∅ ∧
    OptimalPackingOracle realPresentation (dimensionLevelSet α β) ∅ :=
  dimensionLevelSet_optimal_of_profile hα0 (hα0.trans_lt hαβ)
    (epochMask_profile α β hα0 hαβ.le hβ1)
    (maskPointSupply_epochMask α β hα0 (hαβ.le.trans hβ1)
      (hα0.trans hαβ.le) hβ1)

end Kolmogorov.PointToSet
