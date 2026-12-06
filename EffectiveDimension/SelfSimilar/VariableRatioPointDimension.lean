/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import EffectiveDimension.SelfSimilar.VariableRatioPointComparison
import EffectiveDimension.SelfSimilar.VariableRatioCrossingBound
import EffectiveDimension.Dimension.BillingsleyGale
import EffectiveDimension.SelfSimilar.VariableRatioRateNormalization
import EffectiveDimension.Dimension.BillingsleyEquality

/-!
# Point dimensions of variable-ratio codings

The dyadic-scale characterization of static point dimensions used
in Lutz–Mayordomo (2008), Theorem 4.6, equations (4.3)–(4.4).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

/-- Static lower and upper point dimensions are the lower and upper
limits of normalized precision complexity along dyadic radii.
Lutz–Mayordomo (2008), Theorem 4.6, equations (4.3)–(4.4). -/
theorem staticPointDimensions_dyadic
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (O : Set ℕ) (x : X) :
    (staticPointDimensions P O x).1 =
        liminf (fun r : ℕ =>
          normalizedPrecisionComplexity P O x (dyadicRadius r)) atTop ∧
      (staticPointDimensions P O x).2 =
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity P O x (dyadicRadius r)) atTop := by
  constructor
  · exact dimension_along_scales P O x dyadicRadius
      (fun r => by
        unfold dyadicRadius
        positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  · exact dimension_along_scales_upper P O x dyadicRadius
      (fun r => by
        unfold dyadicRadius
        positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div

private theorem kAryPrefix_variableListPrefix {k : ℕ}
    (T : KarySequence k) {m n : ℕ} (hmn : m ≤ n) :
    VariableListPrefix (kAryPrefix T m) (kAryPrefix T n) := by
  constructor
  · simp only [kAryPrefix]
    rw [← List.map_take]
    simp [List.take_range, Nat.min_eq_left hmn]
  · simpa only [kAryPrefix_length] using hmn

/-- The upper normalized complexity rate along canonical stopping prefixes
is the upper rate along all address prefixes.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.21). -/
theorem variableRatioCanonicalPrefix_limsup_transfer
    {k : ℕ} (O : Set ℕ) (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (hd : IsSimilarityDimension S d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S d α m₀)
    (T : KarySequence k) :
    let π := similarityBillingsleyProbability S d hd
    limsup
        (fun r => ENNReal.ofReal
          ((kAryWordComplexity k O
            (canonicalApproxPrefix S A m₀ hm₀.1 r T) : ℝ) /
            billingsleyInformation π
              (canonicalApproxPrefix S A m₀ hm₀.1 r T))) atTop =
      limsup
        (fun n => ENNReal.ofReal
          ((kAryWordComplexity k O (kAryPrefix T n) : ℝ) /
            billingsleyInformation π (kAryPrefix T n))) atTop := by
  dsimp only
  simp only [similarityBillingsleyProbability_information_eq]
  let m : ℕ → ℕ :=
    fun r => (canonicalApproxPrefix S A m₀ hm₀.1 r T).length
  let a : ℕ → ℝ :=
    fun n => (kAryWordComplexity k O (kAryPrefix T n) : ℝ)
  let I : ℕ → ℝ := fun n => variableInformation S d (kAryPrefix T n)
  let b : ℕ → ℝ := fun n => I (max 1 n)
  let s : ℝ := d * Real.logb 2 (S.maxRatio⁻¹)
  obtain ⟨L, hgap, hm, _⟩ :=
    variableRatioCanonicalPrefix_crossing_lower_bound O S A d α hd m₀ hm₀ T
  have hm' : Tendsto m atTop atTop := hm
  have hgap' : EqualRatioBoundedGaps m L := hgap
  have hlog : 0 < Real.logb 2 (S.maxRatio⁻¹) := by
    have hinv : 1 < S.maxRatio⁻¹ :=
      (one_lt_inv₀ S.maxRatio_pos).2 S.maxRatio_lt_one
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) hinv
    simpa using h
  have hs : 0 < s := mul_pos hd.1 hlog
  have hI : Monotone I := by
    intro i j hij
    exact variableInformation_mono_of_prefix S d hd
      (kAryPrefix_variableListPrefix T hij)
  have hbpos : ∀ n, 0 < b n := by
    intro n
    have hn : 0 < max 1 n :=
      lt_of_lt_of_le (by omega : 0 < 1) (le_max_left 1 n)
    have hnR : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) := by exact_mod_cast hn
    have hlow : s * ((max 1 n : ℕ) : ℝ) ≤ b n := by
      simpa only [b, I, s, kAryPrefix_length] using
        variableInformation_length_lower S d hd (kAryPrefix T (max 1 n))
    exact (mul_pos hs hnR).trans_le hlow
  have hbmono : Monotone b := by
    intro i j hij
    exact hI (max_le_max le_rfl hij)
  have hblow : ∀ n : ℕ, s * (n : ℝ) ≤ b n := by
    intro n
    have hn : (n : ℝ) ≤ ((max 1 n : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 n
    calc
      s * (n : ℝ) ≤ s * ((max 1 n : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hn hs.le
      _ ≤ b n := by
        simpa only [b, I, s, kAryPrefix_length] using
          variableInformation_length_lower S d hd (kAryPrefix T (max 1 n))
  have hbtop : Tendsto b atTop atTop := by
    have hlinear : Tendsto (fun n : ℕ => s * (n : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hs).2 tendsto_natCast_atTop_atTop
    refine Filter.tendsto_atTop.2 ?_
    intro R
    filter_upwards [(Filter.tendsto_atTop.1 hlinear) R] with n hn
    exact hn.trans (hblow n)
  obtain ⟨C, hC⟩ := variableRatio_word_complexity_extension_bound O k L
  have hinc : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      a ell ≤ a (m r) + (C : ℝ) := by
    intro r ell hmr hnext
    have hpre := kAryPrefix_variableListPrefix T hmr
    have hlen : (kAryPrefix T ell).length ≤ (kAryPrefix T (m r)).length + L := by
      simp only [kAryPrefix_length]
      have hbound := (hgap'.2 r).2
      omega
    have hK := hC (kAryPrefix T (m r)) (kAryPrefix T ell)
      ((List.prefix_iff_eq_take).mpr hpre.1) hlen
    change (kAryWordComplexity k O (kAryPrefix T ell) : ℝ) ≤
      (kAryWordComplexity k O (kAryPrefix T (m r)) : ℝ) + (C : ℝ)
    exact_mod_cast hK
  have htransfer := variableRatio_limsup_stop_transfer m L hm' hgap'
    a b (C : ℝ) (Nat.cast_nonneg C : (0 : ℝ) ≤ (C : ℝ))
    (fun n => (Nat.cast_nonneg (kAryWordComplexity k O (kAryPrefix T n)) :
      (0 : ℝ) ≤ (kAryWordComplexity k O (kAryPrefix T n) : ℝ)))
    hbpos hbmono hbtop hinc
  have heq : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (a n / b n) = ENNReal.ofReal (a n / I n) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [b, max_eq_right hn]
  have hsample := Filter.limsup_congr
    (hm'.eventually (p := fun n : ℕ =>
      ENNReal.ofReal (a n / b n) = ENNReal.ofReal (a n / I n)) heq)
  have hall := Filter.limsup_congr heq
  have hcanon : ∀ r,
      canonicalApproxPrefix S A m₀ hm₀.1 r T = kAryPrefix T (m r) := by
    intro r
    exact (canonicalApproxPrefix_isCanonical S A m₀ hm₀.1 r T).2
  calc
    _ = limsup (fun r => ENNReal.ofReal (a (m r) / I (m r))) atTop := by
      apply congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop)
      funext r
      dsimp only [a, I]
      rw [hcanon r]
    _ = limsup (fun r => ENNReal.ofReal (a (m r) / b (m r))) atTop := hsample.symm
    _ = limsup (fun n => ENNReal.ofReal (a n / b n)) atTop := htransfer
    _ = limsup (fun n => ENNReal.ofReal (a n / I n)) atTop := hall
    _ = _ := rfl

private theorem variableRatioCoding_pointDimensions_information_rates
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G) (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
      ENNReal.ofReal d * liminf (fun r : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop ∧
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
      ENNReal.ofReal d * limsup (fun r : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation
            (similarityBillingsleyProbability S.ratios d hd)
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop := by
  let w : ℕ → List (Fin k) :=
    fun r => canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T
  let a : ℕ → ℝ := fun r =>
    (precisionComplexityNat (euclideanPresentation n) O
      (variableCodingMap S T) (dyadicRadius r) : ℝ)
  let b : ℕ → ℝ := fun r => (kAryWordComplexity k O (w r) : ℝ)
  let I : ℕ → ℝ := fun r =>
    billingsleyInformation
      (similarityBillingsleyProbability S.ratios d hd) (w r)
  obtain ⟨C₁, hC₁, C₂, hC₂, hcomp⟩ :=
    variableRatioCoding_information_comparisons
      hn O S A hA hS d α m₀ hm₀ g scale hOSC
  have h₁ : ∀ r : ℕ, a r ≤
      b (r + scale.l) + (C₁ + C₂) +
        2 * Real.logb 2 ((r : ℝ) + 1) := by
    intro r
    have hbase : a r ≤ b (r + scale.l) + C₁ := by
      simpa only [a, b, w, kAryWordComplexity] using (hcomp T r).1
    have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 1) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    linarith only [hbase, hC₂, hlog]
  have h₂ : ∀ r : ℕ, b (r + scale.l) ≤
      a r + (C₁ + C₂) +
        2 * Real.logb 2 ((r : ℝ) + 1) := by
    intro r
    have hbase : b (r + scale.l) ≤
        a r + 2 * Real.logb 2 ((r : ℝ) + 1) + C₂ := by
      simpa only [a, b, w, kAryWordComplexity] using (hcomp T r).2
    linarith only [hbase, hC₁]
  have hshift :=
    rate_shift_log_liminf_limsup a b scale.l (C₁ + C₂) h₁ h₂
  have hband : ∀ r : ℕ,
      (r : ℝ) * d < I r ∧ I r < (r : ℝ) * d + α := by
    intro r
    simpa only [I, w, similarityBillingsleyProbability_information_eq] using
      variableCanonicalPrefix_information_band
        S.ratios A d α hd m₀ hm₀ r T
        (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T)
        (canonicalApproxPrefix_isCanonical S.ratios A m₀ hm₀.1 r T)
  have hnormalize := rate_band_liminf_limsup b I d α hd.1 hband
  have hdyadic :
      (fun r : ℕ => normalizedPrecisionComplexity
        (euclideanPresentation n) O (variableCodingMap S T) (dyadicRadius r))
        =ᶠ[atTop] (fun r : ℕ => ENNReal.ofReal (a r / (r : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    simpa only [a, normalizedPrecisionComplexity, dyadicRadius, one_div] using
      dyadic_normalized_eq
        (precisionComplexityNat (euclideanPresentation n) O
          (variableCodingMap S T) (dyadicRadius r)) r (by omega)
  have hdims := staticPointDimensions_dyadic
    (euclideanPresentation n) O (variableCodingMap S T)
  simpa only [b, I, w] using
    And.intro
      ((hdims.1.trans (Filter.liminf_congr hdyadic)).trans
        (hshift.1.trans hnormalize.1))
      ((hdims.2.trans (Filter.limsup_congr hdyadic)).trans
        (hshift.2.trans hnormalize.2))

/-- The lower point dimension of a variable-ratio coding equals the
similarity dimension times its Billingsley dimension.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.3). -/
theorem variableRatioCoding_pointDimension_eq
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i))
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
      ENNReal.ofReal d * billingsleyDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  let π := similarityBillingsleyProbability S.ratios d hd
  have hπ : IsComputableRealFamilyIn O (fun i => π.weight i) := hπc
  have hmain := variableRatioCoding_pointDimensions_information_rates
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC T
  have hstop :
      liminf (fun r : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation π
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop =
      liminf (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m))) atTop := by
    simpa only [π] using variableRatioCanonicalPrefix_liminf_transfer
      O S.ratios A d α hd m₀ hm₀ T
  have hrate :
      (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m))) =ᶠ[atTop]
        billingsleyComplexityRate π O T := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (billingsleyComplexityRate_eq_ofReal_div
      π S.ratios.card_ge_two O T m (by omega)).symm
  calc
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
        ENNReal.ofReal d * liminf (fun r : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
            billingsleyInformation π
              (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop := hmain.1
    _ = ENNReal.ofReal d * liminf (fun m : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
            billingsleyInformation π (kAryPrefix T m))) atTop := by rw [hstop]
    _ = ENNReal.ofReal d * billingsleyLowerComplexityRate π O T :=
      congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal d * z)
        (Filter.liminf_congr hrate)
    _ = ENNReal.ofReal d * billingsleyDimension π O T := by
      rw [billingsleyDimension_eq_lowerComplexityRate
        π S.ratios.card_ge_two O T hπ]

/-- The upper point dimension of a variable-ratio coding equals the
similarity dimension times its Billingsley strong dimension.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.4). -/
theorem variableRatioCoding_strongPointDimension_eq
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i))
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
      ENNReal.ofReal d * billingsleyStrongDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  let π := similarityBillingsleyProbability S.ratios d hd
  have hπ : IsComputableRealFamilyIn O (fun i => π.weight i) := hπc
  have hmain := variableRatioCoding_pointDimensions_information_rates
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC T
  have hstop :
      limsup (fun r : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
          billingsleyInformation π
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop =
      limsup (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m))) atTop := by
    simpa only [π] using variableRatioCanonicalPrefix_limsup_transfer
      O S.ratios A d α hd m₀ hm₀ T
  have hrate :
      (fun m : ℕ => ENNReal.ofReal
        ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m))) =ᶠ[atTop]
        billingsleyComplexityRate π O T := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (billingsleyComplexityRate_eq_ofReal_div
      π S.ratios.card_ge_two O T m (by omega)).symm
  calc
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
        ENNReal.ofReal d * limsup (fun r : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O
            (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T) : ℝ) /
            billingsleyInformation π
              (canonicalApproxPrefix S.ratios A m₀ hm₀.1 r T))) atTop := hmain.2
    _ = ENNReal.ofReal d * limsup (fun m : ℕ => ENNReal.ofReal
          ((kAryWordComplexity k O (kAryPrefix T m) : ℝ) /
            billingsleyInformation π (kAryPrefix T m))) atTop := by rw [hstop]
    _ = ENNReal.ofReal d * billingsleyUpperComplexityRate π O T :=
      congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal d * z)
        (Filter.limsup_congr hrate)
    _ = ENNReal.ofReal d * billingsleyStrongDimension π O T := by
      rw [billingsleyStrongDimension_eq_upperComplexityRate
        π S.ratios.card_ge_two O T hπ]

end Kolmogorov.PointToSet
