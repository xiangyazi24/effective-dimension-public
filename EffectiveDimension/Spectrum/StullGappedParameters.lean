/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullGapTower
import EffectiveDimension.Spectrum.StullFixedCutFirstHitting
import EffectiveDimension.Optimal.MaskedPointSupply
import EffectiveDimension.Products.ProductPacking
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Spectrum.StullRandomBlockTranslation
import EffectiveDimension.Projections.OptimalHausdorffProductRates

/-!
# Lines with synchronous tower-sparse binary gaps

For Stull, arXiv:2102.00134v3, Proposition 18 and Lemma 19. Both line
parameters vanish on every gap `[8T_k, 9T_k)`. Their pair complexity is
twice the number of kept positions, up to a logarithmic term, so the pair
has dimension in `(1, 16/9]`.
-/

namespace Kolmogorov.PointToSet

open Filter Finset
open scoped ENNReal Computability BigOperators
open Kolmogorov.Gale (natRate liminf_natRate_le_of_frequently_linear_slack)

/-- In the high-dimensional section of Stull (2022) a rational slope, in
particular the boundary slope one, is impossible. -/
theorem stull2102_high_slope_ne_rational (a b d : ℝ) (hd : 1 < d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d) (q : ℚ) : a ≠ q := by
  rintro rfl
  have heq : lineParameters 0 b + rationalTranslationVector (rationalFirstCoordinateShift q) =
      lineParameters (q : ℝ) b := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rationalTranslationVector, rationalFirstCoordinateShift, PiLp.add_apply]
  have h := planeFirstCoordinate_lowerDimension_rationalTranslation ∅ q (lineParameters 0 b)
  rw [heq,hDim] at h
  exact highDimension_slope_ne_zero 0 b d hd h.symm rfl

/-- Dimension at most `t` from frequent linear upper bounds on the plane. -/
theorem stull2102_dimension_le_of_frequent (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (h : ∀ u : ℝ, t < u → ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius r) : ℝ) ≤
        u * (r : ℝ)) :
    (staticPointDimensions (euclideanPresentation 2) ∅ p).1 ≤ ENNReal.ofReal t := by
  let f : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius r)
  have hRate : liminf (natRate f) atTop ≤ ENNReal.ofReal t := by
    apply liminf_natRate_le_of_frequently_linear_slack f t 0
    intro u hu
    simpa only [add_zero] using h u hu
  rw [staticPointDimension_dyadic_succ_liminf]
  calc
    liminf (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius (r + 1)) : ℝ≥0∞) /
        ((r + 1 : ℕ) : ℝ≥0∞)) atTop = liminf (fun r : ℕ => natRate f (r + 1)) atTop := rfl
    _ = liminf (natRate f) atTop := liminf_nat_add _ 1
    _ ≤ ENNReal.ofReal t := hRate

private theorem gapOff_le_quarter (r : ℕ) : maskOffCount gapMask r ≤ r / 4 := by
  have hex : ∃ k, r ≤ 8 * gapTower (k + 1) :=
    ⟨r, by have := gapTower_ge (r + 1); omega⟩
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, r ≤ 8 * gapTower (k + 1) ∧
      ∀ m, m < k → ¬ r ≤ 8 * gapTower (m + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hle := gapOff_count_le k r hk
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    simp only [gapTower, Finset.range_zero, Finset.sum_empty, zero_add] at hle
    omega
  · have hprev : 8 * gapTower k < r := by
      have := hmin (k - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      omega
    have hs := gapTower_earlier_sum_small k h0
    omega

/-- A masked real: relative precision lower bound (for any oracle) and
oracle-free upper bound, both with the number of erased positions. -/
private theorem gappedScalar (B : Set ℕ) : ∃ x : ℝ, (0 ≤ x ∧ x < 1) ∧
    (∀ k n : ℕ, 8 * gapTower k ≤ n → n < 9 * gapTower k → signedBinaryBit x n = false) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (r : ℝ) - maskOffCount gapMask r - C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤ eucPrecision B x r ∧
      eucPrecision ∅ x r ≤ (r : ℝ) - maskOffCount gapMask r +
        C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨y, hy0, hy1, Cy, hCy, hy⟩ := exists_relative_prefix_random B
  let u := signedBinaryBit (y 0)
  have hu := signedBinaryBit_canonical (y 0)
  have hw := maskedBits_canonical gapMask u hu
  have hmk : Primrec (fun z : ℕ × ℕ => (fun (_ : ℕ) (n : ℕ) => gapMask n) z.1 z.2) :=
    gapMask_primrec.comp Primrec.snd
  obtain ⟨C₁, hC₁, hlow⟩ := masked_precision_lower B (fun _ => gapMask) hmk
  obtain ⟨C₂, hC₂, hup⟩ := masked_precision_upper ∅ (fun _ => gapMask) hmk
  have hl2 : Real.logb 2 (((0 : ℕ) : ℝ) + 2) = 1 := by
    rw [Nat.cast_zero, zero_add]
    exact Real.logb_self_eq_one (by norm_num)
  refine ⟨binaryReal (maskedBits gapMask u), ⟨binaryReal_nonneg_of _, binaryReal_lt_one_of _ hw⟩, ?_,
    Cy + 2 * C₁ + 2 * C₂, by positivity, ?_⟩
  · intro k n h₁ h₂
    rw [signedBinaryBit_binaryReal _ hw]
    have := (gapMask_eq_false_iff n).2 ⟨k, h₁, h₂⟩
    simp [maskedBits, this]
  intro r
  have hys : euclideanOne (binaryReal u) = y := by
    rw [show binaryReal u = y 0 from binaryReal_signedBinaryBit _ hy0 hy1]
    apply PiLp.ext; intro i; exact congrArg y (Subsingleton.elim 0 i)
  have hL := stullRandomBlock_log_nonneg r
  have hcount : (maskOnCount gapMask r : ℝ) = r - maskOffCount gapMask r := by
    have := maskOnCount_add_maskOffCount gapMask r
    have h' : (maskOnCount gapMask r : ℝ) + maskOffCount gapMask r = r := by exact_mod_cast this
    linarith
  constructor
  · have hh := hlow gapMask u 0 r hu (fun n _ => rfl)
    rw [hys] at hh
    simp only [hl2] at hh
    unfold eucPrecision
    have := hy r
    linarith only [hh, this, mul_nonneg hC₁ hL, mul_nonneg hCy hL, mul_nonneg hC₂ hL, hC₁, hCy, hC₂]
  · have hh := hup gapMask u 0 r hu (fun n _ => rfl)
    simp only [hl2] at hh
    unfold eucPrecision
    rw [hcount] at hh
    linarith only [hh, mul_nonneg hC₂ hL, mul_nonneg hC₁ hL, mul_nonneg hCy hL, hC₂, hC₁, hCy]

/-- Stull (2022), counterexample parameters for Propositions 18 and Lemma 19:
high-dimensional line parameters in the unit square, with dimension at most
`16/9`, both of whose binary expansions vanish on every tower-sparse gap, whose
pair complexity is twice the kept count up to a logarithmic term. -/
theorem stull2102_exists_gapped_parameters : ∃ a b d C : ℝ, 0 ≤ C ∧
    (0 < a ∧ a < 1) ∧ (0 ≤ b ∧ b < 1) ∧ 1 < d ∧ d ≤ 16 / 9 ∧
    (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 =
      ENNReal.ofReal d ∧
    (∀ k n : ℕ, 8 * gapTower k ≤ n → n < 9 * gapTower k →
      signedBinaryBit a n = false ∧ signedBinaryBit b n = false) ∧
    ∀ r : ℕ, 2 * ((r : ℝ) - maskOffCount gapMask r) -
        C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
        (dyadicRadius r) : ℝ) := by
  obtain ⟨b, hb, hbg, Cb, hCb, hbK⟩ := gappedScalar ∅
  obtain ⟨a, ha, hag, Ca, hCa, haK⟩ :=
    gappedScalar (oracleJoin ∅ (pointOracle (euclideanOne b)))
  obtain ⟨Cl, hCl, hlow⟩ := euclideanProduct_precision_relative_lower 1 1 (by decide)
    (by decide) ∅ (euclideanOne b)
  obtain ⟨Cs, hCs, hsub⟩ := euclideanProduct_precision_subadditive 1 1 (by decide) (by decide) ∅
  let C₀ := Ca + Cb + 20 + Cl
  have hC₀ : 0 ≤ C₀ := by positivity
  have hLower : ∀ r : ℕ, 2 * ((r : ℝ) - maskOffCount gapMask r) -
      C₀ * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
        (dyadicRadius r) : ℝ) := by
    intro r
    have hh := hlow (euclideanOne a) r
    change _ ≤ (precisionComplexityNat _ _ (lineParameters a b) _ : ℝ) + _ + _ at hh
    have h₁ := (hbK r).1
    have h₂ := (haK r).1
    unfold eucPrecision at h₁ h₂
    have hL := stullRandomBlock_log_nonneg r
    linarith only [hh, h₁, h₂, mul_nonneg hCl hL, mul_nonneg hCa hL, mul_nonneg hCb hL,
      hCl, hCa, hCb, hL]
  let D := (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1
  have hfin : D ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ((euclidean_lower_relative_dimension_le_upper 2 ∅ (lineParameters a b)).trans
      (euclidean_upper_relative_dimension_le_ambient 2 ∅ (lineParameters a b)))
  have heq := ENNReal.ofReal_toReal hfin
  have hdim : ENNReal.ofReal (5 / 4) ≤ D := by
    apply lowerDimension_of_precisionDyadic_eventually_ge
    obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound C₀ (1 / 4) (by norm_num)
    filter_upwards [eventually_ge_atTop R] with r hr
    have hq := gapOff_le_quarter r
    have hq' : (maskOffCount gapMask r : ℝ) * 4 ≤ r := by
      exact_mod_cast (show maskOffCount gapMask r * 4 ≤ r by omega)
    have hl := hLower r
    have hRr := hR r hr
    linarith only [hl, hq', hRr]
  rw [← heq] at hdim
  have hd : 1 < D.toReal := by
    have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ D.toReal)).1 hdim
    linarith
  -- upper bound on the dimension along the gap ends
  have hupper : D ≤ ENNReal.ofReal (16 / 9) := by
    apply stull2102_dimension_le_of_frequent (lineParameters a b)
    intro u hu
    obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound (Ca + Cb + 16 + Cs)
      (u - 16 / 9) (by linarith)
    refine frequently_atTop.2 fun N => ?_
    obtain ⟨k, hk⟩ : ∃ k, k = max N R := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, n = 9 * gapTower k := ⟨_, rfl⟩
    have hTk : k ≤ gapTower k := gapTower_ge k
    have hnN : N ≤ n := by omega
    refine ⟨n, hnN, ?_⟩
    have hcount := gapOff_count_ge k n (by omega)
    have hh := hsub (euclideanOne a) (euclideanOne b) n
    change (precisionComplexityNat _ _ (lineParameters a b) _ : ℝ) ≤ _ at hh
    have h₁ := (haK n).2
    have h₂ := (hbK n).2
    unfold eucPrecision at h₁ h₂
    have hRk := hR n (by omega)
    have hL := stullRandomBlock_log_nonneg n
    have hc : (gapTower k : ℝ) ≤ maskOffCount gapMask n := by exact_mod_cast hcount
    have hnr : (n : ℝ) = 9 * (gapTower k : ℝ) := by rw [hn]; push_cast; ring
    linarith only [hh, h₁, h₂, hRk, hc, hnr, mul_nonneg hCa hL, mul_nonneg hCb hL,
      mul_nonneg hCs hL, hCa, hCb, hCs, hL]
  have hd2 : D.toReal ≤ 16 / 9 := by
    have := ENNReal.toReal_mono (by simp) hupper
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 16 / 9)] using this
  have ha0 := highDimension_slope_ne_zero a b D.toReal hd heq.symm
  exact ⟨a, b, D.toReal, C₀, hC₀, ⟨lt_of_le_of_ne ha.1 ha0.symm, ha.2⟩, hb, hd, hd2, heq.symm,
    fun k n h₁ h₂ => ⟨hag k n h₁ h₂, hbg k n h₁ h₂⟩, hLower⟩


private theorem gapPlaneNat_le_add (x y : EuclideanSpace ℝ (Fin 2)) (c : ℕ)
    (h : ∀ δ : ℝ, precisionComplexity (euclideanPresentation 2) ∅ y δ ≤
      precisionComplexity (euclideanPresentation 2) ∅ x δ + (c : ENat))
    (δ : ℝ) (hδ : 0 < δ) :
    precisionComplexityNat (euclideanPresentation 2) ∅ y δ ≤
      precisionComplexityNat (euclideanPresentation 2) ∅ x δ + c := by
  obtain ⟨i, hi, hmin⟩ := staticPointDimensions_attained (euclideanPresentation 2) ∅ x δ hδ
  have hfinite : precisionComplexity (euclideanPresentation 2) ∅ x δ ≠ ⊤ := by
    rw [hmin]
    exact ENat.natCast_ne_top _
  have hfinite' : precisionComplexity (euclideanPresentation 2) ∅ x δ + (c : ENat) ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨hfinite, ENat.natCast_ne_top c⟩
  have hbound := ENat.toNat_le_toNat (h δ) hfinite'
  simpa only [precisionComplexityNat, ENat.toNat_add hfinite (ENat.natCast_ne_top c),
    ENat.toNat_natCast] using hbound

/-- Stull (2022), counterexample parameters with an integer shift of the slope:
the slope `a` lies in `(c, c+1)` for `c ∈ {0, 1, ...}` and `a - c` carries the
gaps. The pair complexity is that of the unshifted pair up to a constant. -/
theorem stull2102_exists_gapped_parameters_shift (c : ℕ) : ∃ a b d C : ℝ, 0 ≤ C ∧
    ((c : ℝ) < a ∧ a < c + 1) ∧ (0 ≤ b ∧ b < 1) ∧ 1 < d ∧ d ≤ 16 / 9 ∧
    (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 =
      ENNReal.ofReal d ∧
    (∀ k n : ℕ, 8 * gapTower k ≤ n → n < 9 * gapTower k →
      signedBinaryBit (a - c) n = false ∧ signedBinaryBit b n = false) ∧
    ∀ r : ℕ, 2 * ((r : ℝ) - maskOffCount gapMask r) -
        C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b)
        (dyadicRadius r) : ℝ) := by
  obtain ⟨a₀, b, d, C₀, hC₀, ha, hb, hd1, hd2, hDim, hgap, hlow⟩ :=
    stull2102_exists_gapped_parameters
  obtain ⟨c₁, hc₁⟩ := precisionComplexity_rationalTranslation_reverse 2 ∅
    (rationalFirstCoordinateShift (c : ℚ))
  have heq : lineParameters (a₀ + c) b = lineParameters a₀ b +
      rationalTranslationVector (rationalFirstCoordinateShift (c : ℚ)) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rationalTranslationVector, rationalFirstCoordinateShift, PiLp.add_apply]
  refine ⟨a₀ + c, b, d, C₀ + c₁, add_nonneg hC₀ (Nat.cast_nonneg _),
    ⟨by linarith only [ha.1], by linarith only [ha.2]⟩, hb, hd1, hd2, ?_, ?_, ?_⟩
  · rw [heq, planeFirstCoordinate_lowerDimension_rationalTranslation]
    exact hDim
  · intro k n h₁ h₂
    rw [add_sub_cancel_right]
    exact hgap k n h₁ h₂
  · intro r
    have hnat := gapPlaneNat_le_add (lineParameters (a₀ + c) b) (lineParameters a₀ b) c₁
      (fun δ => by
        have := hc₁ (lineParameters a₀ b) δ
        rwa [← heq] at this) (dyadicRadius r) (dyadicRadius_pos r)
    have hnatR : (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a₀ b)
        (dyadicRadius r) : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters (a₀ + c) b) (dyadicRadius r) : ℝ) + c₁ := by exact_mod_cast hnat
    have hl := hlow r
    have hL := stullRandomBlock_log_nonneg r
    have hc₁0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    linarith only [hnatR, hl, mul_nonneg hc₁0 hL, hc₁0]

end Kolmogorov.PointToSet
