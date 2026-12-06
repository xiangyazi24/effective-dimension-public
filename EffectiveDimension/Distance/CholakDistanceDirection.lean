/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceTrue
import EffectiveDimension.Distance.PinnedGeometry

/-!
# The slope label of the true target determines the direction

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3, repaired form. In a
chart where the `i`-th coordinate of `x - y` is bounded below, the slope
label of the grid word of `x` at the true centre of `y`, read at precision
`q`, names the radial direction `e = (x - y)/|x - y|` to precision `q - c`.
Hence `K^O_{q-c}(e) ≤ K^O(label) + O(log q)` for every oracle `O`.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Normalization is Lipschitz away from the origin -/

theorem normalize_sub_le (a b : PlanePoint) (ha : 1 ≤ ‖a‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ := by
  have ha0 : 0 < ‖a‖ := by linarith
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    simp only [norm_zero, inv_zero, zero_smul, sub_zero, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ ha0.ne']
    linarith
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h1 : ‖a‖⁻¹ * ‖a - b‖ ≤ ‖a - b‖ := by
    rw [inv_mul_le_iff₀ ha0]; nlinarith [norm_nonneg (a - b)]
  have h2 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ ≤ ‖a - b‖ := by
    have : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by field_simp
    have h3 := abs_norm_sub_norm_le b a
    rw [← norm_neg (b - a), neg_sub] at h3
    calc |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
          rw [this, abs_div, abs_of_pos (mul_pos ha0 hb0)]; field_simp
      _ ≤ |‖b‖ - ‖a‖| := div_le_self (abs_nonneg _) ha
      _ ≤ ‖a - b‖ := h3
  linarith

theorem normalize_smul_pos (c : ℝ) (hc : 0 < c) (b : PlanePoint) :
    ‖c • b‖⁻¹ • (c • b) = ‖b‖⁻¹ • b := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv, mul_assoc,
    mul_left_comm, inv_mul_cancel₀ hc.ne', mul_one]

/-! ## The chart vector of a slope -/

/-- The vector with `i`-th coordinate `σ` and other coordinate `σ μ`. -/
def chartVec (σ : ℝ) (i : Fin 2) (μ : ℝ) : PlanePoint :=
  if i = 0 then !₂[σ, σ * μ] else !₂[σ * μ, σ]

theorem chartVec_apply_i (σ : ℝ) (i : Fin 2) (μ : ℝ) : chartVec σ i μ i = σ := by
  fin_cases i <;> simp [chartVec]

theorem chartVec_apply_oth (σ : ℝ) (i : Fin 2) (μ : ℝ) : chartVec σ i μ (oth i) = σ * μ := by
  fin_cases i <;> simp [chartVec, oth]

theorem chartVec_sub (σ : ℝ) (hσ : |σ| = 1) (i : Fin 2) (μ ν : ℝ) :
    ‖chartVec σ i μ - chartVec σ i ν‖ = |μ - ν| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
  fin_cases i <;>
    simp [chartVec, ← mul_sub, mul_pow, hσ2, Real.sqrt_sq_eq_abs]

theorem one_le_norm_chartVec (σ : ℝ) (hσ : |σ| = 1) (i : Fin 2) (μ : ℝ) :
    1 ≤ ‖chartVec σ i μ‖ := by
  have h := PiLp.norm_apply_le (chartVec σ i μ) i
  rw [chartVec_apply_i, Real.norm_eq_abs, hσ] at h
  exact h

/-- A vector with nonzero `i`-th coordinate is a positive multiple of the
chart vector of its slope. -/
theorem eq_smul_chartVec (D : PlanePoint) (i : Fin 2) (σ : ℝ) (hσ : σ * |D i| = D i)
    (hD : D i ≠ 0) : D = |D i| • chartVec σ i (D (oth i) / D i) := by
  ext k
  rw [PiLp.smul_apply, smul_eq_mul]
  by_cases hk : k = i
  · subst hk; rw [chartVec_apply_i, mul_comm, hσ]
  · rw [oth_eq_of_ne hk, chartVec_apply_oth,
      show |D i| * (σ * (D (oth i) / D i)) = (σ * |D i|) * D (oth i) / D i by ring, hσ]
    field_simp

/-! ## Perturbing a slope -/

theorem slope_perturb {Di Do Di' Do' η lam R : ℝ} (hlam : 0 < lam) (h2η : 2 * η ≤ lam)
    (hDi : lam ≤ |Di|) (hDo : |Do| ≤ R) (hi : |Di' - Di| ≤ η) (ho : |Do' - Do| ≤ η) :
    |Do' / Di' - Do / Di| ≤ 2 * η * (lam + R) / lam ^ 2 := by
  have hη : 0 ≤ η := (abs_nonneg _).trans hi
  have hR : 0 ≤ R := (abs_nonneg _).trans hDo
  have hDi0 : 0 < |Di| := hlam.trans_le hDi
  have hDi'1 : |Di| / 2 ≤ |Di'| := by
    have h := abs_sub_abs_le_abs_sub Di Di'
    rw [abs_sub_comm Di Di'] at h
    linarith
  have hDi'0 : 0 < |Di'| := by linarith
  have hne : Di ≠ 0 := abs_pos.mp hDi0
  have hne' : Di' ≠ 0 := abs_pos.mp hDi'0
  have key : Do' / Di' - Do / Di = ((Do' - Do) * Di - Do * (Di' - Di)) / (Di' * Di) := by
    field_simp; ring
  have hnum : |(Do' - Do) * Di - Do * (Di' - Di)| ≤ η * |Di| + R * η := by
    have h1 : |(Do' - Do) * Di| ≤ η * |Di| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ho (abs_nonneg _)
    have h2 : |Do * (Di' - Di)| ≤ R * η := by
      rw [abs_mul]; exact mul_le_mul hDo hi (abs_nonneg _) hR
    have h3 := abs_sub _ _ |>.trans (add_le_add h1 h2)
    exact h3
  rw [key, abs_div, abs_mul]
  calc |(Do' - Do) * Di - Do * (Di' - Di)| / (|Di'| * |Di|)
      ≤ (η * |Di| + R * η) / (|Di| / 2 * |Di|) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_right hDi'1 hDi0.le)
    _ = 2 * η / |Di| + 2 * R * η / |Di| ^ 2 := by field_simp
    _ ≤ 2 * η / lam + 2 * R * η / lam ^ 2 :=
        add_le_add (div_le_div_of_nonneg_left (by positivity) hlam hDi)
          (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hR) hη)
            (by positivity) (pow_le_pow_left₀ hlam.le hDi 2))
    _ = 2 * η * (lam + R) / lam ^ 2 := by field_simp

/-! ## The direction decoder -/

/-- The rational chord whose right-angle rotation is the chart vector. -/
def wvec (σ : ℚ) (i : Fin 2) (t : ℚ) : Q2 :=
  if i = 0 then pt2 (σ * t) (-σ) else pt2 σ (-(σ * t))

theorem planarRotation_wvec (σ : ℚ) (i : Fin 2) (t : ℚ) :
    planarRotation (rationalEuclideanPoint (wvec σ i t)) = chartVec σ i t := by
  apply PiLp.ext; intro k
  fin_cases i <;> fin_cases k <;> simp [planarRotation, wvec, pt2, chartVec]

theorem wvec_computable {α : Type*} [Primcodable α] (σ : ℚ) (i : Fin 2) {t : α → ℚ}
    (ht : Computable t) : Computable (fun a => wvec σ i (t a)) := by
  have hm : Computable (fun a => σ * t a) := computable₂_ratMul.comp (Computable.const σ) ht
  have hn : Computable (fun a => -(σ * t a)) :=
    (ComputableReals.computable_ratSub.comp (Computable.const 0) hm).of_eq
      (fun _ => zero_sub _)
  by_cases hi : i = 0
  · exact (pt2_computable hm (Computable.const (-σ))).of_eq (fun a => by simp [wvec, hi])
  · exact (pt2_computable (Computable.const σ) hn).of_eq (fun a => by simp [wvec, hi])

/-- Read a slope label at a precision and output the normalized chart direction. -/
def dirDecode (σ : ℚ) (i : Fin 2) (p : BitString × ℕ) : BitString :=
  vcode (rationalPlanarNormal (wvec σ i ((zdecode p.1 : ℚ) / ((2 ^ p.2 : ℕ) : ℚ))) p.2)

theorem dirDecode_computable (σ : ℚ) (i : Fin 2) : Computable (dirDecode σ i) := by
  have hD : Computable (fun p : BitString × ℕ => 2 ^ p.2) := comp_pow.comp Computable.snd
  have ht : Computable (fun p : BitString × ℕ => (zdecode p.1 : ℚ) / ((2 ^ p.2 : ℕ) : ℚ)) :=
    computable_of_num_den (zdecode_computable.comp Computable.fst) hD
      (fun _ => by positivity) (fun _ => rfl)
  have hw := wvec_computable σ i ht
  have hN : Computable (fun p : BitString × ℕ => rationalPlanarNormal
      (wvec σ i ((zdecode p.1 : ℚ) / ((2 ^ p.2 : ℕ) : ℚ))) p.2) :=
    (rationalPlanarNormal_computable.comp (hw.pair Computable.snd)).of_eq (fun _ => rfl)
  exact (vcode_computable.comp hN).of_eq (fun _ => rfl)

/-! ## The label names the direction -/

/-- Cholak et al., Theorem 3 (repaired), the label-to-direction step. In a chart
where `|x_i - y_i| ≥ λ` and `|x_{i'} - y_{i'}| ≤ R`, the precision-`q` slope
label of the grid word of `x` at the true centre of `y` names the radial
direction `e = (x - y)/|x - y|` to precision `q - c`, for every oracle. -/
theorem direction_precision_le_label (O : Set ℕ) (y x : PlanePoint) (i : Fin 2) {lam R : ℝ}
    (hlam : 0 < lam) (hDi : lam ≤ |x i - y i|) (hDo : |x (oth i) - y (oth i)| ≤ R) :
    ∃ c : ℕ, ∃ C : ℝ, ∀ q r : ℕ, c ≤ q → q ≤ r →
      (precisionComplexityNat (euclideanPresentation 2) O (pinnedRadialDirection y x)
          (dyadicRadius (q - c)) : ℝ) ≤
        (oracleComplexity O (zcode (slopeLabel i q (trueCentre y r) (realDyadicGrid x r))) : ℝ) +
          2 * Real.logb 2 ((q : ℝ) + 1) + C := by
  classical
  have hR : 0 ≤ R := (abs_nonneg _).trans hDo
  set D : PlanePoint := x - y with hDdef
  have hDi' : D i = x i - y i := by rw [hDdef, PiLp.sub_apply]
  have hDo' : D (oth i) = x (oth i) - y (oth i) := by rw [hDdef, PiLp.sub_apply]
  have hD0 : D i ≠ 0 := by
    intro h; rw [hDi'] at h; rw [h, abs_zero] at hDi; linarith
  -- the sign of the leading coordinate
  set σQ : ℚ := if 0 < x i - y i then 1 else -1 with hσQ
  have hσabs : |(σQ : ℝ)| = 1 := by
    rw [hσQ]; split_ifs <;> simp
  have hσ : (σQ : ℝ) * |D i| = D i := by
    rw [hσQ, hDi']
    split_ifs with h
    · simp [abs_of_pos h]
    · have h' : x i - y i < 0 := lt_of_le_of_ne (not_lt.mp h) (by rw [← hDi']; exact hD0)
      simp [abs_of_neg h']
  -- the direction as a normalized chart vector
  set μ : ℝ := D (oth i) / D i with hμ
  set V : PlanePoint := chartVec (σQ : ℝ) i μ with hV
  have hDV : D = |D i| • V := eq_smul_chartVec D i _ hσ hD0
  have he : pinnedRadialDirection y x = ‖V‖⁻¹ • V := by
    change ‖D‖⁻¹ • D = _
    calc ‖D‖⁻¹ • D = ‖|D i| • V‖⁻¹ • (|D i| • V) := by rw [← hDV]
      _ = ‖V‖⁻¹ • V := normalize_smul_pos _ (abs_pos.mpr hD0) V
  -- constants
  set K₁ : ℝ := 6 * (lam + R) / lam ^ 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := div_nonneg (by linarith) (by positivity)
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max (3 + 2 * K₁) (6 / lam)) (by norm_num : (1 : ℝ) < 2)
  have hc1 : 3 + 2 * K₁ < 2 ^ c := (le_max_left _ _).trans_lt hc
  have hc2 : 6 / lam < 2 ^ c := (le_max_right _ _).trans_lt hc
  obtain ⟨C₀, hC₀⟩ := oracle_precision_parameter_finite_cost O (fun _ : Unit => dirDecode σQ i)
    (fun _ => dirDecode_computable σQ i)
  refine ⟨c, C₀, fun q r hcq hqr => ?_⟩
  have hq0 : (0 : ℝ) < 2 ^ q := by positivity
  have hr0 : (0 : ℝ) < 2 ^ r := by positivity
  have h2cq : (2 : ℝ) ^ c ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hcq
  have h2qr : (2 : ℝ) ^ q ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hqr
  set v := trueCentre y r with hv
  set g := realDyadicGrid x r with hg
  set j := slopeLabel i q v g with hj
  set t : ℚ := (j : ℚ) / ((2 ^ q : ℕ) : ℚ) with ht
  set N := rationalPlanarNormal (wvec σQ i t) q with hN
  -- the decoder output
  have hdec : dirDecode σQ i (zcode j, q) = vcode N := by
    simp only [dirDecode, zdecode_zcode, hN, ht]
  have hK := hC₀ () (zcode j) q
  simp only [hdec] at hK
  -- the rational normal is close to the normalized chart vector at `t`
  set W := rationalEuclideanPoint (wvec σQ i t) with hW
  set Vt : PlanePoint := chartVec (σQ : ℝ) i (t : ℝ) with hVt
  have hWrot : planarRotation W = Vt := planarRotation_wvec σQ i t
  have hWn : ‖W‖ = ‖Vt‖ := by rw [← planarRotation_norm W, hWrot]
  have hVt1 : 1 ≤ ‖Vt‖ := one_le_norm_chartVec _ hσabs i _
  have hW0 : W ≠ 0 := by
    intro h; rw [h, norm_zero] at hWn; linarith
  have herr := rationalPlanarNormal_error (wvec σQ i t) hW0 q
  rw [← hW, hWrot, hWn] at herr
  have herr' : ‖rationalEuclideanPoint N - ‖Vt‖⁻¹ • Vt‖ ≤ 1 / 2 ^ q := by
    refine herr.trans ?_
    rw [div_le_iff₀ (by linarith), one_div]
    exact le_mul_of_one_le_right (by positivity) hVt1
  -- the slope of the rational data
  set μ' : ℝ := (slope i v g : ℝ) with hμ'
  have hfloor : |(t : ℝ) - μ'| ≤ 1 / 2 ^ q := by
    have h1q : (j : ℚ) ≤ 2 ^ q * slope i v g := Int.floor_le _
    have h2q : 2 ^ q * slope i v g < (j : ℚ) + 1 := Int.lt_floor_add_one _
    have h1 : (j : ℝ) ≤ 2 ^ q * μ' := by rw [hμ']; exact_mod_cast h1q
    have h2 : 2 ^ q * μ' < (j : ℝ) + 1 := by rw [hμ']; exact_mod_cast h2q
    have htr : (t : ℝ) = (j : ℝ) / 2 ^ q := by rw [ht]; push_cast; ring
    rw [htr]
    have a1 : (j : ℝ) / 2 ^ q ≤ μ' := by rw [div_le_iff₀ hq0]; linarith
    have a2 : μ' < (j : ℝ) / 2 ^ q + 1 / 2 ^ q := by
      rw [← add_div, lt_div_iff₀ hq0]; linarith
    rw [abs_le]; constructor <;> linarith
  -- the rational slope is close to the true slope
  have hgx : ∀ k, |((g k : ℚ) : ℝ) - x k| ≤ 1 / 2 ^ r := by
    intro k
    obtain ⟨h1, h2⟩ := realDyadicFloor_error (x k) r
    rw [dyadicRadius_eq] at h2
    have : ((g k : ℚ) : ℝ) = (realDyadicFloor (x k) r : ℝ) := rfl
    rw [this, abs_sub_comm, abs_of_nonneg h1]
    exact h2.le
  have hvy : ∀ k, |((v k : ℚ) : ℝ) - y k| ≤ 2 / 2 ^ r := fun k => (trueCentre_close y r k).le
  have hcoord : ∀ k, |(((g k : ℚ) : ℝ) - ((v k : ℚ) : ℝ)) - (x k - y k)| ≤ 3 / 2 ^ r := by
    intro k
    have a := abs_le.mp (hgx k)
    have b := abs_le.mp (hvy k)
    rw [abs_le]; constructor
    · have : -(3 / 2 ^ r : ℝ) = -(1 / 2 ^ r) + -(2 / 2 ^ r) := by ring
      linarith
    · have : (3 / 2 ^ r : ℝ) = 1 / 2 ^ r + 2 / 2 ^ r := by ring
      linarith
  have h2η : 2 * (3 / 2 ^ r : ℝ) ≤ lam := by
    have h6 : 6 / lam < 2 ^ r := hc2.trans_le (h2cq.trans h2qr)
    rw [div_lt_iff₀ hlam] at h6
    rw [show 2 * (3 / 2 ^ r : ℝ) = 6 / 2 ^ r by ring, div_le_iff₀ hr0]
    linarith
  have hμ'eq : μ' = (((g (oth i) : ℚ) : ℝ) - ((v (oth i) : ℚ) : ℝ)) /
      (((g i : ℚ) : ℝ) - ((v i : ℚ) : ℝ)) := by
    rw [hμ']; simp only [slope, sub2]; push_cast; rfl
  have hslope : |μ' - μ| ≤ K₁ / 2 ^ q := by
    have h := slope_perturb (Di := D i) (Do := D (oth i)) (R := R) hlam h2η (by rw [hDi']; exact hDi)
      (by rw [hDo']; exact hDo) (by rw [hDi']; exact hcoord i) (by rw [hDo']; exact hcoord (oth i))
    rw [← hμ'eq, ← hμ] at h
    refine h.trans ?_
    rw [show 2 * (3 / 2 ^ r) * (lam + R) / lam ^ 2 = K₁ / 2 ^ r by rw [hK₁]; field_simp; ring]
    exact div_le_div_of_nonneg_left hK₁0 hq0 h2qr
  -- assemble the distance bound
  have hnorm := normalize_sub_le Vt V hVt1
  rw [hVt, hV, chartVec_sub _ hσabs] at hnorm
  have htot : dist (rationalEuclideanPoint N) (pinnedRadialDirection y x) ≤ (3 + 2 * K₁) / 2 ^ q := by
    rw [he, dist_eq_norm]
    calc ‖rationalEuclideanPoint N - ‖V‖⁻¹ • V‖
        ≤ ‖rationalEuclideanPoint N - ‖Vt‖⁻¹ • Vt‖ + ‖‖Vt‖⁻¹ • Vt - ‖V‖⁻¹ • V‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 / 2 ^ q + 2 * |(t : ℝ) - μ| := by
          refine add_le_add herr' ?_
          rw [hVt, hV]; exact hnorm
      _ ≤ 1 / 2 ^ q + 2 * (1 / 2 ^ q + K₁ / 2 ^ q) := by
          have := abs_sub_le (t : ℝ) μ' μ
          nlinarith
      _ = (3 + 2 * K₁) / 2 ^ q := by ring
  have hdist : dist (rationalEuclideanPoint N) (pinnedRadialDirection y x) <
      dyadicRadius (q - c) := by
    refine htot.trans_lt ?_
    have hsplit : (2 : ℝ) ^ q = 2 ^ (q - c) * 2 ^ c := by
      rw [← pow_add, Nat.sub_add_cancel hcq]
    rw [dyadicRadius_eq, hsplit]
    have hqc : (0 : ℝ) < 2 ^ (q - c) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hqc]
    nlinarith
  have hP := euclideanPrecisionComplexity_le_rationalVectorCode O 2 _ (q - c) N hdist
  have hP' : (precisionComplexityNat (euclideanPresentation 2) O (pinnedRadialDirection y x)
      (dyadicRadius (q - c)) : ℝ) ≤ (oracleComplexity O (vcode N) : ℝ) := by
    exact_mod_cast hP
  linarith

end

end Kolmogorov.PointToSet.Cholak
