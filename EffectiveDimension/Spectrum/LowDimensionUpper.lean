/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.SlopeRecovery
import EffectiveDimension.Spectrum.LineSpectrumEndpoints
import EffectiveDimension.Euclidean.ReconstructionCoding
import Mathlib.Tactic.Ring
import EffectiveDimension.Spectrum.SlopeInsertion
import EffectiveDimension.Dimension.Mayordomo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sparse-scale upper dimension estimates for inserted slopes

The separation argument follows the sparse first-hitting schedule of
Stull (2022), Section 4.2.  The rate calculation isolates the
information-theoretic estimate used in the upper-bound paragraph of
Theorem 9.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability
open Kolmogorov.Gale (natRate liminf_natRate_le_of_frequently_linear_slack)

/-- Sparse first-hitting dimension scales eventually have disjoint,
nonempty slope-copy blocks. Stull (2022), Theorem 9, Section 4.2. -/
theorem exists_separatedSlopeBlockSchedule
    {A : Set ℕ} {p : PlanePoint} {d : ℝ} {h : ℕ → ℕ}
    (hS : IsSparseDimensionScales A p d h) {s : ℝ}
    (hs : 0 < s ∧ s < 1) :
    ∃ J₀ : ℕ, IsSeparatedSlopeBlockSchedule s h J₀ := by
  obtain ⟨J, hJ⟩ :=
    sparse_dimension_scales_floor_separated
      h hS.1 hS.2.1 (fun j => hS.growth j) s hs.1
  refine ⟨J, ?_⟩
  intro j hj
  constructor
  · simpa only [slopeCopyCut] using hJ j hj
  · change ⌊s * (h j : ℝ)⌋₊ < h j
    have hpos : 0 < h j := by
      have hstart : h 0 ≤ h j :=
        hS.2.1.monotone (Nat.zero_le j)
      rw [hS.1] at hstart
      omega
    have hposR : (0 : ℝ) < (h j : ℝ) :=
      Nat.cast_pos.mpr hpos
    have hnonneg : 0 ≤ s * (h j : ℝ) :=
      mul_nonneg hs.1.le hposR.le
    have hlt : s * (h j : ℝ) < (h j : ℝ) := by
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right hs.2 hposR
    exact (Nat.floor_lt hnonneg).2 hlt

/-- Discarding finitely many initial copy blocks preserves
separation. Stull (2022), Theorem 9, Section 4.2. -/
theorem IsSeparatedSlopeBlockSchedule.mono
    {s : ℝ} {h : ℕ → ℕ} {J₀ J₁ : ℕ}
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (hJ : J₀ ≤ J₁) :
    IsSeparatedSlopeBlockSchedule s h J₁ := by
  intro j hj
  exact hsep j (hJ.trans hj)

/-- A nonnegative proportion bounds its associated natural floor.
Stull (2022), Theorem 9, slope-copy cut estimate. -/
private theorem slopeCopyCut_real_le
    (s : ℝ) (hs : 0 ≤ s) (h : ℕ → ℕ) (j : ℕ) :
    (slopeCopyCut s h j : ℝ) ≤ s * (h j : ℝ) := by
  change (⌊s * (h j : ℝ)⌋₊ : ℝ) ≤ s * (h j : ℝ)
  exact Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg _))

/-- An increasing sparse schedule beginning at one satisfies
j + 1 ≤ h j. Stull (2022), Section 4.2. -/
private theorem sparseScales_index_le
    (h : ℕ → ℕ) (hzero : h 0 = 1)
    (hmono : StrictMono h) (j : ℕ) :
    j + 1 ≤ h j := by
  induction j with
  | zero =>
      simp [hzero]
  | succ j ih =>
      have hj : h j < h (j + 1) :=
        hmono (Nat.lt_succ_self j)
      omega

/-- Linear upper bounds at all sufficiently late sparse scales
imply a lower-dimension bound. The precision is shifted from
h j to the positive index h j - 1, with a strict rate margin.
Stull (2022), Theorem 9, upper-limit argument. -/
private theorem sparseScales_dimension_le_of_linear_bound
    (z : PlanePoint) (h : ℕ → ℕ)
    (hzero : h 0 = 1) (hmono : StrictMono h)
    (t : ℝ)
    (hcost : ∀ u : ℝ, t < u →
      ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
        (precisionComplexityNat (euclideanPresentation 2) ∅
          z (dyadicRadius (h j)) : ℝ) ≤ u * (h j : ℝ)) :
    (staticPointDimensions (euclideanPresentation 2) ∅ z).1 ≤
      ENNReal.ofReal t := by
  have hfreq : ∀ u : ℝ, t < u →
      ∃ᶠ n : ℕ in atTop,
        (precisionComplexityNat (euclideanPresentation 2) ∅
          z (dyadicRadius n) : ℝ) ≤ u * (n : ℝ) + 0 := by
    intro u hu
    obtain ⟨J, hJ⟩ := hcost u hu
    apply (Filter.frequently_atTop).2
    intro M
    have hindex := sparseScales_index_le h hzero hmono (max J M)
    refine ⟨h (max J M), by omega, ?_⟩
    have hstage := hJ (max J M) (le_max_left J M)
    linarith only [hstage]
  have hlim :=
    liminf_natRate_le_of_frequently_linear_slack
      (fun n : ℕ =>
        precisionComplexityNat (euclideanPresentation 2) ∅
          z (dyadicRadius n)) t 0 hfreq
  rw [staticPointDimension_dyadic_succ_liminf 2 ∅ z]
  have hshift := Filter.liminf_nat_add
    (natRate (fun n : ℕ =>
      precisionComplexityNat (euclideanPresentation 2) ∅
        z (dyadicRadius n))) 1
  rw [← hshift] at hlim
  exact hlim

/-- The stage-wise coding estimate of Theorem 9, together with the
first-hitting schedule, makes the point's complexity rate at sparse
scales eventually smaller than every exponent above d + s.
Stull (2022), Theorem 9, upper-bound paragraph. -/
private theorem slopeInsertion_sparse_linear_bound
    (a b d s : ℝ) (hs : 0 < s)
    (h : ℕ → ℕ) (y : ℝ) (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (C : ℝ) (hC : 0 ≤ C) (J : ℕ)
    (hcost : ∀ j : ℕ, J ≤ j →
      (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (slopeInsertedAbscissa a y s h J₀))
          (dyadicRadius (h j)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius (h j)) : ℝ) +
        (slopeCopyCut s h j : ℝ) +
          C * Real.logb 2 ((h j : ℝ) + 2) + C) :
    ∀ u : ℝ, d + s < u →
      ∃ J₁ : ℕ, ∀ j : ℕ, J₁ ≤ j →
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (slopeInsertedAbscissa a y s h J₀))
          (dyadicRadius (h j)) : ℝ) ≤ u * (h j : ℝ) := by
  intro u hu
  let ε : ℝ := (u - (d + s)) / 3
  have hε : 0 < ε := by
    dsimp [ε]
    linarith only [hu]
  have hthree : 3 * ε = u - (d + s) := by
    dsimp [ε]
    ring
  have hlogLimit :=
    sparse_dimension_scales_log_ratio h hStage.2.1 (2 * C)
  obtain ⟨Jlog, hJlog⟩ :=
    (Filter.eventually_atTop).mp
      (hlogLimit.eventually (Iio_mem_nhds hε))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max J (max Jlog (N + 1)), ?_⟩
  intro j hj
  have hjCost : J ≤ j := by omega
  have hjLog : Jlog ≤ j := by omega
  have hjN : N + 1 ≤ j := by omega
  have hjPos : 0 < j := by omega
  have hNreal : (1 : ℝ) / ε < (j : ℝ) := by
    have hNle : (N : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (show N ≤ j by omega)
    exact hN.trans_le hNle
  have hjRpos : (0 : ℝ) < (j : ℝ) :=
    Nat.cast_pos.mpr hjPos
  have hOneOver : 1 / (j : ℝ) < ε := by
    have hh : (1 : ℝ) < (j : ℝ) * ε :=
      (div_lt_iff₀ hε).mp hNreal
    exact (div_lt_iff₀ hjRpos).mpr (by
      simpa only [mul_comm] using hh)
  have hHnat : 0 < h j := by
    have hstart : h 0 ≤ h j :=
      hStage.2.1.monotone (Nat.zero_le j)
    rw [hStage.1] at hstart
    omega
  have hHpos : (0 : ℝ) < (h j : ℝ) :=
    Nat.cast_pos.mpr hHnat
  have hlogOne : 1 ≤ Real.logb 2 ((h j : ℝ) + 2) := by
    have htwo : Real.logb 2 (2 : ℝ) = 1 :=
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ (h j : ℝ) + 2 by
          have hzero := Nat.cast_nonneg (α := ℝ) (h j)
          linarith only [hzero])
    linarith only [hmono, htwo]
  have hCpart : C ≤ C * Real.logb 2 ((h j : ℝ) + 2) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlogOne hC
  have hparameter :=
    (hStage.2.2 j hjPos).2.1
  have hcut := slopeCopyCut_real_le s hs.le h j
  have hpoint := hcost j hjCost
  have hbound :
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b (slopeInsertedAbscissa a y s h J₀))
        (dyadicRadius (h j)) : ℝ) ≤
        (d + s + 1 / (j : ℝ)) * (h j : ℝ) +
          (2 * C) * Real.logb 2 ((h j : ℝ) + 2) := by
    calc
      _ ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius (h j)) : ℝ) +
          (slopeCopyCut s h j : ℝ) +
          C * Real.logb 2 ((h j : ℝ) + 2) + C := hpoint
      _ ≤ (d + 1 / (j : ℝ)) * (h j : ℝ) +
          s * (h j : ℝ) +
          (2 * C) * Real.logb 2 ((h j : ℝ) + 2) := by
            linarith only [hparameter, hcut, hCpart]
      _ = (d + s + 1 / (j : ℝ)) * (h j : ℝ) +
          (2 * C) * Real.logb 2 ((h j : ℝ) + 2) := by
            ring
  have hsmallIndex :
      (1 / (j : ℝ)) * (h j : ℝ) <
        ε * (h j : ℝ) :=
    mul_lt_mul_of_pos_right hOneOver hHpos
  have hsmallLog :
      (2 * C) * Real.logb 2 ((h j : ℝ) + 2) <
        ε * (h j : ℝ) :=
    (div_lt_iff₀ hHpos).mp (hJlog j hjLog)
  have hthreeMul :
      (3 * ε) * (h j : ℝ) =
        (u - (d + s)) * (h j : ℝ) :=
    congrArg (fun v : ℝ => v * (h j : ℝ)) hthree
  have hεH : 0 ≤ ε * (h j : ℝ) :=
    mul_nonneg hε.le hHpos.le
  linarith only [hbound, hsmallIndex, hsmallLog,
    hthreeMul, hεH]

/-- The sparse-scale dimension estimate follows from the
quantitative copy-prefix coding inequality.
Stull (2022), Theorem 9, upper-bound paragraph. -/
private theorem slopeInsertion_dimension_upper_of_sparse_cost
    (a b d s : ℝ) (hs : 0 < s ∧ s < 1)
    (h : ℕ → ℕ) (y : ℝ) (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hcost :
      ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
        (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (slopeInsertedAbscissa a y s h J₀))
            (dyadicRadius (h j)) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (lineParameters a b) (dyadicRadius (h j)) : ℝ) +
          (slopeCopyCut s h j : ℝ) +
            C * Real.logb 2 ((h j : ℝ) + 2) + C) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b (slopeInsertedAbscissa a y s h J₀))).1 ≤
        ENNReal.ofReal (d + s) := by
  obtain ⟨C, hC, J, hJ⟩ := hcost
  apply sparseScales_dimension_le_of_linear_bound
    (linePoint a b (slopeInsertedAbscissa a y s h J₀))
    h hStage.1 hStage.2.1 (d + s)
  exact slopeInsertion_sparse_linear_bound
    a b d s hs.1 h y J₀ hStage C hC J hJ


/-- A finite binary block has the expected dyadic contribution
after an initial word, independently of canonicality.
Stull (2022), Section 4.2, binary insertion arithmetic. -/
private theorem slopeUpper_binaryPrefix_value
    (w u : ℕ → Bool) (q L : ℕ)
    (hbits : ∀ i : ℕ, i < L → w (q + i) = u i) :
    Kolmogorov.bitsValue (binaryPrefix w (q + L)) =
      Kolmogorov.bitsValue (binaryPrefix w q) +
        ((2 : ℚ) ^ q)⁻¹ *
          Kolmogorov.bitsValue (binaryPrefix u L) := by
  rw [binaryPrefix_eq_cantorPrefix w (q + L),
    binaryPrefix_eq_cantorPrefix w q,
    binaryPrefix_eq_cantorPrefix u L,
    Kolmogorov.bitsValue_cantorPrefix,
    Kolmogorov.bitsValue_cantorPrefix,
    Kolmogorov.bitsValue_cantorPrefix,
    Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hbits i (Finset.mem_range.mp hi)]
  cases hb : u i with
  | false => simp
  | true =>
      simp only [ite_true]
      rw [show q + i + 1 = q + (i + 1) by omega, pow_add]
      field_simp

/-- The rational center obtained from the copied slope has
error less than three precision units even for a noncanonical
binary expansion. The integer part of the slope is fixed.
Stull (2022), Section 4.2, upper coding estimate. -/
private theorem slopeUpper_rational_center_near
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j : ℕ) (hj : J₀ ≤ j) (z : ℚ)
    (hz : dist (z : ℝ) a < dyadicRadius (h j)) :
    dist
      ((Kolmogorov.bitsValue
          (binaryPrefix (slopeInsertedBits a y s h J₀)
            (slopeCopyCut s h j)) +
        (z - (⌊a⌋ : ℚ)) *
          ((2 : ℚ) ^ (slopeCopyCut s h j))⁻¹ : ℚ) : ℝ)
      (slopeInsertedAbscissa a y s h J₀) <
        3 * dyadicRadius (h j) := by
  let stream : ℕ → Bool := slopeInsertedBits a y s h J₀
  let X : ℝ := slopeInsertedAbscissa a y s h J₀
  let H : ℕ := h j
  let q : ℕ := slopeCopyCut s h j
  let L : ℕ := H - q
  let V : ℝ := (Kolmogorov.bitsValue (binaryPrefix stream q) : ℝ)
  let D : ℝ :=
    (Kolmogorov.bitsValue (binaryPrefix (signedBinaryBit a) L) : ℝ)
  let I : ℝ := (⌊a⌋ : ℝ)
  let δq : ℝ := dyadicRadius q
  let δL : ℝ := dyadicRadius L
  let δH : ℝ := dyadicRadius H
  let center : ℝ := V + δq * ((z : ℝ) - I)
  have hqH : q < H := (hsep j hj).2
  have hsum : q + L = H := Nat.add_sub_of_le hqH.le
  have hbits : ∀ k : ℕ, k < L →
      stream (q + k) = signedBinaryBit a k := by
    intro k hk
    exact slopeInsertedBits_window a y s h J₀ hsep
      j H k hj hqH le_rfl hk
  have hprefixRat :=
    slopeUpper_binaryPrefix_value
      stream (signedBinaryBit a) q L hbits
  rw [hsum] at hprefixRat
  have hprefixCast :=
    congrArg (fun v : ℚ => (v : ℝ)) hprefixRat
  have hprefix :
      (Kolmogorov.bitsValue (binaryPrefix stream H) : ℝ) =
        V + δq * D := by
    simpa [V, D, δq, dyadicRadius, inv_pow] using hprefixCast
  have hprefixBound :
      V + δq * D ≤ X ∧
        X ≤ V + δq * D + δH := by
    have hb := slopeRecovery_binary_prefix_bounds stream H
    change
      (Kolmogorov.bitsValue (binaryPrefix stream H) : ℝ) ≤ X ∧
        X ≤ (Kolmogorov.bitsValue (binaryPrefix stream H) : ℝ) +
          δH at hb
    rw [hprefix] at hb
    exact hb
  have hscale : δq * δL = δH := by
    dsimp only [δq, δL, δH, dyadicRadius]
    rw [← pow_add, hsum]
  have hδqpos : 0 < δq := dyadicRadius_pos q
  have hδHpos : 0 < δH := dyadicRadius_pos H
  have hδqle : δq ≤ 1 := by
    have hh := dyadicRadius_antitone (Nat.zero_le q)
    simpa [δq, dyadicRadius] using hh
  have hsl := slopeFractionalApproximation_error a L
  have hfloorVal :
      (slopeFractionalApproximation a
          (binaryPrefix (signedBinaryBit a) L) : ℝ) = I + D := by
    dsimp only [slopeFractionalApproximation, I, D]
    push_cast
    ring
  rw [hfloorVal] at hsl
  have hsl0 : 0 ≤ a - (I + D) := hsl.1
  have hsl1 : a - (I + D) < δL := hsl.2
  have hzAbs : |(z : ℝ) - a| < δH := by
    simpa only [Real.dist_eq] using hz
  have hfrac :
      |D - ((z : ℝ) - I)| ≤
        (a - (I + D)) + |(z : ℝ) - a| := by
    calc
      |D - ((z : ℝ) - I)| =
          |(D - (a - I)) + (a - (z : ℝ))| := by ring
      _ ≤ |D - (a - I)| + |a - (z : ℝ)| := abs_add_le _ _
      _ = (a - (I + D)) + |(z : ℝ) - a| := by
        rw [show D - (a - I) = -(a - (I + D)) by ring,
          abs_neg, abs_of_nonneg hsl0, abs_sub_comm]
  have hslScaled : δq * (a - (I + D)) < δH := by
    have hh := mul_lt_mul_of_pos_left hsl1 hδqpos
    rw [hscale] at hh
    exact hh
  have hzScaled : δq * |(z : ℝ) - a| < δH := by
    have hh := mul_lt_mul_of_pos_left hzAbs hδqpos
    have hle : δq * δH ≤ δH := by
      have hm := mul_le_mul_of_nonneg_right hδqle hδHpos.le
      simpa only [one_mul] using hm
    exact hh.trans_le hle
  have hcenterdiff :
      |(V + δq * D) - center| ≤
        δq * (a - (I + D)) + δq * |(z : ℝ) - a| := by
    have heq :
        (V + δq * D) - center =
          δq * (D - ((z : ℝ) - I)) := by
      dsimp only [center]
      ring
    rw [heq, abs_mul, abs_of_nonneg hδqpos.le]
    calc
      δq * |D - ((z : ℝ) - I)| ≤
          δq * ((a - (I + D)) + |(z : ℝ) - a|) :=
        mul_le_mul_of_nonneg_left hfrac hδqpos.le
      _ = _ := by ring
  have hpoint0 : 0 ≤ X - (V + δq * D) := by
    linarith only [hprefixBound.1]
  have hpoint1 : X - (V + δq * D) ≤ δH := by
    linarith only [hprefixBound.2]
  have hnearCenter : |X - center| < 3 * δH := by
    calc
      |X - center| =
          |(X - (V + δq * D)) +
             ((V + δq * D) - center)| := by ring
      _ ≤ |X - (V + δq * D)| +
            |(V + δq * D) - center| := abs_add_le _ _
      _ < 3 * δH := by
        rw [abs_of_nonneg hpoint0]
        linarith only [hpoint1, hcenterdiff, hslScaled, hzScaled]
  have hcenter :
      ((Kolmogorov.bitsValue (binaryPrefix stream q) +
          (z - (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ q)⁻¹ : ℚ) : ℝ) =
        center := by
    dsimp only [center, V, I, δq]
    push_cast
    simp only [dyadicRadius, inv_pow]
    ring
  change
    dist
      ((Kolmogorov.bitsValue (binaryPrefix stream q) +
          (z - (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ q)⁻¹ : ℚ) : ℝ)
      X < 3 * δH
  rw [hcenter, Real.dist_eq, abs_sub_comm]
  exact hnearCenter

/-- A rational center within three dyadic units of a real
admits one of nine fixed offsets that gives the real's
signed dyadic floor. Stull (2022), upper finite-neighbor
coding argument. -/
private theorem slopeUpper_dyadic_neighbor
    (v : ℚ) (x : ℝ) (r : ℕ)
    (hne : dist (v : ℝ) x < 3 * dyadicRadius r) :
    ∃ e : ℕ, e < 9 ∧
      dist
        (((rationalDyadicFloor v r +
          ((e : ℚ) - 4) * ((2 : ℚ) ^ r)⁻¹) : ℚ) : ℝ) x <
        dyadicRadius r := by
  let P : ℝ := (2 : ℝ) ^ r
  have hP : 0 < P := by dsimp only [P]; positivity
  have hPne : P ≠ 0 := ne_of_gt hP
  have hrad : 3 * dyadicRadius r = 3 / P := by
    dsimp only [P, dyadicRadius]
    rw [inv_pow]
    ring
  have hne' : |(v : ℝ) - x| < 3 / P := by
    simpa only [Real.dist_eq, hrad] using hne
  obtain ⟨hl, hu⟩ := abs_lt.mp hne'
  have hunit : (3 / P) * P = 3 := by field_simp [hPne]
  have hscaledLow : -3 < (v : ℝ) * P - x * P := by
    have hh := mul_lt_mul_of_pos_right hl hP
    nlinarith only [hh, hunit]
  have hscaledHigh : (v : ℝ) * P - x * P < 3 := by
    have hh := mul_lt_mul_of_pos_right hu hP
    nlinarith only [hh, hunit]
  let f : ℤ := ⌊(v : ℝ) * P⌋
  let g : ℤ := ⌊x * P⌋
  have hf0 : (f : ℝ) ≤ (v : ℝ) * P := Int.floor_le _
  have hf1 : (v : ℝ) * P < (f : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hg0 : (g : ℝ) ≤ x * P := Int.floor_le _
  have hg1 : x * P < (g : ℝ) + 1 := Int.lt_floor_add_one _
  have hdHighR : (g : ℝ) - (f : ℝ) < 4 := by
    linarith only [hscaledLow, hg0, hf1]
  have hdLowR : (f : ℝ) - (g : ℝ) < 4 := by
    linarith only [hscaledHigh, hf0, hg1]
  have hdHigh : g - f < (4 : ℤ) := by
    exact_mod_cast hdHighR
  have hdLow : -(4 : ℤ) < g - f := by
    have hh : f - g < (4 : ℤ) := by exact_mod_cast hdLowR
    omega
  let e : ℕ := (g - f + 4).toNat
  have hnonneg : 0 ≤ g - f + 4 := by omega
  have heCast : (e : ℤ) = g - f + 4 :=
    Int.toNat_of_nonneg hnonneg
  have he : e < 9 := by omega
  have hfloor : ⌊v * (2 : ℚ) ^ r⌋ = f := by
    dsimp only [f, P]
    norm_cast
  have hnum : g = f + (e : ℤ) - 4 := by omega
  have hnumRat : (g : ℚ) = (f : ℚ) + (e : ℚ) - 4 := by
    exact_mod_cast hnum
  have hunitQ : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hEq :
      rationalDyadicFloor v r +
        ((e : ℚ) - 4) * ((2 : ℚ) ^ r)⁻¹ =
          realDyadicFloor x r := by
    unfold rationalDyadicFloor realDyadicFloor
    rw [hfloor]
    have hx : ⌊x * (2 : ℝ) ^ r⌋ = g := by
      dsimp only [g, P]
    rw [hx, hnumRat]
    field_simp [hunitQ]
    ring
  refine ⟨e, he, ?_⟩
  rw [hEq]
  have herr := realDyadicFloor_error x r
  simpa only [Real.dist_eq, abs_sub_comm, abs_of_nonneg herr.1] using herr.2

/-- The finite rational reconstruction of an inserted
abscissa from its literal prefix and one rational
parameter condition uses a fixed signed slope integer part.
Stull (2022), Theorem 9, coded upper estimate. -/
private noncomputable def slopeUpperReconstructionCode
    (a : ℝ)
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  let p := rationalEuclideanVectorDecode 2 z.1.1.1
  let w := z.1.1.2
  let r := z.1.2
  let v : ℚ :=
    Kolmogorov.bitsValue w +
      (p 0 - (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ w.length)⁻¹
  rationalEuclideanVectorCode 1
    (fun _ : Fin 1 =>
      rationalDyadicFloor v r +
        ((z.2 : ℚ) - 4) * ((2 : ℚ) ^ r)⁻¹)

/-- The fixed rational reconstruction is computable uniformly
over the condition, literal prefix, output precision and one of
nine offsets. Stull (2022), Theorem 9, coding argument. -/
private theorem slopeUpperReconstructionCode_computable (a : ℝ) :
    Computable (slopeUpperReconstructionCode a) := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have hleft : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hright : Computable (@Prod.snd ((BitString × BitString) × ℕ) ℕ) :=
    Computable.snd
  have hleftPart : Computable (fun z : T => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp hleft
    exact h
  have hcond : Computable (fun z : T => z.1.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hleftPart
    exact h
  have hw : Computable (fun z : T => z.1.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd BitString BitString)).comp hleftPart
    exact h
  have hr : Computable (fun z : T => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp hleft
    exact h
  have hp : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1.1) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp hcond
    exact h
  have ha : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1.1 0) := by
    have h := Computable.fin_app.comp hp (Computable.const (0 : Fin 2))
    exact h
  have hv : Computable (fun z : T =>
      Kolmogorov.bitsValue z.1.1.2) := by
    have h := Kolmogorov.computable_bitsValue.comp hw
    exact h
  have hfloorPart : Computable (fun _ : T => (⌊a⌋ : ℚ)) :=
    Computable.const _
  have hsub : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1.1 0 -
        (⌊a⌋ : ℚ)) := by
    have h := computable₂_ratSub.comp ha hfloorPart
    exact h
  have hlength : Computable (fun z : T => z.1.1.2.length) := by
    have h := Computable.list_length.comp hw
    exact h
  have hunit : Computable (fun z : T =>
      ((2 : ℚ) ^ z.1.1.2.length)⁻¹) := by
    have h := computable_rational_dyadic_unit.comp hlength
    exact h
  have hproduct : Computable (fun z : T =>
      (rationalEuclideanVectorDecode 2 z.1.1.1 0 -
        (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ z.1.1.2.length)⁻¹) := by
    have h := computable₂_ratMul.comp hsub hunit
    exact h
  have hcenter : Computable (fun z : T =>
      Kolmogorov.bitsValue z.1.1.2 +
        (rationalEuclideanVectorDecode 2 z.1.1.1 0 -
          (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ z.1.1.2.length)⁻¹) := by
    have h := computable₂_ratAdd.comp hv hproduct
    exact h
  have hdyadic : Computable (fun z : T =>
      rationalDyadicFloor
        (Kolmogorov.bitsValue z.1.1.2 +
          (rationalEuclideanVectorDecode 2 z.1.1.1 0 -
            (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ z.1.1.2.length)⁻¹)
        z.1.2) := by
    have h := rationalDyadicFloor_computable.comp (hcenter.pair hr)
    exact h
  have heRat : Computable (fun z : T => (z.2 : ℚ)) := by
    have h := computable_nat_to_rat.comp hright
    exact h
  have heShift : Computable (fun z : T => (z.2 : ℚ) - 4) := by
    have h := computable₂_ratSub.comp heRat (Computable.const 4)
    exact h
  have hunitR : Computable (fun z : T => ((2 : ℚ) ^ z.1.2)⁻¹) := by
    have h := computable_rational_dyadic_unit.comp hr
    exact h
  have hoffset : Computable (fun z : T =>
      ((z.2 : ℚ) - 4) * ((2 : ℚ) ^ z.1.2)⁻¹) := by
    have h := computable₂_ratMul.comp heShift hunitR
    exact h
  have hvalue : Computable (fun z : T =>
      rationalDyadicFloor
        (Kolmogorov.bitsValue z.1.1.2 +
          (rationalEuclideanVectorDecode 2 z.1.1.1 0 -
            (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ z.1.1.2.length)⁻¹)
        z.1.2 +
      ((z.2 : ℚ) - 4) * ((2 : ℚ) ^ z.1.2)⁻¹) := by
    have h := computable₂_ratAdd.comp hdyadic hoffset
    exact h
  have hvector : Computable (fun z : T =>
      fun _ : Fin 1 =>
        rationalDyadicFloor
          (Kolmogorov.bitsValue z.1.1.2 +
            (rationalEuclideanVectorDecode 2 z.1.1.1 0 -
              (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ z.1.1.2.length)⁻¹)
          z.1.2 +
        ((z.2 : ℚ) - 4) * ((2 : ℚ) ^ z.1.2)⁻¹) := by
    apply computable_rational_coordinates
    intro i
    exact hvalue
  have h := (rationalEuclideanVectorCode_computable 1).comp hvector
  exact h.of_eq (fun _ => rfl)

/-- The canonical code of any rational presentation index
decodes to exactly its original Euclidean rational center.
Lutz–Lutz (2018), Section 4. -/
private theorem slopeUpper_rational_center
    (d i : ℕ) :
    rationalEuclideanPoint
      (rationalEuclideanVectorDecode d
        (natBits (euclideanCanonicalIndex d i))) =
      (euclideanPresentation d).ι i := by
  calc
    _ = (euclideanPresentation d).ι (euclideanCanonicalIndex d i) := by
      rw [euclideanPresentation_center_rationalVector]
      have hm : decodeBits (natBits (euclideanCanonicalIndex d i)) =
          euclideanCanonicalIndex d i := decodeBits_natBits _
      simp only [rationalEuclideanVectorDecode, hm]
      rfl
    _ = _ := euclideanCanonicalIndex_center d i

/-- A rational one-coordinate center has the ordinary
real distance to its target. Lutz–Lutz (2018), Section 4. -/
private theorem slopeUpper_one_dist (t : ℚ) (x : ℝ) :
    dist (rationalEuclideanPoint (fun _ : Fin 1 => t))
      (euclideanOne x) = dist (t : ℝ) x := by
  have heq :
      rationalEuclideanPoint (fun _ : Fin 1 => t) =
        euclideanOne (t : ℝ) := by
    apply PiLp.ext
    intro j
    simp [rationalEuclideanPoint_apply, euclideanOne]
  rw [heq, EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- The conditional information in the inserted abscissa given
the line parameters is at most the number of literal prefix
bits before the slope-copy block, up to a uniform logarithmic
overhead. Stull (2022), Theorem 9, upper bound. -/
theorem slopeInsertion_abscissa_conditional_upper
    (a b y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, J₀ ≤ j →
      (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) ∅
          (euclideanOne (slopeInsertedAbscissa a y s h J₀))
          (lineParameters a b) (h j) (h j) : ℝ) ≤
        (slopeCopyCut s h j : ℝ) +
          C * Real.logb 2 ((h j : ℝ) + 2) + C := by
  obtain ⟨c, hc, hCode⟩ :=
    conditionalPrecisionComplexityNat_le_of_reconstruction
      ∅ 2 1 (by decide) (by decide)
      (slopeUpperReconstructionCode a)
      (slopeUpperReconstructionCode_computable a) 9
  let C : ℝ := 2 * c
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro j hj
  let H : ℕ := h j
  let q : ℕ := slopeCopyCut s h j
  let stream : ℕ → Bool := slopeInsertedBits a y s h J₀
  let X : ℝ := slopeInsertedAbscissa a y s h J₀
  let w : BitString := binaryPrefix stream q
  have hqH : q < H := (hsep j hj).2
  have hw : w.length = q := binaryPrefix_length stream q
  have hReconstruct :
      ∀ i : ℕ,
        dist ((euclideanPresentation 2).ι i)
          (lineParameters a b) < dyadicRadius H →
        ∃ e < 9, ∃ u : Fin 1 → ℚ,
          slopeUpperReconstructionCode a
            (((natBits (euclideanCanonicalIndex 2 i), w), H), e) =
              rationalEuclideanVectorCode 1 u ∧
          dist (rationalEuclideanPoint u) (euclideanOne X) <
            dyadicRadius H := by
    intro i hi
    let p : Fin 2 → ℚ :=
      rationalEuclideanVectorDecode 2
        (natBits (euclideanCanonicalIndex 2 i))
    have hp :
        dist (rationalEuclideanPoint p) (lineParameters a b) <
          dyadicRadius H := by
      change
        dist
          (rationalEuclideanPoint
            (rationalEuclideanVectorDecode 2
              (natBits (euclideanCanonicalIndex 2 i))))
          (lineParameters a b) < dyadicRadius H
      rw [slopeUpper_rational_center 2 i]
      exact hi
    have ha :
        dist (p 0 : ℝ) a < dyadicRadius H := by
      have hh :=
        euclidean_coordinate_dist_le
          (rationalEuclideanPoint p) (lineParameters a b)
          (0 : Fin 2)
      simpa only [rationalEuclideanPoint_apply, lineParameters_zero]
        using hh.trans_lt hp
    let v : ℚ :=
      Kolmogorov.bitsValue w +
        (p 0 - (⌊a⌋ : ℚ)) * ((2 : ℚ) ^ q)⁻¹
    have hv :
        dist (v : ℝ) X < 3 * dyadicRadius H := by
      have hh :=
        slopeUpper_rational_center_near a y s h J₀ hsep j hj (p 0) ha
      simpa only [v, w, q, X, H, stream] using hh
    obtain ⟨e, he, heNear⟩ :=
      slopeUpper_dyadic_neighbor v X H hv
    let u : Fin 1 → ℚ := fun _ =>
      rationalDyadicFloor v H +
        ((e : ℚ) - 4) * ((2 : ℚ) ^ H)⁻¹
    refine ⟨e, he, u, ?_, ?_⟩
    · dsimp only [slopeUpperReconstructionCode]
      rw [hw]
    · change dist
        (rationalEuclideanPoint
          (fun _ : Fin 1 =>
            rationalDyadicFloor v H +
              ((e : ℚ) - 4) * ((2 : ℚ) ^ H)⁻¹))
        (euclideanOne X) < dyadicRadius H
      rw [slopeUpper_one_dist]
      exact heNear
  have hCost :=
    hCode (euclideanOne X) (lineParameters a b)
      w H H H hReconstruct
  have hcost :
      (conditionalPrecisionComplexityNat 1 2
          (by decide) (by decide) ∅ (euclideanOne X)
          (lineParameters a b) H H : ℝ) ≤
        (q : ℝ) +
          c * Real.logb 2 ((q : ℝ) + 2) +
          c * Real.logb 2 ((H : ℝ) + 2) + c := by
    simpa only [hw] using hCost
  have hlog :
      Real.logb 2 ((q : ℝ) + 2) ≤
        Real.logb 2 ((H : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hh : (q : ℝ) ≤ (H : ℝ) :=
      Nat.cast_le.mpr hqH.le
    linarith only [hh]
  have hmul :=
    mul_le_mul_of_nonneg_left hlog hc
  dsimp only [C]
  change
    (conditionalPrecisionComplexityNat 1 2
      (by decide) (by decide) ∅
      (euclideanOne X) (lineParameters a b) H H : ℝ) ≤
      (q : ℝ) + (2 * c) * Real.logb 2 ((H : ℝ) + 2) +
        2 * c
  linarith only [hcost, hmul, hc]

/-- The sparse-scale complexity of the constructed line point
is bounded by the parameter complexity plus the copied-prefix
budget and uniform logarithmic coding overhead.
Stull (2022), Theorem 9, upper coding estimate. -/
theorem slopeInsertion_linePoint_upper_sparse_scales
    (a b s : ℝ) (h : ℕ → ℕ) (y : ℝ) (J₀ : ℕ)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, J₀ ≤ j →
      (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (slopeInsertedAbscissa a y s h J₀))
          (dyadicRadius (h j)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius (h j)) : ℝ) +
        (slopeCopyCut s h j : ℝ) +
          C * Real.logb 2 ((h j : ℝ) + 2) + C := by
  obtain ⟨c₁, hc₁, hconditional⟩ :=
    slopeInsertion_abscissa_conditional_upper a b y s h J₀ hCopy
  obtain ⟨c₂, hc₂, hpoint⟩ :=
    linePoint_precision_upper_conditional ∅ a b
      (slopeInsertedAbscissa a y s h J₀)
  let C : ℝ := c₁ + c₂
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro j hj
  have h₁ := hconditional j hj
  have h₂ := hpoint (h j)
  dsimp only [C]
  linarith only [h₁, h₂]

/-- At sparse first-hitting scales, the inserted point has
lower effective dimension at most the sum of the parameter
dimension and the chosen rate. Stull (2022), Theorem 9. -/
theorem slopeInsertion_linePoint_dimension_upper
    (a b d s : ℝ) (hs : 0 < s ∧ s < 1)
    (h : ℕ → ℕ) (y : ℝ) (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b (slopeInsertedAbscissa a y s h J₀))).1 ≤
        ENNReal.ofReal (d + s) := by
  obtain ⟨C, hC, hupper⟩ :=
    slopeInsertion_linePoint_upper_sparse_scales a b s h y J₀ hCopy
  apply slopeInsertion_dimension_upper_of_sparse_cost
    a b d s hs h y J₀ hStage
  exact ⟨C, hC, J₀, hupper⟩

end Kolmogorov.PointToSet
