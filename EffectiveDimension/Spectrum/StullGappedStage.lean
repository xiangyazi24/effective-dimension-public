/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullGappedStream
import EffectiveDimension.Spectrum.StullGappedOrdinate
import EffectiveDimension.Spectrum.StullGappedCrossing

/-!
# Lemma 15 for the all-zero word, and the failure of the rate bound

Stull, arXiv:2102.00134v3, Section 5.2, Lemma 15, Proposition 18 and
Lemma 19. On a tower-gapped line the all-zero word at every stage is a
legitimate choice in the construction: at every late stage it has a
crossing precision within the printed tolerance `r/j` of `(1+s) r`, uniformly
over the tail of the abscissa. At the same stage the point costs less than
`h_j - 20` at precision `h_j + 1`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability

private theorem gapRadius_split (n k : ℕ) : dyadicRadius (n + k) = dyadicRadius n / 2 ^ k := by
  unfold dyadicRadius
  simp only [pow_add, div_eq_mul_inv, inv_pow]

private theorem cell_close (w v : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (hv : HasCanonicalBinaryExpansion v) (n : ℕ)
    (hpre : binaryPrefix w n = binaryPrefix v n) :
    |binaryReal w - binaryReal v| < dyadicRadius n := by
  have h1 := binaryReal_realDyadicFloor w hw n
  have h2 := binaryReal_realDyadicFloor v hv n
  have h3 : realDyadicFloor (binaryReal w) n = realDyadicFloor (binaryReal v) n := by
    rw [h1, h2, hpre]
  have e1 := realDyadicFloor_error (binaryReal w) n
  have e2 := realDyadicFloor_error (binaryReal v) n
  rw [h3] at e1
  rw [abs_lt]
  constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2]

private theorem abscissa_cell (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8) (w : ℕ → Bool)
    (hw : HasCanonicalBinaryExpansion w) (S H : ℕ) (hSH : S ≤ H) :
    |reciprocalContinuationAbscissa β (binaryPrefix w S) H (H - S) - binaryReal w| <
      dyadicRadius S := by
  unfold reciprocalContinuationAbscissa
  have h1 := binaryReal_realDyadicFloor w hw S
  have e := realDyadicFloor_error (binaryReal w) S
  rw [h1] at e
  have hfl0 : (0 : ℝ) ≤ (Nat.floor ((2 : ℝ) ^ (H - S) * β) : ℝ) := Nat.cast_nonneg _
  have hfl1 : (Nat.floor ((2 : ℝ) ^ (H - S) * β) : ℝ) ≤ (2 : ℝ) ^ (H - S) * β :=
    Nat.floor_le (mul_nonneg (by positivity) hβ.1.le)
  have hD : dyadicRadius H = dyadicRadius S / 2 ^ (H - S) := by
    rw [← gapRadius_split]
    congr 1
    omega
  have hD0 := dyadicRadius_pos S
  have hD1 : 0 ≤ dyadicRadius H := (dyadicRadius_pos H).le
  have hp : (0 : ℝ) < 2 ^ (H - S) := by positivity
  have key : (Nat.floor ((2 : ℝ) ^ (H - S) * β) : ℝ) * dyadicRadius H ≤ β * dyadicRadius S := by
    rw [hD]
    calc (Nat.floor ((2 : ℝ) ^ (H - S) * β) : ℝ) * (dyadicRadius S / 2 ^ (H - S))
        ≤ ((2 : ℝ) ^ (H - S) * β) * (dyadicRadius S / 2 ^ (H - S)) :=
          mul_le_mul_of_nonneg_right hfl1 (by positivity)
      _ = β * dyadicRadius S := by field_simp
  have hnn : 0 ≤ (Nat.floor ((2 : ℝ) ^ (H - S) * β) : ℝ) * dyadicRadius H :=
    mul_nonneg hfl0 hD1
  have hb : β * dyadicRadius S ≤ dyadicRadius S / 8 := by nlinarith only [hβ.2, hD0]
  rw [abs_lt]
  constructor <;> linarith only [e.1, e.2, key, hnn, hb, hD0]

private theorem gapLog_poly_small (C : ℝ) : ∃ R : ℕ, ∀ H : ℕ, R ≤ H →
    (C * (Real.logb 2 ((H : ℝ) + 2) + 1) + 4) * (Real.logb 2 ((H : ℝ) + 2) + 1) ≤ (H : ℝ) / 4096 := by
  obtain ⟨R₀, hR₀⟩ := eventually_logarithmic_precision_bound 1 (1 / (100000 * (|C| + 1)))
    (by positivity)
  refine ⟨(R₀ + 1) ^ 2, ?_⟩
  intro H hH
  have hr : R₀ + 1 ≤ Nat.sqrt H := Nat.le_sqrt'.mpr hH
  have hrH : Nat.sqrt H * Nat.sqrt H ≤ H := Nat.sqrt_le H
  have hHr : H < (Nat.sqrt H + 1) * (Nat.sqrt H + 1) := Nat.lt_succ_sqrt H
  set r := Nat.sqrt H with hrdef
  have hb := hR₀ r (by omega)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrrH : (r : ℝ) * r ≤ H := by exact_mod_cast hrH
  have hHr' : (H : ℝ) + 2 ≤ ((r : ℝ) + 2) ^ 2 := by
    have : (H : ℝ) < ((r : ℝ) + 1) * ((r : ℝ) + 1) := by exact_mod_cast hHr
    nlinarith only [this, hrR]
  have hL : Real.logb 2 ((H : ℝ) + 2) ≤ 2 * Real.logb 2 ((r : ℝ) + 2) := by
    calc Real.logb 2 ((H : ℝ) + 2) ≤ Real.logb 2 (((r : ℝ) + 2) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hHr'
      _ = 2 * Real.logb 2 ((r : ℝ) + 2) := by rw [Real.logb_pow]; norm_num
  set ε : ℝ := 1 / (100000 * (|C| + 1)) with hε
  have hC1 : 0 < |C| + 1 := by positivity
  have hε0 : 0 < ε := by positivity
  have hεC : ε * (|C| + 1) = 1 / 100000 := by rw [hε]; field_simp
  set u := Real.logb 2 ((H : ℝ) + 2) + 1 with hu
  have hu1 : 1 ≤ u := by
    have := stullRandomBlock_log_nonneg H
    linarith only [this]
  have hu2 : u ≤ 2 * (ε * r) := by
    simp only [one_mul] at hb
    linarith only [hL, hb]
  have hu3 : u * u ≤ 4 * ε ^ 2 * H := by
    have h0 : 0 ≤ u := by linarith only [hu1]
    have h1 : u * u ≤ (2 * (ε * r)) * (2 * (ε * r)) := mul_le_mul hu2 hu2 h0 (by positivity)
    have h2 : ε ^ 2 * ((r : ℝ) * r) ≤ ε ^ 2 * H := mul_le_mul_of_nonneg_left hrrH (sq_nonneg ε)
    have h3 : (2 * (ε * r)) * (2 * (ε * r)) = 4 * (ε ^ 2 * ((r : ℝ) * r)) := by ring
    linarith only [h1, h2, h3]
  have hrle : (r : ℝ) ≤ H := by nlinarith only [hrrH, hrR]
  have hu4 : u ≤ 2 * ε * H := by
    have h1 : ε * (r : ℝ) ≤ ε * H := mul_le_mul_of_nonneg_left hrle hε0.le
    linarith only [hu2, h1]
  have hHnn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hCabs : C ≤ |C| := le_abs_self C
  have hexp : (C * u + 4) * u ≤ |C| * (u * u) + 4 * u := by
    have h1 : C * (u * u) ≤ |C| * (u * u) := mul_le_mul_of_nonneg_right hCabs (mul_self_nonneg u)
    have h2 : (C * u + 4) * u = C * (u * u) + 4 * u := by ring
    linarith only [h1, h2]
  have hsmall : |C| * (u * u) ≤ |C| * (4 * ε ^ 2 * H) :=
    mul_le_mul_of_nonneg_left hu3 (abs_nonneg C)
  have hεle : ε ≤ 1 / 100000 := by
    rw [hε]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [abs_nonneg C]
  have hCε : |C| * ε ≤ 1 / 100000 := by
    nlinarith only [hεC, hε0, abs_nonneg C]
  have hfin : |C| * (4 * ε ^ 2 * H) + 4 * (2 * ε * H) ≤ H / 4096 := by
    have h1 : |C| * (4 * ε ^ 2 * H) = 4 * (|C| * ε) * ε * H := by ring
    have h2 : 4 * (|C| * ε) * ε ≤ 4 * (1 / 100000) * (1 / 100000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hCε (by norm_num)) hεle hε0.le (by norm_num)
    have h3 : 4 * (|C| * ε) * ε * H ≤ 4 * (1 / 100000) * (1 / 100000) * H :=
      mul_le_mul_of_nonneg_right h2 hHnn
    have h4 : ε * H ≤ 1 / 100000 * H := mul_le_mul_of_nonneg_right hεle hHnn
    linarith only [h1, h3, h4]
  linarith only [hexp, hsmall, hu4, hfin]

private theorem gapped_index_le_log (h : ℕ → ℕ) (hpow : ∀ j, 2 ^ (j + 1) ≤ h j) (j : ℕ) :
    ((j : ℝ) + 1) ≤ Real.logb 2 ((h j : ℝ) + 2) := by
  have h1 : ((2 : ℝ) ^ (j + 1)) ≤ (h j : ℝ) + 2 := by
    have : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (h j : ℝ) := by exact_mod_cast hpow j
    push_cast at this
    linarith only [this]
  calc ((j : ℝ) + 1) = Real.logb 2 ((2 : ℝ) ^ (j + 1)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
    _ ≤ Real.logb 2 ((h j : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h1


private theorem gapLog_le' {r H : ℕ} (hr : r ≤ H) :
    Real.logb 2 ((r : ℝ) + 2) ≤ Real.logb 2 ((H : ℝ) + 2) :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 2)

/-- Stull (2022), Lemma 15, Proposition 18 and Lemma 19: on a tower-gapped line
the all-zero word at every stage is an admissible choice. At every late stage
`j` the point has a crossing precision `r₀` in `(floor(h_j/1024), h_j]` whose
cost is within the printed tolerance `r₀/j` of `(1+s) r₀` for every abscissa in
the `h_j`-cell, with `s = 1/1024`; yet its cost at precision `h_j + 1` is below
`h_j - 20`. -/
theorem stull2102_gapped_zero_stages (c : ℕ) (hc : c ≤ 1) :
    ∃ (a b d : ℝ) (h : ℕ → ℕ) (y : RealPoint) (J : ℕ),
      ((c : ℝ) < a ∧ a < c + 1) ∧ (0 ≤ b ∧ b < 1) ∧ 1 < d ∧
      (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 =
        ENNReal.ofReal d ∧
      IsStullPrintedSchedule a b d h ∧
      StullRandomBlockFiller (lineParameterOracle ∅ a b) y ∧
      HasCanonicalBinaryExpansion (gapZeroBits (1 / 1024) h (signedBinaryBit (y 0))) ∧
      (∀ j ≥ J, 0 < h j / 1024 ∧ h j / 1024 < h j ∧ h j < h (j + 1) / 1024) ∧
      (∀ j ≥ J, ∃ r₀ : ℕ, h j / 1024 < r₀ ∧ r₀ ≤ h j ∧
        ∀ x : ℝ, 0 ≤ x → x < 1 →
          binaryPrefix (signedBinaryBit x) (h j) =
            binaryPrefix (gapZeroBits (1 / 1024) h (signedBinaryBit (y 0))) (h j) →
          |(precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x)
            (dyadicRadius r₀) : ℝ) - (1 + 1 / 1024) * r₀| < r₀ / j) ∧
      (∀ j ≥ J, (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b (binaryReal (gapZeroBits (1 / 1024) h (signedBinaryBit (y 0)))))
        (dyadicRadius (h j + 1)) : ℝ) + 20 ≤ h j) := by
  obtain ⟨a, b, d, C, hC, ha, hb, hd1, hd2, hDim, hgap, hlow⟩ :=
    stull2102_exists_gapped_parameters_shift c
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨h, hh⟩ := exists_stull2102_printed_schedule a b d hd1 hDim
  obtain ⟨J₀, hJ₀⟩ := stull2102_printed_schedule_sparse a b d C hd2 hlow h hh
  obtain ⟨K, hKJ, hK1, hgeo⟩ :=
    stull2102_gapped_geometry h hh.pow_le J₀ (fun m hm => (hJ₀ m hm).1)
  have hs : (0 : ℝ) < 1 / 1024 ∧ (1 / 1024 : ℝ) < 1 := by norm_num
  have hhpos : ∀ j, 0 < h j := fun j =>
    lt_of_lt_of_le (by positivity) (hh.pow_le j)
  have hmono : StrictMono h := strictMono_nat_of_lt_succ (fun j => by
    have := (hh.2 j).1.1
    have := hhpos j
    omega)
  let H : ℕ → ℕ := fun j => h (K + j)
  have hHmono : StrictMono H := fun i j hij => hmono (by omega)
  have hHpos : ∀ j, 0 < H j := fun j => hhpos _
  obtain ⟨rate, hRate, hAnti, hAbove, hLimit, hFixed⟩ :=
    stull2102_fixed_cut_rate_encoding (1 / 1024) hs H hHpos hHmono
  have hcut : ∀ j, highDimensionIndexedCut rate H j = h (K + j) / 1024 := by
    intro j
    rw [hFixed j]
    exact gapped_floor_cut _
  have hsep : ∀ j, 0 < highDimensionIndexedCut rate H j ∧
      highDimensionIndexedCut rate H j < H j ∧ H j < highDimensionIndexedCut rate H (j + 1) := by
    intro j
    obtain ⟨g1, g2, g3, _⟩ := hgeo (K + j) (by omega)
    rw [hcut j, hcut (j + 1)]
    exact ⟨g1, g2, g3⟩
  have hgrowth : ∀ j, 2 ^ H j ≤ H (j + 1) := fun j => (hJ₀ (K + j) (by omega)).1
  have hsq : ∀ j, H j ≤ (highDimensionIndexedCut rate H j) ^ 2 := by
    intro j
    rw [hcut j]
    exact (hgeo (K + j) (by omega)).2.2.2
  -- the reciprocal normalization
  have ha0 : 0 < a := lt_of_le_of_lt hc0 ha.1
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / a)
  have h2m : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hpow0 : (0 : ℝ) < 2 ^ m := by positivity
  have h8 : 8 < (2 : ℝ) ^ m * a := by
    have h1 := (div_lt_iff₀ ha0).mp hm
    nlinarith only [h1, h2m, ha0]
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = ((2 : ℝ) ^ m)⁻¹ := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = lam / a := ⟨_, rfl⟩
  have hβeq : β = 1 / ((2 : ℝ) ^ m * a) := by
    rw [hβdef, hlam_def]
    field_simp
  have hβ : 0 < β ∧ β < 1 / 8 := by
    rw [hβeq]
    exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) h8⟩
  have hlam : a * β = lam := by
    rw [hβdef]
    have : a ≠ 0 := ha0.ne'
    field_simp
  have hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹ :=
    ⟨1, m, by rw [hlam_def]; simp⟩
  -- the random source and the zero-continuation stream
  obtain ⟨y0, hy0F⟩ := exists_stullRandomBlockFiller (lineParameterOracle ∅ a b)
  have hy0 : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y0 := by
    obtain ⟨h0, h1, D, hD, hr⟩ := id hy0F
    refine ⟨h0, h1, D, hD, fun r => ?_⟩
    have hL := stullRandomBlock_log_nonneg r
    have := hr r
    nlinarith only [mul_nonneg hD hL, this]
  obtain ⟨z, hzRand, hz1, hz2⟩ := stull2102_relative_random_replace_prefix
    (lineParameterOracle ∅ a b) y0 hy0 (H 0)
    (gapZeroBits (1 / 1024) h (signedBinaryBit (y0 0)))
  have hw : IsIndexedReciprocalBlockStream β rate H (fun _ => 0) (signedBinaryBit (z 0))
      (gapZeroBits (1 / 1024) h (signedBinaryBit (y0 0))) :=
    gapZeroBits_stream β (1 / 1024) hs.1 h hmono K hK1 rate hFixed
      (fun j => by
        rw [gapped_floor_cut]
        exact (hgeo (K + j) (by omega)).2.2.1)
      (signedBinaryBit (y0 0))
      (signedBinaryBit (z 0)) (fun i hi => hz1 i hi) (fun i hi => hz2 i hi)
  have hcan : HasCanonicalBinaryExpansion (gapZeroBits (1 / 1024) h (signedBinaryBit (y0 0))) :=
    indexedReciprocalBlockStream_canonical β rate H (fun _ => 0) (signedBinaryBit (z 0)) _ hβ
      hHmono (fun j _ => ⟨(hsep j).1, (hsep j).2.1⟩) hw
  set w₀ := gapZeroBits (1 / 1024) h (signedBinaryBit (y0 0)) with hw₀
  have hx₀ : 0 ≤ binaryReal w₀ ∧ binaryReal w₀ < 1 := by
    refine ⟨(indexedReciprocal_fresh_abscissa_bounds w₀).1, ?_⟩
    simpa [binaryPrefix, Kolmogorov.bitsValue, Kolmogorov.bitsNum]
      using binaryReal_prefix_strict_upper w₀ hcan 0
  have hBits : signedBinaryBit (binaryReal w₀) = w₀ :=
    funext (signedBinaryBit_binaryReal w₀ hcan)
  obtain ⟨Cf, hCf, hfull⟩ := stull2102_fixed_cut_full_copy_lower a b β lam d (1 / 1024) hd1 hs
    hDim.ge hβ hlam hDyadic z hzRand rate
  obtain ⟨F, hF, hcross⟩ := stull2102_gapped_stage_crossing a b (1 / 1024)
    (by rw [abs_of_pos ha0]; linarith only [ha.2, hc']) ⟨by norm_num, by norm_num⟩
  obtain ⟨Nc, hcheap⟩ := stull2102_gapped_cheap_pair a b c hc ⟨by linarith only [ha.1], by linarith only [ha.2]⟩ hb
  obtain ⟨R, hR⟩ := gapLog_poly_small (Cf + F)
  have hcheapAll : ∀ j, K + 1 + Nc + R + 2200 ≤ j →
      (precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b (binaryReal w₀))
        (dyadicRadius (h j + 1)) : ℝ) + 20 ≤ h j := by
    intro j hj
    have hjh : j + 1 ≤ h j := (Nat.lt_two_pow_self (n := j + 1)).le.trans (hh.pow_le _)
    obtain ⟨k, hk1, hk₁, hk₂⟩ := (hJ₀ j (by omega)).2
    refine hcheap (gapTower k) (h j) (h j / 1024) (by omega) (Nat.mul_div_le _ _) hk₁
      (by omega) (fun n h1 h2 => (hgap k n h1 h2).1) (fun n h1 h2 => (hgap k n h1 h2).2)
      (binaryReal w₀) hx₀ ?_
    intro n hn₁ hn₂
    rw [hBits]
    have hprev : h (j - 1) < h j / 1024 := by
      have := (hgeo (j - 1) (by omega)).2.2.1
      have e : j - 1 + 1 = j := by omega
      rwa [e] at this
    exact gapZeroBits_copy (1 / 1024) h _ j n (by omega) (by omega) (by rw [gapped_floor_cut]; exact hn₁) hn₂
  refine ⟨a, b, d, h, y0, K + 1 + Nc + R + 2200, ha, hb, hd1, hDim, hh, hy0F, hcan, ?_, ?_,
    fun j hj => hcheapAll j hj⟩
  · intro j hj
    obtain ⟨g1, g2, g3, _⟩ := hgeo j (by omega)
    exact ⟨g1, g2, g3⟩
  · intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = K + j' := ⟨j - K, by omega⟩
    have hj' : 0 < j' := by omega
    have hjh : K + j' + 1 ≤ h (K + j') :=
      (Nat.lt_two_pow_self (n := K + j' + 1)).le.trans (hh.pow_le _)
    have hcheapj := hcheapAll (K + j') hj
    have hsepj := hsep j'
    have hS : highDimensionIndexedCut rate H j' = h (K + j') / 1024 := hcut j'
    have hfullj := hfull H (fun _ => 0) w₀ hsep hgrowth hsq hw j'
      (highDimensionIndexedCut rate H j') hj' (hFixed j') le_rfl hsepj.2.1.le
    set Sj := highDimensionIndexedCut rate H j' with hSj
    have hSge : 2 ≤ Sj := by omega
    have hSH : Sj + 22 ≤ H j' := by
      change Sj + 22 ≤ h (K + j')
      omega
    have hΛ : 0 ≤ Cf * (Real.logb 2 ((Sj : ℝ) + 2) + 1) :=
      mul_nonneg hCf (by linarith only [stullRandomBlock_log_nonneg Sj])
    have hcell := abscissa_cell β hβ w₀ hcan Sj (H j') hsepj.2.1.le
    obtain ⟨r₀, hr₁, hr₂, hr₃⟩ := hcross Sj (H j') (Cf * (Real.logb 2 ((Sj : ℝ) + 2) + 1))
      (binaryReal w₀) _ hΛ hSge hSH hcell hfullj hcheapj
    refine ⟨r₀, by omega, by change r₀ + 3 ≤ h (K + j') at hr₂; omega, ?_⟩
    intro x hx0 hx1 hpre
    have hcellx : |x - binaryReal w₀| < dyadicRadius (H j') := by
      have := cell_close (signedBinaryBit x) w₀ (signedBinaryBit_canonical x) hcan (h (K + j'))
        hpre
      rwa [binaryReal_signedBinaryBit x hx0 hx1] at this
    have hbound := hr₃ x hcellx
    have hidx : ((K + j' : ℕ) : ℝ) + 1 ≤ Real.logb 2 (((H j' : ℕ) : ℝ) + 2) :=
      gapped_index_le_log h hh.pow_le (K + j')
    have hLS : Real.logb 2 ((Sj : ℝ) + 2) ≤ Real.logb 2 (((H j' : ℕ) : ℝ) + 2) :=
      gapLog_le' hsepj.2.1.le
    have hL0 := stullRandomBlock_log_nonneg (H j')
    have hpoly := hR (H j') (by
      change R ≤ h (K + j')
      omega)
    have hbig : ((H j' : ℕ) : ℝ) / 4096 < r₀ := by
      have h1 : H j' < 1024 * (H j' / 1024 + 1) := Nat.lt_mul_div_succ _ (by norm_num)
      have h2 : (H j' : ℝ) < 1024 * ((Sj : ℝ) + 1) := by
        have : H j' / 1024 = Sj := hS.symm
        rw [this] at h1
        exact_mod_cast h1
      have h3 : (Sj : ℝ) + 1 ≤ r₀ := by exact_mod_cast hr₁
      have h4 : (0 : ℝ) ≤ H j' := Nat.cast_nonneg _
      linarith only [h2, h3, h4]
    have hjpos : (0 : ℝ) < ((K + j' : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB0 : 0 ≤ (Cf + F) * (Real.logb 2 (((H j' : ℕ) : ℝ) + 2) + 1) + 4 := by
      have := mul_nonneg (add_nonneg hCf hF) (by linarith only [hL0] :
        (0 : ℝ) ≤ Real.logb 2 (((H j' : ℕ) : ℝ) + 2) + 1)
      linarith only [this]
    have hΛle : Cf * (Real.logb 2 ((Sj : ℝ) + 2) + 1) ≤
        Cf * (Real.logb 2 (((H j' : ℕ) : ℝ) + 2) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hLS]) hCf
    have hmain : |(precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x)
        (dyadicRadius r₀) : ℝ) - (1 + 1 / 1024) * r₀| ≤
        (Cf + F) * (Real.logb 2 (((H j' : ℕ) : ℝ) + 2) + 1) + 4 := by
      refine hbound.trans ?_
      nlinarith only [hΛle]
    refine lt_of_le_of_lt hmain ((lt_div_iff₀ hjpos).2 ?_)
    calc ((Cf + F) * (Real.logb 2 (((H j' : ℕ) : ℝ) + 2) + 1) + 4) * ((K + j' : ℕ) : ℝ)
        ≤ ((Cf + F) * (Real.logb 2 (((H j' : ℕ) : ℝ) + 2) + 1) + 4) *
          (Real.logb 2 (((H j' : ℕ) : ℝ) + 2) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hidx]) hB0
      _ ≤ ((H j' : ℕ) : ℝ) / 4096 := hpoly
      _ < r₀ := hbig

end Kolmogorov.PointToSet
