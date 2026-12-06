/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyGale
import EffectiveDimension.Dimension.BillingsleyComplexityGale
import EffectiveDimension.Dimension.RelativeKaryMayordomoTheorem
import EffectiveDimension.Dimension.RelativeKaryCapitalLowerSemicomputable
import EffectiveDimension.Line.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity rates for Billingsley information

The probability distribution determines the denominator of the
prefix-complexity rate. A strictly positive finite alphabet with
at least two letters has information bounded below by a positive
multiple of word length. The complexity capital converts strict
rate savings into ordinary and strong success.

References: Lutz–Mayordomo (2008), Theorem 4.1 and Section 3;
Mayordomo (2002); Athreya–Hitchcock–Lutz–Mayordomo (2007).
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal Topology BigOperators

noncomputable section

/-- For a positive probability vector on at least two symbols,
every nonempty sequence prefix has strictly positive information.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyInformation_prefix_pos {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (T : KarySequence k) (m : ℕ) (hm : 0 < m) :
    0 < billingsleyInformation π (kAryPrefix T m) := by
  have hSlope := billingsleyInformationSlope_pos k hk π
  have hBound :=
    billingsleyInformation_ge_slope_length π (kAryPrefix T m)
  rw [kAryPrefix_length] at hBound
  have hmReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact (mul_pos hSlope hmReal).trans_le hBound

/-- Relative prefix complexity divided by Billingsley information,
using zero at length zero. The denominator is positive at every
nonempty prefix when the alphabet has at least two symbols.
Lutz–Mayordomo (2008), Theorem 4.1. -/
noncomputable def billingsleyComplexityRate {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ)
    (T : KarySequence k) (m : ℕ) : ℝ≥0∞ :=
  if m = 0 then 0 else
    (kAryWordComplexity k A (kAryPrefix T m) : ℝ≥0∞) /
      ENNReal.ofReal (billingsleyInformation π (kAryPrefix T m))

/-- Lower asymptotic oracle complexity divided by Billingsley
information. Lutz–Mayordomo (2008), Theorem 4.1, equation (4.1). -/
noncomputable def billingsleyLowerComplexityRate {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ)
    (T : KarySequence k) : ℝ≥0∞ :=
  Filter.liminf (billingsleyComplexityRate π A T) Filter.atTop

/-- Upper asymptotic oracle complexity divided by Billingsley
information. Lutz–Mayordomo (2008), Theorem 4.1, equation (4.2). -/
noncomputable def billingsleyUpperComplexityRate {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ)
    (T : KarySequence k) : ℝ≥0∞ :=
  Filter.limsup (billingsleyComplexityRate π A T) Filter.atTop

/-- At every positive length, the weighted normalized rate is the
nonnegative real quotient of complexity by Shannon information.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyComplexityRate_eq_ofReal_div {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k) (m : ℕ) (hm : 0 < m) :
    billingsleyComplexityRate π A T m =
      ENNReal.ofReal
        ((kAryWordComplexity k A (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m)) := by
  have hden := billingsleyInformation_prefix_pos π hk T m hm
  simp only [billingsleyComplexityRate, ite_eq_right (Nat.ne_of_gt hm),
    ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_natCast]

/-- Below an extended-real threshold, weighted prefix complexity
satisfies the corresponding strict linear information inequality.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyComplexityRate_lt_iff {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (m : ℕ) (hm : 0 < m) (u : ℝ) :
    billingsleyComplexityRate π A T m < ENNReal.ofReal u ↔
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        u * billingsleyInformation π (kAryPrefix T m) := by
  have hden := billingsleyInformation_prefix_pos π hk T m hm
  rw [billingsleyComplexityRate_eq_ofReal_div π hk A T m hm,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (div_nonneg (by positivity) hden.le)]
  exact div_lt_iff₀ hden

/-- A strict bound above the lower Billingsley complexity rate is
attained at arbitrarily late positive lengths.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyFrequently_complexity_below {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k) (u : ℝ)
    (hu : billingsleyLowerComplexityRate π A T <
      ENNReal.ofReal u) :
    ∃ᶠ m : ℕ in atTop,
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        u * billingsleyInformation π (kAryPrefix T m) := by
  have hfreq : ∃ᶠ m : ℕ in atTop,
      billingsleyComplexityRate π A T m < ENNReal.ofReal u :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hu
  exact (hfreq.and_eventually
    (Filter.eventually_ge_atTop (1 : ℕ))).mono
      (fun m hm =>
        (billingsleyComplexityRate_lt_iff π hk A T m
          (by omega) u).mp hm.1)

/-- A strict bound above the upper Billingsley complexity rate
holds at all sufficiently large positive lengths.
Lutz–Mayordomo (2008), Theorem 4.1, strong dimension. -/
theorem billingsleyEventually_complexity_below {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k) (u : ℝ)
    (hu : billingsleyUpperComplexityRate π A T <
      ENNReal.ofReal u) :
    ∀ᶠ m : ℕ in atTop,
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        u * billingsleyInformation π (kAryPrefix T m) := by
  have hevent : ∀ᶠ m : ℕ in atTop,
      billingsleyComplexityRate π A T m < ENNReal.ofReal u :=
    Filter.eventually_lt_of_limsup_lt hu
  exact (hevent.and
    (Filter.eventually_ge_atTop (1 : ℕ))).mono
      (fun m hm =>
        (billingsleyComplexityRate_lt_iff π hk A T m
          (by omega) u).mp hm.1)

/-- A positive linear exponent causes base-two capital to exceed
every fixed natural threshold eventually.
Mayordomo (2002), exponent growth. -/
private theorem billingsley_exp_growth
    (δ : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      (B : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (δ * (m : ℝ)) := by
  have hlinear :
      Tendsto (fun m : ℕ => δ * (m : ℝ)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hmreal : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiv : b / δ ≤ (m : ℝ) :=
      (hN.trans_le hmreal).le
    have hmul := (div_le_iff₀ hδ).mp hdiv
    simpa only [mul_comm] using hmul
  have hgrowth :
      Tendsto (fun m : ℕ =>
        (2 : ℝ≥0∞) ^ (δ * (m : ℝ))) atTop (𝓝 ⊤) :=
    (ENNReal.tendsto_rpow_atTop_of_one_lt_base
      (by norm_num : (1 : ℝ≥0∞) < 2)).comp hlinear
  exact ((ENNReal.tendsto_nhds_top_iff_nat.mp hgrowth) B).mono
    (fun m hm => hm.le)

/-- An exponential lower bound for weighted complexity capital and
arbitrarily frequent rate savings imply unbounded capital success.
Lutz–Mayordomo (2008), Theorem 4.1, complexity direction. -/
theorem billingsleySucceeds_of_complexity_gain {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (q s : ℚ) (hqs : (q : ℝ) < (s : ℝ))
    (d : List (Fin k) → ℝ≥0∞)
    (hgain : ∀ w : List (Fin k),
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * billingsleyInformation π w -
          (kAryWordComplexity k A w : ℝ)) ≤ d w)
    (hfreq : ∃ᶠ m : ℕ in atTop,
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        (q : ℝ) * billingsleyInformation π (kAryPrefix T m)) :
    BillingsleySucceeds d T := by
  intro B N
  have hSlope := billingsleyInformationSlope_pos k hk π
  have hδ :
      0 < ((s : ℝ) - (q : ℝ)) * billingsleyInformationSlope π :=
    mul_pos (sub_pos.mpr hqs) hSlope
  have hgrowth :=
    billingsley_exp_growth
      (((s : ℝ) - (q : ℝ)) * billingsleyInformationSlope π) hδ B
  obtain ⟨m, hsmall, hcapital, hlength⟩ :=
    (hfreq.and_eventually
      (hgrowth.and (Filter.eventually_ge_atTop N))).exists
  refine ⟨m, hlength, ?_⟩
  have hInfo :=
    billingsleyInformation_ge_slope_length π (kAryPrefix T m)
  simp only [kAryPrefix_length] at hInfo
  have hgap :
      (((s : ℝ) - (q : ℝ)) * billingsleyInformationSlope π) *
        (m : ℝ) ≤
      (s : ℝ) * billingsleyInformation π (kAryPrefix T m) -
        (kAryWordComplexity k A (kAryPrefix T m) : ℝ) := by
    calc
      (((s : ℝ) - (q : ℝ)) * billingsleyInformationSlope π) *
          (m : ℝ) =
        ((s : ℝ) - (q : ℝ)) *
          (billingsleyInformationSlope π * (m : ℝ)) := by ring
      _ ≤ ((s : ℝ) - (q : ℝ)) *
          billingsleyInformation π (kAryPrefix T m) :=
        mul_le_mul_of_nonneg_left hInfo (sub_pos.mpr hqs).le
      _ = (s : ℝ) * billingsleyInformation π (kAryPrefix T m) -
          (q : ℝ) * billingsleyInformation π (kAryPrefix T m) := by ring
      _ ≤ (s : ℝ) * billingsleyInformation π (kAryPrefix T m) -
          (kAryWordComplexity k A (kAryPrefix T m) : ℝ) := by
        linarith only [hsmall]
  have hpower := ENNReal.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hgap
  exact hcapital.trans (hpower.trans (hgain (kAryPrefix T m)))

/-- An exponential weighted-capital lower bound and eventual
complexity rate savings imply strong capital success.
Lutz–Mayordomo (2008), Theorem 4.1 and strong dimension. -/
theorem billingsleyStronglySucceeds_of_complexity_gain {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (q s : ℚ) (hqs : (q : ℝ) < (s : ℝ))
    (d : List (Fin k) → ℝ≥0∞)
    (hgain : ∀ w : List (Fin k),
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * billingsleyInformation π w -
          (kAryWordComplexity k A w : ℝ)) ≤ d w)
    (hevent : ∀ᶠ m : ℕ in atTop,
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        (q : ℝ) * billingsleyInformation π (kAryPrefix T m)) :
    BillingsleyStronglySucceeds d T := by
  intro B
  have hSlope := billingsleyInformationSlope_pos k hk π
  have hδ :
      0 < ((s : ℝ) - (q : ℝ)) * billingsleyInformationSlope π :=
    mul_pos (sub_pos.mpr hqs) hSlope
  have hgrowth :=
    billingsley_exp_growth
      (((s : ℝ) - (q : ℝ)) * billingsleyInformationSlope π) hδ B
  obtain ⟨N, htail⟩ :=
    Filter.eventually_atTop.mp (hevent.and hgrowth)
  refine ⟨N, fun m hm => ?_⟩
  have hsmall := (htail m hm).1
  have hcapital := (htail m hm).2
  have hInfo :=
    billingsleyInformation_ge_slope_length π (kAryPrefix T m)
  simp only [kAryPrefix_length] at hInfo
  have hgap :
      (((s : ℝ) - (q : ℝ)) * billingsleyInformationSlope π) *
        (m : ℝ) ≤
      (s : ℝ) * billingsleyInformation π (kAryPrefix T m) -
        (kAryWordComplexity k A (kAryPrefix T m) : ℝ) := by
    calc
      (((s : ℝ) - (q : ℝ)) * billingsleyInformationSlope π) *
          (m : ℝ) =
        ((s : ℝ) - (q : ℝ)) *
          (billingsleyInformationSlope π * (m : ℝ)) := by ring
      _ ≤ ((s : ℝ) - (q : ℝ)) *
          billingsleyInformation π (kAryPrefix T m) :=
        mul_le_mul_of_nonneg_left hInfo (sub_pos.mpr hqs).le
      _ = (s : ℝ) * billingsleyInformation π (kAryPrefix T m) -
          (q : ℝ) * billingsleyInformation π (kAryPrefix T m) := by ring
      _ ≤ (s : ℝ) * billingsleyInformation π (kAryPrefix T m) -
          (kAryWordComplexity k A (kAryPrefix T m) : ℝ) := by
        linarith only [hsmall]
  have hpower := ENNReal.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hgap
  exact hcapital.trans (hpower.trans (hgain (kAryPrefix T m)))

/-- A successful constructive weighted supergale bounds the
Billingsley dimension by its rational exponent.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyDimension_le_of_witness {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ)
    (T : KarySequence k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π s d)
    (hc : BillingsleyConstructiveIn A d)
    (hsuccess : BillingsleySucceeds d T) :
    billingsleyDimension π A T ≤ ENNReal.ofReal (s : ℝ) := by
  unfold billingsleyDimension
  exact iInf_le_of_le s
    (iInf_le_of_le hd.1 (iInf_le _ ⟨d, hd, hc, hsuccess⟩))

/-- Strong success of a constructive weighted supergale bounds
strong Billingsley dimension by its exponent.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyStrongDimension_le_of_witness {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ)
    (T : KarySequence k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π s d)
    (hc : BillingsleyConstructiveIn A d)
    (hsuccess : BillingsleyStronglySucceeds d T) :
    billingsleyStrongDimension π A T ≤ ENNReal.ofReal (s : ℝ) := by
  unfold billingsleyStrongDimension
  exact iInf_le_of_le s
    (iInf_le_of_le hd.1 (iInf_le _ ⟨d, hd, hc, hsuccess⟩))

/-- A family of constructive weighted supergales whose capital
dominates the exponential deficiency of oracle prefix complexity.
This is the complexity-capital ingredient in
Lutz–Mayordomo (2008), Theorem 4.1. -/
def BillingsleyComplexityCapitalFamily {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ) : Prop :=
  ∀ s : ℚ, 0 ≤ s →
    ∃ d : List (Fin k) → ℝ≥0∞,
      BillingsleyIsSupergale π s d ∧
        BillingsleyConstructiveIn A d ∧
        ∀ w : List (Fin k),
          (2 : ℝ≥0∞) ^
            ((s : ℝ) * billingsleyInformation π w -
              (kAryWordComplexity k A w : ℝ)) ≤ d w

private theorem billingsley_exists_rat_above_rate_below
    {x : ℝ≥0∞} {s : ℚ}
    (h : x < ENNReal.ofReal (s : ℝ)) :
    ∃ q : ℚ,
      x < ENNReal.ofReal (q : ℝ) ∧
      (q : ℝ) < (s : ℝ) := by
  have hspos : (0 : ℝ) < (s : ℝ) :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
  have hreal : x.toReal < (s : ℝ) := by
    have he := (ENNReal.toReal_lt_toReal h.ne_top (by simp)).mpr h
    simpa only [ENNReal.toReal_ofReal hspos.le] using he
  obtain ⟨q, hxq, hqs⟩ := exists_rat_btwn hreal
  refine ⟨q, ?_, hqs⟩
  rw [← ENNReal.ofReal_toReal h.ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (by positivity)).mpr hxq

/-- The complexity-capital family gives the upper bound on
ordinary Billingsley dimension from the lower information rate.
Lutz–Mayordomo (2008), Theorem 4.1, complexity direction. -/
theorem billingsleyDimension_le_lowerRate_of_capital {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (hfamily : BillingsleyComplexityCapitalFamily π A) :
    billingsleyDimension π A T ≤
      billingsleyLowerComplexityRate π A T := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hy_top : y = ⊤
  · simp [hy_top]
  have hx_top : billingsleyLowerComplexityRate π A T ≠ ⊤ :=
    hy.ne_top
  have hreal :
      (billingsleyLowerComplexityRate π A T).toReal < y.toReal :=
    (ENNReal.toReal_lt_toReal hx_top hy_top).mpr hy
  obtain ⟨s, hxs, hsy⟩ := exists_rat_btwn hreal
  have hspos : (0 : ℝ) < (s : ℝ) :=
    lt_of_le_of_lt (by positivity) hxs
  have hs : (0 : ℚ) ≤ s := by exact_mod_cast hspos.le
  have hrate :
      billingsleyLowerComplexityRate π A T <
        ENNReal.ofReal (s : ℝ) := by
    rw [← ENNReal.ofReal_toReal hx_top]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by positivity)).mpr hxs
  obtain ⟨q, hq, hqs⟩ :=
    billingsley_exists_rat_above_rate_below hrate
  obtain ⟨d, hd, hc, hgain⟩ := hfamily s hs
  have hfreq :=
    billingsleyFrequently_complexity_below π hk A T (q : ℝ) hq
  have hsuccess :=
    billingsleySucceeds_of_complexity_gain π hk A T
      q s hqs d hgain hfreq
  have hdim :=
    billingsleyDimension_le_of_witness π A T s d hd hc hsuccess
  have hsy' : ENNReal.ofReal (s : ℝ) ≤ y := by
    rw [← ENNReal.ofReal_toReal hy_top]
    exact ENNReal.ofReal_le_ofReal hsy.le
  exact hdim.trans hsy'

/-- The complexity-capital family bounds strong Billingsley
dimension by the upper asymptotic information rate.
Lutz–Mayordomo (2008), Theorem 4.1, strong dimension. -/
theorem billingsleyStrongDimension_le_upperRate_of_capital {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (hfamily : BillingsleyComplexityCapitalFamily π A) :
    billingsleyStrongDimension π A T ≤
      billingsleyUpperComplexityRate π A T := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hy_top : y = ⊤
  · simp [hy_top]
  have hx_top : billingsleyUpperComplexityRate π A T ≠ ⊤ :=
    hy.ne_top
  have hreal :
      (billingsleyUpperComplexityRate π A T).toReal < y.toReal :=
    (ENNReal.toReal_lt_toReal hx_top hy_top).mpr hy
  obtain ⟨s, hxs, hsy⟩ := exists_rat_btwn hreal
  have hspos : (0 : ℝ) < (s : ℝ) :=
    lt_of_le_of_lt (by positivity) hxs
  have hs : (0 : ℚ) ≤ s := by exact_mod_cast hspos.le
  have hrate :
      billingsleyUpperComplexityRate π A T <
        ENNReal.ofReal (s : ℝ) := by
    rw [← ENNReal.ofReal_toReal hx_top]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by positivity)).mpr hxs
  obtain ⟨q, hq, hqs⟩ :=
    billingsley_exists_rat_above_rate_below hrate
  obtain ⟨d, hd, hc, hgain⟩ := hfamily s hs
  have hevent :=
    billingsleyEventually_complexity_below π hk A T (q : ℝ) hq
  have hsuccess :=
    billingsleyStronglySucceeds_of_complexity_gain π hk A T
      q s hqs d hgain hevent
  have hdim :=
    billingsleyStrongDimension_le_of_witness π A T s d hd hc hsuccess
  have hsy' : ENNReal.ofReal (s : ℝ) ≤ y := by
    rw [← ENNReal.ofReal_toReal hy_top]
    exact ENNReal.ofReal_le_ofReal hsy.le
  exact hdim.trans hsy'

/-- Under uniform symbol probabilities, Billingsley information
is exactly length multiplied by the binary logarithm of the
alphabet size. Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyInformation_uniform
    (k : ℕ) (hk : 2 ≤ k) (w : List (Fin k)) :
    billingsleyInformation
      (billingsleyUniformProbability k hk) w =
        (w.length : ℝ) * Real.logb 2 (k : ℝ) := by
  induction w with
  | nil =>
      simp [billingsleyInformation, billingsleyCylinderWeight]
  | cons a w ih =>
      have hhead :
          billingsleyInformation
            (billingsleyUniformProbability k hk) [a] =
              Real.logb 2 (k : ℝ) := by
        have hw :
            billingsleyCylinderWeight
              (billingsleyUniformProbability k hk) [a] =
                (k : ℝ)⁻¹ := by
          simp [billingsleyCylinderWeight, billingsleyUniformProbability]
        unfold billingsleyInformation
        rw [hw, Real.logb_inv]
        ring
      calc
        billingsleyInformation
          (billingsleyUniformProbability k hk) (a :: w) =
            billingsleyInformation
              (billingsleyUniformProbability k hk) ([a] ++ w) := rfl
        _ = billingsleyInformation
              (billingsleyUniformProbability k hk) [a] +
            billingsleyInformation
              (billingsleyUniformProbability k hk) w :=
          billingsleyInformation_append _ _ _
        _ = Real.logb 2 (k : ℝ) +
              (w.length : ℝ) * Real.logb 2 (k : ℝ) := by
          rw [hhead, ih]
        _ = ((a :: w).length : ℝ) * Real.logb 2 (k : ℝ) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- Positive-length weighted complexity rates reduce to the
ordinary k-ary rates for the uniform probability measure.
Lutz–Mayordomo (2008), Theorem 4.1, uniform specialization. -/
theorem billingsleyComplexityRate_uniform_eq
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) (m : ℕ) (hm : 0 < m) :
    billingsleyComplexityRate
      (billingsleyUniformProbability k hk) A T m =
        kAryComplexityRate k hk A T m := by
  simp only [billingsleyComplexityRate,
    ite_eq_right (Nat.ne_of_gt hm),
    billingsleyInformation_uniform, kAryPrefix_length,
    kAryComplexityRate]

/-- The lower Billingsley information rate for the uniform measure
is the existing lower k-ary complexity rate.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyLowerComplexityRate_uniform_eq
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    billingsleyLowerComplexityRate
      (billingsleyUniformProbability k hk) A T =
        kAryLowerComplexityRate k hk A T := by
  unfold billingsleyLowerComplexityRate kAryLowerComplexityRate
  apply Filter.liminf_congr
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
  exact billingsleyComplexityRate_uniform_eq k hk A T m hm

/-- The upper Billingsley information rate for the uniform measure
is the existing upper k-ary complexity rate.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyUpperComplexityRate_uniform_eq
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    billingsleyUpperComplexityRate
      (billingsleyUniformProbability k hk) A T =
        kAryUpperComplexityRate k hk A T := by
  unfold billingsleyUpperComplexityRate kAryUpperComplexityRate
  apply Filter.limsup_congr
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
  exact billingsleyComplexityRate_uniform_eq k hk A T m hm

/-- The uniform Billingsley characterization is equivalent
to the corresponding k-ary complexity characterization.
Lutz–Mayordomo (2008), Theorem 4.1, uniform specialization. -/
theorem billingsleyDimension_uniform_rate_iff
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    (billingsleyDimension
      (billingsleyUniformProbability k hk) A T =
        billingsleyLowerComplexityRate
          (billingsleyUniformProbability k hk) A T) ↔
      kAryConstructiveDimension k hk A T =
        kAryLowerComplexityRate k hk A T := by
  rw [billingsleyDimension_uniform_eq,
    billingsleyLowerComplexityRate_uniform_eq]

/-- The strong uniform Billingsley characterization is equivalent
to the corresponding strong k-ary complexity characterization.
Lutz–Mayordomo (2008), Theorem 4.1, uniform specialization. -/
theorem billingsleyStrongDimension_uniform_rate_iff
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    (billingsleyStrongDimension
      (billingsleyUniformProbability k hk) A T =
        billingsleyUpperComplexityRate
          (billingsleyUniformProbability k hk) A T) ↔
      kAryConstructiveStrongDimension k hk A T =
        kAryUpperComplexityRate k hk A T := by
  rw [billingsleyStrongDimension_uniform_eq,
    billingsleyUpperComplexityRate_uniform_eq]

/-- The compiled k-ary complexity capital supplies the weighted
complexity-capital family for uniform probabilities.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyComplexityCapitalFamily_uniform
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ) :
    BillingsleyComplexityCapitalFamily
      (billingsleyUniformProbability k hk) A := by
  intro s hs
  obtain ⟨d, hd, hc, hgain⟩ :=
    kAryComplexityGaleAvailable k hk A s hs
  refine ⟨d, (billingsleyIsSupergale_uniform_iff k hk s d).mpr hd,
    hc, ?_⟩
  intro w
  have hExp :
      (s : ℝ) * billingsleyInformation
          (billingsleyUniformProbability k hk) w -
        (kAryWordComplexity k A w : ℝ) =
      (s : ℝ) * (w.length : ℝ) * Real.logb 2 (k : ℝ) -
        (kAryWordComplexity k A w : ℝ) := by
    rw [billingsleyInformation_uniform]
    ring
  rw [hExp]
  exact hgain w

/-- The ordinary Billingsley dimension of a uniform measure
does not exceed its lower complexity rate.
Lutz–Mayordomo (2008), Theorem 4.1, uniform case. -/
theorem billingsleyDimension_uniform_le_lowerRate
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    billingsleyDimension
      (billingsleyUniformProbability k hk) A T ≤
        billingsleyLowerComplexityRate
          (billingsleyUniformProbability k hk) A T :=
  billingsleyDimension_le_lowerRate_of_capital
    (billingsleyUniformProbability k hk) hk A T
    (billingsleyComplexityCapitalFamily_uniform k hk A)

/-- Strong Billingsley dimension of a uniform measure
does not exceed its upper complexity rate.
Lutz–Mayordomo (2008), Theorem 4.1, uniform case. -/
theorem billingsleyStrongDimension_uniform_le_upperRate
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) :
    billingsleyStrongDimension
      (billingsleyUniformProbability k hk) A T ≤
        billingsleyUpperComplexityRate
          (billingsleyUniformProbability k hk) A T :=
  billingsleyStrongDimension_le_upperRate_of_capital
    (billingsleyUniformProbability k hk) hk A T
    (billingsleyComplexityCapitalFamily_uniform k hk A)


/-- The product of local weighted gale factors is the real
cylinder weight raised to the gale exponent.
Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyLetterFactors_eq_cylinder_rpow {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (w : List (Fin k)) :
    (w.map (billingsleyLetterFactor π s)).prod =
      ENNReal.ofReal ((billingsleyCylinderWeight π w) ^ (s : ℝ)) := by
  induction w with
  | nil =>
      simp [billingsleyCylinderWeight]
  | cons a w ih =>
      change
        billingsleyLetterFactor π s a *
          (w.map (billingsleyLetterFactor π s)).prod =
        ENNReal.ofReal
          ((π.weight a * billingsleyCylinderWeight π w) ^ (s : ℝ))
      rw [ih]
      rw [Real.mul_rpow (π.positive a).le
        (billingsleyCylinderWeight_pos π w).le]
      rw [ENNReal.ofReal_mul
        (Real.rpow_nonneg (π.positive a).le _)]
      rfl

/-- Discount a weighted supergale's capital by the product of
its local cylinder factors. This is the semimeasure underlying
the weighted Kraft estimate of Lutz–Mayordomo (2008), Theorem 4.1. -/
noncomputable def billingsleyDiscountedCapital {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (w : List (Fin k)) : ℝ≥0∞ :=
  ((w.map (billingsleyLetterFactor π s)).prod) * d w


/-- Discounted weighted capital is exactly the cylinder-power
mass times the original capital.
Lutz–Mayordomo (2008), Theorem 4.1, Kraft bound. -/
theorem billingsleyDiscountedCapital_eq_cylinder_rpow {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (w : List (Fin k)) :
    billingsleyDiscountedCapital π s d w =
      ENNReal.ofReal ((billingsleyCylinderWeight π w) ^ (s : ℝ)) *
        d w := by
  unfold billingsleyDiscountedCapital
  rw [billingsleyLetterFactors_eq_cylinder_rpow]

/-- The discounted capital satisfies the children inequality of
a finite-word semimeasure.
Lutz–Mayordomo (2008), Theorem 4.1, weighted Kraft estimate. -/
theorem billingsleyDiscountedCapital_children_le {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π s d)
    (w : List (Fin k)) :
    (∑ a : Fin k,
      billingsleyDiscountedCapital π s d (w ++ [a])) ≤
        billingsleyDiscountedCapital π s d w := by
  simp only [billingsleyDiscountedCapital, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton]
  calc
    (∑ a : Fin k,
        ((w.map (billingsleyLetterFactor π s)).prod *
          billingsleyLetterFactor π s a) * d (w ++ [a])) =
      (w.map (billingsleyLetterFactor π s)).prod *
        (∑ a : Fin k,
          d (w ++ [a]) * billingsleyLetterFactor π s a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            ac_rfl
    _ ≤ (w.map (billingsleyLetterFactor π s)).prod * d w :=
      mul_le_mul' le_rfl (hd.2.2 w)

/-- Total discounted capital over descendants at a prescribed
depth. Lutz–Mayordomo (2008), Theorem 4.1, finite-tree accounting. -/
noncomputable def billingsleyDescendantCapital {k : ℕ}
    (M : List (Fin k) → ℝ≥0∞) :
    ℕ → List (Fin k) → ℝ≥0∞
  | 0, w => M w
  | n + 1, w =>
      ∑ a : Fin k, billingsleyDescendantCapital M n (w ++ [a])

/-- Every finite descendant level of discounted weighted capital
has mass no greater than its ancestor's mass.
Lutz–Mayordomo (2008), Theorem 4.1, weighted Kraft inequality. -/
theorem billingsleyDescendantCapital_le {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π s d)
    (n : ℕ) (w : List (Fin k)) :
    billingsleyDescendantCapital
      (billingsleyDiscountedCapital π s d) n w ≤
        billingsleyDiscountedCapital π s d w := by
  induction n generalizing w with
  | zero =>
      simp only [billingsleyDescendantCapital, le_refl]
  | succ n ih =>
      calc
        billingsleyDescendantCapital
            (billingsleyDiscountedCapital π s d) (n + 1) w =
          ∑ a : Fin k,
            billingsleyDescendantCapital
              (billingsleyDiscountedCapital π s d) n (w ++ [a]) := rfl
        _ ≤ ∑ a : Fin k,
              billingsleyDiscountedCapital π s d (w ++ [a]) := by
          apply Finset.sum_le_sum
          intro a ha
          exact ih (w ++ [a])
        _ ≤ billingsleyDiscountedCapital π s d w :=
          billingsleyDiscountedCapital_children_le π s d hd w

/-- The total discounted capital at each fixed depth is at most
the finite root capital, the finite-level weighted Kraft inequality.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyDescendantCapital_root_le {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π s d)
    (n : ℕ) :
    billingsleyDescendantCapital
      (billingsleyDiscountedCapital π s d) n [] ≤ d [] := by
  calc
    billingsleyDescendantCapital
        (billingsleyDiscountedCapital π s d) n [] ≤
      billingsleyDiscountedCapital π s d [] :=
        billingsleyDescendantCapital_le π s d hd n []
    _ = d [] := by simp [billingsleyDiscountedCapital]


end

end Kolmogorov.PointToSet
