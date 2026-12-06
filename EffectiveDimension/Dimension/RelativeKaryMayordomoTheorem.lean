/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.RelativeKaryMayordomo
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative information rates and k-ary supergale capital

Finite-tree mass inequalities and the reduction of the complexity-to-
supergale implication to an oracle-relative lower-semicomputable
prefix semimeasure. The gale parameters are rational and the information
unit is log₂ k bits per k-ary letter.

References: Mayordomo (2002), constructive dimension;
Athreya–Hitchcock–Lutz–Mayordomo (2007), strong dimension;
Lutz–Mayordomo (2008), relative information rates.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal Topology BigOperators

private theorem kAry_logb_pos (k : ℕ) (hk : 2 ≤ k) :
    0 < Real.logb 2 (k : ℝ) := by
  have hlt : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hk)
  unfold Real.logb
  exact div_pos (Real.log_pos hlt)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- At a positive length, the normalized relative complexity rate
is the real complexity divided by length times log₂ k.
See Mayordomo (2002) and Lutz–Mayordomo (2008), Section 3. -/
theorem kAryComplexityRate_eq_ofReal_div
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) (m : ℕ) (hm : 0 < m) :
    kAryComplexityRate k hk A T m =
      ENNReal.ofReal
        ((kAryWordComplexity k A (kAryPrefix T m) : ℝ) /
          ((m : ℝ) * Real.logb 2 (k : ℝ))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) <
      (m : ℝ) * Real.logb 2 (k : ℝ) :=
    mul_pos hmpos (kAry_logb_pos k hk)
  simp only [kAryComplexityRate, ENNReal.ofReal_div_of_pos hden,
    ENNReal.ofReal_natCast]

/-- A strict normalized rate bound at positive length is exactly
the corresponding linear oracle-complexity bound.
See Mayordomo (2002) and Lutz–Mayordomo (2008), Section 3. -/
theorem kAryComplexityRate_lt_iff
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) (m : ℕ) (hm : 0 < m)
    (u : ℝ) :
    kAryComplexityRate k hk A T m < ENNReal.ofReal u ↔
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        u * ((m : ℝ) * Real.logb 2 (k : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) <
      (m : ℝ) * Real.logb 2 (k : ℝ) :=
    mul_pos hmpos (kAry_logb_pos k hk)
  rw [kAryComplexityRate_eq_ofReal_div k hk A T m hm,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (div_nonneg (by positivity) hden.le)]
  exact div_lt_iff₀ hden

/-- A strict upper threshold on the lower oracle information rate
gives arbitrarily late prefix-complexity bounds.
See Mayordomo (2002), complexity-to-supergale implication. -/
theorem kAryFrequently_complexity_below
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) (u : ℝ)
    (hu : kAryLowerComplexityRate k hk A T <
      ENNReal.ofReal u) :
    ∃ᶠ m : ℕ in atTop,
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        u * ((m : ℝ) * Real.logb 2 (k : ℝ)) := by
  have hf : ∃ᶠ m : ℕ in atTop,
      kAryComplexityRate k hk A T m < ENNReal.ofReal u :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hu
  exact (hf.and_eventually (Filter.eventually_ge_atTop (1 : ℕ))).mono
    (fun m hm =>
      (kAryComplexityRate_lt_iff k hk A T m (by omega) u).mp hm.1)

/-- A strict upper threshold on the upper oracle information rate
gives an eventual prefix-complexity bound.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), strong dimension. -/
theorem kAryEventually_complexity_below
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k) (u : ℝ)
    (hu : kAryUpperComplexityRate k hk A T <
      ENNReal.ofReal u) :
    ∀ᶠ m : ℕ in atTop,
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        u * ((m : ℝ) * Real.logb 2 (k : ℝ)) := by
  have he : ∀ᶠ m : ℕ in atTop,
      kAryComplexityRate k hk A T m < ENNReal.ofReal u :=
    Filter.eventually_lt_of_limsup_lt hu
  exact (he.and (Filter.eventually_ge_atTop (1 : ℕ))).mono
    (fun m hm =>
      (kAryComplexityRate_lt_iff k hk A T m (by omega) u).mp hm.1)

/-- Finite descendant capital at a specified depth of a k-ary tree.
See Lutz–Mayordomo (2008), supergale level estimates. -/
noncomputable def kAryDescendantCapital
    (k : ℕ) (d : List (Fin k) → ℝ≥0∞) :
    ℕ → List (Fin k) → ℝ≥0∞
  | 0, w => d w
  | n + 1, w =>
      ∑ a : Fin k, kAryDescendantCapital k d n (w ++ [a])

/-- Every depth-n descendant sum of an s-supergale is at most
the nth power of its branching factor times the capital at the root
of that subtree. See Lutz–Mayordomo (2008), supergale inequality. -/
theorem kAryDescendantCapital_le
    (k : ℕ) (hk : 2 ≤ k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : KaryIsSupergale k hk s d) (n : ℕ)
    (w : List (Fin k)) :
    kAryDescendantCapital k d n w ≤
      (kAryGaleFactor k s) ^ n * d w := by
  induction n generalizing w with
  | zero =>
      simp [kAryDescendantCapital]
  | succ n ih =>
      calc
        kAryDescendantCapital k d (n + 1) w =
            ∑ a : Fin k, kAryDescendantCapital k d n (w ++ [a]) := rfl
        _ ≤ ∑ a : Fin k,
              (kAryGaleFactor k s) ^ n * d (w ++ [a]) := by
          apply Finset.sum_le_sum
          intro a ha
          exact ih (w ++ [a])
        _ = (kAryGaleFactor k s) ^ n *
              (∑ a : Fin k, d (w ++ [a])) := by
          rw [Finset.mul_sum]
        _ ≤ (kAryGaleFactor k s) ^ n *
              (kAryGaleFactor k s * d w) :=
          mul_le_mul' le_rfl (hd.2.2 w)
        _ = (kAryGaleFactor k s) ^ (n + 1) * d w := by
          rw [pow_succ]
          ac_rfl

/-- Scaling a nonnegative tree semimeasure by the rational
k-ary exponential factor produces a supergale.
See Mayordomo (2002), complexity-to-supergale construction. -/
noncomputable def kAryScaledTreeMass
    (k : ℕ) (s : ℚ)
    (M : List (Fin k) → ℝ≥0∞)
    (w : List (Fin k)) : ℝ≥0∞ :=
  (kAryGaleFactor k s) ^ w.length * M w

/-- A finite-root k-ary tree semimeasure becomes an s-supergale
under rational exponential scaling, before the separate
oracle semicomputability proof.
See Mayordomo (2002), complexity-to-supergale construction. -/
theorem kAryScaledTreeMass_isSupergale
    (k : ℕ) (hk : 2 ≤ k) (s : ℚ) (hs : 0 ≤ s)
    (M : List (Fin k) → ℝ≥0∞)
    (hroot : M [] < ⊤)
    (hchildren : ∀ w : List (Fin k),
      (∑ a : Fin k, M (w ++ [a])) ≤ M w) :
    KaryIsSupergale k hk s (kAryScaledTreeMass k s M) := by
  refine ⟨hs, ?_, ?_⟩
  · simpa [kAryScaledTreeMass] using hroot
  · intro w
    change
      (∑ a : Fin k,
          (kAryGaleFactor k s) ^ (w ++ [a]).length * M (w ++ [a])) ≤
        kAryGaleFactor k s *
          ((kAryGaleFactor k s) ^ w.length * M w)
    simp only [List.length_append, List.length_singleton]
    calc
      (∑ a : Fin k,
          (kAryGaleFactor k s) ^ (w.length + 1) * M (w ++ [a])) =
          (kAryGaleFactor k s) ^ (w.length + 1) *
            (∑ a : Fin k, M (w ++ [a])) := by
        rw [Finset.mul_sum]
      _ ≤ (kAryGaleFactor k s) ^ (w.length + 1) * M w :=
        mul_le_mul' le_rfl (hchildren w)
      _ = kAryGaleFactor k s *
            ((kAryGaleFactor k s) ^ w.length * M w) := by
        rw [pow_succ]
        ac_rfl

private theorem kAry_eventually_exp_growth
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
    have hdiv : b / δ ≤ (m : ℝ) := (hN.trans_le hmreal).le
    have hmul := (div_le_iff₀ hδ).mp hdiv
    simpa only [mul_comm] using hmul
  have hgrowth :
      Tendsto (fun m : ℕ =>
        (2 : ℝ≥0∞) ^ (δ * (m : ℝ))) atTop (𝓝 ⊤) :=
    (ENNReal.tendsto_rpow_atTop_of_one_lt_base
      (by norm_num : (1 : ℝ≥0∞) < 2)).comp hlinear
  exact ((ENNReal.tendsto_nhds_top_iff_nat.mp hgrowth) B).mono
    (fun m hm => hm.le)

/-- A uniform complexity exponential lower bound and an
arbitrarily often strict rate saving imply ordinary k-ary
capital success. See Mayordomo (2002), constructive dimension. -/
theorem kArySucceeds_of_complexity_gain
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k)
    (q s : ℚ) (hqs : (q : ℝ) < (s : ℝ))
    (d : List (Fin k) → ℝ≥0∞)
    (hgain : ∀ w : List (Fin k),
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * (w.length : ℝ) *
            Real.logb 2 (k : ℝ) -
          (kAryWordComplexity k A w : ℝ)) ≤ d w)
    (hfreq : ∃ᶠ m : ℕ in atTop,
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        (q : ℝ) * ((m : ℝ) * Real.logb 2 (k : ℝ))) :
    KarySucceeds d T := by
  intro B N
  have hδ :
      0 < ((s : ℝ) - (q : ℝ)) * Real.logb 2 (k : ℝ) :=
    mul_pos (sub_pos.mpr hqs) (kAry_logb_pos k hk)
  have hgrowth :=
    kAry_eventually_exp_growth
      (((s : ℝ) - (q : ℝ)) * Real.logb 2 (k : ℝ)) hδ B
  obtain ⟨m, hsmall, hcapital, hlength⟩ :=
    (hfreq.and_eventually
      (hgrowth.and (Filter.eventually_ge_atTop N))).exists
  refine ⟨m, hlength, ?_⟩
  have hlinear :
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) +
        (((s : ℝ) - (q : ℝ)) *
          Real.logb 2 (k : ℝ)) * (m : ℝ) ≤
      (s : ℝ) * (m : ℝ) * Real.logb 2 (k : ℝ) := by
    calc
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) +
          (((s : ℝ) - (q : ℝ)) * Real.logb 2 (k : ℝ)) * (m : ℝ) ≤
        (q : ℝ) * ((m : ℝ) * Real.logb 2 (k : ℝ)) +
          (((s : ℝ) - (q : ℝ)) * Real.logb 2 (k : ℝ)) * (m : ℝ) := by
            linarith only [hsmall]
      _ = (s : ℝ) * (m : ℝ) * Real.logb 2 (k : ℝ) := by ring
  have hgap :
      (((s : ℝ) - (q : ℝ)) *
        Real.logb 2 (k : ℝ)) * (m : ℝ) ≤
      (s : ℝ) * (m : ℝ) * Real.logb 2 (k : ℝ) -
        (kAryWordComplexity k A (kAryPrefix T m) : ℝ) := by
    linarith only [hlinear]
  have hpower :=
    ENNReal.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hgap
  have hpoint :
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * (m : ℝ) * Real.logb 2 (k : ℝ) -
          (kAryWordComplexity k A (kAryPrefix T m) : ℝ)) ≤
        d (kAryPrefix T m) := by
    simpa only [kAryPrefix_length] using hgain (kAryPrefix T m)
  exact hcapital.trans (hpower.trans hpoint)

/-- A uniform complexity exponential lower bound and an eventual
strict rate saving imply strong k-ary capital success.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 4. -/
theorem kAryStronglySucceeds_of_complexity_gain
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k)
    (q s : ℚ) (hqs : (q : ℝ) < (s : ℝ))
    (d : List (Fin k) → ℝ≥0∞)
    (hgain : ∀ w : List (Fin k),
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * (w.length : ℝ) *
            Real.logb 2 (k : ℝ) -
          (kAryWordComplexity k A w : ℝ)) ≤ d w)
    (hevent : ∀ᶠ m : ℕ in atTop,
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) <
        (q : ℝ) * ((m : ℝ) * Real.logb 2 (k : ℝ))) :
    KaryStronglySucceeds d T := by
  intro B
  have hδ :
      0 < ((s : ℝ) - (q : ℝ)) * Real.logb 2 (k : ℝ) :=
    mul_pos (sub_pos.mpr hqs) (kAry_logb_pos k hk)
  have hgrowth :=
    kAry_eventually_exp_growth
      (((s : ℝ) - (q : ℝ)) * Real.logb 2 (k : ℝ)) hδ B
  obtain ⟨N, htail⟩ :=
    Filter.eventually_atTop.mp (hevent.and hgrowth)
  refine ⟨N, fun m hm => ?_⟩
  have hsmall := (htail m hm).1
  have hcapital := (htail m hm).2
  have hlinear :
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) +
        (((s : ℝ) - (q : ℝ)) *
          Real.logb 2 (k : ℝ)) * (m : ℝ) ≤
      (s : ℝ) * (m : ℝ) * Real.logb 2 (k : ℝ) := by
    calc
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) +
          (((s : ℝ) - (q : ℝ)) * Real.logb 2 (k : ℝ)) * (m : ℝ) ≤
        (q : ℝ) * ((m : ℝ) * Real.logb 2 (k : ℝ)) +
          (((s : ℝ) - (q : ℝ)) * Real.logb 2 (k : ℝ)) * (m : ℝ) := by
            linarith only [hsmall]
      _ = (s : ℝ) * (m : ℝ) * Real.logb 2 (k : ℝ) := by ring
  have hgap :
      (((s : ℝ) - (q : ℝ)) *
        Real.logb 2 (k : ℝ)) * (m : ℝ) ≤
      (s : ℝ) * (m : ℝ) * Real.logb 2 (k : ℝ) -
        (kAryWordComplexity k A (kAryPrefix T m) : ℝ) := by
    linarith only [hlinear]
  have hpower :=
    ENNReal.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hgap
  have hpoint :
      (2 : ℝ≥0∞) ^
        ((s : ℝ) * (m : ℝ) * Real.logb 2 (k : ℝ) -
          (kAryWordComplexity k A (kAryPrefix T m) : ℝ)) ≤
        d (kAryPrefix T m) := by
    simpa only [kAryPrefix_length] using hgain (kAryPrefix T m)
  exact hcapital.trans (hpower.trans hpoint)

private theorem kAry_exists_rat_above_rate_below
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

/-- A relative exponential supergale witness is available at
every nonnegative rational exponent, with a uniform lower bound
from oracle prefix-free complexity.
See Mayordomo (2002), oracle prefix semimeasure construction. -/
def KaryComplexityGaleAvailable
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ) : Prop :=
  ∀ s : ℚ, 0 ≤ s →
    ∃ d : List (Fin k) → ℝ≥0∞,
      KaryIsSupergale k hk s d ∧
      KaryConstructiveIn k A d ∧
      ∀ w : List (Fin k),
        (2 : ℝ≥0∞) ^
          ((s : ℝ) * (w.length : ℝ) *
              Real.logb 2 (k : ℝ) -
            (kAryWordComplexity k A w : ℝ)) ≤ d w

/-- Existence of the oracle-relative exponential supergales
implies the k-ary complexity-to-dimension inequality.
See Mayordomo (2002), lower complexity-rate characterization. -/
theorem kAryConstructiveDimension_le_rate_of_gales
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k)
    (havailable : KaryComplexityGaleAvailable k hk A) :
    kAryConstructiveDimension k hk A T ≤
      kAryLowerComplexityRate k hk A T := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hy_top : y = ⊤
  · simp [hy_top]
  have hx_top : kAryLowerComplexityRate k hk A T ≠ ⊤ := hy.ne_top
  have hreal :
      (kAryLowerComplexityRate k hk A T).toReal < y.toReal :=
    (ENNReal.toReal_lt_toReal hx_top hy_top).mpr hy
  obtain ⟨s, hxs, hsy⟩ := exists_rat_btwn hreal
  have hspos : (0 : ℝ) < (s : ℝ) :=
    lt_of_le_of_lt (by positivity) hxs
  have hs : (0 : ℚ) ≤ s := by exact_mod_cast hspos.le
  have hrate :
      kAryLowerComplexityRate k hk A T <
        ENNReal.ofReal (s : ℝ) := by
    rw [← ENNReal.ofReal_toReal hx_top]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by positivity)).mpr hxs
  obtain ⟨q, hq, hqs⟩ := kAry_exists_rat_above_rate_below hrate
  obtain ⟨d, hd, hc, hgain⟩ := havailable s hs
  have hfreq := kAryFrequently_complexity_below k hk A T (q : ℝ) hq
  have hsuccess :=
    kArySucceeds_of_complexity_gain k hk A T q s hqs d hgain hfreq
  have hdim :=
    kAryConstructiveDimension_le_of_witness
      k hk A T s d hs hd hc hsuccess
  have hsy' : ENNReal.ofReal (s : ℝ) ≤ y := by
    rw [← ENNReal.ofReal_toReal hy_top]
    exact ENNReal.ofReal_le_ofReal hsy.le
  exact hdim.trans hsy'

/-- Existence of the oracle-relative exponential supergales
implies the k-ary strong complexity-to-dimension inequality.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Corollary 6.2. -/
theorem kAryConstructiveStrongDimension_le_rate_of_gales
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (T : KarySequence k)
    (havailable : KaryComplexityGaleAvailable k hk A) :
    kAryConstructiveStrongDimension k hk A T ≤
      kAryUpperComplexityRate k hk A T := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hy_top : y = ⊤
  · simp [hy_top]
  have hx_top : kAryUpperComplexityRate k hk A T ≠ ⊤ := hy.ne_top
  have hreal :
      (kAryUpperComplexityRate k hk A T).toReal < y.toReal :=
    (ENNReal.toReal_lt_toReal hx_top hy_top).mpr hy
  obtain ⟨s, hxs, hsy⟩ := exists_rat_btwn hreal
  have hspos : (0 : ℝ) < (s : ℝ) :=
    lt_of_le_of_lt (by positivity) hxs
  have hs : (0 : ℚ) ≤ s := by exact_mod_cast hspos.le
  have hrate :
      kAryUpperComplexityRate k hk A T <
        ENNReal.ofReal (s : ℝ) := by
    rw [← ENNReal.ofReal_toReal hx_top]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by positivity)).mpr hxs
  obtain ⟨q, hq, hqs⟩ := kAry_exists_rat_above_rate_below hrate
  obtain ⟨d, hd, hc, hgain⟩ := havailable s hs
  have hevent := kAryEventually_complexity_below k hk A T (q : ℝ) hq
  have hsuccess :=
    kAryStronglySucceeds_of_complexity_gain k hk A T q s hqs d hgain hevent
  have hdim :=
    kAryConstructiveStrongDimension_le_of_witness
      k hk A T s d hs hd hc hsuccess
  have hsy' : ENNReal.ofReal (s : ℝ) ≤ y := by
    rw [← ENNReal.ofReal_toReal hy_top]
    exact ENNReal.ofReal_le_ofReal hsy.le
  exact hdim.trans hsy'

end Kolmogorov.PointToSet
