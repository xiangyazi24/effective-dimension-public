/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.EqualRatioGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Stopping scales and lower and upper sequence limits

The equal-ratio stopping scale in Lutz–Mayordomo (2008),
Theorem 4.6, has logarithmic band
`r + offset ≤ scaleLog * m r < r + offset + scaleLog`.
The associated plateaus and bounded gaps preserve both lower
and upper limits of normalized nonnegative sequences if their
values change by at most one uniform constant on each gap.
The ratio `m r / r` tends to `1 / scaleLog`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

noncomputable section

/-- The real logarithmic stopping band for the equal-ratio
case of Lutz–Mayordomo (2008), Theorem 4.6. -/
def EqualRatioStoppingBand (m : ℕ → ℕ)
    (scaleLog offset : ℝ) : Prop :=
  0 < scaleLog ∧ 0 ≤ offset ∧
    ∀ r : ℕ,
      (r : ℝ) + offset ≤ scaleLog * (m r : ℝ) ∧
        scaleLog * (m r : ℝ) <
          (r : ℝ) + offset + scaleLog

/-- A bounded-gap, possibly plateaued stopping function
as in Lutz–Mayordomo (2008), Theorem 4.6. -/
def EqualRatioBoundedGaps (m : ℕ → ℕ) (L : ℕ) : Prop :=
  0 < L ∧ ∀ r, m r ≤ m (r + 1) ∧ m (r + 1) ≤ m r + L

/-- A logarithmic stopping band implies that the sampled
symbolic lengths tend to infinity, as used in
Lutz–Mayordomo (2008), equations (4.19)–(4.21). -/
theorem equalRatioStoppingBand_tendsto
    {m : ℕ → ℕ} {scaleLog offset : ℝ}
    (hband : EqualRatioStoppingBand m scaleLog offset) :
    Tendsto m atTop atTop := by
  rcases hband with ⟨hscale, hoffset, h⟩
  apply Filter.tendsto_atTop.2
  intro N
  obtain ⟨R, hR⟩ := exists_nat_gt (scaleLog * (N : ℝ))
  filter_upwards [eventually_ge_atTop R] with r hr
  by_contra hn
  have hmn : (m r : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.lt_of_not_ge hn
  have hRr : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hh := (h r).1
  have hmul := mul_lt_mul_of_pos_left hmn hscale
  nlinarith

/-- Every stopped length in the compiled equal-ratio geometry
is positive, even at dyadic precision zero;
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioScale_one_le {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ)
    (hD : 1 ≤ D) (r : ℕ) :
    1 ≤ equalRatioScale S D hD r :=
  equalRatioScale_pos S D hD r

/-- The bounded-gap stopping function is monotone, without
assuming strictly increasing stopped lengths;
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioBoundedGaps_monotone
    {m : ℕ → ℕ} {L : ℕ}
    (hgap : EqualRatioBoundedGaps m L) :
    Monotone m := by
  apply monotone_nat_of_le_succ
  intro r
  exact (hgap.2 r).1

/-- The stopping ratio tends to the reciprocal logarithmic
scale even when some dyadic precisions share the same stop;
Lutz–Mayordomo (2008), equations (4.19)–(4.21). -/
theorem equalRatioStoppingBand_ratio
    {m : ℕ → ℕ} {scaleLog offset : ℝ}
    (hband : EqualRatioStoppingBand m scaleLog offset) :
    Tendsto (fun r : ℕ => (m r : ℝ) / (r : ℝ))
      atTop (𝓝 (1 / scaleLog)) := by
  rcases hband with ⟨hscale, hoffset, h⟩
  have hbound :
      ∀ᶠ r : ℕ in atTop,
        0 ≤ (m r : ℝ) / (r : ℝ) - 1 / scaleLog ∧
        (m r : ℝ) / (r : ℝ) - 1 / scaleLog ≤
          ((offset + scaleLog) / scaleLog) / (r : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
    have hsne : scaleLog ≠ 0 := ne_of_gt hscale
    have hden : 0 < scaleLog * (r : ℝ) := mul_pos hscale hrpos
    have heq :
        (m r : ℝ) / (r : ℝ) - 1 / scaleLog =
          (scaleLog * (m r : ℝ) - (r : ℝ)) /
            (scaleLog * (r : ℝ)) := by
      field_simp
    have htop :
        (scaleLog * (m r : ℝ) - (r : ℝ)) /
          (scaleLog * (r : ℝ)) ≤
        (offset + scaleLog) / (scaleLog * (r : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith [(h r).2]) hden.le
    have hreassoc :
        (offset + scaleLog) / (scaleLog * (r : ℝ)) =
          ((offset + scaleLog) / scaleLog) / (r : ℝ) := by
      field_simp
    constructor
    · rw [heq]
      exact div_nonneg (by linarith [(h r).1]) hden.le
    · rw [heq, ← hreassoc]
      exact htop
  have hsmall :
      Tendsto
        (fun r : ℕ =>
          (m r : ℝ) / (r : ℝ) - 1 / scaleLog)
        atTop (𝓝 0) := by
    apply squeeze_zero'
      (hbound.mono fun _ h => h.1)
      (hbound.mono fun _ h => h.2)
    exact tendsto_const_div_atTop_nhds_zero_nat
      ((offset + scaleLog) / scaleLog)
  have hshift := hsmall.add_const (1 / scaleLog)
  simpa only [sub_add_cancel, zero_add] using hshift

/-- A diverging stop always eventually passes a prescribed
symbolic depth, even when stopping has plateaus;
Lutz–Mayordomo (2008), equation (4.20). -/
private theorem equalRatioCrossing_exists
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) : ∃ r : ℕ, ell < m (r + 1) := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 hm) (ell + 1))
  exact ⟨N, lt_of_lt_of_le (Nat.lt_succ_self ell)
    (hN (N + 1) (Nat.le_succ N))⟩

/-- The first precision whose next stopping depth exceeds
a symbolic length, a plateau-aware crossing index for
Lutz–Mayordomo (2008), equation (4.20). -/
private def equalRatioCrossing
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) : ℕ :=
  Nat.find (equalRatioCrossing_exists m hm ell)

/-- The crossing index always strictly surpasses the symbolic
length at its next stop; Lutz–Mayordomo (2008), equation (4.20). -/
private theorem equalRatioCrossing_next
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) :
    ell < m (equalRatioCrossing m hm ell + 1) :=
  Nat.find_spec (equalRatioCrossing_exists m hm ell)

/-- Every symbolic length beyond the initial stop is at least
the stop at its plateau-aware crossing index;
Lutz–Mayordomo (2008), equation (4.20). -/
private theorem equalRatioCrossing_previous
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ell : ℕ) (hell : m 0 ≤ ell) :
    m (equalRatioCrossing m hm ell) ≤ ell := by
  classical
  let r := equalRatioCrossing m hm ell
  by_cases hr : r = 0
  · simpa only [r, hr] using hell
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hprev_idx : r - 1 < r := by omega
    have hprev_find :
        r - 1 < Nat.find (equalRatioCrossing_exists m hm ell) := by
      change r - 1 < r
      exact hprev_idx
    have hprev :
        ¬ ell < m ((r - 1) + 1) :=
      Nat.find_min (equalRatioCrossing_exists m hm ell) hprev_find
    have heq : (r - 1) + 1 = r := Nat.sub_add_cancel hrpos
    exact not_lt.mp (by simpa only [heq] using hprev)

/-- Crossing indices tend to infinity despite any plateaus,
as required for all-length comparisons in
Lutz–Mayordomo (2008), equation (4.21). -/
private theorem equalRatioCrossing_tendsto
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hmono : Monotone m) :
    Tendsto (equalRatioCrossing m hm) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  filter_upwards [eventually_ge_atTop (m R)] with ell hell
  by_contra hbad
  have hlt : equalRatioCrossing m hm ell < R :=
    Nat.lt_of_not_ge hbad
  have hnext : equalRatioCrossing m hm ell + 1 ≤ R := hlt
  have hle : m (equalRatioCrossing m hm ell + 1) ≤ m R :=
    hmono hnext
  have hcross := equalRatioCrossing_next m hm ell
  omega

/-- The length immediately after a crossing differs by at
most one bounded stopping gap, as in
Lutz–Mayordomo (2008), equation (4.20). -/
private theorem equalRatioCrossing_gap
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (L : ℕ) (hgap : EqualRatioBoundedGaps m L)
    (ell : ℕ) :
    ell ≤ m (equalRatioCrossing m hm ell) + L := by
  have hcross := equalRatioCrossing_next m hm ell
  have hg := (hgap.2 (equalRatioCrossing m hm ell)).2
  omega

/-- A vanishing additive error does not change the lower
limit of two nonnegative sequences that bound one another
up to that error, Lutz–Mayordomo (2008), equation (4.21). -/
private theorem equalRatio_liminf_close
    (f g e : ℕ → ℝ≥0∞)
    (he : Tendsto e atTop (𝓝 0))
    (hfg : ∀ᶠ r in atTop, f r ≤ g r + e r)
    (hgf : ∀ᶠ r in atTop, g r ≤ f r + e r) :
    liminf f atTop = liminf g atTop := by
  apply le_antisymm
  · calc
      liminf f atTop ≤ liminf (fun r => g r + e r) atTop :=
        Filter.liminf_le_liminf hfg
      _ = liminf g atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero he g
  · calc
      liminf g atTop ≤ liminf (fun r => f r + e r) atTop :=
        Filter.liminf_le_liminf hgf
      _ = liminf f atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero he f

/-- A vanishing additive error likewise preserves the upper
limit; this proof is separate from the lower-limit transfer
in Lutz–Mayordomo (2008), equation (4.21). -/
private theorem equalRatio_limsup_close
    (f g e : ℕ → ℝ≥0∞)
    (he : Tendsto e atTop (𝓝 0))
    (hfg : ∀ᶠ r in atTop, f r ≤ g r + e r)
    (hgf : ∀ᶠ r in atTop, g r ≤ f r + e r) :
    limsup f atTop = limsup g atTop := by
  apply le_antisymm
  · calc
      limsup f atTop ≤ limsup (fun r => g r + e r) atTop :=
        Filter.limsup_le_limsup hfg
          (by isBoundedDefault) (by isBoundedDefault)
      _ = limsup g atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero he g
  · calc
      limsup g atTop ≤ limsup (fun r => f r + e r) atTop :=
        Filter.limsup_le_limsup hgf
          (by isBoundedDefault) (by isBoundedDefault)
      _ = limsup f atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero he f

/-- Uniformly small errors between a sequence and every
crossing interval preserve all-length lower limits;
Lutz–Mayordomo (2008), equation (4.20). -/
theorem equalRatio_liminf_bounded_gap
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (L : ℕ) (hgap : EqualRatioBoundedGaps m L)
    (b e : ℕ → ℝ≥0∞)
    (he : Tendsto e atTop (𝓝 0))
    (hnear : ∀ r ell : ℕ, m r ≤ ell → ell < m (r + 1) →
      b ell ≤ b (m r) + e (m r) ∧
      b (m r) ≤ b ell + e (m r)) :
    liminf (fun r => b (m r)) atTop = liminf b atTop := by
  let cross := equalRatioCrossing m hm
  have hmono : Monotone m := equalRatioBoundedGaps_monotone hgap
  have hcross : Tendsto cross atTop atTop :=
    equalRatioCrossing_tendsto m hm hmono
  have hmc : Tendsto (fun ell => m (cross ell)) atTop atTop :=
    hm.comp hcross
  have herr : Tendsto (fun ell => e (m (cross ell))) atTop (𝓝 0) :=
    he.comp hmc
  have hnear_eventually :
      ∀ᶠ ell : ℕ in atTop,
        b ell ≤ b (m (cross ell)) + e (m (cross ell)) ∧
        b (m (cross ell)) ≤ b ell + e (m (cross ell)) := by
    filter_upwards [eventually_ge_atTop (m 0)] with ell hell
    exact hnear (cross ell) ell
      (equalRatioCrossing_previous m hm ell hell)
      (equalRatioCrossing_next m hm ell)
  apply le_antisymm
  · calc
      liminf (fun r => b (m r)) atTop ≤
          liminf (fun ell => b (m (cross ell))) atTop :=
        hcross.liminf_le_liminf_comp
      _ ≤ liminf (fun ell => b ell + e (m (cross ell))) atTop :=
        Filter.liminf_le_liminf (hnear_eventually.mono fun _ h => h.2)
      _ = liminf b atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero herr b
  · exact hm.liminf_le_liminf_comp

/-- Reindexing by a sequence tending to infinity cannot increase
the upper limit of a nonnegative extended-real sequence.
Lutz–Mayordomo (2008), equation (4.21). -/
private theorem equalRatio_limsup_comp_le
    (u : ℕ → ℝ≥0∞) (v : ℕ → ℕ)
    (hv : Tendsto v atTop atTop) :
    limsup (fun r : ℕ => u (v r)) atTop ≤ limsup u atTop := by
  have h :
      limsup (u ∘ v) atTop ≤ limsup u atTop :=
    hv.limsup_comp_le_limsup (u := u)
      (by isBoundedDefault) (by isBoundedDefault)
  simpa only [Function.comp_def] using h

/-- Uniformly small errors between a sequence and every
crossing interval preserve all-length upper limits, with
plateaus permitted; Lutz–Mayordomo (2008), equation (4.21). -/
theorem equalRatio_limsup_bounded_gap
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (L : ℕ) (hgap : EqualRatioBoundedGaps m L)
    (b e : ℕ → ℝ≥0∞)
    (he : Tendsto e atTop (𝓝 0))
    (hnear : ∀ r ell : ℕ, m r ≤ ell → ell < m (r + 1) →
      b ell ≤ b (m r) + e (m r) ∧
      b (m r) ≤ b ell + e (m r)) :
    limsup (fun r => b (m r)) atTop = limsup b atTop := by
  let cross := equalRatioCrossing m hm
  have hmono : Monotone m := equalRatioBoundedGaps_monotone hgap
  have hcross : Tendsto cross atTop atTop :=
    equalRatioCrossing_tendsto m hm hmono
  have hmc : Tendsto (fun ell => m (cross ell)) atTop atTop :=
    hm.comp hcross
  have herr : Tendsto (fun ell => e (m (cross ell))) atTop (𝓝 0) :=
    he.comp hmc
  have hnear_eventually :
      ∀ᶠ ell : ℕ in atTop,
        b ell ≤ b (m (cross ell)) + e (m (cross ell)) ∧
        b (m (cross ell)) ≤ b ell + e (m (cross ell)) := by
    filter_upwards [eventually_ge_atTop (m 0)] with ell hell
    exact hnear (cross ell) ell
      (equalRatioCrossing_previous m hm ell hell)
      (equalRatioCrossing_next m hm ell)
  apply le_antisymm
  · exact hm.limsup_comp_le_limsup
      (by isBoundedDefault) (by isBoundedDefault)
  · calc
      limsup b atTop ≤
          limsup (fun ell => b (m (cross ell)) + e (m (cross ell))) atTop :=
        Filter.limsup_le_limsup
          (hnear_eventually.mono fun _ h => h.1)
          (by isBoundedDefault) (by isBoundedDefault)
      _ = limsup (fun ell => b (m (cross ell))) atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero herr _
      _ ≤ limsup (fun r => b (m r)) atTop := by
        exact equalRatio_limsup_comp_le
          (fun r : ℕ => b (m r)) cross hcross

/-- An elementary normalized-short-extension estimate:
if a_m is at most C m+C and a_l differs from a_m by K
over a gap of length at most L, the normalized rates
differ by at most (K+2 C L)/m.
Lutz–Mayordomo (2008), equation (4.20). -/
theorem equalRatio_normalized_short_extension
    (u v C K : ℝ) (m ell L : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hm : 1 ≤ m) (hmell : m ≤ ell)
    (hell : ell ≤ m + L)
    (hu : 0 ≤ u)
    (hbound : u ≤ C * (m : ℝ) + C)
    (hnear : |v - u| ≤ K) :
    |v / (ell : ℝ) - u / (m : ℝ)| ≤
      (K + 2 * C * (L : ℝ)) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hℓpos : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hm.trans hmell
  have hml : (m : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hmell
  have hgap : (ell : ℝ) - (m : ℝ) ≤ (L : ℝ) := by
    have hh : (ell : ℝ) ≤ (m : ℝ) + (L : ℝ) := by exact_mod_cast hell
    linarith
  have hgappos : 0 ≤ (ell : ℝ) - (m : ℝ) := by linarith
  have htwoc : u ≤ (2 * C) * (m : ℝ) := by
    have hmone : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hmone)]
  have hvup : v ≤ u + K := by
    have hx := (abs_le.mp hnear).2
    linarith
  have hvdown : u ≤ v + K := by
    have hx := (abs_le.mp hnear).1
    linarith
  have hvm : v * (m : ℝ) ≤ (u + K) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hvup hmpos.le
  have humm : u * (m : ℝ) ≤ u * (ell : ℝ) :=
    mul_le_mul_of_nonneg_left hml hu
  have hkm : K * (m : ℝ) ≤ K * (ell : ℝ) :=
    mul_le_mul_of_nonneg_left hml hK
  have hupscaled :
      v * (m : ℝ) - u * (ell : ℝ) ≤
        (K + 2 * C * (L : ℝ)) * (ell : ℝ) := by
    have haux : 0 ≤ 2 * C * (L : ℝ) * (ell : ℝ) := by positivity
    nlinarith
  have huvm : u * (m : ℝ) ≤ (v + K) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hvdown hmpos.le
  have hgap1 :
      u * ((ell : ℝ) - (m : ℝ)) ≤
        ((2 * C) * (m : ℝ)) * ((ell : ℝ) - (m : ℝ)) :=
    mul_le_mul_of_nonneg_right htwoc hgappos
  have hgap2 :
      ((2 * C) * (m : ℝ)) * ((ell : ℝ) - (m : ℝ)) ≤
        ((2 * C) * (m : ℝ)) * (L : ℝ) :=
    mul_le_mul_of_nonneg_left hgap (by positivity)
  have hgap3 :
      ((2 * C) * (m : ℝ)) * (L : ℝ) ≤
        ((2 * C) * (L : ℝ)) * (ell : ℝ) := by
    have hcoef : 0 ≤ (2 * C) * (L : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hml hcoef]
  have hdownscaled :
      u * (ell : ℝ) - v * (m : ℝ) ≤
        (K + 2 * C * (L : ℝ)) * (ell : ℝ) := by
    nlinarith [huvm, hkm, hgap1, hgap2, hgap3]
  have hscaled :
      |v * (m : ℝ) - u * (ell : ℝ)| ≤
        (K + 2 * C * (L : ℝ)) * (ell : ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith [hupscaled, hdownscaled]
  have hden : 0 < (m : ℝ) * (ell : ℝ) :=
    mul_pos hmpos hℓpos
  have heq :
      v / (ell : ℝ) - u / (m : ℝ) =
        (v * (m : ℝ) - u * (ell : ℝ)) /
          ((m : ℝ) * (ell : ℝ)) := by
    field_simp
  rw [heq, abs_div, abs_of_nonneg hden.le]
  calc
    |v * (m : ℝ) - u * (ell : ℝ)| /
        ((m : ℝ) * (ell : ℝ)) ≤
      ((K + 2 * C * (L : ℝ)) * (ell : ℝ)) /
        ((m : ℝ) * (ell : ℝ)) :=
      div_le_div_of_nonneg_right hscaled hden.le
    _ = (K + 2 * C * (L : ℝ)) / (m : ℝ) := by
      field_simp

/-- A finite linear bound and bounded increments over every
actual stopping gap imply a vanishing additive error between
normalized sampled and all-length values;
Lutz–Mayordomo (2008), equation (4.21). -/
private theorem equalRatio_normalized_gap_bounds
    (m : ℕ → ℕ) (hmpos : ∀ r, 1 ≤ m r)
    (L : ℕ) (a : ℕ → ℝ)
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : ∀ j, 0 ≤ a j)
    (hlin : ∀ j, a j ≤ C * (j : ℝ) + C)
    (hgap : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      ell ≤ m r + L)
    (hinc : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      |a ell - a (m r)| ≤ K) :
    ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      ENNReal.ofReal (a ell / (ell : ℝ)) ≤
          ENNReal.ofReal (a (m r) / (m r : ℝ)) +
            ENNReal.ofReal ((K + 2 * C * (L : ℝ)) / (m r : ℝ)) ∧
      ENNReal.ofReal (a (m r) / (m r : ℝ)) ≤
          ENNReal.ofReal (a ell / (ell : ℝ)) +
            ENNReal.ofReal ((K + 2 * C * (L : ℝ)) / (m r : ℝ)) := by
  intro r ell hmell hnext
  have hshort := equalRatio_normalized_short_extension
    (a (m r)) (a ell) C K (m r) ell L
    hC hK (hmpos r) hmell (hgap r ell hmell hnext)
    (ha (m r)) (hlin (m r)) (hinc r ell hmell hnext)
  have hleft := (abs_le.mp hshort).1
  have hright := (abs_le.mp hshort).2
  have hmreal : (0 : ℝ) < (m r : ℝ) := by exact_mod_cast hmpos r
  have hellreal : (0 : ℝ) < (ell : ℝ) := by
    exact_mod_cast (hmpos r).trans hmell
  have hE : 0 ≤ K + 2 * C * (L : ℝ) := by positivity
  have hterm : 0 ≤ (K + 2 * C * (L : ℝ)) / (m r : ℝ) :=
    div_nonneg hE hmreal.le
  have hmterm : 0 ≤ a (m r) / (m r : ℝ) :=
    div_nonneg (ha (m r)) hmreal.le
  have hellterm : 0 ≤ a ell / (ell : ℝ) :=
    div_nonneg (ha ell) hellreal.le
  constructor
  · calc
      ENNReal.ofReal (a ell / (ell : ℝ)) ≤
          ENNReal.ofReal (a (m r) / (m r : ℝ) +
            (K + 2 * C * (L : ℝ)) / (m r : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := ENNReal.ofReal_add hmterm hterm
  · calc
      ENNReal.ofReal (a (m r) / (m r : ℝ)) ≤
          ENNReal.ofReal (a ell / (ell : ℝ) +
            (K + 2 * C * (L : ℝ)) / (m r : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := ENNReal.ofReal_add hellterm hterm

/-- The lower all-length normalized rate is preserved by
every monotone unbounded bounded-gap stop for a nonnegative
linearly bounded sequence with bounded gap increments;
Lutz–Mayordomo (2008), equation (4.20). -/
theorem equalRatio_liminf_all_lengths
    (m : ℕ → ℕ) (hmpos : ∀ r, 1 ≤ m r)
    (hm : Tendsto m atTop atTop)
    (L : ℕ) (hgap : EqualRatioBoundedGaps m L)
    (a : ℕ → ℝ) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : ∀ j, 0 ≤ a j)
    (hlin : ∀ j, a j ≤ C * (j : ℝ) + C)
    (hinc : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      |a ell - a (m r)| ≤ K) :
    liminf (fun r : ℕ =>
      ENNReal.ofReal (a (m r) / (m r : ℝ))) atTop =
    liminf (fun ell : ℕ =>
      ENNReal.ofReal (a ell / (ell : ℝ))) atTop := by
  have hE : Tendsto
      (fun j : ℕ =>
        ENNReal.ofReal ((K + 2 * C * (L : ℝ)) / (j : ℝ)))
        atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_const_div_atTop_nhds_zero_nat
        (K + 2 * C * (L : ℝ)))
  have hnear := equalRatio_normalized_gap_bounds m hmpos L a C K
    hC hK ha hlin
    (fun r ell hle hlt => le_trans (Nat.le_of_lt hlt) (hgap.2 r).2)
    hinc
  exact equalRatio_liminf_bounded_gap m hm L hgap
    (fun j => ENNReal.ofReal (a j / (j : ℝ)))
    (fun j => ENNReal.ofReal
      ((K + 2 * C * (L : ℝ)) / (j : ℝ)))
    hE hnear

/-- The upper all-length normalized rate is preserved under
the same bounded-gap and bounded-increment hypotheses;
the limsup argument is independent of the liminf argument,
Lutz–Mayordomo (2008), equation (4.21). -/
theorem equalRatio_limsup_all_lengths
    (m : ℕ → ℕ) (hmpos : ∀ r, 1 ≤ m r)
    (hm : Tendsto m atTop atTop)
    (L : ℕ) (hgap : EqualRatioBoundedGaps m L)
    (a : ℕ → ℝ) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : ∀ j, 0 ≤ a j)
    (hlin : ∀ j, a j ≤ C * (j : ℝ) + C)
    (hinc : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      |a ell - a (m r)| ≤ K) :
    limsup (fun r : ℕ =>
      ENNReal.ofReal (a (m r) / (m r : ℝ))) atTop =
    limsup (fun ell : ℕ =>
      ENNReal.ofReal (a ell / (ell : ℝ))) atTop := by
  have hE : Tendsto
      (fun j : ℕ =>
        ENNReal.ofReal ((K + 2 * C * (L : ℝ)) / (j : ℝ)))
        atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_const_div_atTop_nhds_zero_nat
        (K + 2 * C * (L : ℝ)))
  have hnear := equalRatio_normalized_gap_bounds m hmpos L a C K
    hC hK ha hlin
    (fun r ell hle hlt => le_trans (Nat.le_of_lt hlt) (hgap.2 r).2)
    hinc
  exact equalRatio_limsup_bounded_gap m hm L hgap
    (fun j => ENNReal.ofReal (a j / (j : ℝ)))
    (fun j => ENNReal.ofReal
      ((K + 2 * C * (L : ℝ)) / (j : ℝ)))
    hE hnear

/-- At positive dyadic precision, replacing division by
symbolic stopping length with division by precision has
an explicitly vanishing error, using the logarithmic band.
Lutz–Mayordomo (2008), equations (4.19)–(4.21). -/
private theorem equalRatio_precision_rate_bound
    (m : ℕ → ℕ) (hmpos : ∀ r, 1 ≤ m r)
    (scaleLog offset : ℝ)
    (hband : EqualRatioStoppingBand m scaleLog offset)
    (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j, 0 ≤ a j)
    (hlin : ∀ j, a j ≤ C * (j : ℝ) + C)
    (r : ℕ) (hr : 1 ≤ r) :
    0 ≤ a (m r) / (r : ℝ) -
        (1 / scaleLog) * (a (m r) / (m r : ℝ)) ∧
      a (m r) / (r : ℝ) -
        (1 / scaleLog) * (a (m r) / (m r : ℝ)) ≤
          (2 * C * (offset + scaleLog) / scaleLog) / (r : ℝ) := by
  rcases hband with ⟨hscale, hoffset, h⟩
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hmreal : (0 : ℝ) < (m r : ℝ) := by exact_mod_cast hmpos r
  have hnonneg : 0 ≤ a (m r) := ha (m r)
  have hmone : (1 : ℝ) ≤ (m r : ℝ) := by exact_mod_cast hmpos r
  have htwoc : a (m r) ≤ (2 * C) * (m r : ℝ) := by
    nlinarith [hlin (m r), mul_nonneg hC (sub_nonneg.mpr hmone)]
  have hgap0 : 0 ≤ scaleLog * (m r : ℝ) - (r : ℝ) := by
    linarith [(h r).1]
  have hgap1 :
      scaleLog * (m r : ℝ) - (r : ℝ) ≤ offset + scaleLog := by
    linarith [(h r).2]
  have hnum : a (m r) * (scaleLog * (m r : ℝ) - (r : ℝ)) ≤
      (2 * C * (m r : ℝ)) * (offset + scaleLog) := by
    calc
      a (m r) * (scaleLog * (m r : ℝ) - (r : ℝ)) ≤
          (2 * C * (m r : ℝ)) *
            (scaleLog * (m r : ℝ) - (r : ℝ)) :=
        mul_le_mul_of_nonneg_right htwoc hgap0
      _ ≤ (2 * C * (m r : ℝ)) * (offset + scaleLog) :=
        mul_le_mul_of_nonneg_left hgap1 (by positivity)
  have hden :
      0 < scaleLog * (m r : ℝ) * (r : ℝ) := by positivity
  have heq :
      a (m r) / (r : ℝ) -
          (1 / scaleLog) * (a (m r) / (m r : ℝ)) =
        (a (m r) * (scaleLog * (m r : ℝ) - (r : ℝ))) /
          (scaleLog * (m r : ℝ) * (r : ℝ)) := by
    field_simp
  have hmajor :
      ((2 * C * (m r : ℝ)) * (offset + scaleLog)) /
          (scaleLog * (m r : ℝ) * (r : ℝ)) =
        (2 * C * (offset + scaleLog) / scaleLog) / (r : ℝ) := by
    field_simp
  rw [heq]
  constructor
  · exact div_nonneg (mul_nonneg hnonneg hgap0) hden.le
  · calc
      (a (m r) * (scaleLog * (m r : ℝ) - (r : ℝ))) /
          (scaleLog * (m r : ℝ) * (r : ℝ)) ≤
        ((2 * C * (m r : ℝ)) * (offset + scaleLog)) /
          (scaleLog * (m r : ℝ) * (r : ℝ)) :=
        div_le_div_of_nonneg_right hnum hden.le
      _ = _ := hmajor

/-- The fixed positive similarity multiplier is finite as an
extended nonnegative real, so scaling a liminf is legitimate;
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatio_scale_factor_finite {scaleLog : ℝ} :
    ENNReal.ofReal (1 / scaleLog) ≠ ⊤ := by
  simp

/-- The positive similarity multiplier is nonzero in the
extended nonnegative reals, as in the equal-ratio exponent
of Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatio_scale_factor_ne_zero {scaleLog : ℝ}
    (hscale : 0 < scaleLog) :
    ENNReal.ofReal (1 / scaleLog) ≠ 0 := by
  exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hscale)).ne'

/-- Logarithmic stopping transfers the lower normalized
sampled rate to the lower dyadic-precision rate, with the
reciprocal scale multiplier. Lutz–Mayordomo (2008),
equations (4.19)–(4.21). -/
theorem equalRatio_liminf_precision_transfer
    (m : ℕ → ℕ) (hmpos : ∀ r, 1 ≤ m r)
    (scaleLog offset : ℝ)
    (hband : EqualRatioStoppingBand m scaleLog offset)
    (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j, 0 ≤ a j)
    (hlin : ∀ j, a j ≤ C * (j : ℝ) + C) :
    liminf (fun r : ℕ =>
      ENNReal.ofReal (a (m r) / (r : ℝ))) atTop =
      ENNReal.ofReal (1 / scaleLog) *
        liminf (fun r : ℕ =>
          ENNReal.ofReal (a (m r) / (m r : ℝ))) atTop := by
  have hs : 0 < scaleLog := hband.1
  let err : ℕ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal
      ((2 * C * (offset + scaleLog) / scaleLog) / (r : ℝ))
  have herr : Tendsto err atTop (𝓝 0) := by
    change Tendsto (fun r : ℕ =>
      ENNReal.ofReal
        ((2 * C * (offset + scaleLog) / scaleLog) / (r : ℝ)))
      atTop (𝓝 0)
    simpa using ENNReal.tendsto_ofReal
      (tendsto_const_div_atTop_nhds_zero_nat
        (2 * C * (offset + scaleLog) / scaleLog))
  have hnear :
      ∀ᶠ r : ℕ in atTop,
        ENNReal.ofReal (a (m r) / (r : ℝ)) ≤
          ENNReal.ofReal
            ((1 / scaleLog) * (a (m r) / (m r : ℝ))) + err r ∧
        ENNReal.ofReal
            ((1 / scaleLog) * (a (m r) / (m r : ℝ))) ≤
          ENNReal.ofReal (a (m r) / (r : ℝ)) + err r := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    obtain ⟨hnonneg, hupper⟩ :=
      equalRatio_precision_rate_bound m hmpos scaleLog offset
        hband a C hC ha hlin r hr
    have hterm : 0 ≤ (1 / scaleLog) *
        (a (m r) / (m r : ℝ)) := by
      exact mul_nonneg
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hs.le)
        (div_nonneg (ha (m r)) (Nat.cast_nonneg _))
    have herrnonneg :
        0 ≤ (2 * C * (offset + scaleLog) / scaleLog) /
          (r : ℝ) := by
      have hoffset : 0 ≤ offset := hband.2.1
      have hsum : 0 ≤ offset + scaleLog :=
        add_nonneg hoffset hs.le
      have hnum : 0 ≤ 2 * C * (offset + scaleLog) :=
        mul_nonneg
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hsum
      exact div_nonneg (div_nonneg hnum hs.le) (Nat.cast_nonneg _)
    constructor
    · calc
        ENNReal.ofReal (a (m r) / (r : ℝ)) ≤
          ENNReal.ofReal
            ((1 / scaleLog) * (a (m r) / (m r : ℝ)) +
              (2 * C * (offset + scaleLog) / scaleLog) / (r : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := ENNReal.ofReal_add hterm herrnonneg
    · calc
        ENNReal.ofReal
            ((1 / scaleLog) * (a (m r) / (m r : ℝ))) ≤
          ENNReal.ofReal (a (m r) / (r : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hlim := equalRatio_liminf_close
    (fun r => ENNReal.ofReal (a (m r) / (r : ℝ)))
    (fun r => ENNReal.ofReal
      ((1 / scaleLog) * (a (m r) / (m r : ℝ))))
    err herr (hnear.mono fun _ h => h.1)
    (hnear.mono fun _ h => h.2)
  calc
    liminf (fun r : ℕ => ENNReal.ofReal (a (m r) / (r : ℝ))) atTop =
      liminf (fun r : ℕ =>
        ENNReal.ofReal ((1 / scaleLog) *
          (a (m r) / (m r : ℝ)))) atTop := hlim
    _ = liminf (fun r : ℕ =>
        ENNReal.ofReal (1 / scaleLog) *
          ENNReal.ofReal (a (m r) / (m r : ℝ))) atTop := by
          congr 1
          funext r
          exact ENNReal.ofReal_mul (one_div_nonneg.mpr hs.le)
    _ = _ := ENNReal.liminf_const_mul_of_ne_top
      (equalRatio_scale_factor_finite)

/-- Logarithmic stopping independently transfers the upper
normalized rate to the upper dyadic-precision rate;
Lutz–Mayordomo (2008), equations (4.19)–(4.21). -/
theorem equalRatio_limsup_precision_transfer
    (m : ℕ → ℕ) (hmpos : ∀ r, 1 ≤ m r)
    (scaleLog offset : ℝ)
    (hband : EqualRatioStoppingBand m scaleLog offset)
    (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j, 0 ≤ a j)
    (hlin : ∀ j, a j ≤ C * (j : ℝ) + C) :
    limsup (fun r : ℕ =>
      ENNReal.ofReal (a (m r) / (r : ℝ))) atTop =
      ENNReal.ofReal (1 / scaleLog) *
        limsup (fun r : ℕ =>
          ENNReal.ofReal (a (m r) / (m r : ℝ))) atTop := by
  have hs : 0 < scaleLog := hband.1
  let err : ℕ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal
      ((2 * C * (offset + scaleLog) / scaleLog) / (r : ℝ))
  have herr : Tendsto err atTop (𝓝 0) := by
    change Tendsto (fun r : ℕ =>
      ENNReal.ofReal
        ((2 * C * (offset + scaleLog) / scaleLog) / (r : ℝ)))
      atTop (𝓝 0)
    simpa using ENNReal.tendsto_ofReal
      (tendsto_const_div_atTop_nhds_zero_nat
        (2 * C * (offset + scaleLog) / scaleLog))
  have hnear :
      ∀ᶠ r : ℕ in atTop,
        ENNReal.ofReal (a (m r) / (r : ℝ)) ≤
          ENNReal.ofReal
            ((1 / scaleLog) * (a (m r) / (m r : ℝ))) + err r ∧
        ENNReal.ofReal
            ((1 / scaleLog) * (a (m r) / (m r : ℝ))) ≤
          ENNReal.ofReal (a (m r) / (r : ℝ)) + err r := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    obtain ⟨hnonneg, hupper⟩ :=
      equalRatio_precision_rate_bound m hmpos scaleLog offset
        hband a C hC ha hlin r hr
    have hterm : 0 ≤ (1 / scaleLog) *
        (a (m r) / (m r : ℝ)) := by
      exact mul_nonneg
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hs.le)
        (div_nonneg (ha (m r)) (Nat.cast_nonneg _))
    have herrnonneg :
        0 ≤ (2 * C * (offset + scaleLog) / scaleLog) /
          (r : ℝ) := by
      have hoffset : 0 ≤ offset := hband.2.1
      have hsum : 0 ≤ offset + scaleLog :=
        add_nonneg hoffset hs.le
      have hnum : 0 ≤ 2 * C * (offset + scaleLog) :=
        mul_nonneg
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hsum
      exact div_nonneg (div_nonneg hnum hs.le) (Nat.cast_nonneg _)
    constructor
    · calc
        ENNReal.ofReal (a (m r) / (r : ℝ)) ≤
          ENNReal.ofReal
            ((1 / scaleLog) * (a (m r) / (m r : ℝ)) +
              (2 * C * (offset + scaleLog) / scaleLog) / (r : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := ENNReal.ofReal_add hterm herrnonneg
    · calc
        ENNReal.ofReal
            ((1 / scaleLog) * (a (m r) / (m r : ℝ))) ≤
          ENNReal.ofReal (a (m r) / (r : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hlim := equalRatio_limsup_close
    (fun r => ENNReal.ofReal (a (m r) / (r : ℝ)))
    (fun r => ENNReal.ofReal
      ((1 / scaleLog) * (a (m r) / (m r : ℝ))))
    err herr (hnear.mono fun _ h => h.1)
    (hnear.mono fun _ h => h.2)
  calc
    limsup (fun r : ℕ => ENNReal.ofReal (a (m r) / (r : ℝ))) atTop =
      limsup (fun r : ℕ =>
        ENNReal.ofReal ((1 / scaleLog) *
          (a (m r) / (m r : ℝ)))) atTop := hlim
    _ = limsup (fun r : ℕ =>
        ENNReal.ofReal (1 / scaleLog) *
          ENNReal.ofReal (a (m r) / (m r : ℝ))) atTop := by
          congr 1
          funext r
          exact ENNReal.ofReal_mul (one_div_nonneg.mpr hs.le)
    _ = _ := ENNReal.limsup_const_mul_of_ne_top
      (equalRatio_scale_factor_finite)

/-- The full lower stop-to-all-length transfer, with a linear
upper bound and bounded increments over every stopping gap;
the stopping depth may have plateaus.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatio_liminf_stop_transfer
    (m : ℕ → ℕ) (hmpos : ∀ r, 1 ≤ m r)
    (scaleLog offset : ℝ)
    (hband : EqualRatioStoppingBand m scaleLog offset)
    (L : ℕ) (hgap : EqualRatioBoundedGaps m L)
    (a : ℕ → ℝ) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : ∀ j, 0 ≤ a j)
    (hlin : ∀ j, a j ≤ C * (j : ℝ) + C)
    (hinc : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      |a ell - a (m r)| ≤ K) :
    liminf (fun r : ℕ =>
      ENNReal.ofReal (a (m r) / (r : ℝ))) atTop =
      ENNReal.ofReal (1 / scaleLog) *
        liminf (fun ell : ℕ =>
          ENNReal.ofReal (a ell / (ell : ℝ))) atTop := by
  calc
    liminf (fun r : ℕ =>
      ENNReal.ofReal (a (m r) / (r : ℝ))) atTop =
        ENNReal.ofReal (1 / scaleLog) *
          liminf (fun r : ℕ =>
            ENNReal.ofReal (a (m r) / (m r : ℝ))) atTop :=
      equalRatio_liminf_precision_transfer m hmpos
        scaleLog offset hband a C hC ha hlin
    _ = _ := by
      rw [equalRatio_liminf_all_lengths m hmpos
        (equalRatioStoppingBand_tendsto hband)
        L hgap a C K hC hK ha hlin hinc]

/-- The full upper stop-to-all-length transfer follows
independently from the same hypotheses, without requiring
the symbolic rate sequence to converge.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatio_limsup_stop_transfer
    (m : ℕ → ℕ) (hmpos : ∀ r, 1 ≤ m r)
    (scaleLog offset : ℝ)
    (hband : EqualRatioStoppingBand m scaleLog offset)
    (L : ℕ) (hgap : EqualRatioBoundedGaps m L)
    (a : ℕ → ℝ) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ha : ∀ j, 0 ≤ a j)
    (hlin : ∀ j, a j ≤ C * (j : ℝ) + C)
    (hinc : ∀ r ell, m r ≤ ell → ell < m (r + 1) →
      |a ell - a (m r)| ≤ K) :
    limsup (fun r : ℕ =>
      ENNReal.ofReal (a (m r) / (r : ℝ))) atTop =
      ENNReal.ofReal (1 / scaleLog) *
        limsup (fun ell : ℕ =>
          ENNReal.ofReal (a ell / (ell : ℝ))) atTop := by
  calc
    limsup (fun r : ℕ =>
      ENNReal.ofReal (a (m r) / (r : ℝ))) atTop =
        ENNReal.ofReal (1 / scaleLog) *
          limsup (fun r : ℕ =>
            ENNReal.ofReal (a (m r) / (m r : ℝ))) atTop :=
      equalRatio_limsup_precision_transfer m hmpos
        scaleLog offset hband a C hC ha hlin
    _ = _ := by
      rw [equalRatio_limsup_all_lengths m hmpos
        (equalRatioStoppingBand_tendsto hband)
        L hgap a C K hC hK ha hlin hinc]

/-- The compiled factorial stopping construction supplies
one finite gap length with nondecreasing stopped lengths,
for Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioScale_has_bounded_gaps {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ) (hD : 1 ≤ D) :
    ∃ L : ℕ,
      EqualRatioBoundedGaps (equalRatioScale S D hD) L := by
  obtain ⟨L, hL, hg⟩ := equalRatioScale_bounded_gaps S D hD
  exact ⟨L, hL, hg⟩

end

end Kolmogorov.PointToSet
