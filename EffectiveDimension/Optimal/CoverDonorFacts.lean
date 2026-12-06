/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverDimensionLower
import EffectiveDimension.Optimal.CHNonoptimalSet
import EffectiveDimension.Optimal.CHNonoptimalSetDimension
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Projections.OptimalHausdorffOracle
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Donor families of full Hausdorff dimension

A family of binary streams whose represented points have Hausdorff
dimension one is uncountable. The point-to-set principle supplies
high point-dimension donors relative to each fixed oracle. The
binary-prefix/precision comparison transfers a strict point-dimension
bound to a strict stream-dimension bound. Initial segments of the
initial ordinal have smaller cardinality than the donor family.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18 and Theorem 2.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

/-- A full-dimensional family of binary streams is uncountable.
Stull, Lemma 18, donor-family cardinality. -/
theorem coverFamily_uncountable (X : CoverFullDimensionFamily) :
    Cardinal.aleph0 < Cardinal.mk X.donors := by
  by_contra h
  have hle : Cardinal.mk X.donors ≤ Cardinal.aleph0 := le_of_not_gt h
  have hcount : X.donors.Countable :=
    (Cardinal.mk_le_aleph0_iff).1 hle
  have himage : (coverBinaryPoint '' X.donors).Countable :=
    hcount.image coverBinaryPoint
  have hzero : _root_.dimH (coverBinaryPoint '' X.donors) = 0 :=
    _root_.dimH_countable himage
  rw [X.image_dimension] at hzero
  norm_num at hzero

private theorem coverDonorLogarithmicQuotient_tendsto_zero
    (c d : ℝ) :
    Tendsto (fun r : ℕ =>
      (c * Real.logb 2 ((r : ℝ) + 2) + d) / (r : ℝ))
      atTop (𝓝 0) := by
  have hlog := stullCopiedBlock_logarithm_tendsto_zero.const_mul c
  have hconst : Tendsto (fun r : ℕ => d / (r : ℝ))
      atTop (𝓝 0) :=
    Tendsto.const_div_atTop tendsto_natCast_atTop_atTop d
  have hsum := hlog.add hconst
  have hzero : c * (0 : ℝ) + 0 = 0 := by ring
  rw [hzero] at hsum
  convert hsum using 1
  funext r
  ring

private theorem coverStreamRate_nonneg
    (A : Set ℕ) (w : ℕ → Bool) (r : ℕ) :
    0 ≤ (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) := by
  positivity

private theorem coverStreamRate_eventually_bounded
    (A : Set ℕ) (w : ℕ → Bool) :
    ∀ᶠ r : ℕ in atTop,
      (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) ≤ 3 := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_length_add_log A
  have hlog := stullCopiedBlock_logarithm_tendsto_zero.const_mul (2 : ℝ)
  have hlogEvent : ∀ᶠ r : ℕ in atTop,
      2 * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) < 1 :=
    (tendsto_order.1 hlog).2 1 (by norm_num)
  have hconst : Tendsto (fun r : ℕ => c / (r : ℝ))
      atTop (𝓝 0) :=
    Tendsto.const_div_atTop tendsto_natCast_atTop_atTop c
  have hconstEvent : ∀ᶠ r : ℕ in atTop, c / (r : ℝ) < 1 :=
    (tendsto_order.1 hconst).2 1 (by norm_num)
  filter_upwards [hlogEvent, hconstEvent,
    eventually_ge_atTop (1 : ℕ)] with r hlogr hcr hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hword := hc (binaryPrefix w r)
  rw [binaryPrefix_length] at hword
  have hdiv := div_le_div_of_nonneg_right hword hrpos.le
  simp only [add_div] at hdiv
  have hself : (r : ℝ) / (r : ℝ) = 1 :=
    div_self hrpos.ne'
  rw [hself] at hdiv
  have hlogMono :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hscale :
      2 * Real.logb 2 ((r : ℝ) + 1) / (r : ℝ) ≤
        2 * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) := by
    calc
      _ ≤ 2 * Real.logb 2 ((r : ℝ) + 2) / (r : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogMono
            (by norm_num : (0 : ℝ) ≤ 2)) hrpos.le
      _ = _ := by ring
  linarith only [hdiv, hscale, hlogr, hcr]

private theorem coverStreamRate_isCobounded
    (A : Set ℕ) (w : ℕ → Bool) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun r : ℕ =>
        (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ)) := by
  change ∃ b : ℝ, ∀ a : ℝ,
    (∀ᶠ r : ℕ in atTop,
      (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) ≥ a) →
        b ≥ a
  refine ⟨3, ?_⟩
  intro a ha
  obtain ⟨r, hr, ha'⟩ :=
    ((coverStreamRate_eventually_bounded A w).and ha).exists
  exact ha'.trans hr

private theorem coverStreamRate_isBounded
    (A : Set ℕ) (w : ℕ → Bool) :
    Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun r : ℕ =>
        (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ)) := by
  exact isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (coverStreamRate_nonneg A w))

/-- A canonical binary stream whose point has dimension above q
has stream lower dimension above q. Stull, Lemma 18, formula (1),
and Theorem 2. -/
private theorem coverPointDimension_lt_streamDimension
    (A : Set ℕ) (w : ℕ → Bool)
    (hw : HasCanonicalBinaryExpansion w) (q : ℝ)
    (hpoint : ENNReal.ofReal q <
      (staticPointDimensions (euclideanPresentation 1) A
        (coverBinaryPoint w)).1) :
    q < coverStreamLowerDimension A w := by
  obtain ⟨C, hC, hCompare⟩ := stullBinaryPrefix_precision_equiv A
  have hscale :
      (staticPointDimensions (euclideanPresentation 1) A
        (coverBinaryPoint w)).1 =
      liminf
        (fun r : ℕ => normalizedPrecisionComplexity
          (euclideanPresentation 1) A (coverBinaryPoint w)
          (dyadicRadius r)) atTop :=
    dimension_along_scales
      (euclideanPresentation 1) A (coverBinaryPoint w)
      dyadicRadius dyadicRadius_pos
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  have hpointRate :
      ENNReal.ofReal q <
        liminf
          (fun r : ℕ => normalizedPrecisionComplexity
            (euclideanPresentation 1) A (coverBinaryPoint w)
            (dyadicRadius r)) atTop := by
    rw [← hscale]
    exact hpoint
  obtain ⟨z, hqz, hzlim⟩ := exists_between hpointRate
  have hzfinite : z ≠ ⊤ := ne_top_of_lt hzlim
  let q' : ℝ := z.toReal
  have hzreal : ENNReal.ofReal q' = z :=
    ENNReal.ofReal_toReal hzfinite
  have hq'pair : q < q' ∧ 0 < q' := by
    rw [← hzreal] at hqz
    exact (ENNReal.ofReal_lt_ofReal_iff').mp hqz
  have hzlimReal :
      ENNReal.ofReal q' <
        liminf
          (fun r : ℕ => normalizedPrecisionComplexity
            (euclideanPresentation 1) A (coverBinaryPoint w)
            (dyadicRadius r)) atTop := by
    simpa only [hzreal] using hzlim
  have hF : ∀ᶠ r : ℕ in atTop,
      ENNReal.ofReal q' <
        normalizedPrecisionComplexity
          (euclideanPresentation 1) A (coverBinaryPoint w)
          (dyadicRadius r) :=
    eventually_lt_of_lt_liminf hzlimReal (by isBoundedDefault)
  have hprecision : ∀ᶠ r : ℕ in atTop,
      q' <
        (precisionComplexityNat (euclideanPresentation 1) A
          (coverBinaryPoint w) (dyadicRadius r) : ℝ) / (r : ℝ) := by
    filter_upwards [hF, eventually_ge_atTop (1 : ℕ)] with r hFr hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      (euclideanPresentation 1) A (coverBinaryPoint w) r hr] at hFr
    exact (ENNReal.ofReal_lt_ofReal_iff').mp hFr |>.1
  have herror :
      Tendsto (fun r : ℕ =>
        (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ))
        atTop (𝓝 0) :=
    coverDonorLogarithmicQuotient_tendsto_zero C C
  let ε : ℝ := (q' - q) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith only [hq'pair.1]
  have herrorEvent : ∀ᶠ r : ℕ in atTop,
      (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) < ε :=
    (tendsto_order.1 herror).2 ε hε
  have hstream : ∀ᶠ r : ℕ in atTop,
      q + ε <
        (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) := by
    filter_upwards [hprecision, herrorEvent,
      eventually_ge_atTop (1 : ℕ)] with r hp he hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hcmp : -(C * Real.logb 2 ((r : ℝ) + 2) + C) ≤
        (oracleComplexity A (binaryPrefix w r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 1) A
            (coverBinaryPoint w) (dyadicRadius r) : ℝ) :=
      (abs_le.mp (hCompare w hw r hr)).1
    have hcmpScaled :
        (precisionComplexityNat (euclideanPresentation 1) A
          (coverBinaryPoint w) (dyadicRadius r) : ℝ) / (r : ℝ) -
          (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) ≤
        (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) := by
      calc
        _ = ((precisionComplexityNat (euclideanPresentation 1) A
              (coverBinaryPoint w) (dyadicRadius r) : ℝ) -
              (C * Real.logb 2 ((r : ℝ) + 2) + C)) / (r : ℝ) := by
                ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (by linarith only [hcmp]) hrpos.le
    have hstrict :
        q + ε <
          (precisionComplexityNat (euclideanPresentation 1) A
            (coverBinaryPoint w) (dyadicRadius r) : ℝ) / (r : ℝ) -
            (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) := by
      have hgap : q + ε = q' - ε := by
        dsimp only [ε]
        ring
      rw [hgap]
      linarith only [hp, he]
    exact hstrict.trans_le hcmpScaled
  have hlim : q + ε ≤
      Filter.liminf
        (fun r : ℕ =>
          (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ))
        atTop := by
    apply (le_liminf_iff'
      (coverStreamRate_isCobounded A w)
      (coverStreamRate_isBounded A w)).2
    intro y hy
    filter_upwards [hstream] with r hr
    exact le_of_lt (hy.trans hr)
  change q < Filter.liminf
    (fun r : ℕ =>
      (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ))
    atTop
  exact lt_of_lt_of_le (by dsimp only [ε]; linarith only [hq'pair.1]) hlim

private theorem coverNoncanonical_countable :
    {w : ℕ → Bool | ¬ HasCanonicalBinaryExpansion w}.Countable := by
  classical
  have htail (N : ℕ) :
      {w : ℕ → Bool | ∀ i, N ≤ i → w i = true}.Countable := by
    let extend : (Fin N → Bool) → (ℕ → Bool) :=
      fun p i => if h : i < N then p ⟨i, h⟩ else true
    have hsubset :
        {w : ℕ → Bool | ∀ i, N ≤ i → w i = true} ⊆
          Set.range extend := by
      intro w hw
      refine ⟨(fun i : Fin N => w i), ?_⟩
      funext i
      by_cases hi : i < N
      · simp [extend, hi]
      · simp [extend, hi, hw i (Nat.le_of_not_gt hi)]
    exact (Set.finite_range extend).countable.mono hsubset
  apply (Set.countable_iUnion htail).mono
  intro w hw
  change ¬ ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ w i = false at hw
  push Not at hw
  obtain ⟨N, hN⟩ := hw
  refine Set.mem_iUnion.mpr ⟨N, ?_⟩
  intro i hi
  cases hwi : w i with
  | false => exact False.elim (hN i hi hwi)
  | true => rfl

/-- Every full-dimensional donor family contains a donor with lower
stream dimension above q for each q below one, relative to any fixed
base and schedule oracles. Stull, Lemma 18 and Theorem 2. -/
theorem coverFamily_exists_dimension_donor
    (X : CoverFullDimensionFamily) (A S : Set ℕ) (q : ℝ)
    (hq : q < 1) :
    ∃ own, own ∈ X.donors ∧ CoverDonorDimension A S own q := by
  let B : Set ℕ := oracleJoin A S
  let E : Set (EuclideanSpace ℝ (Fin 1)) :=
    coverBinaryPoint '' {w : ℕ → Bool |
      w ∈ X.donors ∧ HasCanonicalBinaryExpansion w}
  let F : Set (EuclideanSpace ℝ (Fin 1)) :=
    coverBinaryPoint '' {w : ℕ → Bool |
      w ∈ X.donors ∧ ¬ HasCanonicalBinaryExpansion w}
  have hBadStream :
      {w : ℕ → Bool |
        w ∈ X.donors ∧ ¬ HasCanonicalBinaryExpansion w}.Countable := by
    apply coverNoncanonical_countable.mono
    intro w hw
    exact hw.2
  have hBad : F.Countable := hBadStream.image coverBinaryPoint
  have hsplit :
      X.donors =
        {w : ℕ → Bool |
          w ∈ X.donors ∧ HasCanonicalBinaryExpansion w} ∪
        {w : ℕ → Bool |
          w ∈ X.donors ∧ ¬ HasCanonicalBinaryExpansion w} := by
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hImageSplit : coverBinaryPoint '' X.donors = E ∪ F := by
    change coverBinaryPoint '' X.donors =
      (coverBinaryPoint '' {w : ℕ → Bool |
        w ∈ X.donors ∧ HasCanonicalBinaryExpansion w}) ∪
      (coverBinaryPoint '' {w : ℕ → Bool |
        w ∈ X.donors ∧ ¬ HasCanonicalBinaryExpansion w})
    rw [← Set.image_union, ← hsplit]
  have hdim : _root_.dimH E = 1 := by
    have hfull := X.image_dimension
    rw [hImageSplit, _root_.dimH_union,
      _root_.dimH_countable hBad] at hfull
    have hmax : max (_root_.dimH E) (0 : ℝ≥0∞) =
        _root_.dimH E := max_eq_left bot_le
    exact hmax.symm.trans hfull
  have hsup := hausdorffLeSupPointDimension
    (euclideanPresentation 1) E B
  have hsup' : (1 : ENNReal) ≤
      ⨆ x ∈ E,
        (staticPointDimensions (euclideanPresentation 1) B x).1 := by
    rw [← hdim]
    exact hsup
  have hqenn : ENNReal.ofReal q < 1 := by
    exact ENNReal.ofReal_lt_one.mpr hq
  have hex : ∃ x ∈ E,
      ENNReal.ofReal q <
        (staticPointDimensions (euclideanPresentation 1) B x).1 := by
    by_contra hn
    push Not at hn
    have hle : (⨆ x ∈ E,
        (staticPointDimensions (euclideanPresentation 1) B x).1) ≤
        ENNReal.ofReal q := by
      refine iSup_le fun x => iSup_le fun hx => ?_
      exact hn x hx
    exact (not_le_of_gt (lt_of_lt_of_le hqenn hsup')) hle
  obtain ⟨x, hxE, hxpoint⟩ := hex
  obtain ⟨own, ⟨hown, hcanonical⟩, rfl⟩ := hxE
  have hstream := coverPointDimension_lt_streamDimension B own
    hcanonical q hxpoint
  refine ⟨own, hown, ?_⟩
  change q < coverStreamLowerDimension (oracleJoin A S) own
  simpa only [B] using hstream

/-- The set of predecessors of an element of an ordinal-indexed donor
family has cardinality strictly smaller than the donor family.
Stull, Lemma 18, predecessor cardinality. -/
theorem coverFamily_predecessors_small
    {X : CoverFullDimensionFamily}
    (e : X.donors ≃ (Cardinal.ord (Cardinal.mk X.donors)).ToType)
    (d : X.donors) :
    Cardinal.mk {d' : X.donors // e d' < e d} <
      Cardinal.mk X.donors := by
  let f : {d' : X.donors // e d' < e d} → Set.Iio (e d) :=
    fun d' => ⟨e d'.1, d'.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact e.injective (congrArg Subtype.val hab)
    · intro y
      refine ⟨⟨e.symm y.1, ?_⟩, ?_⟩
      · simpa only [Set.mem_Iio, e.apply_symm_apply] using y.property
      · apply Subtype.ext
        simp [f]
  calc
    Cardinal.mk {d' : X.donors // e d' < e d} =
        Cardinal.mk (Set.Iio (e d)) :=
      Cardinal.mk_congr (Equiv.ofBijective f hf)
    _ < Cardinal.mk X.donors := by
      simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt (e d) (by simp)

end Kolmogorov.PointToSet
