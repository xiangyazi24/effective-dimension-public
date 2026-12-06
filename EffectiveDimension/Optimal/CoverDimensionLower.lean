/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverSplice
import EffectiveDimension.Optimal.SubstringReveal
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Projections.OptimalHausdorffOracle
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Distance.PinnedTheorem28Limit
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Dimension lower bounds for table splices

The donor bits outside the scheduled copying blocks can be recovered
from the splice prefix by supplying the copied coordinates. The
corresponding complexity estimate loses at most the number of copied
coordinates and a logarithmic description cost. A schedule oracle
makes the block positions available to the decoding procedure.

The extraction and density estimates are explicit hypotheses. The
pointwise comparison below uses oracle monotonicity and a uniform
liminf argument. In the set-level application, positivity of the
resulting stream dimension excludes an eventually-one expansion.
The canonical binary comparison then transfers the stream rate to
the Euclidean point dimension.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemma 18, formula (1), and Theorem 2.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

/-- The binary point represented by a stream, in one-dimensional
Euclidean space. Stull, Lemma 18, binary representation. -/
noncomputable def coverBinaryPoint (w : ℕ → Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  euclideanOne (binaryReal w)

/-- The prefix complexity slope of a binary stream relative to an
oracle. Stull, Section 2.2, effective dimension. -/
noncomputable def coverStreamLowerDimension
    (A : Set ℕ) (w : ℕ → Bool) : ℝ :=
  Filter.liminf
    (fun r : ℕ =>
      (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ))
    atTop

/-- The extraction estimate for a splice: its donor prefix is
described from the splice prefix by supplying the copied positions,
with logarithmic endpoint overhead. The schedule oracle is included
in the advice oracle so that the copying positions can be decoded.
Stull, Lemma 18, formula (1). -/
def CoverSpliceExtraction (s : ℝ) : Prop :=
  ∀ A S own T,
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℕ,
        (oracleComplexity A (binaryPrefix own r) : ℝ) ≤
          (oracleComplexity (oracleJoin A S)
            (binaryPrefix (coverSplice s own T) r) : ℝ) +
          (coverBlockCount s r : ℝ) +
          C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C

/-- The sharp asymptotic density estimate for the copying coordinates.
The parameter s is the retained-density parameter of Stull's schedule.
Stull, Lemma 19, block-ratio estimates. -/
def CoverBlockDensity (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ r : ℕ in atTop,
      (coverBlockCount s r : ℝ) ≤ (1 - s + ε) * (r : ℝ)

/-- A donor has lower effective dimension strictly greater than q
relative to the base oracle joined with the schedule. Stull,
Section 2.2. -/
def CoverDonorDimension
    (A S : Set ℕ) (own : ℕ → Bool) (q : ℝ) : Prop :=
  q < coverStreamLowerDimension (oracleJoin A S) own

/-- The logarithmic quotient with additive constants tends to zero.
Stull, Lemma 19. -/
theorem coverLogarithmicQuotient_tendsto_zero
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

/-- If the extraction estimate and block-density estimate hold, a
donor of lower dimension greater than q gives the splice the lower
dimension q - (1-s), relative to the base oracle joined with the
schedule. Stull, Lemma 18, lower-dimension part of the construction.

The statement is deliberately expressed in binary-prefix complexity.
A translation to staticPointDimensions requires the corresponding
uniform binary-prefix/precision-complexity equivalence for arbitrary
streams, not merely the relative-random special case. -/
theorem coverSplice_lowerDimension_of_extraction
    {s q : ℝ}
    (hextract : CoverSpliceExtraction s)
    (hdensity : CoverBlockDensity s)
    (A S : Set ℕ) (own T : ℕ → Bool)
    (hq : CoverDonorDimension A S own q) :
    q - (1 - s) ≤
      coverStreamLowerDimension (oracleJoin A S)
        (coverSplice s own T) := by
  let J : Set ℕ := oracleJoin A S
  obtain ⟨C, hC, hcost⟩ := hextract A S own T
  obtain ⟨cMono, hMono⟩ :=
    oracle_monotonicity A J (oracle_joins A S)
  have hdonor : q <
      Filter.liminf (fun r : ℕ =>
        (oracleComplexity J (binaryPrefix own r) : ℝ) / (r : ℝ))
          atTop := by
    simpa only [CoverDonorDimension, coverStreamLowerDimension, J] using hq
  have hdonorEvent : ∀ᶠ r : ℕ in atTop,
      q < (oracleComplexity J (binaryPrefix own r) : ℝ) / (r : ℝ) :=
    eventually_lt_of_lt_liminf hdonor (coverStreamRate_isBounded J own)
  have hrate :
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ r : ℕ in atTop,
          (coverBlockCount s r : ℝ) / (r : ℝ) ≤ 1 - s + ε := by
    intro ε hε
    filter_upwards [hdensity ε hε, eventually_ge_atTop (1 : ℕ)]
      with r hr hr0
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
    exact (div_le_iff₀ hrpos).2 hr
  have hlog :
      Tendsto (fun r : ℕ =>
        (C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) / (r : ℝ))
        atTop (𝓝 0) := by
    convert coverLogarithmicQuotient_tendsto_zero C (2 * C) using 1
    funext r
    ring
  have hmonolog :
      Tendsto (fun r : ℕ => (cMono : ℝ) / (r : ℝ))
        atTop (𝓝 0) :=
    Tendsto.const_div_atTop tendsto_natCast_atTop_atTop (cMono : ℝ)
  have htail :
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ r : ℕ in atTop,
          q - (1 - s) - ε <
            (oracleComplexity J (binaryPrefix (coverSplice s own T) r) : ℝ) /
              (r : ℝ) := by
    intro ε hε
    have hδ : 0 < ε / 4 := by linarith
    have hlogEvent : ∀ᶠ r : ℕ in atTop,
        (C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) / (r : ℝ) <
          ε / 4 :=
      (tendsto_order.1 hlog).2 (ε / 4) hδ
    have hmonoEvent : ∀ᶠ r : ℕ in atTop,
        (cMono : ℝ) / (r : ℝ) < ε / 4 :=
      (tendsto_order.1 hmonolog).2 (ε / 4) hδ
    have hEvent :
        ∀ᶠ r : ℕ in atTop,
          q < (oracleComplexity J (binaryPrefix own r) : ℝ) / (r : ℝ) ∧
          (coverBlockCount s r : ℝ) / (r : ℝ) ≤ 1 - s + ε / 4 ∧
          (C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) / (r : ℝ) <
            ε / 4 ∧
          (cMono : ℝ) / (r : ℝ) < ε / 4 ∧
          1 ≤ r :=
      hdonorEvent.and ((hrate (ε / 4) hδ).and
        (hlogEvent.and (hmonoEvent.and (eventually_ge_atTop (1 : ℕ)))))
    refine hEvent.mono ?_
    intro r hAt
    rcases hAt with ⟨hdonorAt, hcountAt, herrorAt, hmonoAt, hr⟩
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hM := hMono (binaryPrefix own r)
    have hMReal :
        (oracleComplexity J (binaryPrefix own r) : ℝ) ≤
          (oracleComplexity A (binaryPrefix own r) : ℝ) +
            (cMono : ℝ) := by
      exact_mod_cast hM
    have hMScaled :
        (oracleComplexity J (binaryPrefix own r) : ℝ) / (r : ℝ) ≤
          (oracleComplexity A (binaryPrefix own r) : ℝ) / (r : ℝ) +
            (cMono : ℝ) / (r : ℝ) := by
      calc
        _ ≤ ((oracleComplexity A (binaryPrefix own r) : ℝ) +
              (cMono : ℝ)) / (r : ℝ) :=
          div_le_div_of_nonneg_right hMReal hrpos.le
        _ = _ := by ring
    have hcostAt := hcost r
    have hcostScaled :
        (oracleComplexity A (binaryPrefix own r) : ℝ) / (r : ℝ) ≤
          (oracleComplexity J
            (binaryPrefix (coverSplice s own T) r) : ℝ) / (r : ℝ) +
          (coverBlockCount s r : ℝ) / (r : ℝ) +
          (C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) / (r : ℝ) := by
      calc
        _ ≤ ((oracleComplexity J
              (binaryPrefix (coverSplice s own T) r) : ℝ) +
              (coverBlockCount s r : ℝ) +
              C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) /
                (r : ℝ) :=
          div_le_div_of_nonneg_right hcostAt hrpos.le
        _ = _ := by ring
    dsimp only [J] at hMScaled hcostScaled hdonorAt ⊢
    linarith only [hε, hdonorAt, hMScaled, hcostScaled,
      hcountAt, herrorAt, hmonoAt]
  change q - (1 - s) ≤ Filter.liminf
    (fun r : ℕ =>
      (oracleComplexity J (binaryPrefix (coverSplice s own T) r) : ℝ) /
        (r : ℝ)) atTop
  apply (le_liminf_iff
    (coverStreamRate_isCobounded J (coverSplice s own T))
    (coverStreamRate_isBounded J (coverSplice s own T))).2
  intro y hy
  have hε : 0 < q - (1 - s) - y := by linarith
  simpa only [sub_sub_cancel_left] using
    (htail (q - (1 - s) - y) hε).mono
      (fun r hr => by
        have heq : q - (1 - s) -
            (q - (1 - s) - y) = y := by ring
        simpa only [heq] using hr)

/-- A family of donors has full Hausdorff dimension in the binary
one-dimensional representation. Stull, Lemma 18 and Theorem 2. -/
structure CoverFullDimensionFamily where
  /-- The family of binary donors. Stull, Lemma 18. -/
  donors : Set (ℕ → Bool)
  /-- The binary images have Hausdorff dimension one. Stull,
  Theorem 2, point-to-set principle. -/
  image_dimension :
    _root_.dimH (coverBinaryPoint '' donors) = 1

private theorem coverOnePrefix_computable :
    Computable (binaryPrefix (fun _ => true)) := by
  have h := Primrec.list_map
    (Primrec.list_range : Primrec (List.range : ℕ → List ℕ))
    (Primrec₂.const true)
  exact h.to_comp.of_eq fun _ => rfl

private theorem coverStream_canonical_of_positiveDimension
    (A : Set ℕ) (w : ℕ → Bool)
    (hpos : 0 < coverStreamLowerDimension A w) :
    HasCanonicalBinaryExpansion w := by
  intro N
  by_contra hnone
  push Not at hnone
  have hall : ∀ i : ℕ, N ≤ i → w i = true := by
    intro i hi
    cases hw : w i with
    | false => exact False.elim (hnone i hi hw)
    | true => rfl
  obtain ⟨C, hC, hbound⟩ :=
    stullCopiedBlock_binaryPrefix_upper A (fun _ => true)
      coverOnePrefix_computable.computableIn
  have hUpperEvent : ∀ᶠ r : ℕ in atTop,
      (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) ≤
        ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) /
          (r : ℝ) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with r hr
    have hNr : N ≤ r := by omega
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (show 0 < r by omega)
    exact div_le_div_of_nonneg_right
      (hbound w N r hNr (fun i hi _ => hall i hi)) hrpos.le
  have hUpperRate : Tendsto (fun r : ℕ =>
      ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) /
        (r : ℝ)) atTop (𝓝 0) := by
    convert coverLogarithmicQuotient_tendsto_zero C ((N : ℝ) + C) using 1
    funext r
    ring
  have hhalf : 0 < coverStreamLowerDimension A w / 2 := by
    positivity
  have hbelow : ∀ᶠ r : ℕ in atTop,
      coverStreamLowerDimension A w / 2 <
        (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) := by
    apply eventually_lt_of_lt_liminf
    · change coverStreamLowerDimension A w / 2 <
        coverStreamLowerDimension A w
      linarith only [hpos]
    · exact coverStreamRate_isBounded A w
  have habove : ∀ᶠ r : ℕ in atTop,
      ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) /
        (r : ℝ) < coverStreamLowerDimension A w / 2 :=
    (tendsto_order.1 hUpperRate).2 _ hhalf
  obtain ⟨r, hbelowAt, haboveAt, hboundAt⟩ :=
    (hbelow.and (habove.and hUpperEvent)).exists
  linarith only [hbelowAt, haboveAt, hboundAt]

private theorem coverStreamLowerDimension_point_lower
    (A B : Set ℕ)
    (hAB : charOracle A ≤ᵀ charOracle B)
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (q : ℝ)
    (hq : q ≤ coverStreamLowerDimension B w) :
    ENNReal.ofReal q ≤
      (staticPointDimensions (euclideanPresentation 1) A
        (coverBinaryPoint w)).1 := by
  obtain ⟨cMono, hMono⟩ :=
    oracle_monotonicity A B hAB
  obtain ⟨C, hC, hCompare⟩ :=
    stullBinaryPrefix_precision_equiv A
  have herror : Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + C + (cMono : ℝ)) /
        (r : ℝ)) atTop (𝓝 0) := by
    convert coverLogarithmicQuotient_tendsto_zero C (C + (cMono : ℝ))
      using 1
    funext r
    ring
  apply pinnedDyadicLowerDimension_of_eventual
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have hqEvent : ∀ᶠ r : ℕ in atTop,
      q - ε / 2 <
        (oracleComplexity B (binaryPrefix w r) : ℝ) / (r : ℝ) := by
    apply eventually_lt_of_lt_liminf
    · exact lt_of_lt_of_le (by linarith : q - ε / 2 < q) hq
    · exact coverStreamRate_isBounded B w
  have herrorEvent : ∀ᶠ r : ℕ in atTop,
      (C * Real.logb 2 ((r : ℝ) + 2) + C + (cMono : ℝ)) /
        (r : ℝ) < ε / 2 :=
    (tendsto_order.1 herror).2 _ hδ
  have hEvent :=
    (hqEvent.and herrorEvent).and (eventually_ge_atTop (1 : ℕ))
  have hpointwise : ∀ᶠ r : ℕ in atTop,
      (q - ε) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) := by
    refine hEvent.mono ?_
    intro r hAt
    rcases hAt with ⟨⟨hqAt, herrAt⟩, hrone⟩
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrone
    have hprefix : (q - ε / 2) * (r : ℝ) <
        (oracleComplexity B (binaryPrefix w r) : ℝ) :=
      (lt_div_iff₀ hrpos).mp hqAt
    have herr : C * Real.logb 2 ((r : ℝ) + 2) +
        C + (cMono : ℝ) < (ε / 2) * (r : ℝ) :=
      (div_lt_iff₀ hrpos).mp herrAt
    have hMonoNat := hMono (binaryPrefix w r)
    have hMonoReal :
        (oracleComplexity B (binaryPrefix w r) : ℝ) ≤
          (oracleComplexity A (binaryPrefix w r) : ℝ) +
            (cMono : ℝ) := by
      exact_mod_cast hMonoNat
    have hBits := (abs_le.mp (hCompare w hw r hrone)).2
    nlinarith only [hprefix, herr, hMonoReal, hBits]
  exact eventually_atTop.1 hpointwise

/-- A set containing one splice of every donor in a full-dimensional
family has Hausdorff dimension at least s, provided the splice
extraction and block-density estimates hold. Stull, Lemma 18 and
Theorem 2.

The pointwise lower bound is required for every base oracle and every
q below one; the point-to-set principle then gives the set lower bound. -/
theorem coverSet_hausdorff_lower
    {s : ℝ} (hs : 0 < s)
    (hextract : CoverSpliceExtraction s)
    (hdensity : CoverBlockDensity s)
    (X : CoverFullDimensionFamily)
    (E : Set (EuclideanSpace ℝ (Fin 1)))
    (hcontains : ∀ own ∈ X.donors, ∃ T : ℕ → Bool,
      coverBinaryPoint (coverSplice s own T) ∈ E)
    (hdonor : ∀ A S q, q < 1 →
      ∃ own ∈ X.donors, CoverDonorDimension A S own q) :
    ENNReal.ofReal s ≤ _root_.dimH E := by
  rw [classicalPointToSet (euclideanPresentation 1) E]
  refine le_iInf fun A => ?_
  apply le_of_forall_lt
  intro z hz
  have hzfinite : z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz.le
  have hzcast : z = ENNReal.ofReal z.toReal :=
    (ENNReal.ofReal_toReal hzfinite).symm
  have hzreal : z.toReal < s := by
    have hz' : ENNReal.ofReal z.toReal < ENNReal.ofReal s := by
      calc
        ENNReal.ofReal z.toReal = z :=
          ENNReal.ofReal_toReal hzfinite
        _ < ENNReal.ofReal s := hz
    exact (ENNReal.ofReal_lt_ofReal_iff hs).mp hz'
  let q : ℝ := 1 - (s - z.toReal) / 2
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hz0 : 0 ≤ z.toReal := ENNReal.toReal_nonneg
  have hqpos : 1 - s < q := by dsimp only [q]; linarith
  have hzq : z.toReal < q - (1 - s) := by
    dsimp only [q]
    linarith only [hzreal]
  obtain ⟨own, hown, hqDonor⟩ :=
    hdonor A (∅ : Set ℕ) q hq1
  obtain ⟨T, hT⟩ := hcontains own hown
  have hLow := coverSplice_lowerDimension_of_extraction
    hextract hdensity A (∅ : Set ℕ) own T hqDonor
  have hPositive :
      0 < coverStreamLowerDimension (oracleJoin A (∅ : Set ℕ))
        (coverSplice s own T) := by
    have hp : 0 < q - (1 - s) := sub_pos.mpr hqpos
    exact hp.trans_le hLow
  have hCanonical :=
    coverStream_canonical_of_positiveDimension
      (oracleJoin A (∅ : Set ℕ)) (coverSplice s own T)
      hPositive
  have hPoint :=
    coverStreamLowerDimension_point_lower
      A (oracleJoin A (∅ : Set ℕ))
      (oracle_joins A (∅ : Set ℕ))
      (coverSplice s own T) hCanonical (q - (1 - s)) hLow
  have hSup :
      ENNReal.ofReal (q - (1 - s)) ≤
        (⨆ x ∈ E,
          (staticPointDimensions (euclideanPresentation 1) A x).1) :=
    hPoint.trans (le_iSup_of_le (coverBinaryPoint (coverSplice s own T))
      (le_iSup_of_le hT le_rfl))
  rw [hzcast]
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hqpos)).mpr hzq)
    hSup

end Kolmogorov.PointToSet
