/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialFrostmanPairs
import EffectiveDimension.Projections.LineInformationInequalities
import EffectiveDimension.Projections.OracleLSCCoding
import EffectiveDimension.Distance.CompactPointToSet
import EffectiveDimension.Distance.OSWCor221Paper
import EffectiveDimension.Distance.FiedlerStull2408Theorem44
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import EffectiveDimension.Distance.StullPinnedMeasureDeficit
import EffectiveDimension.Distance.PinnedRadialOracle
import EffectiveDimension.Projections.RationalDisplacementNormalization
import EffectiveDimension.Oracle.ShortestProgram
import EffectiveDimension.Euclidean.PointChainRule
import Mathlib.Analysis.Convex.Topology
namespace Kolmogorov.PointToSet
open Kolmogorov ComputableReals MeasureTheory Set Filter
open scoped ENNReal NNReal Computability Topology BigOperators
noncomputable section
/-- The ball-growth premise in Csörnyei–Stull, Lemma 4.1, permits exponent zero as printed; the positive-exponent Frostman structure is not applicable to this endpoint case. -/
def CSNonnegativeFrostman (μ : Measure PlanePoint) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ C : ℝ, 0 < C ∧
    ∀ z : PlanePoint, ∀ r : ℝ, 0 < r →
      μ (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ d)
/-- Uniform oracle-computability of the real shadows of masses of ambient half-open dyadic cells, indexed by scale and cell word (Csörnyei–Stull, §2.2). For finite measures, as in the probability and subprobability applications here, every cell mass is finite and `toReal` records it. For arbitrary extended-valued measures `toReal` sends infinity to zero, so this is not a name for infinite cell masses. Non-cell words have mass zero; the half-open boundary convention is the one used by `planeGridCode`. -/
def CSDyadicMeasureComputable (A : Set ℕ) (μ : Measure PlanePoint) : Prop :=
  IsComputableRealFamilyIn A (fun p : ℕ × BitString =>
    (μ {z : PlanePoint | planeGridCode z p.1 = p.2}).toReal)
/-- The Lemma 4.1 hypothesis package under the conventions made explicit here. Effective compactness is represented by finite rational open-ball covers, rather than the paper's finite open dyadic-cube covers. Measure computability uses the uniform cell-and-accuracy reading of §2.2, which is not stated with that uniformity explicitly in the paper. Critical Frostman exponents and full supports are retained. -/
structure CSRadialPrintedHypotheses (A : Set ℕ) (X Y : Set PlanePoint) (μ ν : Measure PlanePoint) (σX σY : ℝ) : Prop where
  compactX : EffectivelyCompactIn 2 A X
  compactY : EffectivelyCompactIn 2 A Y
  probX : IsProbabilityMeasure μ
  probY : IsProbabilityMeasure ν
  supportX : μ.support = X
  supportY : ν.support = Y
  rateX : σX < (dimH X).toReal
  rateY : σY < (dimH Y).toReal
  frostmanX : CSNonnegativeFrostman μ (dimH X).toReal
  frostmanY : CSNonnegativeFrostman ν (dimH Y).toReal
  computableX : CSDyadicMeasureComputable A μ
  computableY : CSDyadicMeasureComputable A ν
  lineProduct : ∀ L : Set PlanePoint, IsPlaneAffineLine L →
    μ L * ν L < 1
/-- Conditions (C1)–(C3) of Csörnyei–Stull, §4, with the radial map defined only away from the pin. -/
def CSRadialGoodPair (A : Set ℕ) (σX σY : ℝ) (x y : PlanePoint) : Prop :=
  x ≠ y ∧
  σX < ((staticPointDimensions (euclideanPresentation 2) A x).1).toReal ∧
  σY < ((staticPointDimensions (euclideanPresentation 2) A y).1).toReal ∧
  0 < (staticPointDimensions (euclideanPresentation 2) (oracleJoin A (pointOracle x)) (pinnedRadialDirection x y)).1 ∧
  OracleRetention A (oracleJoin A (pointOracle x)) y
/-- The repository's bounded graph-chart representation of the joining line, with positive lower effective dimension of its parameters. This is the joining-line conclusion used in §4 and Theorem 4.3, not the quantitative radial-direction assertion of Remark 4.2. -/
def CSPositiveJoiningLine (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∃ t : Bool, (radialChartPoint t y) 0 ≠ (radialChartPoint t x) 0 ∧
    |radialChartSlope t x y| ≤ 1 ∧
    0 < (staticPointDimensions (euclideanPresentation 2) (oracleJoin A (pointOracle x)) (radialJoiningParameters t x y)).1
/-- The dimension-of-good-pins conclusion of Csörnyei–Stull, Lemma 4.1, under the effective-cover and uniform dyadic-mass conventions declared in `CSRadialPrintedHypotheses`. The quantifier order and strict dimension comparison are the paper's; the hypothesis package is not an unqualified literal transcription. -/
def CsornyeiStullLemmaFourOnePrinted : Prop :=
  ∀ (A : Set ℕ) (X Y : Set PlanePoint) (μ ν : Measure PlanePoint) (σX σY : ℝ),
    CSRadialPrintedHypotheses A X Y μ ν σX σY →
    σX < (dimH {x ∈ X | ∃ y ∈ Y,
      CSRadialGoodPair A σX σY x y}).toReal
private abbrev CSCellTag := ℕ × BitString
private def csCellMass (μ : Measure PlanePoint) (p : CSCellTag) : ℝ≥0∞ :=
  μ {z : PlanePoint | planeGridCode z p.1 = p.2}
private def csCellWeight (μ : Measure PlanePoint) (p : CSCellTag) : ℝ :=
  (csCellMass μ p).toReal * (2 : ℝ)⁻¹ ^ pinnedMeasureScale p.1
private theorem csScale_computable : Computable pinnedMeasureScale :=
  Primrec.nat_mul.to_comp.comp (Computable.const 2) (clogTwo_computable.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)))
private theorem csPowTwo_computable : Computable (fun n : ℕ => (2 : ℚ)^n) := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (computable_natCastRat.comp (hp.comp (Primrec.const 2) Primrec.id).to_comp).of_eq fun n => by simp
private theorem csCellWeight_lsc {A : Set ℕ} {μ : Measure PlanePoint} (hcomp : CSDyadicMeasureComputable A μ) :
    IsLowerSemicomputableIn A (csCellWeight μ) := by
  have hm : IsLowerSemicomputableIn A (fun p : CSCellTag => (csCellMass μ p).toReal) := birkhoff_computableIn_gt A _ hcomp
  let input (p : CSCellTag × ℚ) : CSCellTag × ℚ := (p.1, p.2 * (2 : ℚ)^pinnedMeasureScale p.1.1)
  have hc : Computable input :=
    Computable.fst.pair (computable₂_ratMul.comp Computable.snd (csPowTwo_computable.comp
        (csScale_computable.comp (Computable.fst.comp Computable.fst))))
  have hcut := IsREIn.comp hm (hc.computableIn (O := {charOracle A}))
  change IsREIn A (fun p : CSCellTag × ℚ => (p.2 : ℝ) < csCellWeight μ p.1)
  have heq : (fun p : CSCellTag × ℚ => (p.2 : ℝ) < csCellWeight μ p.1) =
      (fun p => ((input p).2 : ℝ) < (csCellMass μ (input p).1).toReal) := by
    funext p
    apply propext
    change (p.2 : ℝ) < csCellWeight μ p.1 ↔ ((p.2 * (2 : ℚ)^pinnedMeasureScale p.1.1 : ℚ) : ℝ) < (csCellMass μ p.1).toReal
    rw [csCellWeight, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, inv_pow, ← div_eq_mul_inv]
    exact lt_div_iff₀ (by positivity)
  rw [heq]
  exact hcut
private theorem csCellWeight_summable (μ : Measure PlanePoint) (hμ : μ univ ≤ 1) : Summable (csCellWeight μ) := by
  let w (p : CSCellTag) := csCellMass μ p * (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale p.1
  have hw : (∑' p, w p) < ⊤ := by
    rw [ENNReal.tsum_prod']
    calc
      _ ≤ ∑' r : ℕ, (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r := by
        apply ENNReal.tsum_le_tsum
        intro r
        change (∑' a : BitString, csCellMass μ (r,a) * (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r) ≤ _
        rw [ENNReal.tsum_mul_right]
        have hrow : (∑' a : BitString, csCellMass μ (r,a)) ≤ 1 := by
          simpa only [csCellMass, planeGridCode, pinnedGridCode_tsum_fibers] using hμ
        simpa only [one_mul] using mul_le_mul_left hrow ((2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r)
      _ < ⊤ := pinnedMeasureScale_mass
  refine (ENNReal.summable_toReal hw.ne).congr ?_
  intro p
  simp [w, csCellWeight, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
private def csCellWordOfCode (w : BitString) : BitString :=
  ((Encodable.decode (α := CSCellTag) (decodeBits w)).getD (0, [])).2
private theorem csCellWordOfCode_computable : Computable csCellWordOfCode :=
  Computable.snd.comp (Computable.option_getD (Computable.decode.comp decodeBits_computable)
      (Computable.const ((0, []) : CSCellTag)))
private theorem csCellMass_weights (A : Set ℕ) (μ : Measure PlanePoint)
    (hμ : μ univ ≤ 1) (hcomp : CSDyadicMeasureComputable A μ) :
    ∃ b : ℕ, ∀ r w, csCellMass μ (r,w) ≤ (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - (pinnedMeasureScale r + b)) := by
  obtain ⟨c, hc⟩ := oracle_coding_of_lsc A (csCellWeight μ) (fun _ => by
    unfold csCellWeight; positivity) (csCellWeight_lsc hcomp) (csCellWeight_summable μ hμ)
  obtain ⟨d, hd⟩ := oracle_output_map_le A _ csCellWordOfCode_computable
  refine ⟨c+d, fun r w => ?_⟩
  let p : CSCellTag := (r,w)
  let B := csCellMass μ p
  let k := oracleComplexity A w
  let L := pinnedMeasureScale r
  let pad := L + (c+d)
  change B ≤ (2 : ℝ≥0∞)⁻¹ ^ (k-pad)
  have hB1 : B ≤ 1 := (measure_mono (subset_univ _)).trans hμ
  by_cases hB : B = 0
  · simp [hB]
  by_cases hk : k ≤ pad
  · simpa only [Nat.sub_eq_zero_of_le hk, pow_zero] using hB1
  have hBf : B ≠ ⊤ := ne_of_lt (hB1.trans_lt (by simp))
  have hBr : 0 < B.toReal := ENNReal.toReal_pos hB hBf
  have hp : 0 < csCellWeight μ p := mul_pos hBr (by positivity)
  have hcode : csCellWordOfCode (natBits (Encodable.encode p)) = w := by
    unfold csCellWordOfCode
    rw [show decodeBits (natBits (Encodable.encode p)) = Encodable.encode p from
      decodeBits_natBits _, Encodable.encodek]
    rfl
  have hD := hd (natBits (Encodable.encode p)) []
  change oracleComplexity A (csCellWordOfCode (natBits (Encodable.encode p))) ≤
    oracleComplexity A (natBits (Encodable.encode p)) + d at hD
  rw [hcode] at hD
  have hKr : (k : ℝ) - (pad : ℝ) ≤ Real.logb 2 B.toReal⁻¹ := by
    have h := hc p hp
    change (oracleComplexity A (natBits (Encodable.encode p)) : ℝ) ≤
      Real.logb 2 (B.toReal * (2 : ℝ)⁻¹ ^ L)⁻¹ + c at h
    rw [Real.logb_inv, Real.logb_mul hBr.ne' (by positivity),
      Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at h
    rw [Real.logb_inv]
    have hcast : (k : ℝ) ≤ (oracleComplexity A (natBits (Encodable.encode p)) : ℝ) + d := by
      exact_mod_cast hD
    dsimp only [pad]
    push_cast
    linarith only [h, hcast]
  have hlog : ((k-pad : ℕ) : ℝ) ≤ Real.logb 2 B.toReal⁻¹ := by
    rw [Nat.cast_sub (le_of_lt (lt_of_not_ge hk))]
    exact hKr
  have hpow := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hBr)).mp hlog
  rw [Real.rpow_natCast] at hpow
  have hreal := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k-pad)) hpow
  rw [inv_inv, ← inv_pow] at hreal
  have h := ENNReal.ofReal_le_ofReal hreal
  simpa only [ENNReal.ofReal_toReal hBf,
    ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2⁻¹ by positivity),
    ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num),
    ENNReal.ofReal_ofNat] using h
/-- Fixed-oracle retention from the uniform dyadic measure computability hypothesis of Csörnyei–Stull, §2.2 and (9). -/
theorem cs_dyadicMeasure_retention_ae (A J : Set ℕ) (μ : Measure PlanePoint)
    (hμ : μ univ ≤ 1) (hcomp : CSDyadicMeasureComputable A μ) :
    ∀ᵐ y ∂μ, OracleRetention A J y := by
  obtain ⟨b, hb⟩ := csCellMass_weights A μ hμ hcomp
  refine oracleRetention_ae_of_gridWeights μ A J (fun r => pinnedMeasureScale r + b) pinnedMeasureScale
    (fun r w => hb r w) pinnedMeasureScale_mass ?_
  refine ⟨4+b, by positivity, fun r => ?_⟩
  push_cast
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  nlinarith only [pinnedMeasureScale_log r,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL]
private theorem csComputableIndex_complexity (J : Set ℕ) (f : ℕ → ℕ) (hf : ComputableIn {charOracle J} f) :
    ∃ c : ℝ, ∀ r : ℕ, (oracleNatComplexity J (f r) : ℝ) ≤ 2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  let g (p : BitString × BitString) := natBits (f (decodeBits p.1))
  have hg : ComputableIn {charOracle J} g := natBits_computable.computableIn.comp
    (hf.comp (decodeBits_computable.comp Computable.fst).computableIn)
  obtain ⟨d, hd⟩ := oracle_partial_map_le J (fun p => Part.some (g p)) hg.partrecIn
  obtain ⟨c, hc⟩ := oracleNatComplexity_log_bound J
  refine ⟨c + d, fun r => ?_⟩
  have hm : natBits (f r) ∈ Part.some (g (natBits r, [])) := by
    simp [g, show decodeBits (natBits r) = r from decodeBits_natBits r]
  have h := hd (natBits r) [] (natBits (f r)) hm
  have hn : oracleNatComplexity J (f r) ≤ oracleNatComplexity J r + d := h
  have hr : (oracleNatComplexity J (f r) : ℝ) ≤ (oracleNatComplexity J r : ℝ) + d := by exact_mod_cast hn
  linarith only [hr, hc r]
private theorem csOverhead_div_zero (c : ℝ) :
    Tendsto (fun r : ℕ => (2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun r : ℕ => Real.logb 2 ((r : ℝ) + 1) / (r : ℝ)) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-1) 1 one_ne_zero).comp hs).congr ?_
    intro r
    simp only [Function.comp_apply, pow_one, one_mul]
    rw [show (r : ℝ) + 1 + (-1) = r by ring]
  have h := (hl.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  exact h.congr (fun r => by ring)
/-- A uniformly oracle-computable fast name has lower effective dimension
zero (the point-dimension conventions of Csörnyei–Stull, §2). -/
theorem cs_dimension_zero_of_computable_approximants (J : Set ℕ) (z : PlanePoint) (f : ℕ → ℕ)
    (hf : ComputableIn {charOracle J} f) (hnear : ∀ r : ℕ,
      dist ((euclideanPresentation 2).ι (f r)) z < dyadicRadius r) :
    (staticPointDimensions (euclideanPresentation 2) J z).1 = 0 := by
  let P := euclideanPresentation 2
  obtain ⟨c, hc⟩ := csComputableIndex_complexity J f hf
  have hcost (r : ℕ) : (precisionComplexityNat P J z (dyadicRadius r) : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 1) + c := by
    have hprec : precisionComplexity P J z (dyadicRadius r) ≤ (oracleNatComplexity J (f r) : ℕ∞) :=
      by unfold precisionComplexity; exact iInf_le_of_le _ (iInf_le_of_le (hnear r) le_rfl)
    have hn : precisionComplexityNat P J z (dyadicRadius r) ≤ oracleNatComplexity J (f r) := (ENat.toNat_le_toNat hprec (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
    exact (by exact_mod_cast hn : (precisionComplexityNat P J z (dyadicRadius r) : ℝ) ≤
      (oracleNatComplexity J (f r) : ℝ)).trans (hc r)
  have heq : (staticPointDimensions P J z).2 =
      limsup (fun r : ℕ => normalizedPrecisionComplexity P J z (dyadicRadius r)) atTop :=
    dimension_along_scales_upper P J z dyadicRadius (fun m => by unfold dyadicRadius; positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  have hbound : ∀ᶠ r : ℕ in atTop,
      normalizedPrecisionComplexity P J z (dyadicRadius r) ≤
        ENNReal.ofReal ((2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P J z r hr]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hcost r) hrpos.le)
  have htend : Tendsto (fun r : ℕ =>
      ENNReal.ofReal ((2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa using ENNReal.tendsto_ofReal (csOverhead_div_zero c)
  have hu : (staticPointDimensions P J z).2 ≤ 0 := by
    rw [heq]
    exact (limsup_le_limsup hbound).trans htend.limsup_eq.le
  exact le_antisymm ((euclidean_lower_relative_dimension_le_upper 2 J z).trans hu) bot_le
/-- The closed unit square for the counterexample to Csörnyei–Stull, Lemma 4.1. -/
def csCounterexampleSquare : Set PlanePoint :=
  {z | ∀ i : Fin 2, 0 ≤ z i ∧ z i ≤ 1}
/-- The singleton target outside the unit square in the counterexample to Csörnyei–Stull, Lemma 4.1 and Theorem 4.3. -/
def csCounterexampleTarget : PlanePoint := lineParameters 2 0
/-- The unit-square area measure is a probability measure for the counterexample to Csörnyei–Stull, Lemma 4.1. -/
def csCounterexampleArea : Measure PlanePoint :=
  volume.restrict csCounterexampleSquare
private def csBox (l u : Fin 2 → ℝ) : Set PlanePoint :=
  {z | ∀ i, l i ≤ z i ∧ z i ≤ u i}
private theorem csBox_compact (l u : Fin 2 → ℝ) : IsCompact (csBox l u) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have heq : csBox l u = e.symm '' Icc l u := by
    ext z
    constructor
    · intro hz
      exact ⟨e z, ⟨fun i => (hz i).1, fun i => (hz i).2⟩, e.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      exact fun i => ⟨hw.1 i, hw.2 i⟩
  rw [heq]
  exact isCompact_Icc.image e.symm.continuous
private theorem csBox_volume (l u : Fin 2 → ℝ) :
    volume (csBox l u) = ∏ i, ENNReal.ofReal (u i-l i) := by
  have h := PiLp.volume_preserving_ofLp (Fin 2)
  have heq : csBox l u = (WithLp.ofLp : PlanePoint → (Fin 2 → ℝ)) ⁻¹' Icc l u := by
    ext z
    constructor
    · intro hz
      exact ⟨fun i => (hz i).1, fun i => (hz i).2⟩
    · intro hz i
      exact ⟨hz.1 i, hz.2 i⟩
  rw [heq, ← Measure.map_apply h.measurable isClosed_Icc.measurableSet,
    h.map_eq, Real.volume_Icc_pi]
private theorem csCoord_le_dist (x y : PlanePoint) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa only [Real.dist_eq] using euclidean_coordinate_dist_le x y i
private theorem csDist_le_of_coords (x y : PlanePoint) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : Fin 2, |x i - y i| ≤ ε) : dist x y ≤ 2 * ε := by
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * ε)).mp
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  have hs (i : Fin 2) : dist (x i) (y i) ^ 2 ≤ ε ^ 2 := (sq_le_sq₀ dist_nonneg hε).mpr (by simpa only [Real.dist_eq] using h i)
  nlinarith only [hs 0, hs 1, sq_nonneg ε]
private theorem csSquare_compact : IsCompact csCounterexampleSquare :=
  csBox_compact (fun _ => 0) (fun _ => 1)
private theorem csSquare_volume : volume csCounterexampleSquare = 1 := by
  change volume (csBox (fun _ => 0) (fun _ => 1)) = 1
  rw [csBox_volume, Fin.prod_univ_two]
  norm_num
private theorem csSquare_interior : (interior csCounterexampleSquare).Nonempty := by
  have hc (i : Fin 2) : lineParameters (1/2) (1/2) i = (1/2 : ℝ) := by
    fin_cases i
    · exact lineParameters_zero _ _
    · exact lineParameters_one _ _
  have hball : Metric.ball (lineParameters (1/2) (1/2)) (1/4) ⊆ csCounterexampleSquare := by
    intro z hz i
    have hd := csCoord_le_dist z (lineParameters (1/2) (1/2)) i
    rw [hc i] at hd
    have hb := Metric.mem_ball.mp hz
    obtain ⟨hlo, hhi⟩ := abs_le.mp hd
    exact ⟨by linarith only [hlo, hb], by linarith only [hhi, hb]⟩
  exact ⟨lineParameters (1/2) (1/2), mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num)) hball)⟩
private theorem csSquare_dimension : dimH csCounterexampleSquare = 2 := by
  rw [Real.dimH_of_nonempty_interior csSquare_interior, finrank_euclideanSpace_fin]
  norm_num
private theorem csSquare_probability : IsProbabilityMeasure csCounterexampleArea :=
  ⟨by simp [csCounterexampleArea, csSquare_volume]⟩
private theorem csSquare_convex : Convex ℝ csCounterexampleSquare := by
  intro x hx y hy a b ha hb hab i
  change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
  linarith only [hab, mul_le_mul_of_nonneg_left (hx i).2 ha, mul_le_mul_of_nonneg_left (hy i).2 hb]
private theorem csSquare_support : csCounterexampleArea.support = csCounterexampleSquare := by
  have hc := csSquare_compact.isClosed
  have hclosure := csSquare_convex.closure_interior_eq_closure_of_nonempty_interior csSquare_interior
  rw [hc.closure_eq] at hclosure
  apply le_antisymm
  · have h := Measure.support_restrict_subset (μ := (volume : Measure PlanePoint)) (s := csCounterexampleSquare)
    exact h.trans (inter_subset_left.trans (by rw [hc.closure_eq]))
  · rw [← hclosure]
    apply closure_minimal _ csCounterexampleArea.isClosed_support
    have h := Measure.interior_inter_support (μ := (volume : Measure PlanePoint)) (s := csCounterexampleSquare)
    simpa only [Measure.support_eq_univ, inter_univ, csCounterexampleArea] using h
private theorem csSquare_frostman : FrostmanBallBound csCounterexampleArea 2 4 := by
  refine ⟨by norm_num, by norm_num, fun z r hr => ?_⟩
  let l (i : Fin 2) := z i-r
  let u (i : Fin 2) := z i+r
  have hsub : Metric.ball z r ⊆ csBox l u := by
    intro w hw i
    have hh := (csCoord_le_dist w z i).trans (Metric.mem_ball.mp hw).le
    exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩
  calc
    csCounterexampleArea (Metric.ball z r) ≤ volume (Metric.ball z r) :=
      (Measure.restrict_le_self : csCounterexampleArea ≤ (volume : Measure PlanePoint)) _
    _ ≤ volume (csBox l u) := measure_mono hsub
    _ = ENNReal.ofReal (4 * r ^ ((2 : ℝ≥0) : ℝ)) := by
      rw [csBox_volume, Fin.prod_univ_two]
      have he (i : Fin 2) : u i-l i = 2*r := by dsimp [u,l]; ring
      rw [he 0, he 1, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r),
        show ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact congrArg ENNReal.ofReal (by ring : (2*r)*(2*r) = 4*r^2)
private theorem csDirac_support (z : PlanePoint) : (Measure.dirac z).support = {z} := by
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed isClosed_singleton
    apply ae_iff.mpr
    change Measure.dirac z ({z} : Set PlanePoint)ᶜ = 0
    rw [Measure.dirac_apply' z isClosed_singleton.measurableSet.compl]
    simp
  · intro w hw
    have he : w = z := hw
    subst w
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro r hr
    rw [Measure.dirac_apply' _ measurableSet_ball]
    simp [Metric.mem_ball, hr]
private theorem csCover_and_mass_oracle (X Y : Set PlanePoint) (hX : IsCompact X) (hY : IsCompact Y)
    (μ ν : Measure PlanePoint) :
    ∃ A : Set ℕ, EffectivelyCompactIn 2 A X ∧ EffectivelyCompactIn 2 A Y ∧
      CSDyadicMeasureComputable A μ ∧ CSDyadicMeasureComputable A ν := by
  classical
  let v (p : Bool × CSCellTag) : ℝ :=
    if p.1 then (csCellMass ν p.2).toReal else (csCellMass μ p.2).toReal
  have hex (p : Bool × CSCellTag) (k : ℕ) :
      ∃ q : ℚ, |(q : ℝ) - v p| < (2 : ℝ)⁻¹ ^ k := by
    obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn (show v p - (2 : ℝ)⁻¹ ^ k < v p + (2 : ℝ)⁻¹ ^ k by
        have h : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
        linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hex
  let D (n : ℕ) : Set ℕ :=
    if n = 0 then Encodable.encode '' compactRationalCoverCodes 2 X
    else Encodable.encode '' compactRationalCoverCodes 2 Y
  let table (i k : ℕ) : ℤ :=
    (@Encodable.encode ℚ (@Primcodable.toEncodable _ _)
      (q ((Encodable.decode (α := Bool × CSCellTag) i).getD (false, (0, []))) k) : ℤ)
  obtain ⟨A,_,hD,ht⟩ := oracle_joins_tables ∅ D table
  have hDX : charOracle (Encodable.encode '' compactRationalCoverCodes 2 X) ≤ᵀ charOracle A := by
    simpa [D] using hD 0
  have hDY : charOracle (Encodable.encode '' compactRationalCoverCodes 2 Y) ≤ᵀ charOracle A := by
    simpa [D] using hD 1
  have hname (b : Bool) : ComputableIn {charOracle A} (fun p : CSCellTag × ℕ => q (b,p.1) p.2) := by
    let input (p : CSCellTag × ℕ) := (Encodable.encode (b,p.1), p.2)
    have hi : Computable input := (Computable.encode.comp ((Computable.const b).pair Computable.fst)).pair Computable.snd
    have hc : Computable (fun z : ℤ =>
        (@Encodable.decode ℚ (@Primcodable.toEncodable _ _) z.toNat).getD 0) :=
      Computable.option_getD (Computable.decode.comp
        ComputableReals.primrec_intToNat.to_comp) (Computable.const 0)
    exact (hc.computableIn.comp (ht.comp hi.computableIn)).of_eq fun p => by
      let a := (b, p.1)
      let w := q a p.2
      have htag : Encodable.decode (Encodable.encode a) = some a := Encodable.encodek a
      have htable : table (Encodable.encode a) p.2 =
          (@Encodable.encode ℚ (@Primcodable.toEncodable _ _) w : ℤ) := by
        unfold table
        rw [htag]
        rfl
      have hrat : @Encodable.decode ℚ (@Primcodable.toEncodable _ _)
          (@Encodable.encode ℚ (@Primcodable.toEncodable _ _) w) = some w :=
        @Encodable.encodek ℚ (@Primcodable.toEncodable _ _) w
      change (@Encodable.decode ℚ (@Primcodable.toEncodable _ _)
        (table (Encodable.encode a) p.2).toNat).getD 0 = w
      rw [htable]
      change (@Encodable.decode ℚ (@Primcodable.toEncodable _ _)
        (@Encodable.encode ℚ (@Primcodable.toEncodable _ _) w)).getD 0 = w
      exact congrArg (fun o : Option ℚ => o.getD 0) hrat
  refine ⟨A, ⟨hX, (isREIn_encode_image _).mono_oracle hDX⟩,
    ⟨hY, (isREIn_encode_image _).mono_oracle hDY⟩, ?_, ?_⟩
  · exact ⟨fun p => q (false,p.1) p.2, hname false, fun i k => by
      simpa [v, csCellMass] using hq (false,i) k⟩
  · exact ⟨fun p => q (true,p.1) p.2, hname true, fun i k => by
      simpa [v, csCellMass] using hq (true,i) k⟩
/-- The square and singleton satisfy every field of `CSRadialPrintedHypotheses`, for one oracle computing both rational-cover enumerations and uniform dyadic cell masses (Csörnyei–Stull, Lemma 4.1, under the declared conventions). -/
theorem csornyeiStull_square_singleton_hypotheses :
    ∃ A : Set ℕ,
      CSRadialPrintedHypotheses A csCounterexampleSquare
        {csCounterexampleTarget} csCounterexampleArea (Measure.dirac csCounterexampleTarget) 1 (-1) := by
  obtain ⟨A,hX,hY,hcX,hcY⟩ := csCover_and_mass_oracle
    csCounterexampleSquare {csCounterexampleTarget} csSquare_compact isCompact_singleton
    csCounterexampleArea (Measure.dirac csCounterexampleTarget)
  refine ⟨A, ⟨hX,hY,csSquare_probability,inferInstance,csSquare_support,csDirac_support _,
    ?_, ?_, ?_, ?_, hcX,hcY,?_⟩⟩
  · rw [csSquare_dimension]; norm_num
  · rw [dimH_singleton]; norm_num
  · rw [csSquare_dimension]
    refine ⟨by norm_num, 4, by norm_num, ?_⟩
    simpa using csSquare_frostman.bound
  · rw [dimH_singleton]
    refine ⟨by simp, 1, by norm_num, fun z r _ => ?_⟩
    simpa using (prob_le_one (μ := Measure.dirac csCounterexampleTarget) :
      Measure.dirac csCounterexampleTarget (Metric.ball z r) ≤ 1)
  · intro L hL
    have hn := csSquare_frostman.measure_line_eq_zero (by norm_num : (1 : ℝ≥0) < 2) hL
    rw [hn, zero_mul]
    exact zero_lt_one
private def csTargetRat : Fin 2 → ℚ := ![2,0]
private theorem csTargetRat_point :
    rationalEuclideanPoint csTargetRat = csCounterexampleTarget := by
  ext i
  fin_cases i <;> simp [csTargetRat, csCounterexampleTarget]
private def csName (x : PlanePoint) : ℕ → StullRatPoint :=
  stullDecodeName (euclideanPointIndex x)
private theorem csName_shift_computable (A : Set ℕ) (x : PlanePoint) (L : ℕ) :
    ComputableIn {charOracle (oracleJoin A (pointOracle x))} (fun r : ℕ => csName x (r+L)) := by
  have hn : ComputableIn {charOracle (oracleJoin A (pointOracle x))} (csName x) := stullDecodeName_pointOracleJoin_comp A x
  have hs : Computable (fun r : ℕ => r+L) := Primrec.nat_add.to_comp.comp Computable.id (Computable.const L)
  exact hn.comp hs.computableIn
private theorem csName_near (x : PlanePoint) (r : ℕ) :
    dist (rationalEuclideanPoint (csName x r)) x < dyadicRadius r := by
  simpa [csName, EffectiveDimension.StullLemma12.rationalPoint,
    rationalEuclideanPoint, stullDyadic, dyadicRadius, inv_pow] using
    stullDecodeName_pointOracle_spec x r
private theorem csRadius_add (r s : ℕ) :
    dyadicRadius (r+s) = dyadicRadius r * dyadicRadius s := by
  simp [dyadicRadius, pow_add]
private theorem csRadius_le_one (r : ℕ) : dyadicRadius r ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
private theorem csDim_zero_of_rational_name (J : Set ℕ) (z : PlanePoint)
    (q : ℕ → Fin 2 → ℚ) (hq : ComputableIn {charOracle J} q)
    (hnear : ∀ r, dist (rationalEuclideanPoint (q r)) z < dyadicRadius r) :
    (staticPointDimensions (euclideanPresentation 2) J z).1 = 0 := by
  let f (r : ℕ) := @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) (q r)
  refine cs_dimension_zero_of_computable_approximants J z f (Computable.encode.computableIn.comp hq) fun r => ?_
  have he : (euclideanPresentation 2).ι (f r) = rationalEuclideanPoint (q r) := by
    simp [euclideanPresentation, f, rationalEuclideanPoint]
  rw [he]
  exact hnear r
private def csDisplacement (v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  fun i => csTargetRat i - v i
private theorem csDisplacement_computable : Computable csDisplacement := by
  apply computable_rational_coordinates
  intro i
  exact computable₂_ratSub.comp (Computable.const (csTargetRat i))
    (Computable.fin_app.comp Computable.id (Computable.const i))
private theorem csDisplacement_point (v : Fin 2 → ℚ) :
    rationalEuclideanPoint (csDisplacement v) =
      csCounterexampleTarget - rationalEuclideanPoint v := by
  rw [← csTargetRat_point]
  ext i
  change ((csTargetRat i - v i : ℚ) : ℝ) = (csTargetRat i : ℝ) - (v i : ℝ)
  exact Rat.cast_sub _ _
private theorem csTarget_distance (x : PlanePoint) (hx : x ∈ csCounterexampleSquare) :
    1 ≤ ‖csCounterexampleTarget-x‖ := by
  have h := csCoord_le_dist csCounterexampleTarget x (0 : Fin 2)
  have ht : csCounterexampleTarget (0 : Fin 2) = 2 := lineParameters_zero 2 0
  rw [dist_eq_norm, ht] at h
  have hx0 := (hx (0 : Fin 2)).2
  rw [abs_of_nonneg (by linarith only [hx0] : 0 ≤ 2-x 0)] at h
  exact (show 1 ≤ 2-x 0 by linarith only [hx0]).trans h
private def csDirectionOperation (p : StullRatPoint × ℕ) : StullRatPoint :=
  rationalDisplacementNormalization (csDisplacement p.1) p.2
private theorem csDirectionOperation_computable : Computable csDirectionOperation := by
  let g : StullRatPoint × ℕ → StullRatPoint × ℕ := fun p => (csDisplacement p.1, p.2)
  have hf : Computable (fun p : StullRatPoint × ℕ => csDisplacement p.1) := csDisplacement_computable.comp Computable.fst
  have hg : Computable g := hf.pair Computable.snd
  exact @Computable.comp (StullRatPoint × ℕ) (StullRatPoint × ℕ) StullRatPoint _ _ _
    (fun p : StullRatPoint × ℕ => rationalDisplacementNormalization p.1 p.2) g
    (rationalDisplacementNormalization_computable 2) hg
private theorem csDirectionOperation_on_name (J : Set ℕ) (f : ℕ → StullRatPoint)
    (hf : ComputableIn {charOracle J} f) :
    ComputableIn {charOracle J} (fun r : ℕ => csDirectionOperation (f r, r+4)) := by
  have hs : Computable (fun r : ℕ => r+4) := Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4)
  have hp : ComputableIn {charOracle J} (fun r : ℕ => (f r, r+4)) := hf.pair hs.computableIn
  exact @ComputableIn.comp ℕ (StullRatPoint × ℕ) StullRatPoint _ _ _ {charOracle J}
    csDirectionOperation (fun r : ℕ => (f r, r+4)) csDirectionOperation_computable.computableIn hp
private def csDirectionName (x : PlanePoint) (r : ℕ) : Fin 2 → ℚ :=
  csDirectionOperation (csName x (r+4), r+4)
private theorem csDirectionName_computable (A : Set ℕ) (x : PlanePoint) :
    ComputableIn {charOracle (oracleJoin A (pointOracle x))} (csDirectionName x) := by
  unfold csDirectionName
  exact csDirectionOperation_on_name (oracleJoin A (pointOracle x))
    (fun r => csName x (r+4)) (csName_shift_computable A x 4)
private theorem csDirection_approx (x : PlanePoint) (v : Fin 2 → ℚ) (r : ℕ)
    (hsep : 1 ≤ ‖csCounterexampleTarget-x‖)
    (hv : dist (rationalEuclideanPoint v) x < dyadicRadius (r+4)) :
    dist (rationalEuclideanPoint (rationalDisplacementNormalization (csDisplacement v) (r+4)))
      (pinnedRadialDirection x csCounterexampleTarget) < dyadicRadius r := by
  have hrad : dyadicRadius (r+4) = dyadicRadius r / 16 := by
    rw [csRadius_add]
    have h : dyadicRadius 4 = (1/16 : ℝ) := by norm_num [dyadicRadius]
    rw [h]
    ring
  have hpow : (2 : ℝ)^(-((r+4 : ℕ) : ℤ)) = dyadicRadius (r+4) := by
    rw [zpow_neg, zpow_natCast, dyadicRadius, inv_pow]
  have hp : (2 : ℝ)^(-((r+4 : ℕ) : ℤ)) ≤ 1 * (dyadicRadius r/2)/4 := by
    rw [hpow, hrad]
    linarith only [dyadicRadius_pos r]
  have hpert : ‖(WithLp.toLp 2 (fun i => (csDisplacement v i : ℝ)) : PlanePoint) -
      (csCounterexampleTarget-x)‖ ≤ 1 * (dyadicRadius r/2)/4 := by
    change ‖rationalEuclideanPoint (csDisplacement v) -
      (csCounterexampleTarget-x)‖ ≤ _
    rw [csDisplacement_point,
      show csCounterexampleTarget-rationalEuclideanPoint v -
        (csCounterexampleTarget-x) = -(rationalEuclideanPoint v-x) by abel,
      norm_neg, ← dist_eq_norm]
    rw [hrad] at hv
    linarith only [hv, dyadicRadius_pos r]
  have hn := rationalDisplacementNormalization_perturbation (csCounterexampleTarget-x)
    (csDisplacement v) (r+4) (s := 1) (δ := dyadicRadius r/2) one_pos hsep
    (div_nonneg (dyadicRadius_pos r).le (by norm_num))
    (by linarith only [csRadius_le_one r]) hp hpert
  change ‖rationalEuclideanPoint (rationalDisplacementNormalization (csDisplacement v) (r+4)) -
    pinnedRadialDirection x csCounterexampleTarget‖ ≤ dyadicRadius r/2 at hn
  rw [dist_eq_norm]
  exact hn.trans_lt (by linarith only [dyadicRadius_pos r])
private theorem csDirectionName_near (x : PlanePoint) (hx : x ∈ csCounterexampleSquare) (r : ℕ) :
    dist (rationalEuclideanPoint (csDirectionName x r))
      (pinnedRadialDirection x csCounterexampleTarget) < dyadicRadius r :=
  csDirection_approx x (csName x (r+4)) r (csTarget_distance x hx) (csName_near x (r+4))
private theorem csDirection_zero (A : Set ℕ) (x : PlanePoint) (hx : x ∈ csCounterexampleSquare) :
    (staticPointDimensions (euclideanPresentation 2) (oracleJoin A (pointOracle x))
      (pinnedRadialDirection x csCounterexampleTarget)).1 = 0 :=
  csDim_zero_of_rational_name (oracleJoin A (pointOracle x))
    (pinnedRadialDirection x csCounterexampleTarget) (csDirectionName x)
    (csDirectionName_computable A x) (csDirectionName_near x hx)
private def csChartPair (t : Bool) (q : Fin 2 → ℚ) : ℚ × ℚ :=
  if t then (q 1,q 0) else (q 0,q 1)
private theorem csChartPair_computable (t : Bool) : Computable (csChartPair t) := by
  have h (i : Fin 2) : Computable (fun q : Fin 2 → ℚ => q i) := Computable.fin_app.comp Computable.id (Computable.const i)
  cases t
  · exact (h 0).pair (h 1)
  · exact (h 1).pair (h 0)
private theorem csChartPair_cast (t : Bool) (q : Fin 2 → ℚ) :
    ((csChartPair t q).1 : ℝ) = radialChartPoint t (rationalEuclideanPoint q) 0 ∧
    ((csChartPair t q).2 : ℝ) = radialChartPoint t (rationalEuclideanPoint q) 1 := by
  cases t <;> simp [csChartPair, radialChartPoint]
private def csChartRat (t : Bool) (q : Fin 2 → ℚ) : Fin 2 → ℚ :=
  let p := rationalRadialLineParameters (csChartPair t q, csChartPair t csTargetRat)
  fun i => if i = 0 then p.1 else p.2
private theorem csChartRat_computable (t : Bool) : Computable (csChartRat t) := by
  have h := rationalRadialLineParameters_computable.comp
    ((csChartPair_computable t).pair (Computable.const (csChartPair t csTargetRat)))
  apply computable_rational_coordinates
  intro i
  fin_cases i
  · exact Computable.fst.comp h
  · exact Computable.snd.comp h
private theorem csChartRat_point (t : Bool) (q : Fin 2 → ℚ) :
    rationalEuclideanPoint (csChartRat t q) =
      radialJoiningParameters t (rationalEuclideanPoint q) csCounterexampleTarget := by
  have hq := csChartPair_cast t q
  have hy := csChartPair_cast t csTargetRat
  rw [csTargetRat_point] at hy
  ext i
  fin_cases i <;> simp [csChartRat, rationalRadialLineParameters,
    radialJoiningParameters, radialChartIntercept, radialChartSlope,
    hq.1,hq.2,hy.1,hy.2]
private theorem csTarget_chart_bound (t : Bool) : |(radialChartPoint t csCounterexampleTarget) 0| ≤ 2 := by
  cases t <;> norm_num [radialChartPoint, csCounterexampleTarget]
private theorem csJoiningLine_error (x Q : PlanePoint) (t : Bool) (δ : ℝ)
    (ht : (radialChartPoint t csCounterexampleTarget) 0 ≠ (radialChartPoint t x) 0)
    (hδ : 0 ≤ δ) (hnear : dist Q x ≤ δ)
    (hmargin : δ ≤ |(radialChartPoint t csCounterexampleTarget) 0 - (radialChartPoint t x) 0| / 2) :
    let ρ := |(radialChartPoint t csCounterexampleTarget) 0 - (radialChartPoint t x) 0|
    let K := (1 + |radialChartSlope t x csCounterexampleTarget|) / (ρ / 2)
    dist (radialJoiningParameters t Q csCounterexampleTarget)
      (radialJoiningParameters t x csCounterexampleTarget) ≤ 4*K*δ := by
  let X := radialChartPoint t x
  let Y := radialChartPoint t csCounterexampleTarget
  let W := radialChartPoint t Q
  let a := radialChartSlope t x csCounterexampleTarget
  let ρ := |Y 0 - X 0|
  let K := (1 + |a|) / (ρ / 2)
  change dist (radialJoiningParameters t Q csCounterexampleTarget)
    (radialJoiningParameters t x csCounterexampleTarget) ≤ 4*K*δ
  have hρ : 0 < ρ := abs_pos.mpr (sub_ne_zero.mpr ht)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hcoord (i : Fin 2) : |W i-X i| ≤ δ := by
    refine (csCoord_le_dist W X i).trans ?_
    change dist (radialChartPoint t Q) (radialChartPoint t x) ≤ δ
    rw [radialChartPoint_dist]
    exact hnear
  have he (i : Fin 2) : |(Y i-W i)-(Y i-X i)| ≤ δ := by
    rw [show (Y i-W i)-(Y i-X i) = -(W i-X i) by ring, abs_neg]
    exact hcoord i
  have hmargin' : δ ≤ ρ/2 := hmargin
  obtain ⟨hden, hdenne⟩ := radialChartDenominator_error ρ hρ
    (v := Y 0-X 0) (v' := Y 0-W 0) (le_refl ρ) hmargin' (he 0)
  let b := radialChartSlope t Q csCounterexampleTarget
  have hslope : |b-a| ≤ K*δ :=
    radialChartQuotient_error (ρ/2) |a| (half_pos hρ)
      (u := Y 1-W 1) (v := Y 0-W 0) (u' := Y 1-X 1) (v' := Y 0-X 0)
      hden (sub_ne_zero.mpr ht) (le_refl |a|) (he 1) (he 0)
  have htrue := radialChart_joining t x csCounterexampleTarget ht
  have happ := radialChart_joining t Q csCounterexampleTarget (sub_ne_zero.mp hdenne)
  change Y 1 = a*Y 0 + (X 1-a*X 0) at htrue
  change Y 1 = b*Y 0 + (W 1-b*W 0) at happ
  have hY0 : |Y 0| ≤ 2 := csTarget_chart_bound t
  have hinter : |(W 1-b*W 0)-(X 1-a*X 0)| ≤ 2*(K*δ) := by
    rw [show (W 1-b*W 0)-(X 1-a*X 0) = (a-b)*Y 0 by nlinarith only [htrue,happ],
      abs_mul, abs_sub_comm a b]
    simpa only [mul_comm 2 (K*δ)] using mul_le_mul hslope hY0 (abs_nonneg _) (by positivity)
  have h0 : |radialJoiningParameters t Q csCounterexampleTarget (0 : Fin 2) -
      radialJoiningParameters t x csCounterexampleTarget (0 : Fin 2)| ≤ 2*(K*δ) := by
    change |lineParameters b (W 1-b*W 0) 0 - lineParameters a (X 1-a*X 0) 0| ≤ _
    rw [lineParameters_zero, lineParameters_zero]
    exact hslope.trans (by nlinarith only [mul_nonneg hK.le hδ])
  have h1 : |radialJoiningParameters t Q csCounterexampleTarget (1 : Fin 2) -
      radialJoiningParameters t x csCounterexampleTarget (1 : Fin 2)| ≤ 2*(K*δ) := by
    change |lineParameters b (W 1-b*W 0) 1 - lineParameters a (X 1-a*X 0) 1| ≤ _
    rw [lineParameters_one, lineParameters_one]
    exact hinter
  have herr := csDist_le_of_coords (radialJoiningParameters t Q csCounterexampleTarget)
    (radialJoiningParameters t x csCounterexampleTarget) (ε := 2*(K*δ))
    (by positivity) (fun i => by fin_cases i <;> assumption)
  nlinarith only [herr]
private theorem csChartName_computable (A : Set ℕ) (x : PlanePoint) (t : Bool) (L : ℕ) :
    ComputableIn {charOracle (oracleJoin A (pointOracle x))} (fun r : ℕ => csChartRat t (csName x (r+L))) := by
  have hc : ComputableIn {charOracle (oracleJoin A (pointOracle x))} (csChartRat t) := (csChartRat_computable t).computableIn
  exact hc.comp (csName_shift_computable A x L)
private theorem csJoiningLine_zero (A : Set ℕ) (x : PlanePoint) (t : Bool)
    (ht : (radialChartPoint t csCounterexampleTarget) 0 ≠ (radialChartPoint t x) 0) :
    (staticPointDimensions (euclideanPresentation 2) (oracleJoin A (pointOracle x))
      (radialJoiningParameters t x csCounterexampleTarget)).1 = 0 := by
  let ρ := |(radialChartPoint t csCounterexampleTarget) 0 - (radialChartPoint t x) 0|
  let K := (1 + |radialChartSlope t x csCounterexampleTarget|) / (ρ / 2)
  have hρ : 0 < ρ := abs_pos.mpr (sub_ne_zero.mpr ht)
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨L, hL⟩ := exists_dyadicRadius_lt (show 0 < min (ρ / 2) (1 / (4*K+1)) by positivity)
  have hsmall : 4*K*dyadicRadius L < 1 := by
    have h := (lt_div_iff₀ (show 0 < 4*K+1 by positivity)).mp (hL.trans_le (min_le_right _ _))
    nlinarith only [h, dyadicRadius_pos L]
  refine csDim_zero_of_rational_name (oracleJoin A (pointOracle x)) _
    (fun r => csChartRat t (csName x (r+L))) (csChartName_computable A x t L) ?_
  intro r
  let δ := dyadicRadius (r+L)
  have hδL : δ ≤ dyadicRadius L := by
    dsimp only [δ]
    rw [csRadius_add]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (csRadius_le_one r) (dyadicRadius_pos L).le
  have hmargin : δ ≤ ρ/2 := hδL.trans (hL.le.trans (min_le_left _ _))
  have herr := csJoiningLine_error x (rationalEuclideanPoint (csName x (r+L))) t δ ht
    (dyadicRadius_pos _).le (csName_near x (r+L)).le hmargin
  change dist (radialJoiningParameters t (rationalEuclideanPoint (csName x (r+L))) csCounterexampleTarget)
    (radialJoiningParameters t x csCounterexampleTarget) ≤ 4*K*δ at herr
  change dist (rationalEuclideanPoint (csChartRat t (csName x (r+L)))) _ < _
  rw [csChartRat_point]
  refine herr.trans_lt ?_
  dsimp only [δ]
  rw [csRadius_add]
  calc
    4*K*(dyadicRadius r * dyadicRadius L) = (4*K*dyadicRadius L)*dyadicRadius r := by ring
    _ < 1 * dyadicRadius r := mul_lt_mul_of_pos_right hsmall (dyadicRadius_pos r)
    _ = dyadicRadius r := one_mul _
/-- For each pin of the square, the radial direction and every admissible joining chart have dimension zero relative to the joined pin oracle (Csörnyei–Stull, Lemma 4.1 and Theorem 4.3). -/
theorem csornyeiStull_square_singleton_zero_dimensions (A : Set ℕ) (x : PlanePoint) (hx : x ∈ csCounterexampleSquare) :
    x ≠ csCounterexampleTarget ∧ (staticPointDimensions (euclideanPresentation 2) (oracleJoin A (pointOracle x))
      (pinnedRadialDirection x csCounterexampleTarget)).1 = 0 ∧ (∀ t : Bool, (radialChartPoint t csCounterexampleTarget) 0 ≠
        (radialChartPoint t x) 0 → (staticPointDimensions (euclideanPresentation 2) (oracleJoin A (pointOracle x))
        (radialJoiningParameters t x csCounterexampleTarget)).1 = 0) := by
  refine ⟨?_, csDirection_zero A x hx, fun t ht => csJoiningLine_zero A x t ht⟩
  intro he
  have h := (hx 0).2
  rw [he, csCounterexampleTarget, lineParameters_zero] at h
  norm_num at h
/-- Refutes the universal proposition formalized as Lemma 4.1 under the declared conventions: the square/singleton example has no good pins. Emptiness is an intermediate identity in the proof; the exported statement is the negation of the universal proposition (Csörnyei–Stull, Lemma 4.1). -/
theorem csornyeiStull_lemma4_1_counterexample :
    ¬ CsornyeiStullLemmaFourOnePrinted := by
  intro h
  obtain ⟨A,hdata⟩ := csornyeiStull_square_singleton_hypotheses
  have hempty : {x ∈ csCounterexampleSquare | ∃ y ∈ ({csCounterexampleTarget} : Set PlanePoint),
      CSRadialGoodPair A 1 (-1) x y} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,y,hy,hgood⟩
    have he : y = csCounterexampleTarget := hy
    subst y
    have hz := (csornyeiStull_square_singleton_zero_dimensions A x hx).2.1
    exact (lt_irrefl (0 : ℝ≥0∞)) (hz ▸ hgood.2.2.2.1)
  have hbad := h A csCounterexampleSquare {csCounterexampleTarget} csCounterexampleArea
    (Measure.dirac csCounterexampleTarget) 1 (-1) hdata
  rw [hempty, dimH_empty] at hbad
  norm_num at hbad
private theorem csRate_of_dim_lower (A : Set ℕ) (z : PlanePoint)
    {t : ℝ≥0} {σ : ℝ} (hσ : σ < (t : ℝ)) (hd : (t : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A z).1) :
    σ < ((staticPointDimensions (euclideanPresentation 2) A z).1).toReal := by
  have hfin : (staticPointDimensions (euclideanPresentation 2) A z).1 ≠ ⊤ :=
    ne_of_lt (((euclidean_lower_relative_dimension_le_upper 2 A z).trans
      (euclidean_upper_relative_dimension_le_ambient 2 A z)).trans_lt (by norm_num))
  exact hσ.trans_le (by simpa using ENNReal.toReal_mono hfin hd)
/-- Positive-exponent, fixed-base-oracle repair of Csörnyei–Stull, Lemma 4.1: the good pins have dimension at least the pin Frostman exponent, with positive relative radial-direction dimension and a positive-dimensional joining-line chart. This proves positivity, not the quantitative direction threshold `τ < min(σX, σY, 1)` in Remark 4.2; that improvement is not part of this statement (Csörnyei–Stull, Lemma 4.1 and Theorem 4.3, positivity case). -/
theorem csornyeiStull_goodPins_fixedOracle (A : Set ℕ) {X Y : Set PlanePoint} (hX : IsCompact X) (hY : IsCompact Y)
    (μ ν : Measure PlanePoint)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0)
    {tX tY : ℝ≥0} {CX CY σX σY : ℝ} (hμ : FrostmanBallBound μ tX CX) (hν : FrostmanBallBound ν tY CY)
    (hσX : σX < (tX : ℝ)) (hσY : σY < (tY : ℝ)) (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L →
      μ L * ν L < 1) (hcomp : CSDyadicMeasureComputable A ν) : (tX : ℝ≥0∞) ≤ dimH {x ∈ X | ∃ y ∈ Y,
      CSRadialGoodPair A σX σY x y ∧ CSPositiveJoiningLine A x y} := by
  let S : Set PlanePoint := {x ∈ X | ∃ y ∈ Y,
    CSRadialGoodPair A σX σY x y ∧ CSPositiveJoiningLine A x y}
  change (tX : ℝ≥0∞) ≤ dimH S
  by_contra! hdim
  have hnull : μ S = 0 := hμ.measure_zero_of_dimH_lt hdim
  have hbad : ∀ᵐ x ∂μ, x ∉ S :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
  let s : ℝ≥0 := min (min tX tY) 1
  have hs0 : 0 < s := lt_min (lt_min hμ.exponent_pos hν.exponent_pos) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hμs := hμ.of_exponent_le hs0 ((min_le_left _ _).trans (min_le_left _ _))
  have hνs := hν.of_exponent_le hs0 ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨σt,hσt0,E,hEm,hEpos,C,hC,htube⟩ := osw_thin_tubes_positive s μ ν _ _ hs1
    inferInstance inferInstance ⟨X,hX,hμX⟩ ⟨Y,hY,hνY⟩ hμs hνs hline
  have hF := pin_fibreMass_pos_of_prod_pos μ ν E hEm hEpos
  have hXae : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr (by simpa only [Set.compl_def] using hμX)
  obtain ⟨x,hxE,hxX,hxd,hxnot⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hF.ne'
    (ae_restrict_of_ae (hXae.and ((frostman_point_dimension_ae_of_ball_bound hμ A).and hbad)))
  let J := oracleJoin A (pointOracle x)
  let G : Set PlanePoint := Prod.mk x ⁻¹' E
  have hGpos : 0 < ν G := hxE
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hY.isBounded
  have hMpos : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hYae : ∀ᵐ y ∂ν, y ∈ Y := ae_iff.mpr (by simpa only [Set.compl_def] using hνY)
  have hneq : ∀ᵐ y ∂ν, x ≠ y := by
    apply ae_iff.mpr
    simpa [eq_comm] using hν.measure_singleton_eq_zero x
  have hbound : ∀ᵐ y ∂ν.restrict G, x ≠ y ∧ dist y x ≤ max 1 M := by
    apply ae_restrict_of_ae
    filter_upwards [hYae,hneq] with y hy hne
    exact ⟨hne,(Metric.mem_closedBall.mp (hM hy)).trans (le_max_right _ _)⟩
  let τ : ℝ≥0 := Real.toNNReal σt
  have hτ : ((τ : ℝ≥0) : ℝ) = σt := Real.coe_toNNReal _ hσt0.le
  have hτpos : 0 < τ := Real.toNNReal_pos.mpr hσt0
  have htube' : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ q : ℝ, 0 < q →
      (ν.restrict G) (pinLineTube x e q) ≤ ENNReal.ofReal (C*q^(τ : ℝ)) := by
    intro e he q hq
    rw [Measure.restrict_apply (measurableSet_pinLineTube x e q), hτ, inter_comm]
    exact htube x e he q hq
  have hf := radialPushforward_frostman_of_pinLineTube (ν.restrict G) x hτpos hC
    hMpos hbound htube'
  have hret := cs_dyadicMeasure_retention_ae A J ν (by simp) hcomp
  have hτe : (0 : ℝ≥0∞) < (τ : ℝ≥0∞) := by exact_mod_cast hτpos
  have hae := (ae_restrict_of_ae (μ := ν) (s := G)
    (hYae.and (hneq.and ((frostman_point_dimension_ae_of_ball_bound hν A).and hret)))).and
      ((ae_radialDirection_dimension_gt_of_frostman A x hτe hf).and (ae_radialLine_dimension_gt_of_frostman J x hτe hf))
  obtain ⟨y,_,⟨hyY,hyx,hyd,hyret⟩,hdir,hchart⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hGpos.ne' hae
  exact hxnot ⟨hxX,y,hyY,
    ⟨hyx,csRate_of_dim_lower A x hσX hxd,csRate_of_dim_lower A y hσY hyd,hdir,hyret⟩,
    hchart hyx⟩
end
end Kolmogorov.PointToSet
