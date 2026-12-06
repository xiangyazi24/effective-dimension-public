/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedMeasureGrid
import EffectiveDimension.Distance.StullPinnedMeasureWitness
import EffectiveDimension.Projections.OracleLSCCoding
import KolmogorovMathlib.StoppingComplexity.CeilLog

/-!
# The eight-logarithm pinned measure deficit

Stull, arXiv:2207.12501v2, Lemmas 30, 33 and 36(ii).
Lower semicomputability of rational open-ball masses suffices for the
coding theorem and keeps the measure oracle fixed throughout.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov ComputableReals MeasureTheory Filter Set FrostmanDyadic
open scoped ENNReal NNReal Computability

noncomputable section

/-- Uniform lower semicomputability of the masses of rational open balls.
Only dyadic radii are needed, and every rational point is represented by
the Euclidean presentation. -/
def PinnedBallMassLowerSemicomputable (A : Set ℕ) (μ : Measure PlanePoint) : Prop :=
  IsLowerSemicomputableIn A (fun p : ℕ × ℕ =>
    (μ (Metric.ball ((euclideanPresentation 2).ι p.2) (dyadicRadius p.1))).toReal)

/-- Uniform computable real values of the rational ball masses give the
lower-cut presentation used in the retention theorem. -/
theorem PinnedBallMassLowerSemicomputable.of_computable
    {A : Set ℕ} {μ : Measure PlanePoint}
    (hμ : IsComputableRealFamilyIn A (fun p : ℕ × ℕ =>
      (μ (Metric.ball ((euclideanPresentation 2).ι p.2) (dyadicRadius p.1))).toReal)) :
    PinnedBallMassLowerSemicomputable A μ :=
  birkhoff_computableIn_gt A _ hμ

private abbrev CornerTag := ℕ × Index

private theorem pinnedCornerIndex_computable :
    Computable (fun p : CornerTag => pinnedDyadicCornerIndex (p.1 + 2) p.2) := by
  have hscale : Computable (fun p : CornerTag => ((2 : ℚ) ^ (p.1+2))⁻¹) :=
    computable_rational_dyadic_unit.comp
      (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2))
  have hint : Computable (fun z : ℤ => (z : ℚ)) :=
    computable_of_num_den (N := fun z : ℤ => z) (D := fun _ => 1) Computable.id
      (Computable.const 1) (fun _ => one_pos) (fun z => by simp)
  have hv : Computable (fun p : CornerTag => pinnedDyadicCorner (p.1 + 2) p.2) := by
    apply computable_rational_coordinates
    intro i
    fin_cases i
    · simpa [pinnedDyadicCorner, inv_pow] using
        computable₂_ratMul.comp (hint.comp (Computable.fst.comp Computable.snd)) hscale
    · simpa [pinnedDyadicCorner, inv_pow] using
        computable₂_ratMul.comp (hint.comp (Computable.snd.comp Computable.snd)) hscale
  exact Computable.encode.comp hv

private theorem pinnedScale_computable : Computable pinnedMeasureScale :=
  Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (clogTwo_computable.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)))

private def cornerBall (p : CornerTag) : Set PlanePoint :=
  Metric.ball ((euclideanPresentation 2).ι (pinnedDyadicCornerIndex (p.1+2) p.2))
    (dyadicRadius p.1)

private def cornerBallWeight (μ : Measure PlanePoint) (p : CornerTag) : ℝ :=
  (μ (cornerBall p)).toReal * ((2 : ℝ)⁻¹ ^ pinnedMeasureScale p.1)

private theorem cornerBallWeight_lsc {A : Set ℕ} {μ : Measure PlanePoint}
    (hμ : PinnedBallMassLowerSemicomputable A μ) :
    IsLowerSemicomputableIn A (cornerBallWeight μ) := by
  let input (p : CornerTag × ℚ) : (ℕ × ℕ) × ℚ :=
    ((p.1.1, pinnedDyadicCornerIndex (p.1.1+2) p.1.2),
      p.2 * (2 : ℚ)^pinnedMeasureScale p.1.1)
  have hpow : Computable (fun n : ℕ => (2 : ℚ)^n) := by
    have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    exact (computable_natCastRat.comp
      (hp.comp (Primrec.const 2) Primrec.id).to_comp).of_eq fun n => by simp
  have hc : Computable input :=
    ((Computable.fst.pair pinnedCornerIndex_computable).comp Computable.fst).pair
      (computable₂_ratMul.comp Computable.snd
        (hpow.comp (pinnedScale_computable.comp (Computable.fst.comp Computable.fst))))
  have hcut := IsREIn.comp hμ (hc.computableIn (O := {charOracle A}))
  change IsREIn A (fun p : CornerTag × ℚ => (p.2 : ℝ) < cornerBallWeight μ p.1)
  have heq : (fun p : CornerTag × ℚ => (p.2 : ℝ) < cornerBallWeight μ p.1) =
      (fun p => ((input p).2 : ℝ) <
        (μ (Metric.ball ((euclideanPresentation 2).ι (input p).1.2)
          (dyadicRadius (input p).1.1))).toReal) := by
    funext p
    apply propext
    change (p.2 : ℝ) < cornerBallWeight μ p.1 ↔
      ((p.2 * (2 : ℚ)^pinnedMeasureScale p.1.1 : ℚ) : ℝ) < (μ (cornerBall p.1)).toReal
    rw [cornerBallWeight, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, inv_pow, ← div_eq_mul_inv]
    exact lt_div_iff₀ (by positivity)
  rw [heq]
  exact hcut

private theorem cornerBallWeight_summable (μ : Measure PlanePoint) [IsFiniteMeasure μ] :
    Summable (cornerBallWeight μ) := by
  let w (p : CornerTag) := (μ (cornerBall p)) * ((2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale p.1)
  have hw : (∑' p, w p) < ⊤ := by
    rw [ENNReal.tsum_prod']
    calc
      _ ≤ ∑' r : ℕ, (81 * μ univ) * ((2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r) := by
        apply ENNReal.tsum_le_tsum
        intro r
        change (∑' a : Index,
          μ (cornerBall (r, a)) * ((2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r)) ≤ _
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (pinnedDyadicBall_tsum_le μ r) _
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (measure_lt_top μ _))
          pinnedMeasureScale_mass
  refine (ENNReal.summable_toReal hw.ne).congr ?_
  intro p
  simp [w, cornerBallWeight, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]

private def cornerIndexOfCode (w : BitString) : ℕ :=
  let p : CornerTag := (Encodable.decode (decodeBits w)).getD (0, 0, 0)
  pinnedDyadicCornerIndex (p.1+2) p.2

private theorem cornerIndexOfCode_computable : Computable cornerIndexOfCode :=
  pinnedCornerIndex_computable.comp
    (Computable.option_getD (Computable.decode.comp decodeBits_computable)
      (Computable.const ((0, 0, 0) : CornerTag)))

private theorem pinnedCornerBall_weights {A : Set ℕ} {μ : Measure PlanePoint}
    [IsFiniteMeasure μ] (hμ : PinnedBallMassLowerSemicomputable A μ) :
    ∃ C : ℕ, ∀ r a, μ (cornerBall (r, a)) ≤
      (2 : ℝ≥0∞) ^ (pinnedMeasureScale r + C) *
        (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A (pinnedDyadicCornerIndex (r+2) a) := by
  obtain ⟨c, hc⟩ := oracle_coding_of_lsc A (cornerBallWeight μ) (fun _ => by
    unfold cornerBallWeight
    positivity) (cornerBallWeight_lsc hμ) (cornerBallWeight_summable μ)
  have hbits : Computable (fun w => natBits (cornerIndexOfCode w)) :=
    natBits_computable.comp cornerIndexOfCode_computable
  obtain ⟨d, hd⟩ := oracle_output_map_le A _ hbits
  refine ⟨c + d, fun r a => ?_⟩
  let p : CornerTag := (r, a)
  let j := pinnedDyadicCornerIndex (r+2) a
  let k := oracleNatComplexity A j
  let B := μ (cornerBall p)
  let L := pinnedMeasureScale r
  change B ≤ (2 : ℝ≥0∞) ^ (L + (c+d)) * (2 : ℝ≥0∞)⁻¹ ^ k
  by_cases hB : B = 0
  · simp [hB]
  have hBf : B ≠ ⊤ := (measure_lt_top μ _).ne
  have hp : 0 < cornerBallWeight μ p :=
    mul_pos (ENNReal.toReal_pos hB hBf) (by positivity)
  have hcode : cornerIndexOfCode (natBits (Encodable.encode p)) = j := by
    unfold cornerIndexOfCode
    rw [show decodeBits (natBits (Encodable.encode p)) = Encodable.encode p from
      decodeBits_natBits _, Encodable.encodek]
    rfl
  have hD := hd (natBits (Encodable.encode p)) []
  have hK : k ≤ oracleComplexity A (natBits (Encodable.encode p)) + d := by
    change oracleComplexity A (natBits (cornerIndexOfCode (natBits (Encodable.encode p)))) ≤
      oracleComplexity A (natBits (Encodable.encode p)) + d at hD
    rw [hcode] at hD
    exact hD
  have hKr : (k : ℝ) - ((c+d : ℕ) : ℝ) ≤ Real.logb 2 (cornerBallWeight μ p)⁻¹ := by
    have hcast : (k : ℝ) ≤ (oracleComplexity A (natBits (Encodable.encode p)) : ℝ) + d := by
      exact_mod_cast hK
    push_cast
    linarith only [hcast, hc p hp]
  have hInv := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hp)).mp hKr
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv] at hInv
  have hweight := inv_anti₀ (by positivity : (0 : ℝ) < 2 ^ k / 2 ^ (c+d)) hInv
  rw [inv_inv, inv_div, div_eq_mul_inv, ← inv_pow] at hweight
  have hW : B * (2 : ℝ≥0∞)⁻¹ ^ L ≤
      (2 : ℝ≥0∞)^ (c+d) * (2 : ℝ≥0∞)⁻¹ ^ k := by
    have hb := ENNReal.ofReal_le_ofReal hweight
    change ENNReal.ofReal (B.toReal * (2 : ℝ)⁻¹ ^ L) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (c+d) * (2 : ℝ)⁻¹ ^ k) at hb
    simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ (c+d) by positivity),
      ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2⁻¹ by positivity),
      ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num),
      ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num),
      ENNReal.ofReal_toReal hBf, ENNReal.ofReal_ofNat] using hb
  have hcancel : (2 : ℝ≥0∞) ^ L * (2 : ℝ≥0∞)⁻¹ ^ L = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc
    B = (2 : ℝ≥0∞) ^ L * (B * (2 : ℝ≥0∞)⁻¹ ^ L) := by
      rw [mul_left_comm, hcancel, mul_one]
    _ ≤ (2 : ℝ≥0∞) ^ L * ((2 : ℝ≥0∞) ^ (c+d) * (2 : ℝ≥0∞)⁻¹ ^ k) :=
      mul_le_mul_right hW _
    _ = _ := by rw [← mul_assoc, ← pow_add]

private theorem pinnedMeasureScale_eventually_eight (C : ℕ) :
    ∀ᶠ r : ℕ in atTop,
      ((pinnedMeasureScale r + C + pinnedMeasureScale r : ℕ) : ℝ) ≤
        8 * Real.logb 2 (r : ℝ) := by
  have hlog : Tendsto (fun r : ℕ => Real.logb 2 (r : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually_ge_atTop ((C : ℝ) + 8)] with r hr hC
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (r : ℝ) + 2) (show (r : ℝ) + 2 ≤ 2 * r by linarith)
  rw [Real.logb_mul (by norm_num) (by linarith : (r : ℝ) ≠ 0),
    Real.logb_self_eq_one (by norm_num)] at hb
  push_cast
  linarith only [pinnedMeasureScale_log r, hb, hC, Nat.cast_nonneg (α := ℝ) C]

/-- With one fixed lower-semicomputability oracle for the open-ball masses,
every fixed second oracle saves at most eight binary logarithms, eventually
at almost every point. -/
theorem stullPinned_measureDeficit_ae {μ : Measure PlanePoint} [IsFiniteMeasure μ]
    {A : Set ℕ} (hμ : PinnedBallMassLowerSemicomputable A μ) (J : Set ℕ) :
    ∀ᵐ y ∂μ, ∀ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) : ℝ) +
          8 * Real.logb 2 (r : ℝ) := by
  obtain ⟨C, hC⟩ := pinnedCornerBall_weights hμ
  have hb := pinnedPrecisionDeficit_ae_of_dyadicBallWeights μ A J
    (fun r => pinnedMeasureScale r + C) pinnedMeasureScale hC pinnedMeasureScale_mass
  filter_upwards [hb] with y hy
  obtain ⟨R, hR⟩ := hy
  filter_upwards [eventually_ge_atTop R, pinnedMeasureScale_eventually_eight C] with r hr hp
  have hk := hR r hr
  have hc : (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) : ℝ) +
        ((pinnedMeasureScale r + C + pinnedMeasureScale r : ℕ) : ℝ) := by
    exact_mod_cast (show _ ≤ _ + (pinnedMeasureScale r + C + pinnedMeasureScale r) from by
      simpa only [Nat.add_assoc] using hk)
  linarith only [hc, hp]

/-- The exceptional set in Stull's Lemma 36(ii) is null for each fixed pin. -/
theorem stullPinned_lemma36_measure {μ : Measure PlanePoint} [IsFiniteMeasure μ]
    {A : Set ℕ} (hμ : PinnedBallMassLowerSemicomputable A μ) (x : PlanePoint)
    (E : Set PlanePoint) :
    μ {y : PlanePoint | y ∈ E ∧ ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) y (dyadicRadius r) : ℝ) <
        (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ) -
          8 * Real.logb 2 (r : ℝ)} = 0 := by
  have h := stullPinned_measureDeficit_ae hμ (oracleJoin A (pointOracle x))
  rw [ae_iff] at h
  refine measure_mono_null ?_ h
  intro y hy hevent
  exact hy.2 (hevent.mono fun _ hr => by linarith)

private theorem stullPinned_retention_ae {μ : Measure PlanePoint} [IsFiniteMeasure μ]
    {A : Set ℕ} (hμ : PinnedBallMassLowerSemicomputable A μ) (x : PlanePoint) :
    ∀ᵐ y ∂μ, PinnedConditionC4 A x y := by
  have h := stullPinned_measureDeficit_ae hμ (oracleJoin A (pointOracle x))
  filter_upwards [h] with y hy
  obtain ⟨R, hR⟩ := eventually_atTop.mp hy
  refine ⟨8, by norm_num, max 2 R, fun r hr => ?_⟩
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast (le_trans (le_max_left 2 R) hr)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < r by linarith) (show (r : ℝ) ≤ (r : ℝ) + 2 by linarith)
  linarith only [hR r (le_trans (le_max_right 2 R) hr), hl]

private theorem finite_restrict_hausdorff {E : Set PlanePoint} {s : ℝ≥0}
    (hfin : Measure.hausdorffMeasure (s : ℝ) E < ⊤) :
    IsFiniteMeasure ((Measure.hausdorffMeasure (s : ℝ)).restrict E) := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact hfin

/-- Stull's Lemma 33 for the fixed measure oracle. Uniform lower semicomputability
of open-ball masses is sufficient. -/
theorem stullPinned_measureOracle_lemmaThirtyThree
    {E : Set PlanePoint} {s : ℝ≥0} (hE : IsCompact E) (hs : 1 < (s : ℝ))
    (hpos : 0 < Measure.hausdorffMeasure (s : ℝ) E)
    (hfin : Measure.hausdorffMeasure (s : ℝ) E < ⊤) (A : Set ℕ)
    (hA : PinnedBallMassLowerSemicomputable A ((Measure.hausdorffMeasure (s : ℝ)).restrict E)) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B ∪ ((Measure.hausdorffMeasure (s : ℝ)).restrict E).support →
        ∃ y ∈ E, PinnedConditions (s : ℝ) A x y := by
  let _ := finite_restrict_hausdorff hfin
  exact stullPinned_lemma33_of_retention hE hs hpos A (stullPinned_retention_ae hA)

/-- The measure-computability form of Stull's Lemma 30.
The same fixed oracle supplies the witness for every pin off the exceptional set. -/
theorem stullPinned_measureOracle_lemmaThirty
    {E : Set PlanePoint} {s : ℝ≥0} (hE : IsCompact E) (hs : 1 < (s : ℝ))
    (hpos : 0 < Measure.hausdorffMeasure (s : ℝ) E)
    (hfin : Measure.hausdorffMeasure (s : ℝ) E < ⊤) (A : Set ℕ)
    (hA : PinnedBallMassLowerSemicomputable A ((Measure.hausdorffMeasure (s : ℝ)).restrict E)) :
    ∃ B : Set PlanePoint, dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B → ∃ y ∈ E, PinnedConditions (s : ℝ) A x y := by
  let _ := finite_restrict_hausdorff hfin
  exact stullPinned_lemma30_of_retention hE hs hpos A (stullPinned_retention_ae hA)

end

end Kolmogorov.PointToSet
