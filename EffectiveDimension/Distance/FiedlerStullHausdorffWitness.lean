/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanPositive
import EffectiveDimension.Distance.PinnedFrostmanWitness
import EffectiveDimension.Oracle.LSCCalculus
import EffectiveDimension.OuterMeasure.DyadicCubes
import EffectiveDimension.Projections.RadialOracleRetention
import EffectiveDimension.Projections.StullOptimalOracleLemma12
import EffectiveDimension.Projections.UniformProjectionIntegerDichotomy
import KolmogorovMathlib.StoppingComplexity.CeilLog

/-!
# Hausdorff-measure witnesses for prescribed oracles

Fiedler–Stull, *Dimension of pinned distance sets for semi-regular sets*,
arXiv:2309.11701, Lemmas 38 and 39. Lower semicomputability of rational-ball masses
in the prescribed oracle suffices for retention against every additional
oracle. A Frostman measure of the same exponent, absolutely continuous with
respect to the restricted Hausdorff measure, supplies the radial projection
estimate. The fixed-oracle form of Lemma 39 uses this measure hypothesis
and two Frostman witnesses with disjoint supports.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Kolmogorov.LSCCalculus Kolmogorov.ComputableReals Filter MeasureTheory Set
open scoped ENNReal NNReal Computability

private noncomputable def pinnedGridMass (μ : Measure PlanePoint) (q : ℕ × BitString) : ℝ≥0∞ :=
  μ {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y q.1) = q.2}

/-- Rational open-ball masses have uniformly enumerable rational lower cuts
in the oracle `A`. -/
def PinnedBallMeasureLowerSemicomputableIn (A : Set ℕ) (μ : Measure PlanePoint) : Prop :=
  IsLowerSemicomputableIn A fun b : CompactRationalBall 2 =>
    (μ (compactRationalOpenBall 2 b)).toReal

/-- Uniform relative computability of rational open-ball masses supplies
the lower cuts required for retention. -/
theorem PinnedBallMeasureLowerSemicomputableIn.of_computable {A : Set ℕ} {μ : Measure PlanePoint}
    (h : IsComputableRealFamilyIn A (fun b : CompactRationalBall 2 =>
      (μ (compactRationalOpenBall 2 b)).toReal)) : PinnedBallMeasureLowerSemicomputableIn A μ := by
  obtain ⟨q, hq, herr⟩ := h
  have hc : IsCompRealIn A (fun b : CompactRationalBall 2 =>
      (μ (compactRationalOpenBall 2 b)).toReal) :=
    ⟨q, hq, fun b n => by simpa only [one_div] using (herr b n).le⟩
  exact hc.weak.lsc

private abbrev DyadicBallIndex := ℕ × (Fin 2 → ℤ)

private def pinnedDyadicBall (q : DyadicBallIndex) : CompactRationalBall 2 :=
  (stullCornerVec q.1 q.2, 2 * ratOfDyadic 1 q.1)

private theorem pinnedDyadicBall_computable : Computable pinnedDyadicBall := by
  have hcorner : Computable (fun q : DyadicBallIndex => stullCornerVec q.1 q.2) :=
    ((rationalEuclideanVectorDecode_computable 2).comp (stullCornerCode_computable 2)).of_eq
      (fun q => rationalEuclideanVectorDecode_code 2 (stullCornerVec q.1 q.2))
  have hrad := computable₂_ratMul.comp (Computable.const (2 : ℚ))
    (computable_dyadic.comp (Computable.fst : Computable (Prod.fst : DyadicBallIndex → ℕ)))
  exact hcorner.pair hrad

private theorem pinnedDyadicBall_spec (r : ℕ) (a : Fin 2 → ℤ) :
    compactRationalOpenBall 2 (pinnedDyadicBall (r, a)) =
      Metric.ball (rationalEuclideanPoint (stullCornerVec r a)) (2 * dyadicRadius r) := by
  change Metric.ball (rationalEuclideanPoint (stullCornerVec r a))
    ((2 * ratOfDyadic 1 r : ℚ) : ℝ) = _
  simp only [Rat.cast_mul, Rat.cast_ofNat, ratOfDyadic_one_cast, one_div, dyadicRadius]

private theorem dyadicCubeAddress_stullCorner (r : ℕ) (a : Fin 2 → ℤ) :
    dyadicCubeAddress r (rationalEuclideanPoint (stullCornerVec r a)) = a := by
  funext i
  rw [dyadicCubeAddress, rationalEuclideanPoint_apply, stullCornerVec, Rat.cast_mul,
    Rat.cast_intCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat, mul_left_comm,
    mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ r ≠ 0), mul_one, Int.floor_intCast]

private noncomputable def pinnedDyadicBallOffsets : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-2 : ℤ) 2

/-- One row of rational grid balls has bounded multiplicity under any measure. -/
private theorem pinnedDyadicBallRow_le (μ : Measure PlanePoint) (r : ℕ) :
    (∑' a : Fin 2 → ℤ, μ (compactRationalOpenBall 2 (pinnedDyadicBall (r, a)))) ≤
      (pinnedDyadicBallOffsets.card : ℝ≥0∞) * μ univ := by
  let S := pinnedDyadicBallOffsets
  have hcover (a : Fin 2 → ℤ) : compactRationalOpenBall 2 (pinnedDyadicBall (r, a)) ⊆
      ⋃ b ∈ S, dyadicCube r (a + b) := by
    rw [pinnedDyadicBall_spec]
    intro y hy
    let b := dyadicCubeAddress r y - a
    have hscale : (2 : ℝ) ^ r * (2 * dyadicRadius r) ≤ ((2 : ℤ) : ℝ) := by
      rw [dyadicRadius, inv_pow, ← mul_assoc, mul_comm ((2 : ℝ) ^ r) 2, mul_assoc,
        mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ r ≠ 0), mul_one, Int.cast_ofNat]
    have hnear (i : Fin 2) : |b i| ≤ 2 := by
      have hh := abs_dyadicCubeAddress_sub_le_of_mem_ball r hy hscale i
      simpa only [b, Pi.sub_apply, dyadicCubeAddress_stullCorner] using hh
    have hb : b ∈ S := by
      simp only [S, pinnedDyadicBallOffsets, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => abs_le.mp (hnear i)
    exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, by
      change dyadicCubeAddress r y = a + b
      dsimp only [b]
      abel⟩⟩
  have hcell (a : Fin 2 → ℤ) : dyadicCube r a = stullCube 2 r a := by
    ext y
    simp only [dyadicCube, dyadicCubeAddress, stullCube, mem_ofPred_eq, funext_iff, mul_comm]
  have hrow : (∑' a : Fin 2 → ℤ, μ (dyadicCube r a)) ≤ μ univ := by
    have hdis : Pairwise (Function.onFun Disjoint (stullCube 2 r)) := by
      intro a b hab
      exact stullCube_disjoint hab
    simp_rw [hcell]
    rw [← measure_iUnion hdis (stullCube_measurableSet r)]
    exact measure_mono (subset_univ _)
  calc
    _ ≤ ∑' a : Fin 2 → ℤ, ∑ b ∈ S, μ (dyadicCube r (a + b)) :=
      ENNReal.tsum_le_tsum fun a => (measure_mono (hcover a)).trans (measure_biUnion_finset_le _ _)
    _ = ∑' a : Fin 2 → ℤ, ∑' b : S, μ (dyadicCube r (a + b.1)) := by
      apply tsum_congr
      intro a
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort S (fun b : Fin 2 → ℤ => μ (dyadicCube r (a + b)))).symm
    _ = ∑' b : S, ∑' a : Fin 2 → ℤ, μ (dyadicCube r (a + b.1)) := ENNReal.tsum_comm
    _ ≤ ∑' _b : S, μ univ := by
      refine ENNReal.tsum_le_tsum fun b => ?_
      let shift : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
        ⟨fun a => a + b.1, fun a => a - b.1, fun a => by
          funext i
          change a i + b.1 i - b.1 i = a i
          omega, fun a => sub_add_cancel a b.1⟩
      exact (shift.tsum_eq (fun a => μ (dyadicCube r a))).trans_le hrow
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

private theorem pinnedGridMass_le_dyadicBall (μ : Measure PlanePoint) (r : ℕ) (w : BitString)
    (y : PlanePoint) (hy : rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w) :
    pinnedGridMass μ (r, w) ≤
      μ (compactRationalOpenBall 2 (pinnedDyadicBall (r, stullFloorVec y r))) := by
  apply measure_mono
  intro z hz
  have hz' : rationalEuclideanVectorCode 2 (realDyadicGrid z r) = w := hz
  have hgrid : realDyadicGrid z r = realDyadicGrid y r := by
    simpa only [rationalEuclideanVectorDecode_code] using
      congrArg (rationalEuclideanVectorDecode 2) (hz'.trans hy.symm)
  rw [pinnedDyadicBall_spec, Metric.mem_ball, ← realDyadicGrid_eq_cornerVec, ← hgrid, dist_comm]
  exact (realDyadicGrid_dist_le z r).trans_lt (mul_lt_mul_of_pos_right
    ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)) (dyadicRadius_pos r))

private theorem pinnedMeasureScaleDyadic_computable (k : ℕ) :
    Computable (fun r : ℕ => ratOfDyadic 1 (pinnedMeasureScale r + k)) := by
  have hscale : Computable pinnedMeasureScale :=
    (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_clogTwo.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))).to_comp
  exact computable_dyadic.comp (Primrec.nat_add.to_comp.comp hscale (Computable.const k))

/-- The prescribed oracle retains almost every point of a finite measure if
it lower-semicomputes its rational open-ball masses. The extra oracle is
fixed before the almost-everywhere quantifier. -/
theorem pinnedRetains_ae_of_ballMassLowerSemicomputable
    (μ : Measure PlanePoint) [IsFiniteMeasure μ] (A J : Set ℕ)
    (hA : PinnedBallMeasureLowerSemicomputableIn A μ) :
    ∀ᵐ y ∂μ, OracleRetention A J y := by
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (measure_lt_top μ univ).ne
  let c : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ k
  have hcne : c ≠ 0 := pow_ne_zero _ (by norm_num)
  let ν : Measure PlanePoint := c • μ
  have hν : ν univ ≤ 1 := by
    have hbound : μ univ ≤ (2 : ℝ≥0∞) ^ k :=
      hk.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
    change (c • μ) univ ≤ 1
    rw [Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul' le_rfl hbound).trans_eq ?_
    rw [show c = (2 : ℝ≥0∞)⁻¹ ^ k from rfl, ← mul_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  let U (q : DyadicBallIndex) := compactRationalOpenBall 2 (pinnedDyadicBall q)
  let p (q : DyadicBallIndex) := μ (U q) * (2 : ℝ≥0∞)⁻¹ ^ (pinnedMeasureScale q.1 + k)
  have hp (q : DyadicBallIndex) :
      p q = ν (U q) * (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale q.1 := by
    simp only [p, ν, Measure.smul_apply, smul_eq_mul, pow_add, c]
    ac_rfl
  have hsum : (∑' q, p q) < ⊤ := by
    rw [ENNReal.tsum_prod']
    simp_rw [hp, ENNReal.tsum_mul_right]
    refine (ENNReal.tsum_le_tsum (fun r =>
      mul_le_mul' (pinnedDyadicBallRow_le ν r) le_rfl)).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness)
      (hν.trans_lt ENNReal.one_lt_top)) pinnedMeasureScale_mass
  have hsumReal : Summable (fun q => (p q).toReal) := ENNReal.summable_toReal hsum.ne
  have hlsc : IsLowerSemicomputableIn A (fun q => (p q).toReal) := by
    let a (q : DyadicBallIndex) := (μ (U q)).toReal
    let b (q : DyadicBallIndex) := ratOfDyadic 1 (pinnedMeasureScale q.1 + k)
    have ha0 (q : DyadicBallIndex) : 0 ≤ a q := ENNReal.toReal_nonneg
    have hbcast (q : DyadicBallIndex) : (b q : ℝ) = ((2 : ℝ)⁻¹) ^ (pinnedMeasureScale q.1 + k) := by
      simp only [b, ratOfDyadic_one_cast, one_div]
    have hb0 (q : DyadicBallIndex) : 0 ≤ (b q : ℝ) := by rw [hbcast]; positivity
    have haLsc : IsLowerSemicomputableIn A a := by
      change IsLowerSemicomputableIn A (fun b : CompactRationalBall 2 =>
        (μ (compactRationalOpenBall 2 b)).toReal) at hA
      exact hA.comp ((pinnedDyadicBall_computable.comp Computable.fst).pair Computable.snd).computableIn
    have ha : IsLSCApproxIn A a := (IsLowerSemicomputableIn.weak ha0 haLsc).approx
    have hb : IsLSCApproxIn A (fun q => (b q : ℝ)) := by
      refine ⟨fun z => b z.1, ?_, fun _ _ => le_rfl, fun _ _ => le_rfl, fun q t ht => ⟨0, ?_⟩⟩
      · exact ((pinnedMeasureScaleDyadic_computable k).comp
          (Computable.fst.comp Computable.fst)).computableIn
      · change t < b q
        exact (Rat.cast_lt (K := ℝ)).mp ht
    have hprod := (ha.mul hb ha0 hb0).lsc
    simpa only [p, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, a, hbcast] using hprod
  obtain ⟨C, hC⟩ := oracle_coding_of_lsc A (fun q => (p q).toReal)
    (fun _ => ENNReal.toReal_nonneg) hlsc hsumReal
  obtain ⟨D, hD⟩ := oracle_output_map_le A (stullCornerOfCode 2) (stullCornerOfCode_computable 2)
  have hdom (r : ℕ) (w : BitString) : pinnedGridMass ν (r, w) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - (pinnedMeasureScale r + (C + D))) := by
    let K := oracleComplexity A w
    let s := pinnedMeasureScale r
    have hcell_le : pinnedGridMass ν (r, w) ≤ 1 := (measure_mono (subset_univ _)).trans hν
    by_cases hzero : pinnedGridMass ν (r, w) = 0
    · rw [hzero]; exact bot_le
    by_cases hsmall : K ≤ s + (C + D)
    · simpa only [show oracleComplexity A w - (pinnedMeasureScale r + (C + D)) = 0 from
        Nat.sub_eq_zero_of_le hsmall, pow_zero] using hcell_le
    have hne : {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w}.Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro he
      apply hzero
      change ν {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} = 0
      rw [he, measure_empty]
    obtain ⟨y, hy⟩ := hne
    let q : DyadicBallIndex := (r, stullFloorVec y r)
    have hcell : pinnedGridMass ν (r, w) ≤ ν (U q) := pinnedGridMass_le_dyadicBall ν r w y hy
    have hqfin : ν (U q) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (subset_univ (U q))).trans hν)
    have hqpos : 0 < (ν (U q)).toReal :=
      ENNReal.toReal_pos ((bot_lt_iff_ne_bot.mpr hzero).trans_le hcell).ne' hqfin
    have hppos : 0 < (p q).toReal := by
      rw [hp, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      exact mul_pos hqpos (by positivity)
    have hw : stullCornerCode 2 q = w := by
      have hy' : rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w := hy
      simpa only [q, stullCornerCode, realDyadicGrid_eq_cornerVec] using hy'
    let encoded := natBits (@Encodable.encode _ Primcodable.toEncodable q)
    have hmap : K ≤ oracleComplexity A encoded + D := by
      simpa only [encoded, K, oracleComplexity, stullCornerOfCode_natBits, hw] using hD encoded []
    have hmapR : (K : ℝ) ≤ oracleComplexity A encoded + (D : ℝ) := by exact_mod_cast hmap
    have hcost := hC q hppos
    rw [hp, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Real.logb_inv, Real.logb_mul hqpos.ne' (by positivity), Real.logb_pow, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hcost
    have hlog : Real.logb 2 (ν (U q)).toReal ≤ -((K - (s + (C + D)) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_not_ge hsmall)]
      push_cast
      change _ ≤ -((K : ℝ) - ((pinnedMeasureScale r : ℝ) + (C + D)))
      change (oracleComplexity A encoded : ℝ) ≤
        -(Real.logb 2 (ν (U q)).toReal + (pinnedMeasureScale r : ℝ) * -1) + (C : ℝ) at hcost
      linarith only [hcost, hmapR]
    have hreal := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hqpos).mp hlog
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow] at hreal
    apply hcell.trans
    simpa only [K, s, ENNReal.ofReal_toReal hqfin,
      ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal hreal
  refine (Measure.absolutelyContinuous_smul hcne).ae_le
    (oracleRetention_ae_of_gridWeights ν A J (fun r => pinnedMeasureScale r + (C + D))
      pinnedMeasureScale hdom pinnedMeasureScale_mass ?_)
  refine ⟨4 + C + D, by positivity, fun r => ?_⟩
  push_cast
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  nlinarith only [pinnedMeasureScale_log r,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) C) hL, mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hL]

private theorem pinnedHausdorffExponent_le_two {Y : Set PlanePoint} {s : ℝ≥0}
    (hypos : 0 < (Measure.hausdorffMeasure (s : ℝ)) Y) : (s : ℝ) ≤ 2 := by
  have hsY : (s : ℝ≥0∞) ≤ dimH Y := le_dimH_of_hausdorffMeasure_ne_zero hypos.ne'
  have hY₂ : dimH Y ≤ 2 := by
    calc
      dimH Y ≤ dimH (Set.univ : Set PlanePoint) := dimH_mono (Set.subset_univ Y)
      _ = 2 := by rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
  exact_mod_cast hsY.trans hY₂

private theorem pinnedFrostmanWitness_ac_restrict {Y : Set PlanePoint} {s : ℝ≥0}
    (m : FrostmanMeasureWitness Y s) :
    m.measure ≪ (Measure.hausdorffMeasure (s : ℝ)).restrict Y := by
  have hr : m.measure.restrict Y = m.measure :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr m.supported)
  exact hr ▸ m.absolutelyContinuous_hausdorff.restrict Y

private theorem pinnedSmallDimensionSet_le (A : Set ℕ) (dx : ℝ) :
    dimH {x : PlanePoint |
      (staticPointDimensions (euclideanPresentation 2) A x).1 ≤ ENNReal.ofReal dx} ≤
      ENNReal.ofReal dx :=
  (hausdorffLeSupPointDimension (euclideanPresentation 2) _ A).trans (iSup₂_le fun _ hx => hx)

private theorem pinnedHausdorffWitness_at {Y : Set PlanePoint} {s : ℝ≥0} {dx : ℝ}
    (m : FrostmanMeasureWitness Y s) {A B : Set ℕ} {x : PlanePoint} (hdx : 1 < dx)
    (hxDim : ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hxm : x ∉ m.measure.support) (hproj : radialPushforward m.measure x ≪ planarArcLength)
    (hr : ∀ J : Set ℕ, ∀ᵐ y ∂m.measure, OracleRetention A J y) :
    ∃ y ∈ Y, x ≠ y ∧
      ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
      PinnedConditionC3 (s : ℝ) A y ∧ PinnedConditionC2 A x y ∧
      OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y ∧
      PinnedConditionC5 A (pinnedRadialDirection x y) y := by
  have hC1 : PinnedConditionC1 A x := by
    have hc : (1 : ℝ≥0∞) < ENNReal.ofReal dx := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < dx)).mpr hdx
    exact hc.trans hxDim
  have hcore := pinnedConditionsC1C4_ae_oneMeasure m (d := (s : ℝ))
    (le_of_eq ENNReal.ofReal_coe_nnreal) pinnedArcDirectionConull x hxm hC1 hproj
    (hr (oracleJoin A (pointOracle x)))
  let : NeBot (ae m.measure) := ae_neBot.mpr m.nonzero
  obtain ⟨y, ⟨hy, hw⟩, hrB⟩ := (hcore.and (hr (oracleJoin (oracleJoin A (pointOracle x)) B))).exists
  have hfull := pinned28Lemma31_of_projection hw (stullProjectionUniform A x)
  exact ⟨y, hy, hw.1, hxDim, hw.2.2.2.1, hw.2.2.1, hrB, hfull.2⟩

/-- **Fiedler–Stull (2309.11701), Lemma 38.** For the fixed base oracle
and every extra oracle, all pins outside the measure support and one set
of dimension at most `dx` have a witness satisfying (C1)–(C4) of §5. -/
theorem fiedlerStull2309_lemma38 {Y : Set PlanePoint} (hY : IsCompact Y) {s : ℝ≥0} {dx : ℝ}
    (hs : 1 < (s : ℝ)) (hdx : 1 < dx)
    (hypos : 0 < (Measure.hausdorffMeasure (s : ℝ)) Y)
    (hyfin : (Measure.hausdorffMeasure (s : ℝ)) Y < ⊤)
    (A : Set ℕ)
    (hA : PinnedBallMeasureLowerSemicomputableIn A ((Measure.hausdorffMeasure (s : ℝ)).restrict Y)) :
    ∃ G : Set PlanePoint, dimH G ≤ ENNReal.ofReal dx ∧
      ∀ x : PlanePoint, x ∉ ((Measure.hausdorffMeasure (s : ℝ)).restrict Y).support ∪ G →
        ∀ B : Set ℕ, ∃ y ∈ Y, x ≠ y ∧
          ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
          PinnedConditionC3 (s : ℝ) A y ∧ PinnedConditionC2 A x y ∧
          OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y ∧
          PinnedConditionC5 A (pinnedRadialDirection x y) y := by
  let μ := (Measure.hausdorffMeasure (s : ℝ)).restrict Y
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter] using hyfin⟩
  obtain ⟨m⟩ := frostmanMeasureExists_of_hausdorffMeasure_pos hY (t := s)
    (by exact_mod_cast zero_lt_one.trans hs) hypos
  let : IsFiniteMeasure m.measure := m.finite
  have hmY : m.measure.support ⊆ Y :=
    Measure.support_subset_of_isClosed hY.isClosed (mem_ae_iff.mpr m.supported)
  have hmcompact : IsCompact m.measure.support := hY.of_isClosed_subset Measure.isClosed_support hmY
  have hac : m.measure ≪ μ := pinnedFrostmanWitness_ac_restrict m
  obtain ⟨G₀, -, hG₀, hproj⟩ := orponen_radial_exceptional_frostman m.measure hmcompact m.growth hs
    (pinnedHausdorffExponent_le_two hypos)
  let bad := {x : PlanePoint |
    (staticPointDimensions (euclideanPresentation 2) A x).1 ≤ ENNReal.ofReal dx}
  refine ⟨G₀ ∪ bad, ?_, ?_⟩
  · rw [dimH_union]
    exact max_le (hG₀.trans (ENNReal.ofReal_le_ofReal (by linarith))) (pinnedSmallDimensionSet_le A dx)
  · intro x hx B
    have hnot (h : x ∈ G₀ ∪ bad) : False := hx (Or.inr h)
    have hxDim : ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 :=
      lt_of_not_ge fun h => hnot (Or.inr h)
    have hxμ : x ∉ μ.support := fun h => hx (Or.inl h)
    have hxm : x ∉ m.measure.support := fun h => hxμ (hac.support_mono h)
    exact pinnedHausdorffWitness_at m hdx hxDim hxm
      (hproj x fun h => h.elim (fun hG => hnot (Or.inl hG)) hxm)
      (fun J => hac.ae_le (pinnedRetains_ae_of_ballMassLowerSemicomputable μ A J hA))

/-- A single subcritical Frostman witness with retention for the prescribed
oracle suffices for Fiedler–Stull, arXiv:2309.11701, Lemma 39. Both radial
exceptional sets come from restrictions of that same measure. -/
theorem fiedlerStull2309_lemma39_of_retainingFrostman {Y : Set PlanePoint} (hY : IsCompact Y)
    {s : ℝ≥0} {dx : ℝ} (hs : 1 < (s : ℝ)) (hs₂ : (s : ℝ) ≤ 2) (hdx : 1 < dx)
    (m : FrostmanMeasureWitness Y s) (A : Set ℕ)
    (hret : ∀ J : Set ℕ, ∀ᵐ y ∂m.measure, OracleRetention A J y) :
    ∃ G : Set PlanePoint, dimH G ≤ ENNReal.ofReal dx ∧
      ∀ x : PlanePoint, x ∉ G → ∀ B : Set ℕ,
        ∃ y ∈ Y, x ≠ y ∧
          ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
          PinnedConditionC3 (s : ℝ) A y ∧ PinnedConditionC2 A x y ∧
          OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y ∧
          PinnedConditionC5 A (pinnedRadialDirection x y) y := by
  obtain ⟨m₀, m₁, hc₀, hc₁, ha₀, ha₁, hdis⟩ := m.exists_disjoint_restrictions hY
  let : IsFiniteMeasure m₀.measure := m₀.finite
  let : IsFiniteMeasure m₁.measure := m₁.finite
  obtain ⟨G₀, -, hG₀, hp₀⟩ := orponen_radial_exceptional_frostman m₀.measure hc₀ m₀.growth hs hs₂
  obtain ⟨G₁, -, hG₁, hp₁⟩ := orponen_radial_exceptional_frostman m₁.measure hc₁ m₁.growth hs hs₂
  let bad := {x : PlanePoint |
    (staticPointDimensions (euclideanPresentation 2) A x).1 ≤ ENNReal.ofReal dx}
  have hbound : ENNReal.ofReal (2 - (s : ℝ)) ≤ ENNReal.ofReal dx :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(G₀ ∪ G₁) ∪ bad, ?_, ?_⟩
  · rw [dimH_union, dimH_union]
    exact max_le (max_le (hG₀.trans hbound) (hG₁.trans hbound)) (pinnedSmallDimensionSet_le A dx)
  · intro x hx B
    have hxDim : ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 :=
      lt_of_not_ge fun h => hx (Or.inr h)
    by_cases hxm₀ : x ∈ m₀.measure.support
    · have hxm₁ : x ∉ m₁.measure.support := fun h => Set.disjoint_left.mp hdis hxm₀ h
      exact pinnedHausdorffWitness_at m₁ hdx hxDim hxm₁
        (hp₁ x fun h => h.elim (fun hG => hx (Or.inl (Or.inr hG))) hxm₁) (fun J => ha₁.ae_le (hret J))
    · exact pinnedHausdorffWitness_at m₀ hdx hxDim hxm₀
        (hp₀ x fun h => h.elim (fun hG => hx (Or.inl (Or.inl hG))) hxm₀) (fun J => ha₀.ae_le (hret J))

/-- **Fiedler–Stull (2309.11701), Lemma 39 with measure computability.** If
the prescribed oracle lower-semicomputes the rational open-ball masses of
the restricted Hausdorff measure, one exceptional set works for every extra
oracle, and pins in the support of the original measure are allowed. -/
theorem fiedlerStull2309_lemma39_of_measureOracle {Y : Set PlanePoint} (hY : IsCompact Y)
    {s : ℝ≥0} {dx : ℝ} (hs : 1 < (s : ℝ)) (hdx : 1 < dx)
    (hypos : 0 < (Measure.hausdorffMeasure (s : ℝ)) Y)
    (hyfin : (Measure.hausdorffMeasure (s : ℝ)) Y < ⊤)
    (A : Set ℕ)
    (hA : PinnedBallMeasureLowerSemicomputableIn A ((Measure.hausdorffMeasure (s : ℝ)).restrict Y)) :
    ∃ G : Set PlanePoint, dimH G ≤ ENNReal.ofReal dx ∧
      ∀ x : PlanePoint, x ∉ G → ∀ B : Set ℕ,
        ∃ y ∈ Y, x ≠ y ∧
          ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
          PinnedConditionC3 (s : ℝ) A y ∧ PinnedConditionC2 A x y ∧
          OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y ∧
          PinnedConditionC5 A (pinnedRadialDirection x y) y := by
  let μ := (Measure.hausdorffMeasure (s : ℝ)).restrict Y
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter] using hyfin⟩
  obtain ⟨m⟩ := frostmanMeasureExists_of_hausdorffMeasure_pos hY (t := s)
    (by exact_mod_cast zero_lt_one.trans hs) hypos
  exact fiedlerStull2309_lemma39_of_retainingFrostman hY hs
    (pinnedHausdorffExponent_le_two hypos) hdx m A fun J =>
      (pinnedFrostmanWitness_ac_restrict m).ae_le
        (pinnedRetains_ae_of_ballMassLowerSemicomputable μ A J hA)

end Kolmogorov.PointToSet
