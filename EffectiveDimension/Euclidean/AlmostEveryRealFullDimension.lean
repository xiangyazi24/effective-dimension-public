/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales
import KolmogorovMathlib.Complexity.KolmogorovLevin.ShortDescriptions
import KolmogorovMathlib.AlgorithmicRandomness.LSCAux
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Almost every real number has full dimension relative to any oracle

For every oracle `B`, Lebesgue-almost every `x ∈ [0, 1]` has lower and upper point dimension
equal to `1` relative to `B`.

Every strict sublevel `{x | dim^B x < s}` with `s < 1` has Hausdorff dimension at most `s` by the
point-to-set bound for the real presentation, hence Lebesgue measure zero
(`real_lower_dimension_sublevel_null`). Taking `s = 1 - 1 / (n + 1)` and a countable union gives
that almost every point of `[0, 1]` has lower dimension at least `1` (`edFullRealDimensionAE`);
together with `real_point_dimension_upper_le_one` and the inequality between the lower and the
upper dimension this gives `real_point_dimensions_ae`.

Reference: J. H. Lutz and N. Lutz (2018), arXiv:1511.00442, point-to-set principle for the real line.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open Kolmogorov
open scoped Topology ENNReal Computability

/-- A self-delimiting description of a dyadic rational: the first field gives
the precision, and the second field gives its fixed-width numerator. -/
private def dyadicRationalDecoder : Map := fun pr ↦
  if pr.1 = pairCode (decodeFirst pr.1) (decodeSecond pr.1) ∧
      (decodeSecond pr.1).length = decodeBits (decodeFirst pr.1) + 1
  then Part.some (natBits (Encodable.encode
    ((decodeBits (decodeSecond pr.1) : ℚ) /
      (2 : ℚ) ^ decodeBits (decodeFirst pr.1))))
  else Part.none

/-- The dyadic decoder reads a numerator of exactly one more bit than its
precision index, and outputs the corresponding rational code. -/
private lemma dyadicRationalDecoder_produces (m : ℕ) (w y : BitString)
    (hw : w.length = m + 1) :
    produces dyadicRationalDecoder (pairCode (natBits m) w) y
      (natBits (Encodable.encode ((decodeBits w : ℚ) / (2 : ℚ) ^ m))) := by
  change _ ∈ (if _ then _ else _)
  have hfirst : (pairCode (natBits m) w, y).1 =
      pairCode (natBits m) w := rfl
  have hm : decodeBits (natBits m) = m := decodeBits_natBits m
  rw [hfirst, decodeFirst_pairCode, decodeSecond_pairCode, hm, hw]
  simp only [and_self, ↓reduceIte]
  exact ⟨trivial, rfl⟩

/-- The dyadic decoder has a prefix-free program domain because it parses
the first field self-delimitingly and fixes the length of the second. -/
private lemma dyadicRationalDecoder_isPrefixMachine :
    IsPrefixMachine dyadicRationalDecoder := by
  intro y p hp q hq hpre
  change (dyadicRationalDecoder (p, y)).Dom at hp
  change (dyadicRationalDecoder (q, y)).Dom at hq
  dsimp [dyadicRationalDecoder] at hp hq
  split_ifs at hp with hpvalid
  · split_ifs at hq with hqvalid
    · have hparsed :
          decodeFirst p = decodeFirst q ∧ decodeSecond p <+: decodeSecond q := by
        obtain ⟨r, hr⟩ := hpre
        have hr2 : p ++ r = q := hr
        rw [hpvalid.1, hqvalid.1] at hr2
        have hn := natCode_append_inj
          (by simpa [pairCode, List.append_assoc] using hr2)
        obtain ⟨hx, hpq⟩ := List.append_inj hn.2 hn.1
        exact ⟨hx, ⟨r, hpq⟩⟩
      have hlen : (decodeSecond p).length = (decodeSecond q).length := by
        rw [hpvalid.2, hqvalid.2, hparsed.1]
      have hsuffix : decodeSecond p = decodeSecond q :=
        hparsed.2.eq_of_length hlen
      rw [hpvalid.1, hqvalid.1, hparsed.1, hsuffix]
    · exact False.elim hq
  · exact False.elim hp

/-- Dyadic rational decoding is a partial recursive operation relative to
every oracle. -/
private lemma dyadicRationalDecoder_isDecompressorIn (O : ℕ →. ℕ) :
    IsDecompressorIn O dyadicRationalDecoder := by
  unfold IsDecompressorIn
  rw [RecursiveIn.iff_nat]
  have hfirst : Primrec (fun pr : BitString × BitString ↦
      decodeFirst pr.1) :=
    CodedFiniteDistribution.decodeFirst_primrec.comp Primrec.fst
  have hsecond : Primrec (fun pr : BitString × BitString ↦
      decodeSecond pr.1) :=
    CodedFiniteDistribution.decodeSecond_primrec.comp Primrec.fst
  have hpair : Primrec (fun pr : BitString × BitString ↦
      pairCode (decodeFirst pr.1) (decodeSecond pr.1)) :=
    CodedFiniteDistribution.pairCode_primrec.comp hfirst hsecond
  have hguard : Computable (fun pr : BitString × BitString ↦
      decide (pr.1 = pairCode (decodeFirst pr.1) (decodeSecond pr.1) ∧
        (decodeSecond pr.1).length = decodeBits (decodeFirst pr.1) + 1)) :=
    (PrimrecPred.and (Primrec.eq.comp Primrec.fst hpair)
      (Primrec.eq.comp (Primrec.list_length.comp hsecond)
        (Primrec.nat_add.comp (primrec_decodeBits.comp hfirst)
          (Primrec.const 1)))).decide.to_comp
  have hnum : Computable (fun pr : BitString × BitString ↦
      decodeBits (decodeSecond pr.1)) :=
    (primrec_decodeBits.comp hsecond).to_comp
  have hexp : Computable (fun pr : BitString × BitString ↦
      decodeBits (decodeFirst pr.1)) :=
    (primrec_decodeBits.comp hfirst).to_comp
  have hrat : Computable (fun pr : BitString × BitString ↦
      (decodeBits (decodeSecond pr.1) : ℚ) /
        (2 : ℚ) ^ decodeBits (decodeFirst pr.1)) :=
    (lscComputable_dyadicRat.comp (hnum.pair hexp)).of_eq (fun _ ↦ rfl)
  have hout : Computable (fun pr : BitString × BitString ↦
      natBits (Encodable.encode
        ((decodeBits (decodeSecond pr.1) : ℚ) /
          (2 : ℚ) ^ decodeBits (decodeFirst pr.1)))) :=
    by
      change Computable (fun pr : BitString × BitString ↦
        natBits (ratCode
          ((decodeBits (decodeSecond pr.1) : ℚ) /
            (2 : ℚ) ^ decodeBits (decodeFirst pr.1))))
      exact natBits_computable.comp (computable_ratCode.comp hrat)
  have hrun : PartrecIn {O} (fun pr : BitString × BitString ↦
      Part.some (natBits (Encodable.encode
        ((decodeBits (decodeSecond pr.1) : ℚ) /
          (2 : ℚ) ^ decodeBits (decodeFirst pr.1))))) :=
    hout.partrec.partrecIn
  exact (PartrecIn.cond hguard.computableIn hrun PartrecIn.none).of_eq
    (fun pr ↦ by
      dsimp [dyadicRationalDecoder]
      simp only [Bool.cond_decide])

/-- The optimal oracle prefix machine describes the dyadic rational
\(j/2^m\), for \(j<2^{m+1}\), in at most
\(m+2\log_2(m+1)+O_B(1)\) bits. -/
private lemma oracleNatComplexity_dyadicRational_le (B : Set ℕ) :
    ∃ c : ℕ, ∀ m j : ℕ, j < 2 ^ (m + 1) →
      oracleNatComplexity B
        (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m)) ≤
          m + 2 * (Nat.bits m).length + c := by
  obtain ⟨c, hc⟩ := (exists_optimalOraclePrefix_spec B).2.2
    dyadicRationalDecoder
    (dyadicRationalDecoder_isDecompressorIn (charOracle B))
    dyadicRationalDecoder_isPrefixMachine
  refine ⟨c + 2, ?_⟩
  intro m j hj
  have hbits : (Nat.bits j).length ≤ m + 1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hj
  let w : BitString := Kolmogorov.ShortDescriptions.padBits j (m + 1)
  have hw : w.length = m + 1 :=
    Kolmogorov.ShortDescriptions.padBits_length j (m + 1) hbits
  have hdecode : decodeBits w = j :=
    Kolmogorov.ShortDescriptions.padBits_decodeBits j (m + 1)
  have hprod : produces dyadicRationalDecoder
      (pairCode (natBits m) w) []
      (natBits (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m))) := by
    simpa only [hdecode] using
      (dyadicRationalDecoder_produces m w [] hw)
  have hcost :
      (oracleNatComplexity B
        (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m)) : ENat) ≤
        ((2 * (Nat.bits m).length + 1 + (m + 1) + c : ℕ) : ENat) := by
    calc
      _ = oraclePrefixComplexity B
          (natBits (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m))) [] :=
        oraclePrefixComplexity_coe B _ []
      _ ≤ KP dyadicRationalDecoder
          (natBits (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m))) [] + c :=
        hc _ []
      _ ≤ ((pairCode (natBits m) w).length : ENat) + c := by
        gcongr
        exact KP_le_programLength_of_produces hprod
      _ = ((2 * (Nat.bits m).length + 1 + (m + 1) + c : ℕ) : ENat) := by
        rw [length_pairCode, hw]
        dsimp [natBits]
        push_cast
        ring
  have hnat : oracleNatComplexity B
      (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m)) ≤
        2 * (Nat.bits m).length + 1 + (m + 1) + c :=
    ENat.natCast_le_natCast.mp hcost
  omega

/-- Every point of the closed unit interval is strictly within \(2^{-m}\)
of a rational with denominator \(2^m\) and numerator below \(2^{m+1}\). -/
private lemma exists_dyadic_rational_approximation (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    ∃ j : ℕ, j < 2 ^ (m + 1) ∧
      dist (((j : ℚ) / (2 : ℚ) ^ m : ℚ) : ℝ) x < dyadicRadius m := by
  obtain ⟨hx0, hx1⟩ := hx
  let j : ℕ := ⌊x * (2 : ℝ) ^ m⌋₊
  have hp : 0 < (2 : ℝ) ^ m := by positivity
  have hnonneg : 0 ≤ x * (2 : ℝ) ^ m :=
    mul_nonneg hx0 hp.le
  have hfloor : (j : ℝ) ≤ x * (2 : ℝ) ^ m :=
    Nat.floor_le hnonneg
  have hceil : x * (2 : ℝ) ^ m < (j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hjle : j ≤ 2 ^ m := by
    have hreal : (j : ℝ) ≤ (2 : ℝ) ^ m := by
      calc
        (j : ℝ) ≤ x * (2 : ℝ) ^ m := hfloor
        _ ≤ 1 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hx1 hp.le
        _ = (2 : ℝ) ^ m := one_mul _
    exact_mod_cast hreal
  have hstep : (2 : ℕ) ^ m < 2 ^ (m + 1) := by
    rw [pow_succ]
    have hpow : 0 < (2 : ℕ) ^ m := by positivity
    omega
  have hj : j < 2 ^ (m + 1) := hjle.trans_lt hstep
  have hleft : (j : ℝ) / (2 : ℝ) ^ m ≤ x :=
    (div_le_iff₀ hp).mpr hfloor
  have hright : x < ((j : ℝ) + 1) / (2 : ℝ) ^ m :=
    (lt_div_iff₀ hp).mpr hceil
  have hgap : x - (j : ℝ) / (2 : ℝ) ^ m <
      (2 : ℝ)⁻¹ ^ m := by
    have hsplit :
        ((j : ℝ) + 1) / (2 : ℝ) ^ m =
          (j : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by ring
    rw [hsplit] at hright
    have hgap' : x - (j : ℝ) / (2 : ℝ) ^ m <
        1 / (2 : ℝ) ^ m := by
      linarith only [hright]
    simpa only [one_div, inv_pow] using hgap'
  have hcast : (((j : ℚ) / (2 : ℚ) ^ m : ℚ) : ℝ) =
      (j : ℝ) / (2 : ℝ) ^ m := by
    push_cast
    ring
  have hdist :
      dist (((j : ℚ) / (2 : ℚ) ^ m : ℚ) : ℝ) x <
        dyadicRadius m := by
    rw [Real.dist_eq, hcast, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hleft)]
    exact hgap
  exact ⟨j, hj, hdist⟩

/-- Dyadic truncation gives a uniform \(m+O(\log m)\) upper bound on
the oracle precision complexity of every point of \([0,1]\). -/
private lemma precisionComplexityNat_dyadic_le (B : Set ℕ) :
    ∃ c : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ,
      precisionComplexityNat realPresentation B x (dyadicRadius m) ≤
        m + 2 * (Nat.bits m).length + c := by
  obtain ⟨c, hc⟩ := oracleNatComplexity_dyadicRational_le B
  refine ⟨c, ?_⟩
  intro x hx m
  obtain ⟨j, hj, hclose⟩ := exists_dyadic_rational_approximation x hx m
  let q : ℚ := (j : ℚ) / (2 : ℚ) ^ m
  have hdist : dist (realPresentation.ι (Encodable.encode q)) x <
      dyadicRadius m := by
    simpa [q, realPresentation] using hclose
  have hprec : precisionComplexity realPresentation B x (dyadicRadius m) ≤
      (oracleNatComplexity B (Encodable.encode q) : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le (Encodable.encode q) (iInf_le_of_le hdist le_rfl)
  have hnat : precisionComplexityNat realPresentation B x (dyadicRadius m) ≤
      oracleNatComplexity B (Encodable.encode q) :=
    (ENat.toNat_le_toNat hprec (ENat.natCast_ne_top _)).trans_eq
      (ENat.toNat_natCast _)
  exact hnat.trans (hc m j hj)

/-- For every oracle, the upper constructive dimension of every real in
the unit interval is at most one (Lutz–Lutz, 2018, point-to-set principle). -/
theorem real_point_dimension_upper_le_one (B : Set ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (staticPointDimensions realPresentation B x).2 ≤ (1 : ℝ≥0∞) := by
  obtain ⟨c, hc⟩ := precisionComplexityNat_dyadic_le B
  let k : ℕ → ℕ := fun m ↦
    precisionComplexityNat realPresentation B x (dyadicRadius m)
  let C : ℝ := (c : ℝ) + 2
  have hk : ∀ m : ℕ, (k m : ℝ) ≤
      (m : ℝ) + 2 * Real.logb 2 ((m : ℝ) + 2) + C := by
    intro m
    have hcost : (k m : ℝ) ≤
        (m : ℝ) + 2 * ((Nat.bits m).length : ℝ) + c := by
      exact_mod_cast hc x hx m
    have hlen := length_bits_le_logb_add_one m
    have hlogmono : Real.logb 2 ((m : ℝ) + 1) ≤
        Real.logb 2 ((m : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith)
    dsimp [C]
    linarith
  have hlog : Tendsto (fun m : ℕ ↦
      Real.logb 2 ((m : ℝ) + 2) / (m : ℝ)) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_logb_div_mul_add_atTop
      (b := 2) 1 (-2) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using H
  have hC : Tendsto (fun m : ℕ ↦ C / (m : ℝ)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop tendsto_natCast_atTop_atTop C
  have hratio : Tendsto (fun m : ℕ ↦
      1 + 2 * (Real.logb 2 ((m : ℝ) + 2) / (m : ℝ)) +
        C / (m : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (hlog.const_mul 2)).add hC
  have hreal : Tendsto (fun m : ℕ ↦
      ((m : ℝ) + 2 * Real.logb 2 ((m : ℝ) + 2) + C) / (m : ℝ))
      atTop (𝓝 1) := by
    apply hratio.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm']
  have hpos : ∀ m, 0 < dyadicRadius m := dyadicRadius_pos
  have hzero : Tendsto dyadicRadius atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 (0 : ℝ))
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [dimension_along_scales_upper realPresentation B x dyadicRadius
    hpos hzero tendsto_log_dyadicRadius_succ_div]
  have hnormalized : ∀ᶠ m : ℕ in atTop,
      normalizedPrecisionComplexity realPresentation B x (dyadicRadius m) ≤
        ENNReal.ofReal
          (((m : ℝ) + 2 * Real.logb 2 ((m : ℝ) + 2) + C) / (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      realPresentation B x m hm]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (hk m) (Nat.cast_nonneg m)
  calc
    _ ≤ limsup (fun m : ℕ ↦ ENNReal.ofReal
          (((m : ℝ) + 2 * Real.logb 2 ((m : ℝ) + 2) + C) /
            (m : ℝ))) atTop :=
      limsup_le_limsup hnormalized
    _ = 1 := by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.tendsto_ofReal hreal).limsup_eq

/-- Lower constructive dimension never exceeds upper constructive dimension
(Lutz–Lutz, 2018, pointwise dimension definitions). -/
theorem real_point_dimension_lower_le_upper (B : Set ℕ) (x : ℝ) :
    (staticPointDimensions realPresentation B x).1 ≤
      (staticPointDimensions realPresentation B x).2 := by
  change liminf (normalizedPrecisionComplexity realPresentation B x)
      (𝓝[>] (0 : ℝ)) ≤
    limsup (normalizedPrecisionComplexity realPresentation B x)
      (𝓝[>] (0 : ℝ))
  exact Filter.liminf_le_limsup
    (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
    (Filter.isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩)

/-- A uniform upper bound on oracle-relative lower point dimensions
bounds the Hausdorff dimension (Lutz–Lutz, 2018, point-to-set principle). -/
private lemma dimH_le_of_real_point_dimensions_le (B : Set ℕ)
    (E : Set ℝ) (s : ℝ≥0∞)
    (hE : ∀ x ∈ E, (staticPointDimensions realPresentation B x).1 ≤ s) :
    _root_.dimH E ≤ s := by
  have hsup :
      (⨆ x ∈ E, (staticPointDimensions realPresentation B x).1) ≤ s := by
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    exact hE x hx
  exact (hausdorffLeSupPointDimension realPresentation E B).trans hsup

/-- A subset of the real line of Hausdorff dimension below one has
Lebesgue outer measure zero. -/
private lemma real_volume_eq_zero_of_dimH_lt_one (E : Set ℝ)
    (hE : _root_.dimH E < (1 : ℝ≥0∞)) :
    (volume : Measure ℝ) E = 0 := by
  have hbase := hausdorffMeasure_of_dimH_lt (s := E) (d := (1 : NNReal))
    (by exact_mod_cast hE)
  have hzero : (μH[1] : Measure ℝ) E = 0 := by
    simpa using hbase
  simpa only [hausdorffMeasure_real] using hzero

/-- Any strict sublevel of the lower constructive dimension below one has
Lebesgue measure zero, by the Kraft–Hausdorff point-to-set bound. -/
private lemma real_lower_dimension_sublevel_null (B : Set ℕ)
    {s : ℝ≥0∞} (hs : s < 1) :
    (volume : Measure ℝ)
      {x | (staticPointDimensions realPresentation B x).1 ≤ s} = 0 := by
  let E : Set ℝ := {x | (staticPointDimensions realPresentation B x).1 ≤ s}
  have hbound : ∀ x ∈ E, (staticPointDimensions realPresentation B x).1 ≤ s := by
    intro x hx
    exact hx
  have hdim : _root_.dimH E ≤ s :=
    dimH_le_of_real_point_dimensions_le B E s hbound
  change (volume : Measure ℝ) E = 0
  exact real_volume_eq_zero_of_dimH_lt_one E (hdim.trans_lt hs)

/-- Relative to any oracle, almost every real has lower constructive
dimension at least one; this is the measure form of the Kraft argument. -/
private lemma real_lower_dimension_ge_one_ae (B : Set ℕ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (1 : ℝ≥0∞) ≤ (staticPointDimensions realPresentation B x).1 := by
  let a : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1))
  have ha : ∀ n, a n < 1 := by
    intro n
    change ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) < (1 : ℝ≥0∞)
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 1)).2
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have hf : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hd
    linarith
  have hreal : Tendsto (fun n : ℕ ↦
      (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto a atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [a, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal
  have hAE : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure ℝ),
      a n < (staticPointDimensions realPresentation B x).1 := by
    intro n
    rw [ae_iff]
    simpa only [not_lt] using real_lower_dimension_sublevel_null B (ha n)
  filter_upwards [ae_all_iff.mpr hAE] with x hx
  exact le_of_tendsto' hlim (fun n ↦ (hx n).le)

/-- Lebesgue-almost every real in the unit interval has lower constructive
dimension one relative to any fixed oracle (Lutz–Lutz, 2018,
point-to-set principle). -/
theorem edFullRealDimensionAE (B : Set ℕ) :
    ∀ᵐ z ∂(volume : Measure ℝ),
      z ∈ Set.Icc (0 : ℝ) 1 →
        (staticPointDimensions realPresentation B z).1 = (1 : ℝ≥0∞) := by
  filter_upwards [real_lower_dimension_ge_one_ae B] with z hz hzI
  exact le_antisymm
    ((real_point_dimension_lower_le_upper B z).trans
      (real_point_dimension_upper_le_one B z hzI)) hz

/-- Relative to any fixed oracle, both lower and upper constructive dimensions
equal one almost everywhere on the unit interval (Lutz–Lutz, 2018,
point-to-set principle). -/
theorem real_point_dimensions_ae (B : Set ℕ) :
    ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
      staticPointDimensions realPresentation B z =
        ((1 : ℝ≥0∞), (1 : ℝ≥0∞)) := by
  have hlow := ae_restrict_of_ae
    (s := Set.Icc (0 : ℝ) 1) (edFullRealDimensionAE B)
  filter_upwards [hlow, ae_restrict_mem measurableSet_Icc] with z hz hzI
  have hfirst := hz hzI
  have hupper := real_point_dimension_upper_le_one B z hzI
  have hlower := real_point_dimension_lower_le_upper B z
  have hsecond : (staticPointDimensions realPresentation B z).2 =
      (1 : ℝ≥0∞) := le_antisymm hupper (hfirst ▸ hlower)
  exact Prod.ext hfirst hsecond

/-- Every subset of the unit interval of positive Lebesgue outer measure
contains a real of lower constructive dimension one relative to any fixed
oracle (Lutz–Lutz, 2018, point-to-set principle). -/
theorem exists_real_full_dimension_of_positive_volume
    (B : Set ℕ) (S : Set ℝ)
    (hS : S ⊆ Set.Icc (0 : ℝ) 1)
    (hpositive : (0 : ℝ≥0∞) < (volume : Measure ℝ) S) :
    ∃ x ∈ S, (staticPointDimensions realPresentation B x).1 =
      (1 : ℝ≥0∞) := by
  by_contra h
  have hbad : S ⊆
      {x | ¬ (x ∈ Set.Icc (0 : ℝ) 1 →
        (staticPointDimensions realPresentation B x).1 = (1 : ℝ≥0∞))} := by
    intro x hx hgood
    exact h ⟨x, hx, hgood (hS hx)⟩
  have hzero : (volume : Measure ℝ) S = 0 := by
    apply le_antisymm _ bot_le
    calc
      (volume : Measure ℝ) S ≤
          (volume : Measure ℝ)
            {x | ¬ (x ∈ Set.Icc (0 : ℝ) 1 →
              (staticPointDimensions realPresentation B x).1 = (1 : ℝ≥0∞))} :=
        measure_mono hbad
      _ = 0 := (ae_iff).mp (edFullRealDimensionAE B)
  exact (ne_of_gt hpositive) hzero

end Kolmogorov.PointToSet
