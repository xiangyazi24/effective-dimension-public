/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import EffectiveDimension.Euclidean.PointChainTranslation
import KolmogorovMathlib.Complexity.KolmogorovLevin.ShortDescriptions
import KolmogorovMathlib.AlgorithmicRandomness.LSCAux
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform relative randomness of real numbers

A real point in the unit interval can avoid every short-description
precision ball simultaneously, by summing the measures of these balls
over shortest prefix-free descriptions and applying the oracle Kraft
inequality. A mixed-precision chain bound converts uniform lower
precision complexity to conditional complexity of precision blocks.

References: D. M. Stull, *The Dimension Spectrum Conjecture for
Planar Lines*, ICALP 2022, Section 4.2 and Lemma 11; N. Lutz and
D. M. Stull, *Bounding the dimension of points on a line* (2020),
Lemmas 3.1–3.3.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Kolmogorov
open scoped Topology ENNReal Computability BigOperators

/-- A self-delimiting description of a dyadic rational: the first field gives
the precision, and the second field gives its fixed-width numerator. -/
private def relativeDyadicRationalDecoder : Map := fun pr ↦
  if pr.1 = pairCode (decodeFirst pr.1) (decodeSecond pr.1) ∧
      (decodeSecond pr.1).length = decodeBits (decodeFirst pr.1) + 1
  then Part.some (natBits (Encodable.encode
    ((decodeBits (decodeSecond pr.1) : ℚ) /
      (2 : ℚ) ^ decodeBits (decodeFirst pr.1))))
  else Part.none

/-- The dyadic decoder reads a numerator of exactly one more bit than its
precision index, and outputs the corresponding rational code. -/
private lemma relativeDyadicRationalDecoder_produces (m : ℕ) (w y : BitString)
    (hw : w.length = m + 1) :
    produces relativeDyadicRationalDecoder (pairCode (natBits m) w) y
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
private lemma relativeDyadicRationalDecoder_isPrefixMachine :
    IsPrefixMachine relativeDyadicRationalDecoder := by
  intro y p hp q hq hpre
  change (relativeDyadicRationalDecoder (p, y)).Dom at hp
  change (relativeDyadicRationalDecoder (q, y)).Dom at hq
  dsimp [relativeDyadicRationalDecoder] at hp hq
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
private lemma relativeDyadicRationalDecoder_isDecompressorIn (O : ℕ →. ℕ) :
    IsDecompressorIn O relativeDyadicRationalDecoder := by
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
      dsimp [relativeDyadicRationalDecoder]
      simp only [Bool.cond_decide])

/-- The optimal oracle prefix machine describes the dyadic rational
\(j/2^m\), for \(j<2^{m+1}\), in at most
\(m+2\log_2(m+1)+O_B(1)\) bits. -/
private lemma relativeDyadicRationalComplexity_le (B : Set ℕ) :
    ∃ c : ℕ, ∀ m j : ℕ, j < 2 ^ (m + 1) →
      oracleNatComplexity B
        (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m)) ≤
          m + 2 * (Nat.bits m).length + c := by
  obtain ⟨c, hc⟩ := (exists_optimalOraclePrefix_spec B).2.2
    relativeDyadicRationalDecoder
    (relativeDyadicRationalDecoder_isDecompressorIn (charOracle B))
    relativeDyadicRationalDecoder_isPrefixMachine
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
  have hprod : produces relativeDyadicRationalDecoder
      (pairCode (natBits m) w) []
      (natBits (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m))) := by
    simpa only [hdecode] using
      (relativeDyadicRationalDecoder_produces m w [] hw)
  have hcost :
      (oracleNatComplexity B
        (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m)) : ENat) ≤
        ((2 * (Nat.bits m).length + 1 + (m + 1) + c : ℕ) : ENat) := by
    calc
      _ = oraclePrefixComplexity B
          (natBits (Encodable.encode ((j : ℚ) / (2 : ℚ) ^ m))) [] :=
        oraclePrefixComplexity_coe B _ []
      _ ≤ KP relativeDyadicRationalDecoder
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
private lemma relativeDyadicRational_approximation (x : ℝ)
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
private lemma relativeDyadicPrecision_le (B : Set ℕ) :
    ∃ c : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ,
      precisionComplexityNat realPresentation B x (dyadicRadius m) ≤
        m + 2 * (Nat.bits m).length + c := by
  obtain ⟨c, hc⟩ := relativeDyadicRationalComplexity_le B
  refine ⟨c, ?_⟩
  intro x hx m
  obtain ⟨j, hj, hclose⟩ := relativeDyadicRational_approximation x hx m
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



/-- A dyadic description of every real in the unit interval has length
at most the precision plus logarithmic precision overhead.
Stull (2022), Section 4.2, bounded dyadic descriptions. -/
private theorem relativeDyadicPrecision_upper (B : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (y : EuclideanSpace ℝ (Fin 1)),
      0 ≤ y 0 → y 0 < 1 → ∀ m : ℕ,
        (precisionComplexityNat (euclideanPresentation 1) B y
          (dyadicRadius m) : ℝ) ≤
          (m : ℝ) + 2 * Real.logb 2 ((m : ℝ) + 2) + D := by
  obtain ⟨c, hc⟩ := relativeDyadicPrecision_le B
  obtain ⟨d, hd⟩ := precisionComplexityNat_real_euclideanOne_equiv B
  refine ⟨(c : ℝ) + (d : ℝ) + 2, by positivity, ?_⟩
  intro y hy₀ hy₁ m
  have hy : euclideanOne (y 0) = y := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  have hyI : y 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hy₀, hy₁.le⟩
  have hrealNat := hc (y 0) hyI m
  have hreal :
      (precisionComplexityNat realPresentation B (y 0)
        (dyadicRadius m) : ℝ) ≤
          (m : ℝ) + 2 * ((Nat.bits m).length : ℝ) + (c : ℝ) := by
    exact_mod_cast hrealNat
  have heucNat :
      precisionComplexityNat (euclideanPresentation 1) B y
        (dyadicRadius m) ≤
          precisionComplexityNat realPresentation B (y 0)
            (dyadicRadius m) + d := by
    simpa only [hy] using (hd (y 0) m).2
  have heuc :
      (precisionComplexityNat (euclideanPresentation 1) B y
        (dyadicRadius m) : ℝ) ≤
          (precisionComplexityNat realPresentation B (y 0)
            (dyadicRadius m) : ℝ) + (d : ℝ) := by
    exact_mod_cast heucNat
  have hbits := length_bits_le_logb_add_one m
  have hlog :
      Real.logb 2 ((m : ℝ) + 1) ≤
        Real.logb 2 ((m : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith only [hn]
  linarith only [hreal, heuc, hbits, hlog]

/-- The real volume of a dyadic ball of radius \(2^{-(n+2)}\)
equals the Kraft weight \(2^{-(n+1)}\).
Stull (2022), Section 4.2, precision-ball counting. -/
private theorem relativeDyadic_ball_volume (a : ℝ) (n : ℕ) :
    (volume : Measure ℝ) (Metric.ball a (dyadicRadius (n + 2))) =
      (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [Real.volume_ball]
  have hrad :
      2 * dyadicRadius (n + 2) = dyadicRadius (n + 1) := by
    change (2 : ℝ) * ((2 : ℝ)⁻¹ ^ (n + 2)) =
      (2 : ℝ)⁻¹ ^ (n + 1)
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    ring
  rw [hrad]
  change ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) =
    (2 : ℝ≥0∞)⁻¹ ^ (n + 1)
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Every oracle admits a real in \([0,1)\) whose rational precision
complexity has a constant deficiency uniformly over all dyadic scales.
Stull (2022), Section 4.2, choice of a relatively random real. -/
theorem exists_relative_real_precision_random (B : Set ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ∀ r : ℕ,
      (r : ℝ) - 2 ≤
        (precisionComplexityNat realPresentation B x
          (dyadicRadius r) : ℝ) := by
  let U : ℕ → Set ℝ := fun i =>
    Metric.ball (realPresentation.ι i)
      (dyadicRadius (oracleNatComplexity B i + 2))
  have hball (i : ℕ) :
      (volume : Measure ℝ) (U i) =
        (2 : ℝ≥0∞)⁻¹ ^ (oracleNatComplexity B i + 1) := by
    simpa only [U] using
      relativeDyadic_ball_volume (realPresentation.ι i)
        (oracleNatComplexity B i)
  have hsum :
      (∑' i : ℕ,
        (2 : ℝ≥0∞)⁻¹ ^ (oracleNatComplexity B i + 1)) =
        (2 : ℝ≥0∞)⁻¹ *
          (∑' i : ℕ,
            (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity B i) := by
    calc
      _ = ∑' i : ℕ,
          (2 : ℝ≥0∞)⁻¹ *
            ((2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity B i) := by
        congr 1
        funext i
        rw [pow_succ, mul_comm]
      _ = _ := ENNReal.tsum_mul_left
  have hmeasure :
      (volume : Measure ℝ) (⋃ i, U i) ≤
        (2 : ℝ≥0∞)⁻¹ := by
    calc
      (volume : Measure ℝ) (⋃ i, U i) ≤
          ∑' i, (volume : Measure ℝ) (U i) :=
        measure_iUnion_le _
      _ = (2 : ℝ≥0∞)⁻¹ *
          (∑' i : ℕ,
            (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity B i) := by
        simpa only [hball] using hsum
      _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 :=
        by gcongr; exact oracle_kraft B
      _ = (2 : ℝ≥0∞)⁻¹ := mul_one _
  have hproper :
      ¬ Set.Ico (0 : ℝ) 1 ⊆ ⋃ i, U i := by
    intro hsub
    have hmono :
        (volume : Measure ℝ) (Set.Ico (0 : ℝ) 1) ≤
          (volume : Measure ℝ) (⋃ i, U i) :=
      measure_mono hsub
    have hunit :
        (volume : Measure ℝ) (Set.Ico (0 : ℝ) 1) =
          (1 : ℝ≥0∞) := by
      rw [Real.volume_Ico]
      norm_num
    rw [hunit] at hmono
    have hfalse :
        (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ :=
      hmono.trans hmeasure
    norm_num at hfalse
  obtain ⟨x, hx, havoid⟩ := Set.not_subset.mp hproper
  refine ⟨x, hx.1, hx.2, ?_⟩
  intro r
  obtain ⟨i, hi, hcost⟩ :=
    staticPointDimensions_attained realPresentation B x
      (dyadicRadius r) (dyadicRadius_pos r)
  have hr : r ≤ oracleNatComplexity B i + 2 := by
    by_contra hn
    have hlt : oracleNatComplexity B i + 2 < r :=
      Nat.lt_of_not_ge hn
    have hrad :
        dyadicRadius r ≤
          dyadicRadius (oracleNatComplexity B i + 2) :=
      dyadicRadius_antitone hlt.le
    have hmem : x ∈ U i := by
      show x ∈ Metric.ball (realPresentation.ι i)
        (dyadicRadius (oracleNatComplexity B i + 2))
      rw [Metric.mem_ball, dist_comm]
      exact hi.trans_le hrad
    exact havoid (Set.mem_iUnion.mpr ⟨i, hmem⟩)
  have hnat :
      precisionComplexityNat realPresentation B x
        (dyadicRadius r) = oracleNatComplexity B i := by
    simp [precisionComplexityNat, hcost]
  have hcast : (r : ℝ) ≤ (oracleNatComplexity B i : ℝ) + 2 := by
    exact_mod_cast hr
  rw [hnat]
  linarith only [hcast]

/-- For every oracle \(B\) there is a real in the half-open unit
interval whose \(B\)-relative precision complexity is within
a logarithmic term of the maximal possible precision at every scale.
Stull (2022), Section 4.2, choice of \(y\). -/
theorem exists_relative_prefix_random (B : Set ℕ) :
    ∃ y : EuclideanSpace ℝ (Fin 1), 0 ≤ y 0 ∧ y 0 < 1 ∧ ∃ C : ℝ,
      0 ≤ C ∧ ∀ r : ℕ,
        (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (precisionComplexityNat (euclideanPresentation 1) B y
            (dyadicRadius r) : ℝ) := by
  obtain ⟨x, hx₀, hx₁, hx⟩ :=
    exists_relative_real_precision_random B
  obtain ⟨c, hc⟩ := precisionComplexityNat_real_euclideanOne_equiv B
  refine ⟨euclideanOne x, ?_, ?_, (c : ℝ) + 2, by positivity, ?_⟩
  · simpa [euclideanOne] using hx₀
  · simpa [euclideanOne] using hx₁
  intro r
  have hcomparisonNat := (hc x r).1
  have hcomparison :
      (precisionComplexityNat realPresentation B x
        (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) B
          (euclideanOne x) (dyadicRadius r) : ℝ) + (c : ℝ) := by
    exact_mod_cast hcomparisonNat
  have hlog :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by
        have hn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith only [hn])
  have hprod :
      0 ≤ ((c : ℝ) + 2) * Real.logb 2 ((r : ℝ) + 2) :=
    mul_nonneg (by positivity) hlog
  linarith only [hx r, hcomparison, hprod]

/-- A condition center at precision \(m\) admits an output center
at precision \(r\) whose conditional cost does not exceed the
max-over-conditions precision complexity.
Lutz–Lutz (2018), Theorem 3, mixed-precision conditional minimum. -/
private theorem relativePrecision_output_for_condition
    (B : Set ℕ) (y : EuclideanSpace ℝ (Fin 1)) (r m j : ℕ)
    (hj : dist ((euclideanPresentation 1).ι j) y < dyadicRadius m) :
    ∃ i : ℕ,
      dist ((euclideanPresentation 1).ι i) y < dyadicRadius r ∧
      oracleConditionalIndexComplexity B
          (euclideanCanonicalIndex 1 i)
          (euclideanCanonicalIndex 1 j) ≤
        conditionalPrecisionComplexityNat 1 1
          (by decide) (by decide) B y y r m := by
  classical
  let K := conditionalPrecisionComplexityNat 1 1
    (by decide) (by decide) B y y r m
  by_contra hnone
  have hbound (i : ℕ)
      (hi : dist ((euclideanPresentation 1).ι i) y < dyadicRadius r) :
      K + 1 ≤
        oracleConditionalIndexComplexity B
          (euclideanCanonicalIndex 1 i)
          (euclideanCanonicalIndex 1 j) := by
    by_contra hbad
    have hle :
        oracleConditionalIndexComplexity B
          (euclideanCanonicalIndex 1 i)
          (euclideanCanonicalIndex 1 j) ≤ K := by
      omega
    exact hnone ⟨i, hi, hle⟩
  have hcontra :=
    conditionalPrecisionComplexityNat_ge_of_condition
      1 1 (by decide) (by decide) B y y r m (K + 1) j hj hbound
  change K + 1 ≤ K at hcontra
  omega

/-- A mixed-precision description can be assembled from a best
condition center at precision \(m\) and a conditional description
at precision \(r\), with constant oracle-dependent overhead.
Lutz–Lutz (2018), Theorem 3, prefix-chain upper bound. -/
private theorem relativePrecision_mixed_chain (B : Set ℕ) :
    ∃ D : ℝ, ∀ (y : EuclideanSpace ℝ (Fin 1)) (r m : ℕ),
      (precisionComplexityNat (euclideanPresentation 1) B y
        (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 1) B y
            (dyadicRadius m) : ℝ) +
          (conditionalPrecisionComplexityNat 1 1
            (by decide) (by decide) B y y r m : ℝ) + D := by
  obtain ⟨cCan, hCan⟩ := oracle_euclideanCanonicalIndex_cost B 1
  obtain ⟨cProj, hProj⟩ :=
    oracle_output_map_le B decodeSecond decodeSecond_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_quantitative B
  refine ⟨(cCan : ℝ) + (cProj : ℝ) + cChain, ?_⟩
  intro y r m
  obtain ⟨j, hj, hcostM⟩ :=
    staticPointDimensions_attained (euclideanPresentation 1) B y
      (dyadicRadius m) (dyadicRadius_pos m)
  obtain ⟨i, hi, hcondition⟩ :=
    relativePrecision_output_for_condition B y r m j hj
  have houtputNat :
      precisionComplexityNat (euclideanPresentation 1) B y
          (dyadicRadius r) ≤
        oracleNatComplexity B (euclideanCanonicalIndex 1 i) :=
    euclideanPrecisionComplexity_le_canonical B 1 y r i hi
  have hconditionNat :
      oraclePrefixComplexityNat B
        (natBits (euclideanCanonicalIndex 1 i))
        (natBits (euclideanCanonicalIndex 1 j)) ≤
          conditionalPrecisionComplexityNat 1 1
            (by decide) (by decide) B y y r m := by
    simpa only [oracleConditionalIndexComplexity] using hcondition
  have hprojectionNat :
      oracleNatComplexity B (euclideanCanonicalIndex 1 i) ≤
        oracleComplexity B
          (pairCode
            (natBits (euclideanCanonicalIndex 1 j))
            (natBits (euclideanCanonicalIndex 1 i))) + cProj := by
    simpa only [oracleNatComplexity, oracleComplexity,
      decodeSecond_pairCode] using
      hProj
        (pairCode
          (natBits (euclideanCanonicalIndex 1 j))
          (natBits (euclideanCanonicalIndex 1 i))) []
  have hcanonicalNat := hCan j
  have hchainReal :=
    (hChain
      (natBits (euclideanCanonicalIndex 1 j))
      (natBits (euclideanCanonicalIndex 1 i))).1
  have hcostMNat :
      precisionComplexityNat (euclideanPresentation 1) B y
          (dyadicRadius m) = oracleNatComplexity B j := by
    simp [precisionComplexityNat, hcostM]
  have houtputReal :
      (precisionComplexityNat (euclideanPresentation 1) B y
        (dyadicRadius r) : ℝ) ≤
        (oracleNatComplexity B (euclideanCanonicalIndex 1 i) : ℝ) := by
    exact_mod_cast houtputNat
  have hconditionReal :
      (oraclePrefixComplexityNat B
        (natBits (euclideanCanonicalIndex 1 i))
        (natBits (euclideanCanonicalIndex 1 j)) : ℝ) ≤
          (conditionalPrecisionComplexityNat 1 1
            (by decide) (by decide) B y y r m : ℝ) := by
    exact_mod_cast hconditionNat
  have hprojectionReal :
      (oracleNatComplexity B (euclideanCanonicalIndex 1 i) : ℝ) ≤
        (oracleComplexity B
          (pairCode
            (natBits (euclideanCanonicalIndex 1 j))
            (natBits (euclideanCanonicalIndex 1 i))) : ℝ) +
          (cProj : ℝ) := by
    exact_mod_cast hprojectionNat
  have hcanonicalReal :
      (oracleNatComplexity B (euclideanCanonicalIndex 1 j) : ℝ) ≤
        (oracleNatComplexity B j : ℝ) + (cCan : ℝ) := by
    exact_mod_cast hcanonicalNat
  have hchain' :
      (oracleComplexity B
        (pairCode
          (natBits (euclideanCanonicalIndex 1 j))
          (natBits (euclideanCanonicalIndex 1 i))) : ℝ) ≤
        (oracleNatComplexity B (euclideanCanonicalIndex 1 j) : ℝ) +
        (oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex 1 i))
          (natBits (euclideanCanonicalIndex 1 j)) : ℝ) +
        cChain := by
    simpa only [oracleNatComplexity, oracleComplexity] using hchainReal
  rw [hcostMNat]
  linarith only [houtputReal, hconditionReal,
    hprojectionReal, hcanonicalReal, hchain']

/-- If the complete real has nearly maximal relative complexity
at each precision, its new precision bits have nearly maximal
conditional complexity given an earlier precision.
Stull (2022), Lemma 11. -/
theorem relative_prefix_random_blocks (B : Set ℕ)
    (y : EuclideanSpace ℝ (Fin 1))
    (hy0 : 0 ≤ y 0) (hy1 : y 0 < 1) (C : ℝ)
    (hC : ∀ r : ℕ,
      (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 1) B y
          (dyadicRadius r) : ℝ)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ m r : ℕ, m ≤ r →
      ((r : ℝ) - m) - C' * Real.logb 2 ((r : ℝ) + 2) - C' ≤
        (conditionalPrecisionComplexityNat 1 1
          (by decide) (by decide) B y y r m : ℝ) := by
  obtain ⟨D, hD, hUpper⟩ := relativeDyadicPrecision_upper B
  obtain ⟨T, hChain⟩ := relativePrecision_mixed_chain B
  let C' : ℝ := |C| + |D| + |T| + 6
  have hC' : 0 ≤ C' := by
    dsimp [C']
    positivity
  refine ⟨C', hC', ?_⟩
  intro m r hmr
  have hmreal : (m : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hmr
  have hlog_mr :
      Real.logb 2 ((m : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    linarith only [hmreal]
  have hlog_r :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by
        have hn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith only [hn])
  have hcoeff : C + 2 ≤ C' := by
    dsimp [C']
    linarith only [le_abs_self C, abs_nonneg D, abs_nonneg T]
  have hconst : C + D + T ≤ C' := by
    dsimp [C']
    linarith only [le_abs_self C, le_abs_self D, le_abs_self T]
  have hcoeffMul := mul_le_mul_of_nonneg_right hcoeff hlog_r
  have hlogMul :=
    mul_le_mul_of_nonneg_left hlog_mr (by norm_num : (0 : ℝ) ≤ 2)
  have hupper := hUpper y hy0 hy1 m
  have hchain := hChain y r m
  have hlower := hC r
  linarith only [hupper, hchain, hlower,
    hcoeffMul, hlogMul, hconst]

/-- `y` lies in the half-open unit interval and its `B`-relative
precision complexity is within a logarithmic term of the maximum at
every precision. Stull (2022), Section 4.2, choice of `y`. -/
def IsRelativePrefixRandom (B : Set ℕ) (y : EuclideanSpace ℝ (Fin 1)) :
    Prop :=
  0 ≤ y 0 ∧ y 0 < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
    (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
      (precisionComplexityNat (euclideanPresentation 1) B y
        (dyadicRadius r) : ℝ)

/-- Every oracle admits a relatively prefix-random real.
Stull (2022), Section 4.2. -/
theorem exists_isRelativePrefixRandom (B : Set ℕ) :
    ∃ y : EuclideanSpace ℝ (Fin 1), IsRelativePrefixRandom B y :=
  exists_relative_prefix_random B

end Kolmogorov.PointToSet
