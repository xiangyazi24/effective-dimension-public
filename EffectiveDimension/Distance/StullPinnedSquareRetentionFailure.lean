/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareFibres
import EffectiveDimension.Distance.StullPinnedSquareParameter
import EffectiveDimension.Spectrum.BinaryCoding
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Oracle.ConditionalSymmetry
import EffectiveDimension.Oracle.ChainUpper
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Computability.Primrec.List

/-!
# Information loss along the critical binary fiber

Stull, arXiv:2207.12501v2, Lemma 30. A finite dyadic approximation
contains the parameter's square-indexed prefix. If a fixed pin
computes the parameter, the string chain rule makes those bits
available at logarithmic precision-description cost.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Set Filter
open scoped ENNReal Computability

noncomputable section

private def squareGridParameter (p : BitString × ℕ) : BitString :=
  pinnedSquarePrefixExtract
    (natToBits p.2 (ratDyadicFloor (rationalEuclideanVectorDecode 2 p.1 1) p.2))

private theorem squareGridParameter_computable : Computable squareGridParameter := by
  have hd : Computable (fun p : BitString × ℕ => rationalEuclideanVectorDecode 2 p.1 1) :=
    Computable.fin_app.comp
      ((rationalEuclideanVectorDecode_computable 2).comp Computable.fst)
      (Computable.const (1 : Fin 2))
  exact pinnedSquarePrefixExtract_computable.comp (computable₂_bitDecoder.comp Computable.snd hd)

private theorem squareFibreDigits_canonical
    {w : CantorSeq} (hirr : ∀ q : ℚ, cantorReal w ≠ (q : ℝ)) (v : CantorSeq) :
    HasCanonicalBinaryExpansion (pinnedSquareFibreDigits w v) := by
  intro n
  obtain ⟨j, hj, hzero⟩ := pinnedCantorReal_often_bit hirr n false
  refine ⟨(j+1)^2-1, ?_, (pinnedSquareFibreDigits_square w v j).trans hzero⟩
  have hle : j+1 ≤ (j+1)^2 := by nlinarith
  omega

private theorem squareGridParameter_fibre {w : CantorSeq}
    (hirr : ∀ q : ℚ, cantorReal w ≠ (q : ℝ)) (u v : CantorSeq) (r : ℕ) :
    squareGridParameter (rationalEuclideanVectorCode 2
      (realDyadicGrid (pinnedSquareFibrePoint w u v) r), r) =
        cantorPrefix w (Nat.sqrt r) := by
  let d := pinnedSquareFibreDigits w v
  have hc := binaryGridCodeToPrefix_value (binaryPrefix d r)
  rw [binaryPrefix_length] at hc
  have hc' : natToBits r (ratDyadicFloor (bitsValue (binaryPrefix d r)) r) =
      binaryPrefix d r := by
    simpa only [binaryGridCodeToPrefix, binaryPrefixToGridCode,
      rationalEuclideanVectorDecode_code] using hc
  unfold squareGridParameter
  rw [rationalEuclideanVectorDecode_code]
  change pinnedSquarePrefixExtract
    (natToBits r (ratDyadicFloor (realDyadicFloor (cantorReal d) r) r)) = _
  rw [← binaryReal_eq_cantorReal,
    binaryReal_realDyadicFloor d (squareFibreDigits_canonical hirr v) r, hc',
    binaryPrefix_eq_cantorPrefix]
  exact pinnedSquarePrefixExtract_fibre w v r

private theorem squareConditional_simulate (A J : Set ℕ)
    (hAJ : charOracle A ≤ᵀ charOracle J) (f : BitString → BitString)
    (hf : ComputableIn {charOracle J} f) :
    ∃ c : ℕ, ∀ s t : BitString,
      oraclePrefixComplexityNat J s t ≤ oraclePrefixComplexityNat A s (f t) + c := by
  let U := optimalOraclePrefix A
  let M : Map := fun p => U (p.1, f p.2)
  have hU := exists_optimalOraclePrefix_spec A
  have hJM : IsDecompressorIn (charOracle J) M := by
    apply (isDecompressorIn_iff_partrecIn _ _).mpr
    have hUJ : IsDecompressorIn (charOracle J) U := by
      unfold IsDecompressorIn
      apply RecursiveIn.subst hU.1
      intro g hg
      simp only [Set.mem_singleton_iff] at hg
      rwa [hg]
    exact ((isDecompressorIn_iff_partrecIn _ _).mp hUJ).comp
      (ComputableIn.fst.pair (hf.comp ComputableIn.snd))
  have hpre : IsPrefixMachine M := fun t _ hp _ hq hprefix => hU.2.1 (f t) hp hq hprefix
  obtain ⟨c, hc⟩ := (exists_optimalOraclePrefix_spec J).2.2 M hJM hpre
  refine ⟨c, fun s t => ?_⟩
  have hKP : KP M s t ≤ KP U s (f t) := by
    apply sInf_le_sInf
    rintro n ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  have h := (hc s t).trans (add_le_add hKP le_rfl)
  change oraclePrefixComplexity J s t ≤ oraclePrefixComplexity A s (f t) + c at h
  rw [← oraclePrefixComplexity_coe J s t, ← oraclePrefixComplexity_coe A s (f t),
    ← ENat.natCast_add] at h
  exact_mod_cast h

private def squareContextDecode (w : CantorSeq) (s : BitString) : BitString :=
  let t := decodeFirst (decodeSecond s)
  prefixCondComplexityContext []
    (cantorPrefix w (Nat.sqrt (decodeBits (decodeFirst t)))) (decodeBits (decodeSecond t))

private theorem squareContextDecode_computableIn {J : Set ℕ} {w : CantorSeq}
    (hw : ComputableIn {charOracle J} (cantorPrefix w)) :
    ComputableIn {charOracle J} (squareContextDecode w) := by
  have ht := decodeFirst_computable.comp decodeSecond_computable
  have hr := Primrec.nat_sqrt.to_comp.comp
    (decodeBits_computable.comp (decodeFirst_computable.comp ht))
  have hk := decodeBits_computable.comp (decodeSecond_computable.comp ht)
  exact prefixCondComplexityContext_computable.computableIn.comp
    (((ComputableIn.const ([] : BitString)).pair (hw.comp hr.computableIn)).pair
      hk.computableIn)

private theorem squareContextDecode_eq (w : CantorSeq) (r k l : ℕ) :
    squareContextDecode w (prefixCondComplexityContext [] (pairCode (natBits r) (natBits k)) l) =
      prefixCondComplexityContext [] (cantorPrefix w (Nat.sqrt r)) k := by
  simp only [squareContextDecode, prefixCondComplexityContext, decodeSecond_pairCode,
    decodeFirst_pairCode, natBits, decodeBits_natBits]

private theorem squareUncondition_bound (J : Set ℕ) :
    ∃ C : ℝ, ∀ g t : BitString, (oracleComplexity J g : ℝ) ≤
      (oracleComplexity J t : ℝ) +
      (oraclePrefixComplexityNat J g
        (prefixCondComplexityContext [] t (oraclePrefixComplexity J t []).toNat) : ℝ) + C := by
  obtain ⟨a, ha⟩ := oracle_chain_upper J
  obtain ⟨c, hc⟩ := oracle_output_map_le J decodeSecond decodeSecond_computable
  refine ⟨(a : ℝ)+c, fun g t => ?_⟩
  let ctx := prefixCondComplexityContext [] t (oraclePrefixComplexity J t []).toNat
  have hcard := ha [] t g
  change oraclePrefixComplexity J (pairCode t g) [] ≤
    oraclePrefixComplexity J t [] + oraclePrefixComplexity J g ctx + (a : ENat) at hcard
  have hcard' : (oracleComplexity J (pairCode t g) : ℝ) ≤
      (oracleComplexity J t : ℝ) + (oraclePrefixComplexityNat J g ctx : ℝ) + (a : ℝ) := by
    simp only [← oraclePrefixComplexity_coe, ← ENat.natCast_add] at hcard
    exact_mod_cast hcard
  have hp : oracleComplexity J g ≤ oracleComplexity J (pairCode t g) + c := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using hc (pairCode t g) []
  have hproj : (oracleComplexity J g : ℝ) ≤
      (oracleComplexity J (pairCode t g) : ℝ) + (c : ℝ) := by exact_mod_cast hp
  linarith only [hcard', hproj]

private def squarePrecisionKey (r k : ℕ) : BitString :=
  pairCode (natBits r) (natBits k)

private theorem squarePrecisionKey_cost (J : Set ℕ) :
    ∃ C : ℝ, ∀ r k : ℕ, (oracleComplexity J (squarePrecisionKey r k) : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 1) + 2 * Real.logb 2 ((k : ℝ) + 1) + C := by
  let attach (p : BitString × ℕ) := pairCode p.1 (natBits p.2)
  have hfst : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hsnd : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hatt := pairCode_computable.comp (hfst.pair (natBits_computable.comp hsnd))
  have ha : Computable attach := hatt.of_eq (fun _ => rfl)
  obtain ⟨cp, hp⟩ := oracle_precision_parameter_cost J attach ha
  obtain ⟨cl, hl⟩ := oracleNatComplexity_log_bound J
  refine ⟨cp+cl, fun r k => ?_⟩
  calc
    _ ≤ (oracleNatComplexity J r : ℝ) + 2 * Real.logb 2 ((k : ℝ) + 1) + cp :=
      hp (natBits r) k
    _ ≤ _ := by linarith only [hl r]

private theorem squareContext_simulation_bound
    (A J : Set ℕ) (hAJ : charOracle A ≤ᵀ charOracle J)
    (w : CantorSeq) (hw : ComputableIn {charOracle J} (cantorPrefix w)) :
    ∃ c : ℕ, ∀ (g : BitString) (r k n : ℕ),
      oraclePrefixComplexityNat J g (prefixCondComplexityContext [] (squarePrecisionKey r k) n) ≤
        oraclePrefixComplexityNat A g (prefixCondComplexityContext []
          (cantorPrefix w (Nat.sqrt r)) k) + c := by
  obtain ⟨c, hc⟩ := squareConditional_simulate A J hAJ
    (squareContextDecode w) (squareContextDecode_computableIn hw)
  refine ⟨c, fun g r k n => ?_⟩
  have h := hc g (prefixCondComplexityContext [] (squarePrecisionKey r k) n)
  have he : squareContextDecode w (prefixCondComplexityContext [] (squarePrecisionKey r k) n) =
      prefixCondComplexityContext [] (cantorPrefix w (Nat.sqrt r)) k :=
    squareContextDecode_eq w r k n
  rwa [he] at h

private theorem squareContext_combine {out key simulated target precisionLog logK c₁ c₂ c₃ : ℝ}
    (hu : out ≤ key + simulated + c₁)
    (hs : simulated ≤ target + c₂)
    (hk : key ≤ 2*precisionLog + 2*logK + c₃) :
    out ≤ target + 2*precisionLog + 2*logK + (c₁+c₂+c₃) := by
  linarith only [hu, hs, hk]

private theorem squareContext_oracle_bound
    (A J : Set ℕ) (hAJ : charOracle A ≤ᵀ charOracle J)
    (w : CantorSeq) (hw : ComputableIn {charOracle J} (cantorPrefix w)) :
    ∃ C : ℝ, ∀ (g : BitString) (r k : ℕ),
      (oracleComplexity J g : ℝ) ≤
        (oraclePrefixComplexityNat A g
          (prefixCondComplexityContext [] (cantorPrefix w (Nat.sqrt r)) k) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + 2 * Real.logb 2 ((k : ℝ) + 1) + C := by
  obtain ⟨b, hb⟩ := squareContext_simulation_bound A J hAJ w hw
  obtain ⟨a, ha⟩ := squareUncondition_bound J
  obtain ⟨c, hc⟩ := squarePrecisionKey_cost J
  refine ⟨a+(b : ℝ)+c, fun g r k => ?_⟩
  let t := squarePrecisionKey r k
  let n := (oraclePrefixComplexity J t []).toNat
  let ctx := prefixCondComplexityContext [] t n
  have hs : (oraclePrefixComplexityNat J g ctx : ℝ) ≤
      (oraclePrefixComplexityNat A g
        (prefixCondComplexityContext [] (cantorPrefix w (Nat.sqrt r)) k) : ℝ) + (b : ℝ) := by
    exact_mod_cast hb g r k n
  exact squareContext_combine (ha g t) hs (hc r k)

private theorem squarePrefix_complexity_log_bound (w : CantorSeq) :
    ∃ C : ℝ, ∀ r : ℕ,
      Real.logb 2 ((oracleComplexity (∅ : Set ℕ)
        (cantorPrefix w (Nat.sqrt r)) : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_le_length_add_log (∅ : Set ℕ)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := 2 + 2 / Real.log 2 + |c|
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨Real.logb 2 D, fun r => ?_⟩
  have hS : (Nat.sqrt r : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sqrt_le_self r
  have hn : 0 ≤ (Nat.sqrt r : ℝ) := Nat.cast_nonneg _
  have hm := hc (cantorPrefix w (Nat.sqrt r)) []
  have hlog : Real.logb 2 ((Nat.sqrt r : ℝ) + 1) ≤ (Nat.sqrt r : ℝ) / Real.log 2 := by
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ hL.le
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (Nat.sqrt r : ℝ) + 1)]
  have hb : (oracleComplexity (∅ : Set ℕ)
      (cantorPrefix w (Nat.sqrt r)) : ℝ) + 1 ≤ D * ((r : ℝ) + 2) := by
    simp only [cantorPrefix_length] at hm
    dsimp only [D]
    have h₁ := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL.le
    have h₂ := mul_le_mul_of_nonneg_left hS h₁
    have h₃ := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg (α := ℝ) r)
    have hh := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)
    rw [show 2 * ((Nat.sqrt r : ℝ) / Real.log 2) =
      2 / Real.log 2 * ((Nat.sqrt r : ℝ)) by ring] at hh
    change (oracleComplexity (∅ : Set ℕ) (cantorPrefix w (Nat.sqrt r)) : ℝ) ≤
      (Nat.sqrt r : ℝ) + 2 * Real.logb 2 ((Nat.sqrt r : ℝ) + 1) + c at hm
    nlinarith only [hm, hh, hS, hn, h₁, h₂, h₃, le_abs_self c, abs_nonneg c]
  have hlog' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (oracleComplexity (∅ : Set ℕ)
      (cantorPrefix w (Nat.sqrt r)) : ℝ) + 1) hb
  rw [Real.logb_mul hD.ne' (by positivity : (r : ℝ) + 2 ≠ 0)] at hlog'
  simpa only [add_comm] using hlog'

private theorem squareChainLower_bound (A : Set ℕ) :
    ∃ C : ℝ, ∀ h g : BitString,
      (oracleComplexity A h : ℝ) +
        (oraclePrefixComplexityNat A g
          (prefixCondComplexityContext [] h (oracleComplexity A h)) : ℝ) ≤
        (oracleComplexity A (pairCode h g) : ℝ) + C := by
  obtain ⟨c, hc⟩ := oracle_chain_lower A
  refine ⟨c, fun h g => ?_⟩
  have hh := hc [] h g (oracleComplexity A h) (oraclePrefixComplexity_coe A h [])
  simp only [← oraclePrefixComplexity_coe, ← ENat.natCast_add] at hh
  exact_mod_cast hh

private theorem squareGridPair_cost (A : Set ℕ) :
    ∃ C : ℝ, ∀ g : BitString, ∀ r : ℕ,
      (oracleComplexity A (pairCode (squareGridParameter (g, r)) g) : ℝ) ≤
        (oracleComplexity A g : ℝ) + 2 * Real.logb 2 ((r : ℝ) + 1) + C := by
  let attach (p : BitString × ℕ) := pairCode (squareGridParameter p) p.1
  have hfst : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hatt := pairCode_computable.comp (squareGridParameter_computable.pair hfst)
  have ha : Computable attach := hatt.of_eq (fun _ => rfl)
  obtain ⟨c, hc⟩ := oracle_precision_parameter_cost A attach ha
  exact ⟨c, fun g r => hc g r⟩

private theorem squareGridDeficit_algebra
    {d k cond pair a j logSucc log keyLog cR cS cB cP cChain : ℝ}
    (hR : d ≤ k + cR) (hJ : j ≤ cond + 2*logSucc + 2*keyLog + cS)
    (hK : keyLog ≤ log + cB) (hlog : logSucc ≤ log)
    (hchain : k + cond ≤ pair + cChain) (hadd : pair ≤ a + 2*logSucc + cP) :
    d ≤ a - j + 6*log + (cR + cChain + cS + 2*cB + cP) := by
  linarith only [hR, hJ, hK, hlog, hchain, hadd]

private theorem squareFibreGrid_deficit {w : CantorSeq}
    (hrand : ∃ c : ℕ, ∀ n : ℕ, n ≤ oracleComplexity (∅ : Set ℕ) (cantorPrefix w n) + c)
    (J : Set ℕ) (hJ : charOracle (∅ : Set ℕ) ≤ᵀ charOracle J)
    (hw : ComputableIn {charOracle J} (cantorPrefix w))
    (g : ℕ → BitString)
    (hread : ∀ r, squareGridParameter (g r, r) = cantorPrefix w (Nat.sqrt r)) :
    ∃ C : ℝ, ∀ r : ℕ, (Nat.sqrt r : ℝ) ≤
      (oracleComplexity (∅ : Set ℕ) (g r) : ℝ) - (oracleComplexity J (g r) : ℝ) +
        6 * Real.logb 2 ((r : ℝ) + 2) + C := by
  let A : Set ℕ := ∅
  obtain ⟨cR, hcR⟩ := hrand
  obtain ⟨ca, hca⟩ := squareChainLower_bound A
  obtain ⟨cs, hcs⟩ := squareContext_oracle_bound A J hJ w hw
  obtain ⟨cb, hcb⟩ := squarePrefix_complexity_log_bound w
  obtain ⟨cp, hcp⟩ := squareGridPair_cost A
  refine ⟨(cR : ℝ) + ca + cs + 2*cb + cp, fun r => ?_⟩
  let h := cantorPrefix w (Nat.sqrt r)
  let k := oracleComplexity A h
  have hadd := hcp (g r) r
  rw [hread r] at hadd
  have hR : (Nat.sqrt r : ℝ) ≤ (k : ℝ) + (cR : ℝ) := by exact_mod_cast hcR (Nat.sqrt r)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (r : ℝ) + 1) (by linarith : (r : ℝ) + 1 ≤ (r : ℝ) + 2)
  exact squareGridDeficit_algebra hR (hcs (g r) r k) (hcb r) hlog (hca h (g r)) hadd

private theorem squarePrecisionDeficit_algebra
    {d a j precisionA precisionJ log c cA cJ : ℝ}
    (hd : d ≤ a - j + 6*log + c) (hA : a ≤ precisionA + 4*log + cA)
    (hJ : precisionJ ≤ j + 4*log + cJ) :
    d ≤ precisionA - precisionJ + 14*log + (c+cA+cJ) := by
  linarith only [hd, hA, hJ]

/-- Each precision yields at least square-root many bits of savings, up to
logarithmic overhead, when the fixed pin computes the critical parameter. -/
theorem pinnedSquareFibre_precision_deficit {w : CantorSeq}
    (hirr : ∀ q : ℚ, cantorReal w ≠ (q : ℝ))
    (hrand : ∃ c : ℕ, ∀ n : ℕ, n ≤ oracleComplexity (∅ : Set ℕ) (cantorPrefix w n) + c)
    (x : PlanePoint)
    (hx : ComputableIn {charOracle (oracleJoin ∅ (pointOracle x))} (cantorPrefix w))
    (u v : CantorSeq) :
    ∃ C : ℝ, ∀ r : ℕ,
      (Nat.sqrt r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (pinnedSquareFibrePoint w u v) (dyadicRadius r) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin ∅ (pointOracle x))
          (pinnedSquareFibrePoint w u v) (dyadicRadius r) : ℝ) +
        14 * Real.logb 2 ((r : ℝ) + 2) + C := by
  let A : Set ℕ := ∅
  let J := oracleJoin A (pointOracle x)
  let y := pinnedSquareFibrePoint w u v
  let g (r : ℕ) := rationalEuclideanVectorCode 2 (realDyadicGrid y r)
  have hread (r : ℕ) : squareGridParameter (g r, r) = cantorPrefix w (Nat.sqrt r) :=
    squareGridParameter_fibre hirr u v r
  obtain ⟨c, hc⟩ := squareFibreGrid_deficit hrand J (oracle_joins A (pointOracle x)) hx g hread
  obtain ⟨cA, hcA⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨cJ, hcJ⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv J 2
  exact ⟨c+cA+cJ, fun r => squarePrecisionDeficit_algebra (hc r) (hcA y r).2 (hcJ y r).1⟩

private theorem squareRoot_not_eventually_logarithmic (L D : ℝ) (hL : 0 ≤ L)
    (R : ℕ) : ∃ r ≥ R, L * Real.logb 2 ((r : ℝ) + 2) + D < (Nat.sqrt r : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := 4 * L / Real.log 2
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) hL) hlog2.le
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((R : ℝ) + 1) (2*B + |D|))
  have hnLeft : (R : ℝ) + 1 ≤ n := (le_max_left _ _).trans hn.le
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hnLeft, hR0]
  have hnRr : (R : ℝ) ≤ n := by linarith only [hnLeft]
  have hnR : R ≤ n := by exact_mod_cast hnRr
  have hnB : 2*B + |D| < n := (le_max_right _ _).trans_lt hn
  let r := (n^2)^2
  have hr : (r : ℝ) = (n : ℝ)^4 := by
    dsimp [r]
    push_cast
    ring
  have hnr : n ≤ r := by
    have h₁ : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hn₁) (by positivity : (0 : ℝ) ≤ n)]
    have h₂ : (n : ℝ)^2 ≤ (n : ℝ)^4 := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) h₁ 2
      nlinarith only [hh]
    exact_mod_cast (show (n : ℝ) ≤ (r : ℝ) from by
      rw [hr]
      exact h₁.trans h₂)
  have hs : Nat.sqrt r = n^2 := Nat.sqrt_eq' _
  refine ⟨r, hnR.trans hnr, ?_⟩
  have hsize : (r : ℝ) + 2 ≤ ((n : ℝ) + 2)^4 := by
    rw [hr]
    nlinarith only [show (0 : ℝ) ≤ (n : ℝ)^3 by positivity,
      show (0 : ℝ) ≤ (n : ℝ)^2 by positivity, Nat.cast_nonneg (α := ℝ) n]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (r : ℝ) + 2) hsize
  rw [Real.logb_pow] at hlog
  have hln : Real.logb 2 ((n : ℝ) + 2) ≤ ((n : ℝ) + 1) / Real.log 2 := by
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ hlog2.le
    linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hmul := mul_le_mul_of_nonneg_left
    (hlog.trans (mul_le_mul_of_nonneg_left hln (by norm_num))) hL
  have hB' : L * ((4 : ℝ) * (((n : ℝ) + 1) / Real.log 2)) = B * ((n : ℝ) + 1) := by
    dsimp [B]
    ring
  have hLogLinear : L * Real.logb 2 ((r : ℝ) + 2) ≤ B * ((n : ℝ) + 1) := by
    change L * Real.logb 2 ((r : ℝ) + 2) ≤
      L * ((4 : ℝ) * (((n : ℝ) + 1) / Real.log 2)) at hmul
    rwa [hB'] at hmul
  have hnlarge := mul_lt_mul_of_pos_right hnB (show (0 : ℝ) < n by linarith only [hn₁])
  have hBl := mul_nonneg hB (sub_nonneg.mpr hn₁)
  have hDl := mul_nonneg (abs_nonneg D) (sub_nonneg.mpr hn₁)
  rw [hs]
  push_cast
  nlinarith only [hLogLinear, hnlarge, hBl, hDl, le_abs_self D]

/-- A pin that computes the irrational parameter violates the logarithmic
retention condition at each point of its critical fiber. -/
theorem pinnedSquareParameterFibre_not_retention {w : CantorSeq}
    (hirr : ∀ q : ℚ, cantorReal w ≠ (q : ℝ))
    (hrand : ∃ c : ℕ, ∀ n : ℕ, n ≤ oracleComplexity (∅ : Set ℕ) (cantorPrefix w n) + c)
    (x : PlanePoint)
    (hx : ComputableIn {charOracle (oracleJoin ∅ (pointOracle x))} (cantorPrefix w))
    {y : PlanePoint} (hy : y ∈ pinnedSquareParameterFibre w) :
    ¬ PinnedConditionC4 ∅ x y := by
  rcases hy with ⟨⟨u,v⟩, rfl⟩
  obtain ⟨D, hD⟩ := pinnedSquareFibre_precision_deficit hirr hrand x hx u v
  rintro ⟨C, hC, R, hR⟩
  obtain ⟨r, hr, hcontr⟩ := squareRoot_not_eventually_logarithmic (C+14) (C+D)
    (by linarith only [hC]) R
  linarith only [hD r, hR r hr, hcontr]

end

end Kolmogorov.PointToSet
