/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import EffectiveDimension.Oracle.ChainUpper
import EffectiveDimension.Oracle.ConditionalSymmetry
import KolmogorovMathlib.Prefix.ConditionalSymmetry
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.Oracle.Universal.Optimal
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Log.Base
import KolmogorovMathlib.Interface.ComputableReals
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable

/-!
# Ingredients of the point chain rule in Euclidean space

Relative coding facts and the geometry needed to compare a point of `ℝ^{m+n}` with its two
blocks; this module proves the ingredients, not the chain rule for points itself.

* Relative prefix-complexity bounds under computable maps of the output or of the condition
  (`oracle_output_map_le`, `oracle_condition_map_le`), and the quantitative string chain rule
  for plain complexity relative to an oracle, with logarithmic error terms
  (`oracle_string_chain_quantitative`).
* The conditional precision complexity of a point `x` given a point `y` (minimum over outputs,
  maximum over conditions), its finiteness and attainment
  (`conditionalPrecisionComplexity_finite`, `conditionalPrecisionComplexity_max_attained`).
* Concatenation of Euclidean points with its norm and distance identities and the comparison of
  balls in `ℝ^{m+n}` with products of balls (`euclideanAppend_ball_of_coordinate_balls`).
* The signed rational dyadic grid: coordinatewise floors with explicit error, the distance bound
  from a rational point to its grid point, and computability of the grid and of the joining and
  splitting codes of rational vectors, relative to every oracle where applicable
  (`rationalEuclideanGridCode_computableIn`), ending with the equality up to an additive
  constant of the complexity of a joined rational vector and of the pair of its blocks
  (`oracle_rationalEuclidean_join_pair_equiv`).

Reference: J. H. Lutz and N. Lutz (2018), arXiv:1511.00442, Theorem 3 and Section 4.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- An oracle-relative computable transformation of a program's output
changes conditional prefix complexity by at most a constant.
This is the relative coding operation used in the proof of
Lutz–Lutz (2018), Theorem 3; compare the ordinary prefix-complexity
mapping inequality of KolmogorovMathlib. -/
theorem oracle_output_map_le (A : Set ℕ)
    (f : BitString → BitString) (hf : Computable f) :
    ∃ c : ℕ, ∀ x y : BitString,
      oraclePrefixComplexityNat A (f x) y ≤
        oraclePrefixComplexityNat A x y + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pr => (U pr).map f
  have hU := exists_optimalOraclePrefix_spec A
  have hUpart : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn (charOracle A) U).mp hU.1
  have hpost : ComputableIn₂ {charOracle A}
      (fun (_ : BitString × BitString) (w : BitString) => f w) :=
    (hf.comp Computable.snd).computableIn.to₂
  have hDpart : PartrecIn {charOracle A} D := hUpart.map hpost
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn (charOracle A) D).mpr hDpart
  have hDprefix : IsPrefixMachine D := by
    intro y p hp q hq hpre
    change (U (p, y)).Dom at hp
    change (U (q, y)).Dom at hq
    exact hU.2.1 y hp hq hpre
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDprefix
  refine ⟨c, fun x y => ?_⟩
  have hKP : KP U (f x) y ≤ KP U x y + (c : ENat) := by
    calc
      KP U (f x) y ≤ KP D (f x) y + (c : ENat) := hc (f x) y
      _ ≤ KP U x y + (c : ENat) := by
        gcongr
        apply sInf_le_sInf
        rintro n ⟨p, ⟨hp, hx⟩, rfl⟩
        exact ⟨p, ⟨hp, congrArg f hx⟩, rfl⟩
  have hNat :
      (oraclePrefixComplexityNat A (f x) y : ENat) ≤
        (oraclePrefixComplexityNat A x y : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe A (f x) y,
      oraclePrefixComplexity_coe A x y]
    change KP U (f x) y ≤ KP U x y + (c : ENat)
    exact hKP
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hNat)

/-- Computing a conditional context from an existing one costs
only a constant in oracle-relative prefix complexity.
This is the relative context transformation used in
Lutz–Lutz (2018), Theorem 3. -/
theorem oracle_condition_map_le (A : Set ℕ)
    (f : BitString → BitString) (hf : Computable f) :
    ∃ c : ℕ, ∀ x y : BitString,
      oraclePrefixComplexityNat A x y ≤
        oraclePrefixComplexityNat A x (f y) + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pr => U (pr.1, f pr.2)
  have hU := exists_optimalOraclePrefix_spec A
  have hUpart : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn (charOracle A) U).mp hU.1
  have hargs : Computable (fun pr : BitString × BitString =>
      (pr.1, f pr.2)) :=
    Computable.fst.pair (hf.comp Computable.snd)
  have hDpart : PartrecIn {charOracle A} D :=
    hUpart.comp hargs.computableIn
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn (charOracle A) D).mpr hDpart
  have hDprefix : IsPrefixMachine D := by
    intro y p hp q hq hpre
    change (U (p, f y)).Dom at hp
    change (U (q, f y)).Dom at hq
    exact hU.2.1 (f y) hp hq hpre
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDprefix
  refine ⟨c, fun x y => ?_⟩
  have hKP : KP U x y ≤ KP U x (f y) + (c : ENat) := by
    calc
      KP U x y ≤ KP D x y + (c : ENat) := hc x y
      _ ≤ KP U x (f y) + (c : ENat) := by
        gcongr
        apply sInf_le_sInf
        rintro n ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
  have hNat :
      (oraclePrefixComplexityNat A x y : ENat) ≤
        (oraclePrefixComplexityNat A x (f y) : ENat) +
          (c : ENat) := by
    rw [oraclePrefixComplexity_coe A x y,
      oraclePrefixComplexity_coe A x (f y)]
    change KP U x y ≤ KP U x (f y) + (c : ENat)
    exact hKP
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hNat)

/-- The self-delimiting complexity of a natural number relative
to an arbitrary oracle is at most twice its binary logarithm
plus a constant independent of the natural number.
See Lutz–Lutz (2018), Appendix A, and the relative tuple
coding inequality of KolmogorovMathlib. -/
theorem oracleNatComplexity_log_bound (A : Set ℕ) :
    ∃ c : ℝ, ∀ t : ℕ,
      (oracleNatComplexity A t : ℝ) ≤
        2 * Real.logb 2 ((t : ℝ) + 1) + c := by
  obtain ⟨cproj, hproj⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨chead, hhead⟩ := oracle_tuple_bounds_overhead A
  refine ⟨(oracleNatComplexity A 0 : ℝ) +
      (cproj : ℝ) + (chead : ℝ), ?_⟩
  intro t
  have hproject :
      oracleNatComplexity A t ≤
        oraclePairComplexity A 0 t + cproj := by
    simpa [oracleNatComplexity, oraclePairComplexity,
      oracleComplexity, decodeSecond_pairCode] using
      hproj (pairCode (natBits 0) (natBits t)) []
  have hprojectReal :
      (oracleNatComplexity A t : ℝ) ≤
        (oraclePairComplexity A 0 t : ℝ) + cproj := by
    exact_mod_cast hproject
  have hheader := hhead 0 t
  linarith

/-- The unrelativized numerical form of the relative
conditional two-stage upper chain rule: all conditional prefix
complexities are finite, so the ENat inequality can be read
as an inequality of naturals.
See Lutz–Lutz (2018), Appendix A, staged symmetry of information. -/
private theorem oracle_chain_upper_nat (A : Set ℕ) :
    ∃ a : ℕ, ∀ z v u : BitString,
      oraclePrefixComplexityNat A (pairCode v u) z ≤
        oraclePrefixComplexityNat A v z +
          oraclePrefixComplexityNat A u
            (Kolmogorov.prefixCondComplexityContext z v
              (oraclePrefixComplexityNat A v z)) + a := by
  obtain ⟨a, ha⟩ := oracle_chain_upper A
  refine ⟨a, ?_⟩
  intro z v u
  have h :
      (oraclePrefixComplexityNat A (pairCode v u) z : ENat) ≤
        (oraclePrefixComplexityNat A v z : ENat) +
        (oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v
            (oraclePrefixComplexityNat A v z)) : ENat) +
          (a : ENat) := by
    rw [oraclePrefixComplexity_coe A (pairCode v u) z,
      oraclePrefixComplexity_coe A v z,
      oraclePrefixComplexity_coe A u
        (Kolmogorov.prefixCondComplexityContext z v
          (oraclePrefixComplexityNat A v z))]
    exact ha z v u
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using h)

/-- Finiteness similarly turns the guarded relative
conditional lower chain rule into an inequality of naturals.
See Lutz–Lutz (2018), Appendix A, staged symmetry of information. -/
private theorem oracle_chain_lower_nat (A : Set ℕ) :
    ∃ b : ℕ, ∀ z v u : BitString,
      oraclePrefixComplexityNat A v z +
        oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v
            (oraclePrefixComplexityNat A v z)) ≤
        oraclePrefixComplexityNat A (pairCode v u) z + b := by
  obtain ⟨b, hb⟩ := oracle_chain_lower A
  refine ⟨b, ?_⟩
  intro z v u
  let k := oraclePrefixComplexityNat A v z
  have hk : (k : ENat) = oraclePrefixComplexity A v z :=
    oraclePrefixComplexity_coe A v z
  have h := hb z v u k hk
  have hcast :
      ((k + oraclePrefixComplexityNat A u
        (Kolmogorov.prefixCondComplexityContext z v k) : ℕ) : ENat) ≤
        ((oraclePrefixComplexityNat A (pairCode v u) z + b : ℕ) : ENat) := by
    calc
      ((k + oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v k) : ℕ) : ENat) =
          (k : ENat) + oraclePrefixComplexity A u
            (Kolmogorov.prefixCondComplexityContext z v k) := by
        simp only [Nat.cast_add, oraclePrefixComplexity_coe]
      _ ≤ oraclePrefixComplexity A (pairCode v u) z + (b : ENat) := h
      _ = ((oraclePrefixComplexityNat A (pairCode v u) z + b : ℕ) : ENat) := by
        simp only [Nat.cast_add, oraclePrefixComplexity_coe]
  exact ENat.natCast_le_natCast.mp hcast

/-- Forgetting the self-delimiting complexity value in a staged
conditional context leaves its original pair of strings.
See Lutz–Lutz (2018), Appendix A, the removal of short
conditional information. -/
private def prefixConditionWithoutLength (w : BitString) : BitString :=
  pairCode (decodeFirst w) (decodeFirst (decodeSecond w))

private theorem computable_pairCode_of_computable
    {α : Type*} [Primcodable α]
    (f g : α → BitString)
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => pairCode (f a) (g a)) := by
  have h := pairCode_computable.comp (hf.pair hg)
  exact h

private theorem prefixConditionWithoutLength_computable :
    Computable prefixConditionWithoutLength := by
  unfold prefixConditionWithoutLength
  have h := computable_pairCode_of_computable
    decodeFirst (fun w => decodeFirst (decodeSecond w))
    decodeFirst_computable
    (decodeFirst_computable.comp decodeSecond_computable)
  exact h

/-- If an additional finite string is available as conditional
information, removing it costs at most its own oracle-relative
complexity of the information string and a fixed constant.
See Lutz–Lutz (2018), Appendix A, and the conditional
prefix chain inequality. -/
theorem oracle_conditional_remove_short_info (A : Set ℕ) :
    ∃ c : ℕ, ∀ u v k : BitString,
      oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A u (pairCode v k) +
          oracleComplexity A k + c := by
  obtain ⟨aup, hup⟩ := oracle_chain_upper_nat A
  obtain ⟨cproj, hproj⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cweak, hweak⟩ :=
    oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  obtain ⟨cstage, hstage⟩ :=
    oracle_condition_map_le A prefixConditionWithoutLength
      prefixConditionWithoutLength_computable
  refine ⟨aup + cproj + cweak + cstage, ?_⟩
  intro u v k
  let stage := Kolmogorov.prefixCondComplexityContext v k
    (oraclePrefixComplexityNat A k v)
  have hproj' :
      oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A (pairCode k u) v + cproj := by
    simpa only [decodeSecond_pairCode] using
      hproj (pairCode k u) v
  have hupper' :
      oraclePrefixComplexityNat A (pairCode k u) v ≤
        oraclePrefixComplexityNat A k v +
          oraclePrefixComplexityNat A u stage + aup := by
    exact hup v k u
  have hweak' :
      oraclePrefixComplexityNat A k v ≤
        oracleComplexity A k + cweak := by
    simpa only [oracleComplexity] using hweak k v
  have hstage' :
      oraclePrefixComplexityNat A u stage ≤
        oraclePrefixComplexityNat A u (pairCode v k) + cstage := by
    simpa only [stage, prefixConditionWithoutLength,
      Kolmogorov.prefixCondComplexityContext,
      decodeFirst_pairCode, decodeSecond_pairCode] using
      hstage u stage
  omega

/-- From the code of a string and a self-delimiting natural
parameter, recover the staged context encoding that records
both strings and the natural parameter.
See Lutz–Lutz (2018), Appendix A. -/
private def prefixConditionWithLength (w : BitString) : BitString :=
  Kolmogorov.prefixCondComplexityContext []
    (decodeFirst w) (decodeBits (decodeSecond w))

private theorem prefixConditionWithLength_computable :
    Computable prefixConditionWithLength := by
  unfold prefixConditionWithLength
  have hargs : Computable (fun w : BitString =>
      ((([] : BitString), decodeFirst w),
        decodeBits (decodeSecond w))) :=
    ((Computable.const ([] : BitString)).pair decodeFirst_computable).pair
      (decodeBits_computable.comp decodeSecond_computable)
  exact Kolmogorov.prefixCondComplexityContext_computable.comp hargs

/-- The two-sided oracle prefix string chain rule has the usual
constant upper error and an explicit twice-logarithmic lower
error for the removed complexity value.
See Lutz–Lutz (2018), Theorem 3 and Appendix A, and
ordinary staged prefix symmetry of information. -/
theorem oracle_string_chain_quantitative (A : Set ℕ) :
    ∃ c : ℝ, ∀ v u : BitString,
      (oracleComplexity A (pairCode v u) : ℝ) ≤
        (oracleComplexity A v : ℝ) +
          (oraclePrefixComplexityNat A u v : ℝ) + c ∧
      (oracleComplexity A v : ℝ) +
          (oraclePrefixComplexityNat A u v : ℝ) ≤
        (oracleComplexity A (pairCode v u) : ℝ) +
          2 * Real.logb 2 ((oracleComplexity A v : ℝ) + 1) + c := by
  obtain ⟨aup, hup⟩ := oracle_chain_upper_nat A
  obtain ⟨blo, hlo⟩ := oracle_chain_lower_nat A
  obtain ⟨crem, hrem⟩ := oracle_conditional_remove_short_info A
  obtain ⟨cfrom, hfrom⟩ :=
    oracle_condition_map_le A
      (fun z : BitString => decodeFirst (decodeSecond z))
      (decodeFirst_computable.comp decodeSecond_computable)
  obtain ⟨cto, hto⟩ :=
    oracle_condition_map_le A
      prefixConditionWithLength prefixConditionWithLength_computable
  obtain ⟨clog, hlog⟩ := oracleNatComplexity_log_bound A
  let c : ℝ :=
    ((aup + blo + crem + cfrom + cto : ℕ) : ℝ) + max clog 0
  refine ⟨c, ?_⟩
  intro v u
  let k := oracleComplexity A v
  let stage := Kolmogorov.prefixCondComplexityContext [] v k
  have hupper :
      oracleComplexity A (pairCode v u) ≤
        k + oraclePrefixComplexityNat A u stage + aup := by
    simpa only [oracleComplexity, stage, k] using hup [] v u
  have hlower :
      k + oraclePrefixComplexityNat A u stage ≤
        oracleComplexity A (pairCode v u) + blo := by
    simpa only [oracleComplexity, stage, k] using hlo [] v u
  have hfrom' :
      oraclePrefixComplexityNat A u stage ≤
        oraclePrefixComplexityNat A u v + cfrom := by
    simpa only [stage, Kolmogorov.prefixCondComplexityContext,
      decodeFirst_pairCode, decodeSecond_pairCode] using
      hfrom u stage
  have hremove :
      oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A u (pairCode v (natBits k)) +
          oracleNatComplexity A k + crem := by
    simpa only [oracleNatComplexity, oracleComplexity] using
      hrem u v (natBits k)
  have hto' :
      oraclePrefixComplexityNat A u (pairCode v (natBits k)) ≤
        oraclePrefixComplexityNat A u stage + cto := by
    simpa only [stage, prefixConditionWithLength,
      decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits] using
      hto u (pairCode v (natBits k))
  have hupperNat :
      oracleComplexity A (pairCode v u) ≤
        oracleComplexity A v +
          oraclePrefixComplexityNat A u v + aup + cfrom := by
    omega
  have hlowerNat :
      oracleComplexity A v +
          oraclePrefixComplexityNat A u v ≤
        oracleComplexity A (pairCode v u) +
          oracleNatComplexity A k + blo + crem + cto := by
    omega
  have hupperReal :
      (oracleComplexity A (pairCode v u) : ℝ) ≤
        (oracleComplexity A v : ℝ) +
          (oraclePrefixComplexityNat A u v : ℝ) +
            (aup : ℝ) + (cfrom : ℝ) := by
    exact_mod_cast hupperNat
  have hlowerReal :
      (oracleComplexity A v : ℝ) +
          (oraclePrefixComplexityNat A u v : ℝ) ≤
        (oracleComplexity A (pairCode v u) : ℝ) +
          (oracleNatComplexity A k : ℝ) +
          (blo : ℝ) + (crem : ℝ) + (cto : ℝ) := by
    exact_mod_cast hlowerNat
  have hlog' :
      (oracleNatComplexity A k : ℝ) ≤
        2 * Real.logb 2 ((k : ℝ) + 1) + clog :=
    hlog k
  have hconstUpper : (aup : ℝ) + (cfrom : ℝ) ≤ c := by
    dsimp [c]
    push_cast
    have hrest : (0 : ℝ) ≤
        (blo : ℝ) + (crem : ℝ) + (cto : ℝ) := by positivity
    linarith [le_max_right clog 0]
  have hconstLower :
      (blo : ℝ) + (crem : ℝ) + (cto : ℝ) + clog ≤ c := by
    dsimp [c]
    push_cast
    have ha0 : (0 : ℝ) ≤ (aup : ℝ) := Nat.cast_nonneg _
    have hf0 : (0 : ℝ) ≤ (cfrom : ℝ) := Nat.cast_nonneg _
    linarith [le_max_left clog 0]
  constructor
  · calc
      (oracleComplexity A (pairCode v u) : ℝ) ≤
          (oracleComplexity A v : ℝ) +
            (oraclePrefixComplexityNat A u v : ℝ) +
              (aup : ℝ) + (cfrom : ℝ) := hupperReal
      _ ≤ (oracleComplexity A v : ℝ) +
            (oraclePrefixComplexityNat A u v : ℝ) + c := by
        linarith [hconstUpper]
  · calc
      (oracleComplexity A v : ℝ) +
          (oraclePrefixComplexityNat A u v : ℝ) ≤
        (oracleComplexity A (pairCode v u) : ℝ) +
          (oracleNatComplexity A k : ℝ) +
            (blo : ℝ) + (crem : ℝ) + (cto : ℝ) := hlowerReal
      _ ≤ (oracleComplexity A (pairCode v u) : ℝ) +
            2 * Real.logb 2 ((oracleComplexity A v : ℝ) + 1) +
              ((blo : ℝ) + (crem : ℝ) + (cto : ℝ) + clog) := by
        dsimp only [k] at hlog'
        linarith [hlog']
      _ ≤ (oracleComplexity A (pairCode v u) : ℝ) +
            2 * Real.logb 2 ((oracleComplexity A v : ℝ) + 1) + c := by
        linarith [hconstLower]

/-- The canonical natural index of a rational Euclidean center is
obtained by re-encoding its decoded rational vector, so invalid
enumeration codes and duplicate codes cannot convey extra
conditional advice. See Lutz–Lutz (2018), Section 4. -/
def euclideanCanonicalIndex (d : ℕ) (i : ℕ) : ℕ :=
  @Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _)
    ((@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) i).getD 0)

/-- Canonicalization does not change the Euclidean center.
See Lutz–Lutz (2018), Section 4, rational approximations. -/
theorem euclideanCanonicalIndex_center (d i : ℕ) :
    (euclideanPresentation d).ι (euclideanCanonicalIndex d i) =
      (euclideanPresentation d).ι i := by
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  funext j
  simp [euclideanPresentation, euclideanCanonicalIndex]

/-- Oracle-relative conditional complexity of two canonical
rational-vector indices, with the condition as the second input
of the prefix machine. See Lutz–Lutz (2018), Section 4. -/
noncomputable def oracleConditionalIndexComplexity
    (A : Set ℕ) (i j : ℕ) : ℕ :=
  oraclePrefixComplexityNat A (natBits i) (natBits j)

/-- At precision r for the first Euclidean point and precision s
for the second, conditional point complexity takes the maximum
over all rational condition approximants of the minimum over
rational output approximants, using canonical natural codes.
See Lutz–Lutz (2018), Section 4 and Theorem 3. -/
noncomputable def conditionalPrecisionComplexity
    (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r s : ℕ) : ENat :=
  ⨆ j : ℕ,
    ⨆ (_hj :
      dist ((euclideanPresentation n).ι j) y < dyadicRadius s),
      ⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat)

private theorem conditionalPrecisionMinimum_attained
    (m n : ℕ)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (j : ℕ) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i')
            (euclideanCanonicalIndex n j) : ENat)) =
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) : ENat) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) = k
  let i₀ : ℕ := euclideanPointIndex x r
  have hi₀ :
      dist ((euclideanPresentation m).ι i₀) x < dyadicRadius r :=
    euclideanPointIndex_spec x r
  have hP : ∃ k : ℕ, P k := by
    refine ⟨oracleConditionalIndexComplexity A
      (euclideanCanonicalIndex m i₀)
      (euclideanCanonicalIndex n j), i₀, hi₀, rfl⟩
  let k₀ : ℕ := Nat.find hP
  obtain ⟨i, hi, hk⟩ : P k₀ := Nat.find_spec hP
  have hminimum (i' : ℕ)
      (hi' :
        dist ((euclideanPresentation m).ι i') x < dyadicRadius r) :
      k₀ ≤ oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i')
        (euclideanCanonicalIndex n j) := by
    exact Nat.find_min' hP ⟨i', hi', rfl⟩
  refine ⟨i, hi, ?_⟩
  apply le_antisymm
  · exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  · rw [hk]
    apply le_iInf
    intro i'
    apply le_iInf
    intro hi'
    exact_mod_cast hminimum i' hi'

/-- The min-over-output/max-over-condition precision complexity is
finite at all positive dyadic radii: one legal output code has
bounded complexity uniformly over all condition codes.
See Lutz–Lutz (2018), Section 4. -/
theorem conditionalPrecisionComplexity_finite
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r s : ℕ) :
    conditionalPrecisionComplexity m n hm hn A x y r s ≠ ⊤ := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  let i₀ : ℕ := euclideanPointIndex x r
  have hi₀ :
      dist ((euclideanPresentation m).ι i₀) x < dyadicRadius r :=
    euclideanPointIndex_spec x r
  let M : ℕ :=
    oracleComplexity A (natBits (euclideanCanonicalIndex m i₀)) + c
  have hbound :
      conditionalPrecisionComplexity m n hm hn A x y r s ≤
        (M : ENat) := by
    unfold conditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun _hj => ?_
    calc
      (⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat)) ≤
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i₀)
          (euclideanCanonicalIndex n j) : ENat) :=
            iInf_le_of_le i₀ (iInf_le_of_le hi₀ le_rfl)
      _ ≤ (M : ENat) := by
        have hNat :=
          hc (natBits (euclideanCanonicalIndex m i₀))
            (natBits (euclideanCanonicalIndex n j))
        exact_mod_cast hNat
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M) hbound

/-- The natural value of finite conditional precision complexity
at positive dyadic scales. Finiteness is justified by
conditionalPrecisionComplexity_finite.
See Lutz–Lutz (2018), Section 4. -/
noncomputable def conditionalPrecisionComplexityNat
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r s : ℕ) : ℕ :=
  (conditionalPrecisionComplexity m n hm hn A x y r s).toNat

/-- The outer maximum over admissible rational condition points
and its inner minimum over admissible rational output points
are attained. This uses the finite range of natural complexity
values, not a compactness assertion about the set of rational
approximations.
See Lutz–Lutz (2018), Section 4. -/
theorem conditionalPrecisionComplexity_max_attained
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r s : ℕ) :
    ∃ j : ℕ,
      dist ((euclideanPresentation n).ι j) y < dyadicRadius s ∧
      ∃ i : ℕ,
        dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
        conditionalPrecisionComplexityNat m n hm hn A x y r s =
          oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) := by
  classical
  let I : ℕ → ℕ := fun j =>
    Classical.choose
      (conditionalPrecisionMinimum_attained m n A x r j)
  have hI (j : ℕ) :
      dist ((euclideanPresentation m).ι (I j)) x < dyadicRadius r ∧
      (⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat)) =
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m (I j))
            (euclideanCanonicalIndex n j) : ENat) :=
    Classical.choose_spec
      (conditionalPrecisionMinimum_attained m n A x r j)
  let F : ℕ → ℕ := fun j =>
    oracleConditionalIndexComplexity A
      (euclideanCanonicalIndex m (I j))
      (euclideanCanonicalIndex n j)
  have hinner (j : ℕ) :
      (⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat)) =
        (F j : ENat) := (hI j).2
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  let i₀ : ℕ := euclideanPointIndex x r
  have hi₀ :
      dist ((euclideanPresentation m).ι i₀) x < dyadicRadius r :=
    euclideanPointIndex_spec x r
  let M : ℕ :=
    oracleComplexity A (natBits (euclideanCanonicalIndex m i₀)) + c
  have hFbound (j : ℕ) : F j ≤ M := by
    have hNat :
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i₀)
          (euclideanCanonicalIndex n j) ≤ M :=
      hc (natBits (euclideanCanonicalIndex m i₀))
        (natBits (euclideanCanonicalIndex n j))
    have hInf :
        (F j : ENat) ≤
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i₀)
            (euclideanCanonicalIndex n j) : ENat) := by
      rw [← hinner j]
      exact iInf_le_of_le i₀ (iInf_le_of_le hi₀ le_rfl)
    have hcast : (F j : ENat) ≤ (M : ENat) :=
      hInf.trans (by exact_mod_cast hNat)
    exact ENat.natCast_le_natCast.mp hcast
  let j₀ : ℕ := euclideanPointIndex y s
  have hj₀ :
      dist ((euclideanPresentation n).ι j₀) y < dyadicRadius s :=
    euclideanPointIndex_spec y s
  let T : Finset ℕ := (Finset.range (M + 1)).filter
    (fun k => ∃ j : ℕ,
      dist ((euclideanPresentation n).ι j) y < dyadicRadius s ∧
      F j = k)
  have hT : T.Nonempty := by
    refine ⟨F j₀, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hFbound j₀)),
      ⟨j₀, hj₀, rfl⟩⟩
  let kstar : ℕ := T.max' hT
  have hkstar : kstar ∈ T := Finset.max'_mem T hT
  obtain ⟨jstar, hjstar, hFstar⟩ :=
    (Finset.mem_filter.mp hkstar).2
  have hmax (j : ℕ)
      (hj :
        dist ((euclideanPresentation n).ι j) y < dyadicRadius s) :
      F j ≤ F jstar := by
    have hmem : F j ∈ T := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hFbound j)),
        ⟨j, hj, rfl⟩⟩
    have hle : F j ≤ kstar := Finset.le_max' T (F j) hmem
    simpa only [hFstar] using hle
  have hsup :
      conditionalPrecisionComplexity m n hm hn A x y r s =
        (F jstar : ENat) := by
    unfold conditionalPrecisionComplexity
    apply le_antisymm
    · refine iSup_le fun j => iSup_le fun hj => ?_
      rw [hinner j]
      exact_mod_cast hmax j hj
    · apply le_iSup_of_le jstar
      apply le_iSup_of_le hjstar
      rw [hinner jstar]
  refine ⟨jstar, hjstar, I jstar, (hI jstar).1, ?_⟩
  change (conditionalPrecisionComplexity m n hm hn A x y r s).toNat =
    F jstar
  rw [hsup]
  rfl

open scoped BigOperators

/-- Concatenation of two Euclidean coordinate blocks in their native
Hilbert-space metric. See Lutz–Lutz (2018), Theorem 3. -/
noncomputable def euclideanAppend {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  WithLp.toLp 2 (Fin.append (fun i => x i) (fun j => y j))

/-- The first coordinate block of a Euclidean concatenation is unchanged.
See the product-space geometry in Lutz–Lutz (2018), Theorem 3. -/
@[simp] theorem euclideanAppend_castAdd {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    euclideanAppend x y (Fin.castAdd n i) = x i := by
  simp [euclideanAppend]

/-- The second coordinate block of a Euclidean concatenation is unchanged.
See the product-space geometry in Lutz–Lutz (2018), Theorem 3. -/
@[simp] theorem euclideanAppend_natAdd {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    euclideanAppend x y (Fin.natAdd m j) = y j := by
  simp [euclideanAppend]

/-- The squared Euclidean norm is additive over disjoint coordinate
blocks, including zero-dimensional blocks.
See Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_norm_sq {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanAppend x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  calc
    ‖euclideanAppend x y‖ ^ 2 =
        ∑ i : Fin (m + n), ‖euclideanAppend x y i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq _
    _ = (∑ i : Fin m, ‖x i‖ ^ 2) +
          (∑ j : Fin n, ‖y j‖ ^ 2) := by
      rw [Fin.sum_univ_add]
      simp
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]

/-- The squared distance between concatenations is the sum of the
squared distances of the coordinate blocks.
See Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_dist_sq {m n : ℕ}
    (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) :
    dist (euclideanAppend x y) (euclideanAppend x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 := by
  calc
    dist (euclideanAppend x y) (euclideanAppend x' y') ^ 2 =
        ∑ i : Fin (m + n),
          dist (euclideanAppend x y i) (euclideanAppend x' y' i) ^ 2 :=
      EuclideanSpace.dist_sq_eq _ _
    _ = (∑ i : Fin m, dist (x i) (x' i) ^ 2) +
          (∑ j : Fin n, dist (y j) (y' j) ^ 2) := by
      rw [Fin.sum_univ_add]
      simp
    _ = dist x x' ^ 2 + dist y y' ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]

/-- Projection to the first Euclidean block does not increase distance.
See the product-metric estimate used in Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_dist_left_le {m n : ℕ}
    (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) :
    dist x x' ≤ dist (euclideanAppend x y) (euclideanAppend x' y') := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [euclideanAppend_dist_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Projection to the second Euclidean block does not increase distance.
See the product-metric estimate used in Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_dist_right_le {m n : ℕ}
    (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) :
    dist y y' ≤ dist (euclideanAppend x y) (euclideanAppend x' y') := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [euclideanAppend_dist_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A joint ball at precision r+1 projects into both coordinate
balls at the same precision. See Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_ball_projection {m n : ℕ}
    (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) (r : ℕ)
    (h : euclideanAppend x' y' ∈
      Metric.ball (euclideanAppend x y) (dyadicRadius (r + 1))) :
    x' ∈ Metric.ball x (dyadicRadius (r + 1)) ∧
      y' ∈ Metric.ball y (dyadicRadius (r + 1)) := by
  have hx := euclideanAppend_dist_left_le x' x y' y
  have hy := euclideanAppend_dist_right_le x' x y' y
  exact ⟨hx.trans_lt (Metric.mem_ball.mp h),
    hy.trans_lt (Metric.mem_ball.mp h)⟩

/-- Two coordinate balls at precision r+1 lie in the joint
Euclidean ball at precision r. See Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_ball_of_coordinate_balls {m n : ℕ}
    (x x' : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) (r : ℕ)
    (hx : x' ∈ Metric.ball x (dyadicRadius (r + 1)))
    (hy : y' ∈ Metric.ball y (dyadicRadius (r + 1))) :
    euclideanAppend x' y' ∈
      Metric.ball (euclideanAppend x y) (dyadicRadius r) := by
  have hR : 0 < dyadicRadius r := dyadicRadius_pos r
  have ht : 0 ≤ dyadicRadius (r + 1) :=
    (dyadicRadius_pos (r + 1)).le
  have hxsq : dist x' x ^ 2 < (dyadicRadius (r + 1)) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg ht).mpr (Metric.mem_ball.mp hx)
  have hysq : dist y' y ^ 2 < (dyadicRadius (r + 1)) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg ht).mpr (Metric.mem_ball.mp hy)
  have hhalf : dyadicRadius (r + 1) = dyadicRadius r / 2 := by
    simp only [dyadicRadius, pow_succ, div_eq_mul_inv]
  rw [hhalf] at hxsq hysq
  have hjoint :
      dist (euclideanAppend x' y') (euclideanAppend x y) ^ 2 <
        (dyadicRadius r) ^ 2 := by
    rw [euclideanAppend_dist_sq]
    nlinarith [sq_pos_of_pos hR]
  exact (sq_lt_sq₀ dist_nonneg hR.le).mp hjoint

/-- The natural Euclidean realization of a finite rational vector.
See the rational approximations in Lutz–Lutz (2018), Section 4. -/
noncomputable def rationalEuclideanPoint {d : ℕ}
    (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (q j : ℝ))

/-- Evaluation of the rational Euclidean realization in one coordinate.
See Lutz–Lutz (2018), Section 4. -/
@[simp] theorem rationalEuclideanPoint_apply {d : ℕ}
    (q : Fin d → ℚ) (j : Fin d) :
    rationalEuclideanPoint q j = (q j : ℝ) := rfl

/-- Rational Euclidean realization commutes with coordinate concatenation.
See Lutz–Lutz (2018), Theorem 3. -/
@[simp] theorem euclideanAppend_rationalEuclideanPoint {m n : ℕ}
    (p : Fin m → ℚ) (q : Fin n → ℚ) :
    euclideanAppend (rationalEuclideanPoint p)
      (rationalEuclideanPoint q) =
      rationalEuclideanPoint (Fin.append p q) := by
  apply PiLp.ext
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [euclideanAppend, PiLp.toLp_apply, Fin.append_left,
      rationalEuclideanPoint_apply]
  · intro i
    simp only [euclideanAppend, PiLp.toLp_apply, Fin.append_right,
      rationalEuclideanPoint_apply]

/-- The signed dyadic floor of a rational number, with denominator 2^k.
The integer floor, rather than a nonnegative truncation, is essential
for Euclidean coordinates outside the positive orthant.
See Lutz–Lutz (2018), Section 4. -/
noncomputable def rationalDyadicFloor (q : ℚ) (k : ℕ) : ℚ :=
  (⌊q * (2 : ℚ) ^ k⌋ : ℚ) / (2 : ℚ) ^ k

/-- A rational number lies between its dyadic floor and the next
grid point at precision k, for either sign of the rational.
See Lutz–Lutz (2018), Section 4. -/
theorem rationalDyadicFloor_error (q : ℚ) (k : ℕ) :
    0 ≤ q - rationalDyadicFloor q k ∧
      q - rationalDyadicFloor q k < (2 : ℚ)⁻¹ ^ k := by
  have hP : 0 < (2 : ℚ) ^ k := by positivity
  have hfloor :
      (⌊q * (2 : ℚ) ^ k⌋ : ℚ) ≤ q * (2 : ℚ) ^ k :=
    Int.floor_le _
  have hupper :
      q * (2 : ℚ) ^ k < (⌊q * (2 : ℚ) ^ k⌋ : ℚ) + 1 :=
    Int.lt_floor_add_one _
  have heq :
      q - rationalDyadicFloor q k =
        (q * (2 : ℚ) ^ k - (⌊q * (2 : ℚ) ^ k⌋ : ℚ)) /
          (2 : ℚ) ^ k := by
    unfold rationalDyadicFloor
    field_simp
  rw [heq]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hfloor) hP.le
  · have hdiff :
        q * (2 : ℚ) ^ k - (⌊q * (2 : ℚ) ^ k⌋ : ℚ) < 1 := by
      linarith [hupper]
    have hquot :=
      (div_lt_div_iff_of_pos_right hP).mpr hdiff
    simpa only [one_div, inv_pow] using hquot

/-- Coordinatewise rational dyadic floors at a common precision.
See Lutz–Lutz (2018), Section 4. -/
noncomputable def rationalDyadicGrid {d : ℕ}
    (q : Fin d → ℚ) (k : ℕ) : Fin d → ℚ :=
  fun j => rationalDyadicFloor (q j) k

/-- A coordinatewise distance bound implies its native Euclidean L2
distance bound, including dimension zero.
See Lutz–Lutz (2018), Section 4. -/
theorem rationalEuclideanPoint_dist_le_sqrt_card_mul {d : ℕ}
    (p q : Fin d → ℚ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ j : Fin d, dist (p j : ℝ) (q j : ℝ) ≤ ε) :
    dist (rationalEuclideanPoint p) (rationalEuclideanPoint q) ≤
      Real.sqrt d * ε := by
  rw [EuclideanSpace.dist_eq]
  calc
    Real.sqrt (∑ j : Fin d, dist (p j : ℝ) (q j : ℝ) ^ 2) ≤
        Real.sqrt (∑ _j : Fin d, ε ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro j _
      nlinarith [show 0 ≤ dist (p j : ℝ) (q j : ℝ)
        from dist_nonneg, h j]
    _ = Real.sqrt ((d : ℝ) * ε ^ 2) := by simp
    _ = Real.sqrt d * ε := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hε]

/-- The rational dyadic grid has Euclidean error at most the
square root of the dimension times the grid spacing.
See Lutz–Lutz (2018), Section 4. -/
theorem rationalDyadicGrid_dist_le {d : ℕ}
    (q : Fin d → ℚ) (k : ℕ) :
    dist (rationalEuclideanPoint (rationalDyadicGrid q k))
        (rationalEuclideanPoint q) ≤
      Real.sqrt d * dyadicRadius k := by
  have hcoord : ∀ j : Fin d,
      dist ((rationalDyadicGrid q k j : ℚ) : ℝ) (q j : ℝ) ≤
        dyadicRadius k := by
    intro j
    obtain ⟨hlo, hhi⟩ := rationalDyadicFloor_error (q j) k
    have hloR :
        (0 : ℝ) ≤ (q j : ℝ) - (rationalDyadicFloor (q j) k : ℝ) := by
      exact_mod_cast hlo
    have hhiR :
        (q j : ℝ) - (rationalDyadicFloor (q j) k : ℝ) <
          (2 : ℝ)⁻¹ ^ k := by
      have hcast :
          ((q j - rationalDyadicFloor (q j) k : ℚ) : ℝ) <
            (((2 : ℚ)⁻¹ ^ k : ℚ) : ℝ) := by
        exact_mod_cast hhi
      simpa using hcast
    change dist (rationalDyadicFloor (q j) k : ℝ) (q j : ℝ) ≤
      dyadicRadius k
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hloR]
    exact (by simpa only [dyadicRadius] using hhiR.le)
  exact rationalEuclideanPoint_dist_le_sqrt_card_mul _ _
    (dyadicRadius_pos k).le hcoord

/-- The precision offset compensating for the Euclidean norm of a finite
coordinate block. See Lutz–Lutz (2018), Theorem 3, dyadic approximation. -/
def dyadicGridShift (d : ℕ) : ℕ := Nat.clog 2 d + 2

/-- The square-root dimension factor is smaller than the precision
offset's dyadic denominator. See Lutz–Lutz (2018), Theorem 3. -/
private theorem sqrt_card_lt_pow_dyadicGridShift (d : ℕ) :
    Real.sqrt d < (2 : ℝ) ^ dyadicGridShift d := by
  let P : ℝ := (2 : ℝ) ^ Nat.clog 2 d
  have hP : (1 : ℝ) ≤ P := by
    dsimp [P]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hd : (d : ℝ) ≤ P := by
    dsimp [P]
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) d
  have hPnonneg : (0 : ℝ) ≤ P := by linarith
  have hP2 : P ≤ P ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hP hPnonneg
    nlinarith
  have hroot : Real.sqrt d ≤ P :=
    (Real.sqrt_le_iff).2 ⟨hPnonneg, hd.trans hP2⟩
  have hstrict : P < P * 4 := by nlinarith
  calc
    Real.sqrt d ≤ P := hroot
    _ < P * 4 := hstrict
    _ = (2 : ℝ) ^ dyadicGridShift d := by
      dsimp [P, dyadicGridShift]
      rw [pow_add]
      norm_num

/-- Rational floors are computable by recognition of the unique integer
between a rational number and its successor.
See Lutz–Lutz (2018), Section 4, effective dyadic grids. -/
private theorem rational_floor_of_computable {α : Type*} [Primcodable α]
    (g : α → ℚ) (hg : Computable g) :
    Computable (fun a : α => ⌊g a⌋) := by
  have hnum : Computable (fun z : α × ℤ => (g z.1).num) :=
    ComputableReals.primrec_ratNum.to_comp.comp (hg.comp Computable.fst)
  have hden : Computable (fun z : α × ℤ => ((g z.1).den : ℤ)) :=
    ComputableReals.primrec_natCastInt.to_comp.comp
      (ComputableReals.primrec_ratDen.to_comp.comp
        (hg.comp Computable.fst))
  have hsucc : Computable (fun z : α × ℤ => z.2 + 1) :=
    Computable₂.comp ComputableReals.primrec_intAdd.to_comp
      Computable.snd (Computable.const 1)
  have hleft : Computable
      (fun z : α × ℤ => z.2 * ((g z.1).den : ℤ)) :=
    Computable₂.comp ComputableReals.primrec_intMul.to_comp
      Computable.snd hden
  have hright : Computable
      (fun z : α × ℤ => (z.2 + 1) * ((g z.1).den : ℤ)) :=
    Computable₂.comp ComputableReals.primrec_intMul.to_comp hsucc hden
  have hle : Computable
      (fun z : α × ℤ =>
        decide (z.2 * ((g z.1).den : ℤ) ≤ (g z.1).num)) :=
    Computable₂.comp ComputableReals.primrec_intLe.decide.to_comp
      hleft hnum
  have hlt : Computable
      (fun z : α × ℤ =>
        decide ((g z.1).num < (z.2 + 1) * ((g z.1).den : ℤ))) :=
    Computable₂.comp ComputableReals.primrec_intLt.decide.to_comp
      hnum hright
  have htest : Computable₂
      (fun (a : α) (k : ℤ) =>
        decide (k * ((g a).den : ℤ) ≤ (g a).num) &&
        decide ((g a).num < (k + 1) * ((g a).den : ℤ))) :=
    Computable₂.comp
      (Primrec.dom_bool₂ (fun u v : Bool => u && v)).to_comp hle hlt
  refine ComputableReals.computable_of_verifier
    (p := fun (a : α) (k : ℤ) =>
      decide (k * ((g a).den : ℤ) ≤ (g a).num) &&
      decide ((g a).num < (k + 1) * ((g a).den : ℤ)))
    htest ?_
  intro a k
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hdenpos : (0 : ℚ) < ((g a).den : ℚ) := by
    exact_mod_cast (g a).pos
  have hfloorLeft :
      k * ((g a).den : ℤ) ≤ (g a).num ↔ (k : ℚ) ≤ g a := by
    constructor
    · intro hk
      calc
        (k : ℚ) ≤ ((g a).num : ℚ) / ((g a).den : ℚ) :=
          (le_div_iff₀ hdenpos).2 (by exact_mod_cast hk)
        _ = g a := Rat.num_div_den _
    · intro hk
      have hq : (k : ℚ) ≤ ((g a).num : ℚ) / ((g a).den : ℚ) := by
        rwa [Rat.num_div_den]
      exact_mod_cast (le_div_iff₀ hdenpos).1 hq
  have hfloorRight :
      (g a).num < (k + 1) * ((g a).den : ℤ) ↔
        g a < (k : ℚ) + 1 := by
    constructor
    · intro hk
      calc
        g a = ((g a).num : ℚ) / ((g a).den : ℚ) :=
          (Rat.num_div_den _).symm
        _ < (k : ℚ) + 1 :=
          (div_lt_iff₀ hdenpos).2 (by exact_mod_cast hk)
    · intro hk
      have hq :
          ((g a).num : ℚ) / ((g a).den : ℚ) < (k : ℚ) + 1 := by
        rwa [Rat.num_div_den]
      exact_mod_cast (div_lt_iff₀ hdenpos).1 hq
  rw [hfloorLeft, hfloorRight]
  exact ⟨fun h => (Int.floor_eq_iff.mpr h).symm,
    fun h => Int.floor_eq_iff.mp h.symm⟩

/-- The signed dyadic floor of a rational is computable uniformly in
the rational and the precision. See Lutz–Lutz (2018), Section 4. -/
private theorem computable_rational_mul_of_computable
    {α : Type*} [Primcodable α]
    (f g : α → ℚ)
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a * g a) := by
  have h := computable₂_ratMul.comp hf hg
  exact h

private theorem computable_rational_quotient
    {α : Type*} [Primcodable α]
    (N : α → ℤ) (D : α → ℕ)
    (hN : Computable N) (hD : Computable D)
    (hDpos : ∀ a, 0 < D a) :
    Computable (fun a => (N a : ℚ) / (D a : ℚ)) :=
  computable_of_num_den hN hD hDpos (fun _ => rfl)

private theorem computable_two_pow_rat :
    Computable (fun r : ℕ => (2 : ℚ) ^ r) := by
  have h := computable_nat_to_rat.comp comp_pow
  exact h.of_eq (fun r => by simp only [Nat.cast_pow, Nat.cast_ofNat])

private theorem computable_rational_scaled :
    Computable (fun z : ℚ × ℕ => z.1 * (2 : ℚ) ^ z.2) := by
  have hsnd : Computable (fun z : ℚ × ℕ => z.2) := Computable.snd
  have hfst : Computable (fun z : ℚ × ℕ => z.1) := Computable.fst
  have hpow : Computable (fun z : ℚ × ℕ => (2 : ℚ) ^ z.2) :=
    computable_two_pow_rat.comp hsnd
  exact computable_rational_mul_of_computable
    (fun z : ℚ × ℕ => z.1) (fun z : ℚ × ℕ => (2 : ℚ) ^ z.2) hfst hpow

private theorem computable_rational_scaled_floor :
    Computable (fun z : ℚ × ℕ => ⌊z.1 * (2 : ℚ) ^ z.2⌋) :=
  rational_floor_of_computable
    (fun z : ℚ × ℕ => z.1 * (2 : ℚ) ^ z.2) computable_rational_scaled

/-- Signed rational dyadic floors are uniformly computable from the
rational and the exponent. See Lutz–Lutz (2018), Section 4. -/
theorem rationalDyadicFloor_computable :
    Computable (fun z : ℚ × ℕ => rationalDyadicFloor z.1 z.2) := by
  have hsnd : Computable (fun z : ℚ × ℕ => z.2) := Computable.snd
  have hpowNat : Computable (fun z : ℚ × ℕ => (2 : ℕ) ^ z.2) :=
    comp_pow.comp hsnd
  have hquot := computable_rational_quotient
    (fun z : ℚ × ℕ => ⌊z.1 * (2 : ℚ) ^ z.2⌋)
    (fun z : ℚ × ℕ => (2 : ℕ) ^ z.2)
    computable_rational_scaled_floor hpowNat
    (fun z => pow_pos (by norm_num : (0 : ℕ) < 2) z.2)
  refine hquot.of_eq (fun z => ?_)
  simp only [rationalDyadicFloor, Nat.cast_pow, Nat.cast_ofNat]

/-- Finite signed dyadic floors are uniformly computable from a rational
vector and an exponent. See Lutz–Lutz (2018), Section 4. -/
private theorem computable_fin_coordinates
    {α : Type*} [Primcodable α] {d : ℕ}
    (f : α → Fin d → ℚ)
    (hf : ∀ j : Fin d, Computable (fun a => f a j)) :
    Computable f := by
  have hv : Computable (fun a : α =>
      List.Vector.ofFn (fun j : Fin d => f a j)) :=
    Computable.vector_ofFn hf
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun a => by
    funext j
    simp only [List.Vector.get_ofFn])

private theorem computable_rational_dyadic_floor_of_computable
    {α : Type*} [Primcodable α]
    (f : α → ℚ) (g : α → ℕ)
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => rationalDyadicFloor (f a) (g a)) := by
  have h := rationalDyadicFloor_computable.comp (hf.pair hg)
  exact h

private theorem rationalDyadicGrid_computable (d : ℕ) :
    Computable (fun z : (Fin d → ℚ) × ℕ =>
      rationalDyadicGrid z.1 z.2) := by
  have hcoord : ∀ j : Fin d, Computable
      (fun z : (Fin d → ℚ) × ℕ =>
        rationalDyadicFloor (z.1 j) z.2) := by
    intro j
    have hq : Computable
        (fun z : (Fin d → ℚ) × ℕ => z.1 j) := by
      have hfst : Computable
          (fun z : (Fin d → ℚ) × ℕ => z.1) := Computable.fst
      have h := Computable.fin_app.comp hfst (Computable.const j)
      exact h
    have hsnd : Computable
        (fun z : (Fin d → ℚ) × ℕ => z.2) := Computable.snd
    exact computable_rational_dyadic_floor_of_computable
      (fun z : (Fin d → ℚ) × ℕ => z.1 j) (fun z : (Fin d → ℚ) × ℕ => z.2)
      hq hsnd
  have h := computable_fin_coordinates
    (fun z : (Fin d → ℚ) × ℕ => rationalDyadicGrid z.1 z.2)
    (by
      intro j
      simpa only [rationalDyadicGrid] using hcoord j)
  exact h

/-- At the shifted dyadic grid, the rational vector lies strictly inside
the original Euclidean open ball. See Lutz–Lutz (2018), Theorem 3,
the fine-grid approximation estimate. -/
theorem rationalDyadicGrid_mem_ball {d : ℕ}
    (q : Fin d → ℚ) (r : ℕ) :
    rationalEuclideanPoint (rationalDyadicGrid q (r + dyadicGridShift d)) ∈
      Metric.ball (rationalEuclideanPoint q) (dyadicRadius r) := by
  have hshift : Real.sqrt d < (2 : ℝ) ^ dyadicGridShift d :=
    sqrt_card_lt_pow_dyadicGridShift d
  have hradius :
      dyadicRadius (r + dyadicGridShift d) =
        dyadicRadius r / (2 : ℝ) ^ dyadicGridShift d := by
    simp only [dyadicRadius, pow_add, inv_pow, div_eq_mul_inv]
  have hden :
      (2 : ℝ) ^ dyadicGridShift d ≠ 0 := by positivity
  have hgap :
      Real.sqrt d * dyadicRadius (r + dyadicGridShift d) <
        dyadicRadius r := by
    rw [hradius]
    calc
      Real.sqrt d * (dyadicRadius r / (2 : ℝ) ^ dyadicGridShift d) <
          (2 : ℝ) ^ dyadicGridShift d *
            (dyadicRadius r / (2 : ℝ) ^ dyadicGridShift d) :=
        mul_lt_mul_of_pos_right hshift
        (div_pos (dyadicRadius_pos r)
          (pow_pos (by norm_num : (0 : ℝ) < 2) _))
      _ = dyadicRadius r := by
        field_simp [hden]
  exact (rationalDyadicGrid_dist_le q (r + dyadicGridShift d)).trans_lt hgap

/-- A rational finite vector is encoded with its explicitly selected
primitive-recursive rational-vector index.
See Lutz–Lutz (2018), Section 4. -/
def rationalEuclideanVectorCode (d : ℕ) (q : Fin d → ℚ) : BitString :=
  natBits (@Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q)

/-- The rational finite vector decoded from a bit string, with the zero
vector returned for malformed strings. See Lutz–Lutz (2018), Section 4. -/
def rationalEuclideanVectorDecode (d : ℕ) (s : BitString) : Fin d → ℚ :=
  (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) (decodeBits s)).getD
    (fun _ => 0)

/-- Encoded rational vectors decode to the vectors they represent.
See Lutz–Lutz (2018), Section 4. -/
@[simp] theorem rationalEuclideanVectorDecode_code
    (d : ℕ) (q : Fin d → ℚ) :
    rationalEuclideanVectorDecode d (rationalEuclideanVectorCode d q) = q := by
  have hbits (t : ℕ) : decodeBits (natBits t) = t := decodeBits_natBits t
  simp only [rationalEuclideanVectorDecode, rationalEuclideanVectorCode,
    hbits, Encodable.encodek, Option.getD_some]

/-- Rational finite-vector encoding is computable in the vector.
See Lutz–Lutz (2018), Section 4. -/
theorem rationalEuclideanVectorCode_computable (d : ℕ) :
    Computable (rationalEuclideanVectorCode d) := by
  have henc : Computable (fun q : Fin d → ℚ =>
      @Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q) :=
    Computable.encode
  exact natBits_computable.comp henc

/-- Rational finite-vector decoding is computable in the code.
See Lutz–Lutz (2018), Section 4. -/
theorem rationalEuclideanVectorDecode_computable (d : ℕ) :
    Computable (rationalEuclideanVectorDecode d) := by
  have hdec : Computable (fun k : ℕ =>
      @Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) k) :=
    Computable.decode
  exact Computable.option_getD
    (hdec.comp decodeBits_computable)
    (Computable.const (fun _ => (0 : ℚ)))

/-- From the code of a rational vector and a precision, compute the
shifted dyadic-grid code. See Lutz–Lutz (2018), Section 4. -/
noncomputable def rationalEuclideanGridCode (d : ℕ) (s : BitString) (r : ℕ) : BitString :=
  rationalEuclideanVectorCode d
    (rationalDyadicGrid (rationalEuclideanVectorDecode d s)
      (r + dyadicGridShift d))

/-- The shifted grid code has the specified rational-vector value.
See Lutz–Lutz (2018), Section 4. -/
@[simp] theorem rationalEuclideanGridCode_vector
    (d : ℕ) (q : Fin d → ℚ) (r : ℕ) :
    rationalEuclideanGridCode d (rationalEuclideanVectorCode d q) r =
      rationalEuclideanVectorCode d
        (rationalDyadicGrid q (r + dyadicGridShift d)) := by
  simp only [rationalEuclideanGridCode, rationalEuclideanVectorDecode_code]

/-- The shifted dyadic-grid code is computable uniformly in the rational
vector code and precision. See Lutz–Lutz (2018), Section 4. -/
private theorem computable_rational_grid_encoding_of_computable
    {α : Type*} [Primcodable α] (d : ℕ)
    (f : α → Fin d → ℚ) (g : α → ℕ)
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a =>
      rationalEuclideanVectorCode d (rationalDyadicGrid (f a) (g a))) := by
  have hpair : Computable (fun a => (f a, g a)) :=
    hf.pair hg
  have h := (rationalEuclideanVectorCode_computable d).comp
    ((rationalDyadicGrid_computable d).comp hpair)
  exact h

/-- The shifted dyadic-grid code is computable uniformly in the rational
vector code and precision. See Lutz–Lutz (2018), Section 4. -/
theorem rationalEuclideanGridCode_computable (d : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalEuclideanGridCode d z.1 z.2) := by
  have hscale : Computable (fun z : BitString × ℕ =>
      z.2 + dyadicGridShift d) :=
    Computable₂.comp Primrec.nat_add.to_comp
      Computable.snd (Computable.const (dyadicGridShift d))
  have hdecode : Computable (fun z : BitString × ℕ =>
      rationalEuclideanVectorDecode d z.1) :=
    (rationalEuclideanVectorDecode_computable d).comp Computable.fst
  have h := computable_rational_grid_encoding_of_computable d
    (fun z : BitString × ℕ => rationalEuclideanVectorDecode d z.1)
    (fun z : BitString × ℕ => z.2 + dyadicGridShift d)
    hdecode hscale
  exact h

/-- The shifted dyadic-grid encoder is computable relative to any
fixed oracle, with no oracle calls required by the encoder.
See Lutz–Lutz (2018), Section 4. -/
theorem rationalEuclideanGridCode_computableIn (A : Set ℕ) (d : ℕ) :
    ComputableIn {charOracle A} (fun z : BitString × ℕ =>
      rationalEuclideanGridCode d z.1 z.2) :=
  (rationalEuclideanGridCode_computable d).computableIn

/-- Joining two encoded rational vectors is a total computable operation
on bit strings. See Lutz–Lutz (2018), Theorem 3. -/
def rationalEuclideanJoinCode (m n : ℕ) (s : BitString) : BitString :=
  rationalEuclideanVectorCode (m + n)
    (Fin.append
      (rationalEuclideanVectorDecode m (decodeFirst s))
      (rationalEuclideanVectorDecode n (decodeSecond s)))

/-- Splitting an encoded rational vector into its two coordinate blocks
is a total operation on bit strings. See Lutz–Lutz (2018), Theorem 3. -/
def rationalEuclideanSplitCode (m n : ℕ) (s : BitString) : BitString :=
  pairCode
    (rationalEuclideanVectorCode m
      (fun i : Fin m =>
        rationalEuclideanVectorDecode (m + n) s (Fin.castAdd n i)))
    (rationalEuclideanVectorCode n
      (fun j : Fin n =>
        rationalEuclideanVectorDecode (m + n) s (Fin.natAdd m j)))

/-- The join decoder is computable coordinatewise for the finite
rational-vector encodings. See Lutz–Lutz (2018), Theorem 3. -/
theorem rationalEuclideanJoinCode_computable (m n : ℕ) :
    Computable (rationalEuclideanJoinCode m n) := by
  have hcoord : ∀ j : Fin (m + n), Computable (fun s : BitString =>
      Fin.append
        (rationalEuclideanVectorDecode m (decodeFirst s))
        (rationalEuclideanVectorDecode n (decodeSecond s)) j) := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [Fin.append_left]
      exact (Computable.fin_app.comp
        ((rationalEuclideanVectorDecode_computable m).comp
          decodeFirst_computable)
        (Computable.const i)).of_eq (fun _ => rfl)
    · intro i
      simp only [Fin.append_right]
      exact (Computable.fin_app.comp
        ((rationalEuclideanVectorDecode_computable n).comp
          decodeSecond_computable)
        (Computable.const i)).of_eq (fun _ => rfl)
  have hvec : Computable (fun s : BitString =>
      Fin.append
        (rationalEuclideanVectorDecode m (decodeFirst s))
        (rationalEuclideanVectorDecode n (decodeSecond s))) :=
    computable_fin_coordinates
      (fun s : BitString =>
        Fin.append
          (rationalEuclideanVectorDecode m (decodeFirst s))
          (rationalEuclideanVectorDecode n (decodeSecond s)))
      hcoord
  exact ((rationalEuclideanVectorCode_computable (m + n)).comp hvec).of_eq
    (fun _ => rfl)

/-- The split decoder is computable coordinatewise for the finite
rational-vector encodings. See Lutz–Lutz (2018), Theorem 3. -/
theorem rationalEuclideanSplitCode_computable (m n : ℕ) :
    Computable (rationalEuclideanSplitCode m n) := by
  have hblock (k : ℕ) (idx : Fin k → Fin (m + n)) :
      Computable (fun s : BitString =>
        rationalEuclideanVectorCode k
          (fun i : Fin k =>
            rationalEuclideanVectorDecode (m + n) s (idx i))) := by
    have hcoord : ∀ i : Fin k, Computable (fun s : BitString =>
        rationalEuclideanVectorDecode (m + n) s (idx i)) := by
      intro i
      exact (Computable.fin_app.comp
        (rationalEuclideanVectorDecode_computable (m + n))
        (Computable.const (idx i))).of_eq (fun _ => rfl)
    have hvec : Computable (fun s : BitString =>
        fun i : Fin k =>
          rationalEuclideanVectorDecode (m + n) s (idx i)) :=
      computable_fin_coordinates
        (fun s : BitString =>
          fun i : Fin k =>
            rationalEuclideanVectorDecode (m + n) s (idx i))
        hcoord
    exact ((rationalEuclideanVectorCode_computable k).comp hvec).of_eq
      (fun _ => rfl)
  exact (pairCode_computable.comp
    ((hblock m (fun i => Fin.castAdd n i)).pair
      (hblock n (fun j => Fin.natAdd m j)))).of_eq (fun _ => rfl)

/-- Encoding a pair and then joining gives the encoding of the
concatenated rational vector. See Lutz–Lutz (2018), Theorem 3. -/
@[simp] theorem rationalEuclideanJoinCode_pair (m n : ℕ)
    (p : Fin m → ℚ) (q : Fin n → ℚ) :
    rationalEuclideanJoinCode m n
        (pairCode (rationalEuclideanVectorCode m p)
          (rationalEuclideanVectorCode n q)) =
      rationalEuclideanVectorCode (m + n) (Fin.append p q) := by
  simp only [rationalEuclideanJoinCode, decodeFirst_pairCode,
    decodeSecond_pairCode, rationalEuclideanVectorDecode_code]

/-- Encoding a concatenated rational vector and then splitting gives
its two encoded coordinate blocks. See Lutz–Lutz (2018), Theorem 3. -/
@[simp] theorem rationalEuclideanSplitCode_vector (m n : ℕ)
    (p : Fin m → ℚ) (q : Fin n → ℚ) :
    rationalEuclideanSplitCode m n
        (rationalEuclideanVectorCode (m + n) (Fin.append p q)) =
      pairCode (rationalEuclideanVectorCode m p)
        (rationalEuclideanVectorCode n q) := by
  simp only [rationalEuclideanSplitCode,
    rationalEuclideanVectorDecode_code, Fin.append_left, Fin.append_right]

/-- A single oracle-dependent constant compares the prefix complexities
of joined and paired rational-vector codes in both directions, uniformly
in the vectors. See Lutz–Lutz (2018), Theorem 3, joint coding. -/
theorem oracle_rationalEuclidean_join_pair_equiv (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ, ∀ (p : Fin m → ℚ) (q : Fin n → ℚ),
      (oracleComplexity A
          (rationalEuclideanVectorCode (m + n) (Fin.append p q)) ≤
        oracleComplexity A
          (pairCode (rationalEuclideanVectorCode m p)
            (rationalEuclideanVectorCode n q)) + c) ∧
      (oracleComplexity A
          (pairCode (rationalEuclideanVectorCode m p)
            (rationalEuclideanVectorCode n q)) ≤
        oracleComplexity A
          (rationalEuclideanVectorCode (m + n) (Fin.append p q)) + c) := by
  obtain ⟨c₁, hc₁⟩ := oracle_output_map_le A
    (rationalEuclideanJoinCode m n)
    (rationalEuclideanJoinCode_computable m n)
  obtain ⟨c₂, hc₂⟩ := oracle_output_map_le A
    (rationalEuclideanSplitCode m n)
    (rationalEuclideanSplitCode_computable m n)
  refine ⟨max c₁ c₂, ?_⟩
  intro p q
  have hleft :
      oracleComplexity A
          (rationalEuclideanVectorCode (m + n) (Fin.append p q)) ≤
        oracleComplexity A
          (pairCode (rationalEuclideanVectorCode m p)
            (rationalEuclideanVectorCode n q)) + c₁ := by
    simpa only [oracleComplexity, rationalEuclideanJoinCode_pair] using
      hc₁ (pairCode (rationalEuclideanVectorCode m p)
        (rationalEuclideanVectorCode n q)) []
  have hright :
      oracleComplexity A
          (pairCode (rationalEuclideanVectorCode m p)
            (rationalEuclideanVectorCode n q)) ≤
        oracleComplexity A
          (rationalEuclideanVectorCode (m + n) (Fin.append p q)) + c₂ := by
    simpa only [oracleComplexity, rationalEuclideanSplitCode_vector] using
      hc₂ (rationalEuclideanVectorCode (m + n) (Fin.append p q)) []
  exact ⟨hleft.trans (Nat.add_le_add_left (le_max_left c₁ c₂) _),
    hright.trans (Nat.add_le_add_left (le_max_right c₁ c₂) _)⟩

end Kolmogorov.PointToSet
