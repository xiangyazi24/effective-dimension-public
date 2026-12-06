/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Geometry.DyadicNonconcentrationDecision
import EffectiveDimension.OuterMeasure.DyadicCubes
import EffectiveDimension.Projections.DyadicCardinalityCoding
import EffectiveDimension.Oracle.ShortestProgram
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Computability.Primrec.Basic

/-!
# Dyadic addresses with the coarse scale in the condition

Integer division computes the geometric ancestor at ordered scales.
The coarse word is computable from the coarse scale and fine word.
The reverse cardinality estimate retains the information selecting a
fine member of an enumerable family.

Reference: Csörnyei–Stull, Proposition 3.4 and equation (10).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Coordinatewise integer division gives the dyadic ancestor address.
For ordered scales this is the half-open cube ancestor.
Csörnyei–Stull, Proposition 3.4. -/
def dyadicAncestorAddress (m n : ℕ) (Q : DyadicCellCode) :
    DyadicCellCode :=
  fun i => Q i / (2 : ℤ) ^ (n - m)

/-- Equal-scale dyadic ancestry fixes every address.
Csörnyei–Stull, Definition 3.1 and Proposition 3.4. -/
theorem dyadicAncestorAddress_refl (m : ℕ) (Q : DyadicCellCode) :
    dyadicAncestorAddress m m Q = Q := by
  funext i
  simp [dyadicAncestorAddress]

/-- Dyadic integer ancestors compose across ordered scales.
Csörnyei–Stull, Definition 3.1 and Proposition 3.4. -/
theorem dyadicAncestorAddress_comp {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) (Q : DyadicCellCode) :
    dyadicAncestorAddress l m (dyadicAncestorAddress m n Q) =
      dyadicAncestorAddress l n Q := by
  funext i
  change (Q i / (2 : ℤ) ^ (n - m)) / (2 : ℤ) ^ (m - l) =
    Q i / (2 : ℤ) ^ (n - l)
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]
  have hexp : n - m + (m - l) = n - l := by omega
  rw [hexp]

/-- A finite address family with the geometric integer ancestor map.
Csörnyei–Stull, Definition 3.1 and Proposition 3.4. -/
def dyadicAddressFamily (n : ℕ) (P : Finset DyadicCellCode) :
    DyadicFamilyIndex DyadicCellCode n where
  cells := P
  ancestor := dyadicAncestorAddress
  ancestor_refl := dyadicAncestorAddress_refl
  ancestor_comp := by
    intro l m k hlm hmk Q
    exact dyadicAncestorAddress_comp hlm hmk Q

/-- Integer ancestry sends a fine half-open cube address to the
coarse address of the same point. Csörnyei–Stull, Proposition 3.4. -/
theorem dyadicAncestorAddress_cubeAddress {m n : ℕ} (hmn : m ≤ n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dyadicAncestorAddress m n (dyadicCubeAddress n x) =
      dyadicCubeAddress m x := by
  funext i
  change ⌊(2 : ℝ) ^ n * x i⌋ / (2 : ℤ) ^ (n - m) =
    ⌊(2 : ℝ) ^ m * x i⌋
  have hp : (2 : ℝ) ^ n =
      (((2 : ℤ) ^ (n - m) : ℤ) : ℝ) * (2 : ℝ) ^ m := by
    rw [Int.cast_pow, Int.cast_ofNat, ← pow_add,
      Nat.sub_add_cancel hmn]
  rw [hp, mul_assoc]
  exact Int.cast_mul_floor_div_cancel_of_pos
    (pow_pos (by norm_num : (0 : ℤ) < 2) (n - m))
    ((2 : ℝ) ^ m * x i)

private theorem int_dyadic_div_toNat (a : ℤ) (r : ℕ) :
    (a / (2 : ℤ) ^ r).toNat = a.toNat / 2 ^ r := by
  by_cases ha : 0 ≤ a
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    have hp : (2 : ℤ) ^ r = ((2 ^ r : ℕ) : ℤ) := by norm_cast
    have hdiv : (k : ℤ) / (2 : ℤ) ^ r =
        ((k / 2 ^ r : ℕ) : ℤ) := by
      rw [hp]
      exact (Int.natCast_div k (2 ^ r)).symm
    rw [hdiv]
    exact Int.toNat_natCast _
  · have hn : a < 0 := lt_of_not_ge ha
    have hq : a / (2 : ℤ) ^ r < 0 :=
      Int.ediv_neg_of_neg_of_pos hn
        (pow_pos (by norm_num : (0 : ℤ) < 2) r)
    simp only [Int.toNat_of_nonpos hn.le,
      Int.toNat_of_nonpos hq.le, Nat.zero_div]

/-- Decode the coarse scale and a fine cell word, then divide its
coordinate numerals by the scale-gap power of two.
Csörnyei–Stull, Proposition 3.4. -/
def dyadicCoarseWordDecoder (s : BitString) : BitString :=
  let m := decodeBits (decodeFirst s)
  let v := decodeSecond s
  let n := decodeBits (decodeFirst v)
  let q := decodeSecond v
  pairCode (natBits m)
    (pairCode
      (natBits (decodeBits (decodeFirst q) / 2 ^ (n - m)))
      (natBits (decodeBits (decodeSecond q) / 2 ^ (n - m))))

/-- Coarse-word decoding is one computable procedure independent of
both scales and both coordinate numerals.
Csörnyei–Stull, Proposition 3.4. -/
theorem dyadicCoarseWordDecoder_computable :
    Computable dyadicCoarseWordDecoder := by
  have hm := decodeBits_computable.comp decodeFirst_computable
  have hv := decodeSecond_computable
  have hn := decodeBits_computable.comp
    (decodeFirst_computable.comp hv)
  have hq := decodeSecond_computable.comp hv
  have hx := decodeBits_computable.comp
    (decodeFirst_computable.comp hq)
  have hy := decodeBits_computable.comp
    (decodeSecond_computable.comp hq)
  have hgap := Computable₂.comp Primrec.nat_sub.to_comp hn hm
  have hden := Kolmogorov.comp_pow.comp hgap
  have hdx := Computable₂.comp Primrec.nat_div.to_comp hx hden
  have hdy := Computable₂.comp Primrec.nat_div.to_comp hy hden
  have hcoords := pairCode_computable.comp
    ((natBits_computable.comp hdx).pair
      (natBits_computable.comp hdy))
  have h := pairCode_computable.comp
    ((natBits_computable.comp hm).pair hcoords)
  exact h.of_eq fun s => rfl

/-- The scale-conditioned decoder returns the coarse cell word,
including the word interface's truncation of negative coordinates.
Csörnyei–Stull, Proposition 3.4. -/
theorem dyadicCoarseWordDecoder_cell (m n : ℕ) (Q : DyadicCellCode) :
    dyadicCoarseWordDecoder
        (pairCode (natBits m) (dyadicCellWord n Q)) =
      dyadicCellWord m (dyadicAncestorAddress m n Q) := by
  have hdecode (k : ℕ) : decodeBits (natBits k) = k :=
    decodeBits_natBits k
  simp only [dyadicCoarseWordDecoder, dyadicCellWord,
    decodeFirst_pairCode, decodeSecond_pairCode, hdecode,
    dyadicAncestorAddress, int_dyadic_div_toNat]

private theorem computable_condition_bound (A : Set ℕ)
    (f : BitString → BitString) (hf : Computable f) :
    ∃ c : ℕ, ∀ w : BitString,
      oraclePrefixComplexity A (f w) w ≤ (c : ENat) := by
  have htotal : Computable
      (fun sa : BitString × BitString => f sa.2) := by
    have hs : Computable (@Prod.snd BitString BitString) :=
      Computable.snd
    have h := hf.comp hs
    exact h.of_eq fun sa => rfl
  have hF : PartrecIn {charOracle A}
      (fun sa : BitString × BitString => Part.some (f sa.2)) :=
    htotal.partrecIn
  obtain ⟨c₁, hc₁⟩ := oracle_partial_map_le A
    (fun sa : BitString × BitString => Part.some (f sa.2)) hF
  obtain ⟨c₀, hc₀⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨oraclePrefixComplexityNat A [] [] + c₀ + c₁, ?_⟩
  intro w
  have h₀ := hc₀ [] w
  have h₁ := hc₁ [] w (f w) (Part.mem_some _)
  have hnat : oraclePrefixComplexityNat A (f w) w ≤
      oraclePrefixComplexityNat A [] [] + c₀ + c₁ := by
    omega
  have hcast := ENat.natCast_le_natCast.mpr hnat
  simpa only [oraclePrefixComplexity_coe] using hcast

/-- A coarse dyadic word has bounded complexity given its scale and
the fine word, uniformly in both scales and the address.
Csörnyei–Stull, Proposition 3.4, computable ancestor step. -/
theorem dyadicCoarseWord_condition (A : Set ℕ) :
    ∃ c : ℕ, ∀ (m n : ℕ) (Q : DyadicCellCode),
      oraclePrefixComplexity A
        (dyadicCellWord m (dyadicAncestorAddress m n Q))
        (pairCode (natBits m) (dyadicCellWord n Q)) ≤ (c : ENat) := by
  obtain ⟨c, hc⟩ := computable_condition_bound A
    dyadicCoarseWordDecoder dyadicCoarseWordDecoder_computable
  refine ⟨c, fun m n Q => ?_⟩
  simpa only [dyadicCoarseWordDecoder_cell] using
    hc (pairCode (natBits m) (dyadicCellWord n Q))

/-- Concrete finite dyadic families share one scale-conditioned
ancestor program, uniformly in the family and address.
Csörnyei–Stull, Proposition 3.4. -/
theorem dyadicCoarseWord_family_condition (A : Set ℕ) :
    ∃ c : ℕ, ∀ (m n : ℕ) (Q : DyadicCellCode)
      (P : Finset DyadicCellCode),
      oraclePrefixComplexity A
        (dyadicCellWord m ((dyadicAddressFamily n P).ancestor m n Q))
        (pairCode (natBits m) (dyadicCellWord n Q)) ≤ (c : ENat) := by
  obtain ⟨c, hc⟩ := dyadicCoarseWord_condition A
  exact ⟨c, fun m n Q P => hc m n Q⟩

/-- Fine cell words at varying scales have unbounded prefix complexity
under any one condition. Csörnyei–Stull, Proposition 3.4,
the distinction between an ancestor and its descendants. -/
theorem dyadicCellWord_unbounded_condition (A : Set ℕ) (w : BitString) :
    ¬ ∃ c : ℕ, ∀ n : ℕ,
      oraclePrefixComplexity A
        (dyadicCellWord n (0 : DyadicCellCode)) w ≤ (c : ENat) := by
  rintro ⟨c, hc⟩
  obtain ⟨d, hd⟩ :=
    oracle_output_map_le A decodeFirst decodeFirst_computable
  obtain ⟨e, he⟩ :=
    oracle_condition_map_le A decodeSecond decodeSecond_computable
  obtain ⟨r, hr⟩ := oracle_conditional_remove_short_info A
  have hglobal : ∀ n : ℕ,
      oracleNatComplexity A n ≤
        c + d + e + oracleComplexity A w + r := by
    intro n
    have hout : oraclePrefixComplexityNat A (natBits n) w ≤
        oraclePrefixComplexityNat A
          (dyadicCellWord n (0 : DyadicCellCode)) w + d := by
      simpa only [dyadicCellWord, decodeFirst_pairCode] using
        hd (dyadicCellWord n (0 : DyadicCellCode)) w
    have hin : oraclePrefixComplexityNat A (natBits n)
        (pairCode [] w) ≤
        oraclePrefixComplexityNat A (natBits n) w + e := by
      simpa only [decodeSecond_pairCode] using
        he (natBits n) (pairCode [] w)
    have hremove := hr (natBits n) [] w
    change oracleNatComplexity A n ≤
      oraclePrefixComplexityNat A (natBits n) (pairCode [] w) +
        oracleComplexity A w + r at hremove
    have hsmall : oraclePrefixComplexityNat A
        (dyadicCellWord n (0 : DyadicCellCode)) w ≤ c :=
      ENat.natCast_le_natCast.mp
        (by simpa only [oraclePrefixComplexity_coe] using hc n)
    omega
  have hfinite := oracle_kraft_finite_sublevels A
    (c + d + e + oracleComplexity A w + r)
  have hfinAll : (Set.univ : Set ℕ).Finite :=
    hfinite.subset (fun n _ => hglobal n)
  exact Set.infinite_univ hfinAll

/-- The coarse scale and coarse address do not uniformly determine
the fine word. Csörnyei–Stull, Proposition 3.4. -/
theorem dyadicFineWord_condition_not_bounded (A : Set ℕ) :
    ¬ ∃ c : ℕ, ∀ (m n : ℕ) (Q : DyadicCellCode),
      oraclePrefixComplexity A (dyadicCellWord n Q)
        (pairCode (natBits m)
          (dyadicCellWord m (dyadicAncestorAddress m n Q))) ≤
            (c : ENat) := by
  rintro ⟨c, hc⟩
  apply dyadicCellWord_unbounded_condition A
    (pairCode (natBits 0) (dyadicCellWord 0 (0 : DyadicCellCode)))
  refine ⟨c, fun n => ?_⟩
  have hz : dyadicAncestorAddress 0 n (0 : DyadicCellCode) = 0 := by
    funext i
    simp [dyadicAncestorAddress]
  simpa only [hz] using hc 0 n (0 : DyadicCellCode)

open Classical in
/-- An enumerable descendant subfamily admits descriptions with its
cardinality cost, given the coarse scale and coarse word.
The enumeration relation is chosen before all scales and cells.
Csörnyei–Stull, Proposition 3.4 and equation (10). -/
theorem dyadicFineWord_condition_cardinality (A : Set ℕ)
    (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (m n : ℕ) (T Q : DyadicCellCode) (P : Finset DyadicCellCode),
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n
          (pairCode (natBits m) (dyadicCellWord m T))
          (P.filter (fun U => dyadicAncestorAddress m n U = T)) →
        Q ∈ P → dyadicAncestorAddress m n Q = T →
        (oraclePrefixComplexityNat A (dyadicCellWord n Q)
          (pairCode (natBits m) (dyadicCellWord m T)) : ℝ) ≤
            Real.logb 2
              ((P.filter (fun U => dyadicAncestorAddress m n U = T)).card : ℝ) +
              4 * Real.logb 2 ((n : ℝ) + 2) + c := by
  obtain ⟨c, hc0, hc⟩ := dyadicCell_conditional_cardinality A R hR
  refine ⟨c, hc0, ?_⟩
  intro m n T Q P hP hE hQ hQT
  apply hc n (pairCode (natBits m) (dyadicCellWord m T))
    (P.filter (fun U => dyadicAncestorAddress m n U = T)) Q
  · intro U hU
    exact hP U (Finset.mem_filter.mp hU).1
  · exact hE
  · exact Finset.mem_filter.mpr ⟨hQ, hQT⟩

end Kolmogorov.PointToSet
