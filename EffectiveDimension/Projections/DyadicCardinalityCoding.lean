/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Distance.FrostmanDyadic
import EffectiveDimension.Oracle.RankCoding
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Euclidean.PointChainRule
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

/-!
# Cardinality descriptions of enumerable dyadic families

The chart is the half-open unit square. A cell description contains its scale
and its two nonnegative integer coordinates. The enumerable relation is fixed
before the scale, advice, family, and cell; its program description contributes
to the simulation constant, never to an additional complexity condition.

Reference: Csörnyei–Stull, equations (10)–(11).
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Integer addresses of planar dyadic cells.
Csörnyei–Stull, equations (10)–(11). -/
abbrev DyadicCellCode := Fin 2 → ℤ

/-- The first occurrence in an enumeration list.
Csörnyei–Stull, equations (10)–(11). -/
def dyadicCellRank (P : List DyadicCellCode) (Q : DyadicCellCode) : ℕ :=
  P.idxOf Q

/-- First-occurrence ranks are computable.
Csörnyei–Stull, equations (10)–(11). -/
theorem dyadicCellRank_computable :
    Computable (fun p : List DyadicCellCode × DyadicCellCode =>
      dyadicCellRank p.1 p.2) := by
  have h : Primrec (fun p : List DyadicCellCode × DyadicCellCode =>
      p.1.idxOf p.2) := Primrec.list_idxOf.comp Primrec.snd Primrec.fst
  exact h.to_comp

/-- A listed cell has rank below the enumeration length.
Csörnyei–Stull, equations (10)–(11). -/
theorem dyadicCellRank_lt_length (P : List DyadicCellCode)
    (Q : DyadicCellCode) (hQ : Q ∈ P) :
    dyadicCellRank P Q < P.length :=
  List.idxOf_lt_length_of_mem hQ

/-- Removing repetitions cannot increase cardinality.
Csörnyei–Stull, equations (10)–(11). -/
theorem card_toFinset_le_length (P : List DyadicCellCode) :
    P.toFinset.card ≤ P.length := List.toFinset_card_le P

/-- Cells of the half-open unit square have coordinates in the indicated ranges.
Csörnyei–Stull, equations (10)–(11). -/
def IsNormalizedDyadicFamily (n : ℕ) (P : Finset DyadicCellCode) : Prop :=
  ∀ Q ∈ P, ∀ i, 0 ≤ Q i ∧ Q i < (2 : ℤ) ^ n

/-- A scale followed by the two coordinate numerals describes a normalized cell.
Csörnyei–Stull, equations (10)–(11). -/
def dyadicCellWord (n : ℕ) (Q : DyadicCellCode) : BitString :=
  pairCode (natBits n)
    (pairCode (natBits (Q 0).toNat) (natBits (Q 1).toNat))

/-- The scale and nonnegative coordinates can be recovered from the cell word.
Csörnyei–Stull, equations (10)–(11). -/
theorem dyadicCellWord_eq_iff (n m : ℕ) (Q T : DyadicCellCode)
    (hQ : ∀ i, 0 ≤ Q i) (hT : ∀ i, 0 ≤ T i) :
    dyadicCellWord n Q = dyadicCellWord m T ↔ n = m ∧ Q = T := by
  constructor
  · intro h
    have hdecode (k : ℕ) : decodeBits (natBits k) = k := decodeBits_natBits k
    have hn := congrArg (fun s => decodeBits (decodeFirst s)) h
    have hzero := congrArg (fun s => decodeBits (decodeFirst (decodeSecond s))) h
    have hone := congrArg (fun s => decodeBits (decodeSecond (decodeSecond s))) h
    simp only [dyadicCellWord, decodeFirst_pairCode, decodeSecond_pairCode,
      hdecode] at hn hzero hone
    refine ⟨hn, ?_⟩
    funext i
    have hi : (Q i).toNat = (T i).toNat := by fin_cases i <;> assumption
    have hcast := congrArg (fun k : ℕ => (k : ℤ)) hi
    simpa only [Int.toNat_of_nonneg (hQ i), Int.toNat_of_nonneg (hT i)] using hcast
  · rintro ⟨rfl, rfl⟩
    rfl

/-- One partial recursive procedure semidecides the entire parameter/output
relation relative to the fixed oracle. The domain constructor below supplies
this premise. Csörnyei–Stull, equations (10)–(11). -/
def IsUniformlyEnumerableFamily (A : Set ℕ)
    (R : BitString → BitString → Prop) : Prop :=
  UniformlyREIn A R

/-- A single partial recursive semidecision procedure gives a uniform family
relation. Csörnyei–Stull, equations (10)–(11). -/
theorem isUniformlyEnumerableFamily_of_domain (A : Set ℕ)
    (R : BitString → BitString → Prop) (f : BitString × BitString →. ℕ)
    (hf : PartrecIn {charOracle A} f)
    (hdom : ∀ a s, R a s ↔ (f (a, s)).Dom) :
    IsUniformlyEnumerableFamily A R :=
  uniformlyREIn_of_domain A R f hf hdom

/-- The scale/advice section lists exactly the specified cell family, allowing
repeated emissions. The family is a correctness specification, not advice.
Csörnyei–Stull, equations (10)–(11). -/
def EnumeratesDyadicFamily (R : BitString → BitString → Prop)
    (n : ℕ) (w : BitString) (P : Finset DyadicCellCode) : Prop :=
  ∀ s, R (pairCode w (natBits n)) s ↔ s ∈ P.image (dyadicCellWord n)

/-- Normalized cell descriptions, including the scale, have linear length.
Csörnyei–Stull, equations (10)–(11). -/
theorem dyadicCellWord_length (n : ℕ) (Q : DyadicCellCode)
    (hQ : ∀ i, 0 ≤ Q i ∧ Q i < (2 : ℤ) ^ n) :
    (dyadicCellWord n Q).length ≤ 5 * n + 2 := by
  have hbits (i : Fin 2) : (natBits (Q i).toNat).length ≤ n := by
    change (Nat.bits (Q i).toNat).length ≤ n
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    have hi := (hQ i).2
    rw [← Int.toNat_of_nonneg (hQ i).1] at hi
    exact_mod_cast hi
  have hn : (natBits n).length ≤ n := length_natBits_le n
  simp only [dyadicCellWord, length_pairCode]
  have hzero := hbits 0
  have hone := hbits 1
  omega

/-- The normalized chart contains at most 2^(2*n) scale-n cells.
Csörnyei–Stull, equations (10)–(11). -/
theorem normalizedDyadicFamily_card_le (n : ℕ) (P : Finset DyadicCellCode)
    (hP : IsNormalizedDyadicFamily n P) : P.card ≤ 2 ^ (2 * n) := by
  classical
  let f : DyadicCellCode → ℕ × ℕ := fun Q => ((Q 0).toNat, (Q 1).toNat)
  have hcoord (Q : DyadicCellCode) (hQ : Q ∈ P) (i : Fin 2) :
      (Q i).toNat < 2 ^ n := by
    have hi := (hP Q hQ i).2
    rw [← Int.toNat_of_nonneg (hP Q hQ i).1] at hi
    exact_mod_cast hi
  have hbound : P.card ≤
      ((Finset.range (2 ^ n)).product (Finset.range (2 ^ n))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro Q hQ
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (hcoord Q hQ 0),
          Finset.mem_range.mpr (hcoord Q hQ 1)⟩
    · intro Q hQ T hT hQT
      have hzero : (Q 0).toNat = (T 0).toNat := congrArg Prod.fst hQT
      have hone : (Q 1).toNat = (T 1).toNat := congrArg Prod.snd hQT
      have hnat (i : Fin 2) : (Q i).toNat = (T i).toNat := by
        fin_cases i <;> assumption
      funext i
      have hcast := congrArg (fun m : ℕ => (m : ℤ)) (hnat i)
      simpa only [Int.toNat_of_nonneg (hP Q hQ i).1,
        Int.toNat_of_nonneg (hP T hT i).1] using hcast
  calc
    P.card ≤ 2 ^ n * 2 ^ n := by
      simpa using hbound
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

private theorem rank_le_card (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : UniformlyREIn A R) (a x : BitString) (S : Finset BitString)
    (hx : R a x) (hS : ∀ v, R a v → v ∈ S) :
    enumRank A R hR a x ≤ S.card := by
  let t := enumFirstStage A R hR a x
  let L := enumerationPrefix (enumSection A R hR a) (t + 1)
  have ht : enumSection A R hR a t = some x := enumFirstStage_spec A R hR a x hx
  have hnd : L.Nodup := enumerationPrefix_nodup (enumSection A R hR a)
    (enumSection_injective A R hR a) (t + 1)
  have hsub : L.toFinset ⊆ S := by
    intro v hv
    have hvL : v ∈ L := List.mem_toFinset.mp hv
    obtain ⟨s, _, hs⟩ :=
      (enumerationPrefix_mem (enumSection A R hR a) (t + 1) v).mp hvL
    exact hS v ((enumSection_range A R hR a v).mpr ⟨s, hs⟩)
  have hrank : enumRank A R hR a x = L.length := by
    rw [enumRank_eq_of_stage A R hR a t x ht]
    simp [L, enumerationPrefix, ht]
  calc
    enumRank A R hR a x = L.length := hrank
    _ = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ S.card := Finset.card_le_card hsub

private theorem rank_complexity (A : Set ℕ) :
    ∃ c : ℝ, ∀ n N i : ℕ, 0 < i → i ≤ N → N ≤ 2 ^ (2 * n) →
      (oracleNatComplexity A i : ℝ) ≤
        Real.logb 2 (N : ℝ) + 2 * Real.logb 2 ((n : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_length_add_log A
  refine ⟨c + 4, ?_⟩
  intro n N i hi hiN hN
  have hNpos : 0 < N := lt_of_lt_of_le hi hiN
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNOne : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hNpos)
  have hiNr : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
  have hlogN : Real.logb 2 ((i : ℝ) + 1) ≤ 1 + Real.logb 2 (N : ℝ) := by
    calc
      Real.logb 2 ((i : ℝ) + 1) ≤ Real.logb 2 (2 * (N : ℝ)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        linarith only [hiNr, hNOne]
      _ = 1 + Real.logb 2 (N : ℝ) := by
        rw [Real.logb_mul (by norm_num) (ne_of_gt hNr),
          Real.logb_self_eq_one (by norm_num)]
  have hbits := length_bits_le_logb_add_one i
  have hlen : (Nat.bits i).length ≤ 2 * n + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size (hiN.trans hN)).trans_eq Nat.size_pow
  have hlenr : ((Nat.bits i).length : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hlen
  have hloglen : Real.logb 2 (((Nat.bits i).length : ℝ) + 1) ≤
      1 + Real.logb 2 ((n : ℝ) + 2) := by
    calc
      Real.logb 2 (((Nat.bits i).length : ℝ) + 1) ≤
          Real.logb 2 (2 * ((n : ℝ) + 2)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        linarith only [hlenr]
      _ = 1 + Real.logb 2 ((n : ℝ) + 2) := by
        rw [Real.logb_mul (by norm_num) (by positivity),
          Real.logb_self_eq_one (by norm_num)]
  have hLit := hc (natBits i)
  change (oracleNatComplexity A i : ℝ) ≤ ((Nat.bits i).length : ℝ) +
    2 * Real.logb 2 (((Nat.bits i).length : ℝ) + 1) + c at hLit
  linarith only [hLit, hbits, hlogN, hloglen]

/-- Conditional cardinality coding with a constant fixed before every scale,
advice string, family, and cell. The procedure's description is in this
constant. Csörnyei–Stull, equations (10)–(11). -/
theorem dyadicCell_conditional_cardinality (A : Set ℕ)
    (R : BitString → BitString → Prop) (hR : IsUniformlyEnumerableFamily A R) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n w P Q,
      IsNormalizedDyadicFamily n P → EnumeratesDyadicFamily R n w P → Q ∈ P →
      (oraclePrefixComplexityNat A (dyadicCellWord n Q) w : ℝ) ≤
        Real.logb 2 (P.card : ℝ) + 4 * Real.logb 2 ((n : ℝ) + 2) + c := by
  obtain ⟨a, ha⟩ := oraclePrefixComplexityNat_le_enumRank A R hR
  obtain ⟨b, hb⟩ := oracle_conditional_remove_short_info A
  obtain ⟨d, hd⟩ := oracleNatComplexity_log_bound A
  obtain ⟨e, he⟩ := rank_complexity A
  refine ⟨max ((a : ℝ) + b + d + e) 0, le_max_right _ _, ?_⟩
  intro n w P Q hP hE hQ
  have hx : R (pairCode w (natBits n)) (dyadicCellWord n Q) :=
    (hE _).mpr (Finset.mem_image.mpr ⟨Q, hQ, rfl⟩)
  have hrank : enumRank A R hR (pairCode w (natBits n)) (dyadicCellWord n Q) ≤
      P.card :=
    (rank_le_card A R hR _ _ (P.image (dyadicCellWord n)) hx
      (fun v hv => (hE v).mp hv)).trans Finset.card_image_le
  have hcode := he n P.card _
    (enumRank_pos A R hR _ _ hx) hrank (normalizedDyadicFamily_card_le n P hP)
  have henum : (oraclePrefixComplexityNat A (dyadicCellWord n Q)
      (pairCode w (natBits n)) : ℝ) ≤
      (oracleNatComplexity A
        (enumRank A R hR (pairCode w (natBits n)) (dyadicCellWord n Q)) : ℝ) + a := by
    exact_mod_cast ha _ _ hx
  have hremove : (oraclePrefixComplexityNat A (dyadicCellWord n Q) w : ℝ) ≤
      (oraclePrefixComplexityNat A (dyadicCellWord n Q) (pairCode w (natBits n)) : ℝ) +
        (oracleNatComplexity A n : ℝ) + b := by
    have h := hb (dyadicCellWord n Q) w (natBits n)
    change _ ≤ _ + oracleNatComplexity A n + b at h
    exact_mod_cast h
  have hnat := hd n
  have hlog : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hmax := le_max_left ((a : ℝ) + b + d + e) 0
  linarith only [hcode, henum, hremove, hnat, hlog, hmax]

private theorem remove_advice (A : Set ℕ) :
    ∃ c : ℕ, ∀ x w : BitString, oracleComplexity A x ≤
      oraclePrefixComplexityNat A x w + oracleComplexity A w + c := by
  obtain ⟨a, ha⟩ := oracle_conditional_remove_short_info A
  obtain ⟨b, hb⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨a + b, fun x w => ?_⟩
  have h₁ : oracleComplexity A x ≤
      oraclePrefixComplexityNat A x (pairCode [] w) + oracleComplexity A w + a := by
    simpa only [oracleComplexity] using ha x [] w
  have h₂ : oraclePrefixComplexityNat A x (pairCode [] w) ≤
      oraclePrefixComplexityNat A x w + b := by
    simpa only [decodeSecond_pairCode] using hb x (pairCode [] w)
  omega

private theorem linear_length_log (n m : ℕ) (hm : m ≤ 5 * n + 2) :
    Real.logb 2 ((m : ℝ) + 1) ≤
      Real.logb 2 5 + Real.logb 2 ((n : ℝ) + 2) := by
  have hmr : (m : ℝ) ≤ 5 * (n : ℝ) + 2 := by exact_mod_cast hm
  calc
    Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 (5 * ((n : ℝ) + 2)) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      linarith only [hmr]
    _ = Real.logb 2 5 + Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_mul (by norm_num) (by positivity)

/-- Removing arbitrary finite advice includes its self-delimiting framing.
Short advice is framed; long advice pays for a literal cell description.
Csörnyei–Stull, equations (10)–(11). -/
theorem dyadicCell_plain_cardinality (A : Set ℕ)
    (R : BitString → BitString → Prop) (hR : IsUniformlyEnumerableFamily A R) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n w P Q,
      IsNormalizedDyadicFamily n P → EnumeratesDyadicFamily R n w P → Q ∈ P →
      (oracleComplexity A (dyadicCellWord n Q) : ℝ) ≤
        Real.logb 2 (P.card : ℝ) + w.length +
          6 * Real.logb 2 ((n : ℝ) + 2) + c := by
  obtain ⟨c, hc0, hc⟩ := dyadicCell_conditional_cardinality A R hR
  obtain ⟨a, ha⟩ := remove_advice A
  obtain ⟨d, hd⟩ := oracleComplexity_le_length_add_log A
  have hfive : 0 ≤ Real.logb 2 5 := Real.logb_nonneg (by norm_num) (by norm_num)
  refine ⟨c + max d 0 + (a : ℝ) + 2 * Real.logb 2 5, by positivity, ?_⟩
  intro n w P Q hP hE hQ
  have hmax : d ≤ max d 0 := le_max_left _ _
  by_cases hw : w.length ≤ 5 * n + 2
  · have hcond := hc n w P Q hP hE hQ
    have hadvice : (oracleComplexity A (dyadicCellWord n Q) : ℝ) ≤
        (oraclePrefixComplexityNat A (dyadicCellWord n Q) w : ℝ) +
          (oracleComplexity A w : ℝ) + a := by exact_mod_cast ha (dyadicCellWord n Q) w
    have hlit := hd w
    have hlog := linear_length_log n w.length hw
    linarith only [hcond, hadvice, hlit, hlog, hmax]
  · have hlen := dyadicCellWord_length n Q (hP Q hQ)
    have hlenr : ((dyadicCellWord n Q).length : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast (show (dyadicCellWord n Q).length ≤ w.length by omega)
    have hlit := hd (dyadicCellWord n Q)
    have hlog := linear_length_log n (dyadicCellWord n Q).length hlen
    have hcard : (1 : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨Q, hQ⟩))
    have hlogcard : 0 ≤ Real.logb 2 (P.card : ℝ) :=
      Real.logb_nonneg (by norm_num) hcard
    have hscale : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by
        linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
    linarith only [hlenr, hlit, hlog, hmax, hc0, hlogcard, hscale,
      (Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ))]

/-- On the normalized chart, finite-advice prefix complexity of the scale and
address of the half-open dyadic cell containing a point. Csörnyei–Stull, equations (10)–(11). -/
noncomputable def dyadicPrecisionComplexityNat (A : Set ℕ)
    (n : ℕ) (z : PlanePoint) (w : BitString) : ℕ :=
  oraclePrefixComplexityNat A (dyadicCellWord n (FrostmanDyadic.coord n z)) w

/-- Both cardinality inequalities for points use one nonnegative constant
chosen before scale, advice, family, and point. The empty advice gives the
plain form. Csörnyei–Stull, equations (10)–(11). -/
theorem dyadicPrecisionComplexity_cardinality (A : Set ℕ)
    (R : BitString → BitString → Prop) (hR : IsUniformlyEnumerableFamily A R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n w P z,
      IsNormalizedDyadicFamily n P → EnumeratesDyadicFamily R n w P →
      FrostmanDyadic.coord n z ∈ P →
      (dyadicPrecisionComplexityNat A n z w : ℝ) ≤
        Real.logb 2 (P.card : ℝ) + C * Real.logb 2 ((n : ℝ) + 2) ∧
      (dyadicPrecisionComplexityNat A n z [] : ℝ) ≤
        Real.logb 2 (P.card : ℝ) + w.length + C * Real.logb 2 ((n : ℝ) + 2) := by
  obtain ⟨a, ha0, ha⟩ := dyadicCell_conditional_cardinality A R hR
  obtain ⟨b, hb0, hb⟩ := dyadicCell_plain_cardinality A R hR
  refine ⟨6 + a + b, by positivity, ?_⟩
  intro n w P z hP hE hz
  have hL : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((n : ℝ) + 2) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  have hLa := mul_nonneg ha0 (sub_nonneg.mpr hL)
  have hLb := mul_nonneg hb0 (sub_nonneg.mpr hL)
  have hcond := ha n w P (FrostmanDyadic.coord n z) hP hE hz
  have hplain := hb n w P (FrostmanDyadic.coord n z) hP hE hz
  constructor
  · change (oraclePrefixComplexityNat A _ w : ℝ) ≤ _
    nlinarith only [hcond, hL, hLa, hLb, ha0, hb0]
  · change (oracleComplexity A _ : ℝ) ≤ _
    nlinarith only [hplain, hL, hLa, hLb, ha0, hb0]

end Kolmogorov.PointToSet
