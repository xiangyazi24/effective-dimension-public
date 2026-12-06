/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.CantorSlice
import EffectiveDimension.Hamel.OracleWitnesses
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Spectrum.BinaryCoding
import EffectiveDimension.Spectrum.SlopeRecovery
import EffectiveDimension.SelfSimilar.VariableRatioPointDimension
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative dimension upper bounds for retained-digit Cantor sets

Finite lower mechanical masks have rational representatives of logarithmic
description length. Coding the retained digits with these representatives
bounds both effective point dimensions by the retained-digit density.

Reference: Lutz–Qi–Yu, The Point-to-Set Principle and the Dimensions of
Hamel Bases, Theorem 1.
-/

noncomputable section

namespace Kolmogorov.PointToSet

open Classical Filter
open scoped Topology ENNReal Computability

private theorem hamelCantorFloor_lowerRepresentative
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ∃ a b : ℕ, a ≤ b ∧ 0 < b ∧ b ≤ n + 1 ∧
      (a : ℝ) / (b : ℝ) ≤ s ∧
      ∀ i : ℕ, i ≤ n →
        (⌊s * (i : ℝ)⌋₊ : ℝ) ≤
          (a : ℝ) / (b : ℝ) * (i : ℝ) := by
  induction n with
  | zero =>
      refine ⟨0, 1, by omega, by omega, by omega, ?_, ?_⟩
      · simpa using hs0
      · intro i hi
        have hi0 : i = 0 := by omega
        subst i
        simp
  | succ n ih =>
      obtain ⟨a, b, hab, hb, hbn, hbs, hbound⟩ := ih
      let c : ℕ := ⌊s * ((n + 1 : ℕ) : ℝ)⌋₊
      have hnr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hc : c ≤ n + 1 := by
        apply Nat.floor_le_of_le
        calc
          s * ((n + 1 : ℕ) : ℝ) ≤
              1 * ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg _)
          _ = ((n + 1 : ℕ) : ℝ) := one_mul _
      have hcs : (c : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ s := by
        apply (div_le_iff₀ hnr).mpr
        exact Nat.floor_le (mul_nonneg hs0 (Nat.cast_nonneg _))
      by_cases hcmp :
          (a : ℝ) / (b : ℝ) ≤
            (c : ℝ) / ((n + 1 : ℕ) : ℝ)
      · refine ⟨c, n + 1, hc, by omega, by omega, hcs, ?_⟩
        intro i hi
        by_cases hin : i ≤ n
        · exact (hbound i hin).trans
            (mul_le_mul_of_nonneg_right hcmp (Nat.cast_nonneg i))
        · have hie : i = n + 1 := by omega
          subst i
          change (c : ℝ) ≤
            (c : ℝ) / ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)
          simpa only [div_mul_cancel₀ _ hnr.ne'] using
            (le_rfl : (c : ℝ) ≤ (c : ℝ))
      · refine ⟨a, b, hab, hb, by omega, hbs, ?_⟩
        intro i hi
        by_cases hin : i ≤ n
        · exact hbound i hin
        · have hie : i = n + 1 := by omega
          subst i
          exact ((div_lt_iff₀ hnr).mp (lt_of_not_ge hcmp)).le

/-- Every finite floor sequence has a rational representative with numerator
and denominator at most the level plus one; Lutz–Qi–Yu, Theorem 1,
retained-digit coding. -/
theorem hamelCantorFloor_finite_rational
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ∃ a b : ℕ, a ≤ b ∧ 0 < b ∧ b ≤ n + 1 ∧
      ∀ i : ℕ, i ≤ n →
        ⌊((a : ℝ) / (b : ℝ)) * (i : ℝ)⌋ =
          ⌊s * (i : ℝ)⌋ := by
  obtain ⟨a, b, hab, hb, hbn, hbs, hbound⟩ :=
    hamelCantorFloor_lowerRepresentative hs0 hs1 n
  refine ⟨a, b, hab, hb, hbn, ?_⟩
  intro i hi
  apply Int.floor_eq_iff.mpr
  constructor
  · rw [← natCast_floor_eq_intCast_floor
      (mul_nonneg hs0 (Nat.cast_nonneg i))]
    exact hbound i hi
  · exact (mul_le_mul_of_nonneg_right hbs
      (Nat.cast_nonneg i)).trans_lt
      (Int.lt_floor_add_one (s * (i : ℝ)))

private theorem hamelCantorFloor_nat_ratio
    (a b i : ℕ) (hb : 0 < b) :
    ⌊((a : ℝ) / (b : ℝ)) * (i : ℝ)⌋₊ = a * i / b := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h := Nat.mul_cast_floor_div_cancel hb.ne'
    (((a * i : ℕ) : ℝ) / (b : ℝ))
  rw [div_mul_cancel₀ _ hbR, Nat.floor_natCast] at h
  have he :
      ((a : ℝ) / (b : ℝ)) * (i : ℝ) =
        ((a * i : ℕ) : ℝ) / (b : ℝ) := by
    push_cast
    ring
  rw [he]
  exact h.symm

/-- The retained-digit mask below a finite level is exactly a decidable
rational-slope mask with bounded parameters; Lutz–Qi–Yu, Theorem 1,
retained-digit coding. -/
theorem hamelCantorMask_finite_rational
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ∃ a b : ℕ, a ≤ b ∧ 0 < b ∧ b ≤ n + 1 ∧
      ∀ i : ℕ, i < n →
        (i ∈ hamelCantorMask s ↔
          a * i / b < a * (i + 1) / b) := by
  obtain ⟨a, b, hab, hb, hbn, hf⟩ :=
    hamelCantorFloor_finite_rational hs0 hs1 n
  refine ⟨a, b, hab, hb, hbn, ?_⟩
  have hnat (j : ℕ) (hj : j ≤ n) :
      ⌊s * (j : ℝ)⌋₊ = a * j / b := by
    have h := congrArg Int.toNat (hf j hj)
    simp only [Int.floor_toNat] at h
    rw [hamelCantorFloor_nat_ratio a b j hb] at h
    exact h.symm
  intro i hi
  change ⌊s * (i : ℝ)⌋ <
    ⌊s * ((i + 1 : ℕ) : ℝ)⌋ ↔ _
  rw [← Int.natCast_floor_eq_floor
      (mul_nonneg hs0 (Nat.cast_nonneg i)),
    ← Int.natCast_floor_eq_floor
      (mul_nonneg hs0 (Nat.cast_nonneg (i + 1))),
    hnat i (by omega), hnat (i + 1) (by omega)]
  norm_cast

/-- Rational lower mechanical masks are the finite digit masks used in
Lutz–Qi–Yu, Theorem 1. -/
def hamelRationalMask (z : (ℕ × ℕ) × ℕ) : BitString :=
  (List.range z.2).map fun i =>
    decide (z.1.1 * i / z.1.2 < z.1.1 * (i + 1) / z.1.2)

/-- Rational finite digit masks are primitive recursive, as required for the
finite descriptions in Lutz–Qi–Yu, Theorem 1. -/
theorem hamelRationalMask_primrec : Primrec hamelRationalMask := by
  have ha : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2) :=
    Primrec.snd
  have hl := Primrec.nat_div.comp (Primrec.nat_mul.comp ha hi) hb
  have hr := Primrec.nat_div.comp
    (Primrec.nat_mul.comp ha (Primrec.succ.comp hi)) hb
  have hd := (Primrec.nat_lt.comp hl hr).decide
  have h := Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.snd : Primrec (@Prod.snd (ℕ × ℕ) ℕ)))
    ((hd.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)
  exact h.of_eq fun _ => rfl

private theorem hamelMetadata_length (a b n : ℕ)
    (ha : a ≤ n + 1) (hb : b ≤ n + 1) :
    ((natBits a).length : ℝ) + ((natBits b).length : ℝ) +
        ((natBits n).length : ℝ) ≤
      3 * Real.logb 2 ((n : ℝ) + 2) + 3 := by
  have hbits (q : ℕ) (hq : q ≤ n + 1) :
      ((natBits q).length : ℝ) ≤
        Real.logb 2 ((n : ℝ) + 2) + 1 := by
    have hqlog :
        Real.logb 2 ((q : ℝ) + 1) ≤
          Real.logb 2 ((n : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity)
      exact_mod_cast (show q + 1 ≤ n + 2 by omega)
    have hlen := length_bits_le_logb_add_one q
    change ((Nat.bits q).length : ℝ) ≤ _
    linarith only [hlen, hqlog]
  have ha' := hbits a ha
  have hb' := hbits b hb
  have hn' := hbits n (by omega)
  linarith only [ha', hb', hn']

/-- Every finite retained-digit mask has rational metadata of total binary
length at most three logarithms of its precision; Lutz–Qi–Yu, Theorem 1. -/
theorem hamelCantorMask_description {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ∃ a b : ℕ, a ≤ b ∧ 0 < b ∧ b ≤ n + 1 ∧
      (∀ i : ℕ, i < n →
        (i ∈ hamelCantorMask s ↔
          a * i / b < a * (i + 1) / b)) ∧
      ((natBits a).length : ℝ) + ((natBits b).length : ℝ) +
          ((natBits n).length : ℝ) ≤
        3 * Real.logb 2 ((n : ℝ) + 2) + 3 := by
  obtain ⟨a, b, hab, hb, hbn, hmask⟩ :=
    hamelCantorMask_finite_rational hs0 hs1 n
  exact ⟨a, b, hab, hb, hbn, hmask,
    hamelMetadata_length a b n (hab.trans hbn) hbn⟩

private def hamelMaskStep
    (z : (BitString × BitString) × Bool) : BitString × BitString :=
  if z.2 then
    (z.1.1.tail, z.1.1.getD 0 false :: z.1.2)
  else
    (z.1.1, false :: z.1.2)

private theorem hamelMaskStep_primrec : Primrec hamelMaskStep := by
  have hin : Primrec (fun z : (BitString × BitString) × Bool => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hout : Primrec (fun z : (BitString × BitString) × Bool => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hhead := (Primrec.list_getD false).comp hin (Primrec.const 0)
  have htrue := Primrec.pair (Primrec.list_tail.comp hin)
    (Primrec.list_cons.comp hhead hout)
  have hfalse := Primrec.pair hin
    (Primrec.list_cons.comp (Primrec.const false) hout)
  have h := Primrec.cond Primrec.snd htrue hfalse
  exact h.of_eq fun z => by
    cases h : z.2 <;> simp [hamelMaskStep, h]

private def hamelMaskRead (z : BitString × BitString) : BitString :=
  ((z.1.foldl (fun acc b => hamelMaskStep (acc, b))
    (z.2, [])).2).reverse

private theorem hamelMaskRead_primrec : Primrec hamelMaskRead := by
  have h := Primrec.list_foldl
    (Primrec.fst : Primrec (@Prod.fst BitString BitString))
    (Primrec.pair Primrec.snd (Primrec.const ([] : BitString)))
    ((hamelMaskStep_primrec.comp Primrec.snd).to₂)
  have h' := Primrec.list_reverse.comp (Primrec.snd.comp h)
  exact h'.of_eq fun _ => rfl

private theorem hamelMaskRead_foldl
    (l : List ℕ) (p w : ℕ → Bool) (extra out : BitString) :
    (l.map p).foldl (fun acc b => hamelMaskStep (acc, b))
        (((l.filter p).map w) ++ extra, out) =
      (extra, (l.map (fun i => if p i then w i else false)).reverse ++ out) := by
  induction l generalizing out with
  | nil => simp
  | cons i l ih =>
      cases hi : p i <;>
        simpa [hi, hamelMaskStep, List.reverse_cons, List.append_assoc] using
          ih ((if p i then w i else false) :: out)

private theorem hamelMaskRead_map
    (l : List ℕ) (p w : ℕ → Bool) :
    hamelMaskRead (l.map p, (l.filter p).map w) =
      l.map (fun i => if p i then w i else false) := by
  have h := hamelMaskRead_foldl l p w [] []
  simpa [hamelMaskRead] using
    congrArg (fun z : BitString × BitString => z.2.reverse) h

private def hamelPrefixDecoder (fs : List BitString) : BitString :=
  hamelMaskRead
    (hamelRationalMask
      ((decodeBits (fs.getD 0 []), decodeBits (fs.getD 1 [])),
        decodeBits (fs.getD 2 [])),
      fs.getD 3 [])

private theorem hamelPrefixDecoder_computable :
    Computable hamelPrefixDecoder := by
  have hfield (j : ℕ) :
      Primrec (fun fs : List BitString => fs.getD j []) :=
    (Primrec.list_getD []).comp Primrec.id (Primrec.const j)
  have ha := primrec_decodeBits.comp (hfield 0)
  have hb := primrec_decodeBits.comp (hfield 1)
  have hn := primrec_decodeBits.comp (hfield 2)
  have hm := hamelRationalMask_primrec.comp
    (Primrec.pair (Primrec.pair ha hb) hn)
  have h := hamelMaskRead_primrec.comp
    (Primrec.pair hm (hfield 3))
  exact (h.of_eq fun _ => rfl).to_comp

private theorem hamelPrefixDecoder_fields
    (a b n : ℕ) (w : BitString) :
    hamelPrefixDecoder [natBits a, natBits b, natBits n, w] =
      hamelMaskRead (hamelRationalMask ((a, b), n), w) := by
  have ha : decodeBits (natBits a) = a := decodeBits_natBits a
  have hb : decodeBits (natBits b) = b := decodeBits_natBits b
  have hn : decodeBits (natBits n) = n := decodeBits_natBits n
  simp [hamelPrefixDecoder, ha, hb, hn]

/-- A retained-digit binary prefix has oracle complexity at most its number
of free digits plus a uniform logarithmic term; Lutz–Qi–Yu, Theorem 1. -/
theorem hamelCantorSet_binaryPrefix_complexity {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → Bool) (n : ℕ),
      (oracleComplexity A
        (binaryPrefix
          (fun i => if i ∈ hamelCantorMask s then w i else false) n) : ℝ) ≤
        (⌊s * (n : ℝ)⌋₊ : ℝ) +
          C * Real.logb 2 ((n : ℝ) + 2) + C := by
  classical
  obtain ⟨c, hc⟩ :=
    oracleComplexity_framed_le_length_add_log A 4
      hamelPrefixDecoder hamelPrefixDecoder_computable
  refine ⟨20 + |c|, by positivity, ?_⟩
  intro w n
  obtain ⟨a, b, hab, hb, hbn, hmask, hmeta⟩ :=
    hamelCantorMask_description hs0 hs1 n
  let p : ℕ → Bool := fun i => decide (i ∈ hamelCantorMask s)
  let lit : BitString := ((List.range n).filter p).map w
  have hmaskWord :
      hamelRationalMask ((a, b), n) = (List.range n).map p := by
    change (List.range n).map
        (fun i => decide (a * i / b < a * (i + 1) / b)) =
      (List.range n).map p
    apply List.map_congr_left
    intro i hi
    simp only [p, hmask i (List.mem_range.mp hi)]
  have hdecode :
      hamelPrefixDecoder [natBits a, natBits b, natBits n, lit] =
        binaryPrefix
          (fun i => if i ∈ hamelCantorMask s then w i else false) n := by
    rw [hamelPrefixDecoder_fields, hmaskWord]
    simpa [lit, p, binaryPrefix] using
      hamelMaskRead_map (List.range n) p w
  have hset :
      ((List.range n).filter p).toFinset =
        (Finset.range n).filter (fun i => i ∈ hamelCantorMask s) := by
    ext i
    simp [p]
  have hlen : lit.length = ⌊s * (n : ℝ)⌋₊ := by
    dsimp only [lit]
    rw [List.length_map,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter p),
      hset, hamelCantorMask_count hs0 hs1 n]
  have hlit : lit.length ≤ n := by
    rw [hlen, ← hamelCantorMask_count hs0 hs1 n]
    simpa using Finset.card_filter_le (Finset.range n)
      (fun i => i ∈ hamelCantorMask s)
  let S : ℕ :=
    (natBits a).length + (natBits b).length +
      (natBits n).length + lit.length
  have hfields :
      ([natBits a, natBits b, natBits n, lit].map List.length).sum = S := by
    simp [S, Nat.add_assoc]
  have hcode := hc [natBits a, natBits b, natBits n, lit] (by simp)
  rw [hdecode, hfields] at hcode
  norm_num only [Nat.cast_ofNat] at hcode
  have hSfine :
      (S : ℝ) ≤ (⌊s * (n : ℝ)⌋₊ : ℝ) +
        3 * Real.logb 2 ((n : ℝ) + 2) + 3 := by
    dsimp only [S]
    rw [hlen]
    push_cast
    linarith only [hmeta]
  have haLen : (natBits a).length ≤ n + 1 := by
    exact (length_natBits_le a).trans (hab.trans hbn)
  have hbLen : (natBits b).length ≤ n + 1 := by
    exact (length_natBits_le b).trans hbn
  have hnLen : (natBits n).length ≤ n := length_natBits_le n
  have hSrough : S ≤ 4 * n + 2 := by
    dsimp only [S]
    omega
  have hSscale : (S : ℝ) + 2 ≤ 4 * ((n : ℝ) + 2) := by
    exact_mod_cast (show S + 2 ≤ 4 * (n + 2) by omega)
  have hfour : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow]
    norm_num
  have hlog :
      Real.logb 2 ((S : ℝ) + 2) ≤
        2 + Real.logb 2 ((n : ℝ) + 2) := by
    calc
      _ ≤ Real.logb 2 (4 * ((n : ℝ) + 2)) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) (by positivity) hSscale
      _ = _ := by
        rw [Real.logb_mul
          (by norm_num : (4 : ℝ) ≠ 0)
          (by positivity : (n : ℝ) + 2 ≠ 0), hfour]
  have hlog0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [hn0]
  have hcoeff :
      11 * Real.logb 2 ((n : ℝ) + 2) ≤
        (20 + |c|) * Real.logb 2 ((n : ℝ) + 2) := by
    apply mul_le_mul_of_nonneg_right _ hlog0
    linarith only [abs_nonneg c]
  have hconst : 19 + c ≤ 20 + |c| := by
    linarith only [le_abs_self c]
  linarith only [hcode, hSfine, hlog, hcoeff, hconst]

/-- The first r + 1 binary digits provide a rational center strictly
within radius 2⁻ʳ, with a uniform additive description cost.
Lutz–Qi–Yu, Theorem 1, effective upper bound for the free-digit set. -/
theorem binaryReal_precisionComplexityNat_le_prefix (A : Set ℕ) :
    ∃ c : ℕ, ∀ (w : ℕ → Bool) (r : ℕ),
      precisionComplexityNat realPresentation A (binaryReal w)
          (dyadicRadius r) ≤
        oracleComplexity A (binaryPrefix w (r + 1)) + c := by
  have hcode : Computable (fun v : BitString =>
      natBits (Encodable.encode (Kolmogorov.bitsValue v))) := by
    have h := natBits_computable.comp
      (Kolmogorov.computable_ratCode.comp Kolmogorov.computable_bitsValue)
    exact h.of_eq fun v => rfl
  obtain ⟨c, hc⟩ := oracle_output_map_le A _ hcode
  refine ⟨c, ?_⟩
  intro w r
  obtain ⟨hlow, hhigh⟩ := slopeRecovery_binary_prefix_bounds w (r + 1)
  have hrad : dyadicRadius (r + 1) < dyadicRadius r := by
    have hhalf : (2 : ℝ)⁻¹ < 1 := by norm_num
    simpa only [dyadicRadius, pow_succ, mul_one] using
      (mul_lt_mul_of_pos_left hhalf (dyadicRadius_pos r))
  have hdist :
      dist (((Kolmogorov.bitsValue (binaryPrefix w (r + 1))) : ℚ) : ℝ)
        (binaryReal w) < dyadicRadius r := by
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith only [hhigh, hrad]
  have hcenter :
      dist (realPresentation.ι
        (Encodable.encode (Kolmogorov.bitsValue (binaryPrefix w (r + 1)))))
        (binaryReal w) < dyadicRadius r := by
    simpa [realPresentation] using hdist
  have hprec :
      precisionComplexity realPresentation A (binaryReal w)
          (dyadicRadius r) ≤
        (oracleNatComplexity A
          (Encodable.encode
            (Kolmogorov.bitsValue (binaryPrefix w (r + 1)))) : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le
      (Encodable.encode (Kolmogorov.bitsValue (binaryPrefix w (r + 1))))
      (iInf_le_of_le hcenter le_rfl)
  have hprecNat :
      precisionComplexityNat realPresentation A (binaryReal w)
          (dyadicRadius r) ≤
        oracleNatComplexity A
          (Encodable.encode
            (Kolmogorov.bitsValue (binaryPrefix w (r + 1)))) :=
    (ENat.toNat_le_toNat hprec (ENat.natCast_ne_top _)).trans_eq
      (ENat.toNat_natCast _)
  have hmap :
      oracleNatComplexity A
          (Encodable.encode
            (Kolmogorov.bitsValue (binaryPrefix w (r + 1)))) ≤
        oracleComplexity A (binaryPrefix w (r + 1)) + c := by
    simpa only [oracleNatComplexity, oracleComplexity] using
      hc (binaryPrefix w (r + 1)) []
  exact hprecNat.trans hmap

/-- A linear prefix-complexity bound with logarithmic overhead
bounds both static point dimensions of the represented real.
Lutz–Qi–Yu, Theorem 1, normalization of the effective upper bound. -/
theorem binaryReal_pointDimensions_le_of_prefix_bound
    (A : Set ℕ) (w : ℕ → Bool) {s C : ℝ}
    (hbound : ∀ n : ℕ,
      (oracleComplexity A (binaryPrefix w n) : ℝ) ≤
        s * (n : ℝ) + C * Real.logb 2 ((n : ℝ) + 2) + C) :
    (staticPointDimensions realPresentation A (binaryReal w)).1 ≤
        ENNReal.ofReal s ∧
      (staticPointDimensions realPresentation A (binaryReal w)).2 ≤
        ENNReal.ofReal s := by
  obtain ⟨c, hc⟩ := binaryReal_precisionComplexityNat_le_prefix A
  have hprec : ∀ r : ℕ,
      (precisionComplexityNat realPresentation A (binaryReal w)
        (dyadicRadius r) : ℝ) ≤
      s * ((r : ℝ) + 1) +
        C * Real.logb 2 ((r : ℝ) + 3) + C + (c : ℝ) := by
    intro r
    have hnat :
        (precisionComplexityNat realPresentation A (binaryReal w)
          (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A (binaryPrefix w (r + 1)) : ℝ) + (c : ℝ) := by
      exact_mod_cast hc w r
    have hword :
        (oracleComplexity A (binaryPrefix w (r + 1)) : ℝ) ≤
          s * ((r : ℝ) + 1) +
            C * Real.logb 2 ((r : ℝ) + 3) + C := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
        show (1 : ℝ) + 2 = 3 by norm_num] using hbound (r + 1)
    linarith only [hnat, hword]
  have hlog :
      Tendsto (fun r : ℕ =>
        Real.logb 2 ((r : ℝ) + 3) / (r : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_logb_div_mul_add_atTop
      (b := 2) 1 (-3) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop 3
          tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, pow_one, one_mul,
      add_neg_cancel_right] using h
  have hconst :
      Tendsto (fun r : ℕ => (s + C + (c : ℝ)) / (r : ℝ))
        atTop (𝓝 0) :=
    Tendsto.const_div_atTop tendsto_natCast_atTop_atTop
      (s + C + (c : ℝ))
  have hratio :
      Tendsto (fun r : ℕ =>
        s + C * (Real.logb 2 ((r : ℝ) + 3) / (r : ℝ)) +
          (s + C + (c : ℝ)) / (r : ℝ)) atTop (𝓝 s) := by
    simpa using ((tendsto_const_nhds (x := s)).add
      (hlog.const_mul C)).add hconst
  have hreal :
      Tendsto (fun r : ℕ =>
        (s * ((r : ℝ) + 1) +
          C * Real.logb 2 ((r : ℝ) + 3) + C + (c : ℝ)) /
            (r : ℝ)) atTop (𝓝 s) := by
    apply hratio.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp [hrzero]; ring
  have hnormalized : ∀ᶠ r : ℕ in atTop,
      normalizedPrecisionComplexity realPresentation A (binaryReal w)
          (dyadicRadius r) ≤
        ENNReal.ofReal
          ((s * ((r : ℝ) + 1) +
            C * Real.logb 2 ((r : ℝ) + 3) + C + (c : ℝ)) /
              (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      realPresentation A (binaryReal w) r hr]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (hprec r) (Nat.cast_nonneg r)
  have hupper :
      (staticPointDimensions realPresentation A (binaryReal w)).2 ≤
        ENNReal.ofReal s := by
    rw [(staticPointDimensions_dyadic
      realPresentation A (binaryReal w)).2]
    calc
      _ ≤ limsup (fun r : ℕ =>
          ENNReal.ofReal
            ((s * ((r : ℝ) + 1) +
              C * Real.logb 2 ((r : ℝ) + 3) + C + (c : ℝ)) /
                (r : ℝ))) atTop :=
        limsup_le_limsup hnormalized
          (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal s :=
        (ENNReal.tendsto_ofReal hreal).limsup_eq
  exact ⟨(real_point_dimension_lower_le_upper A (binaryReal w)).trans
    hupper, hupper⟩

/-- Real precision complexity on the retained-digit Cantor set is bounded
by its density times the precision plus logarithmic overhead, uniformly in
the point and precision; Lutz–Qi–Yu, Theorem 1, effective upper bound. -/
theorem hamelCantorSet_precisionComplexityNat_le {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ hamelCantorSet s, ∀ r : ℕ,
      (precisionComplexityNat realPresentation A x (dyadicRadius r) : ℝ) ≤
        s * (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 3) + C := by
  obtain ⟨C, hC0, hC⟩ := hamelCantorSet_binaryPrefix_complexity hs0 hs1 A
  obtain ⟨c, hc⟩ := binaryReal_precisionComplexityNat_le_prefix A
  refine ⟨C + (c : ℝ) + 1, by positivity, ?_⟩
  intro x hx r
  change x ∈ binaryImage (hamelCantorMask s) at hx
  obtain ⟨w, rfl⟩ := (mem_binaryImage_iff (hamelCantorMask s) x).mp hx
  have hnat :
      (precisionComplexityNat realPresentation A
        (binaryReal (fun i => if i ∈ hamelCantorMask s then w i else false))
        (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A (binaryPrefix
        (fun i => if i ∈ hamelCantorMask s then w i else false) (r + 1)) : ℝ) +
          (c : ℝ) := by
    exact_mod_cast hc
      (fun i => if i ∈ hamelCantorMask s then w i else false) r
  have hword := hC w (r + 1)
  simp only [Nat.cast_add, Nat.cast_one, add_assoc,
    show (1 : ℝ) + 2 = 3 by norm_num] at hword
  have hfloor :
      (⌊s * ((r : ℝ) + 1)⌋₊ : ℝ) ≤ s * ((r : ℝ) + 1) :=
    Nat.floor_le (mul_nonneg hs0 (by positivity))
  have hlog0 : 0 ≤ Real.logb 2 ((r : ℝ) + 3) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr0]
  have hcoeff :
      C * Real.logb 2 ((r : ℝ) + 3) ≤
        (C + (c : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 3) := by
    apply mul_le_mul_of_nonneg_right _ hlog0
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    linarith only [hc0]
  nlinarith only [hnat, hword, hfloor, hcoeff, hs1]

/-- Both relative point dimensions of every retained-digit Cantor point are
at most the retained-digit density, for every oracle.
Lutz–Qi–Yu, Theorem 1, effective upper bound for the free-digit set. -/
theorem hamelCantorSet_pointDimensions_le {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (A : Set ℕ) :
    ∀ x ∈ hamelCantorSet s,
      (staticPointDimensions realPresentation A x).1 ≤ ENNReal.ofReal s ∧
        (staticPointDimensions realPresentation A x).2 ≤ ENNReal.ofReal s := by
  obtain ⟨C, _, hC⟩ := hamelCantorSet_binaryPrefix_complexity hs0 hs1 A
  intro x hx
  change x ∈ binaryImage (hamelCantorMask s) at hx
  obtain ⟨w, rfl⟩ := (mem_binaryImage_iff (hamelCantorMask s) x).mp hx
  apply binaryReal_pointDimensions_le_of_prefix_bound A
    (fun i => if i ∈ hamelCantorMask s then w i else false) (s := s) (C := C)
  intro n
  have hfloor :
      (⌊s * (n : ℝ)⌋₊ : ℝ) ≤ s * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hs0 (Nat.cast_nonneg n))
  exact (hC w n).trans
    (add_le_add (add_le_add hfloor le_rfl) le_rfl)

/-- The pointwise relative lower dimension is bounded by the retained-digit
density without a computability assumption on that density.
Lutz–Qi–Yu, Theorem 1, effective upper bound for the free-digit set. -/
theorem hamelCantorSet_pointDimension_le {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (A : Set ℕ) :
    ∀ x ∈ hamelCantorSet s,
      (staticPointDimensions realPresentation A x).1 ≤ ENNReal.ofReal s :=
  fun x hx => (hamelCantorSet_pointDimensions_le hs0 hs1 A x hx).1

/-- Every oracle admits continuum many points of exact relative dimension
in the retained-digit Cantor set.
Lutz–Qi–Yu, Theorem 1, exact oracle witnesses. -/
theorem hamelOracleWitnessSet_cardinality
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (A : Set ℕ) :
    Cardinal.mk (hamelOracleWitnessSet s A) = Cardinal.continuum :=
  hamelOracleWitnessSet_cardinality_of_pointDimension_le hs0 hs1 A
    (hamelCantorSet_pointDimension_le hs0.le hs1 A)

end Kolmogorov.PointToSet
