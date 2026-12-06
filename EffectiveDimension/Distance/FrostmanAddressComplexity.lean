/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanAddressRectangles
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Distance.CholakProjectionDecoder
import KolmogorovMathlib.StoppingComplexity.RatComputableExtras

/-!
# Complexity of quadtree addresses and planar points

Fiedler–Stull, arXiv:2309.11701, Lemma 39. A precision header and two
boundary bits suffice to translate between closed quadtree addresses and
the signed half-open Euclidean grid. The comparison holds for every address.
-/

namespace Kolmogorov.PointToSet

open Quadtree Kolmogorov Kolmogorov.ComputableReals
open scoped Computability

private theorem frostman_decodeBits_natBits (n : ℕ) : decodeBits (natBits n) = n :=
  decodeBits_natBits n

/-- The binary encoding of an address rank at a fixed precision. -/
def frostmanAddressCode (a : Address) (r : ℕ) : BitString :=
  natBits (frostmanAddressRank a r)

private def frostmanBoundaryOffset (j : Fin 2) (t : ℕ) : ℕ :=
  (t / (if j = 0 then 2 else 1)) % 2

private theorem computable_frostmanBoundaryOffset (j : Fin 2) :
    Computable (frostmanBoundaryOffset j) :=
  Primrec.nat_mod.to_comp.comp
    (Primrec.nat_div.to_comp.comp Computable.id (Computable.const (if j = 0 then 2 else 1)))
    (Computable.const 2)

private def frostmanRankSearch (x y r n : ℕ) : ℕ :=
  Nat.rec 0 (fun i best =>
    if frostmanAxisLabel 0 r i = x ∧ frostmanAxisLabel 1 r i = y then i else best) n

private theorem frostmanRankSearch_eq (r i n : ℕ) (hi : i < n) (hn : n ≤ 4^r) :
    frostmanRankSearch (frostmanAxisLabel 0 r i) (frostmanAxisLabel 1 r i) r n = i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (if frostmanAxisLabel 0 r n = frostmanAxisLabel 0 r i ∧
      frostmanAxisLabel 1 r n = frostmanAxisLabel 1 r i then n
      else frostmanRankSearch (frostmanAxisLabel 0 r i) (frostmanAxisLabel 1 r i) r n) = i
    split
    · rename_i h
      exact frostmanAxisLabel_injective r (Nat.lt_of_succ_le hn) (hi.trans_le hn) h.1 h.2
    · rename_i h
      have hne : i ≠ n := by
        rintro rfl
        exact h ⟨rfl, rfl⟩
      exact ih (by omega) ((Nat.le_succ n).trans hn)

private theorem computable_frostmanRankSearch_test :
    Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      decide (frostmanAxisLabel 0 t.1.1.2.2 t.1.2 = t.1.1.1 ∧
        frostmanAxisLabel 1 t.1.1.2.2 t.1.2 = t.1.1.2.1)) := by
  have hx : Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => t.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hy : Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => t.1.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hr : Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => t.1.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hi : Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => t.1.2) :=
    Computable.snd.comp Computable.fst
  have heq : Computable₂ (fun x y : ℕ => decide (x = y)) := Primrec.eq.decide.to_comp
  have h0 : Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      decide (frostmanAxisLabel 0 t.1.1.2.2 t.1.2 = t.1.1.1)) :=
    heq.comp ((frostmanAxisLabel_computable 0).comp hr hi) hx
  have h1 : Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      decide (frostmanAxisLabel 1 t.1.1.2.2 t.1.2 = t.1.1.2.1)) :=
    heq.comp ((frostmanAxisLabel_computable 1).comp hr hi) hy
  have hand : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp
  exact (hand.comp h0 h1).of_eq fun t => by rw [Bool.decide_and]

private theorem frostmanRankSearch_stepEq (q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) :
    cond (decide (frostmanAxisLabel 0 q.1.1.2.2 q.2.1 = q.1.1.1 ∧
      frostmanAxisLabel 1 q.1.1.2.2 q.2.1 = q.1.1.2.1)) q.2.1 q.2.2 =
    if frostmanAxisLabel 0 q.1.1.2.2 q.2.1 = q.1.1.1 ∧
        frostmanAxisLabel 1 q.1.1.2.2 q.2.1 = q.1.1.2.1 then q.2.1 else q.2.2 := by
  simp only [Bool.cond_decide]

private theorem computable_frostmanRankSearch_pack :
    Computable (fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) => ((q.1.1, q.2.1), q.2.2)) :=
  ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)).pair
    (Computable.snd.comp Computable.snd)

private theorem computable_frostmanRankSearch_stepFun :
    Computable (fun q : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      if frostmanAxisLabel 0 q.1.1.2.2 q.2.1 = q.1.1.1 ∧
          frostmanAxisLabel 1 q.1.1.2.2 q.2.1 = q.1.1.2.1 then q.2.1 else q.2.2) := by
  have hc := computable_frostmanRankSearch_test
  have hi : Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => t.1.2) :=
    Computable.snd.comp Computable.fst
  have h : Computable (fun t : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      cond (decide (frostmanAxisLabel 0 t.1.1.2.2 t.1.2 = t.1.1.1 ∧
        frostmanAxisLabel 1 t.1.1.2.2 t.1.2 = t.1.1.2.1)) t.1.2 t.2) :=
    Computable.cond hc hi Computable.snd
  exact (h.comp computable_frostmanRankSearch_pack).of_eq frostmanRankSearch_stepEq

private theorem computable_frostmanRankSearch_step :
    Computable₂ (fun (z : (ℕ × ℕ × ℕ) × ℕ) (ib : ℕ × ℕ) =>
      if frostmanAxisLabel 0 z.1.2.2 ib.1 = z.1.1 ∧ frostmanAxisLabel 1 z.1.2.2 ib.1 = z.1.2.1
        then ib.1 else ib.2) :=
  computable_frostmanRankSearch_stepFun

private theorem computable_frostmanRankSearch :
    Computable (fun z : (ℕ × ℕ × ℕ) × ℕ =>
      frostmanRankSearch z.1.1 z.1.2.1 z.1.2.2 z.2) :=
  (Computable.nat_rec (f := fun z : (ℕ × ℕ × ℕ) × ℕ => z.2) (g := fun _ => (0 : ℕ))
    Computable.snd (Computable.const 0) computable_frostmanRankSearch_step).of_eq fun _ => rfl

private def frostmanCodeGrid (z : Fin 2 → ℤ) (u : BitString) : BitString :=
  let t := decodeBits (decodeSecond u)
  let r := t / 4
  let i := decodeBits (decodeFirst u)
  rationalEuclideanVectorCode 2 (fun j => (z j : ℚ) +
    ((frostmanAxisLabel j r i + frostmanBoundaryOffset j t : ℕ) : ℚ) * ((2 : ℚ)^r)⁻¹)

private theorem computable_frostmanCodeGrid (z : Fin 2 → ℤ) : Computable (frostmanCodeGrid z) := by
  apply (rationalEuclideanVectorCode_computable 2).comp
  apply computable_rational_coordinates
  intro j
  have ht := decodeBits_computable.comp decodeSecond_computable
  have hr := Primrec.nat_div.to_comp.comp ht (Computable.const 4)
  have hi := decodeBits_computable.comp decodeFirst_computable
  have hl := (frostmanAxisLabel_computable j).comp hr hi
  have hoff := (computable_frostmanBoundaryOffset j).comp ht
  have hnum := computable_nat_to_rat.comp (Primrec.nat_add.to_comp.comp hl hoff)
  have hpow : Computable (fun u : BitString => (2 : ℚ) ^ (decodeBits (decodeSecond u) / 4)) :=
    (computable_nat_to_rat.comp (comp_pow.comp hr)).of_eq fun _ => by
      rw [Nat.cast_pow, Nat.cast_ofNat]
  have hden := Cholak.computable_ratInv.comp hpow
  exact computable₂_ratAdd.comp (Computable.const (z j : ℚ)) (computable₂_ratMul.comp hnum hden)

private def frostmanDecodeAxis (z : Fin 2 → ℤ) (j : Fin 2) (u : BitString) : ℕ :=
  let t := decodeBits (decodeSecond u)
  let r := t / 4
  let q := rationalEuclideanVectorDecode 2 (decodeFirst u) j
  ⌊(q - (z j : ℚ)) * (2 : ℚ)^r - (frostmanBoundaryOffset j t : ℚ)⌋₊

private theorem computable_frostmanDecodeAxis (z : Fin 2 → ℤ) (j : Fin 2) :
    Computable (frostmanDecodeAxis z j) := by
  have ht := decodeBits_computable.comp decodeSecond_computable
  have hr := Primrec.nat_div.to_comp.comp ht (Computable.const 4)
  have hv := (rationalEuclideanVectorDecode_computable 2).comp decodeFirst_computable
  have hq := Computable.fin_app.comp hv (Computable.const j)
  have hd := computable₂_ratSub.comp hq (Computable.const (z j : ℚ))
  have hpow : Computable (fun u : BitString => (2 : ℚ) ^ (decodeBits (decodeSecond u) / 4)) :=
    (computable_nat_to_rat.comp (comp_pow.comp hr)).of_eq fun _ => by
      rw [Nat.cast_pow, Nat.cast_ofNat]
  have hs := computable₂_ratMul.comp hd hpow
  have hoff := computable_nat_to_rat.comp ((computable_frostmanBoundaryOffset j).comp ht)
  exact primrec_rat_natFloor.to_comp.comp (computable₂_ratSub.comp hs hoff)

private def frostmanGridCodeRank (z : Fin 2 → ℤ) (u : BitString) : BitString :=
  let r := decodeBits (decodeSecond u) / 4
  natBits (frostmanRankSearch (frostmanDecodeAxis z 0 u) (frostmanDecodeAxis z 1 u) r (4^r))

private theorem computable_frostmanGridCodeRank (z : Fin 2 → ℤ) :
    Computable (frostmanGridCodeRank z) := by
  have hr := Primrec.nat_div.to_comp.comp (decodeBits_computable.comp decodeSecond_computable)
    (Computable.const 4)
  have hN := nat_pow_primrec₂.to_comp.comp (Computable.const 4) hr
  have hx := computable_frostmanDecodeAxis z 0
  have hy := computable_frostmanDecodeAxis z 1
  exact natBits_computable.comp (computable_frostmanRankSearch.comp ((hx.pair (hy.pair hr)).pair hN))

private theorem frostman_gridBoundaryOffsets (z : Fin 2 → ℤ) (a : Address) (r : ℕ) :
    ∃ e : Fin 2 → ℕ, (∀ j, e j ≤ 1) ∧
      ∀ j, realDyadicGrid (frostmanTranslatedPoint z a) r j =
        (z j : ℚ) + ((frostmanAxisLabel j r (frostmanAddressRank a r) + e j : ℕ) : ℚ) *
          ((2 : ℚ)^r)⁻¹ := by
  have h (j : Fin 2) : ∃ e : ℕ, e ≤ 1 ∧
      stullFloorVec (frostmanTranslatedPoint z a) r j =
        z j * (2 : ℤ)^r + (frostmanAxisLabel j r (frostmanAddressRank a r) : ℤ) + e := by
    let n := frostmanAxisLabel j r (frostmanAddressRank a r)
    let d := z j * (2 : ℤ)^r + (n : ℤ)
    have hpow : 0 < (2 : ℝ)^r := by positivity
    obtain ⟨hl, hu⟩ := ofDigits_bounds (fun k => digit (a k) j) r
    rw [← frostmanAxisLabel_rank a j r, ← inv_two_pow_eq_side] at hl hu
    have hL := mul_le_mul_of_nonneg_right hl hpow.le
    have hU := mul_le_mul_of_nonneg_right hu hpow.le
    rw [mul_assoc, inv_mul_cancel₀ hpow.ne', mul_one] at hL
    rw [mul_assoc, inv_mul_cancel₀ hpow.ne', mul_one] at hU
    have h₁ : (d : ℝ) ≤ (frostmanTranslatedPoint z a) j * (2 : ℝ)^r := by
      change (d : ℝ) ≤ ((z j : ℝ) + Real.ofDigits (fun k => digit (a k) j)) * (2 : ℝ)^r
      dsimp only [d, n]
      push_cast
      rw [add_mul]
      linarith only [hL]
    have h₂ : (frostmanTranslatedPoint z a) j * (2 : ℝ)^r ≤ ((d + 1 : ℤ) : ℝ) := by
      change ((z j : ℝ) + Real.ofDigits (fun k => digit (a k) j)) * (2 : ℝ)^r ≤
        ((d + 1 : ℤ) : ℝ)
      dsimp only [d, n]
      push_cast
      rw [add_mul]
      linarith only [hU]
    have hlow : d ≤ stullFloorVec (frostmanTranslatedPoint z a) r j := Int.le_floor.mpr h₁
    have hhigh : stullFloorVec (frostmanTranslatedPoint z a) r j ≤ d+1 :=
      (Int.floor_mono h₂).trans_eq (Int.floor_intCast _)
    by_cases heq : stullFloorVec (frostmanTranslatedPoint z a) r j = d
    · refine ⟨0, by omega, ?_⟩
      simpa only [d, n, Nat.cast_zero, add_zero] using heq
    · refine ⟨1, le_rfl, ?_⟩
      have hh : stullFloorVec (frostmanTranslatedPoint z a) r j = d+1 := by omega
      simpa only [d, n, Nat.cast_one] using hh
  choose e he hFloor using h
  refine ⟨e, he, fun j => ?_⟩
  rw [realDyadicGrid_eq_cornerVec, stullCornerVec, hFloor]
  push_cast
  have hz : (2 : ℚ)^r ≠ 0 := by positivity
  rw [add_assoc, add_mul, mul_assoc, mul_inv_cancel₀ hz, mul_one]

private theorem frostman_reconstructGridAndRank (z : Fin 2 → ℤ) (a : Address) (r : ℕ) :
    ∃ t : ℕ, t ≤ 4*r + 3 ∧
      frostmanCodeGrid z (pairCode (frostmanAddressCode a r) (natBits t)) =
        rationalEuclideanVectorCode 2 (realDyadicGrid (frostmanTranslatedPoint z a) r) ∧
      frostmanGridCodeRank z
          (pairCode (rationalEuclideanVectorCode 2 (realDyadicGrid (frostmanTranslatedPoint z a) r))
            (natBits t)) = frostmanAddressCode a r := by
  obtain ⟨e, he, hg⟩ := frostman_gridBoundaryOffsets z a r
  let t := 4*r + 2*e 0 + e 1
  have ht : t / 4 = r := by dsimp [t]; have := he 0; have := he 1; omega
  have hoff (j : Fin 2) : frostmanBoundaryOffset j t = e j := by
    have h0 := he 0
    have h1 := he 1
    fin_cases j
    · change (t / 2) % 2 = e 0
      dsimp only [t]
      omega
    · change (t / 1) % 2 = e 1
      dsimp only [t]
      omega
  refine ⟨t, by dsimp [t]; have := he 0; have := he 1; omega, ?_, ?_⟩
  · simp only [frostmanCodeGrid, frostmanAddressCode, decodeSecond_pairCode,
      decodeFirst_pairCode, frostman_decodeBits_natBits, ht, hoff]
    congr 1
    exact funext (fun j => (hg j).symm)
  · let c := rationalEuclideanVectorCode 2 (realDyadicGrid (frostmanTranslatedPoint z a) r)
    have haxis (j : Fin 2) : frostmanDecodeAxis z j (pairCode c (natBits t)) =
        frostmanAxisLabel j r (frostmanAddressRank a r) := by
      simp only [frostmanDecodeAxis, c, decodeSecond_pairCode, decodeFirst_pairCode,
        frostman_decodeBits_natBits, ht, rationalEuclideanVectorDecode_code, hg, hoff]
      rw [add_sub_cancel_left]
      rw [mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℚ)^r ≠ 0), mul_one]
      push_cast
      rw [add_sub_cancel_right, Nat.floor_natCast]
    change frostmanGridCodeRank z (pairCode c (natBits t)) = _
    simp only [frostmanGridCodeRank, decodeSecond_pairCode, frostman_decodeBits_natBits, ht,
      haxis, frostmanAddressCode]
    rw [frostmanRankSearch_eq r _ _ (frostmanAddressRank_lt a r) le_rfl]

/-- Uniform logarithmic comparison of symbolic address complexity with
precision complexity in the plane, for each fixed oracle and translation. -/
theorem frostmanAddress_precisionComplexity_equiv (A : Set ℕ) (z : Fin 2 → ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Address) (r : ℕ),
      ((oracleComplexity A (frostmanAddressCode a r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A (frostmanTranslatedPoint z a)
          (dyadicRadius r) : ℝ) + 6 * Real.logb 2 ((r : ℝ)+2) + C) ∧
      ((precisionComplexityNat (euclideanPresentation 2) A (frostmanTranslatedPoint z a)
          (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A (frostmanAddressCode a r) : ℝ) +
          6 * Real.logb 2 ((r : ℝ)+2) + C) := by
  obtain ⟨cF, hF⟩ := oracle_output_map_le A (frostmanCodeGrid z)
    (computable_frostmanCodeGrid z)
  obtain ⟨cR, hR⟩ := oracle_output_map_le A (frostmanGridCodeRank z)
    (computable_frostmanGridCodeRank z)
  obtain ⟨cp, hp⟩ := oracle_string_chain_quantitative A
  obtain ⟨cc, hcond⟩ := oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  obtain ⟨cn, hnat⟩ := oracleNatComplexity_log_bound A
  obtain ⟨cg, hg⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  refine ⟨(cF : ℝ) + cR + cc + |cp| + |cn| + |cg| + 4, by positivity, ?_⟩
  intro a r
  obtain ⟨t, ht, hf, hr⟩ := frostman_reconstructGridAndRank z a r
  have hlog : Real.logb 2 ((t : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) + 2 := by
    have ht' : (t : ℝ) ≤ 4 * (r : ℝ) + 3 := by exact_mod_cast ht
    have hpos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    have hfour : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    calc
      _ ≤ Real.logb 2 (4 * ((r : ℝ) + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      _ = _ := by rw [Real.logb_mul (by norm_num) hpos.ne', hfour, add_comm]
  have hpair (w : BitString) : (oracleComplexity A (pairCode w (natBits t)) : ℝ) ≤
      (oracleComplexity A w : ℝ) + 2 * Real.logb 2 ((r : ℝ) + 2) +
        ((cc : ℝ) + |cp| + |cn| + 4) := by
    have h₁ := (hp w (natBits t)).1
    have h₂ : (oraclePrefixComplexityNat A (natBits t) w : ℝ) ≤
        (oracleNatComplexity A t : ℝ) + cc := by
      exact_mod_cast hcond (natBits t) w
    linarith only [h₁, h₂, hnat t, hlog, le_abs_self cp, le_abs_self cn]
  let w := frostmanAddressCode a r
  let g := rationalEuclideanVectorCode 2 (realDyadicGrid (frostmanTranslatedPoint z a) r)
  have hf' : (oracleComplexity A g : ℝ) ≤ (oracleComplexity A (pairCode w (natBits t)) : ℝ) +
      (cF : ℝ) := by
    have h := hF (pairCode w (natBits t)) []
    change oracleComplexity A (frostmanCodeGrid z (pairCode w (natBits t))) ≤ _ at h
    rw [show frostmanCodeGrid z (pairCode w (natBits t)) = g from hf] at h
    exact_mod_cast h
  have hr' : (oracleComplexity A w : ℝ) ≤ (oracleComplexity A (pairCode g (natBits t)) : ℝ) +
      (cR : ℝ) := by
    have h := hR (pairCode g (natBits t)) []
    change oracleComplexity A (frostmanGridCodeRank z (pairCode g (natBits t))) ≤ _ at h
    rw [show frostmanGridCodeRank z (pairCode g (natBits t)) = w from hr] at h
    exact_mod_cast h
  obtain ⟨h₁, h₂⟩ := hg (frostmanTranslatedPoint z a) r
  replace h₁ : (precisionComplexityNat (euclideanPresentation 2) A (frostmanTranslatedPoint z a)
      (dyadicRadius r) : ℝ) ≤ (oracleComplexity A g : ℝ) + 4 * Real.logb 2 ((r : ℝ) + 2) + cg := h₁
  replace h₂ : (oracleComplexity A g : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) A
      (frostmanTranslatedPoint z a) (dyadicRadius r) : ℝ) + 4 * Real.logb 2 ((r : ℝ) + 2) + cg := h₂
  constructor
  · change (oracleComplexity A w : ℝ) ≤ _
    linarith only [hr', hpair g, h₂, le_abs_self cg, Nat.cast_nonneg (α := ℝ) cF]
  · show _ ≤ (oracleComplexity A w : ℝ) + 6 * Real.logb 2 ((r : ℝ) + 2) +
      ((cF : ℝ) + cR + cc + |cp| + |cn| + |cg| + 4)
    linarith only [hf', hpair w, h₁, le_abs_self cg, Nat.cast_nonneg (α := ℝ) cR]

end Kolmogorov.PointToSet
