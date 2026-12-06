/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowSuffixChart
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Euclidean.ConditionalInputMap
import EffectiveDimension.Projections.FixedWindowWords

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

/-- When both `x` and `ell` lie in the half-open unit square, this word
faithfully encodes the scale `k`, the coarse slope address
`P = FrostmanDyadic.coord k ell 0`, and the signed strip
`J = fwStrip k x ell` (stored as the nonnegative shift `J + 2^k`).
These data specify the moving chart; no incidence hypothesis is needed
for faithful encoding. Outside this domain the definition still gives
a total word, but `Int.toNat` may clamp negative slope or shifted strip
addresses to zero, so the word need not faithfully describe the chart.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwSuffixAdvice (k : ℕ) (x ell : PlanePoint) : BitString :=
  pairCode (natBits k)
    (pairCode (fwSlopeWord ell k)
      (natBits ((fwStrip k x ell+(2 : ℤ)^k).toNat)))

private theorem suffix_log_one_le (n : ℕ) : 1 ≤ windowLog n := by
  unfold windowLog
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])

-- Unlike the chart's unit-square theorem, the advice bound needs no incidence.
private theorem shifted_strip_bound (k : ℕ) (x ell : PlanePoint)
    (hx : InUnitSquare x) (hl : InUnitSquare ell) :
    0 ≤ fwStrip k x ell+(2 : ℤ)^k ∧
      fwStrip k x ell+(2 : ℤ)^k < (2 : ℤ)^(k+1) := by
  have hp := coord_normalized_of_unit hl k 0
  have hp₀ : 0 ≤ (FrostmanDyadic.coord k ell 0 : ℝ) := by
    exact_mod_cast hp.1
  have hp₁ : (FrostmanDyadic.coord k ell 0 : ℝ) < (2 : ℝ)^k := by
    exact_mod_cast hp.2
  have hd : 0 < (2 : ℝ)^k := by positivity
  have ha₀ : 0 ≤ fwCoarseSlope k ell := div_nonneg hp₀ hd.le
  have ha₁ : fwCoarseSlope k ell < 1 := by
    unfold fwCoarseSlope
    apply (div_lt_iff₀ hd).2
    simpa only [one_mul] using hp₁
  have hprod₀ := mul_nonneg ha₀ (hx 0).1
  have hprod₁ : fwCoarseSlope k ell*x 0 ≤ 1 := by
    calc
      _ ≤ 1*x 0 := mul_le_mul_of_nonneg_right ha₁.le (hx 0).1
      _ ≤ 1 := by simpa only [one_mul] using (hx 0).2.le
  have hlo : -1 ≤ x 1-fwCoarseSlope k ell*x 0 := by
    linarith only [(hx 1).1, hprod₁]
  have hhi : x 1-fwCoarseSlope k ell*x 0 < 1 := by
    linarith only [(hx 1).2, hprod₀]
  have hj₀ : -(2 : ℤ)^k ≤ fwStrip k x ell := by
    unfold fwStrip
    apply Int.le_floor.mpr
    push_cast
    have h := mul_le_mul_of_nonneg_left hlo hd.le
    linarith only [h]
  have hj₁ : fwStrip k x ell < (2 : ℤ)^k := by
    unfold fwStrip
    apply Int.floor_lt.mpr
    push_cast
    simpa only [mul_one] using mul_lt_mul_of_pos_left hhi hd
  rw [pow_succ]
  constructor <;> omega

private def suffixAdviceFrame (ws : List BitString) : BitString :=
  pairCode (ws.getD 0 []) (pairCode (ws.getD 1 []) (ws.getD 2 []))

private theorem suffixFrameField_computable (i : ℕ) :
    Computable (fun ws : List BitString => ws.getD i []) := by
  have h : Primrec (fun ws : List BitString => ws.getD i []) :=
    (Primrec.list_getD ([] : BitString)).comp Primrec.id (Primrec.const i)
  exact h.to_comp

private theorem suffixFramePair_computable
    (f g : List BitString → BitString)
    (hf : Computable f) (hg : Computable g) :
    Computable (fun ws => pairCode (f ws) (g ws)) :=
  Computable.comp (f := fun z : BitString × BitString => pairCode z.1 z.2)
    pairCode_computable (hf.pair hg)

private theorem suffixAdviceFrame_computable :
    Computable suffixAdviceFrame := by
  have hinner : Computable (fun ws : List BitString =>
      pairCode (ws.getD 1 []) (ws.getD 2 [])) :=
    suffixFramePair_computable _ _
      (suffixFrameField_computable 1) (suffixFrameField_computable 2)
  unfold suffixAdviceFrame
  exact suffixFramePair_computable _ _ (suffixFrameField_computable 0) hinner

/-- The full moving-chart description costs at most two bits per coarse
level plus a logarithmic scale allowance; the cost is of the three
framed fields, not the length of their nested pair code.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
theorem fw_suffix_advice_cost (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℕ) (x ell : PlanePoint),
      InUnitSquare x → InUnitSquare ell →
      (oracleComplexity A (fwSuffixAdvice k x ell) : ℝ) ≤
        2*(k : ℝ) + c*windowLog k := by
  obtain ⟨c, hc⟩ := oracleComplexity_framed_le_length_add_log A 3
    suffixAdviceFrame suffixAdviceFrame_computable
  refine ⟨21 + |c|, by positivity, ?_⟩
  intro k x ell hx hl
  let P := (FrostmanDyadic.coord k ell 0).toNat
  let J := (fwStrip k x ell+(2 : ℤ)^k).toNat
  have hp := coord_normalized_of_unit hl k 0
  have hj := shifted_strip_bound k x ell hx hl
  have hPcast : (P : ℤ) = FrostmanDyadic.coord k ell 0 :=
    Int.toNat_of_nonneg hp.1
  have hJcast : (J : ℤ) = fwStrip k x ell+(2 : ℤ)^k :=
    Int.toNat_of_nonneg hj.1
  have hP : P < 2^k := by
    have h := hp.2
    rw [← hPcast] at h
    exact_mod_cast h
  have hJ : J < 2^(k+1) := by
    have h := hj.2
    rw [← hJcast] at h
    exact_mod_cast h
  have hPlen : (natBits P).length ≤ k := by
    change P.bits.length ≤ k
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hP
  have hJlen : (natBits J).length ≤ k+1 := by
    change J.bits.length ≤ k+1
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hJ
  have hklen : ((natBits k).length : ℝ) ≤ windowLog k+1 := by
    have h : ((natBits k).length : ℝ) ≤
        Real.logb 2 ((k : ℝ)+1)+1 := length_bits_le_logb_add_one k
    have hm : Real.logb 2 ((k : ℝ)+1) ≤ windowLog k := by
      unfold windowLog
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      linarith
    linarith only [h, hm]
  let ws := [natBits k, natBits P, natBits J]
  let L := (ws.map List.length).sum
  have hL : L = (natBits k).length+(natBits P).length+(natBits J).length := by
    simp [L, ws, Nat.add_assoc]
  have hLnat : L ≤ 3*k+1 := by
    rw [hL]
    have h : (natBits k).length ≤ k := length_natBits_le k
    omega
  have hLreal : (L : ℝ) ≤ 2*(k : ℝ)+windowLog k+2 := by
    rw [hL]
    push_cast
    have h₀ : ((natBits P).length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hPlen
    have h₁ : ((natBits J).length : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hJlen
    linarith only [hklen, h₀, h₁]
  have hlog : Real.logb 2 ((L : ℝ)+2) ≤ 2+windowLog k := by
    calc
      _ ≤ Real.logb 2 (4*((k : ℝ)+2)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        exact_mod_cast (show L+2 ≤ 4*(k+2) by omega)
      _ = 2+windowLog k := by
        have hfour : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          norm_num
        rw [Real.logb_mul (by norm_num) (by positivity), hfour, windowLog]
  have h := hc ws (by simp [ws])
  have he : suffixAdviceFrame ws = fwSuffixAdvice k x ell := rfl
  rw [he] at h
  change (oracleComplexity A (fwSuffixAdvice k x ell) : ℝ) ≤
    (L : ℝ)+2*3*Real.logb 2 ((L : ℝ)+2)+c at h
  have hconst := mul_le_mul_of_nonneg_left (suffix_log_one_le k)
    (show 0 ≤ 14+|c| by positivity)
  linarith only [h, hLreal, hlog, hconst, le_abs_self c]

-- Read the scale and signed addresses of a word. The addresses of genuine
-- unit-square cells are nonnegative, which is essential for this decoder.
private def suffixWordLevel (w : BitString) : ℕ :=
  decodeBits (decodeFirst w)

private def suffixWordAddress (w : BitString) : DyadicCellCode :=
  fun i => (cellWordCoord w i : ℤ)

private theorem suffixWordLevel_spec (z : PlanePoint) (n : ℕ) :
    suffixWordLevel (fwWord z n) = n := by
  simp only [suffixWordLevel, fwWord, dyadicCellWord, decodeFirst_pairCode]
  exact decodeBits_natBits n

private theorem suffixWordAddress_spec (z : PlanePoint) (n : ℕ)
    (hz : InUnitSquare z) :
    suffixWordAddress (fwWord z n) = FrostmanDyadic.coord n z := by
  have hb (t : ℕ) : decodeBits (natBits t) = t := decodeBits_natBits t
  have hzero (w : BitString) :
      cellWordCoord w 0 = decodeBits (decodeFirst (decodeSecond w)) := by
    simp [cellWordCoord]
  have hone (w : BitString) :
      cellWordCoord w 1 = decodeBits (decodeSecond (decodeSecond w)) := by
    have hn : (1 : Fin 2) ≠ 0 := by decide
    simp only [cellWordCoord, hn, ite_false]
  funext i
  fin_cases i
  · change (cellWordCoord (fwWord z n) 0 : ℤ) = FrostmanDyadic.coord n z 0
    rw [hzero]
    simp only [fwWord, dyadicCellWord, decodeSecond_pairCode,
      decodeFirst_pairCode, hb]
    exact Int.toNat_of_nonneg (coord_normalized_of_unit hz n 0).1
  · change (cellWordCoord (fwWord z n) 1 : ℤ) = FrostmanDyadic.coord n z 1
    rw [hone]
    simp only [fwWord, dyadicCellWord, decodeSecond_pairCode, hb]
    exact Int.toNat_of_nonneg (coord_normalized_of_unit hz n 1).1

-- Two offsets in [-9,9] and one remainder in [0,4) are encoded
-- by a single integer smaller than 19*19*4.
private def suffixCorrectionCode (a b r : ℕ) : ℕ := a+19*b+361*r

private def chargedSuffixWord (w : BitString) (d : ℕ) : BitString :=
  pairCode w (natBits d)

private def suffixChartLevel (w : BitString) : ℕ :=
  decodeBits (decodeFirst (decodeFirst w))

private def suffixChartSlope (w : BitString) : ℤ :=
  (decodeBits (decodeFirst (decodeSecond (decodeFirst w))) : ℤ)

private def suffixChartStrip (w : BitString) : ℤ :=
  (decodeBits (decodeSecond (decodeSecond (decodeFirst w))) : ℤ) -
    (2 : ℤ)^suffixChartLevel w

private def suffixChartCorrection (w : BitString) : ℕ :=
  decodeBits (decodeSecond w)

private def suffixCorrectionZero (w : BitString) : ℤ :=
  (suffixChartCorrection w % 19 : ℕ) - (9 : ℤ)

private def suffixCorrectionOne (w : BitString) : ℤ :=
  (suffixChartCorrection w / 19 % 19 : ℕ) - (9 : ℤ)

private def suffixRemainder (w : BitString) : ℤ :=
  (suffixChartCorrection w / 361 : ℕ)

private theorem suffixChart_data (k : ℕ) (x ell : PlanePoint)
    (hx : InUnitSquare x) (hl : InUnitSquare ell) (d : ℕ) :
    let w := chargedSuffixWord (fwSuffixAdvice k x ell) d
    suffixChartLevel w = k ∧
    suffixChartSlope w = FrostmanDyadic.coord k ell 0 ∧
    suffixChartStrip w = fwStrip k x ell ∧ suffixChartCorrection w = d := by
  dsimp only
  have hJ := (shifted_strip_bound k x ell hx hl).1
  have hb (t : ℕ) : decodeBits (natBits t) = t := decodeBits_natBits t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [suffixChartLevel, chargedSuffixWord, fwSuffixAdvice,
      decodeFirst_pairCode, hb]
  · simp only [suffixChartSlope, chargedSuffixWord, fwSuffixAdvice, fwSlopeWord,
      decodeFirst_pairCode, decodeSecond_pairCode, hb]
    exact Int.toNat_of_nonneg (coord_normalized_of_unit hl k 0).1
  · simp only [suffixChartStrip, suffixChartLevel, chargedSuffixWord, fwSuffixAdvice,
      decodeFirst_pairCode, decodeSecond_pairCode, hb]
    rw [Int.toNat_of_nonneg hJ]
    ring
  · simp only [suffixChartCorrection, chargedSuffixWord, decodeSecond_pairCode, hb]

private theorem suffixCorrection_data (w : BitString) (a b r : ℕ)
    (ha : a < 19) (hb : b < 19)
    (hw : suffixChartCorrection w = suffixCorrectionCode a b r) :
    suffixCorrectionZero w = (a : ℤ)-9 ∧
    suffixCorrectionOne w = (b : ℤ)-9 ∧ suffixRemainder w = (r : ℤ) := by
  have h₀ : suffixCorrectionCode a b r % 19 = a := by
    unfold suffixCorrectionCode
    omega
  have h₁ : suffixCorrectionCode a b r / 19 % 19 = b := by
    unfold suffixCorrectionCode
    omega
  have h₂ : suffixCorrectionCode a b r / 361 = r := by
    unfold suffixCorrectionCode
    omega
  simp only [suffixCorrectionZero, suffixCorrectionOne, suffixRemainder,
    hw, h₀, h₁, h₂, and_self]

private theorem bounded_coordinate_correction {u v : ℤ} (h : |u-v| ≤ 9) :
    ∃ a : ℕ, a < 19 ∧ u = v+(a : ℤ)-9 := by
  have h' := abs_le.mp h
  let a := (u-v+9).toNat
  have ha : (a : ℤ) = u-v+9 := Int.toNat_of_nonneg (by omega)
  exact ⟨a, by omega, by omega⟩

private def suffixCorrectAddress (Q : DyadicCellCode) (w : BitString) :
    DyadicCellCode :=
  ![Q 0+suffixCorrectionZero w, Q 1+suffixCorrectionOne w]

private theorem suffixCorrectAddress_eq (Q T : DyadicCellCode) (w : BitString)
    (a b r : ℕ) (ha : a < 19) (hb : b < 19)
    (hw : suffixChartCorrection w = suffixCorrectionCode a b r)
    (h₀ : T 0 = Q 0+(a : ℤ)-9) (h₁ : T 1 = Q 1+(b : ℤ)-9) :
    suffixCorrectAddress Q w = T := by
  obtain ⟨he₀, he₁, _⟩ := suffixCorrection_data w a b r ha hb hw
  funext i
  fin_cases i
  · change Q 0+suffixCorrectionZero w = T 0
    rw [he₀]
    omega
  · change Q 1+suffixCorrectionOne w = T 1
    rw [he₁]
    omega

-- Computability of the signed arithmetic used by the chart. Division
-- here always has a nonnegative integer denominator; compute it as
-- the floor of the corresponding exact rational quotient.
private theorem suffix_cast {α : Type*} [Primcodable α] {f : α → ℕ}
    (hf : Computable f) : Computable (fun a => (f a : ℤ)) :=
  ComputableReals.primrec_natCastInt.to_comp.comp hf

private theorem suffix_add {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a+g a) :=
  Computable₂.comp ComputableReals.primrec_intAdd.to_comp hf hg

private theorem suffix_mul {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a*g a) :=
  Computable₂.comp ComputableReals.primrec_intMul.to_comp hf hg

private theorem suffix_sub {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a-g a) :=
  (suffix_add hf (suffix_mul (Computable.const (-1 : ℤ)) hg)).of_eq
    (fun _ => by ring)

private theorem suffix_pow {α : Type*} [Primcodable α] {f : α → ℕ}
    (hf : Computable f) : Computable (fun a => (2 : ℤ)^f a) :=
  (suffix_cast (Kolmogorov.comp_pow.comp hf)).of_eq
    (fun a => by push_cast; rfl)

private theorem suffix_int_rat :
    Computable (fun z : ℤ => (z : ℚ)) :=
  computable_of_num_den (N := fun z : ℤ => z) (D := fun _ => 1)
    Computable.id (Computable.const 1) (fun _ => one_pos) (fun z => by simp)

private theorem suffix_div {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) (hpos : ∀ a, 0 ≤ g a) :
    Computable (fun a => f a/g a) := by
  have h := Cholak.computable_ratFloor.comp
    (computable₂_ratMul.comp (suffix_int_rat.comp hf)
      (Cholak.computable_ratInv.comp (suffix_int_rat.comp hg)))
  refine h.of_eq (fun a => ?_)
  rw [← div_eq_mul_inv, Int.floor_div_cast_of_nonneg (hpos a), Int.floor_intCast]

private theorem suffixWordLevel_computable : Computable suffixWordLevel :=
  decodeBits_computable.comp decodeFirst_computable

private theorem suffixWordAddress_computable (i : Fin 2) :
    Computable (fun w => suffixWordAddress w i) := by
  apply suffix_cast
  change Computable (fun w : BitString => cellWordCoord w i)
  by_cases hi : i = 0
  · exact (decodeBits_computable.comp
      (decodeFirst_computable.comp decodeSecond_computable)).of_eq
        (fun w => by simp [cellWordCoord, hi])
  · exact (decodeBits_computable.comp
      (decodeSecond_computable.comp decodeSecond_computable)).of_eq
        (fun w => by simp [cellWordCoord, hi])

private theorem suffixChartLevel_computable : Computable suffixChartLevel :=
  decodeBits_computable.comp (decodeFirst_computable.comp decodeFirst_computable)

private theorem suffixChartSlope_computable : Computable suffixChartSlope :=
  suffix_cast (decodeBits_computable.comp
    (decodeFirst_computable.comp (decodeSecond_computable.comp decodeFirst_computable)))

private theorem suffixChartStrip_computable : Computable suffixChartStrip :=
  suffix_sub
    (suffix_cast (decodeBits_computable.comp
      (decodeSecond_computable.comp (decodeSecond_computable.comp decodeFirst_computable))))
    (suffix_pow suffixChartLevel_computable)

private theorem suffixChartCorrection_computable : Computable suffixChartCorrection :=
  decodeBits_computable.comp decodeSecond_computable

private theorem suffixCorrectionZero_computable : Computable suffixCorrectionZero :=
  suffix_sub (suffix_cast (Computable₂.comp Primrec.nat_mod.to_comp
    suffixChartCorrection_computable (Computable.const 19))) (Computable.const 9)

private theorem suffixCorrectionOne_computable : Computable suffixCorrectionOne :=
  suffix_sub (suffix_cast (Computable₂.comp Primrec.nat_mod.to_comp
    (Computable₂.comp Primrec.nat_div.to_comp suffixChartCorrection_computable
      (Computable.const 19)) (Computable.const 19))) (Computable.const 9)

private theorem suffixRemainder_computable : Computable suffixRemainder :=
  suffix_cast (Computable₂.comp Primrec.nat_div.to_comp
    suffixChartCorrection_computable (Computable.const 361))

private theorem suffix_address_word_computable {α : Type*} [Primcodable α]
    {m : α → ℕ} {Q : α → DyadicCellCode} (hm : Computable m)
    (h₀ : Computable (fun a => Q a 0)) (h₁ : Computable (fun a => Q a 1)) :
    Computable (fun a => dyadicCellWord (m a) (Q a)) := by
  have h0 := natBits_computable.comp (ComputableReals.primrec_intToNat.to_comp.comp h₀)
  have h1 := natBits_computable.comp (ComputableReals.primrec_intToNat.to_comp.comp h₁)
  exact (pairCode_computable.comp ((natBits_computable.comp hm).pair
    (pairCode_computable.comp (h0.pair h1)))).of_eq (fun _ => rfl)

private def suffixInversePointWord (u w : BitString) : BitString :=
  dyadicCellWord (suffixWordLevel u)
    (suffixCorrectAddress
      (fwSuffixInversePointApprox (suffixWordLevel u) (suffixChartLevel w)
        (suffixWordAddress u) (suffixChartSlope w) (suffixChartStrip w)) w)

private def suffixForwardPointWord (u w : BitString) : BitString :=
  dyadicCellWord (suffixWordLevel u-suffixChartLevel w)
    (suffixCorrectAddress
      (fwSuffixPointApprox (suffixWordLevel u) (suffixChartLevel w)
        (suffixWordAddress u) (suffixChartSlope w) (suffixChartStrip w)) w)

private def suffixForwardLineWord (u w : BitString) : BitString :=
  dyadicCellWord (suffixWordLevel u-suffixChartLevel w)
    (fwSuffixLineAddr (suffixWordLevel u) (suffixChartLevel w)
      (suffixWordAddress u) (suffixChartSlope w) (suffixChartStrip w))

private def suffixInverseLineWord (u w : BitString) : BitString :=
  let N := suffixWordLevel u
  let Y := suffixWordAddress u
  dyadicCellWord (suffixChartLevel w+N)
    ![Y 0+suffixChartSlope w*(2 : ℤ)^N,
      4*Y 1+suffixChartStrip w*(2 : ℤ)^N-(2 : ℤ)^(N+1)+suffixRemainder w]

private theorem suffixInversePointWord_computable : Computable₂ suffixInversePointWord := by
  let U : BitString × BitString → BitString := Prod.fst
  let W : BitString × BitString → BitString := Prod.snd
  have hu : Computable U := Computable.fst
  have hw : Computable W := Computable.snd
  have hj := suffixWordLevel_computable.comp hu
  have hk := suffixChartLevel_computable.comp hw
  have hy₀ := (suffixWordAddress_computable 0).comp hu
  have hy₁ := (suffixWordAddress_computable 1).comp hu
  have hp := suffixChartSlope_computable.comp hw
  have hs := suffixChartStrip_computable.comp hw
  change Computable (fun p : BitString × BitString => suffixInversePointWord p.1 p.2)
  unfold suffixInversePointWord
  apply suffix_address_word_computable hj
  · exact suffix_add (suffix_mul (Computable.const 4) hy₀)
      (suffixCorrectionZero_computable.comp hw)
  · exact suffix_add (suffix_div
      (suffix_add
        (suffix_add (suffix_mul (suffix_mul (Computable.const 4) hp) hy₀)
          (suffix_mul (Computable.const 4) hy₁))
        (suffix_mul (suffix_sub hs (Computable.const 2)) (suffix_pow hj)))
      (suffix_pow hk) (fun _ => by positivity))
      (suffixCorrectionOne_computable.comp hw)

private theorem suffixForwardPointWord_computable : Computable₂ suffixForwardPointWord := by
  let U : BitString × BitString → BitString := Prod.fst
  let W : BitString × BitString → BitString := Prod.snd
  have hu : Computable U := Computable.fst
  have hw : Computable W := Computable.snd
  have hn := suffixWordLevel_computable.comp hu
  have hk := suffixChartLevel_computable.comp hw
  have hx₀ := (suffixWordAddress_computable 0).comp hu
  have hx₁ := (suffixWordAddress_computable 1).comp hu
  have hp := suffixChartSlope_computable.comp hw
  have hs := suffixChartStrip_computable.comp hw
  have hden := suffix_pow (Computable₂.comp Primrec.nat_add.to_comp hk (Computable.const 2))
  have hn1 := Computable₂.comp Primrec.nat_add.to_comp hn (Computable.const 1)
  change Computable (fun p : BitString × BitString => suffixForwardPointWord p.1 p.2)
  unfold suffixForwardPointWord
  apply suffix_address_word_computable (Computable₂.comp Primrec.nat_sub.to_comp hn hk)
  · exact suffix_add (suffix_div hx₀ hden (fun _ => by positivity))
      (suffixCorrectionZero_computable.comp hw)
  · exact suffix_add (suffix_div
      (suffix_add (suffix_sub (suffix_sub (suffix_mul (suffix_pow hk) hx₁)
        (suffix_mul hp hx₀)) (suffix_mul hs (suffix_pow hn))) (suffix_pow hn1))
      hden (fun _ => by positivity)) (suffixCorrectionOne_computable.comp hw)

private theorem suffixForwardLineWord_computable : Computable₂ suffixForwardLineWord := by
  let U : BitString × BitString → BitString := Prod.fst
  let W : BitString × BitString → BitString := Prod.snd
  have hu : Computable U := Computable.fst
  have hw : Computable W := Computable.snd
  have hn := suffixWordLevel_computable.comp hu
  have hk := suffixChartLevel_computable.comp hw
  have hN := Computable₂.comp Primrec.nat_sub.to_comp hn hk
  have hN1 := Computable₂.comp Primrec.nat_add.to_comp hN (Computable.const 1)
  have hx₀ := (suffixWordAddress_computable 0).comp hu
  have hx₁ := (suffixWordAddress_computable 1).comp hu
  have hp := suffixChartSlope_computable.comp hw
  have hs := suffixChartStrip_computable.comp hw
  change Computable (fun p : BitString × BitString => suffixForwardLineWord p.1 p.2)
  unfold suffixForwardLineWord
  apply suffix_address_word_computable hN
  · exact suffix_sub hx₀ (suffix_mul hp (suffix_pow hN))
  · exact suffix_div (suffix_add (suffix_sub hx₁ (suffix_mul hs (suffix_pow hN)))
      (suffix_pow hN1)) (Computable.const 4) (fun _ => by norm_num)

private theorem suffixInverseLineWord_computable : Computable₂ suffixInverseLineWord := by
  let U : BitString × BitString → BitString := Prod.fst
  let W : BitString × BitString → BitString := Prod.snd
  have hu : Computable U := Computable.fst
  have hw : Computable W := Computable.snd
  have hN := suffixWordLevel_computable.comp hu
  have hk := suffixChartLevel_computable.comp hw
  have hN1 := Computable₂.comp Primrec.nat_add.to_comp hN (Computable.const 1)
  have hy₀ := (suffixWordAddress_computable 0).comp hu
  have hy₁ := (suffixWordAddress_computable 1).comp hu
  have hp := suffixChartSlope_computable.comp hw
  have hs := suffixChartStrip_computable.comp hw
  change Computable (fun p : BitString × BitString => suffixInverseLineWord p.1 p.2)
  unfold suffixInverseLineWord
  dsimp only
  apply suffix_address_word_computable (Computable₂.comp Primrec.nat_add.to_comp hk hN)
  · exact suffix_add hy₀ (suffix_mul hp (suffix_pow hN))
  · exact suffix_add (suffix_sub
      (suffix_add (suffix_mul (Computable.const 4) hy₁) (suffix_mul hs (suffix_pow hN)))
      (suffix_pow hN1)) (suffixRemainder_computable.comp hw)

-- The four finite-word evaluations. No exact real comparisons are
-- performed by the decoders; their small corrections are chosen in proofs.
private theorem suffixInversePointWord_spec (j k : ℕ) (x ell : PlanePoint)
    (hx : InUnitSquare x) (hl : InUnitSquare ell)
    (hy : InUnitSquare (fwSuffixPoint k x ell)) :
    ∃ d : ℕ, d < 1444 ∧
      suffixInversePointWord (fwWord (fwSuffixPoint k x ell) j)
        (chargedSuffixWord (fwSuffixAdvice k x ell) d) = fwWord x j := by
  let Q := fwSuffixInversePointApprox j k
    (FrostmanDyadic.coord j (fwSuffixPoint k x ell))
    (FrostmanDyadic.coord k ell 0) (fwStrip k x ell)
  have h := fw_suffix_inverse_point_offset j k x ell hx hl
  obtain ⟨a, ha, he₀⟩ := bounded_coordinate_correction (h 0)
  obtain ⟨b, hb, he₁⟩ := bounded_coordinate_correction (h 1)
  let d := suffixCorrectionCode a b 0
  have hd : d < 1444 := by dsimp [d, suffixCorrectionCode]; omega
  obtain ⟨hK, hP, hJ, hD⟩ := suffixChart_data k x ell hx hl d
  refine ⟨d, hd, ?_⟩
  unfold suffixInversePointWord
  rw [suffixWordLevel_spec, suffixWordAddress_spec _ _ hy, hK, hP, hJ]
  have hc := suffixCorrectAddress_eq Q (FrostmanDyadic.coord j x)
    (chargedSuffixWord (fwSuffixAdvice k x ell) d) a b 0 ha hb hD he₀ he₁
  change dyadicCellWord j (suffixCorrectAddress Q _) = fwWord x j
  rw [hc]
  rfl

private theorem suffixForwardLineWord_spec (n k : ℕ) (hk : k ≤ n)
    (x ell : PlanePoint) (hx : InUnitSquare x) (hl : InUnitSquare ell)
    (d : ℕ) :
    suffixForwardLineWord (fwWord ell n)
      (chargedSuffixWord (fwSuffixAdvice k x ell) d) =
        fwWord (fwSuffixLine k x ell) (n-k) := by
  obtain ⟨hK, hP, hJ, _⟩ := suffixChart_data k x ell hx hl d
  have h := (fw_suffix_line_addresses n k hk x ell hx hl).1
  unfold suffixForwardLineWord
  rw [suffixWordLevel_spec, suffixWordAddress_spec _ _ hl, hK, hP, hJ, ← h]
  rfl

-- Assemble a two-coordinate address without asking congruence tactics
-- to normalize cell-word encodings or real floors.
private theorem suffix_address_pair_eq (Q : DyadicCellCode) (u v : ℤ)
    (hu : u = Q 0) (hv : v = Q 1) :
    (![u,v] : DyadicCellCode) = Q := by
  funext i
  fin_cases i
  · exact hu
  · exact hv

private theorem suffix_inverse_line_address (n k : ℕ) (ell y : PlanePoint)
    (P J r : ℤ)
    (hs : FrostmanDyadic.coord (n-k) y 0 =
      FrostmanDyadic.coord n ell 0-P*(2 : ℤ)^(n-k))
    (hr : FrostmanDyadic.coord n ell 1 =
      4*FrostmanDyadic.coord (n-k) y 1+J*(2 : ℤ)^(n-k)-
        (2 : ℤ)^(n-k+1)+r) :
    (![FrostmanDyadic.coord (n-k) y 0+P*(2 : ℤ)^(n-k),
      4*FrostmanDyadic.coord (n-k) y 1+J*(2 : ℤ)^(n-k)-
        (2 : ℤ)^(n-k+1)+r] : DyadicCellCode) =
      FrostmanDyadic.coord n ell := by
  have hu : FrostmanDyadic.coord (n-k) y 0+P*(2 : ℤ)^(n-k) =
      FrostmanDyadic.coord n ell 0 := by
    rw [hs]
    abel
  exact suffix_address_pair_eq _ _ _ hu hr.symm

private theorem suffixConditionalWords_spec (n k : ℕ) (hk : k ≤ n)
    (x ell : PlanePoint) (hx : InUnitSquare x) (hl : InUnitSquare ell)
    (hL : InUnitSquare (fwSuffixLine k x ell)) :
    ∃ d : ℕ, d < 1444 ∧
      suffixForwardPointWord (fwWord x n)
        (chargedSuffixWord (fwSuffixAdvice k x ell) d) =
          fwWord (fwSuffixPoint k x ell) (n-k) ∧
      suffixInverseLineWord (fwWord (fwSuffixLine k x ell) (n-k))
        (chargedSuffixWord (fwSuffixAdvice k x ell) d) = fwWord ell n := by
  let Q := fwSuffixPointApprox n k (FrostmanDyadic.coord n x)
    (FrostmanDyadic.coord k ell 0) (fwStrip k x ell)
  let T := FrostmanDyadic.coord (n-k) (fwSuffixPoint k x ell)
  have h := (fw_suffix_strip_and_point_offsets n k hk x ell hx hl).2
  have hbnd (i : Fin 2) : |T i-Q i| ≤ 9 := (h i).trans (by norm_num)
  obtain ⟨a, ha, he₀⟩ := bounded_coordinate_correction (hbnd 0)
  obtain ⟨b, hb, he₁⟩ := bounded_coordinate_correction (hbnd 1)
  obtain ⟨haddr, r, hr₀, hr₁, hr⟩ := fw_suffix_line_addresses n k hk x ell hx hl
  let R := r.toNat
  have hR : (R : ℤ) = r := Int.toNat_of_nonneg hr₀
  let d := suffixCorrectionCode a b R
  have hd : d < 1444 := by dsimp [d, suffixCorrectionCode]; omega
  obtain ⟨hK, hP, hJ, hD⟩ := suffixChart_data k x ell hx hl d
  have hrem := (suffixCorrection_data
    (chargedSuffixWord (fwSuffixAdvice k x ell) d) a b R ha hb hD).2.2
  refine ⟨d, hd, ?_, ?_⟩
  · unfold suffixForwardPointWord
    rw [suffixWordLevel_spec, suffixWordAddress_spec _ _ hx, hK, hP, hJ]
    have hc := suffixCorrectAddress_eq Q T
      (chargedSuffixWord (fwSuffixAdvice k x ell) d) a b R ha hb hD he₀ he₁
    change dyadicCellWord (n-k) (suffixCorrectAddress Q _) = fwWord _ _
    rw [hc]
    rfl
  · unfold suffixInverseLineWord
    dsimp only
    rw [suffixWordLevel_spec, suffixWordAddress_spec _ _ hL,
      hK, hP, hJ, hrem, hR, show k+(n-k) = n by omega]
    have hs : FrostmanDyadic.coord (n-k) (fwSuffixLine k x ell) 0 =
        FrostmanDyadic.coord n ell 0 -
          FrostmanDyadic.coord k ell 0*(2 : ℤ)^(n-k) := congrFun haddr 0
    have hvec := suffix_inverse_line_address n k ell (fwSuffixLine k x ell)
      (FrostmanDyadic.coord k ell 0) (fwStrip k x ell) r hs hr
    have hword := congrArg (dyadicCellWord n) hvec
    exact hword

-- A bounded correction increases the complexity of the charged chart
-- description by a constant, independently of the chart word.
private theorem chargedSuffixWord_cost (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w : BitString, ∀ d : ℕ, d < 1444 →
      (oracleComplexity A (chargedSuffixWord w d) : ℝ) ≤
        (oracleComplexity A w : ℝ)+c := by
  obtain ⟨c, hc⟩ := oracle_string_chain_in_context A
  obtain ⟨b, hb⟩ := oraclePrefixComplexityNat_le_length_add_log A
  let C : ℝ := |c|+|b|+1444+2*Real.logb 2 1445
  have hlog₀ : 0 ≤ Real.logb 2 (1445 : ℝ) :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  refine ⟨C, by dsimp [C]; linarith [abs_nonneg c, abs_nonneg b], ?_⟩
  intro w d hd
  have hlen : (natBits d).length ≤ d := length_natBits_le d
  have hlenR : ((natBits d).length : ℝ) ≤ 1444 := by
    exact_mod_cast (show (natBits d).length ≤ 1444 by omega)
  have hlog : Real.logb 2 (((natBits d).length : ℝ)+1) ≤
      Real.logb 2 1445 := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have h := (hc [] w (natBits d)).1
  have hlit := hb (natBits d) (pairCode [] w)
  change (oracleComplexity A (chargedSuffixWord w d) : ℝ) ≤
    (oracleComplexity A w : ℝ)+
      (oraclePrefixComplexityNat A (natBits d) (pairCode [] w) : ℝ)+c at h
  dsimp only [C]
  linarith only [h, hlit, hlog, hlenR, le_abs_self b, le_abs_self c]

-- First simulate the suffix conditional program in the transformed
-- context, then change its output in the same extended context, then
-- remove the finite advice. The original condition is never described.
private theorem charged_suffix_simulation (A : Set ℕ)
    (G : BitString → BitString) (hG : Computable G)
    (F : BitString → BitString → BitString) (hF : Computable₂ F) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (u q w : BitString) (d : ℕ), d < 1444 →
      (oraclePrefixComplexityNat A (F u (pairCode q (chargedSuffixWord w d))) q : ℝ) ≤
      (oraclePrefixComplexityNat A u (G (pairCode q (chargedSuffixWord w d))) : ℝ)+
        (oracleComplexity A w : ℝ)+c := by
  obtain ⟨cI, hI⟩ := oracle_condition_map_le A G hG
  obtain ⟨cO, hO⟩ := oracle_output_condition_map_le A F hF
  obtain ⟨cR, hR⟩ := oracle_conditional_remove_short_info A
  obtain ⟨cD, hD₀, hD⟩ := chargedSuffixWord_cost A
  refine ⟨(cI : ℝ)+(cO : ℝ)+(cR : ℝ)+cD, by positivity, ?_⟩
  intro u q w d hd
  let τ := chargedSuffixWord w d
  have hi := hI u (pairCode q τ)
  have ho := hO u (pairCode q τ)
  have hr := hR (F u (pairCode q τ)) q τ
  have hnat :
      oraclePrefixComplexityNat A (F u (pairCode q τ)) q ≤
        oraclePrefixComplexityNat A u (G (pairCode q τ))+
          oracleComplexity A τ+cI+cO+cR := by omega
  have hreal :
      (oraclePrefixComplexityNat A (F u (pairCode q τ)) q : ℝ) ≤
        (oraclePrefixComplexityNat A u (G (pairCode q τ)) : ℝ)+
          (oracleComplexity A τ : ℝ)+(cI : ℝ)+(cO : ℝ)+(cR : ℝ) := by
    exact_mod_cast hnat
  have hcost := hD w d hd
  change (oracleComplexity A τ : ℝ) ≤ (oracleComplexity A w : ℝ)+cD at hcost
  linarith only [hreal, hcost]

private theorem suffix_output_context_computable
    (F : BitString → BitString → BitString) (hF : Computable₂ F) :
    Computable₂ (fun u w => F u (decodeSecond w)) :=
  Computable₂.comp hF Computable.fst (decodeSecond_computable.comp Computable.snd)

private theorem suffix_input_context_computable :
    Computable (fun w => suffixForwardPointWord (decodeFirst w) (decodeSecond w)) :=
  Computable₂.comp suffixForwardPointWord_computable decodeFirst_computable
    decodeSecond_computable

private theorem suffix_absorb_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {k n : ℕ} (hk : k ≤ n) :
    a*windowLog k+b ≤ (a+b)*windowLog n := by
  have h₀ := mul_le_mul_of_nonneg_left (windowLog_mono hk) ha
  have h₁ := mul_le_mul_of_nonneg_left (suffix_log_one_le n) hb
  linarith only [h₀, h₁]

/-- At each suffix precision j the original point cell is described by
the transformed point cell, the full charged chart data and a bounded
coordinate correction. Csörnyei–Stull, arXiv:2508.18228v4,
Theorem 3.7, (14). -/
theorem fw_suffix_inverse_point_cost (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n k j : ℕ) (x ell : PlanePoint),
      k ≤ n → j ≤ n-k →
      InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0*x 0+ell 1 →
      fwK A x j ≤ fwK A (fwSuffixPoint k x ell) j +
        2*(k : ℝ)+c*windowLog n := by
  obtain ⟨a, ha, hA⟩ := fw_suffix_advice_cost A
  obtain ⟨b, hb, hB⟩ := charged_suffix_simulation A
    (fun _ => ([] : BitString)) (Computable.const [])
    (fun u w => suffixInversePointWord u (decodeSecond w))
    (suffix_output_context_computable _ suffixInversePointWord_computable)
  refine ⟨a+b, by positivity, ?_⟩
  intro n k j x ell hk hj hx hl hi
  have hy := (fw_suffix_chart_unit k x ell hx hl hi).1
  obtain ⟨d, hd, he⟩ := suffixInversePointWord_spec j k x ell hx hl hy
  have h := hB (fwWord (fwSuffixPoint k x ell) j) []
    (fwSuffixAdvice k x ell) d hd
  simp only [decodeSecond_pairCode, he] at h
  change fwK A x j ≤ fwK A (fwSuffixPoint k x ell) j+
    (oracleComplexity A (fwSuffixAdvice k x ell) : ℝ)+b at h
  have hcost := hA k x ell hx hl
  have habs := suffix_absorb_cost ha hb (show k ≤ k+j by omega)
  have hmono := mul_le_mul_of_nonneg_left
    (windowLog_mono (show k+j ≤ n by omega)) (show 0 ≤ a+b by positivity)
  linarith only [h, hcost, habs, hmono]

/-- Moving to the line suffix chart increases unconditional line complexity
by at most the charged coarse description plus a logarithmic allowance.
In the reverse conditional comparison, the original point word and the
same finite charged data determine the new condition up to bounded
correction; inversion of the output needs only the intercept remainder.
These two bounds give a total gain loss of at most four bits per coarse
level plus logarithmic terms. Csörnyei–Stull, arXiv:2508.18228v4,
Theorem 3.7, (14). -/
theorem fw_suffix_line_gain_transfer (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n k : ℕ) (x ell : PlanePoint),
      k ≤ n → InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0*x 0+ell 1 →
      fwK A (fwSuffixLine k x ell) (n-k) ≤
        fwK A ell n + 2*(k : ℝ)+c*windowLog n ∧
      fwC A ell x n n ≤
        fwC A (fwSuffixLine k x ell) (fwSuffixPoint k x ell) (n-k) (n-k) +
          2*(k : ℝ)+c*windowLog n := by
  obtain ⟨a, ha, hA⟩ := fw_suffix_advice_cost A
  obtain ⟨b, hb, hB⟩ := charged_suffix_simulation A
    (fun _ => ([] : BitString)) (Computable.const [])
    (fun u w => suffixForwardLineWord u (decodeSecond w))
    (suffix_output_context_computable _ suffixForwardLineWord_computable)
  obtain ⟨e, he, hE⟩ := charged_suffix_simulation A
    (fun w => suffixForwardPointWord (decodeFirst w) (decodeSecond w))
    suffix_input_context_computable
    (fun u w => suffixInverseLineWord u (decodeSecond w))
    (suffix_output_context_computable _ suffixInverseLineWord_computable)
  refine ⟨a+b+e, by positivity, ?_⟩
  intro n k x ell hk hx hl hi
  have hcost := hA k x ell hx hl
  have hL := (fw_suffix_chart_unit k x ell hx hl hi).2.1
  have h₁ := hB (fwWord ell n) [] (fwSuffixAdvice k x ell) 0 (by decide)
  simp only [decodeSecond_pairCode, suffixForwardLineWord_spec n k hk x ell hx hl 0] at h₁
  change fwK A (fwSuffixLine k x ell) (n-k) ≤ fwK A ell n+
    (oracleComplexity A (fwSuffixAdvice k x ell) : ℝ)+b at h₁
  obtain ⟨d, hd, hp, hline⟩ := suffixConditionalWords_spec n k hk x ell hx hl hL
  have h₂ := hE (fwWord (fwSuffixLine k x ell) (n-k)) (fwWord x n)
    (fwSuffixAdvice k x ell) d hd
  simp only [decodeFirst_pairCode, decodeSecond_pairCode, hp, hline] at h₂
  change fwC A ell x n n ≤
    fwC A (fwSuffixLine k x ell) (fwSuffixPoint k x ell) (n-k) (n-k)+
      (oracleComplexity A (fwSuffixAdvice k x ell) : ℝ)+e at h₂
  have hsum : 0 ≤ b+e := by positivity
  have habs := suffix_absorb_cost ha hsum hk
  constructor
  · linarith only [h₁, hcost, habs, he]
  · linarith only [h₂, hcost, habs, hb]

end
end Kolmogorov.PointToSet
