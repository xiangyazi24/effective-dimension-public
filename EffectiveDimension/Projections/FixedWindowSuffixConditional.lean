/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowSuffixChart
import EffectiveDimension.Projections.FixedWindowWords
import EffectiveDimension.Euclidean.ConditionalInputMap
import EffectiveDimension.Euclidean.ConditionalOutputMap

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

private theorem windowLog_ge_one (n : ℕ) : 1 ≤ windowLog n := by
  unfold windowLog
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem cell_coord_computable (i : Fin 2) :
    Computable (fun w : BitString => cellWordCoord w i) := by
  by_cases hi : i = 0
  · exact (decodeBits_computable.comp
        (decodeFirst_computable.comp decodeSecond_computable)).of_eq
      (fun w => by simp [cellWordCoord, hi])
  · exact (decodeBits_computable.comp
        (decodeSecond_computable.comp decodeSecond_computable)).of_eq
      (fun w => by simp [cellWordCoord, hi])

private theorem word_coord_zero (z : PlanePoint) (m : ℕ) :
    cellWordCoord (fwWord z m) 0 = (FrostmanDyadic.coord m z 0).toNat := by
  have hproj (w : BitString) :
      cellWordCoord w 0 = decodeBits (decodeFirst (decodeSecond w)) := by
    simp [cellWordCoord]
  have hdecode (v : ℕ) : decodeBits (natBits v) = v := decodeBits_natBits v
  simp only [hproj, fwWord, dyadicCellWord, decodeSecond_pairCode,
    decodeFirst_pairCode, hdecode]

private theorem word_coord_one (z : PlanePoint) (m : ℕ) :
    cellWordCoord (fwWord z m) 1 = (FrostmanDyadic.coord m z 1).toNat := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hdecode (v : ℕ) : decodeBits (natBits v) = v := decodeBits_natBits v
  simp only [cellWordCoord, hne, ite_false, fwWord, dyadicCellWord,
    decodeSecond_pairCode, hdecode]

private theorem word_scale (z : PlanePoint) (m : ℕ) :
    decodeBits (decodeFirst (fwWord z m)) = m := by
  simp only [fwWord, dyadicCellWord, decodeFirst_pairCode]
  exact decodeBits_natBits m

private theorem coord_toNat_lt (z : PlanePoint) (hz : InUnitSquare z)
    (m : ℕ) (i : Fin 2) :
    (FrostmanDyadic.coord m z i).toNat < 2^m := by
  have h := coord_normalized_of_unit hz m i
  have h' : ((FrostmanDyadic.coord m z i).toNat : ℤ) <
      ((2^m : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg h.1]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.2
  exact_mod_cast h'

private theorem signed_sub_computable {α : Type*} [Primcodable α]
    {f g : α → ℤ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a - g a) := by
  have hn : Computable (fun a => (-1 : ℤ) * g a) :=
    Computable₂.comp ComputableReals.primrec_intMul.to_comp
      (Computable.const (-1 : ℤ)) hg
  exact (Computable₂.comp ComputableReals.primrec_intAdd.to_comp hf hn).of_eq
    (fun a => by ring)

private theorem signed_pow_computable {α : Type*} [Primcodable α]
    {e : α → ℕ} (he : Computable e) :
    Computable (fun a => (2 : ℤ)^(e a)) := by
  exact (ComputableReals.primrec_natCastInt.to_comp.comp
      (Kolmogorov.comp_pow.comp he)).of_eq
    (fun a => by simp only [Nat.cast_pow, Nat.cast_ofNat])

private theorem signed_div_pow_computable {α : Type*} [Primcodable α]
    {f : α → ℤ} {e : α → ℕ} (hf : Computable f) (he : Computable e) :
    Computable (fun a => f a / (2 : ℤ)^(e a)) := by
  have hd : Computable (fun a => (2 : ℕ)^(e a)) :=
    Kolmogorov.comp_pow.comp he
  have hr : Computable (fun a => (f a : ℚ) / ((2^(e a) : ℕ) : ℚ)) :=
    computable_of_num_den hf hd (fun _ => by positivity) (fun _ => rfl)
  exact (Cholak.computable_ratFloor.comp hr).of_eq (fun a => by
    rw [Rat.floor_intCast_div_natCast]
    simp only [Nat.cast_pow, Nat.cast_ofNat])

-- The header has mixed radices 5, 9, 9 for the three signed corrections.
-- The fine scale is already present in the point word. All intermediate
-- cell and strip arithmetic is signed. Reduction modulo the target grid
-- width makes the decoder total into the normalized cell catalogue,
-- including on malformed inputs or incorrect correction headers.
private def suffixPointDecoder (r : ℕ) (q : BitString) : BitString :=
  let w := decodeFirst q
  let n := decodeBits (decodeFirst w)
  let k := r / 405
  let X : DyadicCellCode :=
    ![(cellWordCoord w 0 : ℤ), (cellWordCoord w 1 : ℤ)]
  let P : ℤ := decodeBits (decodeSecond q)
  let J := fwStripApprox n k X P + ((r / 81 % 5 : ℕ) : ℤ) - 2
  let Y := fwSuffixPointApprox n k X P J
  let a := (Y 0 + ((r / 9 % 9 : ℕ) : ℤ) - 4).toNat % 2^(n-k)
  let b := (Y 1 + ((r % 9 : ℕ) : ℤ) - 4).toNat % 2^(n-k)
  pairCode (natBits (n-k)) (pairCode (natBits a) (natBits b))

private theorem suffixPointDecoder_computable :
    Computable₂ suffixPointDecoder := by
  change Computable (fun t : ℕ × BitString => suffixPointDecoder t.1 t.2)
  have hr : Computable (@Prod.fst ℕ BitString) := Computable.fst
  have hq : Computable (@Prod.snd ℕ BitString) := Computable.snd
  have hw := decodeFirst_computable.comp hq
  have hn := decodeBits_computable.comp (decodeFirst_computable.comp hw)
  have hk := Computable₂.comp Primrec.nat_div.to_comp hr (Computable.const 405)
  have hN := Computable₂.comp Primrec.nat_sub.to_comp hn hk
  have hk₂ := Computable₂.comp Primrec.nat_add.to_comp hk (Computable.const 2)
  have hn₁ := Computable₂.comp Primrec.nat_add.to_comp hn (Computable.const 1)
  have hu := ComputableReals.primrec_natCastInt.to_comp.comp
    ((cell_coord_computable 0).comp hw)
  have hv := ComputableReals.primrec_natCastInt.to_comp.comp
    ((cell_coord_computable 1).comp hw)
  have hP := ComputableReals.primrec_natCastInt.to_comp.comp
    (decodeBits_computable.comp (decodeSecond_computable.comp hq))
  have hδ := ComputableReals.primrec_natCastInt.to_comp.comp
    (Computable₂.comp Primrec.nat_mod.to_comp
      (Computable₂.comp Primrec.nat_div.to_comp hr (Computable.const 81))
      (Computable.const 5))
  have hε₀ := ComputableReals.primrec_natCastInt.to_comp.comp
    (Computable₂.comp Primrec.nat_mod.to_comp
      (Computable₂.comp Primrec.nat_div.to_comp hr (Computable.const 9))
      (Computable.const 9))
  have hε₁ := ComputableReals.primrec_natCastInt.to_comp.comp
    (Computable₂.comp Primrec.nat_mod.to_comp hr (Computable.const 9))
  have hnum := signed_sub_computable
    (Computable₂.comp ComputableReals.primrec_intMul.to_comp
      (signed_pow_computable hk) hv)
    (Computable₂.comp ComputableReals.primrec_intMul.to_comp hP hu)
  have hstrip := signed_div_pow_computable hnum hn
  have hJ := signed_sub_computable
    (Computable₂.comp ComputableReals.primrec_intAdd.to_comp hstrip hδ)
    (Computable.const (2 : ℤ))
  have hY₀ := signed_div_pow_computable hu hk₂
  have hvert := Computable₂.comp ComputableReals.primrec_intAdd.to_comp
    (signed_sub_computable hnum
      (Computable₂.comp ComputableReals.primrec_intMul.to_comp hJ
        (signed_pow_computable hn)))
    (signed_pow_computable hn₁)
  have hY₁ := signed_div_pow_computable hvert hk₂
  have ha := ComputableReals.primrec_intToNat.to_comp.comp
    (signed_sub_computable
      (Computable₂.comp ComputableReals.primrec_intAdd.to_comp hY₀ hε₀)
      (Computable.const (4 : ℤ)))
  have hb := ComputableReals.primrec_intToNat.to_comp.comp
    (signed_sub_computable
      (Computable₂.comp ComputableReals.primrec_intAdd.to_comp hY₁ hε₁)
      (Computable.const (4 : ℤ)))
  have hwidth := Kolmogorov.comp_pow.comp hN
  have hA := Computable₂.comp Primrec.nat_mod.to_comp ha hwidth
  have hB := Computable₂.comp Primrec.nat_mod.to_comp hb hwidth
  have hcoords := pairCode_computable.comp
    ((natBits_computable.comp hA).pair (natBits_computable.comp hB))
  exact (pairCode_computable.comp
    ((natBits_computable.comp hN).pair hcoords)).of_eq (fun _ => rfl)

private theorem suffixPointDecoder_spec (n k : ℕ) (x ell : PlanePoint)
    (hk : k ≤ n) (hx : InUnitSquare x) (hl : InUnitSquare ell)
    (hi : x 1 = ell 0*x 0+ell 1) :
    ∃ r : ℕ, r < 405*(k+1) ∧
      suffixPointDecoder r (pairCode (fwWord x n) (fwSlopeWord ell k)) =
        fwWord (fwSuffixPoint k x ell) (n-k) := by
  let X := FrostmanDyadic.coord n x
  let P := FrostmanDyadic.coord k ell 0
  let J := fwStrip k x ell
  let Y := FrostmanDyadic.coord (n-k) (fwSuffixPoint k x ell)
  obtain ⟨hs, hp⟩ := fw_suffix_strip_and_point_offsets n k hk x ell hx hl
  change |J-fwStripApprox n k X P| ≤ (2 : ℤ) at hs
  have hp₀ := hp 0
  have hp₁ := hp 1
  change |Y 0-fwSuffixPointApprox n k X P J 0| ≤ (4 : ℤ) at hp₀
  change |Y 1-fwSuffixPointApprox n k X P J 1| ≤ (4 : ℤ) at hp₁
  rw [abs_le] at hs hp₀ hp₁
  let d := (J-fwStripApprox n k X P+2).toNat
  let a := (Y 0-fwSuffixPointApprox n k X P J 0+4).toNat
  let b := (Y 1-fwSuffixPointApprox n k X P J 1+4).toNat
  have hd : (d : ℤ) = J-fwStripApprox n k X P+2 :=
    Int.toNat_of_nonneg (by omega)
  have ha : (a : ℤ) = Y 0-fwSuffixPointApprox n k X P J 0+4 :=
    Int.toNat_of_nonneg (by omega)
  have hb : (b : ℤ) = Y 1-fwSuffixPointApprox n k X P J 1+4 :=
    Int.toNat_of_nonneg (by omega)
  have hdlt : d < 5 := by omega
  have halt : a < 9 := by omega
  have hblt : b < 9 := by omega
  have hJ : fwStripApprox n k X P + (d : ℤ)-2 = J := by omega
  have hY₀ : fwSuffixPointApprox n k X P J 0 + (a : ℤ)-4 = Y 0 := by
    omega
  have hY₁ : fwSuffixPointApprox n k X P J 1 + (b : ℤ)-4 = Y 1 := by
    omega
  let r := 405*k+81*d+9*a+b
  have hkcode : r / 405 = k := by dsimp only [r]; omega
  have hdcode : r / 81 % 5 = d := by dsimp only [r]; omega
  have hacode : r / 9 % 9 = a := by dsimp only [r]; omega
  have hbcode : r % 9 = b := by dsimp only [r]; omega
  have hX₀ : (cellWordCoord (fwWord x n) 0 : ℤ) = X 0 := by
    rw [word_coord_zero]
    exact Int.toNat_of_nonneg (coord_normalized_of_unit hx n 0).1
  have hX₁ : (cellWordCoord (fwWord x n) 1 : ℤ) = X 1 := by
    rw [word_coord_one]
    exact Int.toNat_of_nonneg (coord_normalized_of_unit hx n 1).1
  have hXword : (![ (cellWordCoord (fwWord x n) 0 : ℤ),
      (cellWordCoord (fwWord x n) 1 : ℤ)] : DyadicCellCode) = X := by
    funext i
    fin_cases i
    · exact hX₀
    · exact hX₁
  have hPword : (decodeBits (fwSlopeWord ell k) : ℤ) = P := by
    have hdecode (v : ℕ) : decodeBits (natBits v) = v := decodeBits_natBits v
    simp only [fwSlopeWord, hdecode]
    exact Int.toNat_of_nonneg (coord_normalized_of_unit hl k 0).1
  have hchart := fw_suffix_chart_unit k x ell hx hl hi
  have hbound₀ : (Y 0).toNat < 2^(n-k) :=
    coord_toNat_lt _ hchart.1 (n-k) 0
  have hbound₁ : (Y 1).toNat < 2^(n-k) :=
    coord_toNat_lt _ hchart.1 (n-k) 1
  refine ⟨r, by dsimp only [r]; omega, ?_⟩
  simp only [suffixPointDecoder, decodeFirst_pairCode, decodeSecond_pairCode,
    word_scale, hkcode, hdcode, hacode, hbcode]
  rw [hXword, hPword, hJ, hY₀, hY₁,
    Nat.mod_eq_of_lt hbound₀, Nat.mod_eq_of_lt hbound₁]; rfl

/-- Given the fine point word and the coarse slope numeral, the normalized
suffix-chart point word at resolution n-k has conditional complexity
O(log(n+2)), uniformly in k and the incident pair. Only a scale and three
bounded corrections are coded; the signed strip is reconstructed, not
sent in full. Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14),
conditional suffix reconstruction in the replacement proof. -/
theorem fw_suffix_condition_cost (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n k : ℕ) (x ell : PlanePoint),
      k ≤ n → InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0*x 0+ell 1 →
      (oraclePrefixComplexityNat A
        (fwWord (fwSuffixPoint k x ell) (n-k))
        (pairCode (fwWord x n) (fwSlopeWord ell k)) : ℝ) ≤
        c*windowLog n := by
  have hdecoder : Computable₂
      (fun u q : BitString => suffixPointDecoder (decodeBits u) q) :=
    Computable₂.comp suffixPointDecoder_computable
      (decodeBits_computable.comp Computable.fst) Computable.snd
  obtain ⟨C, hMap⟩ := oracle_output_condition_map_le A
    (fun u q => suffixPointDecoder (decodeBits u) q) hdecoder
  obtain ⟨d, hIgnore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨e, hNat⟩ := oracleNatComplexity_log_bound A
  let D : ℝ := (C : ℝ) + (d : ℝ) + max e 0 + 18
  have hD : 0 ≤ D := by
    dsimp only [D]
    have h₁ : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith only [h₁, h₂, le_max_right e 0]
  refine ⟨D+2, by linarith only [hD], ?_⟩
  intro n k x ell hk hx hl hi
  obtain ⟨r, hr, hrec⟩ := suffixPointDecoder_spec n k x ell hk hx hl hi
  let q := pairCode (fwWord x n) (fwSlopeWord ell k)
  have hm := hMap (natBits r) q
  change oraclePrefixComplexityNat A
      (suffixPointDecoder (decodeBits (natBits r)) q) q ≤
    oraclePrefixComplexityNat A (natBits r) q + C at hm
  have hdecode : decodeBits (natBits r) = r := decodeBits_natBits r
  have hrecq : suffixPointDecoder r q = fwWord (fwSuffixPoint k x ell) (n-k) :=
    hrec
  rw [hdecode, hrecq] at hm
  have hmR : (oraclePrefixComplexityNat A
      (fwWord (fwSuffixPoint k x ell) (n-k)) q : ℝ) ≤
    (oraclePrefixComplexityNat A (natBits r) q : ℝ) + (C : ℝ) := by
    exact_mod_cast hm
  have hIgnoreNat := hIgnore (natBits r) q
  change oraclePrefixComplexityNat A (natBits r) q ≤
    oracleNatComplexity A r + d at hIgnoreNat
  have hIgnoreR : (oraclePrefixComplexityNat A (natBits r) q : ℝ) ≤
      (oracleNatComplexity A r : ℝ) + (d : ℝ) := by
    exact_mod_cast hIgnoreNat
  have hArg : (r : ℝ)+1 ≤ 512*((n : ℝ)+2) := by
    exact_mod_cast (show r+1 ≤ 512*(n+2) by omega)
  have hLog : Real.logb 2 ((r : ℝ)+1) ≤ 9+windowLog n := by
    calc
      _ ≤ Real.logb 2 (512*((n : ℝ)+2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hArg
      _ = 9+windowLog n := by
        have h512 : Real.logb 2 (512 : ℝ) = 9 := by
          rw [show (512 : ℝ) = (2 : ℝ)^9 by norm_num,
            Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          norm_num
        rw [Real.logb_mul (by norm_num) (by positivity), h512, windowLog]
  have hDcost : D ≤ D*windowLog n := by
    calc
      D = D*1 := by ring
      _ ≤ D*windowLog n :=
        mul_le_mul_of_nonneg_left (windowLog_ge_one n) hD
  have hsum : (D+2)*windowLog n = D*windowLog n+2*windowLog n := by ring
  change (oraclePrefixComplexityNat A
    (fwWord (fwSuffixPoint k x ell) (n-k)) q : ℝ) ≤ (D+2)*windowLog n
  dsimp only [D] at hDcost hsum ⊢
  linarith only [hmR, hIgnoreR, hNat r, hLog, le_max_left e 0, hDcost, hsum]

-- The old slope numerator consists of the known coarse numerator shifted
-- by j places, followed by the slope coordinate of the suffix line cell.
private def suffixSlopeDecoder (j : ℕ) (l q : BitString) : BitString :=
  natBits (2^j * decodeBits (decodeSecond q) + cellWordCoord l 0)

private theorem suffixSlopeDecoder_computable :
    Computable (fun t : (ℕ × BitString) × BitString =>
      suffixSlopeDecoder t.1.1 t.1.2 t.2) := by
  have hj : Computable (fun t : (ℕ × BitString) × BitString => t.1.1) :=
    Computable.fst.comp Computable.fst
  have hl : Computable (fun t : (ℕ × BitString) × BitString => t.1.2) :=
    Computable.snd.comp Computable.fst
  have hq : Computable (@Prod.snd (ℕ × BitString) BitString) :=
    Computable.snd
  have hp := decodeBits_computable.comp (decodeSecond_computable.comp hq)
  have hs := (cell_coord_computable 0).comp hl
  have hmul := Computable₂.comp Primrec.nat_mul.to_comp
    (Kolmogorov.comp_pow.comp hj) hp
  have hsum := Computable₂.comp Primrec.nat_add.to_comp hmul hs
  exact (natBits_computable.comp hsum).of_eq (fun _ => rfl)

private theorem suffixSlopeDecoder_spec (j k : ℕ) (x ell : PlanePoint)
    (q : BitString) (hx : InUnitSquare x) (hl : InUnitSquare ell)
    (hi : x 1 = ell 0*x 0+ell 1) :
    suffixSlopeDecoder j (fwWord (fwSuffixLine k x ell) j)
      (pairCode q (fwSlopeWord ell k)) = fwSlopeWord ell (k+j) := by
  let P := FrostmanDyadic.coord k ell 0
  let S := FrostmanDyadic.coord j (fwSuffixLine k x ell) 0
  let O := FrostmanDyadic.coord (k+j) ell 0
  have hchart := fw_suffix_chart_unit k x ell hx hl hi
  have hP : 0 ≤ P := (coord_normalized_of_unit hl k 0).1
  have hS : 0 ≤ S := (coord_normalized_of_unit hchart.2.1 j 0).1
  have hcast : ((2^j * P.toNat + S.toNat : ℕ) : ℤ) = O := by
    push_cast
    rw [Int.toNat_of_nonneg hP, Int.toNat_of_nonneg hS]
    change (2 : ℤ)^j * FrostmanDyadic.coord k ell 0 +
      FrostmanDyadic.coord j (fwSuffixLine k x ell) 0 =
        FrostmanDyadic.coord (k+j) ell 0
    rw [fw_suffix_slope_address]
    ring
  have hNat : 2^j * P.toNat + S.toNat = O.toNat := by
    simpa only [Int.toNat_natCast] using congrArg Int.toNat hcast
  have hdecode (v : ℕ) : decodeBits (natBits v) = v := decodeBits_natBits v
  simp only [suffixSlopeDecoder, decodeSecond_pairCode, fwSlopeWord,
    hdecode, word_coord_zero]
  exact congrArg natBits hNat

/-- Concatenating the coarse slope description with the conditional
suffix-line description recovers the original longer slope prefix.
The intervening suffix point reconstruction and the precision header
cost only O(log(n+2)), with a constant depending on the fixed oracle,
not on k. Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14);
this is the conditional chain used for the all-scale suffix rate. -/
theorem fw_suffix_conditional_chain (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n k j : ℕ) (x ell : PlanePoint),
      k ≤ n → j ≤ n-k →
      InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0*x 0+ell 1 →
      fwSlopeC A ell x (k+j) n ≤
        fwSlopeC A ell x k n +
          fwC A (fwSuffixLine k x ell) (fwSuffixPoint k x ell) j (n-k) +
          c*windowLog n := by
  obtain ⟨a, ha, hCost⟩ := fw_suffix_condition_cost A
  obtain ⟨b, hStage⟩ := oracle_two_stage_condition_map_le A
    (fun w => decodeSecond (decodeFirst w))
    (decodeSecond_computable.comp decodeFirst_computable)
  obtain ⟨d, hOuter⟩ := oracle_two_stage_condition_map_le A
    decodeFirst decodeFirst_computable
  obtain ⟨e, he, hMap⟩ := oracle_output_parameter_condition_map_le A
    suffixSlopeDecoder suffixSlopeDecoder_computable
  let D : ℝ := (b : ℝ) + (d : ℝ) + 2*(oracleComplexity A [] : ℝ) + e
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  refine ⟨a+2+D, by linarith only [ha, hD], ?_⟩
  intro n k j x ell hk hj hx hl hi
  let q := fwWord x n
  let p := fwSlopeWord ell k
  let y := fwWord (fwSuffixPoint k x ell) (n-k)
  let l := fwWord (fwSuffixLine k x ell) j
  let w := fwSlopeWord ell (k+j)
  have hcond : (oraclePrefixComplexityNat A y (pairCode q p) : ℝ) ≤
      a*windowLog n := hCost n k x ell hk hx hl hi
  have hsNat := hStage l (pairCode q p) y []
  simp only [decodeFirst_pairCode, decodeSecond_pairCode] at hsNat
  have hs : (oraclePrefixComplexityNat A l (pairCode q p) : ℝ) ≤
      (oraclePrefixComplexityNat A y (pairCode q p) : ℝ) +
        (oraclePrefixComplexityNat A l y : ℝ) +
        (oracleComplexity A [] : ℝ) + (b : ℝ) := by
    exact_mod_cast hsNat
  have hrec : suffixSlopeDecoder j l (pairCode q p) = w :=
    suffixSlopeDecoder_spec j k x ell q hx hl hi
  have hm := hMap j l (pairCode q p)
  rw [hrec] at hm
  change (oraclePrefixComplexityNat A w (pairCode q p) : ℝ) ≤
    (oraclePrefixComplexityNat A l (pairCode q p) : ℝ) +
      2*windowLog j+e at hm
  have hoNat := hOuter w q p []
  simp only [decodeFirst_pairCode] at hoNat
  have ho : (oraclePrefixComplexityNat A w q : ℝ) ≤
      (oraclePrefixComplexityNat A p q : ℝ) +
        (oraclePrefixComplexityNat A w (pairCode q p) : ℝ) +
        (oracleComplexity A [] : ℝ) + (d : ℝ) := by
    exact_mod_cast hoNat
  have hmono := windowLog_mono (show j ≤ n by omega)
  have hDcost : D ≤ D*windowLog n := by
    calc
      D = D*1 := by ring
      _ ≤ D*windowLog n :=
        mul_le_mul_of_nonneg_left (windowLog_ge_one n) hD
  have hsum : (a+2+D)*windowLog n =
      a*windowLog n+2*windowLog n+D*windowLog n := by ring
  change (oraclePrefixComplexityNat A w q : ℝ) ≤
    (oraclePrefixComplexityNat A p q : ℝ) +
      (oraclePrefixComplexityNat A l y : ℝ) + (a+2+D)*windowLog n
  dsimp only [D] at hDcost hsum ⊢
  linarith only [hcond, hs, hm, ho, hmono, hDcost, hsum]

end
end Kolmogorov.PointToSet
