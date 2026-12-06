/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageGeometry
import EffectiveDimension.Distance.FiedlerStullFixedLengthCoding
import EffectiveDimension.Distance.FiedlerStullDecoderComplexity

/-!
# Upper bounds for the marker stage

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. Given the stage number and a
rational vector `q` within `1.05 · 2^(-L)` of the fine centre `R`, the decoders recover
the coarse centre and the marker level, hence the block length `2J`. A program that is a
bit string of exactly that length, split into the two free coordinates, outputs `R`. So the
conditional complexity of `R` given `q` is at most `2J + 2 log₂ (n + 1) + C`, with `C`
independent of the stage. The unconditional complexity of `R` is at most that of the
coarse centre plus `2J + 2 log₂ (L + 1) + C`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

noncomputable section

/-- The natural number coded by a list of bits, least significant bit first. -/
def bitsVal (l : List Bool) : ℕ := l.foldr (fun b acc => b.toNat + 2 * acc) 0

/-- Every number below `2^J` is the value of a list of `J` bits. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem exists_bits (J i : ℕ) (hi : i < 2 ^ J) :
    ∃ l : List Bool, l.length = J ∧ bitsVal l = i := by
  induction J generalizing i with
  | zero => exact ⟨[], rfl, by simp at hi; simp [bitsVal, hi]⟩
  | succ J ih =>
    obtain ⟨l, hl, hv⟩ := ih (i / 2) (by rw [pow_succ] at hi; omega)
    refine ⟨decide (i % 2 = 1) :: l, by simp [hl], ?_⟩
    have h : bitsVal (decide (i % 2 = 1) :: l) = (decide (i % 2 = 1)).toNat + 2 * bitsVal l := rfl
    rw [h, hv]
    by_cases hb : i % 2 = 1 <;> simp [hb] <;> omega

private theorem primrec_boolToNat : Primrec Bool.toNat := by
  have h : Primrec (fun b : Bool => cond b 1 0) :=
    Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)
  exact h.of_eq (fun b => by cases b <;> rfl)

/-- The value of a list of bits is primitive recursive. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem primrec_bitsVal : Primrec bitsVal := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => p.1.toNat + 2 * p.2) :=
    Primrec.nat_add.comp (primrec_boolToNat.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hstep

/-- The code of a rational plane vector. -/
def ratVecCode (v : Fin 2 → ℚ) : ℕ :=
  @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) v

/-- The code of a rational plane vector is computable. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem computable_ratVecCode : Computable ratVecCode := Computable.encode

/-- The vector with the code of `v` is `v`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem stageVec_ratVecCode (v : Fin 2 → ℚ) : stageVec (ratVecCode v) = v := by
  simp [stageVec, ratVecCode]

private theorem computable_inv2pow : Computable (fun k : ℕ => (2 : ℚ)⁻¹ ^ k) := by
  refine computable_of_num_den (N := fun _ => (1 : ℤ)) (D := fun k => 2 ^ k)
    (Computable.const 1) (Primrec₂.unpaired'.1 Nat.Primrec.pow |>.comp (Primrec.const 2)
      Primrec.id).to_comp (fun k => by positivity) (fun k => ?_)
  simp [inv_pow]

private theorem computable_of_coords' {α : Type*} [Primcodable α] {f : α → Fin 2 → ℚ}
    (hf : ∀ j : Fin 2, Computable (fun a => f a j)) : Computable f := by
  have hv : Computable (fun a : α => List.Vector.ofFn (fun j : Fin 2 => f a j)) :=
    Computable.vector_ofFn hf
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun a => by
    funext j
    simp only [List.Vector.get_ofFn])

/-- The fine centre is computable in its arguments. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem computable_fineCentre {α : Type*} [Primcodable α] {P : α → Fin 2 → ℚ}
    {L i j : α → ℕ} (hP : Computable P) (hL : Computable L) (hi : Computable i)
    (hj : Computable j) : Computable (fun a => fineCentre (P a) (L a) (i a) (j a)) := by
  have hh : Computable (fun a => stageGridLevel (L a)) :=
    primrec_stageGridLevel.to_comp.comp hL
  have hP0 : Computable (fun a => P a 0) :=
    Computable.fin_app.comp hP (Computable.const 0)
  have hP1 : Computable (fun a => P a 1) :=
    Computable.fin_app.comp hP (Computable.const 1)
  have hw : Computable (fun a => (2 : ℚ)⁻¹ ^ L a) := computable_inv2pow.comp hL
  have hwh : Computable (fun a => (2 : ℚ)⁻¹ ^ stageGridLevel (L a)) :=
    computable_inv2pow.comp hh
  have hic : Computable (fun a => ((i a : ℕ) : ℚ)) := computable_nat_to_rat.comp hi
  have hjc : Computable (fun a => ((j a : ℕ) : ℚ)) := computable_nat_to_rat.comp hj
  refine computable_of_coords' (fun t => ?_)
  fin_cases t
  · have h0 : Computable (fun a => P a 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ L a +
        ((i a : ℕ) : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel (L a)) := by
      have h6 : Computable (fun a => 11 / 8 * (2 : ℚ)⁻¹ ^ L a) :=
        Computable₂.comp computable₂_ratMul (Computable.const (11 / 8 : ℚ)) hw
      have h7 : Computable (fun a => P a 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ L a) :=
        Computable₂.comp computable₂_ratAdd hP0 h6
      have h8 : Computable (fun a => ((i a : ℕ) : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel (L a)) :=
        Computable₂.comp computable₂_ratMul hic hwh
      exact Computable₂.comp computable₂_ratAdd h7 h8
    exact h0.of_eq (fun a => by simp [fineCentre])
  · have h1 : Computable (fun a => P a 1 +
        ((j a : ℕ) : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel (L a)) := by
      have h8 : Computable (fun a => ((j a : ℕ) : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel (L a)) :=
        Computable₂.comp computable₂_ratMul hjc hwh
      exact Computable₂.comp computable₂_ratAdd hP1 h8
    exact h1.of_eq (fun a => by simp [fineCentre])

/-- The advice carried by a condition string `⟨q, α⟩`. -/
private def condStage (y : BitString) : ℕ := decodeBits (decodeSecond y)

/-- The rational vector index carried by a condition string `⟨q, α⟩`. -/
private def condVec (y : BitString) : ℕ := decodeBits (decodeFirst y)

private def condLevel (y : BitString) : ℕ := decodeLevel (condStage y) (condVec y)

private def condLength (y : BitString) : ℕ := 2 * stageWidth (condLevel y)

private def condOutput (p y : BitString) : BitString :=
  natBits (ratVecCode (fineCentre (decodeCoarse (condStage y) (condVec y)) (condLevel y)
    (bitsVal (p.take (stageWidth (condLevel y)))) (bitsVal (p.drop (stageWidth (condLevel y))))))

private theorem computable_condStage : Computable condStage :=
  decodeBits_computable.comp decodeSecond_computable

private theorem computable_condVec : Computable condVec :=
  decodeBits_computable.comp decodeFirst_computable

private theorem computable_condLevel : Computable condLevel := by
  have h := computable_decodeLevel.comp (computable_condStage.pair computable_condVec)
  exact h

private theorem computable_condLength : Computable condLength := by
  have h := (Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_stageWidth.comp Primrec.id)).to_comp.comp computable_condLevel
  exact h

private theorem computable_condCoarse : Computable (fun pr : BitString × BitString =>
    decodeCoarse (condStage pr.2) (condVec pr.2)) := by
  have hy : Computable (fun pr : BitString × BitString => pr.2) := Computable.snd
  have hcs : Computable (fun pr : BitString × BitString => condStage pr.2) :=
    computable_condStage.comp hy
  have hcv : Computable (fun pr : BitString × BitString => condVec pr.2) :=
    computable_condVec.comp hy
  have h := computable_decodeCoarse.comp (hcs.pair hcv)
  exact h

private theorem computable_condLevelPair : Computable (fun pr : BitString × BitString =>
    condLevel pr.2) :=
  computable_condLevel.comp Computable.snd

private theorem computable_condWidth : Computable (fun pr : BitString × BitString =>
    stageWidth (condLevel pr.2)) :=
  primrec_stageWidth.to_comp.comp computable_condLevelPair

private theorem computable_condFirst : Computable (fun pr : BitString × BitString =>
    bitsVal (pr.1.take (stageWidth (condLevel pr.2)))) := by
  have htake : Computable (fun pr : BitString × BitString =>
      pr.1.take (stageWidth (condLevel pr.2))) :=
    Computable₂.comp (Primrec.list_take (α := Bool)).to_comp computable_condWidth Computable.fst
  have h := primrec_bitsVal.to_comp.comp htake
  exact h

private theorem computable_condSecond : Computable (fun pr : BitString × BitString =>
    bitsVal (pr.1.drop (stageWidth (condLevel pr.2)))) := by
  have hdrop : Computable (fun pr : BitString × BitString =>
      pr.1.drop (stageWidth (condLevel pr.2))) :=
    Computable₂.comp (Primrec.list_drop (α := Bool)).to_comp computable_condWidth Computable.fst
  have h := primrec_bitsVal.to_comp.comp hdrop
  exact h

private theorem computable_condCentre : Computable (fun pr : BitString × BitString =>
    fineCentre (decodeCoarse (condStage pr.2) (condVec pr.2)) (condLevel pr.2)
      (bitsVal (pr.1.take (stageWidth (condLevel pr.2))))
      (bitsVal (pr.1.drop (stageWidth (condLevel pr.2))))) :=
  computable_fineCentre computable_condCoarse computable_condLevelPair
    computable_condFirst computable_condSecond

private theorem computable_condOutput :
    Computable (fun pr : BitString × BitString => condOutput pr.1 pr.2) := by
  have hc := computable_ratVecCode.comp computable_condCentre
  have h := natBits_computable.comp hc
  exact h

/-- Advice `4 n + a` with `a < 4` costs at most `2 log₂ (n + 1) + 4` more than `n`. -/
theorem logb_advice_le (n a : ℕ) (ha : a < 4) :
    Real.logb 2 (((4 * n + a : ℕ) : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) + 1) + 2 := by
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]
    simp [Real.logb_self_eq_one]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((4 * n + a : ℕ) : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) := by
    have : ((a : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : a ≤ 3)
    push_cast; linarith
  calc Real.logb 2 (((4 * n + a : ℕ) : ℝ) + 1) ≤ Real.logb 2 (4 * ((n : ℝ) + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    _ = Real.logb 2 4 + Real.logb 2 ((n : ℝ) + 1) := Real.logb_mul (by norm_num) hn.ne'
    _ = Real.logb 2 ((n : ℝ) + 1) + 2 := by rw [h4]; ring

/-- The conditional complexity of the fine centre given any rational vector close to it is
at most the block length plus `2 log₂ (n + 1)` plus a constant that depends only on the
oracle. Fiedler–Stull (2309.11701), Lemma 28, strict saturation. -/
theorem stage_conditional_upper (A : Set ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (c : StageCentre n) (q : ℕ),
      (∀ t, |stageVec q t - c.R t| < 21 / 20 * (2 : ℚ)⁻¹ ^ c.L) →
      (oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) (natBits q) : ℝ) ≤
        2 * stageWidth c.L + 2 * Real.logb 2 ((n : ℝ) + 1) + C := by
  obtain ⟨c1, hc1⟩ := oracle_fixed_length_le A (t := condLength) (g := condOutput)
    computable_condLength computable_condOutput
  obtain ⟨c2, hc2⟩ := oracle_conditional_remove_short_info A
  obtain ⟨c3, hc3⟩ := oracleNatComplexity_log_bound A
  refine ⟨(c1 : ℝ) + c2 + c3 + 4, fun n c q hq => ?_⟩
  obtain ⟨a, ha, hcoarse, hlevel⟩ := decode_stage_spec c q hq
  obtain ⟨l1, hl1, hv1⟩ := exists_bits (stageWidth c.L) c.i c.hi
  obtain ⟨l2, hl2, hv2⟩ := exists_bits (stageWidth c.L) c.j c.hj
  let y : BitString := pairCode (natBits q) (natBits (4 * n + a))
  have hyq : condVec y = q := by
    show decodeBits (decodeFirst (pairCode (natBits q) (natBits (4 * n + a)))) = q
    rw [decodeFirst_pairCode]; exact decodeBits_natBits q
  have hyn : condStage y = 4 * n + a := by
    show decodeBits (decodeSecond (pairCode (natBits q) (natBits (4 * n + a)))) = 4 * n + a
    rw [decodeSecond_pairCode]; exact decodeBits_natBits _
  have hyl : condLevel y = c.L := by
    unfold condLevel; rw [hyq, hyn]; exact hlevel
  have hlen : (l1 ++ l2).length = condLength y := by
    unfold condLength; rw [hyl]; simp [hl1, hl2]; omega
  have hout : condOutput (l1 ++ l2) y = natBits (ratVecCode c.R) := by
    unfold condOutput
    rw [hyq, hyn, hyl, hcoarse, List.take_left' hl1, List.drop_left' hl1, hv1, hv2]
    rfl
  have h1 := hc1 y (l1 ++ l2) hlen
  rw [hout] at h1
  have h2 := hc2 (natBits (ratVecCode c.R)) (natBits q) (natBits (4 * n + a))
  have h3 := hc3 (4 * n + a)
  have h4 := logb_advice_le n a ha
  have h1' : (oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) y : ℝ) ≤
      2 * stageWidth c.L + c1 := by
    have : (l1 ++ l2).length = 2 * stageWidth c.L := by simp [hl1, hl2]; omega
    have h1r : oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) y ≤
        2 * stageWidth c.L + c1 := by omega
    exact_mod_cast h1r
  have h2' : (oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) (natBits q) : ℝ) ≤
      (oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) y : ℝ) +
        (oracleNatComplexity A (4 * n + a) : ℝ) + c2 := by
    have h2r : oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) (natBits q) ≤
        oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) y +
          oracleNatComplexity A (4 * n + a) + c2 := h2
    exact_mod_cast h2r
  linarith

/-- The pair `(code of P, L)` carried by a context string `⟨[], w⟩`. -/
private def ctxPair (y : BitString) : ℕ × ℕ := Nat.unpair (decodeBits (decodeSecond y))

private def ctxLevel (y : BitString) : ℕ := (ctxPair y).2

private def ctxLength (y : BitString) : ℕ := 2 * stageWidth (ctxLevel y)

private def ctxOutput (p y : BitString) : BitString :=
  natBits (ratVecCode (fineCentre (stageVec (ctxPair y).1) (ctxLevel y)
    (bitsVal (p.take (stageWidth (ctxLevel y)))) (bitsVal (p.drop (stageWidth (ctxLevel y))))))

private theorem computable_ctxPair : Computable ctxPair :=
  Primrec.unpair.to_comp.comp (decodeBits_computable.comp decodeSecond_computable)

private theorem computable_ctxLevel : Computable ctxLevel :=
  Computable.snd.comp computable_ctxPair

private theorem computable_ctxLength : Computable ctxLength := by
  have h := (Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_stageWidth.comp Primrec.id)).to_comp.comp computable_ctxLevel
  exact h

private theorem computable_ctxVec : Computable (fun pr : BitString × BitString =>
    stageVec (ctxPair pr.2).1) :=
  computable_stageVec.comp (Computable.fst.comp (computable_ctxPair.comp Computable.snd))

private theorem computable_ctxLevelPair : Computable (fun pr : BitString × BitString =>
    ctxLevel pr.2) :=
  computable_ctxLevel.comp Computable.snd

private theorem computable_ctxWidth : Computable (fun pr : BitString × BitString =>
    stageWidth (ctxLevel pr.2)) :=
  primrec_stageWidth.to_comp.comp computable_ctxLevelPair

private theorem computable_ctxFirst : Computable (fun pr : BitString × BitString =>
    bitsVal (pr.1.take (stageWidth (ctxLevel pr.2)))) := by
  have htake : Computable (fun pr : BitString × BitString =>
      pr.1.take (stageWidth (ctxLevel pr.2))) :=
    Computable₂.comp (Primrec.list_take (α := Bool)).to_comp computable_ctxWidth Computable.fst
  have h := primrec_bitsVal.to_comp.comp htake
  exact h

private theorem computable_ctxSecond : Computable (fun pr : BitString × BitString =>
    bitsVal (pr.1.drop (stageWidth (ctxLevel pr.2)))) := by
  have hdrop : Computable (fun pr : BitString × BitString =>
      pr.1.drop (stageWidth (ctxLevel pr.2))) :=
    Computable₂.comp (Primrec.list_drop (α := Bool)).to_comp computable_ctxWidth Computable.fst
  have h := primrec_bitsVal.to_comp.comp hdrop
  exact h

private theorem computable_ctxCentre : Computable (fun pr : BitString × BitString =>
    fineCentre (stageVec (ctxPair pr.2).1) (ctxLevel pr.2)
      (bitsVal (pr.1.take (stageWidth (ctxLevel pr.2))))
      (bitsVal (pr.1.drop (stageWidth (ctxLevel pr.2))))) :=
  computable_fineCentre computable_ctxVec computable_ctxLevelPair
    computable_ctxFirst computable_ctxSecond

private theorem computable_ctxOutput :
    Computable (fun pr : BitString × BitString => ctxOutput pr.1 pr.2) := by
  have hc := computable_ratVecCode.comp computable_ctxCentre
  have h := natBits_computable.comp hc
  exact h

private theorem computable_nat_pair : Computable (fun p : ℕ × ℕ => Nat.pair p.2 p.1) :=
  (Primrec₂.natPair.comp Primrec.snd Primrec.fst).to_comp

/-- The complexity of the fine centre is at most that of the coarse centre plus the block
length `2J` plus `2 log₂ (L + 1)` plus a constant that depends only on the oracle.
Fiedler–Stull (2309.11701), Lemma 28, strict saturation. -/
theorem stage_plain_complexity_upper (A : Set ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (c : StageCentre n),
      (oracleNatComplexity A (ratVecCode c.R) : ℝ) ≤
        oracleNatComplexity A (ratVecCode c.P) + 2 * stageWidth c.L +
          2 * Real.logb 2 ((c.L : ℝ) + 1) + C := by
  obtain ⟨c1, hc1⟩ := oracle_fixed_length_le A (t := ctxLength) (g := ctxOutput)
    computable_ctxLength computable_ctxOutput
  obtain ⟨c2, hc2⟩ := oracle_conditional_remove_short_info A
  obtain ⟨c3, hc3⟩ := oracleNatComplexity_log_bound A
  obtain ⟨c4, hc4⟩ := exists_decoded_complexity_le A
    (Φ := fun p : ℕ × ℕ => Nat.pair p.2 p.1) computable_nat_pair
  refine ⟨(c1 : ℝ) + c2 + c3 + c4, fun n c => ?_⟩
  obtain ⟨l1, hl1, hv1⟩ := exists_bits (stageWidth c.L) c.i c.hi
  obtain ⟨l2, hl2, hv2⟩ := exists_bits (stageWidth c.L) c.j c.hj
  let w : ℕ := Nat.pair (ratVecCode c.P) c.L
  let y : BitString := pairCode [] (natBits w)
  have hpair : ctxPair y = (ratVecCode c.P, c.L) := by
    show Nat.unpair (decodeBits (decodeSecond (pairCode [] (natBits w)))) = _
    rw [decodeSecond_pairCode]
    rw [show decodeBits (natBits w) = w from decodeBits_natBits w]
    exact Nat.unpair_pair _ _
  have hlen : (l1 ++ l2).length = ctxLength y := by
    unfold ctxLength ctxLevel; rw [hpair]; simp [hl1, hl2]; omega
  have hout : ctxOutput (l1 ++ l2) y = natBits (ratVecCode c.R) := by
    unfold ctxOutput ctxLevel
    rw [hpair]
    simp only []
    rw [List.take_left' hl1, List.drop_left' hl1, hv1, hv2, stageVec_ratVecCode]
    rfl
  have h1 := hc1 y (l1 ++ l2) hlen
  rw [hout] at h1
  have h2 := hc2 (natBits (ratVecCode c.R)) [] (natBits w)
  have h3 := hc3 c.L
  have h4 := hc4 c.L (ratVecCode c.P)
  have h5 := hc3 c.L
  have hlenv : (l1 ++ l2).length = 2 * stageWidth c.L := by simp [hl1, hl2]; omega
  have h1r : (oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) y : ℝ) ≤
      2 * stageWidth c.L + c1 := by
    have : oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) y ≤
        2 * stageWidth c.L + c1 := by omega
    exact_mod_cast this
  have h2r : (oracleNatComplexity A (ratVecCode c.R) : ℝ) ≤
      (oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) y : ℝ) +
        (oracleNatComplexity A w : ℝ) + c2 := by
    have : oracleNatComplexity A (ratVecCode c.R) ≤
        oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) y +
          oracleNatComplexity A w + c2 := h2
    exact_mod_cast this
  have h4r : (oracleNatComplexity A w : ℝ) ≤ (oracleNatComplexity A (ratVecCode c.P) : ℝ) +
      (oracleNatComplexity A c.L : ℝ) + c4 := by
    have : oracleNatComplexity A w ≤ oracleNatComplexity A (ratVecCode c.P) +
        oracleNatComplexity A c.L + c4 := h4
    exact_mod_cast this
  linarith

end

end Kolmogorov.PointToSet
