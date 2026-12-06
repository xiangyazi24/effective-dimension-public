/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.Precision
import KolmogorovMathlib.Foundation.NatEncoding

/-!
# Uniform composition with a finite description

Lutz–Stull, arXiv:1612.00143, Lemma 6. An oracle program can be followed by
an ordinary partial computation with finite advice. The compiler works for one
universal machine, with an overhead independent of the observation oracle.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private def readLiteralAdvice (w : BitString) : Option (BitString × BitString) :=
  let a := decodeFirst w
  let p := decodeSecond w
  let k := decodeBits a
  if w = pairCode a p ∧ k ≤ p.length then some (p.take k, p.drop k) else none

private theorem primrec_readLiteralAdvice : Primrec readLiteralAdvice := by
  have ha := CodedFiniteDistribution.decodeFirst_primrec
  have hp := CodedFiniteDistribution.decodeSecond_primrec
  have hk := primrec_decodeBits.comp ha
  have hpair := CodedFiniteDistribution.pairCode_primrec.comp ha hp
  have hEq := Primrec.eq.decide.comp Primrec.id hpair
  have hle := Primrec.nat_le.decide.comp hk (Primrec.list_length.comp hp)
  have hargs := (Primrec.list_take.comp hk hp).pair (Primrec.list_drop.comp hk hp)
  exact (Primrec.cond (Primrec.and.comp hEq hle)
    (Primrec.option_some.comp hargs) (Primrec.const none)).of_eq
      (fun w => by simp [readLiteralAdvice])

private def literalAdviceProgram (a p : BitString) : BitString :=
  pairCode (natBits a.length) (a ++ p)

private theorem readLiteralAdvice_program (a p : BitString) :
    readLiteralAdvice (literalAdviceProgram a p) = some (a, p) := by
  have hbits : decodeBits (natBits a.length) = a.length := decodeBits_natBits a.length
  simp [readLiteralAdvice, literalAdviceProgram, decodeFirst_pairCode, decodeSecond_pairCode, hbits]

private theorem readLiteralAdvice_spec {w a p : BitString}
    (h : readLiteralAdvice w = some (a, p)) :
    ∃ k : BitString, w = pairCode k (a ++ p) ∧ decodeBits k = a.length := by
  dsimp only [readLiteralAdvice] at h
  split_ifs at h with hgood
  let k := decodeFirst w
  let v := decodeSecond w
  have hparts : (v.take (decodeBits k), v.drop (decodeBits k)) = (a, p) :=
    Option.some.inj h
  have htake := congrArg Prod.fst hparts
  have hdrop := congrArg Prod.snd hparts
  change v.take (decodeBits k) = a at htake
  change v.drop (decodeBits k) = p at hdrop
  refine ⟨k, ?_, ?_⟩
  · rw [← htake, ← hdrop, List.take_append_drop]
    exact hgood.1
  · rw [← htake, List.length_take, min_eq_left hgood.2]

private theorem readLiteralAdvice_append {w w' a p a' p' t : BitString}
    (h : readLiteralAdvice w = some (a, p))
    (h' : readLiteralAdvice w' = some (a', p')) (ht : w ++ t = w') :
    a = a' ∧ p ++ t = p' := by
  obtain ⟨k, hk, hlen⟩ := readLiteralAdvice_spec h
  obtain ⟨k', hk', hlen'⟩ := readLiteralAdvice_spec h'
  rw [hk, hk'] at ht
  have hh := natCode_append_inj (by simpa only [pairCode, List.append_assoc] using ht)
  obtain ⟨hhead, htail⟩ := List.append_inj hh.2 hh.1
  subst k'
  have hAlen : a.length = a'.length := hlen.symm.trans hlen'
  exact List.append_inj (by simpa only [List.append_assoc] using htail) hAlen

private noncomputable def uniformAdviceMachine (A : Set ℕ)
    (F : (BitString × BitString) →. BitString) : Map := fun q =>
  (Part.ofOption (readLiteralAdvice q.1)).bind fun ap =>
    (uniformOraclePrefix A (ap.2, q.2)).bind fun w => F (w, ap.1)

private theorem uniformAdviceMachine_isPrefix (A : Set ℕ)
    (F : (BitString × BitString) →. BitString) :
    IsPrefixMachine (uniformAdviceMachine A F) := by
  intro ctx p hp q hq hpq
  change (uniformAdviceMachine A F (p, ctx)).Dom at hp
  change (uniformAdviceMachine A F (q, ctx)).Dom at hq
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hp
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hq
  simp only [uniformAdviceMachine, Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def] at hx hy
  obtain ⟨ap, hap, w, hw, _⟩ := hx
  obtain ⟨aq, haq, v, hv, _⟩ := hy
  obtain ⟨t, ht⟩ := hpq
  have htail := (readLiteralAdvice_append hap haq ht).2
  have hprogram : ap.2 = aq.2 :=
    IsPrefixMachine.eq_of_prefix (uniformOraclePrefix_isPrefixMachine A) hw hv ⟨t, htail⟩
  have ht0 : t.length = 0 := by
    have h := congrArg List.length htail
    rw [List.length_append, hprogram] at h
    omega
  rwa [List.length_eq_zero_iff.mp ht0, List.append_nil] at ht

private def literalAdviceCandidates (a : List ℕ × ℕ) : Option (BitString × BitString) :=
  (Encodable.decode (α := BitString × BitString) a.2).bind fun q =>
    (readLiteralAdvice q.1).bind fun ap =>
      (uApprox a.1 (ap.2, q.2)).map fun w => (w, ap.1)

private theorem computable_literalAdviceCandidates : Computable literalAdviceCandidates := by
  unfold literalAdviceCandidates
  refine (Primrec.option_bind (Primrec.decode.comp Primrec.snd) ?_).to_comp
  let β := (List ℕ × ℕ) × (BitString × BitString)
  have hparse : Primrec (fun a : β => readLiteralAdvice a.2.1) :=
    primrec_readLiteralAdvice.comp (Primrec.fst.comp Primrec.snd)
  have hbody : Primrec (fun a : β × (BitString × BitString) =>
      uApprox a.1.1.1 (a.2.2, a.1.2.2)) :=
    primrec_uApprox
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      ((Primrec.snd.comp Primrec.snd).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hout : Primrec₂ (fun a : β × (BitString × BitString) => fun w : BitString =>
      (w, a.2.1)) :=
    (Primrec.snd.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂
  exact (Primrec.option_bind hparse (Primrec.option_map hbody hout).to₂).to₂

private def finiteAdviceOperator (F : (BitString × BitString) →. BitString)
    (a : List ℕ × ℕ) : Part ℕ :=
  (Part.ofOption (literalAdviceCandidates a)).bind fun wa =>
    (F wa).map Encodable.encode

private theorem partrec_finiteAdviceOperator
    (F : (BitString × BitString) →. BitString) (hF : Partrec F) :
    Partrec (finiteAdviceOperator F) := by
  have henc : Partrec (fun wa => (F wa).map Encodable.encode) :=
    hF.map (Computable.encode.comp Computable.snd).to₂
  exact (Computable.ofOption computable_literalAdviceCandidates).bind
    (henc.comp Computable.snd).to₂

private theorem finiteAdviceOperator_spec
    (A : Set ℕ) (F : (BitString × BitString) →. BitString) (i v : ℕ) :
    v ∈ mapToNatFun (uniformAdviceMachine A F) i ↔
      ∃ u, v ∈ finiteAdviceOperator F (charPrefix A u, i) := by
  simp only [mapToNatFun, uniformAdviceMachine, finiteAdviceOperator, Part.mem_bind_iff,
    Part.mem_map_iff, Part.mem_ofOption, Option.mem_def]
  constructor
  · rintro ⟨q, hq, x, ⟨ap, hap, w, hw, hx⟩, rfl⟩
    obtain ⟨u, hu⟩ := uApprox_complete A (ap.2, q.2) w hw
    refine ⟨u, (w, ap.1), ?_, x, hx, rfl⟩
    simp only [literalAdviceCandidates, hq, Option.bind_some, hap, hu u le_rfl, Option.map_some]
  · rintro ⟨u, wa, hwa, x, hx, rfl⟩
    unfold literalAdviceCandidates at hwa
    obtain ⟨q, hq, ha⟩ := Option.bind_eq_some_iff.mp hwa
    obtain ⟨ap, hap, hw⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hw
    exact ⟨q, hq, x, ⟨ap, hap, w, uApprox_sound A u _ _ hw', hx⟩, rfl⟩

/-- A literal advice string with a self-delimiting binary length header can
be used after evaluating an oracle program. The constant is uniform in the oracle. -/
theorem uK_le_literal_advice
    (F : (BitString × BitString) →. BitString) (hF : Partrec F) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (w a x ctx : BitString), x ∈ F (w, a) →
      uK A x ctx ≤ uK A w ctx + a.length + 2 * (natBits a.length).length + c := by
  obtain ⟨c, hc⟩ := uniform_invariance (finiteAdviceOperator F) (partrec_finiteAdviceOperator F hF)
  refine ⟨c + 1, fun A w a x ctx hx => ?_⟩
  obtain ⟨p, hp, hplen⟩ := exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top A w ctx)
  have hpNat : p.length = uK A w ctx :=
    ENat.natCast_inj.mp (hplen.trans (uK_coe A w ctx).symm)
  have hprod : produces (uniformAdviceMachine A F) (literalAdviceProgram a p) ctx x := by
    change x ∈ uniformAdviceMachine A F (literalAdviceProgram a p, ctx)
    simp only [uniformAdviceMachine, readLiteralAdvice_program, Part.coe_some, Part.bind_some]
    exact Part.mem_bind_iff.mpr ⟨w, hp, hx⟩
  have hinv := hc A (uniformAdviceMachine A F) (uniformAdviceMachine_isPrefix A F)
    (finiteAdviceOperator_spec A F) x ctx
  have h := hinv.trans (add_le_add (KP_le_programLength_of_produces hprod) (le_refl (c : ENat)))
  rw [← uK_coe] at h
  have hlen : (literalAdviceProgram a p).length =
      uK A w ctx + a.length + 2 * (natBits a.length).length + 1 := by
    simp only [literalAdviceProgram, length_pairCode, List.length_append, hpNat]
    omega
  simp only [programLength, hlen] at h
  have hNat := ENat.natCast_le_natCast.mp
    (show (uK A x ctx : ENat) ≤
      ((uK A w ctx + a.length + 2 * (natBits a.length).length + 1 + c : ℕ) : ENat) by
      simpa only [Nat.cast_add] using h)
  omega

end Kolmogorov.PointToSet
