/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.Machine

/-!
# Uniform invariance for uniform oracle functionals

A partial recursive *string operator* `Φ : List ℕ × ℕ →. ℕ` defines, for each oracle `O`, a
partial function `n ↦ {v | ∃ u, v ∈ Φ (charPrefix O u, n)}` whenever these outputs are
consistent. If, for some oracle `O`, this is the numerical encoding of a prefix machine `M`,
then `KP (uniformOraclePrefix O) x y ≤ KP M x y + c`, where `c` depends only on `Φ`, not on
`O` or `M` (`uniform_invariance`).

The reason is that the bounded evaluator `oracleStage O t e n` runs the *same* ordinary code
`e` on the prefixes of every oracle, and the uniform machine charges `e + 1` bits for using
the filter of index `e`.

Attribution: `exists_code_evaln_of_partrec'` and the stage argument in
`oracleEval_eq_of_stringOperator` follow the private lemmas `exists_code_evaln_of_partrec`
and `oracleStage_universal` of `KolmogorovMathlib/Oracle/Universal/Enumeration.lean`
(kolmogorov-complexity-lean, Copyright (c) 2024 Alexey Milovanov, Apache 2.0 license).
-/

namespace Kolmogorov.PointToSet

open Nat.Partrec (Code)

open Classical in
/-- The characteristic prefix of length `u` of an oracle, in the form read by `oracleStage`. -/
noncomputable def charPrefix (O : Set ℕ) (u : ℕ) : List ℕ :=
  (List.range u).map (fun k => if k ∈ O then 1 else 0)

@[simp] theorem length_charPrefix (O : Set ℕ) (u : ℕ) : (charPrefix O u).length = u := by
  simp [charPrefix]

/-- Entries of a characteristic prefix. -/
theorem getElem_charPrefix (O : Set ℕ) (u k : ℕ) (hk : k < (charPrefix O u).length) :
    (charPrefix O u)[k] = (open Classical in if k ∈ O then 1 else 0) := by
  simp only [charPrefix, List.getElem_map]
  rw [List.getElem_range]

/-- A characteristic prefix of a characteristic prefix. -/
theorem take_charPrefix (O : Set ℕ) {k u : ℕ} (hk : k ≤ u) :
    (charPrefix O u).take k = charPrefix O k := by
  simp only [charPrefix, ← List.map_take, List.take_range, Nat.min_eq_left hk]

/-- Every partial recursive function on a primcodable type is computed by an ordinary code
under bounded evaluation. -/
theorem exists_code_evaln_of_partrec' {σ : Type*} [Primcodable σ] (Φ : σ →. ℕ)
    (hΦ : Partrec Φ) :
    ∃ e : ℕ, ∀ (x : σ) (v : ℕ), v ∈ Φ x ↔
      ∃ k, Code.evaln k (Denumerable.ofNat Code e) (Encodable.encode x) = some v := by
  let f : ℕ →. ℕ := fun x => (Part.ofOption (Encodable.decode (α := σ) x)).bind Φ
  have hf : Nat.Partrec f :=
    Partrec.nat_iff.mp
      (Partrec.bind (Computable.ofOption Computable.decode) (hΦ.comp Computable.snd))
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  refine ⟨Encodable.encode c, fun x v => ?_⟩
  have heval : c.eval (Encodable.encode x) = Φ x := by
    rw [hc]
    change (Part.ofOption (Encodable.decode (α := σ) (Encodable.encode x))).bind Φ = Φ x
    rw [Encodable.encodek]
    exact Part.bind_some _ Φ
  rw [Denumerable.ofNat_encode, ← heval]
  exact Code.evaln_complete

/-- If `e` is a bounded-evaluation code for the string operator `Φ`, and on the prefixes of the
oracle `O` the operator `Φ` computes the partial function `f`, then `oracleEval O e = f`. -/
theorem oracleEval_eq_of_stringOperator (Φ : List ℕ × ℕ →. ℕ) (e : ℕ)
    (hcode : ∀ (x : List ℕ × ℕ) (v : ℕ), v ∈ Φ x ↔
      ∃ k, Code.evaln k (Denumerable.ofNat Code e) (Encodable.encode x) = some v)
    (O : Set ℕ) (f : ℕ →. ℕ) (hf : ∀ n v, v ∈ f n ↔ ∃ u, v ∈ Φ (charPrefix O u, n)) :
    ∀ n, oracleEval O e n = f n := by
  intro n
  -- The stage outputs are exactly the values of `f`.
  have hstage : ∀ v, v ∈ f n ↔ ∃ t, oracleStage O t e n = some v := by
    intro v
    constructor
    · intro hv
      obtain ⟨u, hu⟩ := (hf n v).mp hv
      obtain ⟨k, hk⟩ := (hcode _ v).mp hu
      refine ⟨Nat.pair u k + 1, ?_⟩
      have hcoh : ∀ r w, Code.evaln (Nat.unpair r).2 (Denumerable.ofNat Code e)
          (Encodable.encode (charPrefix O (Nat.unpair r).1, n)) = some w → w = v := by
        intro r w hw
        have hmem := (hcode _ w).mpr ⟨(Nat.unpair r).2, hw⟩
        exact Part.mem_unique ((hf n w).mpr ⟨(Nat.unpair r).1, hmem⟩) hv
      change (List.range (Nat.pair u k + 1)).findSome? (fun r =>
        Code.evaln (Nat.unpair r).2 (Denumerable.ofNat Code e)
          (Encodable.encode (charPrefix O (Nat.unpair r).1, n))) = some v
      cases h : (List.range (Nat.pair u k + 1)).findSome? (fun r =>
          Code.evaln (Nat.unpair r).2 (Denumerable.ofNat Code e)
            (Encodable.encode (charPrefix O (Nat.unpair r).1, n))) with
      | none =>
        have hnone := List.findSome?_eq_none_iff.mp h (Nat.pair u k)
          (List.mem_range.mpr (Nat.lt_succ_self _))
        simp only [Nat.unpair_pair] at hnone
        rw [hk] at hnone
        exact absurd hnone (by simp)
      | some w =>
        obtain ⟨r, _, hr⟩ := List.exists_of_findSome?_eq_some h
        rw [hcoh r w hr]
    · rintro ⟨t, ht⟩
      change (List.range t).findSome? (fun r =>
        Code.evaln (Nat.unpair r).2 (Denumerable.ofNat Code e)
          (Encodable.encode (charPrefix O (Nat.unpair r).1, n))) = some v at ht
      obtain ⟨r, _, hr⟩ := List.exists_of_findSome?_eq_some ht
      exact (hf n v).mpr ⟨(Nat.unpair r).1, (hcode _ v).mpr ⟨(Nat.unpair r).2, hr⟩⟩
  apply Part.ext
  intro v
  change v ∈ Nat.rfindOpt (fun t => oracleStage O t e n) ↔ v ∈ f n
  have hmono : ∀ {a t s : ℕ}, t ≤ s →
      a ∈ oracleStage O t e n → a ∈ oracleStage O s e n := by
    intro a t s hts ha
    exact Option.mem_def.mpr
      (oracleStage_persistent O e n a t s hts (Option.mem_def.mp ha))
  have hs : v ∈ Nat.rfindOpt (fun t => oracleStage O t e n) ↔
      ∃ t, oracleStage O t e n = some v := by
    simpa only [Option.mem_def] using (Nat.rfindOpt_mono hmono (a := v))
  exact hs.trans (hstage v).symm

/-- If the oracle program `e` evaluates the prefix machine `M` relative to `O`, the uniform
machine simulates `M` with the constant `e + 1`. -/
theorem KP_uniform_le_of_oracleEval_eq (O : Set ℕ) (M : Map) (e : ℕ)
    (he : ∀ n : ℕ, oracleEval O e n = mapToNatFun M n) (hPre : IsPrefixMachine M)
    (x y : BitString) :
    KP (uniformOraclePrefix O) x y ≤ KP M x y + ((e + 1 : ℕ) : ENat) := by
  have h_eq := uniformFilter_eq_of_oracleEval_eq O M e he hPre
  cases eq_or_ne (KP M x y) ⊤ with
  | inl h_top =>
    rw [h_top]
    exact le_top
  | inr h_ne_top =>
    obtain ⟨p, hp_prod, hp_len⟩ := exists_program_of_KP_ne_top h_ne_top
    have hp_prod_F : produces (uniformFilter O e) p y x := by
      rw [h_eq]
      exact hp_prod
    have h_le := taggedUnion_KP_le_of_produces hp_prod_F
    calc
      KP (uniformOraclePrefix O) x y
        ≤ ((e + 1 + programLength p : ℕ) : ENat) := h_le
      _ = (programLength p : ENat) + ((e + 1 : ℕ) : ENat) := by
        push_cast
        ring
      _ = KP M x y + ((e + 1 : ℕ) : ENat) := by
        rw [hp_len]

/-- **Uniform invariance.** For a fixed partial recursive string operator `Φ` there is one
constant `c` such that, for every oracle `O` and every prefix machine `M` that `Φ` computes
on the prefixes of `O`, the uniform machine relative to `O` simulates `M` with overhead `c`. -/
theorem uniform_invariance (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) :
    ∃ c : ℕ, ∀ (O : Set ℕ) (M : Map), IsPrefixMachine M →
      (∀ n v, v ∈ mapToNatFun M n ↔ ∃ u, v ∈ Φ (charPrefix O u, n)) →
      ∀ x y, KP (uniformOraclePrefix O) x y ≤ KP M x y + c := by
  obtain ⟨e, hcode⟩ := exists_code_evaln_of_partrec' Φ hΦ
  refine ⟨e + 1, fun O M hPre hM x y => ?_⟩
  exact KP_uniform_le_of_oracleEval_eq O M e
    (oracleEval_eq_of_stringOperator Φ e hcode O (mapToNatFun M) hM) hPre x y

end Kolmogorov.PointToSet
