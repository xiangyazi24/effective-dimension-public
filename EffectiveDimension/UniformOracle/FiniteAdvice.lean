/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.Approximation
import KolmogorovMathlib.Oracle.Joins
import KolmogorovMathlib.Prefix.TwoStage

/-!
# Finite advice oracles and the uniform bridge

`finiteAdviceOracle σ` encodes a finite bit string `σ` in a set of naturals, self-delimitingly:
the even position `2i` is in the set iff `i < |σ|`, and the odd position `2i + 1` is in it iff
the `i`-th bit of `σ` is `true`. A characteristic prefix of length `> 2|σ|` determines `σ`.

The main results compare the uniform complexity relative to `O ⊕ D_σ` with the uniform
complexity relative to `O` given `σ` as part of the condition. The constants do not depend on
the oracle `O` or on `σ`:

* `uK_join_le_of_encoding` and `uK_le_join_of_decoding`: the bridge for any computable
  condition encoding and decoding;
* `uK_finiteAdvice_pairCode`: the bridge for the encoding `pairCode y σ` used by
  `advisedConditionalPrecisionComplexity`;
* `uK_finiteAdvice_pairCode_advice`: the bridge for the empty condition and the encoding `σ`
  used by `advisedPrecisionComplexity`.
-/

namespace Kolmogorov.PointToSet

/-! ### The advice oracle -/

/-- The finite advice oracle of a bit string. -/
def finiteAdviceOracle (σ : BitString) : Set ℕ :=
  {k | if k % 2 = 0 then k / 2 < σ.length else σ.getD (k / 2) false = true}

/-- The characteristic value of the advice oracle, computed from the string. -/
def adviceBit (σ : BitString) (k : ℕ) : ℕ :=
  bif decide (k % 2 = 0) then (bif decide (k / 2 < σ.length) then 1 else 0)
  else (bif σ.getD (k / 2) false then 1 else 0)

theorem adviceBit_eq (σ : BitString) (k : ℕ) :
    adviceBit σ k = (open Classical in if k ∈ finiteAdviceOracle σ then 1 else 0) := by
  simp only [adviceBit, finiteAdviceOracle, Set.mem_ofPred_eq]
  by_cases hk : k % 2 = 0
  · by_cases hl : k / 2 < σ.length <;> simp [hk, hl]
  · simp [hk]

/-- Entries of a characteristic prefix, with a default value beyond its end. -/
theorem getD_charPrefix (O : Set ℕ) (u k d : ℕ) :
    (charPrefix O u).getD k d = (open Classical in if k < u then (if k ∈ O then 1 else 0)
      else d) := by
  unfold charPrefix
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < u
  · simp [hk]
  · simp [hk]

/-- The characteristic prefix of the advice oracle. -/
theorem charPrefix_finiteAdviceOracle (σ : BitString) (u : ℕ) :
    charPrefix (finiteAdviceOracle σ) u = (List.range u).map (adviceBit σ) := by
  unfold charPrefix
  exact List.map_congr_left fun k _ => (adviceBit_eq σ k).symm

/-! ### Reading the advice back -/

/-- Decode a bit string from a finite characteristic prefix of an advice oracle: the first even
position outside the set ends the string. -/
def adviceDecode (c : List ℕ) : Option BitString :=
  (List.range c.length).findSome? fun i =>
    bif decide (c.getD (2 * i) 1 = 0) then
      some ((List.range i).map fun j => decide (c.getD (2 * j + 1) 0 = 1))
    else none

/-- A long enough characteristic prefix of the advice oracle decodes to the string, and a short
one decodes to nothing. -/
theorem adviceDecode_charPrefix (σ : BitString) (u : ℕ) :
    adviceDecode (charPrefix (finiteAdviceOracle σ) u) =
      if 2 * σ.length < u then some σ else none := by
  have hget : ∀ k d, (charPrefix (finiteAdviceOracle σ) u).getD k d =
      if k < u then adviceBit σ k else d := by
    intro k d
    rw [getD_charPrefix]
    by_cases hk : k < u <;> simp [hk, adviceBit_eq]
  have heven : ∀ i, (charPrefix (finiteAdviceOracle σ) u).getD (2 * i) 1 = 0 ↔
      2 * i < u ∧ σ.length ≤ i := by
    intro i
    rw [hget]
    by_cases hi : 2 * i < u
    · have h2 : 2 * i % 2 = 0 := by omega
      have h3 : 2 * i / 2 = i := by omega
      by_cases hl : i < σ.length
      · simp [hi, adviceBit, h2, h3, hl]
      · simp [hi, adviceBit, h2, h3, hl]; omega
    · simp [hi]
  have hodd : ∀ j, 2 * j + 1 < u →
      decide ((charPrefix (finiteAdviceOracle σ) u).getD (2 * j + 1) 0 = 1) =
        σ.getD j false := by
    intro j hj
    rw [hget]
    have h2 : (2 * j + 1) % 2 = 1 := by omega
    have h3 : (2 * j + 1) / 2 = j := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
    simp only [adviceBit, h2, h3, Nat.one_ne_zero, decide_false, Bool.cond_false]
    cases σ.getD j false <;> rfl
  unfold adviceDecode
  rw [length_charPrefix]
  by_cases hσ : 2 * σ.length < u
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hσ), findSome?_range_eq_some_iff]
    refine ⟨σ.length, by omega, ?_, ?_⟩
    · rw [cond_some_none_eq_some]
      refine ⟨decide_eq_true ((heven _).mpr ⟨hσ, le_rfl⟩), ?_⟩
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.getElem_map, List.getElem_range]
      rw [hodd j (by simp at hj; omega)]
      simp only [List.length_map, List.length_range] at hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    · intro j hj
      rw [cond_some_none_eq_none]
      exact decide_eq_false fun h => by have := (heven j).mp h; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hσ), findSome?_range_eq_none_iff]
    intro j hj
    rw [cond_some_none_eq_none]
    exact decide_eq_false fun h => by have := (heven j).mp h; omega

/-! ### Even and odd parts, and building a join -/

theorem mem_oracleJoin_of_even {A B : Set ℕ} {k : ℕ} (hk : k % 2 = 0) :
    k ∈ oracleJoin A B ↔ k / 2 ∈ A := by
  unfold oracleJoin
  simp only [Set.mem_ofPred_eq, hk, ite_true]

theorem mem_oracleJoin_of_odd {A B : Set ℕ} {k : ℕ} (hk : ¬ k % 2 = 0) :
    k ∈ oracleJoin A B ↔ k / 2 ∈ B := by
  unfold oracleJoin
  simp only [Set.mem_ofPred_eq, hk, ite_false]

/-- Characteristic values agree when memberships agree. -/
theorem charValue_congr {s t : Set ℕ} {a b : ℕ} (h : a ∈ s ↔ b ∈ t) :
    (open Classical in if a ∈ s then 1 else 0 : ℕ) =
      (open Classical in if b ∈ t then 1 else 0) := by
  by_cases ha : a ∈ s
  · simp [ha, h.mp ha]
  · simp [ha, mt h.mpr ha]

/-- The entries of a list at even positions. -/
def evenPart (l : List ℕ) : List ℕ :=
  (List.range ((l.length + 1) / 2)).map fun i => l.getD (2 * i) 0

/-- The entries of a list at odd positions. -/
def oddPart (l : List ℕ) : List ℕ :=
  (List.range (l.length / 2)).map fun i => l.getD (2 * i + 1) 0

/-- The interleaving of a finite characteristic prefix with the advice oracle of `σ`. -/
def joinAdvice (a : List ℕ) (σ : BitString) : List ℕ :=
  (List.range (2 * a.length)).map fun k =>
    bif decide (k % 2 = 0) then a.getD (k / 2) 0 else adviceBit σ (k / 2)

theorem evenPart_charPrefix_oracleJoin (A B : Set ℕ) (u : ℕ) :
    evenPart (charPrefix (oracleJoin A B) u) = charPrefix A ((u + 1) / 2) := by
  unfold evenPart
  rw [length_charPrefix]
  unfold charPrefix
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [← charPrefix, getD_charPrefix]
  have h2 : 2 * i % 2 = 0 := by omega
  have h3 : 2 * i / 2 = i := by omega
  have hlt : 2 * i < u := by omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  exact charValue_congr (by rw [mem_oracleJoin_of_even h2, h3])

theorem oddPart_charPrefix_oracleJoin (A B : Set ℕ) (u : ℕ) :
    oddPart (charPrefix (oracleJoin A B) u) = charPrefix B (u / 2) := by
  unfold oddPart
  rw [length_charPrefix]
  unfold charPrefix
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [← charPrefix, getD_charPrefix]
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  have h3 : (2 * i + 1) / 2 = i := by omega
  have hlt : 2 * i + 1 < u := by omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  exact charValue_congr (by rw [mem_oracleJoin_of_odd (by omega), h3])

theorem joinAdvice_charPrefix (O : Set ℕ) (σ : BitString) (u : ℕ) :
    joinAdvice (charPrefix O u) σ =
      charPrefix (oracleJoin O (finiteAdviceOracle σ)) (2 * u) := by
  unfold joinAdvice
  rw [length_charPrefix]
  unfold charPrefix
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  by_cases h2 : k % 2 = 0
  · rw [← charPrefix, getD_charPrefix]
    have hlt : k / 2 < u := by omega
    simp only [h2, decide_true, Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    exact charValue_congr (mem_oracleJoin_of_even h2).symm
  · simp only [h2, decide_false, Bool.cond_false]
    rw [adviceBit_eq]
    exact charValue_congr (mem_oracleJoin_of_odd h2).symm

/-! ### Primitive recursiveness of the list operations -/

theorem primrec_adviceBit : Primrec₂ adviceBit := by
  have hk : Primrec (fun a : BitString × ℕ => a.2) := Primrec.snd
  have hσ : Primrec (fun a : BitString × ℕ => a.1) := Primrec.fst
  have hhalf : Primrec (fun a : BitString × ℕ => a.2 / 2) :=
    Primrec.nat_div.comp hk (Primrec.const 2)
  have hpar : Primrec (fun a : BitString × ℕ => decide (a.2 % 2 = 0)) :=
    Primrec.eq.decide.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0)
  have hlen : Primrec (fun a : BitString × ℕ => decide (a.2 / 2 < a.1.length)) :=
    Primrec.nat_lt.decide.comp hhalf (Primrec.list_length.comp hσ)
  have hbit : Primrec (fun a : BitString × ℕ => a.1.getD (a.2 / 2) false) :=
    (Primrec.list_getD false).comp hσ hhalf
  exact (Primrec.cond hpar (Primrec.cond hlen (Primrec.const 1) (Primrec.const 0))
    (Primrec.cond hbit (Primrec.const 1) (Primrec.const 0))).to₂

theorem primrec_adviceDecode : Primrec adviceDecode := by
  unfold adviceDecode
  refine primrec_findSome_range Primrec.list_length ?_
  have hc : Primrec (fun a : List ℕ × ℕ => a.1) := Primrec.fst
  have hi : Primrec (fun a : List ℕ × ℕ => a.2) := Primrec.snd
  have htest : Primrec (fun a : List ℕ × ℕ => decide (a.1.getD (2 * a.2) 1 = 0)) :=
    Primrec.eq.decide.comp ((Primrec.list_getD 1).comp hc
      (Primrec.nat_mul.comp (Primrec.const 2) hi)) (Primrec.const 0)
  have hbits : Primrec (fun a : List ℕ × ℕ =>
      (List.range a.2).map fun j => decide (a.1.getD (2 * j + 1) 0 = 1)) := by
    refine Primrec.list_map (Primrec.list_range.comp hi) ?_
    exact (Primrec.eq.decide.comp ((Primrec.list_getD 0).comp (hc.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
      (Primrec.const 1)).to₂
  exact (Primrec.cond htest (Primrec.option_some.comp hbits) (Primrec.const none)).to₂

theorem primrec_evenPart : Primrec evenPart := by
  unfold evenPart
  refine Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_div.comp (Primrec.succ.comp Primrec.list_length) (Primrec.const 2))) ?_
  exact ((Primrec.list_getD 0).comp Primrec.fst
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂

theorem primrec_oddPart : Primrec oddPart := by
  unfold oddPart
  refine Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))) ?_
  exact ((Primrec.list_getD 0).comp Primrec.fst
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).to₂

theorem primrec_joinAdvice : Primrec (fun a : List ℕ × BitString => joinAdvice a.1 a.2) := by
  unfold joinAdvice
  have hlen : Primrec (fun a : List ℕ × BitString => 2 * a.1.length) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.fst)
  refine Primrec.list_map (Primrec.list_range.comp hlen) ?_
  have hk : Primrec (fun a : (List ℕ × BitString) × ℕ => a.2) := Primrec.snd
  have hhalf : Primrec (fun a : (List ℕ × BitString) × ℕ => a.2 / 2) :=
    Primrec.nat_div.comp hk (Primrec.const 2)
  have hpar : Primrec (fun a : (List ℕ × BitString) × ℕ => decide (a.2 % 2 = 0)) :=
    Primrec.eq.decide.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0)
  exact (Primrec.cond hpar
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) hhalf)
    (primrec_adviceBit.comp (Primrec.snd.comp Primrec.fst) hhalf)).to₂

/-! ### A generic comparison of complexities -/

/-- If every program producing `x` from `y` under `M` also produces `x` from `y'` under `M'`,
then `KP M' x y' ≤ KP M x y`. -/
theorem KP_le_of_produces_imp {M M' : Map} {x y y' : BitString}
    (h : ∀ p, produces M p y x → produces M' p y' x) : KP M' x y' ≤ KP M x y := by
  by_cases htop : KP M x y = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top htop
    rw [← hlen]
    exact KP_le_programLength_of_produces (h p hp)

/-! ### The bridge, for a computable encoding of the condition -/

/-- The string operator of the first bridge machine: split the oracle prefix into its even part
(a prefix of `O`) and odd part (a prefix of the advice oracle), decode the advice, and run the
finite approximant of the uniform machine relative to `O` on the encoded condition. -/
def adviceJoinOpEncode (g : BitString × BitString → BitString) (a : List ℕ × ℕ) : Option ℕ :=
  (Encodable.decode (α := BitString × BitString) a.2).bind fun q =>
    (adviceDecode (oddPart a.1)).bind fun σ =>
      (uApprox (evenPart a.1) (q.1, g (q.2, σ))).map Encodable.encode

theorem computable_adviceJoinOpEncode {g : BitString × BitString → BitString} (hg : Computable g) :
    Computable (adviceJoinOpEncode g) := by
  unfold adviceJoinOpEncode
  have happrox : Computable (fun a : List ℕ × (BitString × BitString) => uApprox a.1 a.2) :=
    (primrec_uApprox Primrec.fst Primrec.snd).to_comp
  have hinner : Computable₂ (fun (b : (List ℕ × ℕ) × (BitString × BitString)) (σ : BitString) =>
      (uApprox (evenPart b.1.1) (b.2.1, g (b.2.2, σ))).map Encodable.encode) := by
    have hargs : Computable (fun c : ((List ℕ × ℕ) × (BitString × BitString)) × BitString =>
        (evenPart c.1.1.1, (c.1.2.1, g (c.1.2.2, c.2)))) :=
      (primrec_evenPart.to_comp.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
        ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
          (hg.comp ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
            Computable.snd)))
    have hu := happrox.comp hargs
    exact (Computable.option_map hu (Computable.encode.comp Computable.snd).to₂).to₂
  have hmid : Computable₂ (fun (a : List ℕ × ℕ) (q : BitString × BitString) =>
      (adviceDecode (oddPart a.1)).bind fun σ =>
        (uApprox (evenPart a.1) (q.1, g (q.2, σ))).map Encodable.encode) :=
    (Computable.option_bind
      ((primrec_adviceDecode.comp primrec_oddPart).to_comp.comp
        (Computable.fst.comp Computable.fst)) hinner).to₂
  exact Computable.option_bind (Computable.decode.comp Computable.snd) hmid

/-- The first bridge machine: the uniform machine relative to `O`, with the advice `σ` put into
the condition by `g`. -/
noncomputable def adviceJoinMachineEncode (g : BitString × BitString → BitString) (O : Set ℕ)
    (σ : BitString) : Map :=
  fun q => uniformOraclePrefix O (q.1, g (q.2, σ))

theorem adviceJoinMachineEncode_isPrefixMachine (g : BitString × BitString → BitString)
    (O : Set ℕ) (σ : BitString) : IsPrefixMachine (adviceJoinMachineEncode g O σ) :=
  fun y => uniformOraclePrefix_isPrefixMachine O (g (y, σ))

theorem adviceJoinMachineEncode_spec (g : BitString × BitString → BitString) (O : Set ℕ)
    (σ : BitString) (n v : ℕ) :
    v ∈ mapToNatFun (adviceJoinMachineEncode g O σ) n ↔
      ∃ u, v ∈ (fun a => Part.ofOption (adviceJoinOpEncode g a))
        (charPrefix (oracleJoin O (finiteAdviceOracle σ)) u, n) := by
  simp only [mapToNatFun, adviceJoinOpEncode, Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def,
    Part.mem_map_iff, adviceJoinMachineEncode]
  constructor
  · rintro ⟨q, hq, x, hx, rfl⟩
    obtain ⟨u₀, hu₀⟩ := uApprox_complete O _ x hx
    refine ⟨2 * (u₀ + 2 * σ.length + 1), ?_⟩
    rw [hq, Option.bind_some, oddPart_charPrefix_oracleJoin, evenPart_charPrefix_oracleJoin,
      adviceDecode_charPrefix, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Option.bind_some,
      hu₀ _ (by omega)]
    rfl
  · rintro ⟨u, hu⟩
    obtain ⟨q, hq, hq'⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨τ, hτ, hτ'⟩ := Option.bind_eq_some_iff.mp hq'
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hτ'
    rw [oddPart_charPrefix_oracleJoin, adviceDecode_charPrefix] at hτ
    have hτσ : τ = σ := by
      split_ifs at hτ
      · exact (Option.some.inj hτ).symm
    subst hτσ
    rw [evenPart_charPrefix_oracleJoin] at hx
    exact ⟨q, hq, x, uApprox_sound O _ _ x hx, rfl⟩

/-- **Bridge, first direction.** For a computable condition encoding `g`, the uniform complexity
relative to `O ⊕ D_σ` is at most the uniform complexity relative to `O` with condition
`g (y, σ)`, up to a constant independent of `O` and `σ`. -/
theorem uK_join_le_of_encoding {g : BitString × BitString → BitString} (hg : Computable g) :
    ∃ c : ℕ, ∀ (O : Set ℕ) (σ x y : BitString),
      uK (oracleJoin O (finiteAdviceOracle σ)) x y ≤ uK O x (g (y, σ)) + c := by
  obtain ⟨c, hc⟩ := uniform_invariance (fun a => Part.ofOption (adviceJoinOpEncode g a))
    (Computable.ofOption (computable_adviceJoinOpEncode hg))
  refine ⟨c, fun O σ x y => uK_le_of_KP_le ?_⟩
  have h := hc (oracleJoin O (finiteAdviceOracle σ)) (adviceJoinMachineEncode g O σ)
    (adviceJoinMachineEncode_isPrefixMachine g O σ) (adviceJoinMachineEncode_spec g O σ) x y
  exact h.trans (by gcongr; exact KP_le_of_produces_imp fun p hp => hp)

/-- The string operator of the second bridge machine: decode the condition into `(y, σ)`, build
the characteristic prefix of `O ⊕ D_σ` from the prefix of `O`, and run the finite approximant
of the uniform machine. -/
def adviceJoinOpDecode (h : BitString → Option (BitString × BitString)) (a : List ℕ × ℕ) :
    Option ℕ :=
  (Encodable.decode (α := BitString × BitString) a.2).bind fun q =>
    (h q.2).bind fun yσ =>
      (uApprox (joinAdvice a.1 yσ.2) (q.1, yσ.1)).map Encodable.encode

theorem computable_adviceJoinOpDecode {h : BitString → Option (BitString × BitString)}
    (hh : Computable h) : Computable (adviceJoinOpDecode h) := by
  unfold adviceJoinOpDecode
  have happrox : Computable (fun a : List ℕ × (BitString × BitString) => uApprox a.1 a.2) :=
    (primrec_uApprox Primrec.fst Primrec.snd).to_comp
  have hinner : Computable₂ (fun (b : (List ℕ × ℕ) × (BitString × BitString))
      (yσ : BitString × BitString) =>
        (uApprox (joinAdvice b.1.1 yσ.2) (b.2.1, yσ.1)).map Encodable.encode) := by
    have hargs : Computable (fun c : ((List ℕ × ℕ) × (BitString × BitString)) ×
        (BitString × BitString) => (joinAdvice c.1.1.1 c.2.2, (c.1.2.1, c.2.1))) :=
      (primrec_joinAdvice.to_comp.comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.snd))).pair
        ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
          (Computable.fst.comp Computable.snd))
    have hu := happrox.comp hargs
    exact (Computable.option_map hu (Computable.encode.comp Computable.snd).to₂).to₂
  have hmid : Computable₂ (fun (a : List ℕ × ℕ) (q : BitString × BitString) =>
      (h q.2).bind fun yσ =>
        (uApprox (joinAdvice a.1 yσ.2) (q.1, yσ.1)).map Encodable.encode) :=
    (Computable.option_bind (hh.comp (Computable.snd.comp Computable.snd)) hinner).to₂
  exact Computable.option_bind (Computable.decode.comp Computable.snd) hmid

/-- The second bridge machine: decode the condition into `(y, σ)` and run the uniform machine
relative to `O ⊕ D_σ` with condition `y`. -/
noncomputable def adviceJoinMachineDecode (h : BitString → Option (BitString × BitString))
    (O : Set ℕ) : Map :=
  fun q => (Part.ofOption (h q.2)).bind fun yσ =>
    uniformOraclePrefix (oracleJoin O (finiteAdviceOracle yσ.2)) (q.1, yσ.1)

theorem adviceJoinMachineDecode_eq (h : BitString → Option (BitString × BitString)) (O : Set ℕ)
    {w y σ : BitString} (hw : h w = some (y, σ)) (p : BitString) :
    adviceJoinMachineDecode h O (p, w) =
      uniformOraclePrefix (oracleJoin O (finiteAdviceOracle σ)) (p, y) := by
  simp only [adviceJoinMachineDecode, hw, Part.coe_some, Part.bind_some]

theorem adviceJoinMachineDecode_isPrefixMachine (h : BitString → Option (BitString × BitString))
    (O : Set ℕ) : IsPrefixMachine (adviceJoinMachineDecode h O) := by
  intro w p hp q hq hpre
  cases hw : h w with
  | none =>
    exfalso
    change (adviceJoinMachineDecode h O (p, w)).Dom at hp
    simp only [adviceJoinMachineDecode, hw, Part.coe_none, Part.bind_none] at hp
    exact hp
  | some yσ =>
    change (adviceJoinMachineDecode h O (p, w)).Dom at hp
    change (adviceJoinMachineDecode h O (q, w)).Dom at hq
    rw [adviceJoinMachineDecode_eq h O hw] at hp hq
    exact uniformOraclePrefix_isPrefixMachine _ yσ.1 hp hq hpre

theorem adviceJoinMachineDecode_spec (h : BitString → Option (BitString × BitString))
    (O : Set ℕ) (n v : ℕ) :
    v ∈ mapToNatFun (adviceJoinMachineDecode h O) n ↔
      ∃ u, v ∈ (fun a => Part.ofOption (adviceJoinOpDecode h a)) (charPrefix O u, n) := by
  simp only [mapToNatFun, adviceJoinOpDecode, Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def,
    Part.mem_map_iff, adviceJoinMachineDecode]
  constructor
  · rintro ⟨q, hq, x, ⟨yσ, hyσ, hx⟩, rfl⟩
    obtain ⟨u₀, hu₀⟩ := uApprox_complete _ _ x hx
    refine ⟨u₀, ?_⟩
    rw [hq, Option.bind_some, hyσ, Option.bind_some, joinAdvice_charPrefix, hu₀ _ (by omega)]
    rfl
  · rintro ⟨u, hu⟩
    obtain ⟨q, hq, hq'⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨yσ, hyσ, hyσ'⟩ := Option.bind_eq_some_iff.mp hq'
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hyσ'
    rw [joinAdvice_charPrefix] at hx
    exact ⟨q, hq, x, ⟨yσ, hyσ, uApprox_sound _ _ _ x hx⟩, rfl⟩

/-- **Bridge, second direction.** For a computable condition decoder `h`, if `h w = some (y, σ)`
then the uniform complexity relative to `O` with condition `w` is at most the uniform complexity
relative to `O ⊕ D_σ` with condition `y`, up to a constant independent of `O`, `w`, `y`, `σ`. -/
theorem uK_le_join_of_decoding {h : BitString → Option (BitString × BitString)}
    (hh : Computable h) :
    ∃ c : ℕ, ∀ (O : Set ℕ) (w y σ x : BitString), h w = some (y, σ) →
      uK O x w ≤ uK (oracleJoin O (finiteAdviceOracle σ)) x y + c := by
  obtain ⟨c, hc⟩ := uniform_invariance (fun a => Part.ofOption (adviceJoinOpDecode h a))
    (Computable.ofOption (computable_adviceJoinOpDecode hh))
  refine ⟨c, fun O w y σ x hw => uK_le_of_KP_le ?_⟩
  have h' := hc O (adviceJoinMachineDecode h O) (adviceJoinMachineDecode_isPrefixMachine h O)
    (adviceJoinMachineDecode_spec h O) x w
  have hle : KP (adviceJoinMachineDecode h O) x w ≤
      KP (uniformOraclePrefix (oracleJoin O (finiteAdviceOracle σ))) x y :=
    KP_le_of_produces_imp fun p hp => by
      change x ∈ adviceJoinMachineDecode h O (p, w)
      rw [adviceJoinMachineDecode_eq h O hw]
      exact hp
  exact h'.trans (by gcongr)

/-! ### Instances: `pairCode` and advice-only conditions -/

/-- A decoder for `pairCode`. -/
def pairCodeDecode (w : BitString) : Option (BitString × BitString) :=
  bif decide ((w.takeWhile id).length < w.length ∧
      (w.takeWhile id).length ≤ (w.drop ((w.takeWhile id).length + 1)).length) then
    some ((w.drop ((w.takeWhile id).length + 1)).take (w.takeWhile id).length,
      (w.drop ((w.takeWhile id).length + 1)).drop (w.takeWhile id).length)
  else none

theorem pairCodeDecode_pairCode (y σ : BitString) : pairCodeDecode (pairCode y σ) = some (y, σ) := by
  have hw : pairCode y σ = natCode y.length ++ (y ++ σ) := by
    simp [pairCode, List.append_assoc]
  unfold pairCodeDecode
  rw [hw, length_takeWhile_natCode_append, drop_natCode_append]
  simp; omega

theorem primrec_pairCodeDecode : Primrec pairCodeDecode := by
  unfold pairCodeDecode
  have htw : Primrec (fun w : BitString => (w.takeWhile id).length) :=
    Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)
  have hdrop : Primrec (fun w : BitString => w.drop ((w.takeWhile id).length + 1)) :=
    Primrec.list_drop.comp (Primrec.succ.comp htw) Primrec.id
  have hguard : Primrec (fun w : BitString => decide ((w.takeWhile id).length < w.length ∧
      (w.takeWhile id).length ≤ (w.drop ((w.takeWhile id).length + 1)).length)) := by
    have h1 : Primrec (fun w : BitString => decide ((w.takeWhile id).length < w.length)) :=
      Primrec.nat_lt.decide.comp htw Primrec.list_length
    have h2 : Primrec (fun w : BitString => decide ((w.takeWhile id).length ≤
        (w.drop ((w.takeWhile id).length + 1)).length)) :=
      Primrec.nat_le.decide.comp htw (Primrec.list_length.comp hdrop)
    exact (Primrec.and.comp h1 h2).of_eq fun w => by simp [Bool.decide_and]
  exact Primrec.cond hguard (Primrec.option_some.comp
    ((Primrec.list_take.comp htw hdrop).pair (Primrec.list_drop.comp htw hdrop)))
    (Primrec.const none)

/-- **Finite-advice bridge for `pairCode` conditions.** There is one constant `c` such that for
every oracle `O`, advice `σ` and strings `x`, `y`,
`uK (O ⊕ D_σ) x y` and `uK O x (pairCode y σ)` differ by at most `c`. -/
theorem uK_finiteAdvice_pairCode :
    ∃ c : ℕ, ∀ (O : Set ℕ) (σ x y : BitString),
      uK (oracleJoin O (finiteAdviceOracle σ)) x y ≤ uK O x (pairCode y σ) + c ∧
      uK O x (pairCode y σ) ≤ uK (oracleJoin O (finiteAdviceOracle σ)) x y + c := by
  obtain ⟨c₁, h₁⟩ := uK_join_le_of_encoding (g := fun q => pairCode q.1 q.2) pairCode_computable
  obtain ⟨c₂, h₂⟩ := uK_le_join_of_decoding primrec_pairCodeDecode.to_comp
  refine ⟨max c₁ c₂, fun O σ x y => ⟨(h₁ O σ x y).trans ?_, (h₂ O _ y σ x
    (pairCodeDecode_pairCode y σ)).trans ?_⟩⟩
  · exact Nat.add_le_add_left (le_max_left _ _) _
  · exact Nat.add_le_add_left (le_max_right _ _) _

/-- **Finite-advice bridge for advice-only conditions.** There is one constant `c` such that for
every oracle `O`, advice `σ` and string `x`, `uK (O ⊕ D_σ) x []` and `uK O x σ` differ by at
most `c`. -/
theorem uK_finiteAdvice_pairCode_advice :
    ∃ c : ℕ, ∀ (O : Set ℕ) (σ x : BitString),
      uK (oracleJoin O (finiteAdviceOracle σ)) x [] ≤ uK O x σ + c ∧
      uK O x σ ≤ uK (oracleJoin O (finiteAdviceOracle σ)) x [] + c := by
  obtain ⟨c₁, h₁⟩ := uK_join_le_of_encoding (g := fun q => q.2) Computable.snd
  obtain ⟨c₂, h₂⟩ := uK_le_join_of_decoding (h := fun w => some ([], w))
    (Computable.option_some.comp (Computable.pair (Computable.const []) Computable.id))
  refine ⟨max c₁ c₂, fun O σ x => ⟨(h₁ O σ x []).trans ?_, (h₂ O σ [] σ x rfl).trans ?_⟩⟩
  · exact Nat.add_le_add_left (le_max_left _ _) _
  · exact Nat.add_le_add_left (le_max_right _ _) _

/-- The bridge for `pairCode` conditions, stated against the library's complexity for a fixed
base oracle `A`: the constant depends on `A` but not on `σ`, `x`, `y`. -/
theorem exists_uK_join_oraclePrefixComplexityNat_pairCode (A : Set ℕ) :
    ∃ C : ℕ, ∀ (σ x y : BitString),
      uK (oracleJoin A (finiteAdviceOracle σ)) x y ≤
          oraclePrefixComplexityNat A x (pairCode y σ) + C ∧
      oraclePrefixComplexityNat A x (pairCode y σ) ≤
          uK (oracleJoin A (finiteAdviceOracle σ)) x y + C := by
  obtain ⟨c, hc⟩ := uK_finiteAdvice_pairCode
  obtain ⟨cA, hA⟩ := exists_uK_oraclePrefixComplexityNat_comparison A
  refine ⟨c + cA, fun σ x y => ⟨?_, ?_⟩⟩
  · have := (hc A σ x y).1; have := (hA x (pairCode y σ)).1; omega
  · have := (hc A σ x y).2; have := (hA x (pairCode y σ)).2; omega

/-- The bridge for advice-only conditions, stated against the library's complexity for a fixed
base oracle `A`. -/
theorem exists_uK_join_oraclePrefixComplexityNat_advice (A : Set ℕ) :
    ∃ C : ℕ, ∀ (σ x : BitString),
      uK (oracleJoin A (finiteAdviceOracle σ)) x [] ≤ oraclePrefixComplexityNat A x σ + C ∧
      oraclePrefixComplexityNat A x σ ≤ uK (oracleJoin A (finiteAdviceOracle σ)) x [] + C := by
  obtain ⟨c, hc⟩ := uK_finiteAdvice_pairCode_advice
  obtain ⟨cA, hA⟩ := exists_uK_oraclePrefixComplexityNat_comparison A
  refine ⟨c + cA, fun σ x => ⟨?_, ?_⟩⟩
  · have := (hc A σ x).1; have := (hA x σ).1; omega
  · have := (hc A σ x).2; have := (hA x σ).2; omega

end Kolmogorov.PointToSet
