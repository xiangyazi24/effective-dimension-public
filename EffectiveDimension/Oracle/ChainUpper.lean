/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.Basic
import KolmogorovMathlib.Oracle.Universal.Enumeration
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.AlgorithmicProbability.KraftChaitin
import KolmogorovMathlib.AlgorithmicProbability.PairProjection
import KolmogorovMathlib.AlgorithmicProbability.ConditionalCoding
import KolmogorovMathlib.AlgorithmicRandomness.StageComputable
import KolmogorovMathlib.AlgorithmicRandomness.OracleComputability
import KolmogorovMathlib.Prefix.ConditionalSymmetry

/-!
# The upper chain rule for conditional prefix complexity relative to an oracle

A two-stage conditional prefix machine reads a program for a first string `v` given the
condition, then a program for a second string `u` given the condition enriched by `v` and
the length of the first program, and outputs the pair. One oracle-relative evaluator
dovetails both stages (the split point and the two computation bounds are searched
jointly), and for each condition its domain is prefix-free. Consequently the optimal
relative machine satisfies the upper direction of the chain rule:

* `oracle_chain_upper`: `K^A(⟨v, u⟩ | z) ≤ K^A(v | z) + K^A(u | z, v, K^A(v | z)) + a` with
  a constant `a` independent of all strings; this is the oracle-relative form of the upper
  chain rule for conditional prefix complexity, with the first-component complexity value
  taken to be its exact value.

Reference: J. H. Lutz and N. Lutz (2018), arXiv:1511.00442, conditional string chain rule.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

/-- A bounded observation of a conditional decompressor through a characteristic
oracle, as used in the staged prefix chain rule (Lutz–Lutz, 2018). -/
private noncomputable def pairStageObservation
    (A : Set ℕ) (e t : ℕ) (p z : BitString) : Option BitString :=
  (oracleStage A t e (Encodable.encode (p, z))).map
    (fun v => (Encodable.decode v : Option BitString).getD [])

/-- Every bounded observation comes from an actual computation of the
represented conditional machine (Lutz–Lutz, 2018). -/
private lemma pairStageObservation_sound
    {A : Set ℕ} {e : ℕ} {U : Map}
    (he : ∀ n v, v ∈ mapToNatFun U n ↔
      ∃ t, oracleStage A t e n = some v)
    {t : ℕ} {p z x : BitString}
    (h : pairStageObservation A e t p z = some x) :
    produces U p z x := by
  unfold pairStageObservation at h
  obtain ⟨v, hv, hdec⟩ := Option.map_eq_some_iff.mp h
  have hencoded :
      mapToNatFun U (Encodable.encode (p, z)) =
        (U (p, z)).map Encodable.encode := by
    simp only [mapToNatFun, Encodable.encodek, Part.ofOption, Part.bind_some]
  have hmem : v ∈ (U (p, z)).map Encodable.encode := by
    rw [← hencoded]
    exact (he _ _).mpr ⟨t, hv⟩
  obtain ⟨x', hx', hencode⟩ := (Part.mem_map_iff _).mp hmem
  have hsame : x' = x := by
    rw [← hencode] at hdec
    simpa using hdec
  rw [hsame] at hx'
  exact hx'

/-- Every computation of the represented machine appears at some bounded
oracle observation (Lutz–Lutz, 2018). -/
private lemma pairStageObservation_complete
    {A : Set ℕ} {e : ℕ} {U : Map}
    (he : ∀ n v, v ∈ mapToNatFun U n ↔
      ∃ t, oracleStage A t e n = some v)
    {p z x : BitString} (h : produces U p z x) :
    ∃ t, pairStageObservation A e t p z = some x := by
  have hencoded :
      mapToNatFun U (Encodable.encode (p, z)) =
        (U (p, z)).map Encodable.encode := by
    simp only [mapToNatFun, Encodable.encodek, Part.ofOption, Part.bind_some]
  have hmem : Encodable.encode x ∈
      mapToNatFun U (Encodable.encode (p, z)) := by
    rw [hencoded]
    exact Part.mem_map Encodable.encode h
  obtain ⟨t, ht⟩ := (he _ _).mp hmem
  refine ⟨t, ?_⟩
  simp only [pairStageObservation, ht, Option.map_some, Encodable.encodek,
    Option.getD_some]

/-- A bounded two-stage observation searches a split and two independent
computation bounds; the second condition includes the first output and the
length of its program (Lutz–Lutz, 2018). -/
private noncomputable def pairStageOut
    (A : Set ℕ) (e : ℕ)
    (ctx : BitString → BitString → ℕ → BitString)
    (w z : BitString) (n : ℕ) : Option BitString :=
  if n.unpair.1 ≤ w.length then
    (pairStageObservation A e n.unpair.2.unpair.1
      (w.take n.unpair.1) z).bind (fun x =>
      (pairStageObservation A e n.unpair.2.unpair.2
        (w.drop n.unpair.1) (ctx z x n.unpair.1)).map
          (fun y => pairCode x y))
  else none

/-- Searching all bounded two-stage observations defines a partial conditional
machine (Lutz–Lutz, 2018). -/
private noncomputable def pairStageSearch
    (A : Set ℕ) (e : ℕ)
    (ctx : BitString → BitString → ℕ → BitString) : Map :=
  fun wz => Nat.rfindOpt (pairStageOut A e ctx wz.1 wz.2)

/-- Any successful bounded two-stage observation realizes the relational
two-stage pair specification (Lutz–Lutz, 2018). -/
private lemma pairStageOut_sound
    {A : Set ℕ} {e : ℕ} {U : Map}
    {ctx : BitString → BitString → ℕ → BitString}
    (he : ∀ n v, v ∈ mapToNatFun U n ↔
      ∃ t, oracleStage A t e n = some v)
    (hpre : IsPrefixMachine U)
    {w z out : BitString} {n : ℕ}
    (h : pairStageOut A e ctx w z n = some out) :
    out ∈ condTwoStagePairBuilder U ctx (w, z) := by
  unfold pairStageOut at h
  by_cases hi : n.unpair.1 ≤ w.length
  · rw [ite_eq_left hi] at h
    obtain ⟨x, hx, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, hout⟩ := Option.map_eq_some_iff.mp hrest
    apply (mem_condTwoStagePairBuilder_iff hpre).mpr
    change ∃ p q x y : BitString,
      w = p ++ q ∧ produces U p z x ∧
      produces U q (ctx z x p.length) y ∧
      out = pairCode x y
    refine ⟨w.take n.unpair.1, w.drop n.unpair.1,
      x, y, (List.take_append_drop _ _).symm,
      pairStageObservation_sound he hx, ?_, hout.symm⟩
    have hlen : (w.take n.unpair.1).length = n.unpair.1 := by
      simp only [List.length_take, Nat.min_eq_left hi]
    rw [hlen]
    exact pairStageObservation_sound he hy
  · simp [hi] at h

/-- Every relational two-stage computation has a successful bounded
observation, using independent stage bounds (Lutz–Lutz, 2018). -/
private lemma pairStageOut_complete
    {A : Set ℕ} {e : ℕ} {U : Map}
    {ctx : BitString → BitString → ℕ → BitString}
    (he : ∀ n v, v ∈ mapToNatFun U n ↔
      ∃ t, oracleStage A t e n = some v)
    (hpre : IsPrefixMachine U)
    {w z out : BitString}
    (h : out ∈ condTwoStagePairBuilder U ctx (w, z)) :
    ∃ n, pairStageOut A e ctx w z n = some out := by
  have hs := (mem_condTwoStagePairBuilder_iff hpre).mp h
  change ∃ p q x y : BitString,
    w = p ++ q ∧ produces U p z x ∧
    produces U q (ctx z x p.length) y ∧
    out = pairCode x y at hs
  obtain ⟨p, q, x, y, hw, hp, hq, hout⟩ := hs
  obtain ⟨t₁, ht₁⟩ := pairStageObservation_complete he hp
  obtain ⟨t₂, ht₂⟩ := pairStageObservation_complete he hq
  refine ⟨Nat.pair p.length (Nat.pair t₁ t₂), ?_⟩
  rw [hw, hout]
  have hlen : p.length ≤ (p ++ q).length := by simp
  simp only [pairStageOut, Nat.unpair_pair, ite_eq_left hlen,
    List.take_left, List.drop_left, ht₁, Option.bind_some,
    ht₂, Option.map_some]

/-- The bounded oracle search has exactly the graph of the two-stage
relational pair builder (Lutz–Lutz, 2018). -/
private theorem pairStageSearch_eq_builder
    {A : Set ℕ} {e : ℕ} {U : Map}
    {ctx : BitString → BitString → ℕ → BitString}
    (he : ∀ n v, v ∈ mapToNatFun U n ↔
      ∃ t, oracleStage A t e n = some v)
    (hpre : IsPrefixMachine U) :
    pairStageSearch A e ctx = condTwoStagePairBuilder U ctx := by
  funext wz
  obtain ⟨w, z⟩ := wz
  apply Part.ext
  intro out
  constructor
  · intro h
    change out ∈ Nat.rfindOpt (pairStageOut A e ctx w z) at h
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
    exact pairStageOut_sound he hpre (Option.mem_def.mp hn)
  · intro h
    obtain ⟨n, hn⟩ := pairStageOut_complete he hpre h
    have hd : (Nat.rfindOpt (pairStageOut A e ctx w z)).Dom :=
      Nat.rfindOpt_dom.mpr ⟨n, out, Option.mem_def.mpr hn⟩
    obtain ⟨out', hout'⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec hout'
    have hb := pairStageOut_sound he hpre (Option.mem_def.mp hn')
    have heq : out' = out := Part.mem_unique hb h
    rw [heq] at hout'
    exact hout'

/-- Bounded option-valued computations can be sequenced relative to the same
oracle, with the first output supplied to the second (Lutz–Lutz, 2018). -/
private lemma computableIn_option_bind
    {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)}
    {f : α → Option β} {g : α → β → Option γ}
    (b : β) (hf : ComputableIn O f) (hg : ComputableIn₂ O g) :
    ComputableIn O (fun a => (f a).bind (g a)) := by
  have hd : Computable (fun o : Option β => o.getD b) :=
    Computable.option_getD Computable.id (Computable.const b)
  have hv : ComputableIn O (fun a => g a ((f a).getD b)) :=
    hg.comp (Computable.id.computableIn) (hd.computableIn.comp hf)
  have hisSome : Computable
      (fun p : Option β × Option γ => p.1.isSome) :=
    Primrec.option_isSome.to_comp.comp Computable.fst
  have hk : Computable
      (fun p : Option β × Option γ =>
        if p.1.isSome then p.2 else none) :=
    (Computable.cond hisSome Computable.snd
      (Computable.const none)).of_eq (fun p => by cases p.1 <;> rfl)
  refine (hk.computableIn.comp (hf.pair hv)).of_eq ?_
  intro a
  cases h : f a <;> simp

/-- Bounded numerical oracle evaluation, followed by decoding, is uniformly
computable in the characteristic oracle (Lutz–Lutz, 2018). -/
private lemma pairStageObservation_computableIn (A : Set ℕ) (e : ℕ) :
    ComputableIn {charOracle A}
      (fun t : ℕ × (BitString × BitString) =>
        pairStageObservation A e t.1 t.2.1 t.2.2) := by
  have hi : Computable (fun t : ℕ × (BitString × BitString) =>
      (t.1, e, Encodable.encode t.2)) :=
    Computable.fst.pair ((Computable.const e).pair
      (Computable.encode.comp Computable.snd))
  have hd : Computable
      (fun v : ℕ => (Encodable.decode v : Option BitString).getD []) :=
    Computable.option_getD Computable.decode (Computable.const [])
  have hm : Computable
      (fun o : Option ℕ => o.map
        (fun v => (Encodable.decode v : Option BitString).getD [])) :=
    Computable.option_map Computable.id (hd.comp Computable.snd).to₂
  exact (hm.computableIn.comp
    ((oracleStage_computable A).comp hi.computableIn)).of_eq
      (fun _ => rfl)

/-- The first bounded stage of a concatenated program is computable relative
to the same oracle (Lutz–Lutz, 2018). -/
private lemma pairStageFirst_computableIn (A : Set ℕ) (e : ℕ) :
    ComputableIn {charOracle A}
      (fun t : (BitString × BitString) × ℕ =>
        pairStageObservation A e t.2.unpair.2.unpair.1
          (t.1.1.take t.2.unpair.1) t.1.2) := by
  have hs : Computable
      (fun t : (BitString × BitString) × ℕ => t.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have ht : Computable
      (fun t : (BitString × BitString) × ℕ =>
        t.2.unpair.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  have htake : Computable₂
      (fun (w : BitString) (n : ℕ) => w.take n) :=
    (Primrec.list_take.comp Primrec.snd Primrec.fst).to_comp
  have hp : Computable
      (fun t : (BitString × BitString) × ℕ =>
        t.1.1.take t.2.unpair.1) :=
    htake.comp (Computable.fst.comp Computable.fst) hs
  have hi : Computable
      (fun t : (BitString × BitString) × ℕ =>
        (t.2.unpair.2.unpair.1, (t.1.1.take t.2.unpair.1, t.1.2))) :=
    ht.pair (hp.pair (Computable.snd.comp Computable.fst))
  have hresult :=
    (pairStageObservation_computableIn A e).comp hi.computableIn
  exact hresult

/-- The second bounded stage and the pair encoder are computable relative to
the same oracle (Lutz–Lutz, 2018). -/
private lemma pairStageSecond_computableIn (A : Set ℕ) (e : ℕ)
    (ctx : BitString → BitString → ℕ → BitString)
    (hctx : Computable
      (fun t : (BitString × BitString) × ℕ =>
        ctx t.1.1 t.1.2 t.2)) :
    ComputableIn {charOracle A}
      (fun tx : ((BitString × BitString) × ℕ) × BitString =>
        (pairStageObservation A e tx.1.2.unpair.2.unpair.2
          (tx.1.1.1.drop tx.1.2.unpair.1)
          (ctx tx.1.1.2 tx.2 tx.1.2.unpair.1)).map
            (fun y => pairCode tx.2 y)) := by
  have hs : Computable
      (fun t : (BitString × BitString) × ℕ => t.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have ht : Computable
      (fun t : (BitString × BitString) × ℕ =>
        t.2.unpair.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  have hdrop : Computable₂
      (fun (w : BitString) (n : ℕ) => w.drop n) :=
    (Primrec.list_drop.comp Primrec.snd Primrec.fst).to_comp
  have hq : Computable
      (fun t : (BitString × BitString) × ℕ =>
        t.1.1.drop t.2.unpair.1) :=
    hdrop.comp (Computable.fst.comp Computable.fst) hs
  have hc : Computable
      (fun tx : ((BitString × BitString) × ℕ) × BitString =>
        ctx tx.1.1.2 tx.2 tx.1.2.unpair.1) :=
    hctx.comp (((Computable.snd.comp
        (Computable.fst.comp Computable.fst)).pair Computable.snd).pair
          (hs.comp Computable.fst))
  have hi : Computable
      (fun tx : ((BitString × BitString) × ℕ) × BitString =>
        (tx.1.2.unpair.2.unpair.2,
          (tx.1.1.1.drop tx.1.2.unpair.1,
            ctx tx.1.1.2 tx.2 tx.1.2.unpair.1))) :=
    (ht.comp Computable.fst).pair
      ((hq.comp Computable.fst).pair hc)
  have hsecond : ComputableIn {charOracle A}
      (fun tx : ((BitString × BitString) × ℕ) × BitString =>
        pairStageObservation A e tx.1.2.unpair.2.unpair.2
          (tx.1.1.1.drop tx.1.2.unpair.1)
          (ctx tx.1.1.2 tx.2 tx.1.2.unpair.1)) := by
    have hcomposite :=
      (pairStageObservation_computableIn A e).comp hi.computableIn
    exact hcomposite
  have hmap : Computable
      (fun p : BitString × Option BitString =>
        p.2.map (fun y => pairCode p.1 y)) :=
    Computable.option_map Computable.snd
      (pairCode_computable.comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  have hresult :=
    hmap.computableIn.comp
      (ComputableIn.snd.pair hsecond)
  exact hresult

/-- Joining the bounded stages yields a uniformly oracle-computable partial
pair observation (Lutz–Lutz, 2018). -/
private lemma pairStageBody_computableIn (A : Set ℕ) (e : ℕ)
    (ctx : BitString → BitString → ℕ → BitString)
    (hctx : Computable
      (fun t : (BitString × BitString) × ℕ =>
        ctx t.1.1 t.1.2 t.2)) :
    ComputableIn {charOracle A}
      (fun t : (BitString × BitString) × ℕ =>
        (pairStageObservation A e t.2.unpair.2.unpair.1
          (t.1.1.take t.2.unpair.1) t.1.2).bind (fun x =>
          (pairStageObservation A e t.2.unpair.2.unpair.2
            (t.1.1.drop t.2.unpair.1)
            (ctx t.1.2 x t.2.unpair.1)).map (fun y => pairCode x y))) := by
  have hsecond : ComputableIn₂ {charOracle A}
      (fun (t : (BitString × BitString) × ℕ) (x : BitString) =>
        (pairStageObservation A e t.2.unpair.2.unpair.2
          (t.1.1.drop t.2.unpair.1)
          (ctx t.1.2 x t.2.unpair.1)).map (fun y => pairCode x y)) :=
    (pairStageSecond_computableIn A e ctx hctx).to₂
  exact computableIn_option_bind
    (α := (BitString × BitString) × ℕ)
    (β := BitString) (γ := BitString) (O := {charOracle A})
    (f := fun t =>
      pairStageObservation A e t.2.unpair.2.unpair.1
        (t.1.1.take t.2.unpair.1) t.1.2)
    (g := fun t x =>
      (pairStageObservation A e t.2.unpair.2.unpair.2
        (t.1.1.drop t.2.unpair.1)
        (ctx t.1.2 x t.2.unpair.1)).map (fun y => pairCode x y))
    [] (pairStageFirst_computableIn A e) hsecond

/-- Each bounded candidate of the two-stage oracle search is uniformly
computable relative to that oracle (Lutz–Lutz, 2018). -/
private lemma pairStageOut_computableIn (A : Set ℕ) (e : ℕ)
    (ctx : BitString → BitString → ℕ → BitString)
    (hctx : Computable
      (fun t : (BitString × BitString) × ℕ =>
        ctx t.1.1 t.1.2 t.2)) :
    ComputableIn {charOracle A}
      (fun t : (BitString × BitString) × ℕ =>
        pairStageOut A e ctx t.1.1 t.1.2 t.2) := by
  have hs : Computable
      (fun t : (BitString × BitString) × ℕ => t.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hle : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
    obtain ⟨_, h⟩ := Primrec.nat_le
    exact Computable.of_eq h.to_comp (fun p => by congr)
  have hg : Computable
      (fun t : (BitString × BitString) × ℕ =>
        decide (t.2.unpair.1 ≤ t.1.1.length)) := by
    have hword : Computable
        (fun t : (BitString × BitString) × ℕ => t.1.1) :=
      Computable.fst.comp Computable.fst
    have hcomposite := hle.comp (hs.pair (Computable.list_length.comp hword))
    exact hcomposite
  have hchoose : Computable
      (fun p : Bool × Option BitString =>
        if p.1 then p.2 else none) :=
    (Computable.cond Computable.fst Computable.snd
      (Computable.const none)).of_eq
        (fun p => by cases p.1 <;> rfl)
  have hinput : ComputableIn {charOracle A}
      (fun t : (BitString × BitString) × ℕ =>
        (decide (t.2.unpair.1 ≤ t.1.1.length),
          (pairStageObservation A e t.2.unpair.2.unpair.1
            (t.1.1.take t.2.unpair.1) t.1.2).bind (fun x =>
            (pairStageObservation A e t.2.unpair.2.unpair.2
              (t.1.1.drop t.2.unpair.1)
              (ctx t.1.2 x t.2.unpair.1)).map
                (fun y => pairCode x y)))) := by
    have hcomposite :=
      hg.computableIn.pair (pairStageBody_computableIn A e ctx hctx)
    exact hcomposite
  have hcomposite2 := hchoose.computableIn.comp hinput
  refine hcomposite2.of_eq ?_
  intro t
  simp only [pairStageOut, decide_eq_true_eq]

/-- The two-stage search is a partial conditional map computable relative to
the same oracle (Lutz–Lutz, 2018). -/
private theorem pairStageSearch_partrecIn (A : Set ℕ) (e : ℕ)
    (ctx : BitString → BitString → ℕ → BitString)
    (hctx : Computable
      (fun t : (BitString × BitString) × ℕ =>
        ctx t.1.1 t.1.2 t.2)) :
    PartrecIn {charOracle A} (pairStageSearch A e ctx) := by
  exact PartrecIn.rfindOpt
    (pairStageOut_computableIn A e ctx hctx).to₂

/-- The relational two-stage builder preserves computability in the same
characteristic oracle, for any oracle-computable prefix machine
(Lutz–Lutz, 2018). -/
private theorem condTwoStagePairBuilder_isDecompressorIn (A : Set ℕ)
    (U : Map) (hU : IsDecompressorIn (charOracle A) U)
    (hpre : IsPrefixMachine U)
    (ctx : BitString → BitString → ℕ → BitString)
    (hctx : Computable
      (fun t : (BitString × BitString) × ℕ =>
        ctx t.1.1 t.1.2 t.2)) :
    IsDecompressorIn (charOracle A)
      (condTwoStagePairBuilder U ctx) := by
  obtain ⟨e, he⟩ :=
    oracleStage_universal A (mapToNatFun U) hU
  have hsearch :
      pairStageSearch A e ctx = condTwoStagePairBuilder U ctx :=
    pairStageSearch_eq_builder he hpre
  rw [← hsearch]
  exact (isDecompressorIn_iff_partrecIn (charOracle A)
    (pairStageSearch A e ctx)).mpr
      (pairStageSearch_partrecIn A e ctx hctx)

/-- The upper conditional prefix chain rule relative to any characteristic
oracle, with one uniform additive constant and the exact first-component
complexity in the second context (Lutz–Lutz, 2018). -/
theorem oracle_chain_upper (A : Set ℕ) :
    ∃ a : ℕ, ∀ z v u : BitString,
      oraclePrefixComplexity A (pairCode v u) z ≤
        oraclePrefixComplexity A v z +
        oraclePrefixComplexity A u
          (Kolmogorov.prefixCondComplexityContext z v
            (oraclePrefixComplexity A v z).toNat) +
        (a : ENat) := by
  let U := optimalOraclePrefix A
  have hU : IsOptimalOraclePrefix A U :=
    exists_optimalOraclePrefix_spec A
  let M := condTwoStagePairBuilder U prefixCondComplexityContext
  have hM : IsDecompressorIn (charOracle A) M :=
    condTwoStagePairBuilder_isDecompressorIn A U hU.1 hU.2.1
      prefixCondComplexityContext prefixCondComplexityContext_computable
  have hMpre : IsPrefixMachine M :=
    condTwoStagePairBuilder_isPrefixMachine hU.2.1
  obtain ⟨a, ha⟩ := hU.2.2 M hM hMpre
  refine ⟨a, ?_⟩
  intro z v u
  have hKv : KP U v z ≠ ⊤ :=
    exists_optimalOraclePrefix_finite A v z
  obtain ⟨p, hp, hplen⟩ :=
    exists_program_of_KP_ne_top (M := U) (x := v) (y := z) hKv
  have hpLen : (p.length : ENat) = KP U v z := hplen
  have hplen_nat :
      p.length = (oraclePrefixComplexity A v z).toNat := by
    have heq : (p.length : ENat) =
        ((oraclePrefixComplexity A v z).toNat : ENat) := by
      calc
        (p.length : ENat) = oraclePrefixComplexity A v z := hpLen
        _ = ((oraclePrefixComplexity A v z).toNat : ENat) :=
          (ENat.natCast_toNat
            (exists_optimalOraclePrefix_finite A v z)).symm
    exact_mod_cast heq
  have hKu : KP U u
      (prefixCondComplexityContext z v
        (oraclePrefixComplexity A v z).toNat) ≠ ⊤ :=
    exists_optimalOraclePrefix_finite A u
      (prefixCondComplexityContext z v
        (oraclePrefixComplexity A v z).toNat)
  obtain ⟨q, hq, hqlen⟩ :=
    exists_program_of_KP_ne_top (M := U) (x := u)
      (y := prefixCondComplexityContext z v
        (oraclePrefixComplexity A v z).toNat) hKu
  have hqLen : (q.length : ENat) = KP U u
      (prefixCondComplexityContext z v
        (oraclePrefixComplexity A v z).toNat) := hqlen
  have hq' :
      produces U q (prefixCondComplexityContext z v p.length) u := by
    rw [hplen_nat]
    exact hq
  have hpair := KP_condTwoStagePairBuilder_le_of_produces
    (U := U) (ctx := prefixCondComplexityContext) hU.2.1 hp hq'
  calc
    oraclePrefixComplexity A (pairCode v u) z =
        KP U (pairCode v u) z := rfl
    _ ≤ KP M (pairCode v u) z + (a : ENat) :=
      ha (pairCode v u) z
    _ ≤ ((p.length + q.length : ℕ) : ENat) + (a : ENat) :=
      add_le_add hpair le_rfl
    _ = oraclePrefixComplexity A v z +
        oraclePrefixComplexity A u
          (prefixCondComplexityContext z v
            (oraclePrefixComplexity A v z).toNat) +
        (a : ENat) := by
      rw [Nat.cast_add, hpLen, hqLen]
      rfl

end Kolmogorov.PointToSet
