/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationEffectiveHitting
import EffectiveDimension.Line.LineEnumerationHittingCosts
import EffectiveDimension.UniformOracle.Approximation
import KolmogorovMathlib.AlgorithmicStatistics.TwoPart.ModelsToSets2
import Mathlib.Data.Finset.Lattice.Fold

namespace Kolmogorov.PointToSet
open scoped Computability ENNReal
noncomputable section
-- Reverse-dedup-reverse preserves the first occurrence of each emitted word.
private def distinctPrefix (f : ℕ → Option BitString) (n : ℕ) : List BitString :=
  (enumerationPrefix f n).reverse.dedup.reverse
private theorem distinctPrefix_computable {α : Type*} [Primcodable α]
    (f : α → ℕ → Option BitString)
    (hf : Computable (fun z : α × ℕ => f z.1 z.2)) :
    Computable (fun z : α × ℕ => distinctPrefix (f z.1) z.2) := by
  let X := α × ℕ
  let Y := X × (ℕ × List BitString)
  have ha : Computable (fun z : Y => z.1.1) := Computable.fst.comp Computable.fst
  have hn : Computable (fun z : Y => z.2.1) := Computable.fst.comp Computable.snd
  have hl : Computable (fun z : Y => z.2.2) := Computable.snd.comp Computable.snd
  have ho : Computable (fun z : Y => f z.1.1 z.2.1) := hf.comp (ha.pair hn)
  have hc : Computable₂ (fun (z : Y) (w : BitString) => z.2.2 ++ [w]) :=
    (Computable.list_concat.comp (hl.comp Computable.fst) Computable.snd).to₂
  have hs : Computable (fun z : Y => z.2.2 ++ (f z.1.1 z.2.1).toList) :=
    (Computable.option_casesOn ho hl hc).of_eq fun z => by
      cases f z.1.1 z.2.1 <;> simp
  have hraw : Computable (fun z : X => enumerationPrefix (f z.1) z.2) := by
    refine (Computable.nat_rec (Computable.snd : Computable (@Prod.snd α ℕ))
      (Computable.const ([] : List BitString)) hs.to₂).of_eq fun z => ?_
    change Nat.rec [] (fun n xs => xs ++ (f z.1 n).toList) z.2 =
      enumerationPrefix (f z.1) z.2
    induction z.2 with
    | zero => rfl
    | succ n ih => exact congrArg (fun xs => xs ++ (f z.1 n).toList) ih
  exact Computable.list_reverse.comp
    (Kolmogorov.dedup_primrec.to_comp.comp (Computable.list_reverse.comp hraw))
private theorem distinctPrefix_mem (f : ℕ → Option BitString) (n : ℕ) (w : BitString) :
    w ∈ distinctPrefix f n ↔ ∃ j < n, f j = some w := by
  simpa only [distinctPrefix, List.mem_reverse, List.mem_dedup] using enumerationPrefix_mem f n w
private theorem distinctPrefix_nodup (f : ℕ → Option BitString) (n : ℕ) :
    (distinctPrefix f n).Nodup :=
  List.nodup_reverse.mpr (List.nodup_dedup _)
private theorem distinctPrefix_prefix (f : ℕ → Option BitString) {s t : ℕ}
    (h : s ≤ t) : distinctPrefix f s <+: distinctPrefix f t := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ t _ ih =>
    apply ih.trans
    cases he : f t with
    | none => exact ⟨[], by simp [distinctPrefix, enumerationPrefix, he]⟩
    | some w =>
      have hr : (enumerationPrefix f (t+1)).reverse = w :: (enumerationPrefix f t).reverse := by
        simp [enumerationPrefix, he, List.reverse_append]
      by_cases hw : w ∈ (enumerationPrefix f t).reverse
      · exact ⟨[], by simp only [distinctPrefix, hr, List.dedup_cons_of_mem hw, List.append_nil]⟩
      · exact ⟨[w], by simp only [distinctPrefix, hr, List.dedup_cons_of_notMem hw, List.reverse_cons]⟩
private theorem distinctPrefix_congr {f g : ℕ → Option BitString} (n : ℕ)
    (h : ∀ j < n, f j = g j) : distinctPrefix f n = distinctPrefix g n := by
  have he : enumerationPrefix f n = enumerationPrefix g n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [enumerationPrefix]
      rw [ih (fun j hj => h j (by omega)), h n (by omega)]
  simp only [distinctPrefix, he]
private theorem distinctPrefix_stabilizes (f : ℕ → Option BitString)
    (U : Finset BitString) (hU : ∀ w, w ∈ U ↔ ∃ j, f j = some w) :
    ∃ t, (distinctPrefix f t).toFinset = U ∧
      ∀ s, distinctPrefix f s <+: distinctPrefix f t := by
  classical
  let time (w : BitString) : ℕ :=
    if hw : w ∈ U then Classical.choose ((hU w).mp hw) else 0
  let t := U.sup time + 1
  have hsub (s : ℕ) : (distinctPrefix f s).toFinset ⊆ U := by
    intro w hw
    obtain ⟨j, _, hj⟩ := (distinctPrefix_mem f s w).mp (List.mem_toFinset.mp hw)
    exact (hU w).mpr ⟨j, hj⟩
  have hcover : U ⊆ (distinctPrefix f t).toFinset := by
    intro w hw
    have hj : f (time w) = some w := by
      dsimp only [time]
      rw [dite_eq_left hw]
      exact Classical.choose_spec ((hU w).mp hw)
    have ht : time w < t := Nat.lt_succ_of_le (Finset.le_sup (f := time) hw)
    exact List.mem_toFinset.mpr ((distinctPrefix_mem f t w).mpr ⟨time w, ht, hj⟩)
  have heq := Finset.Subset.antisymm (hsub t) hcover
  refine ⟨t, heq, fun s => ?_⟩
  by_cases hs : s ≤ t
  · exact distinctPrefix_prefix f hs
  · have hp := distinctPrefix_prefix f (le_of_not_ge hs)
    have hle : (distinctPrefix f s).length ≤ (distinctPrefix f t).length := by
      rw [← List.toFinset_card_of_nodup (distinctPrefix_nodup f s),
        ← List.toFinset_card_of_nodup (distinctPrefix_nodup f t), heq]
      exact Finset.card_le_card (hsub s)
    exact (hp.eq_of_length_le hle) ▸ (show distinctPrefix f t <+: distinctPrefix f t from ⟨[], by simp⟩)
private def poolStage (l : List ℕ) (k i : ℕ) : Option BitString :=
  (Encodable.decode (α := BitString) i.unpair.2).bind fun p =>
    if p.length ≤ k then uApprox (l.take i.unpair.1) (p, []) else none
private theorem poolStage_computable :
    Computable (fun z : (List ℕ × ℕ) × ℕ => poolStage z.1.1 z.1.2 z.2) := by
  let X := (List ℕ × ℕ) × ℕ
  let Y := X × BitString
  have hi : Primrec (fun z : X => z.2.unpair) := Primrec.unpair.comp Primrec.snd
  have hdec : Computable (fun z : X => Encodable.decode (α := BitString) z.2.unpair.2) :=
    Computable.decode.comp (Primrec.snd.comp hi).to_comp
  have hl : Primrec (fun z : Y => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec (fun z : Y => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec (fun z : Y => z.1.2.unpair.1) :=
    Primrec.fst.comp (hi.comp Primrec.fst)
  have htake := Primrec.list_take.comp ht hl
  have hrun := primrec_uApprox htake
    (Primrec.snd.pair (Primrec.const ([] : BitString)))
  have htest := Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.snd) hk
  have hbody : Computable (fun z : Y =>
      if z.2.length ≤ z.1.1.2 then
        uApprox (z.1.1.1.take z.1.2.unpair.1) (z.2, []) else none) :=
    (Primrec.cond htest hrun (Primrec.const none)).to_comp.of_eq fun z => by
      simp only [cond_eq_ite, decide_eq_true_eq]
  exact (Computable.option_bind hdec hbody.to₂).of_eq fun _ => rfl
private def oraclePoolStage (A : Set ℕ) (k i : ℕ) : Option BitString :=
  poolStage (charPrefix A i) k i
private def oraclePool (A : Set ℕ) (k t : ℕ) : List BitString :=
  distinctPrefix (oraclePoolStage A k) t
private def finitePool (l : List ℕ) (k t : ℕ) : List BitString :=
  distinctPrefix (poolStage l k) t
private theorem finitePool_computable :
    Computable (fun z : (List ℕ × ℕ) × ℕ => finitePool z.1.1 z.1.2 z.2) :=
  distinctPrefix_computable (fun z : List ℕ × ℕ => poolStage z.1 z.2) poolStage_computable
private theorem finitePool_char (A : Set ℕ) (k t u : ℕ) (ht : t ≤ u) :
    finitePool (charPrefix A u) k t = oraclePool A k t := by
  unfold finitePool oraclePool
  apply distinctPrefix_congr
  intro j hj
  unfold oraclePoolStage poolStage
  rw [take_charPrefix A ((Nat.unpair_left_le j).trans (hj.le.trans ht)),
    take_charPrefix A (Nat.unpair_left_le j)]
private theorem oraclePoolStage_sound (A : Set ℕ) (k i : ℕ) {w : BitString}
    (hw : oraclePoolStage A k i = some w) : uK A w [] ≤ k := by
  unfold oraclePoolStage poolStage at hw
  obtain ⟨p, _, hp⟩ := Option.bind_eq_some_iff.mp hw
  by_cases hlen : p.length ≤ k
  · rw [ite_eq_left hlen, take_charPrefix A (Nat.unpair_left_le i)] at hp
    have hprod := uApprox_sound A i.unpair.1 (p, []) w hp
    have hK := KP_le_programLength_of_produces hprod
    rw [← uK_coe] at hK
    exact (ENat.natCast_le_natCast.mp hK).trans hlen
  · simp [hlen] at hp
private theorem oraclePoolStage_complete (A : Set ℕ) (k : ℕ) (w : BitString)
    (hw : uK A w [] ≤ k) :
    ∃ i, oraclePoolStage A k i = some w := by
  obtain ⟨p, hp, hplen⟩ :=
    exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top A w [])
  rw [← uK_coe] at hplen
  have hlen : p.length ≤ k := (ENat.natCast_inj.mp hplen).trans_le hw
  obtain ⟨u, hu⟩ := uApprox_complete A (p, []) w hp
  let i := Nat.pair u (Encodable.encode p)
  refine ⟨i, ?_⟩
  unfold oraclePoolStage poolStage
  simp only [i, Nat.unpair_pair, Encodable.encodek, Option.bind_some, ite_eq_left hlen]
  rw [take_charPrefix A (Nat.left_le_pair u (Encodable.encode p))]
  exact hu u le_rfl
private theorem oraclePool_stabilizes (A : Set ℕ) (k : ℕ) :
    ∃ t, (∀ s, oraclePool A k s <+: oraclePool A k t) ∧
      (∀ w, w ∈ oraclePool A k t ↔ uK A w [] ≤ k) ∧
      (oraclePool A k t).length < 2 ^ (k+1) := by
  classical
  let V := generatedWords (uniformOraclePrefix A) [] k
  let U := V.filter (fun w => uK A w [] ≤ k)
  have hV (w : BitString) (hw : uK A w [] ≤ k) : w ∈ V := by
    obtain ⟨p, hp, hplen⟩ :=
      exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top A w [])
    rw [← uK_coe] at hplen
    have hlen : p.length ≤ k := (ENat.natCast_inj.mp hplen).trans_le hw
    change w ∈ generatedWords (uniformOraclePrefix A) [] k
    rw [generatedWords, List.mem_toFinset, List.mem_filterMap]
    exact ⟨p, mem_programsLe k p hlen, progToOut_eq_some.mpr hp⟩
  have hU (w : BitString) : w ∈ U ↔ uK A w [] ≤ k := by
    constructor
    · intro hw
      exact (Finset.mem_filter.mp hw).2
    · intro hw
      exact Finset.mem_filter.mpr ⟨hV w hw, hw⟩
  obtain ⟨t, ht, hp⟩ := distinctPrefix_stabilizes (oraclePoolStage A k) U
    (fun w => (hU w).trans ⟨oraclePoolStage_complete A k w,
      fun ⟨i, hi⟩ => oraclePoolStage_sound A k i hi⟩)
  have hcard : U.card < 2 ^ (k+1) := calc
    _ ≤ V.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (programsLe k).length := card_generatedWordsLe _ _ _
    _ < (programsLe k).length + 1 := Nat.lt_succ_self _
    _ = _ := length_programsLe_add_one k
  refine ⟨t, hp, fun w => ?_, ?_⟩
  · change w ∈ distinctPrefix (oraclePoolStage A k) t ↔ _
    rw [← List.mem_toFinset, ht]
    exact hU w
  · change (distinctPrefix (oraclePoolStage A k) t).length < _
    rw [← List.toFinset_card_of_nodup (distinctPrefix_nodup _ _), ht]
    exact hcard
private def hitScale (a : BitString) : ℕ := decodeBits (decodeFirst a)
private def hitBudget (a : BitString) : ℕ := hitScale (decodeSecond a)
private def hitLevel (a : BitString) : ℕ :=
  min (decodeBits (decodeSecond (decodeSecond a))) (hitBudget a + 1)
private def hitPrecision (B : ℕ) (a : BitString) : ℕ := hitScale a / (B+1) - 2
private def hitRounds (a : BitString) : ℕ := lineEnumerationHittingRounds 0 (hitScale a)
private theorem hitScale_computable : Computable hitScale :=
  decodeBits_computable.comp decodeFirst_computable
private theorem hitBudget_computable : Computable hitBudget :=
  hitScale_computable.comp decodeSecond_computable
private theorem hitLevel_computable : Computable hitLevel := by
  have hx := decodeBits_computable.comp (decodeSecond_computable.comp decodeSecond_computable)
  have hy := Computable.succ.comp hitBudget_computable
  exact (Computable.cond (Primrec.nat_le.decide.to_comp.comp hx hy) hx hy).of_eq fun _ => by
    simp only [hitLevel, cond_eq_ite, decide_eq_true_eq, min_def]
private theorem hitPrecision_computable (B : ℕ) : Computable (hitPrecision B) :=
  Primrec.nat_sub.to_comp.comp
    (Primrec.nat_div.to_comp.comp hitScale_computable (Computable.const (B+1)))
    (Computable.const 2)
private theorem hitRounds_computable : Computable hitRounds := by
  exact (Computable.succ.comp (Primrec.nat_mul.to_comp.comp
    (Computable.const 2) hitScale_computable)).of_eq fun a => by
      simp [hitRounds, lineEnumerationHittingRounds]
private def taggedTest (T : ℕ × BitString × BitString → Bool) (q w : BitString) : Bool :=
  T (decodeBits (decodeFirst q), decodeSecond q, w)
private theorem taggedTest_computable (T : ℕ × BitString × BitString → Bool)
    (hT : Computable T) : Computable (fun z : BitString × BitString =>
      taggedTest T z.1 z.2) :=
  hT.comp ((hitScale_computable.comp Computable.fst).pair
    ((decodeSecond_computable.comp Computable.fst).pair Computable.snd))
private def taggedQueries (queries : ℕ → List BitString) (B : ℕ) (a : BitString) : List BitString :=
  (queries (hitPrecision B a)).map (fun q => pairCode (natBits (hitPrecision B a)) q)
private theorem taggedQueries_computable (queries : ℕ → List BitString)
    (hQ : Computable queries) (B : ℕ) : Computable (taggedQueries queries B) := by
  have hp := hitPrecision_computable B
  exact Computable.list_map (hQ.comp hp)
    (pairCode_computable.comp
      ((natBits_computable.comp (hp.comp Computable.fst)).pair Computable.snd)).to₂
private def oracleEmit (queries : ℕ → List BitString) (T : ℕ × BitString × BitString → Bool)
    (B : ℕ) (A : Set ℕ) (z : BitString × ℕ) : List BitString :=
  lineEffectiveHittingEmit (taggedTest T) (fun y => oraclePool A (hitBudget y.1) y.2)
    (taggedQueries queries B) (fun a => hitBudget a + 1) hitLevel hitRounds z
private def transcriptSource (P : (List ℕ × ℕ) × ℕ → List BitString)
    (k : BitString → ℕ) (l : List ℕ) (a : BitString × ℕ) : List BitString :=
  P ((l, k a.1), a.2)
private theorem transcriptSource_computable
    (P : (List ℕ × ℕ) × ℕ → List BitString) (k : BitString → ℕ)
    (hP : Computable P) (hk : Computable k) :
    Computable (fun z : List ℕ × (BitString × ℕ) => transcriptSource P k z.1 z.2) := by
  let X := List ℕ × (BitString × ℕ)
  have hl : Computable (fun z : X => z.1) := Computable.fst
  have ha : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hn : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  unfold transcriptSource
  exact hP.comp ((hl.pair (hk.comp ha)).pair hn)
private def transcriptEmit (T : BitString → BitString → Bool)
    (source : List ℕ → BitString × ℕ → List BitString)
    (queries : BitString → List BitString) (K ell L : BitString → ℕ)
    (l : List ℕ) (z : BitString × ℕ) : List BitString :=
  lineEffectiveHittingEmit T (source l) queries K ell L z
private def transcriptHeader (p : List ℕ × BitString) : BitString :=
  natBits (Encodable.encode p)
private theorem transcriptHeader_computable : Computable transcriptHeader :=
  natBits_computable.comp Computable.encode
private def transcriptData (a : BitString) : List ℕ × BitString :=
  (Encodable.decode (α := List ℕ × BitString) (decodeBits a)).getD ([],[])
private theorem transcriptData_computable : Computable transcriptData := by
  have hd : Primrec (fun n : ℕ => (Encodable.decode (α := List ℕ × BitString) n).getD ([],[])) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const ([],[]))
  exact hd.to_comp.comp decodeBits_computable
private theorem transcriptData_header (p : List ℕ × BitString) :
    transcriptData (transcriptHeader p) = p := by
  have h : decodeBits (natBits (Encodable.encode p)) = Encodable.encode p :=
    decodeBits_natBits _
  unfold transcriptData transcriptHeader
  rw [h, Encodable.encodek]
  rfl
private theorem transcriptEmit_computable (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2))
    (source : List ℕ → BitString × ℕ → List BitString)
    (queries : BitString → List BitString) (K ell L : BitString → ℕ)
    (hs : Computable (fun z : List ℕ × (BitString × ℕ) => source z.1 z.2))
    (hq : Computable queries) (hK : Computable K) (hell : Computable ell) (hL : Computable L) :
    Computable (fun z : List ℕ × (BitString × ℕ) =>
      transcriptEmit T source queries K ell L z.1 z.2) := by
  let src : BitString × ℕ → List BitString :=
    fun z => source (transcriptData z.1).1 ((transcriptData z.1).2,z.2)
  have hf : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hd := transcriptData_computable.comp hf
  have hsrc : Computable src :=
    hs.comp ((Computable.fst.comp hd).pair ((Computable.snd.comp hd).pair Computable.snd))
  have ha : Computable (fun a : BitString => (transcriptData a).2) :=
    Computable.snd.comp transcriptData_computable
  let E := lineEffectiveHittingEmit T src (fun a => queries (transcriptData a).2)
    (fun a => K (transcriptData a).2) (fun a => ell (transcriptData a).2)
    (fun a => L (transcriptData a).2)
  have hE : Computable E :=
    lineEffectiveHittingEmit_computable T hT src _ _ _ _ hsrc
      (hq.comp ha) (hK.comp ha) (hell.comp ha) (hL.comp ha)
  let X := List ℕ × (BitString × ℕ)
  have hp : Computable (fun z : X => (z.1,z.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have ht : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  refine (hE.comp ((transcriptHeader_computable.comp hp).pair ht)).of_eq ?_
  rintro ⟨l,a,t⟩
  dsimp only [E, src, transcriptEmit, lineEffectiveHittingEmit, lineFiniteHitStageInput]
  rw [transcriptData_header]
private def finiteEmit (queries : ℕ → List BitString) (T : ℕ × BitString × BitString → Bool)
    (B : ℕ) : List ℕ → BitString × ℕ → List BitString :=
  transcriptEmit (taggedTest T)
    (transcriptSource (fun z => finitePool z.1.1 z.1.2 z.2) hitBudget)
    (taggedQueries queries B) (fun a => hitBudget a + 1) hitLevel hitRounds
section
attribute [local irreducible] finitePool hitBudget hitLevel hitRounds taggedTest taggedQueries
attribute [local irreducible] transcriptSource transcriptEmit
private theorem finiteEmit_computable (queries : ℕ → List BitString)
    (hQ : Computable queries) (T : ℕ × BitString × BitString → Bool)
    (hT : Computable T) (B : ℕ) :
    Computable (fun z : List ℕ × (BitString × ℕ) => finiteEmit queries T B z.1 z.2) := by
  unfold finiteEmit
  exact transcriptEmit_computable (taggedTest T) (taggedTest_computable T hT)
    (transcriptSource (fun z => finitePool z.1.1 z.1.2 z.2) hitBudget)
    (taggedQueries queries B) (fun a => hitBudget a + 1) hitLevel hitRounds
    (transcriptSource_computable _ _ finitePool_computable hitBudget_computable)
    (taggedQueries_computable queries hQ B) (Computable.succ.comp hitBudget_computable)
    hitLevel_computable hitRounds_computable
end
private theorem finiteEmit_char (queries : ℕ → List BitString)
    (T : ℕ × BitString × BitString → Bool) (B : ℕ) (A : Set ℕ)
    (a : BitString) (i u : ℕ) (hi : i ≤ u) :
    finiteEmit queries T B (charPrefix A u) (a,i) = oracleEmit queries T B A (a,i) := by
  simp only [finiteEmit, transcriptEmit, transcriptSource, oracleEmit,
    lineEffectiveHittingEmit, lineFiniteHitStageInput]
  rw [finitePool_char A _ _ _ ((Nat.unpair_left_le i).trans hi)]
private def emissionStage (queries : ℕ → List BitString) (T : ℕ × BitString × BitString → Bool)
    (B : ℕ) (l : List ℕ) (a : BitString) (j : ℕ) : Option BitString :=
  (Encodable.decode (α := BitString) j.unpair.2).bind fun w =>
    if w ∈ finiteEmit queries T B l (a,j.unpair.1) then some w else none
private def oracleEmissionStage (queries : ℕ → List BitString) (T : ℕ × BitString × BitString → Bool)
    (B : ℕ) (A : Set ℕ) (a : BitString) (j : ℕ) : Option BitString :=
  (Encodable.decode (α := BitString) j.unpair.2).bind fun w =>
    if w ∈ oracleEmit queries T B A (a,j.unpair.1) then some w else none
private theorem wordEmission_computable {α β : Type*} [Primcodable α] [Primcodable β]
    (E : α × (β × ℕ) → List BitString) (hE : Computable E) :
    Computable (fun z : α × (β × ℕ) =>
      (Encodable.decode (α := BitString) z.2.2.unpair.2).bind fun w =>
        if w ∈ E (z.1,z.2.1,z.2.2.unpair.1) then some w else none) := by
  let X := α × (β × ℕ)
  let Y := X × BitString
  have hf : Computable (fun z : X => z.1) := Computable.fst
  have ha : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hn : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  have hj : Computable (fun z : X => z.2.2.unpair) := Computable.unpair.comp hn
  have hd : Computable (fun z : X => Encodable.decode (α := BitString) z.2.2.unpair.2) :=
    Computable.decode.comp (Computable.snd.comp hj)
  have he : Computable (fun z : X => E (z.1,z.2.1,z.2.2.unpair.1)) :=
    hE.comp (hf.pair (ha.pair (Computable.fst.comp hj)))
  have hm := (Kolmogorov.listMemDecide_primrec (β := BitString)).to_comp.comp
    (Computable.snd : Computable (@Prod.snd X BitString)) (he.comp Computable.fst)
  have hbody : Computable (fun z : Y =>
      if z.2 ∈ E (z.1.1,z.1.2.1,z.1.2.2.unpair.1) then some z.2 else none) :=
    (Computable.cond hm (Computable.option_some.comp Computable.snd)
      (Computable.const none)).of_eq fun _ => by
        simp only [cond_eq_ite, decide_eq_true_eq]
  exact (Computable.option_bind hd hbody.to₂).of_eq fun _ => rfl
private theorem emissionStage_computable (queries : ℕ → List BitString)
    (hQ : Computable queries) (T : ℕ × BitString × BitString → Bool) (hT : Computable T) (B : ℕ) :
    Computable (fun z : List ℕ × BitString × ℕ => emissionStage queries T B z.1 z.2.1 z.2.2) := by
  unfold emissionStage
  exact wordEmission_computable (fun z : List ℕ × BitString × ℕ => finiteEmit queries T B z.1 z.2)
    (finiteEmit_computable queries hQ T hT B)
private theorem emissionStage_char (queries : ℕ → List BitString)
    (T : ℕ × BitString × BitString → Bool) (B : ℕ) (A : Set ℕ)
    (a : BitString) (j u : ℕ) (hj : j ≤ u) :
    emissionStage queries T B (charPrefix A u) a j =
      oracleEmissionStage queries T B A a j := by
  unfold emissionStage oracleEmissionStage
  rw [finiteEmit_char queries T B A a _ _ ((Nat.unpair_left_le j).trans hj)]
private theorem oracleEmissionStage_range (queries : ℕ → List BitString)
    (T : ℕ × BitString × BitString → Bool) (B : ℕ) (A : Set ℕ) (a w : BitString) :
    (∃ j, oracleEmissionStage queries T B A a j = some w) ↔
      lineEffectiveEmits (oracleEmit queries T B A) a w := by
  constructor
  · rintro ⟨j, hj⟩
    unfold oracleEmissionStage at hj
    obtain ⟨v, _, hv⟩ := Option.bind_eq_some_iff.mp hj
    by_cases hm : v ∈ oracleEmit queries T B A (a,j.unpair.1)
    · rw [ite_eq_left hm] at hv
      exact ⟨j.unpair.1, Option.some.inj hv ▸ hm⟩
    · simp [hm] at hv
  · rintro ⟨i, hi⟩
    refine ⟨Nat.pair i (Encodable.encode w), ?_⟩
    unfold oracleEmissionStage
    rw [Nat.unpair_pair, Encodable.encodek]
    simp [hi]
private def rankList (F : List ℕ → BitString → ℕ → Option BitString)
    (l : List ℕ) (a : BitString) : List BitString :=
  distinctPrefix (F l a) l.length
section
attribute [local irreducible] distinctPrefix
private theorem rankList_computable
    (F : List ℕ → BitString → ℕ → Option BitString)
    (hF : Computable (fun z : List ℕ × BitString × ℕ => F z.1 z.2.1 z.2.2)) :
    Computable (fun z : List ℕ × BitString => rankList F z.1 z.2) := by
  let X := List ℕ × BitString
  have hf : Computable (fun z : X × ℕ => F z.1.1 z.1.2 z.2) :=
    hF.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))
  have hprefix : Computable (fun z : X × ℕ => distinctPrefix (F z.1.1 z.1.2) z.2) :=
    distinctPrefix_computable (fun z : X => F z.1 z.2) hf
  have hargs : Computable (fun z : X => (z,z.1.length)) :=
    Computable.id.pair (Computable.list_length.comp Computable.fst)
  unfold rankList
  exact hprefix.comp hargs
end
private theorem rankList_char
    (F : List ℕ → BitString → ℕ → Option BitString)
    (G : Set ℕ → BitString → ℕ → Option BitString)
    (hFG : ∀ A a j u, j ≤ u → F (charPrefix A u) a j = G A a j)
    (A : Set ℕ) (a : BitString) (u : ℕ) :
    rankList F (charPrefix A u) a = distinctPrefix (G A a) u := by
  unfold rankList
  rw [length_charPrefix]
  exact distinctPrefix_congr u (fun j hj => hFG A a j u hj.le)
private theorem lookup_of_prefix {xs ys : List BitString} (h : xs <+: ys)
    (i : ℕ) (w : BitString) (hw : xs[i]? = some w) : ys[i]? = some w := by
  obtain ⟨tail, rfl⟩ := h
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hw
  simpa only [List.getElem?_append_left hi] using hw
private theorem rankLookup_spec (f : ℕ → Option BitString) (i : ℕ) (w : BitString) :
    w ∈ Nat.rfindOpt (fun t => (distinctPrefix f t)[i]?) ↔
      ∃ t, (distinctPrefix f t)[i]? = some w := by
  have hmono : ∀ {v : BitString} {s t : ℕ}, s ≤ t →
      v ∈ (distinctPrefix f s)[i]? → v ∈ (distinctPrefix f t)[i]? := by
    intro v s t hst hv
    exact Option.mem_def.mpr (lookup_of_prefix (distinctPrefix_prefix f hst) i v
      (Option.mem_def.mp hv))
  simpa only [Option.mem_def] using (Nat.rfindOpt_mono hmono (a := w))
private def literalValid (p : BitString) : Prop :=
  p = pairCode (decodeFirst p) (decodeSecond p) ∧
    (decodeSecond p).length = decodeBits (decodeFirst p)
private instance (p : BitString) : Decidable (literalValid p) := by
  unfold literalValid
  infer_instance
private theorem literalValid_computable :
    Computable (fun p : BitString => decide (literalValid p)) := by
  have hf := CodedFiniteDistribution.decodeFirst_primrec
  have hs := CodedFiniteDistribution.decodeSecond_primrec
  have hp := CodedFiniteDistribution.pairCode_primrec.comp hf hs
  exact (PrimrecPred.and (Primrec.eq.comp Primrec.id hp)
    (Primrec.eq.comp (Primrec.list_length.comp hs) (primrec_decodeBits.comp hf))).decide.to_comp
private def rankParameter (p : BitString) : BitString := decodeFirst (decodeSecond p)
private def rankNumber (p : BitString) : ℕ := decodeBits (decodeSecond (decodeSecond p))
private def rankSearch (G : Set ℕ → BitString → ℕ → Option BitString)
    (A : Set ℕ) (p : BitString) : Part BitString :=
  Nat.rfindOpt (fun t => (distinctPrefix (G A (rankParameter p)) t)[rankNumber p]?)
private theorem rankSearch_spec (G : Set ℕ → BitString → ℕ → Option BitString)
    (A : Set ℕ) (p w : BitString) :
    w ∈ rankSearch G A p ↔
      ∃ t, (distinctPrefix (G A (rankParameter p)) t)[rankNumber p]? = some w :=
  rankLookup_spec (G A (rankParameter p)) (rankNumber p) w
private def rankMachine (G : Set ℕ → BitString → ℕ → Option BitString)
    (A : Set ℕ) : Map :=
  fun z => if literalValid z.1 then rankSearch G A z.1 else Part.none
private theorem rankMachine_prefix
    (G : Set ℕ → BitString → ℕ → Option BitString) (A : Set ℕ) :
    IsPrefixMachine (rankMachine G A) := by
  intro y p hp q hq hpq
  change (rankMachine G A (p,y)).Dom at hp
  change (rankMachine G A (q,y)).Dom at hq
  have hvp : literalValid p := by
    by_contra h
    simp [rankMachine, h] at hp
  have hvq : literalValid q := by
    by_contra h
    simp [rankMachine, h] at hq
  obtain ⟨tail, ht⟩ := hpq
  have hparsed : decodeFirst p = decodeFirst q ∧ decodeSecond p <+: decodeSecond q := by
    have he : p ++ tail = q := ht
    rw [hvp.1, hvq.1] at he
    have hn := natCode_append_inj (by simpa [pairCode, List.append_assoc] using he)
    obtain ⟨hh, hs⟩ := List.append_inj hn.2 hn.1
    exact ⟨hh, ⟨tail, hs⟩⟩
  have hlen : (decodeSecond p).length = (decodeSecond q).length := by
    rw [hvp.2, hvq.2, hparsed.1]
  have hs := hparsed.2.eq_of_length hlen
  rw [hvp.1, hvq.1, hparsed.1, hs]
private def rankAt (F : List ℕ → BitString → ℕ → Option BitString)
    (l : List ℕ) (p : BitString) : Option BitString :=
  (rankList F l (rankParameter p))[rankNumber p]?
section
attribute [local irreducible] rankList rankParameter rankNumber decodeFirst decodeSecond decodeBits
private theorem rankAt_computable (F : List ℕ → BitString → ℕ → Option BitString)
    (hF : Computable (fun z : List ℕ × BitString × ℕ => F z.1 z.2.1 z.2.2)) :
    Computable (fun z : List ℕ × BitString => rankAt F z.1 z.2) := by
  let X := List ℕ × BitString
  have hp : Computable (@Prod.snd (List ℕ) BitString) := Computable.snd
  have ha : Computable (fun z : X => rankParameter z.2) := by
    unfold rankParameter
    exact (decodeFirst_computable.comp decodeSecond_computable).comp hp
  have hi : Computable (fun z : X => rankNumber z.2) := by
    unfold rankNumber
    exact (decodeBits_computable.comp (decodeSecond_computable.comp decodeSecond_computable)).comp hp
  have hl : Computable (fun z : X => rankList F z.1 (rankParameter z.2)) :=
    (rankList_computable F hF).comp (Computable.fst.pair ha)
  unfold rankAt
  exact (Computable.list_getElem? : Computable₂ (fun (l : List BitString) (i : ℕ) => l[i]?)).comp hl hi
end
private def rankOperator (F : List ℕ → BitString → ℕ → Option BitString)
    (z : List ℕ × ℕ) : Option ℕ :=
  (Encodable.decode (α := BitString × BitString) z.2).bind fun pr =>
    if literalValid pr.1 then (rankAt F z.1 pr.1).map Encodable.encode else none
section
attribute [local irreducible] rankAt literalValid
private theorem rankOperator_computable (F : List ℕ → BitString → ℕ → Option BitString)
    (hF : Computable (fun z : List ℕ × BitString × ℕ => F z.1 z.2.1 z.2.2)) :
    Computable (rankOperator F) := by
  let X := List ℕ × ℕ
  let Y := X × (BitString × BitString)
  have hp : Computable (fun z : Y => z.2.1) := Computable.fst.comp Computable.snd
  have hg : Computable (fun z : Y => rankAt F z.1.1 z.2.1) :=
    (rankAt_computable F hF).comp ((Computable.fst.comp Computable.fst).pair hp)
  have henc : Computable₂ (fun (_ : Y) (w : BitString) => Encodable.encode w) :=
    (Computable.encode.comp (Computable.snd : Computable (@Prod.snd Y BitString))).to₂
  have hout : Computable (fun z : Y => (rankAt F z.1.1 z.2.1).map Encodable.encode) :=
    Computable.option_map hg henc
  have hb : Computable (fun z : Y => if literalValid z.2.1 then
      (rankAt F z.1.1 z.2.1).map Encodable.encode else none) :=
    (Computable.cond (literalValid_computable.comp hp) hout (Computable.const none)).of_eq fun _ => by
      simp only [cond_eq_ite, decide_eq_true_eq]
  have hdec : Computable (fun z : X => Encodable.decode (α := BitString × BitString) z.2) :=
    Computable.decode.comp (Computable.snd : Computable (@Prod.snd (List ℕ) ℕ))
  unfold rankOperator
  exact Computable.option_bind hdec hb.to₂
end
private theorem rankMachine_spec
    (F : List ℕ → BitString → ℕ → Option BitString)
    (G : Set ℕ → BitString → ℕ → Option BitString)
    (hFG : ∀ A a j u, j ≤ u → F (charPrefix A u) a j = G A a j)
    (A : Set ℕ) (n v : ℕ) :
    v ∈ mapToNatFun (rankMachine G A) n ↔
      ∃ u, v ∈ Part.ofOption (rankOperator F (charPrefix A u,n)) := by
  simp only [mapToNatFun, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_ofOption,
    Option.mem_def]
  constructor
  · rintro ⟨pr, hpr, w, hw, rfl⟩
    by_cases hv : literalValid pr.1
    · rw [rankMachine, ite_eq_left hv] at hw
      obtain ⟨u, hu⟩ := (rankSearch_spec G A pr.1 w).mp hw
      refine ⟨u, ?_⟩
      simp only [rankOperator, hpr, Option.bind_some, ite_eq_left hv, rankAt,
        rankList_char F G hFG, hu, Option.map_some]
    · simp [rankMachine, hv] at hw
  · rintro ⟨u, hu⟩
    unfold rankOperator at hu
    obtain ⟨pr, hpr, hval⟩ := Option.bind_eq_some_iff.mp hu
    by_cases hv : literalValid pr.1
    · rw [ite_eq_left hv, rankAt, rankList_char F G hFG] at hval
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hval
      refine ⟨pr, hpr, w, ?_, rfl⟩
      rw [rankMachine, ite_eq_left hv]
      exact (rankSearch_spec G A pr.1 w).mpr ⟨u, hw⟩
    · simp [hv] at hval
private theorem rankMachine_framed_produces
    (G : Set ℕ → BitString → ℕ → Option BitString) (A : Set ℕ)
    (a : BitString) (i t : ℕ) (w : BitString)
    (hw : (distinctPrefix (G A a) t)[i]? = some w) :
    let s := pairCode a (natBits i)
    produces (rankMachine G A) (pairCode (natBits s.length) s) [] w := by
  dsimp only
  let s := pairCode a (natBits i)
  let p := pairCode (natBits s.length) s
  have hpv : literalValid p := by
    unfold literalValid
    dsimp only [p]
    rw [decodeFirst_pairCode, decodeSecond_pairCode]
    exact ⟨rfl, (decodeBits_natBits s.length).symm⟩
  have ha : rankParameter p = a := by
    simp only [rankParameter, p, s, decodeSecond_pairCode, decodeFirst_pairCode]
  have hi : rankNumber p = i := by
    simp only [rankNumber, p, s, decodeSecond_pairCode]
    exact decodeBits_natBits i
  change w ∈ rankMachine G A (p, [])
  rw [rankMachine, ite_eq_left hpv]
  exact (rankSearch_spec G A p w).mpr ⟨t, by rw [ha, hi]; exact hw⟩
private theorem uniform_rank_cost
    (F : List ℕ → BitString → ℕ → Option BitString)
    (G : Set ℕ → BitString → ℕ → Option BitString)
    (hF : Computable (fun z : List ℕ × BitString × ℕ => F z.1 z.2.1 z.2.2))
    (hFG : ∀ A a j u, j ≤ u → F (charPrefix A u) a j = G A a j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Set ℕ) (a w : BitString) (S : Finset BitString),
      (∀ j v, G A a j = some v → v ∈ S) →
      (∃ j, G A a j = some w) →
      (uK A w [] : ℝ) ≤
        Real.logb 2 (S.card : ℝ) + 2 * (a.length : ℝ) + 2 +
          2 * Real.logb 2 (Real.logb 2 (S.card : ℝ) + 2 * (a.length : ℝ) + 3) + C := by
  obtain ⟨c, hc⟩ := uniform_invariance (fun z => Part.ofOption (rankOperator F z))
    (Computable.ofOption (rankOperator_computable F hF))
  refine ⟨(c : ℝ)+3, by positivity, ?_⟩
  intro A a w S hS hw
  obtain ⟨j, hj⟩ := hw
  let xs := distinctPrefix (G A a) (j+1)
  have hwxs : w ∈ xs := (distinctPrefix_mem _ _ _).mpr ⟨j, by omega, hj⟩
  obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hwxs
  have hlook : xs[i]? = some w := by rw [List.getElem?_eq_getElem hi, hwi]
  have hsub : xs.toFinset ⊆ S := by
    intro v hv
    obtain ⟨l, _, hl⟩ := (distinctPrefix_mem _ _ _).mp (List.mem_toFinset.mp hv)
    exact hS l v hl
  have hcard : xs.length ≤ S.card := by
    rw [← List.toFinset_card_of_nodup (distinctPrefix_nodup (G A a) (j+1))]
    exact Finset.card_le_card hsub
  let N := S.card
  have hiN : i < N := hi.trans_le hcard
  have hiBits : (natBits i).length ≤ (natBits N).length :=
    length_natBits_lt_pow (hiN.trans (lt_two_pow_length_natBits N))
  let s := pairCode a (natBits i)
  let p := pairCode (natBits s.length) s
  have hprod : produces (rankMachine G A) p [] w :=
    rankMachine_framed_produces G A a i (j+1) w hlook
  have hK : uK A w [] ≤ p.length+c := by
    apply ENat.natCast_le_natCast.mp
    rw [uK_coe, Nat.cast_add]
    have hInv : KP (uniformOraclePrefix A) w [] ≤ KP (rankMachine G A) w [] + (c : ENat) :=
      hc A (rankMachine G A) (rankMachine_prefix G A) (rankMachine_spec F G hFG A) w []
    have hLen : KP (rankMachine G A) w [] ≤ (p.length : ENat) :=
      KP_le_programLength_of_produces hprod
    exact hInv.trans (add_le_add hLen (le_refl (c : ENat)))
  have hKR : (uK A w [] : ℝ) ≤ (p.length : ℝ)+(c : ℝ) := by exact_mod_cast hK
  have hbits := natBits_length_le_logb_add_one N
  have hiBitsR : ((natBits i).length : ℝ) ≤ ((natBits N).length : ℝ) := by exact_mod_cast hiBits
  have hbit : ((natBits i).length : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := hiBitsR.trans hbits
  have hslen : (s.length : ℝ) ≤ Real.logb 2 (N : ℝ) + 2*(a.length : ℝ)+2 := by
    dsimp only [s]
    rw [length_pairCode]
    push_cast
    nlinarith only [hbit]
  have hspos : 0 < (s.length : ℝ) := by
    dsimp only [s]
    rw [length_pairCode]
    positivity
  have hlog : Real.logb 2 (s.length : ℝ) ≤
      Real.logb 2 (Real.logb 2 (N : ℝ)+2*(a.length : ℝ)+3) :=
    Real.logb_le_logb_of_le (by norm_num) hspos (by linarith only [hslen])
  have hpbits : ((natBits s.length).length : ℝ) ≤
      Real.logb 2 (s.length : ℝ) + 1 := natBits_length_le_logb_add_one s.length
  have hplen : (p.length : ℝ) =
      2*((natBits s.length).length : ℝ)+(s.length : ℝ)+1 := by
    dsimp only [p]
    rw [length_pairCode]
    push_cast
    ring
  have hpbound :
      (p.length : ℝ) ≤ Real.logb 2 (N : ℝ) + 2*(a.length : ℝ)+2 +
        2*Real.logb 2 (Real.logb 2 (N : ℝ)+2*(a.length : ℝ)+3)+3 := by
    rw [hplen]
    nlinarith only [hslen, hlog, hpbits]
  change _ ≤ Real.logb 2 (N : ℝ)+2*(a.length : ℝ)+2+
    2*Real.logb 2 (Real.logb 2 (N : ℝ)+2*(a.length : ℝ)+3)+((c : ℝ)+3)
  linarith only [hKR, hpbound]

/-- Uniform frequent-query hitting with logarithmic precision overhead: among words of oracle
complexity at most k accepted by a query in an exponential-size computable list, one has
complexity plus the logarithm of the accepted-set size at most k + O(log r), uniformly in the
oracle. This generalizes the repository's completed-block refinement of the enumeration method
in Lutz–Stull, arXiv:1612.00143v3, Lemma 6, to arbitrary oracles, as an ingredient for the
localized geometric inequality of Stull, arXiv:2102.00134v3, Lemma 6. -/
theorem oracle_frequent_query_short_hit
    (queries : ℕ → List BitString) (hQ : Computable queries)
    (T : ℕ × BitString × BitString → Bool) (hT : Computable T)
    (B : ℕ)
    (hsize : ∀ r, (queries r).length ≤ 2 ^ (B * (r + 2))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : Set ℕ) (r k : ℕ) (q : BitString),
        k ≤ B * (r + 2) → q ∈ queries r →
        ∀ P : Finset BitString,
          (∀ w, w ∈ P ↔ uK A w [] ≤ k ∧ T (r,q,w) = true) →
          0 < P.card →
          ∃ w ∈ P,
            (uK A w [] : ℝ) + Real.logb 2 (P.card : ℝ) ≤
              (k : ℝ) + C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  classical
  obtain ⟨C, hC, hCode⟩ := uniform_rank_cost
    (emissionStage queries T B) (oracleEmissionStage queries T B)
    (emissionStage_computable queries hQ T hT B)
    (emissionStage_char queries T B)
  obtain ⟨D, hD, hCost⟩ := lineEnumerationHitting_total_cost 0 1 C hC
    (fun r k ell => (lineEffectiveHeader r k ell).length) lineEffectiveHeader_length_le
  let L := Real.logb 2 ((B : ℝ)+2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) B])
  refine ⟨D*(L+1), by positivity, ?_⟩
  intro A r k q hk hq P hP hPpos
  obtain ⟨t, ht, hPool, hPoolLen⟩ := oraclePool_stabilizes A k
  let R := (B+1)*(r+2)
  let e := Nat.log 2 P.card
  have hR : R = B*(r+2)+(r+2) := by dsimp only [R]; ring
  have hfreq : 2 ^ e ≤ P.card := Nat.pow_log_le_self 2 hPpos.ne'
  have hupper : P.card < 2 ^ (e+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hPsub : P ⊆ ((oraclePool A k t).filter (fun w => T (r,q,w))).toFinset := by
    intro w hw
    obtain ⟨hkw, htw⟩ := (hP w).mp hw
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(hPool w).mpr hkw, htw⟩)
  have hPbound : P.card ≤ ((oraclePool A k t).filter (fun w => T (r,q,w))).length :=
    (Finset.card_le_card hPsub).trans (List.toFinset_card_le _)
  have hPsmall : P.card < 2 ^ (k+1) :=
    (hPbound.trans (List.length_filter_le _ _)).trans_lt hPoolLen
  have he : e ≤ k+1 := by
    by_contra h
    have hp : 2 ^ (k+1) ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by norm_num) (lt_of_not_ge h).le
    exact (not_lt_of_ge hp) (hfreq.trans_lt hPsmall)
  let a := lineEffectiveHeader R k e
  have haR : hitScale a = R := by
    simp only [a, hitScale, lineEffectiveHeader, decodeFirst_pairCode]
    exact decodeBits_natBits R
  have hak : hitBudget a = k := by
    simp only [a, hitBudget, hitScale, lineEffectiveHeader,
      decodeSecond_pairCode, decodeFirst_pairCode]
    exact decodeBits_natBits k
  have hae : hitLevel a = e := by
    unfold hitLevel
    rw [hak]
    simp only [a, lineEffectiveHeader, decodeSecond_pairCode]
    rw [show decodeBits (natBits e) = e from decodeBits_natBits e, min_eq_left he]
  have har : hitPrecision B a = r := by
    rw [hitPrecision, haR]
    dsimp only [R]
    rw [Nat.mul_div_cancel_left (r+2) (Nat.succ_pos B)]
    omega
  have hround : B*(r+2) < hitRounds a := by
    rw [hitRounds, haR, lineEnumerationHittingRounds]
    omega
  have hqueries : (taggedQueries queries B a).length < 2 ^ hitRounds a := by
    rw [taggedQueries, List.length_map, har]
    exact (hsize r).trans_lt
      ((pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)) hround)
  let q' := pairCode (natBits r) q
  have hq' : q' ∈ taggedQueries queries B a := by
    rw [taggedQueries, har]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  have htest (w : BitString) : taggedTest T q' w = T (r,q,w) := by
    simp only [taggedTest, q', decodeFirst_pairCode, decodeSecond_pairCode]
    rw [show decodeBits (natBits r) = r from decodeBits_natBits r]
  have hprefix : ∀ s, oraclePool A (hitBudget a) s <+: oraclePool A (hitBudget a) t := by
    rw [hak]
    exact ht
  have hlength : (oraclePool A (hitBudget a) t).length ≤ 2 ^ (hitBudget a+1) := by
    rw [hak]
    exact hPoolLen.le
  obtain ⟨S, hEmits, hCard, hSource, hCover⟩ :=
    lineEffectiveHitting_covering_set (taggedTest T)
      (fun z => oraclePool A (hitBudget z.1) z.2)
      (taggedQueries queries B) (fun b => hitBudget b+1) hitLevel hitRounds
      a t hprefix hlength (min_le_right _ _) hqueries
  have hFrequency : 2 ^ hitLevel a ≤
      ((oraclePool A (hitBudget a) t).filter (taggedTest T q')).length := by
    have htfun : taggedTest T q' = (fun w => T (r,q,w)) := funext htest
    rw [hae, hak, htfun]
    exact hfreq.trans hPbound
  obtain ⟨w, hw, htw⟩ := hCover q' hq' hFrequency
  have hSourceW : w ∈ oraclePool A k t := by
    simpa only [hak] using hSource w hw
  rw [htest w] at htw
  have hwP : w ∈ P := (hP w).mpr ⟨(hPool w).mp hSourceW, htw⟩
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨w, hw⟩
  have hCard' : S.card ≤ 2 * lineEnumerationHittingRounds 0 R *
      (k+1+1)^2 * 2 ^ (k+1-e) := by
    simpa only [hitRounds, haR, hak, hae] using hCard
  have hAll (j : ℕ) (v : BitString)
      (hj : oracleEmissionStage queries T B A a j = some v) : v ∈ S :=
    (hEmits v).mpr ((oracleEmissionStage_range queries T B A a v).mp ⟨j,hj⟩)
  have hwEmission : ∃ j, oracleEmissionStage queries T B A a j = some w :=
    (oracleEmissionStage_range queries T B A a w).mpr ((hEmits w).mp hw)
  have hcode := hCode A a w S hAll hwEmission
  have hkR : k ≤ 1*(R+2) := by omega
  have hcost := hCost R k e S.card P.card hkR he hSpos hPpos hCard' hupper
  have htotal : (uK A w [] : ℝ)+Real.logb 2 (P.card : ℝ) ≤
      (k : ℝ)+D*(Real.logb 2 ((R : ℝ)+2)+1) := by
    exact (add_le_add hcode (le_refl (Real.logb 2 (P.card : ℝ)))).trans hcost
  have hcompare : (R : ℝ)+2 ≤ ((B : ℝ)+2)*((r : ℝ)+2) := by
    dsimp only [R]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) r]
  have hlog : Real.logb 2 ((R : ℝ)+2) ≤ L+Real.logb 2 ((r : ℝ)+2) := by
    dsimp only [L]
    rw [← Real.logb_mul (by positivity : (B : ℝ)+2 ≠ 0)
      (by positivity : (r : ℝ)+2 ≠ 0)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hcompare
  have hl : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  have hfactor : Real.logb 2 ((R : ℝ)+2)+1 ≤
      (L+1)*(Real.logb 2 ((r : ℝ)+2)+1) := by
    nlinarith only [hlog, mul_nonneg hL hl]
  refine ⟨w, hwP, htotal.trans ?_⟩
  rw [mul_assoc]
  exact add_le_add (le_refl (k : ℝ)) (mul_le_mul_of_nonneg_left hfactor hD)
end
end Kolmogorov.PointToSet
