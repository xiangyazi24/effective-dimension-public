/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.Precision
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.Foundation.NatEncoding
import Mathlib.Data.Nat.Size

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability

noncomputable section

private abbrev CapInput := BitString × BitString
private abbrev CapTranscript := List ℕ × CapInput

private theorem emptyCharacteristic (t : ℕ) :
    charPrefix ∅ t = List.replicate t 0 := by
  apply List.ext_getElem
  · simp
  · intro n hn hn'
    rw [getElem_charPrefix]
    simp

private theorem capShortest (A : Set ℕ) (x y : BitString) :
    ∃ p : BitString, p.length = uK A x y ∧
      produces (uniformOraclePrefix A) p y x := by
  obtain ⟨p, hp, hl⟩ :=
    exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top A x y)
  exact ⟨p, ENat.natCast_inj.mp (hl.trans (uK_coe A x y).symm), hp⟩

-- Compile a finite-transcript evaluator using a single uniform simulation constant.
private def capOperator (G : CapTranscript → Option BitString)
    (a : List ℕ × ℕ) : Part ℕ :=
  Part.ofOption ((Encodable.decode (α := CapInput) a.2).bind
    fun q => (G (a.1,q)).map Encodable.encode)

private theorem capOperator_partrec (G : CapTranscript → Option BitString)
    (hG : Computable G) : Partrec (capOperator G) := by
  apply Computable.ofOption
  have hargs : Computable
      (fun t : (List ℕ × ℕ) × CapInput => (t.1.1,t.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hout := hG.comp hargs
  exact Computable.option_bind (Computable.decode.comp Computable.snd)
    (Computable.option_map hout (Computable.encode.comp Computable.snd).to₂).to₂

private theorem capProgram_cost (M : Set ℕ → Map)
    (G : CapTranscript → Option BitString) (hG : Computable G)
    (hpre : ∀ A, IsPrefixMachine (M A))
    (hspec : ∀ A q x, x ∈ M A q ↔
      ∃ t, G (charPrefix A t,q) = some x) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (p y x : BitString),
      x ∈ M A (p,y) → uK A x y ≤ p.length + c := by
  have hgraph (A : Set ℕ) (n v : ℕ) :
      v ∈ mapToNatFun (M A) n ↔ ∃ t, v ∈ capOperator G (charPrefix A t,n) := by
    simp only [mapToNatFun, capOperator, Part.mem_bind_iff, Part.mem_map_iff,
      Part.mem_ofOption, Option.mem_def]
    constructor
    · rintro ⟨q,hq,x,hx,rfl⟩
      obtain ⟨t,ht⟩ := (hspec A q x).mp hx
      exact ⟨t, by rw [hq, Option.bind_some, ht]; rfl⟩
    · rintro ⟨t,ht⟩
      obtain ⟨q,hq,hx⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨x,hx',rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨q,hq,x,(hspec A q x).mpr ⟨t,hx'⟩,rfl⟩
  obtain ⟨c,hc⟩ := uniform_invariance (capOperator G) (capOperator_partrec G hG)
  refine ⟨c,fun A p y x hx => ?_⟩
  have hp : produces (M A) p y x := hx
  have h := (hc A (M A) (hpre A) (hgraph A) x y).trans
    (add_le_add (KP_le_programLength_of_produces hp) (le_refl (c : ENat)))
  rw [← uK_coe] at h
  apply ENat.natCast_le_natCast.mp
  simpa only [programLength,Nat.cast_add] using h

-- A total computable change of condition followed by a total computable output map.
private def capMapMachine (f g : BitString → BitString)
    (A : Set ℕ) : Map := fun q =>
  (uniformOraclePrefix A (q.1,f q.2)).map g

-- Keep the primitive-recursive evaluator separate from the computable maps.
-- Explicit composition arguments avoid unification through the evaluator.
private def capApprox (a : CapTranscript) : Option BitString :=
  uApprox a.1 a.2

private theorem capApprox_primrec : Primrec capApprox := by
  unfold capApprox
  exact primrec_uApprox (α := CapTranscript)
    (L := fun a : CapTranscript => a.1)
    (Q := fun a : CapTranscript => a.2) Primrec.fst Primrec.snd

private theorem capApprox_computable : Computable capApprox :=
  Primrec.to_comp (f := capApprox) capApprox_primrec

private def capMapArgs (f : BitString → BitString)
    (a : CapTranscript) : CapTranscript :=
  (a.1,(a.2.1,f a.2.2))

private theorem capMapArgs_computable (f : BitString → BitString)
    (hf : Computable f) : Computable (capMapArgs f) := by
  have ht : Computable (fun a : CapTranscript => a.1) := Computable.fst
  have hq : Computable (fun a : CapTranscript => a.2) := Computable.snd
  have hp : Computable (fun a : CapTranscript => a.2.1) :=
    (Computable.fst : Computable (fun q : CapInput => q.1)).comp hq
  have hy : Computable (fun a : CapTranscript => a.2.2) :=
    (Computable.snd : Computable (fun q : CapInput => q.2)).comp hq
  have hf' : Computable (fun a : CapTranscript => f a.2.2) :=
    Computable.comp (f := f) (g := fun a : CapTranscript => a.2.2) hf hy
  change Computable (fun a : CapTranscript => (a.1,(a.2.1,f a.2.2)))
  exact ht.pair (hp.pair hf')

private def capMapApprox (f : BitString → BitString)
    (a : CapTranscript) : Option BitString :=
  capApprox (capMapArgs f a)

private theorem capMapApprox_computable (f : BitString → BitString)
    (hf : Computable f) : Computable (capMapApprox f) := by
  change Computable (fun a : CapTranscript => capApprox (capMapArgs f a))
  exact Computable.comp (f := capApprox) (g := capMapArgs f)
    capApprox_computable (capMapArgs_computable f hf)

private theorem capOptionMap_computable (g : BitString → BitString)
    (hg : Computable g) :
    Computable (fun o : Option BitString => o.map g) := by
  have hproj : Computable (fun q : Option BitString × BitString => q.2) :=
    Computable.snd
  have hpost : Computable₂ (fun (_ : Option BitString) (v : BitString) => g v) :=
    (Computable.comp (f := g)
      (g := fun q : Option BitString × BitString => q.2) hg hproj).to₂
  exact Computable.option_map (f := @id (Option BitString))
    (g := fun (_ : Option BitString) (v : BitString) => g v)
    Computable.id hpost

private def capMapStage (f g : BitString → BitString)
    (a : CapTranscript) : Option BitString :=
  (capMapApprox f a).map g

private theorem capMapStage_computable (f g : BitString → BitString)
    (hf : Computable f) (hg : Computable g) :
    Computable (capMapStage f g) := by
  change Computable (fun a : CapTranscript => (capMapApprox f a).map g)
  exact Computable.comp (f := fun o : Option BitString => o.map g)
    (g := capMapApprox f) (capOptionMap_computable g hg)
    (capMapApprox_computable f hf)

private theorem capMapMachine_mem (f g : BitString → BitString)
    (A : Set ℕ) (q : CapInput) (x : BitString) :
    x ∈ capMapMachine f g A q ↔
      ∃ v, v ∈ uniformOraclePrefix A (q.1,f q.2) ∧ g v = x := by
  unfold capMapMachine
  exact Part.mem_map_iff g

private theorem capMapMachine_prefix (f g : BitString → BitString)
    (A : Set ℕ) : IsPrefixMachine (capMapMachine f g A) := by
  intro y p hp q hq hpq
  change (capMapMachine f g A (p,y)).Dom at hp
  change (capMapMachine f g A (q,y)).Dom at hq
  obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hp
  obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hq
  obtain ⟨v,hv,_⟩ := (capMapMachine_mem f g A (p,y) x).mp hx
  obtain ⟨v',hv',_⟩ := (capMapMachine_mem f g A (q,y) z).mp hz
  exact IsPrefixMachine.eq_of_prefix (uniformOraclePrefix_isPrefixMachine A)
    hv hv' hpq

private theorem capMapMachine_spec (f g : BitString → BitString)
    (A : Set ℕ) (q : CapInput) (x : BitString) :
    x ∈ capMapMachine f g A q ↔
      ∃ t, capMapStage f g (charPrefix A t,q) = some x := by
  rw [capMapMachine_mem]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨t,ht⟩ := uApprox_complete A (q.1,f q.2) v hv
    refine ⟨t,?_⟩
    change (uApprox (charPrefix A t) (q.1,f q.2)).map g = some (g v)
    rw [ht t le_rfl,Option.map_some]
  · rintro ⟨t,ht⟩
    change (uApprox (charPrefix A t) (q.1,f q.2)).map g = some x at ht
    obtain ⟨v,hv,hx⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨v,uApprox_sound A t (q.1,f q.2) v hv,hx⟩

private theorem capMap_cost (f g : BitString → BitString)
    (hf : Computable f) (hg : Computable g) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y : BitString),
      uK A (g x) y ≤ uK A x (f y) + c := by
  obtain ⟨c,hc⟩ := capProgram_cost (capMapMachine f g) (capMapStage f g)
    (capMapStage_computable f g hf hg) (capMapMachine_prefix f g)
    (capMapMachine_spec f g)
  refine ⟨c,fun A x y => ?_⟩
  obtain ⟨p,hp,hrun⟩ := capShortest A x (f y)
  have hmem : g x ∈ capMapMachine f g A (p,y) :=
    (capMapMachine_mem f g A (p,y) (g x)).mpr ⟨x,hrun,rfl⟩
  have hcost := hc A p y (g x) hmem
  rw [hp] at hcost
  exact hcost

-- The first computation uses the empty oracle; the second uses the current oracle.
private def capExecuteStage (a : CapTranscript) : Option BitString :=
  (uApprox (List.replicate a.1.length 0) (a.2.1,a.2.2)).bind
    fun p => uApprox a.1 (p,[])

private theorem capExecuteStage_computable : Computable capExecuteStage := by
  have hfirst : Primrec (fun a : CapTranscript =>
      uApprox (List.replicate a.1.length 0) a.2) :=
    primrec_uApprox
      (Primrec.list_replicate.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.const 0)) Primrec.snd
  have hsecond : Primrec₂ (fun (a : CapTranscript) (p : BitString) =>
      uApprox a.1 (p,[])) :=
    (primrec_uApprox (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.pair (Primrec.const []))).to₂
  exact (Primrec.option_bind hfirst hsecond).to_comp

private theorem capExecute_cost :
    ∃ c : ℕ, ∀ (A : Set ℕ) (p w : BitString),
      produces (uniformOraclePrefix A) p [] w →
      uK A w [] ≤ uK ∅ p [] + c := by
  let M : Set ℕ → Map := fun A q =>
    (uniformOraclePrefix ∅ q).bind fun p => uniformOraclePrefix A (p,[])
  have hpre (A : Set ℕ) : IsPrefixMachine (M A) := by
    intro y p hp q hq hpq
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hp
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hq
    obtain ⟨v,hv,_⟩ := Part.mem_bind_iff.mp hx
    obtain ⟨v',hv',_⟩ := Part.mem_bind_iff.mp hz
    exact IsPrefixMachine.eq_of_prefix (uniformOraclePrefix_isPrefixMachine ∅)
      hv hv' hpq
  have hspec (A : Set ℕ) (q : CapInput) (w : BitString) :
      w ∈ M A q ↔ ∃ t, capExecuteStage (charPrefix A t,q) = some w := by
    change w ∈ (uniformOraclePrefix ∅ q).bind
      (fun p => uniformOraclePrefix A (p,[])) ↔ _
    rw [Part.mem_bind_iff]
    constructor
    · rintro ⟨p,hp,hw⟩
      obtain ⟨s,hs⟩ := uApprox_complete ∅ q p hp
      obtain ⟨t,ht⟩ := uApprox_complete A (p,[]) w hw
      let n := max s t
      refine ⟨n,?_⟩
      have h1 := hs n (le_max_left s t)
      have h2 := ht n (le_max_right s t)
      simp only [capExecuteStage,length_charPrefix,← emptyCharacteristic,
        h1,Option.bind_some,h2]
    · rintro ⟨t,ht⟩
      simp only [capExecuteStage,length_charPrefix,← emptyCharacteristic] at ht
      obtain ⟨p,hp,hw⟩ := Option.bind_eq_some_iff.mp ht
      exact ⟨p,uApprox_sound ∅ t q p hp,uApprox_sound A t (p,[]) w hw⟩
  obtain ⟨c,hc⟩ :=
    capProgram_cost M capExecuteStage capExecuteStage_computable hpre hspec
  refine ⟨c,fun A p w hw => ?_⟩
  obtain ⟨q,hq,hp⟩ := capShortest ∅ p []
  have hx : w ∈ M A (q,[]) := Part.mem_bind_iff.mpr ⟨p,hp,hw⟩
  simpa only [hq] using hc A q [] w hx

-- Exact rational code and magnitude-independent rounding.
private def capVector (d : ℕ) (j : Fin d) (w : BitString) : Fin d → ℚ :=
  fun i => if i = j then (Encodable.encode w : ℚ) else 0

private def capEncode (d : ℕ) (j : Fin d) (w : BitString) : BitString :=
  rationalEuclideanVectorCode d (capVector d j w)

private def capRead (d : ℕ) (j : Fin d) (s : BitString) : BitString :=
  (Encodable.decode (α := BitString)
    (ratDyadicFloor (rationalEuclideanVectorDecode d s j + 1/2) 0)).getD []

private theorem capEncode_computable (d : ℕ) (j : Fin d) :
    Computable (capEncode d j) := by
  have hcoord (i : Fin d) : Computable (fun w : BitString => capVector d j w i) := by
    by_cases h : i = j
    · simpa [capVector,h] using
        (computable_nat_to_rat.comp (Computable.encode :
          Computable (Encodable.encode : BitString → ℕ)))
    · simpa [capVector,h] using (Computable.const (0 : ℚ) : Computable
        (fun _ : BitString => (0 : ℚ)))
  have hv : Computable (fun w : BitString =>
      List.Vector.ofFn (fun i : Fin d => capVector d j w i)) :=
    Computable.vector_ofFn hcoord
  have hc : Computable (capVector d j) :=
    (Primrec.vector_get'.to_comp.comp hv).of_eq (fun w => by
      funext i
      simp only [List.Vector.get_ofFn])
  exact (rationalEuclideanVectorCode_computable d).comp hc

private theorem capRead_computable (d : ℕ) (j : Fin d) :
    Computable (capRead d j) := by
  have hq : Computable (fun s : BitString => rationalEuclideanVectorDecode d s j) :=
    Computable.fin_app.comp (rationalEuclideanVectorDecode_computable d) (Computable.const j)
  have ha := Computable₂.comp computable₂_ratAdd hq (Computable.const (1/2 : ℚ))
  have hn := Computable₂.comp computable_ratDyadicFloor ha (Computable.const 0)
  exact Computable.option_getD (Computable.decode.comp hn) (Computable.const [])

private def capCanonical (d i : ℕ) : BitString :=
  natBits (euclideanCanonicalIndex d i)

private def capIndex (d : ℕ) (j : Fin d) (w : BitString) : ℕ :=
  decodeBits (capEncode d j w)

private theorem capIndex_code (d : ℕ) (j : Fin d) (w : BitString) :
    capCanonical d (capIndex d j w) = capEncode d j w := by
  unfold capCanonical capIndex capEncode
  rw [euclideanCanonicalIndex_rationalVectorCode]
  simp [rationalEuclideanVectorCode,natBits,decodeBits_natBits]

private theorem capIndex_center (d : ℕ) (j : Fin d) (w : BitString) :
    (euclideanPresentation d).ι (capIndex d j w) =
      rationalEuclideanPoint (capVector d j w) :=
  euclideanPresentation_rationalVectorCode_center d _

private theorem capCenter_plane (w : BitString) :
    rationalEuclideanPoint (capVector 2 0 w) =
      lineParameters (Encodable.encode w : ℝ) 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [capVector,rationalEuclideanPoint_apply]

private theorem capCenter_real (w : BitString) :
    rationalEuclideanPoint (capVector 1 0 w) =
      euclideanOne (Encodable.encode w : ℝ) := by
  apply PiLp.ext
  intro i
  fin_cases i
  simp [capVector,rationalEuclideanPoint_apply,euclideanOne]

private theorem capRead_correct (d : ℕ) (j : Fin d) (w : BitString) (i : ℕ)
    (h : dist ((euclideanPresentation d).ι i j) (Encodable.encode w : ℝ) < 1/2) :
    capRead d j (capCanonical d i) = w := by
  let q := (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
  have hcode : capCanonical d i = rationalEuclideanVectorCode d q := rfl
  have hd : |(q j : ℝ) - (Encodable.encode w : ℝ)| < 1/2 := by
    rw [euclideanPresentation_center_rationalVector] at h
    simpa only [q,rationalEuclideanPoint_apply,Real.dist_eq] using h
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  have hlow : (Encodable.encode w : ℚ) ≤ q j + 1/2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith only [hl]
  have hupp : q j + 1/2 < (Encodable.encode w : ℚ) + 1 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    linarith only [hu]
  have hnon : (0 : ℚ) ≤ q j + 1/2 := (Nat.cast_nonneg _).trans hlow
  have hround : ratDyadicFloor (q j + 1/2) 0 = Encodable.encode w := by
    rw [ratDyadicFloor_eq_floor]
    simp only [pow_zero,Nat.cast_one,mul_one]
    exact (Nat.floor_eq_iff hnon).mpr ⟨hlow,hupp⟩
  simp only [capRead,hcode,rationalEuclideanVectorDecode_code,hround,
    Encodable.encodek,Option.getD_some]

private theorem capRead_plane (w : BitString) (r t : ℕ) (z : PlanePoint)
    (hr : 3 ≤ r) (ht : 2 ≤ t)
    (hz : dist z (lineParameters (Encodable.encode w : ℝ) 0) < dyadicRadius (r+4))
    (i : ℕ) (hi : dist ((euclideanPresentation 2).ι i) z < dyadicRadius t) :
    capRead 2 0 (capCanonical 2 i) = w := by
  apply capRead_correct
  have htri := dist_triangle ((euclideanPresentation 2).ι i) z
    (lineParameters (Encodable.encode w : ℝ) 0)
  have hcoord := euclidean_coordinate_dist_le ((euclideanPresentation 2).ι i)
    (lineParameters (Encodable.encode w : ℝ) 0) (0 : Fin 2)
  rw [lineParameters_zero] at hcoord
  have ht' := dyadicRadius_antitone ht
  have hr' := dyadicRadius_antitone (show 3 ≤ r+4 by omega)
  have h2 : dyadicRadius 2 = (1/4 : ℝ) := by norm_num [dyadicRadius]
  have h3 : dyadicRadius 3 = (1/8 : ℝ) := by norm_num [dyadicRadius]
  linarith only [htri,hcoord,hi,hz,ht',hr',h2,h3]

private theorem capRead_real (p : BitString) (i : ℕ)
    (hi : dist ((euclideanPresentation 1).ι i)
      (euclideanOne (Encodable.encode p : ℝ)) < dyadicRadius 2) :
    capRead 1 0 (capCanonical 1 i) = p := by
  apply capRead_correct
  have hcoord := euclidean_coordinate_dist_le ((euclideanPresentation 1).ι i)
    (euclideanOne (Encodable.encode p : ℝ)) (0 : Fin 1)
  change dist ((euclideanPresentation 1).ι i 0) (Encodable.encode p : ℝ) ≤ _ at hcoord
  have h2 : dyadicRadius 2 = (1/4 : ℝ) := by norm_num [dyadicRadius]
  linarith only [hcoord,hi,h2]

-- Each dovetail index uses its own fixed finite oracle prefix, not the current
-- (possibly longer) prefix. This makes the first selected witness persistent.
private abbrev CapSearchData := List ℕ × ℕ × BitString

private def capCandidate (a : CapSearchData) (n : ℕ) : Option BitString :=
  let p := (Encodable.decode (α := BitString) n.unpair.1).getD []
  bif decide (p.length = a.2.1) &&
      decide (uApprox (a.1.take n) (p,[]) = some a.2.2)
    then some p else none

private theorem capCandidate_primrec : Primrec₂ capCandidate := by
  let B := CapSearchData × ℕ
  have hp : Primrec (fun b : B =>
      (Encodable.decode (α := BitString) b.2.unpair.1).getD []) :=
    Primrec.option_getD.comp
      (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (Primrec.const [])
  have hl : Primrec (fun b : B => b.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hw : Primrec (fun b : B => b.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htake : Primrec (fun b : B => b.1.1.take b.2) :=
    Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have hu := primrec_uApprox htake (hp.pair (Primrec.const []))
  have hlen := Primrec.eq.decide.comp (Primrec.list_length.comp hp) hl
  have hrun := Primrec.eq.decide.comp hu (Primrec.option_some.comp hw)
  exact (Primrec.cond (Primrec.and.comp hlen hrun)
    (Primrec.option_some.comp hp) (Primrec.const none)).to₂

private def capSearchStage (a : CapSearchData) : Option BitString :=
  (List.range a.1.length).findSome? (capCandidate a)

private theorem capSearchStage_primrec : Primrec capSearchStage :=
  primrec_findSome_range (Primrec.list_length.comp Primrec.fst) capCandidate_primrec

private theorem capSearchStage_persistent (A : Set ℕ) (L : ℕ) (w p : BitString)
    {t u : ℕ} (htu : t ≤ u)
    (hp : capSearchStage (charPrefix A t,L,w) = some p) :
    capSearchStage (charPrefix A u,L,w) = some p := by
  have ht : ∀ n < t, capCandidate (charPrefix A t,L,w) n =
      capCandidate (charPrefix A u,L,w) n := by
    intro n hn
    simp only [capCandidate,take_charPrefix A hn.le,
      take_charPrefix A (hn.le.trans htu)]
  simp only [capSearchStage,length_charPrefix] at hp ⊢
  obtain ⟨n,hn,hp,hnone⟩ := findSome?_range_eq_some_iff.mp hp
  exact findSome?_range_eq_some_iff.mpr ⟨n,hn.trans_le htu,
    (ht n hn).symm.trans hp,
    fun j hj => (ht j (hj.trans hn)).symm.trans (hnone j hj)⟩

private def capSelect (A : Set ℕ) (L : ℕ) (w : BitString) : Part BitString :=
  Nat.rfindOpt (fun t => capSearchStage (charPrefix A t,L,w))

private theorem capSelect_mem (A : Set ℕ) (L : ℕ) (w p : BitString) :
    p ∈ capSelect A L w ↔ ∃ t, capSearchStage (charPrefix A t,L,w) = some p := by
  have hmono : ∀ {v : BitString} {t u : ℕ}, t ≤ u →
      v ∈ capSearchStage (charPrefix A t,L,w) →
      v ∈ capSearchStage (charPrefix A u,L,w) := by
    intro v t u htu hv
    exact Option.mem_def.mpr
      (capSearchStage_persistent A L w v htu (Option.mem_def.mp hv))
  unfold capSelect
  simpa only [Option.mem_def] using (Nat.rfindOpt_mono hmono (a := p))

private theorem capSelect_sound (A : Set ℕ) (L : ℕ) (w p : BitString)
    (hp : p ∈ capSelect A L w) :
    p.length = L ∧ produces (uniformOraclePrefix A) p [] w := by
  obtain ⟨t,ht⟩ := (capSelect_mem A L w p).mp hp
  simp only [capSearchStage,length_charPrefix] at ht
  obtain ⟨n,hn,hp',_⟩ := findSome?_range_eq_some_iff.mp ht
  simp only [capCandidate,take_charPrefix A hn.le,cond_some_none_eq_some,
    Bool.and_eq_true,decide_eq_true_eq] at hp'
  rcases hp' with ⟨⟨hlen,hrun⟩,heq⟩
  exact ⟨heq ▸ hlen,heq ▸ uApprox_sound A n
    ((Encodable.decode (α := BitString) n.unpair.1).getD [],[]) w hrun⟩

private theorem capSelect_exists (A : Set ℕ) (w : BitString) :
    ∃ p : BitString, p ∈ capSelect A (uK A w []) w := by
  obtain ⟨q,hq,hprod⟩ := capShortest A w []
  obtain ⟨s,hs⟩ := uApprox_complete A (q,[]) w hprod
  let n := Nat.pair (Encodable.encode q) s
  have hn : s ≤ n := Nat.right_le_pair _ _
  have hc : capCandidate (charPrefix A (n+1),uK A w [],w) n = some q := by
    simp only [capCandidate,take_charPrefix A (Nat.le_succ n)]
    have hu := hs n hn
    simp only [n,Nat.unpair_pair,Encodable.encodek,Option.getD_some,hq,hu,
      decide_true,Bool.and_self,Bool.cond_true]
  cases he : capSearchStage (charPrefix A (n+1),uK A w [],w) with
  | some p => exact ⟨p,(capSelect_mem A _ w p).mpr ⟨n+1,he⟩⟩
  | none =>
    simp only [capSearchStage,length_charPrefix] at he
    have hn' := List.findSome?_eq_none_iff.mp he n
      (List.mem_range.mpr (Nat.lt_succ_self n))
    rw [hc] at hn'
    contradiction

private def capHeader (L : ℕ) : BitString := pairCode (natBits L) []

private def capHeaderOK (p : BitString) : Bool :=
  decide (p = pairCode (decodeFirst p) [])

private theorem capHeaderOK_primrec : Primrec capHeaderOK := by
  exact Primrec.eq.decide.comp Primrec.id
    (CodedFiniteDistribution.pairCode_primrec.comp
      CodedFiniteDistribution.decodeFirst_primrec (Primrec.const []))

private theorem capHeaderOK_header (L : ℕ) : capHeaderOK (capHeader L) = true := by
  simp [capHeaderOK,capHeader,decodeFirst_pairCode]

private theorem capHeader_prefix {p q : BitString}
    (hp : capHeaderOK p = true) (hq : capHeaderOK q = true)
    (h : p <+: q) : p = q := by
  have hp' : p = pairCode (decodeFirst p) [] := of_decide_eq_true hp
  have hq' : q = pairCode (decodeFirst q) [] := of_decide_eq_true hq
  obtain ⟨t,ht⟩ := h
  rw [hp',hq'] at ht
  have hparts := natCode_append_inj (by
    simpa only [pairCode,List.append_nil,List.append_assoc] using ht)
  have hprefix : decodeFirst p <+: decodeFirst q := ⟨t,hparts.2⟩
  have hfirst : decodeFirst p = decodeFirst q := hprefix.eq_of_length hparts.1
  rw [hp',hq',hfirst]

private def capSelectorMachine (A : Set ℕ) : Map := fun q =>
  bif capHeaderOK q.1 then
    (capSelect A (decodeBits (decodeFirst q.1)) (capRead 2 0 q.2)).map (capEncode 1 0)
  else Part.none

private def capSelectorStage (a : CapTranscript) : Option BitString :=
  bif capHeaderOK a.2.1 then
    (capSearchStage (a.1,decodeBits (decodeFirst a.2.1),capRead 2 0 a.2.2)).map
      (capEncode 1 0)
  else none

private theorem capSelectorStage_computable : Computable capSelectorStage := by
  have hp : Computable (fun a : CapTranscript => a.2.1) :=
    Computable.fst.comp Computable.snd
  have hy : Computable (fun a : CapTranscript => a.2.2) :=
    Computable.snd.comp Computable.snd
  have hh : Computable (fun a : CapTranscript => capHeaderOK a.2.1) :=
    capHeaderOK_primrec.to_comp.comp hp
  have hlen : Computable (fun a : CapTranscript => decodeBits (decodeFirst a.2.1)) :=
    decodeBits_computable.comp (decodeFirst_computable.comp hp)
  have hw : Computable (fun a : CapTranscript => capRead 2 0 a.2.2) :=
    (capRead_computable 2 0).comp hy
  have hargs : Computable (fun a : CapTranscript =>
      (a.1,decodeBits (decodeFirst a.2.1),capRead 2 0 a.2.2)) :=
    Computable.fst.pair (hlen.pair hw)
  have hs : Computable (fun a : CapTranscript =>
      capSearchStage (a.1,decodeBits (decodeFirst a.2.1),capRead 2 0 a.2.2)) :=
    capSearchStage_primrec.to_comp.comp hargs
  have hpost : Computable₂ (fun (_ : CapTranscript) (p : BitString) => capEncode 1 0 p) :=
    ((capEncode_computable 1 0).comp (Computable.snd :
      Computable (fun z : CapTranscript × BitString => z.2))).to₂
  have hm := Computable.option_map hs hpost
  exact Computable.cond hh hm (Computable.const none)

private theorem capSelectorMachine_header (A : Set ℕ) (p y : BitString)
    (hp : (capSelectorMachine A (p,y)).Dom) :
    capHeaderOK p = true := by
  cases h : capHeaderOK p with
  | false =>
    change (bif capHeaderOK p then
      (capSelect A (decodeBits (decodeFirst p)) (capRead 2 0 y)).map (capEncode 1 0)
      else Part.none).Dom at hp
    rw [h] at hp
    change False at hp
    exact hp.elim
  | true => rfl

private theorem capSelectorMachine_prefix (A : Set ℕ) :
    IsPrefixMachine (capSelectorMachine A) := by
  intro y p hp q hq hpq
  exact capHeader_prefix (capSelectorMachine_header A p y hp)
    (capSelectorMachine_header A q y hq) hpq

private theorem capSelector_cost :
    ∃ c : ℕ, ∀ (A : Set ℕ) (L : ℕ) (w p y : BitString),
      p ∈ capSelect A L w → capRead 2 0 y = w →
      uK A (capEncode 1 0 p) y ≤ c * (Nat.clog 2 (L+2)+1) := by
  have hspec (A : Set ℕ) (q : CapInput) (x : BitString) :
      x ∈ capSelectorMachine A q ↔
      ∃ t, capSelectorStage (charPrefix A t,q) = some x := by
    cases h : capHeaderOK q.1 with
    | false => simp [capSelectorMachine,capSelectorStage,h]
    | true =>
      simp only [capSelectorMachine,capSelectorStage,h,Bool.cond_true,Part.mem_map_iff]
      constructor
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨t,ht⟩ := (capSelect_mem A _ _ p).mp hp
        exact ⟨t,by rw [ht,Option.map_some]⟩
      · rintro ⟨t,ht⟩
        obtain ⟨p,hp,hx⟩ := Option.map_eq_some_iff.mp ht
        exact ⟨p,(capSelect_mem A _ _ p).mpr ⟨t,hp⟩,hx⟩
  obtain ⟨c,hc⟩ :=
    capProgram_cost capSelectorMachine capSelectorStage capSelectorStage_computable
      capSelectorMachine_prefix hspec
  refine ⟨c+3,fun A L w p y hp hy => ?_⟩
  have hrun : capEncode 1 0 p ∈ capSelectorMachine A (capHeader L,y) := by
    have hlen : decodeBits (decodeFirst (capHeader L)) = L := by
      unfold capHeader
      rw [decodeFirst_pairCode]
      change decodeBits (Nat.bits L) = L
      exact decodeBits_natBits L
    change capEncode 1 0 p ∈ (bif capHeaderOK (capHeader L) then
      (capSelect A (decodeBits (decodeFirst (capHeader L))) (capRead 2 0 y)).map
        (capEncode 1 0) else Part.none)
    rw [capHeaderOK_header]
    change capEncode 1 0 p ∈
      (capSelect A (decodeBits (decodeFirst (capHeader L))) (capRead 2 0 y)).map
        (capEncode 1 0)
    rw [hlen,hy]
    exact (Part.mem_map_iff (capEncode 1 0)).mpr ⟨p,hp,rfl⟩
  have h := hc A (capHeader L) y (capEncode 1 0 p) hrun
  have hb : (natBits L).length ≤ Nat.clog 2 (L+2) := by
    change (Nat.bits L).length ≤ Nat.clog 2 (L+2)
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (show L < L+2 by omega).trans_le (Nat.le_pow_clog (by decide) _)
  have hl : (capHeader L).length = 2*(natBits L).length+1 := by
    rw [capHeader,length_pairCode,List.length_nil]
    omega
  let k := Nat.clog 2 (L+2)+1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hm := Nat.mul_le_mul_left (c+1) hk
  rw [Nat.mul_one] at hm
  change uK A (capEncode 1 0 p) y ≤ (c+3)*k
  rw [show c+3 = 2+(c+1) by omega,Nat.add_mul]
  dsimp [k] at hm ⊢
  omega

-- Finite natural minima, and a uniform bound on every inner conditional minimum.
private theorem capInf_attained (K : ℕ → ℕ) (P : ℕ → Prop)
    (hne : ∃ i, P i) :
    ∃ i, P i ∧ (⨅ j, ⨅ (_ : P j), (K j : ENat)) = (K i : ENat) := by
  let S := {b | ∃ i, P i ∧ K i = b}
  obtain ⟨j,hj⟩ := hne
  have hS : S.Nonempty := ⟨K j,j,hj,rfl⟩
  obtain ⟨i,hi,hmin⟩ := Nat.sInf_mem (s := S) hS
  refine ⟨i,hi,le_antisymm (iInf_le_of_le i (iInf_le_of_le hi le_rfl)) ?_⟩
  refine le_iInf fun j => le_iInf fun hj => ?_
  exact_mod_cast hmin.trans_le (Nat.sInf_le (show K j ∈ S from ⟨j,hj,rfl⟩))

private theorem capPrecision_attained (d : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ i, dist ((euclideanPresentation d).ι i) z < dyadicRadius t ∧
      uPrecisionComplexityNat d A z t = uK A (capCanonical d i) [] := by
  obtain ⟨i,hi,he⟩ := capInf_attained (fun j => uK A (capCanonical d j) [])
    (fun j => dist ((euclideanPresentation d).ι j) z < dyadicRadius t)
    ⟨euclideanPointIndex z t,euclideanPointIndex_spec z t⟩
  refine ⟨i,hi,?_⟩
  change (uPrecisionComplexity d A z t).toNat = _
  rw [show uPrecisionComplexity d A z t = (uK A (capCanonical d i) [] : ENat) from he,
    ENat.toNat_natCast]

private theorem capPrecision_le (d : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (t i : ℕ)
    (hi : dist ((euclideanPresentation d).ι i) z < dyadicRadius t) :
    uPrecisionComplexityNat d A z t ≤ uK A (capCanonical d i) [] := by
  have h : uPrecisionComplexity d A z t ≤ (uK A (capCanonical d i) [] : ENat) :=
    iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)

private theorem capConditional_le (A : Set ℕ) (y : RealPoint) (z : PlanePoint)
    (t r i B : ℕ) (hi : dist ((euclideanPresentation 1).ι i) y < dyadicRadius t)
    (hB : ∀ j, dist ((euclideanPresentation 2).ι j) z < dyadicRadius r →
      uK A (capCanonical 1 i) (capCanonical 2 j) ≤ B) :
    uConditionalPrecisionComplexity 1 2 A y z t r ≤ (B : ENat) := by
  unfold uConditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => iInf_le_of_le i (iInf_le_of_le hi ?_)
  exact_mod_cast hB j hj

private theorem capConditional_attained (A : Set ℕ) (y : RealPoint) (z : PlanePoint)
    (t r j : ℕ) (hj : dist ((euclideanPresentation 2).ι j) z < dyadicRadius r)
    (hfin : uConditionalPrecisionComplexity 1 2 A y z t r ≠ ⊤) :
    ∃ i, dist ((euclideanPresentation 1).ι i) y < dyadicRadius t ∧
      uK A (capCanonical 1 i) (capCanonical 2 j) ≤
        uConditionalPrecisionComplexityNat 1 2 A y z t r := by
  obtain ⟨i,hi,hmin⟩ :=
    capInf_attained (fun i => uK A (capCanonical 1 i) (capCanonical 2 j))
      (fun i => dist ((euclideanPresentation 1).ι i) y < dyadicRadius t)
      ⟨euclideanPointIndex y t,euclideanPointIndex_spec y t⟩
  refine ⟨i,hi,?_⟩
  have h : (uK A (capCanonical 1 i) (capCanonical 2 j) : ENat) ≤
      uConditionalPrecisionComplexity 1 2 A y z t r := by
    rw [← hmin]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  simpa only [ENat.toNat_natCast,uConditionalPrecisionComplexityNat] using
    (ENat.toNat_le_toNat h hfin)

/-- Near an integer-coded planar point, the precision-two complexity differs
from the oracle complexity of the encoded word by a uniform additive constant.
The witness `p` has the minimum oracle description length `uK D w []`,
satisfies the stated unconditional incompressibility and ordinary conditional
comparison, and has logarithmic oracle-relative conditional recovery cost
at its integer-coded real point. The internal construction selects a program
that produces `w` on `uniformOraclePrefix D` with empty condition; actual
production is not an exported conjunct of this theorem.
This is the integer-part ingredient in the all-point uniformity obstruction
for Lemma 8 of arXiv:1612.00143v3 and arXiv:2102.00134v3. -/
theorem integer_point_cap_shortest_program :
    ∃ c : ℕ, ∀ (w : BitString) (r : ℕ) (z : PlanePoint),
      3 ≤ r →
      dist z (lineParameters (Encodable.encode w : ℝ) 0) <
        dyadicRadius (r + 4) →
      ∀ D : Set ℕ,
        let L := uK D w []
        |(uPrecisionComplexityNat 2 D z 2 : ℝ) - (L : ℝ)| ≤ c ∧
        ∃ p : BitString,
          p.length = L ∧
          L ≤ uK ∅ p [] + c ∧
          uK ∅ p w ≤
            uConditionalPrecisionComplexityNat 1 2 ∅
              (euclideanOne (Encodable.encode p : ℝ)) z 2 r + c ∧
          uConditionalPrecisionComplexityNat 1 2 D
              (euclideanOne (Encodable.encode p : ℝ)) z 2 r ≤
            c * (Nat.clog 2 (L + 2) + 1) := by
  obtain ⟨a,ha⟩ := capMap_cost (fun _ => []) (capEncode 2 0)
    (Computable.const []) (capEncode_computable 2 0)
  obtain ⟨b,hb⟩ := capMap_cost (fun _ => []) (capRead 2 0)
    (Computable.const []) (capRead_computable 2 0)
  obtain ⟨d,hd⟩ := capExecute_cost
  obtain ⟨e,he⟩ := capMap_cost (capEncode 2 0) (capRead 1 0)
    (capEncode_computable 2 0) (capRead_computable 1 0)
  obtain ⟨f,hf⟩ := capMap_cost (fun _ => []) id
    (Computable.const []) Computable.id
  obtain ⟨g,hg⟩ := capSelector_cost
  let c := a+b+d+e+f+g
  refine ⟨c,fun w r z hr hz D => ?_⟩
  dsimp only
  let L := uK D w []
  let j := capIndex 2 0 w
  have hjcenter : (euclideanPresentation 2).ι j =
      lineParameters (Encodable.encode w : ℝ) 0 :=
    (capIndex_center 2 0 w).trans (capCenter_plane w)
  have hjcode : capCanonical 2 j = capEncode 2 0 w := capIndex_code 2 0 w
  have hjr : dist ((euclideanPresentation 2).ι j) z < dyadicRadius r := by
    rw [hjcenter,dist_comm]
    exact hz.trans_le (dyadicRadius_antitone (by omega))
  have hj2 : dist ((euclideanPresentation 2).ι j) z < dyadicRadius 2 :=
    hjr.trans_le (dyadicRadius_antitone (by omega))
  have hUpper : uPrecisionComplexityNat 2 D z 2 ≤ L+a := by
    have h := capPrecision_le 2 D z 2 j hj2
    rw [hjcode] at h
    exact h.trans (ha D w [])
  obtain ⟨i,hi,hmin⟩ := capPrecision_attained 2 D z 2
  have hLower : L ≤ uPrecisionComplexityNat 2 D z 2+b := by
    have h := hb D (capCanonical 2 i) []
    rw [capRead_plane w r 2 z hr le_rfl hz i hi,← hmin] at h
    exact h
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
  · have h : (L : ℝ) ≤ (uPrecisionComplexityNat 2 D z 2 : ℝ)+b := by exact_mod_cast hLower
    have hc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by dsimp [c]; omega)
    linarith
  · have h : (uPrecisionComplexityNat 2 D z 2 : ℝ) ≤ (L : ℝ)+a := by exact_mod_cast hUpper
    have hc : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by dsimp [c]; omega)
    linarith
  obtain ⟨p,hp⟩ := capSelect_exists D w
  obtain ⟨hplen,hprod⟩ := capSelect_sound D L w p hp
  refine ⟨p,hplen,?_,?_,?_⟩
  · have h := hd D p w hprod
    dsimp [L,c] at *
    omega
  · let y := euclideanOne (Encodable.encode p : ℝ)
    let k := capIndex 1 0 p
    have hkcenter : (euclideanPresentation 1).ι k = y :=
      (capIndex_center 1 0 p).trans (capCenter_real p)
    have hk : dist ((euclideanPresentation 1).ι k) y < dyadicRadius 2 := by
      rw [hkcenter,dist_self]
      exact dyadicRadius_pos 2
    have hbound : uConditionalPrecisionComplexity 1 2 ∅ y z 2 r ≤
        (uK ∅ (capCanonical 1 k) [] + f : ℕ) := by
      exact capConditional_le ∅ y z 2 r k _ hk (fun i _ =>
        hf ∅ (capCanonical 1 k) (capCanonical 2 i))
    have hfin : uConditionalPrecisionComplexity 1 2 ∅ y z 2 r ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbound
    obtain ⟨k',hk',hmin'⟩ := capConditional_attained ∅ y z 2 r j hjr hfin
    have h := he ∅ (capCanonical 1 k') w
    rw [capRead_real p k' hk',← hjcode] at h
    have hc : e ≤ c := by dsimp [c]; omega
    exact h.trans (Nat.add_le_add hmin' hc)
  · let y := euclideanOne (Encodable.encode p : ℝ)
    let k := capIndex 1 0 p
    have hkcenter : (euclideanPresentation 1).ι k = y :=
      (capIndex_center 1 0 p).trans (capCenter_real p)
    have hk : dist ((euclideanPresentation 1).ι k) y < dyadicRadius 2 := by
      rw [hkcenter,dist_self]
      exact dyadicRadius_pos 2
    have hkcode : capCanonical 1 k = capEncode 1 0 p := capIndex_code 1 0 p
    let B := g*(Nat.clog 2 (L+2)+1)
    have hbound := capConditional_le D y z 2 r k B hk (fun i hi => by
      rw [hkcode]
      exact hg D L w p (capCanonical 2 i) hp
        (capRead_plane w r r z hr (by omega) hz i hi))
    have hn : uConditionalPrecisionComplexityNat 1 2 D y z 2 r ≤ B := by
      exact (ENat.toNat_le_toNat hbound (ENat.natCast_ne_top _)).trans_eq
        (ENat.toNat_natCast _)
    exact hn.trans (Nat.mul_le_mul_right _ (show g ≤ c by dsimp [c]; omega))

end

end Kolmogorov.PointToSet
