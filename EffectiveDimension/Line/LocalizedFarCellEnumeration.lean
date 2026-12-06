/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedOracleHitting
import EffectiveDimension.Line.LocalizedEnumerationMidpoint
import EffectiveDimension.Line.LineEnumerationUniformRank
import EffectiveDimension.Line.LineEnumerationQueries
import EffectiveDimension.Line.LineEnumerationCardinality
import EffectiveDimension.Line.LineEnumerationCompetitor
import EffectiveDimension.UniformOracle.Precision
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.UniformOracle.FiniteAdvice
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Batteries.Tactic.OpenPrivate
namespace Kolmogorov.PointToSet
open scoped Computability ENNReal Topology BigOperators
noncomputable section
open private uniformPrecision_attained uniformPrecision_le_rationalCode natBits_length_le_self
  from EffectiveDimension.Line.LineEnumerationUniformRank
open private uniform_rank_cost from EffectiveDimension.Line.LocalizedOracleHitting
open private lineHit_log_linear from EffectiveDimension.Line.LineEnumerationHittingCosts
open private lineMetricNearbyFloor_offset from EffectiveDimension.Line.LineEnumerationBound
private def scaleError (r : ℕ) : ℝ := Real.logb 2 ((r : ℝ)+2)+1
private theorem scaleError_one (r : ℕ) : 1 ≤ scaleError r := by
  unfold scaleError; linarith only [capLogScale_nonneg r]
private theorem scaleError_linear (r : ℕ) : scaleError r ≤ (r:ℝ)+3 := by
  unfold scaleError; linarith only [lineHit_log_linear r]
private theorem bounded_header (B r n : ℕ) (hB : 1≤B) (hn : n≤max B r) : (n:ℝ) ≤ (B:ℝ)*((r:ℝ)+2) := by
  have hr : r ≤ B*(r+2) := (Nat.le_add_right r 2).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (r+2) hB); have hb : B ≤ B*(r+2) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left B (show 1≤r+2 by omega)
  exact_mod_cast hn.trans (max_le hb hr)
private theorem bits_scale (D : ℝ) (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r n : ℕ, (n:ℝ) ≤ D*((r:ℝ)+2) → ((natBits n).length:ℝ) ≤ C*scaleError r := by
  refine ⟨2+|Real.logb 2 (D+1)|,by positivity,?_⟩
  intro r n h
  have hn : (n:ℝ)+1 ≤ (D+1)*((r:ℝ)+2) := by nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hn
  rw [Real.logb_mul (by positivity) (by positivity)] at hh
  have hb := length_bits_le_logb_add_one n
  change ((natBits n).length:ℝ) ≤ Real.logb 2 ((n:ℝ)+1)+1 at hb
  have he := mul_le_mul_of_nonneg_left (scaleError_one r) (show 0≤1+|Real.logb 2 (D+1)| by positivity)
  unfold scaleError at *
  nlinarith only [hb,hh,he,le_abs_self (Real.logb 2 (D+1))]
private theorem literal_cost (F : BitString × BitString → BitString) (hF : Computable F) (D : ℝ) (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Set ℕ) (r : ℕ) (w a : BitString), (a.length:ℝ) ≤ D*scaleError r → (uK A (F (w,a)) []:ℝ) ≤ (uK A w []:ℝ)+C*scaleError r := by
  obtain ⟨c,hc⟩ := uK_le_literal_advice (fun z => Part.some (F z)) hF.partrec
  refine ⟨3*D+c,by positivity,?_⟩
  intro A r w a ha
  have hh := hc A w a (F (w,a)) [] (Part.mem_some _); have hb := natBits_length_le_self a.length; have h : uK A (F (w,a)) [] ≤ uK A w []+3*a.length+c := by omega
  have hr : (uK A (F (w,a)) []:ℝ) ≤ (uK A w []:ℝ)+3*(a.length:ℝ)+c := by exact_mod_cast h
  nlinarith only [hr,ha,mul_le_mul_of_nonneg_left (scaleError_one r) (Nat.cast_nonneg (α:=ℝ) c)]
private theorem transform_cost (F : BitString → BitString) (hF : Computable F) : ∃ c : ℕ, ∀ A w, uK A (F w) [] ≤ uK A w []+c := by
  obtain ⟨c,hc⟩ := uK_le_literal_advice (fun z => Part.some (F z.1)) (hF.comp Computable.fst).partrec
  refine ⟨c,fun A w => ?_⟩
  simpa [natBits] using hc A w [] (F w) [] (Part.mem_some _)
private def pairCandidate (l : List ℕ) (w : BitString) (i : ℕ) : Option BitString := (uApprox l (w.take i,[])).bind fun x =>
    (uApprox l (w.drop i,x)).map fun y => pairCode x y
private def pairTranscript (l : List ℕ) (w : BitString) : Option BitString := (List.range (w.length+1)).findSome? (pairCandidate l w)
private theorem pairCandidate_primrec : Primrec (fun z : (List ℕ × BitString) × ℕ => pairCandidate z.1.1 z.1.2 z.2) := by
  let X := (List ℕ × BitString) × ℕ; let Y := X × BitString; have hl : Primrec (fun z : X => z.1.1) := Primrec.fst.comp Primrec.fst; have hw : Primrec (fun z : X => z.1.2) := Primrec.snd.comp Primrec.fst; have ht := Primrec.list_take.comp Primrec.snd hw
  have hd := Primrec.list_drop.comp Primrec.snd hw; have h₁ := primrec_uApprox hl (ht.pair (Primrec.const ([] : BitString))); have h₂ := primrec_uApprox (hl.comp (Primrec.fst : Primrec (fun z : Y => z.1))) ((hd.comp Primrec.fst).pair Primrec.snd); have hp := CodedFiniteDistribution.pairCode_primrec; have hpair : Primrec (fun z : Y × BitString => pairCode z.1.2 z.2) := hp.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind h₁ (Primrec.option_map h₂ hpair.to₂).to₂
private theorem pairTranscript_primrec : Primrec (fun z : List ℕ × BitString => pairTranscript z.1 z.2) := primrec_findSome_range (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)) pairCandidate_primrec.to₂
private def pairOperator (z : List ℕ × ℕ) : Option ℕ := (Encodable.decode (α:=BitString × BitString) z.2).bind fun p =>
    (pairTranscript z.1 p.1).map Encodable.encode
section
attribute [local irreducible] pairTranscript
private theorem pairOperator_computable : Computable pairOperator := by
  let X := List ℕ × ℕ; let Y := X × (BitString × BitString); have hdec : Primrec (fun z : X => Encodable.decode (α:=BitString × BitString) z.2) := Primrec.decode.comp Primrec.snd; have htrans : Primrec (fun z : Y => pairTranscript z.1.1 z.2.1) := pairTranscript_primrec.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))
  have henc : Primrec₂ (fun (_ : Y) (w : BitString) => Encodable.encode w) := (Primrec.encode.comp (Primrec.snd : Primrec (@Prod.snd Y BitString))).to₂
  unfold pairOperator
  exact (Primrec.option_bind hdec (Primrec.option_map htrans henc).to₂).to_comp
end
private theorem pairTranscript_sound (A : Set ℕ) (u : ℕ) (w z : BitString) (h : pairTranscript (charPrefix A u) w = some z) : twoStagePairSpec (uniformOraclePrefix A) (fun x _ => x) w z := by
  obtain ⟨i,_,hi,_⟩ := findSome?_range_eq_some_iff.mp h; obtain ⟨x,hx,hy⟩ := Option.bind_eq_some_iff.mp hi; obtain ⟨y,hy',hz⟩ := Option.map_eq_some_iff.mp hy
  exact ⟨w.take i,w.drop i,x,y,(List.take_append_drop i w).symm,
    uApprox_sound A u _ _ hx,uApprox_sound A u _ _ hy',hz.symm⟩
private theorem pairTranscript_complete (A : Set ℕ) (w z : BitString) (h : twoStagePairSpec (uniformOraclePrefix A) (fun x _ => x) w z) : ∃ u, pairTranscript (charPrefix A u) w = some z := by
  obtain ⟨p,q,x,y,rfl,hp,hq,rfl⟩ := h; obtain ⟨u,hu⟩ := uApprox_complete A (p,[]) x hp; obtain ⟨v,hv⟩ := uApprox_complete A (q,x) y hq; let t := max u v; have hc : pairCandidate (charPrefix A t) (p++q) p.length = some (pairCode x y) := by
    simp [pairCandidate,hu t (le_max_left _ _),hv t (le_max_right _ _)]
  refine ⟨t,?_⟩
  cases he : pairTranscript (charPrefix A t) (p++q) with
  | none =>
    have hh : p.length ∈ List.range ((p++q).length+1) := by rw [List.mem_range,List.length_append]; omega
    have hn := List.findSome?_eq_none_iff.mp he p.length hh
    rw [hc] at hn
    contradiction
  | some a =>
    congr 1
    exact twoStagePairSpec_unique (uniformOraclePrefix_isPrefixMachine A) (pairTranscript_sound A t _ _ he) ⟨p,q,x,y,rfl,hp,hq,rfl⟩
private theorem pairOperator_spec (A : Set ℕ) (n v : ℕ) : v ∈ mapToNatFun (twoStagePairBuilder (uniformOraclePrefix A) (fun x _ => x)) n ↔ ∃ u, v ∈ Part.ofOption (pairOperator (charPrefix A u,n)) := by
  have hpre := uniformOraclePrefix_isPrefixMachine A
  simp only [mapToNatFun, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_ofOption, Option.mem_def]
  constructor
  · rintro ⟨p,hp,z,hz,rfl⟩
    obtain ⟨u,hu⟩ := pairTranscript_complete A p.1 z ((mem_twoStagePairBuilder_iff hpre).mp hz)
    exact ⟨u,by simp only [pairOperator,hp,Option.bind_some,hu,Option.map_some]⟩
  · rintro ⟨u,hu⟩
    unfold pairOperator at hu
    obtain ⟨p,hp,hz⟩ := Option.bind_eq_some_iff.mp hu; obtain ⟨z,htrans,hcode⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨p,hp,z,(mem_twoStagePairBuilder_iff hpre).mpr (pairTranscript_sound A u p.1 z htrans),hcode⟩
private theorem uniform_pair_cost : ∃ c : ℕ, ∀ (A : Set ℕ) (x y : BitString), uK A (pairCode x y) [] ≤ uK A x []+uK A y x+c := by
  obtain ⟨c,hc⟩ := uniform_invariance (fun z => Part.ofOption (pairOperator z)) (Computable.ofOption pairOperator_computable)
  refine ⟨c,fun A x y => ?_⟩
  let U := uniformOraclePrefix A; let ctx : BitString → ℕ → BitString := fun x _ => x; let M := twoStagePairBuilder U ctx; have hpre := uniformOraclePrefix_isPrefixMachine A; obtain ⟨p,hp,hpl⟩ := exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top A x []); obtain ⟨q,hq,hql⟩ := exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top A y x)
  have hpLen : p.length = uK A x [] := ENat.natCast_inj.mp (hpl.trans (uK_coe A x []).symm); have hqLen : q.length = uK A y x := ENat.natCast_inj.mp (hql.trans (uK_coe A y x).symm); have hInv : KP U (pairCode x y) [] ≤ KP M (pairCode x y) [] + (c:ENat) := hc A M (twoStagePairBuilder_isPrefixMachine hpre) (pairOperator_spec A) (pairCode x y) []
  have hLen : KP M (pairCode x y) [] ≤ ((p.length+q.length:ℕ):ENat) := KP_twoStagePairBuilder_le_of_produces (ctx:=ctx) hpre hp hq; have h := hInv.trans (add_le_add hLen (le_refl (c:ENat)))
  change KP (uniformOraclePrefix A) (pairCode x y) [] ≤ _ at h; rw [hpLen,hqLen,← uK_coe] at h
  exact_mod_cast h
private theorem oracle_ignoring : ∃ c : ℕ, ∀ A w y, uK A w y ≤ uK ∅ w y+c := by
  obtain ⟨F,hF,h⟩ := uniformOraclePrefix_stringOperator; let g (z : List ℕ × ℕ) := (List.replicate z.1.length 0,z.2); have hg : Computable g := (Primrec.list_replicate.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 0)).to_comp.pair Computable.snd; obtain ⟨c,hc⟩ := uniform_invariance (F ∘ g) (hF.comp hg); have hnil (u : ℕ) : charPrefix ∅ u = List.replicate u 0 := by
    apply List.ext_getElem
    · simp
    · intro n hn hn'; rw [getElem_charPrefix]; simp
  refine ⟨c,fun A w y => uK_le_of_KP_le (hc A (uniformOraclePrefix ∅) (uniformOraclePrefix_isPrefixMachine ∅) ?_ w y)⟩
  intro n v; rw [h]
  change (∃ u, v ∈ F (charPrefix ∅ u,n)) ↔ ∃ u, v ∈ F (List.replicate (charPrefix A u).length 0,n)
  simp only [hnil,length_charPrefix]
private theorem conditional_center (A : Set ℕ) (p z : PlanePoint) (m r j : ℕ) (hj : dist ((euclideanPresentation 2).ι j) z < dyadicRadius r) : ∃ i, dist ((euclideanPresentation 2).ι i) p < dyadicRadius m ∧ uK A (natBits (euclideanCanonicalIndex 2 i)) (natBits (euclideanCanonicalIndex 2 j)) ≤
        uConditionalPrecisionComplexityNat 2 2 A p z m r := by
  classical
  let i₀ := euclideanPointIndex p m; let w₀ := natBits (euclideanCanonicalIndex 2 i₀); obtain ⟨c,hc⟩ := exists_uK_oraclePrefixComplexityNat_comparison A; obtain ⟨c',hc'⟩ := oracle_condition_map_le A (fun _ : BitString => ([] : BitString)) (Computable.const []); let B := oraclePrefixComplexityNat A w₀ [] + c' + c
  have hb (y : BitString) : uK A w₀ y ≤ B := (hc w₀ y).1.trans (Nat.add_le_add_right (hc' w₀ y) c); let K := uConditionalPrecisionComplexity 2 2 A p z m r; have hbound : K ≤ (B:ENat) := by
    unfold K uConditionalPrecisionComplexity
    refine iSup_le fun l => iSup_le fun _ => iInf_le_of_le i₀ (iInf_le_of_le (euclideanPointIndex_spec p m) ?_)
    exact_mod_cast hb (natBits (euclideanCanonicalIndex 2 l))
  have hfin : K ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top B) hbound
  by_contra h
  have hlow : ((K.toNat+1:ℕ):ENat) ≤ K := by
    unfold K uConditionalPrecisionComplexity
    apply le_iSup_of_le j
    apply le_iSup_of_le hj
    refine le_iInf fun i => le_iInf fun hi => ?_
    have hh := not_le.mp (fun hle => h ⟨i,hi,hle⟩)
    change K.toNat < uK A (natBits (euclideanCanonicalIndex 2 i)) (natBits (euclideanCanonicalIndex 2 j)) at hh
    exact_mod_cast Nat.succ_le_of_lt hh
  have hn : (K.toNat+1:ℕ) ≤ K.toNat := by
    exact_mod_cast (show ((K.toNat+1:ℕ):ENat) ≤ (K.toNat:ENat) from hlow.trans_eq (ENat.natCast_toNat hfin).symm)
  omega
private theorem radius_scale (r s : ℕ) : (2:ℝ)^s * dyadicRadius (r+s) = dyadicRadius r := by
  simp only [dyadicRadius,inv_pow,pow_add]
  field_simp
private def nearbyGridCode (d s : ℕ) (z : BitString × BitString) : BitString := rationalConditionalNearbyCode d z.1 (decodeBits (decodeFirst z.2)+s) (decodeBits (decodeSecond z.2))
section
attribute [local irreducible] decodeFirst decodeSecond decodeBits rationalConditionalNearbyCode
private theorem nearbyGridCode_computable (d s : ℕ) : Computable (nearbyGridCode d s) := by
  let X := BitString × BitString; have ht : Computable (fun z : X => z.2) := Computable.snd; have hr : Computable (fun z : X => decodeBits (decodeFirst z.2)) := decodeBits_computable.comp (decodeFirst_computable.comp ht); have ha : Computable (fun z : X => decodeBits (decodeSecond z.2)) := decodeBits_computable.comp (decodeSecond_computable.comp ht)
  have hrs : Computable (fun z : X => decodeBits (decodeFirst z.2)+s) := Primrec.nat_add.to_comp.comp hr (Computable.const s)
  exact (rationalConditionalNearbyCode_computable d).comp ((Computable.fst.pair hrs).pair ha)
end
section
attribute [local irreducible] lineMetricNearbyAdviceBound uK rationalConditionalNearbyCode decodeBits natBits
private theorem grid_cost (d s : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A (z : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℚ) r,
      dist (rationalEuclideanPoint q) z ≤ M*dyadicRadius r →
      (uK A (rationalEuclideanVectorCode d (realDyadicGrid z (r+s))) []:ℝ) ≤
        (uK A (rationalEuclideanVectorCode d q) []:ℝ)+C*scaleError r := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((2:ℝ)^s*M+2); let K := lineMetricNearbyAdviceBound d B+1; obtain ⟨D,hD,hbits⟩ := bits_scale (K:ℝ) (by positivity); obtain ⟨C,hC,hcode⟩ := literal_cost (nearbyGridCode d s) (nearbyGridCode_computable d s) (3*D+1) (by positivity)
  refine ⟨C,hC,?_⟩
  intro A z q r hq
  have hn : dist (rationalEuclideanPoint q) z ≤ ((2:ℝ)^s*M)*dyadicRadius (r+s) := by
    rw [mul_comm ((2:ℝ)^s) M,mul_assoc,radius_scale]; exact hq
  obtain ⟨a,ha,he⟩ := lineMetricNearbyGrid_code d z q ((2:ℝ)^s*M) (r+s) B (by linarith) hn; let w := pairCode (natBits r) (natBits a); have hK : 1≤K := by dsimp only [K]; omega
  have hr := hbits r r (bounded_header K r r hK (le_max_right _ _)); have hconst := hbits r a (bounded_header K r a hK ((show a≤K by dsimp only [K]; omega).trans (le_max_left _ _))); have hlen : (w.length:ℝ) ≤ (3*D+1)*scaleError r := by
    rw [length_pairCode]; push_cast
    nlinarith only [hr,hconst,scaleError_one r]
  have hout := hcode A r (rationalEuclideanVectorCode d q) w hlen; have houtEq : nearbyGridCode d s (rationalEuclideanVectorCode d q,w) = rationalEuclideanVectorCode d (realDyadicGrid z (r+s)) := by
    unfold nearbyGridCode w
    have hNatDecode : ∀ n : ℕ, decodeBits (natBits n) = n := (by intro n; unfold natBits; exact decodeBits_natBits n); rw [decodeFirst_pairCode,decodeSecond_pairCode,hNatDecode r,hNatDecode a,he]
  rwa [houtEq] at hout
end
private def cellTest (p₀ : Fin 2 → ℚ) (M : ℚ) (q w : BitString) : Bool := localizedLineTest p₀ M q w &&
    decide (rationalCoarseGridCode 2 (rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 w)) (decodeBits (decodeSecond (decodeFirst q))+3) = w)
private theorem cellTest_computable (p₀ : Fin 2 → ℚ) (M : ℚ) : Computable (fun z : BitString × BitString => cellTest p₀ M z.1 z.2) := by
  let X := BitString × BitString; have ht := localizedLineTest_computable p₀ M; have hvec : Computable (fun z : X => rationalEuclideanVectorDecode 2 z.2) := (rationalEuclideanVectorDecode_computable 2).comp Computable.snd; have hcode := (rationalEuclideanVectorCode_computable 2).comp hvec; have hfst : Computable (fun z : X => z.1) := Computable.fst
  have hscale := Primrec.nat_add.to_comp.comp (decodeBits_computable.comp (decodeSecond_computable.comp (decodeFirst_computable.comp hfst))) (Computable.const 3); have hg := (rationalCoarseGridCode_computable 2).comp (hcode.pair hscale)
  have hc : Computable (fun z : BitString × BitString => decide (rationalCoarseGridCode 2 (rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 z.2)) (decodeBits (decodeSecond (decodeFirst z.1))+3) = z.2)) := Primrec.eq.decide.to_comp.comp hg Computable.snd
  unfold cellTest
  exact Primrec.and.to_comp.comp ht hc
private theorem cellTest_grid (p₀ : Fin 2 → ℚ) (M : ℚ) (X Y w : BitString) (r m : ℕ) (h : cellTest p₀ M (lineMidpointTestWord X Y r m) w = true) : w = rationalEuclideanVectorCode 2 (rationalDyadicGrid (rationalEuclideanVectorDecode 2 w) (r+3)) := by
  unfold cellTest at h
  rw [Bool.and_eq_true] at h
  have hh := h.2; have he : rationalCoarseGridCode 2 (rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 w)) (decodeBits (decodeSecond (decodeFirst (lineMidpointTestWord X Y r m)))+3) = w := of_decide_eq_true hh
  have hNatDecode : ∀ n : ℕ, decodeBits (natBits n) = n := (by intro n; unfold natBits; exact decodeBits_natBits n); rw [lineMidpointTestWord,decodeFirst_pairCode,decodeSecond_pairCode,hNatDecode r,rationalCoarseGridCode_vector] at he
  exact he.symm
private theorem signed_grid_id (z : PlanePoint) (s : ℕ) : rationalDyadicGrid (realDyadicGrid z s) s = realDyadicGrid z s := by
  funext i
  simp only [rationalDyadicGrid,rationalDyadicFloor,realDyadicGrid,realDyadicFloor]; rw [div_mul_cancel₀ _ (by positivity : (2:ℚ)^s ≠ 0),Int.floor_intCast]
private def cellPool (A : Set ℕ) (k : ℕ) (T : BitString → Bool) : Finset BitString := (generatedWords (uniformOraclePrefix A) [] k).filter (fun w => uK A w [] ≤ k ∧ T w = true)
private theorem mem_cellPool (A : Set ℕ) (k : ℕ) (T : BitString → Bool) (w : BitString) : w ∈ cellPool A k T ↔ uK A w [] ≤ k ∧ T w = true := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    obtain ⟨p,hp,hl⟩ := exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top A w [])
    rw [← uK_coe] at hl
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    rw [generatedWords,List.mem_toFinset,List.mem_filterMap]; exact ⟨p,mem_programsLe k p ((ENat.natCast_inj.mp hl).trans_le h.1),progToOut_eq_some.mpr hp⟩
private theorem cellPool_card (A : Set ℕ) (k : ℕ) (T : BitString → Bool) : (cellPool A k T).card < 2^(k+1) := by
  calc
    _ ≤ (generatedWords (uniformOraclePrefix A) [] k).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (programsLe k).length := card_generatedWordsLe _ _ _
    _ < (programsLe k).length + 1 := Nat.lt_succ_self _
    _ = _ := length_programsLe_add_one k
private def cellStage (T : BitString × BitString → Bool) (l : List ℕ) (a : BitString) (j : ℕ) : Option BitString := let t := l.take j
  (adviceDecode (oddPart t)).bind fun q =>
    (Encodable.decode (α:=BitString) j.unpair.1).bind fun p =>
      if p.length ≤ decodeBits a then
        (uApprox (evenPart t) (p,[])).bind fun w => if T (q,w) then some w else none
      else none
section
attribute [local irreducible] uApprox adviceDecode evenPart oddPart decodeBits
private theorem cellStage_computable (T : BitString × BitString → Bool) (hT : Computable T) : Computable (fun z : List ℕ × BitString × ℕ => cellStage T z.1 z.2.1 z.2.2) := by
  let X := List ℕ × BitString × ℕ; let Y := X × BitString; let Z := Y × BitString; have hj : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd; have ht := Primrec.list_take.comp hj (Primrec.fst : Primrec (fun z : X => z.1)); have hq := primrec_adviceDecode.comp (primrec_oddPart.comp ht)
  have hdec : Computable (fun z : Y => Encodable.decode (α:=BitString) z.1.2.2.unpair.1) := Computable.decode.comp (Primrec.fst.comp (Primrec.unpair.comp (hj.comp Primrec.fst))).to_comp; have hrun : Primrec (fun z : Z => uApprox (evenPart (z.1.1.1.take z.1.1.2.2)) (z.2,[])) := primrec_uApprox (primrec_evenPart.comp (ht.comp (Primrec.fst.comp Primrec.fst))) (Primrec.snd.pair (Primrec.const ([] : BitString))); have hplen : Primrec (fun z : Z => z.2.length) := Primrec.list_length.comp Primrec.snd
  have hbudget : Primrec (fun z : Z => decodeBits z.1.1.2.1) := primrec_decodeBits.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))); have hlen : Computable (fun z : Z => decide (z.2.length ≤ decodeBits z.1.1.2.1)) := (Primrec.nat_le.decide.comp hplen hbudget).to_comp; have hp : Computable (fun z : Z × BitString => T (z.1.1.2,z.2)) := hT.comp ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
  have hsel : Computable (fun z : Z × BitString => if T (z.1.1.2,z.2) then some z.2 else none) := (Computable.cond hp (Computable.option_some.comp Computable.snd) (Computable.const none)).of_eq (fun _ => by simp only [cond_eq_ite])
  have hbody : Computable (fun z : Z => (uApprox (evenPart (z.1.1.1.take z.1.1.2.2)) (z.2,[])).bind
      fun w => if T (z.1.2,w) then some w else none) := Computable.option_bind hrun.to_comp hsel.to₂
  have hif : Computable (fun z : Z => if z.2.length ≤ decodeBits z.1.1.2.1 then
      (uApprox (evenPart (z.1.1.1.take z.1.1.2.2)) (z.2,[])).bind fun w => if T (z.1.2,w) then some w else none else none) :=
    (Computable.cond hlen hbody (Computable.const none)).of_eq (fun _ => by simp only [cond_eq_ite,decide_eq_true_eq])
  exact Computable.option_bind hq.to_comp (Computable.option_bind hdec hif.to₂).to₂
end
section
attribute [local irreducible] cellStage uApprox cellPool uK natBits decodeBits
private theorem conditional_rank (T : BitString × BitString → Bool) (hT : Computable T) (D : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A r k q w, k ≤ D*(r+2) → w ∈ cellPool A k (fun v => T (q,v)) → (uK A w q:ℝ) ≤ Real.logb 2 ((cellPool A k (fun v => T (q,v))).card:ℝ)+C*scaleError r := by
  let G (A : Set ℕ) a j := cellStage T (charPrefix A j) a j; obtain ⟨c,hc,hrank⟩ := uniform_rank_cost (cellStage T) G (cellStage_computable T hT) (fun A a j u hj => by simp only [cellStage,G,take_charPrefix A hj,take_charPrefix A le_rfl])
  obtain ⟨c',hc'⟩ := uK_le_join_of_decoding (h := fun w => some ([], w)) (Computable.option_some.comp (Computable.pair (Computable.const []) Computable.id)); obtain ⟨E,hE,hbits⟩ := bits_scale D (by positivity)
  refine ⟨2*E+2*|Real.logb 2 (3*(D:ℝ)+4)|+c+c'+4,by positivity,?_⟩
  intro A r k q w hk hw
  let P := cellPool A k (fun v => T (q,v)); let O := oracleJoin A (finiteAdviceOracle q); have hs (j : ℕ) : G O (natBits k) j = if 2*q.length < j/2 then (Encodable.decode (α:=BitString) j.unpair.1).bind fun p =>
        if p.length ≤ k then (uApprox (charPrefix A ((j+1)/2)) (p,[])).bind fun v =>
          if T (q,v) then some v else none
        else none
      else none := by
    have hNatDecode : ∀ n : ℕ, decodeBits (natBits n) = n := (by intro n; unfold natBits; exact decodeBits_natBits n); simp only [G,cellStage,O,take_charPrefix (oracleJoin A (finiteAdviceOracle q)) le_rfl,evenPart_charPrefix_oracleJoin,
      oddPart_charPrefix_oracleJoin,adviceDecode_charPrefix,hNatDecode k]
    by_cases hq : 2*q.length < j/2
    · simp only [ite_eq_left hq,Option.bind_some]
    · simp only [ite_eq_right hq,Option.bind_none]
  have hsound (j : ℕ) (v : BitString) (hv : G O (natBits k) j = some v) : v ∈ P := by
    rw [hs] at hv
    by_cases hq : 2*q.length < j/2
    · rw [ite_eq_left hq] at hv
      obtain ⟨p,_,hp⟩ := Option.bind_eq_some_iff.mp hv
      by_cases hl : p.length ≤ k
      · rw [ite_eq_left hl] at hp
        obtain ⟨v',hv',hp'⟩ := Option.bind_eq_some_iff.mp hp
        by_cases ht : T (q,v') = true
        · rw [ite_eq_left ht] at hp'
          cases hp'
          apply (mem_cellPool A k _ _).mpr
          have h := KP_le_programLength_of_produces (uApprox_sound A ((j+1)/2) (p,[]) v hv')
          rw [← uK_coe] at h; exact ⟨(ENat.natCast_le_natCast.mp h).trans hl,ht⟩
        · simp [ht] at hp'
      · simp [hl] at hp
    · simp [hq] at hv
  obtain ⟨p,hp,hl⟩ := exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top A w []); obtain ⟨u,hu⟩ := uApprox_complete A (p,[]) w hp; have hw' := (mem_cellPool A k _ w).mp hw
  rw [← uK_coe] at hl
  have hp' := (ENat.natCast_inj.mp hl).trans_le hw'.1; let j := Nat.pair (Encodable.encode p) (2*(u+2*q.length+2)); have hj := Nat.right_le_pair (Encodable.encode p) (2*(u+2*q.length+2)); have hhit : G O (natBits k) j = some w := by
    have htime : u ≤ (j+1)/2 := by omega
    have hlong : 2*q.length < j/2 := by omega
    have hdec : j.unpair.1 = Encodable.encode p := by simp only [j,Nat.unpair_pair]
    rw [hs,ite_eq_left hlong,hdec,Encodable.encodek,Option.bind_some,ite_eq_left hp']
    simp only [hu _ htime,Option.bind_some,ite_eq_left hw'.2]
  have hr := hrank O (natBits k) w P hsound ⟨j,hhit⟩; have hb := hbits r k (by exact_mod_cast hk); have hn : 0 < P.card := Finset.card_pos.mpr ⟨w,hw⟩; have hlog := lineEnumeration_log_card_le hn (cellPool_card A k _); have hk' : (k:ℝ) ≤ D*((r:ℝ)+2) := by exact_mod_cast hk
  have hbl : ((natBits k).length:ℝ) ≤ k := by exact_mod_cast natBits_length_le_self k
  have hinner : Real.logb 2 (P.card:ℝ)+2*((natBits k).length:ℝ)+3 ≤ (3*(D:ℝ)+4)*((r:ℝ)+2) := by
    nlinarith only [hlog,hbl,hk',Nat.cast_nonneg (α:=ℝ) r]
  have hnon := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤(P.card:ℝ) by exact_mod_cast hn); have hloginner := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith [Nat.cast_nonneg (α:=ℝ) (natBits k).length]) hinner
  rw [Real.logb_mul (by positivity) (by positivity)] at hloginner
  have hjoin : (uK A w q:ℝ) ≤ (uK O w []:ℝ)+c' := by exact_mod_cast hc' A q [] q w rfl
  have hcoef := mul_le_mul_of_nonneg_left (scaleError_one r) (show 0≤2*|Real.logb 2 (3*(D:ℝ)+4)|+c+c'+2 by positivity)
  unfold scaleError at hb hcoef ⊢
  nlinarith only [hr,hb,hloginner,hjoin,hcoef,le_abs_self (Real.logb 2 (3*(D:ℝ)+4))]
end
private def farTest (r e : ℕ) (g w : BitString) : Bool := let p := rationalEuclideanVectorDecode 2 w
  let q := rationalEuclideanVectorDecode 2 g
  decide (((2:ℚ)^e*((2:ℚ)^(r+3))⁻¹)^2 ≤ (p 0-q 0)^2+(p 1-q 1)^2)
section
attribute [local irreducible] rationalEuclideanVectorDecode
private theorem farTest_computable : Computable (fun z : ℕ × ℕ × BitString × BitString => farTest z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let X := ℕ × ℕ × BitString × BitString; have hr : Computable (fun z : X => z.1+3) := Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 3); have he : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd; have hpow : Computable (fun z : X => (2:ℚ)^z.2.1) := (computable_nat_to_rat.comp (comp_pow.comp he)).of_eq (fun z => by norm_cast)
  have hR : Computable (fun z : X => (2:ℚ)^z.2.1*((2:ℚ)^(z.1+3))⁻¹) := computable₂_ratMul.comp hpow (computable_rational_dyadic_unit.comp hr); have hp : Computable (fun z : X => rationalEuclideanVectorDecode 2 z.2.2.2) := (rationalEuclideanVectorDecode_computable 2).comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hq : Computable (fun z : X => rationalEuclideanVectorDecode 2 z.2.2.1) := (rationalEuclideanVectorDecode_computable 2).comp (Computable.fst.comp (Computable.snd.comp Computable.snd)); have hd (i : Fin 2) : Computable (fun z : X => rationalEuclideanVectorDecode 2 z.2.2.2 i-rationalEuclideanVectorDecode 2 z.2.2.1 i) := computable₂_ratSub.comp (Computable.fin_app.comp hp (Computable.const i)) (Computable.fin_app.comp hq (Computable.const i)); have hs (i : Fin 2) := computable₂_ratMul.comp (hd i) (hd i); have hl := computable₂_ratMul.comp hR hR; have hright := computable₂_ratAdd.comp (hs 0) (hs 1)
  have hle : Computable₂ (fun a b : ℚ => decide (a ≤ b)) := Kolmogorov.ComputableReals.primrec_ratLe.decide.to_comp
  exact (hle.comp hl hright).of_eq (fun z => by simp only [farTest,pow_two])
end
private theorem farTest_dist (r e : ℕ) (g w : BitString) : farTest r e g w = true ↔ (2:ℝ)^e*dyadicRadius (r+3) ≤
      dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 w)) (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 g)) := by
  rw [← sq_le_sq₀ (mul_nonneg (by positivity : 0≤(2:ℝ)^e) (dyadicRadius_pos _).le) dist_nonneg,
    EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,rationalEuclideanPoint_apply,sq_abs,farTest,decide_eq_true_eq,dyadicRadius,inv_pow]
  let L : ℚ := ((2:ℚ)^e*((2:ℚ)^(r+3))⁻¹)^2; let R : ℚ := (rationalEuclideanVectorDecode 2 w 0-rationalEuclideanVectorDecode 2 g 0)^2+(rationalEuclideanVectorDecode 2 w 1-rationalEuclideanVectorDecode 2 g 1)^2; have hc : L ≤ R ↔ (L:ℝ) ≤ (R:ℝ) := Rat.cast_le.symm
  simpa only [L,R,Rat.cast_pow,Rat.cast_mul,Rat.cast_inv,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat] using hc
private theorem near_cells_card (P : Finset BitString) (r e : ℕ) (g : BitString) (hg : ∀ w ∈ P, w = rationalEuclideanVectorCode 2 (rationalDyadicGrid (rationalEuclideanVectorDecode 2 w) (r+3))) : (P.filter fun w => ¬ farTest r e g w = true).card ≤ (2*2^e+5)^2 := by
  classical
  let Q := P.filter fun w => ¬ farTest r e g w = true; let J (w : BitString) (i : Fin 2) := ⌊(rationalEuclideanVectorDecode 2 w i:ℝ) * (2:ℝ)^(r+3)⌋; let K : ℕ := 2^e+2; let I (i : Fin 2) := Finset.Icc (J g i-(K:ℤ)) (J g i+(K:ℤ)); have hfloor (w : BitString) (i : Fin 2) : J w i = ⌊rationalEuclideanVectorDecode 2 w i * (2:ℚ)^(r+3)⌋ := by dsimp only [J]; norm_cast
  have hj (w) (hw : w ∈ P) (i : Fin 2) : rationalEuclideanVectorDecode 2 w i = (J w i:ℚ)/(2:ℚ)^(r+3) := by
    have h := congrArg (fun t => rationalEuclideanVectorDecode 2 t i) (hg w hw)
    rw [hfloor]
    simpa [rationalEuclideanVectorDecode_code,rationalDyadicGrid,rationalDyadicFloor,div_eq_mul_inv] using h
  have hmem (w) (hw : w ∈ Q) (i : Fin 2) : J w i ∈ I i := by
    have hf := (Finset.mem_filter.mp hw).2; have hdist := lt_of_not_ge (fun h => hf ((farTest_dist r e g w).mpr h)); have hcoord := (euclidean_coordinate_dist_le _ _ i).trans hdist.le; have hnear : dist (rationalEuclideanVectorDecode 2 g i:ℝ) (rationalEuclideanVectorDecode 2 w i:ℝ) ≤ (2:ℝ)^e*dyadicRadius (r+3) := by
      rw [dist_comm]; simpa only [rationalEuclideanPoint_apply] using hcoord
    obtain ⟨d,hd₁,hd₂,hEq⟩ := lineMetricNearbyFloor_offset (rationalEuclideanVectorDecode 2 w i:ℝ) (rationalEuclideanVectorDecode 2 g i) ((2:ℝ)^e) (r+3) K (by dsimp only [K]; push_cast; exact le_rfl) hnear
    change J w i = J g i + d at hEq
    apply Finset.mem_Icc.mpr
    change J g i-(K:ℤ) ≤ J w i ∧ J w i ≤ J g i+(K:ℤ)
    omega
  have hinj : Set.InjOn (fun w => (J w 0,J w 1)) (Q:Set BitString) := by
    intro w hw v hv h
    have h0 : J w 0 = J v 0 := congrArg Prod.fst h; have h1 : J w 1 = J v 1 := congrArg Prod.snd h; have he : rationalEuclideanVectorDecode 2 w = rationalEuclideanVectorDecode 2 v := by
      funext i
      rw [hj w (Finset.mem_filter.mp hw).1,hj v (Finset.mem_filter.mp hv).1]
      fin_cases i
      · change (J w 0:ℚ)/2^(r+3) = (J v 0:ℚ)/2^(r+3); rw [h0]
      · change (J w 1:ℚ)/2^(r+3) = (J v 1:ℚ)/2^(r+3); rw [h1]
    exact (hg w (Finset.mem_filter.mp hw).1).trans ((congrArg (fun t => rationalEuclideanVectorCode 2 (rationalDyadicGrid t (r+3))) he).trans (hg v (Finset.mem_filter.mp hv).1).symm)
  have hc := Finset.card_le_card_of_injOn (fun w => (J w 0,J w 1)) (show Set.MapsTo (fun w => (J w 0,J w 1)) (Q:Set BitString) ((I 0 ×ˢ I 1):Finset (ℤ×ℤ)) from
      fun w hw => Finset.mem_product.mpr ⟨hmem w hw 0,hmem w hw 1⟩) hinj
  have hI (i : Fin 2) : (I i).card = 2*2^e+5 := by simp only [I,Int.card_Icc,K]; omega
  simpa only [Finset.card_product,hI,pow_two,Q] using hc
section
attribute [local irreducible] pairCode natBits localizedLineMidpointCode
private theorem midpoint_word_computable {α : Type} [Primcodable α]
    {X Y : α → BitString} {r m : α → ℕ} (hX : Computable X) (hY : Computable Y) (hr : Computable r) (hm : Computable m) :
    Computable (fun z => lineMidpointTestWord (X z) (localizedLineMidpointCode (Y z) (m z)) (r z) (m z)) := by
  have hNatComp : Computable (fun n : ℕ => natBits n) := (by unfold natBits; exact natBits_computable); have hmid : Computable (fun z => localizedLineMidpointCode (Y z) (m z)) := localizedLineMidpointCode_computable.comp (hY.pair hm); have hleft : Computable (fun z => pairCode (X z) (natBits (r z))) := pairCode_computable.comp (hX.pair (hNatComp.comp hr)); have hright : Computable (fun z => pairCode (localizedLineMidpointCode (Y z) (m z)) (natBits (m z))) := pairCode_computable.comp (hmid.pair (hNatComp.comp hm))
  unfold lineMidpointTestWord
  exact pairCode_computable.comp (hleft.pair hright)
end
private def queryGrid (B s i : ℕ) : BitString := decodeFirst ((lineEnumerationQueries B s).getD i [])
private def farQueryFields (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ := (n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2.unpair.1,n.unpair.2.unpair.2.unpair.2.unpair.1,n.unpair.2.unpair.2.unpair.2.unpair.2)
private def farQueryWord (B : ℕ) (z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : BitString := let r := z.1; let i := z.2.1; let m := z.2.2.1; let j := z.2.2.2.1; let h := z.2.2.2.2.1; let e := z.2.2.2.2.2
  pairCode (lineMidpointTestWord (queryGrid B r i) (localizedLineMidpointCode (queryGrid B (m+3) j) m) r m) (pairCode (queryGrid B (r+3) h) (natBits e))
private def farQuery (B r n : ℕ) : BitString := farQueryWord B (r,farQueryFields n)
section
attribute [local irreducible] decodeFirst lineEnumerationQueries localizedLineMidpointCode natBits pairCode Nat.unpair
private theorem queryGrid_computable (B : ℕ) : Computable (fun z : ℕ × ℕ => queryGrid B z.1 z.2) := by
  have hl : Computable (fun z : ℕ × ℕ => lineEnumerationQueries B z.1) := (lineEnumerationQueries_computable B).comp Computable.fst; have hg : Computable (fun z : ℕ × ℕ => (lineEnumerationQueries B z.1)[z.2]?) := (Computable.list_getElem? : Computable₂ (fun (l : List BitString) (i : ℕ) => l[i]?)).comp hl Computable.snd
  unfold queryGrid
  simpa only [List.getD_eq_getElem?_getD] using decodeFirst_computable.comp (Computable.option_getD hg (Computable.const ([] : BitString)))
private theorem farQueryFields_computable : Computable farQueryFields := by
  have h₀ : Computable (fun n : ℕ => n.unpair) := Primrec.unpair.to_comp; have h₁ : Computable (fun n : ℕ => n.unpair.2.unpair) := Primrec.unpair.to_comp.comp (Computable.snd.comp h₀); have h₂ : Computable (fun n : ℕ => n.unpair.2.unpair.2.unpair) := Primrec.unpair.to_comp.comp (Computable.snd.comp h₁); have h₃ : Computable (fun n : ℕ => n.unpair.2.unpair.2.unpair.2.unpair) := Primrec.unpair.to_comp.comp (Computable.snd.comp h₂)
  unfold farQueryFields
  exact (Computable.fst.comp h₀).pair ((Computable.fst.comp h₁).pair ((Computable.fst.comp h₂).pair h₃))
attribute [local irreducible] queryGrid farQueryFields
private theorem farQueryWord_computable (B : ℕ) : Computable (farQueryWord B) := by
  let X := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ; have hr : Computable (fun z : X => z.1) := Computable.fst; have hi : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd; have hm : Computable (fun z : X => z.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd); have hj : Computable (fun z : X => z.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hh : Computable (fun z : X => z.2.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))); have he : Computable (fun z : X => z.2.2.2.2.2) := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))); have hx := (queryGrid_computable B).comp (hr.pair hi)
  have hNatComp : Computable (fun n : ℕ => natBits n) := (by unfold natBits; exact natBits_computable); have hy := (queryGrid_computable B).comp ((Primrec.nat_add.to_comp.comp hm (Computable.const 3)).pair hj); have hg := (queryGrid_computable B).comp ((Primrec.nat_add.to_comp.comp hr (Computable.const 3)).pair hh); have hq := midpoint_word_computable hx hy hr hm; have ht : Computable (fun z : X => pairCode (queryGrid B (z.1+3) z.2.2.2.2.1) (natBits z.2.2.2.2.2)) := pairCode_computable.comp (hg.pair (hNatComp.comp he))
  unfold farQueryWord
  exact pairCode_computable.comp (hq.pair ht)
attribute [local irreducible] farQueryWord
private theorem farQuery_computable (B : ℕ) : Computable (fun z : ℕ × ℕ => farQuery B z.1 z.2) := by
  unfold farQuery
  exact (farQueryWord_computable B).comp (Computable.fst.pair (farQueryFields_computable.comp Computable.snd))
end
private theorem queryGrid_at (B s i : ℕ) (hi : i < (lineEnumerationQueries B s).length) (a b x : ℝ)
    (h : (lineEnumerationQueries B s)[i] = linePointPrecisionWord a b x s) :
    queryGrid B s i = linePointGridCode a b x s := by
  unfold queryGrid
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,h,linePointPrecisionWord_eq,decodeFirst_pairCode,linePointGridCode]
private def queryList (D r : ℕ) : List BitString := (List.range (2^(D*(r+2)))).map natBits
private theorem queryList_computable (D : ℕ) : Computable (queryList D) := by
  exact Computable.list_map (Primrec.list_range.to_comp.comp (comp_pow.comp (Primrec.nat_mul.to_comp.comp (Computable.const D) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))))) (natBits_computable.comp Computable.snd).to₂
private def farPredicate (B : ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ) (z : ℕ × BitString × BitString) : Bool := let q := farQuery B z.1 (decodeBits z.2.1)
  cellTest p₀ M (decodeFirst q) z.2.2 &&
    farTest z.1 (decodeBits (decodeSecond (decodeSecond q))) (decodeFirst (decodeSecond q)) z.2.2
section
attribute [local irreducible] farQuery cellTest farTest decodeBits decodeFirst decodeSecond
private theorem farPredicate_computable (B : ℕ) (p₀ : Fin 2 → ℚ) (M : ℚ) : Computable (farPredicate B p₀ M) := by
  let X := ℕ × BitString × BitString; have hq : Computable (fun z : X => farQuery B z.1 (decodeBits z.2.1)) := (farQuery_computable B).comp (Computable.fst.pair (decodeBits_computable.comp (Computable.fst.comp Computable.snd))); have hw : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd; have h₁ := (cellTest_computable p₀ M).comp ((decodeFirst_computable.comp hq).pair hw)
  have h₂ := farTest_computable.comp (Computable.fst.pair ((decodeBits_computable.comp (decodeSecond_computable.comp (decodeSecond_computable.comp hq))).pair ((decodeFirst_computable.comp (decodeSecond_computable.comp hq)).pair hw)))
  unfold farPredicate
  exact Primrec.and.to_comp.comp h₁ h₂
end
private theorem pair_lt_power {n i j : ℕ} (hi : i < 2^n) (hj : j < 2^n) : Nat.pair i j < 2^(2*n) := by
  have h := Nat.pair_lt_max_add_one_sq i j; have hm : max i j+1 ≤ 2^n := by omega
  exact h.trans_le (by rw [mul_comm 2 n,pow_mul]; exact Nat.pow_le_pow_left hm _)
private theorem far_query_exists (B D : ℕ) (a b x : ℝ) (ha : |a| < B) (hb : |b| < B) (hx : |x| < B) (hy : |a*x+b| < B) (hD : (2*B+1)^2+10 ≤ D) (r m e : ℕ) (hm : m≤r) (he : e≤D*(r+2)) : ∃ q ∈ queryList (16*D) r, farQuery B r (decodeBits q) = pairCode (lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m) (pairCode (rationalEuclideanVectorCode 2 (realDyadicGrid (lineParameters a b) (r+3))) (natBits e)) := by
  have hp : linePoint 0 b a = lineParameters a b := by
    ext i; fin_cases i
    · change linePoint 0 b a 0 = lineParameters a b 0; rw [linePoint_zero,lineParameters_zero]
    · change linePoint 0 b a 1 = lineParameters a b 1; simp only [linePoint_one,lineParameters_one,zero_mul,zero_add]
  have hobs := linePointPrecisionWord_mem_queries B a b x hx hy r; have hpar (s : ℕ) := linePointPrecisionWord_mem_queries B 0 b a ha (by simpa using hb) s; obtain ⟨i,hi,hix⟩ := List.mem_iff_getElem.mp hobs; obtain ⟨j,hj,hjx⟩ := List.mem_iff_getElem.mp (hpar (m+3)); obtain ⟨h,hh,hhx⟩ := List.mem_iff_getElem.mp (hpar (r+3)); let L := D*(r+2); have hsize (s : ℕ) (hs : s≤r+3) : (lineEnumerationQueries B s).length ≤ 2^L := by
    rw [lineEnumerationQueries_length]
    apply (lineEnumerationHittingRounds_bound B s).le.trans
    apply Nat.pow_le_pow_right (by decide)
    dsimp [L,lineEnumerationHittingRounds]
    nlinarith [Nat.mul_le_mul_right (r+2) hD]
  have hi' := hi.trans_le (hsize r (by omega)); have hj' := hj.trans_le (hsize (m+3) (by omega)); have hh' := hh.trans_le (hsize (r+3) le_rfl); have hmL : m≤L := by
    have hD1 : 1≤D := by omega
    exact hm.trans ((Nat.le_add_right r 2).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (r+2) hD1))
  have hm' : m < 2^L := hmL.trans_lt (Nat.lt_two_pow_self : L < 2^L); have he' : e < 2^L := he.trans_lt (Nat.lt_two_pow_self : L < 2^L); let n := Nat.pair i (Nat.pair m (Nat.pair j (Nat.pair h e))); have hn : n < 2^(16*D*(r+2)) := by
    have h₁ := pair_lt_power hh' he'; have h₂ := pair_lt_power (hj'.trans_le (Nat.pow_le_pow_right (by decide) (show L≤2*L by omega))) h₁; have h₃ := pair_lt_power (hm'.trans_le (Nat.pow_le_pow_right (by decide) (show L≤2*(2*L) by omega))) h₂; have h₄ := pair_lt_power (hi'.trans_le (Nat.pow_le_pow_right (by decide) (show L≤2*(2*(2*L)) by omega))) h₃
    rw [show 16*D*(r+2)=2*(2*(2*(2*L))) by dsimp only [L]; ring]
    exact h₄
  refine ⟨natBits n,List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩,?_⟩
  have hNatDecode : ∀ n : ℕ, decodeBits (natBits n) = n := (by intro n; unfold natBits; exact decodeBits_natBits n); rw [hNatDecode n]
  dsimp only [farQuery,farQueryWord,farQueryFields,n]
  simp only [Nat.unpair_pair]
  rw [queryGrid_at B r i hi a b x hix,queryGrid_at B (m+3) j hj 0 b a hjx,queryGrid_at B (r+3) h hh 0 b a hhx]
  simp only [linePointGridCode,lineParameterMidpointCode,hp]
private def tripleCode (w : BitString) : BitString := rationalEuclideanVectorCode 3 (Fin.append (fun _ : Fin 1 => rationalEuclideanVectorDecode 2 (decodeFirst w) 0) (rationalEuclideanVectorDecode 2 (decodeSecond w)))
section
attribute [local irreducible] decodeFirst decodeSecond rationalEuclideanVectorDecode rationalEuclideanVectorCode
private theorem tripleCode_computable : Computable tripleCode := by
  let Q : BitString → Fin 3 → ℚ := fun w => Fin.append (fun _ : Fin 1 => rationalEuclideanVectorDecode 2 (decodeFirst w) 0) (rationalEuclideanVectorDecode 2 (decodeSecond w)); have hX : Computable (fun w : BitString => rationalEuclideanVectorDecode 2 (decodeFirst w)) := (rationalEuclideanVectorDecode_computable 2).comp decodeFirst_computable
  have hY : Computable (fun w : BitString => rationalEuclideanVectorDecode 2 (decodeSecond w)) := (rationalEuclideanVectorDecode_computable 2).comp decodeSecond_computable; have hQ : Computable Q := by
    apply computable_rational_coordinates
    intro i
    fin_cases i
    · change Computable (fun w : BitString => rationalEuclideanVectorDecode 2 (decodeFirst w) 0)
      exact Computable.fin_app.comp hX (Computable.const 0)
    · change Computable (fun w : BitString => rationalEuclideanVectorDecode 2 (decodeSecond w) 0)
      exact Computable.fin_app.comp hY (Computable.const 0)
    · change Computable (fun w : BitString => rationalEuclideanVectorDecode 2 (decodeSecond w) 1)
      exact Computable.fin_app.comp hY (Computable.const 1)
  exact (rationalEuclideanVectorCode_computable 3).comp hQ
end
private theorem triple_cost (M : ℝ) (hM : 0≤M) : ∃ C : ℝ, 0≤C ∧ ∀ A a b x r (X Y : BitString),
      |(rationalEuclideanVectorDecode 2 X 0:ℝ)-x| ≤ dyadicRadius r →
      dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 Y)) (lineParameters a b) ≤ M*dyadicRadius r →
      (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r:ℝ) ≤
        (uK A (pairCode X Y) []:ℝ)+C*scaleError r := by
  obtain ⟨c,hc⟩ := transform_cost tripleCode tripleCode_computable; obtain ⟨C,hC,hgrid⟩ := grid_cost 3 (dyadicGridShift 3) (M+1)
  refine ⟨C+c,by positivity,?_⟩
  intro A a b x r X Y hx hy
  let q := Fin.append (fun _ : Fin 1 => rationalEuclideanVectorDecode 2 X 0) (rationalEuclideanVectorDecode 2 Y); let z := lineTriplePoint a b x; have hsq : dist (rationalEuclideanPoint q) z ^ 2 = |(rationalEuclideanVectorDecode 2 X 0:ℝ)-x|^2+
      dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 Y)) (lineParameters a b)^2 := by
    dsimp only [q,z,lineTriplePoint]
    rw [← euclideanAppend_rationalEuclideanPoint,euclideanAppend_dist_sq]
    have he : rationalEuclideanPoint (fun _ : Fin 1 => rationalEuclideanVectorDecode 2 X 0) = euclideanOne (rationalEuclideanVectorDecode 2 X 0:ℝ) := by
      ext i; fin_cases i; rfl
    rw [he,euclideanOne_dist,Real.dist_eq]
  have hdist : dist (rationalEuclideanPoint q) z ≤ (M+1)*dyadicRadius r := by
    have hr := (dyadicRadius_pos r).le
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) hr)).mp
    rw [hsq]
    have h₁ := (sq_le_sq₀ (abs_nonneg _) hr).mpr hx; have h₂ := (sq_le_sq₀ dist_nonneg (mul_nonneg hM hr)).mpr hy
    nlinarith only [h₁,h₂,mul_nonneg hM (sq_nonneg (dyadicRadius r))]
  have hg := hgrid A z q r hdist; have hp := uniformPrecision_le_rationalCode 3 A z (realDyadicGrid z (r+dyadicGridShift 3)) r (Metric.mem_ball.mp (realDyadicGrid_mem_ball z r)); have ht : (uK A (rationalEuclideanVectorCode 3 q) []:ℝ) ≤ (uK A (pairCode X Y) []:ℝ)+c := by
    exact_mod_cast (show uK A (rationalEuclideanVectorCode 3 q) [] ≤ _ from by
      simpa [tripleCode,q,decodeFirst_pairCode,decodeSecond_pairCode] using hc A (pairCode X Y))
  have hp' : (uPrecisionComplexityNat 3 A z r:ℝ) ≤ (uK A (rationalEuclideanVectorCode 3 (realDyadicGrid z (r+dyadicGridShift 3))) []:ℝ) := by exact_mod_cast hp
  nlinarith only [hp',hg,ht,mul_le_mul_of_nonneg_left (scaleError_one r) (Nat.cast_nonneg (α:=ℝ) c)]
private def queryAdvice (w : BitString) : ℕ × ℕ × ℕ × ℕ := (decodeBits (decodeFirst w),decodeBits (decodeFirst (decodeSecond w)),decodeBits (decodeFirst (decodeSecond (decodeSecond w))),decodeBits (decodeSecond (decodeSecond (decodeSecond w))))
private def queryFromFields (z : BitString × BitString × ℕ × ℕ × ℕ × ℕ) : BitString := let r := z.2.2.1; let m := z.2.2.2.1; let i := z.2.2.2.2.1; let j := z.2.2.2.2.2
  lineMidpointTestWord (rationalConditionalNearbyCode 2 z.1 r i) (localizedLineMidpointCode (rationalConditionalNearbyCode 2 z.2.1 (m+3) j) m) r m
private def queryFromPair (z : BitString × BitString) : BitString := queryFromFields (decodeFirst z.1,decodeSecond z.1,queryAdvice z.2)
section
attribute [local irreducible] decodeFirst decodeSecond decodeBits rationalConditionalNearbyCode localizedLineMidpointCode
private theorem queryAdvice_computable : Computable queryAdvice := by
  have ht := decodeSecond_computable; have hs : Computable (fun w : BitString => decodeSecond (decodeSecond w)) := decodeSecond_computable.comp ht; have hr := decodeBits_computable.comp decodeFirst_computable; have hm := hr.comp ht; have hi := hr.comp hs; have hj := decodeBits_computable.comp (decodeSecond_computable.comp hs)
  unfold queryAdvice
  exact hr.pair (hm.pair (hi.pair hj))
private theorem queryFromFields_computable : Computable queryFromFields := by
  let X := BitString × BitString × ℕ × ℕ × ℕ × ℕ; have hfst : Computable (fun z : X => z.1) := Computable.fst; have hsnd : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd; have hr : Computable (fun z : X => z.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd); have hm : Computable (fun z : X => z.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hi : Computable (fun z : X => z.2.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))); have hj : Computable (fun z : X => z.2.2.2.2.2) := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))); have hX := (rationalConditionalNearbyCode_computable 2).comp ((hfst.pair hr).pair hi)
  have hm3 := Primrec.nat_add.to_comp.comp hm (Computable.const 3); have hY := (rationalConditionalNearbyCode_computable 2).comp ((hsnd.pair hm3).pair hj)
  unfold queryFromFields
  exact midpoint_word_computable hX hY hr hm
attribute [local irreducible] queryFromFields queryAdvice
private theorem queryFromPair_computable : Computable queryFromPair := by
  unfold queryFromPair
  exact queryFromFields_computable.comp ((decodeFirst_computable.comp Computable.fst).pair ((decodeSecond_computable.comp Computable.fst).pair (queryAdvice_computable.comp Computable.snd)))
end
section
attribute [local irreducible] lineMetricNearbyAdviceBound rationalConditionalNearbyCode uK natBits decodeBits decodeFirst decodeSecond
private theorem query_cost : ∃ C : ℝ, 0≤C ∧ ∀ A a b x r m (u v : Fin 2 → ℚ), m≤r → dist (rationalEuclideanPoint u) (linePoint a b x) < dyadicRadius r → dist (rationalEuclideanPoint v) (lineParameters a b) < dyadicRadius m → (uK A (lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m) []:ℝ) ≤
      (uK A (pairCode (rationalEuclideanVectorCode 2 u) (rationalEuclideanVectorCode 2 v)) []:ℝ)+C*scaleError r := by
  let B := max (lineMetricNearbyAdviceBound 2 3) (lineMetricNearbyAdviceBound 2 10)+1; obtain ⟨D,hD,hbits⟩ := bits_scale B (by positivity); obtain ⟨C,hC,hcost⟩ := literal_cost queryFromPair queryFromPair_computable (7*D+3) (by positivity)
  refine ⟨C,hC,?_⟩
  intro A a b x r m u v hmr hu hv
  obtain ⟨i,hi,hX⟩ := lineMetricNearbyGrid_code 2 (linePoint a b x) u 1 r 3 (by norm_num) (by simpa using hu.le); obtain ⟨j,hj,hY⟩ := lineMetricNearbyGrid_code 2 (lineParameters a b) v 8 (m+3) 10 (by norm_num) (by have h := radius_scale m 3; norm_num at h; linarith [hv.le]); let w := pairCode (natBits r) (pairCode (natBits m) (pairCode (natBits i) (natBits j))); have hB : 1≤B := by dsimp only [B]; omega
  have hr := hbits r r (bounded_header B r r hB (le_max_right _ _)); have hm := hbits r m (bounded_header B r m hB (hmr.trans (le_max_right _ _))); have hI := hbits r i (bounded_header B r i hB ((show i≤B by dsimp only [B]; omega).trans (le_max_left _ _))); have hJ := hbits r j (bounded_header B r j hB ((show j≤B by dsimp only [B]; omega).trans (le_max_left _ _))); have hlen : (w.length:ℝ)≤(7*D+3)*scaleError r := by
    simp only [w,length_pairCode]; push_cast; nlinarith only [hr,hm,hI,hJ,scaleError_one r]
  have hout := hcost A r (pairCode (rationalEuclideanVectorCode 2 u) (rationalEuclideanVectorCode 2 v)) w hlen; have heq : queryFromPair (pairCode (rationalEuclideanVectorCode 2 u) (rationalEuclideanVectorCode 2 v),w) = lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m := by
    have hNatDecode : ∀ n : ℕ, decodeBits (natBits n) = n := (by intro n; unfold natBits; exact decodeBits_natBits n); simp only [queryFromPair,queryFromFields,queryAdvice,w,decodeFirst_pairCode,decodeSecond_pairCode,hNatDecode r,hNatDecode m,hNatDecode i,hNatDecode j,hX,hY,linePointGridCode,lineParameterMidpointCode]
  rwa [heq] at hout
end
section
attribute [local irreducible] cellPool farTest farQuery farPredicate cellTest uK natBits decodeBits rationalEuclideanVectorCode
private theorem far_pool_selection (B D E : ℕ) (a b x : ℝ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (ha : |a| < B) (hb : |b| < B) (hx : |x| < B) (hy : |a*x+b| < B) (hD : (2*B+1)^2+10 ≤ D) :
    ∃ C : ℝ, 0≤C ∧ ∀ (A : Set ℕ) (r m k : ℕ), m≤r → k≤D*(r+2) → let w := rationalEuclideanVectorCode 2 (realDyadicGrid (lineParameters a b) (r+3))
      let q := lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m; let P := cellPool A k (cellTest p₀ M q); let N := P.card
      0<N → 2*((E:ℝ)+5)+10 < Real.logb 2 (N:ℝ) →
      ∃ y ∈ P, ∃ e : ℕ, E≤e ∧ Real.logb 2 (N:ℝ) ≤ 2*(e:ℝ)+10 ∧ farTest r e w y = true ∧ (uK A y []:ℝ)+Real.logb 2 (N:ℝ) ≤ (k:ℝ)+C*scaleError r := by
  classical
  obtain ⟨C,hC,hhit⟩ := oracle_frequent_query_short_hit (queryList (16*D)) (queryList_computable _) (farPredicate B p₀ M) (farPredicate_computable B p₀ M) (16*D) (fun r => by simp [queryList])
  refine ⟨C+1,by positivity,?_⟩
  intro A r m k hm hk w q P N hN hsmall
  let l := Nat.log 2 N; let e := l/2-4; have hlog := lineEnumeration_log_card_le hN (Nat.lt_pow_succ_log_self (by decide : 1<2) N); have hbig : 2*(E+4)≤l := by
    by_contra hh
    have h : (l:ℝ)<2*((E:ℝ)+4) := by exact_mod_cast (show l<2*(E+4) by omega)
    linarith only [hsmall,hlog,h]
  have heE : E≤e := by dsimp only [e]; omega
  have hpow := Nat.pow_log_le_self 2 hN.ne'; have hlk : l≤k := by
    by_contra hh
    have hh' := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤l by omega)
    exact (not_lt_of_ge (hh'.trans hpow)) (cellPool_card A k _)
  let Q := P.filter fun v => farTest r e w v = true; have hnear := near_cells_card P r e w (fun v hv => cellTest_grid p₀ M _ _ v r m ((mem_cellPool A k _ v).mp hv).2); have hcut : (2*2^e+5)^2 ≤ 2^(l-1) := by
    have he' : 1≤2^e := Nat.succ_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) _)
    calc
      _ ≤ (8*2^e)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 2^(2*e+6) := by rw [show 2*e+6=e*2+6 by omega,pow_add,pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [e]; omega)
  have hhalf : N≤2*Q.card := by
    have hs := Finset.card_filter_add_card_filter_not (s:=P) (p:=fun v => farTest r e w v = true); have hl : 2*2^(l-1)≤N := by
      rw [← pow_succ',Nat.sub_add_cancel (show 1≤l by omega)]; exact hpow
    have hs' : Q.card + (P.filter fun v => ¬farTest r e w v = true).card = N := hs
    omega
  have hQ : 0<Q.card := by omega
  obtain ⟨q',hq',hdecode⟩ := far_query_exists B D a b x ha hb hx hy hD r m e hm ((show e≤l by dsimp only [e]; omega).trans (hlk.trans hk)); have hkb : k≤16*D*(r+2) := hk.trans (by rw [Nat.mul_assoc]; omega); have hQmem (y : BitString) : y∈Q ↔ uK A y []≤k ∧ farPredicate B p₀ M (r,q',y)=true := by
    unfold farPredicate
    change _ ↔ uK A y []≤k ∧ (cellTest p₀ M (decodeFirst (farQuery B r (decodeBits q'))) y && farTest r (decodeBits (decodeSecond (decodeSecond (farQuery B r (decodeBits q'))))) (decodeFirst (decodeSecond (farQuery B r (decodeBits q')))) y) = true
    rw [hdecode]
    have hNatDecode : ∀ n : ℕ, decodeBits (natBits n) = n := (by intro n; unfold natBits; exact decodeBits_natBits n); simp only [decodeFirst_pairCode,decodeSecond_pairCode,hNatDecode e,Q,P,Finset.mem_filter,mem_cellPool,Bool.and_eq_true]
    tauto
  obtain ⟨y,hy,hycost⟩ := hhit A r k q' hkb hq' Q hQmem hQ; have hyP := (Finset.mem_filter.mp hy).1; have hfar := (Finset.mem_filter.mp hy).2
  have hhalfLog : Real.logb 2 (N:ℝ)≤Real.logb 2 (Q.card:ℝ)+1 := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by exact_mod_cast hN) (show (N:ℝ)≤2*(Q.card:ℝ) by exact_mod_cast hhalf)
    rw [Real.logb_mul (by norm_num) (by exact_mod_cast hQ.ne'),Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hh
    linarith only [hh]
  have hel : (l:ℝ)≤2*(e:ℝ)+9 := by exact_mod_cast (show l≤2*e+9 by dsimp only [e]; omega)
  change (uK A y []:ℝ)+Real.logb 2 (Q.card:ℝ) ≤ (k:ℝ)+C*scaleError r at hycost
  refine ⟨y,hyP,e,heE,by linarith only [hlog,hel],hfar,?_⟩
  rw [add_mul,one_mul]
  linarith only [hycost,hhalfLog,scaleError_one r]
end
private theorem far_incident_distance (r e E N : ℕ) (J : ℝ) (p p' y g : PlanePoint) (hJ : 0≤J)
    (hwball : dist g p < dyadicRadius r) (hI : dist y p' ≤ J*dyadicRadius r)
    (hpowE : (16:ℝ)*(J+2)≤(2:ℝ)^e) (hfar : (2:ℝ)^e*dyadicRadius (r+3)≤dist y g)
    (hlogN : Real.logb 2 (N:ℝ)≤2*(e:ℝ)+10) :
    dyadicRadius r≤dist p' p ∧ Real.logb 2 (N:ℝ)/2-(2*((E:ℝ)+5)+10)≤(r:ℝ)+Real.logb 2 (dist p' p) := by
  have hr := dyadicRadius_pos r; have hr3 := dyadicRadius_pos (r+3)
  have hrad : 8*dyadicRadius (r+3)=dyadicRadius r := by simpa only [show (2:ℝ)^3=8 by norm_num] using radius_scale r 3
  have hlarge := mul_le_mul_of_nonneg_right hpowE hr3.le; have hscale : (J+2)*dyadicRadius r ≤ (2:ℝ)^e*dyadicRadius (r+3)/2 := by
    calc
      _ = (16*(J+2)*dyadicRadius (r+3))/2 := by rw [← hrad]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hlarge (by norm_num)
  have h₁ := dist_triangle y p' g; have h₂ := dist_triangle p' p g
  rw [dist_comm p g] at h₂
  have hdist : (2:ℝ)^e*dyadicRadius (r+3)/2 ≤ dist p' p := by
    nlinarith only [hfar,h₁,h₂,hI,hwball,hscale,hr]
  have hsep : dyadicRadius r≤dist p' p := by
    nlinarith only [hdist,hscale,mul_nonneg hJ hr.le,hr]
  have hp : (2:ℝ)^e ≠ 0 := pow_ne_zero _ (by norm_num); have hlogdist := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (div_pos (mul_pos (by positivity) hr3) (by norm_num)) hdist
  have hradlog : Real.logb 2 (dyadicRadius (r+3)) = -((r:ℝ)+3) := by simp [dyadicRadius,Real.logb_pow,Real.logb_inv]
  rw [Real.logb_div (mul_ne_zero hp hr3.ne') (by norm_num),Real.logb_mul hp hr3.ne',Real.logb_pow,hradlog,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hlogdist
  exact ⟨hsep,by linarith only [hlogN,hlogdist,Nat.cast_nonneg (α:=ℝ) E]⟩
private theorem grid_ball_two (p : PlanePoint) (r : ℕ) : dist (rationalEuclideanPoint (realDyadicGrid p (r+3))) p < dyadicRadius r := by
  have h := Metric.mem_ball.mp (realDyadicGrid_mem_ball p r)
  rw [show dyadicGridShift 2 = 3 by decide] at h
  exact h
section
attribute [local irreducible] uK uPrecisionComplexityNat uConditionalPrecisionComplexityNat
private theorem pair_approximants : ∃ c : ℕ, ∀ (A : Set ℕ) (p z : PlanePoint) (r m : ℕ), ∃ u v : Fin 2 → ℚ,
      dist (rationalEuclideanPoint u) z < dyadicRadius r ∧ dist (rationalEuclideanPoint v) p < dyadicRadius m ∧
      (uK A (pairCode (rationalEuclideanVectorCode 2 u) (rationalEuclideanVectorCode 2 v)) []:ℝ) ≤
        (uPrecisionComplexityNat 2 A z r:ℝ)+(uConditionalPrecisionComplexityNat 2 2 A p z m r:ℝ)+c := by
  obtain ⟨c,hPair⟩ := uniform_pair_cost
  refine ⟨c,?_⟩
  intro A p z r m
  obtain ⟨i,hi,hki⟩ := uniformPrecision_attained 2 A z r; obtain ⟨j,hj,hkj⟩ := conditional_center A p z m r i hi
  let u := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
  let v := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) j).getD 0
  refine ⟨u,v,by simpa only [u,euclideanPresentation_center_rationalVector] using hi,by simpa only [v,euclideanPresentation_center_rationalVector] using hj,?_⟩
  have h := hPair A (natBits (euclideanCanonicalIndex 2 i)) (natBits (euclideanCanonicalIndex 2 j))
  rw [← hki] at h
  change (uK A (pairCode (natBits (euclideanCanonicalIndex 2 i)) (natBits (euclideanCanonicalIndex 2 j))) []:ℝ) ≤ _
  exact_mod_cast h.trans (Nat.add_le_add_right (Nat.add_le_add_left hkj _) c)
private theorem parameter_grid_budget (p : PlanePoint) : ∃ C : ℝ, 0≤C ∧ ∃ D : ℕ, ∀ (A : Set ℕ) (r : ℕ),
      let w := rationalEuclideanVectorCode 2 (realDyadicGrid p (r+3))
      (uK A w []:ℝ) ≤ (uPrecisionComplexityNat 2 A p r:ℝ)+C*scaleError r ∧ uK A w [] ≤ D*(r+2) := by
  obtain ⟨C,hC,hgrid⟩ := grid_cost 2 3 1
  obtain ⟨C₀,hC₀,hbudget⟩ := lineEnumeration_ambient_budget (n:=2) (by decide) p
  obtain ⟨c₀,hc₀⟩ := exists_uPrecisionComplexityNat_precisionComplexityNat_comparison 2 ∅
  obtain ⟨cSim,hSim⟩ := oracle_ignoring
  obtain ⟨D,hD⟩ := exists_nat_gt (4+2*(C₀+C)+(c₀:ℝ)+cSim)
  have hg (O : Set ℕ) (r : ℕ) : (uK O (rationalEuclideanVectorCode 2 (realDyadicGrid p (r+3))) []:ℝ) ≤ (uPrecisionComplexityNat 2 O p r:ℝ)+C*scaleError r := by
    obtain ⟨i,hi,hmin⟩ := uniformPrecision_attained 2 O p r
    let t := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
    have ht : dist (rationalEuclideanPoint t) p < dyadicRadius r := by simpa only [t,euclideanPresentation_center_rationalVector] using hi
    have h := hgrid O p t r (by simpa only [one_mul] using ht.le)
    rw [show rationalEuclideanVectorCode 2 t = natBits (euclideanCanonicalIndex 2 i) from rfl,← hmin] at h
    exact h
  refine ⟨C,hC,D,?_⟩
  intro A r w
  refine ⟨hg A r,?_⟩
  have hsim : (uK A w []:ℝ)≤(uK ∅ w []:ℝ)+cSim := by exact_mod_cast hSim A w []
  have hcmp : (uPrecisionComplexityNat 2 ∅ p r:ℝ)≤ (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius r):ℝ)+c₀ := by exact_mod_cast (hc₀ p r).1
  have hscale : scaleError r ≤ 2*((r:ℝ)+2) := by linarith only [scaleError_linear r,Nat.cast_nonneg (α:=ℝ) r]
  have hbudget' : (precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius r):ℝ) ≤ 2*(r:ℝ)+C₀*scaleError r := hbudget r
  have hmult := mul_le_mul_of_nonneg_left hscale (add_nonneg hC₀ hC)
  have hDmul := mul_le_mul_of_nonneg_right hD.le (show 0≤(r:ℝ)+2 by positivity)
  have hgrid' : (uK ∅ w []:ℝ)≤(uPrecisionComplexityNat 2 ∅ p r:ℝ)+C*scaleError r := hg ∅ r
  exact_mod_cast (show (uK A w []:ℝ)≤(D:ℝ)*((r:ℝ)+2) by
    nlinarith only [hsim,hcmp,hgrid',hbudget',hmult,hDmul,Nat.cast_nonneg (α:=ℝ) c₀,Nat.cast_nonneg (α:=ℝ) cSim,Nat.cast_nonneg (α:=ℝ) r])
private theorem short_incidence_cost (L : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ A a b x r m, r≤m+L → (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r:ℝ) ≤ (uPrecisionComplexityNat 2 A (linePoint a b x) r:ℝ)+
        (uConditionalPrecisionComplexityNat 2 2 A (lineParameters a b) (linePoint a b x) m r:ℝ)+C*scaleError r := by
  obtain ⟨c,hpair⟩ := pair_approximants
  obtain ⟨C,hC,hshort⟩ := triple_cost ((2:ℝ)^L) (by positivity)
  refine ⟨C+c,by positivity,?_⟩
  intro A a b x r m hgap
  obtain ⟨u,v,hu,hv,hp⟩ := hpair A (lineParameters a b) (linePoint a b x) r m
  have hrad : dyadicRadius m≤(2:ℝ)^L*dyadicRadius r := by
    rw [← radius_scale m L]
    exact mul_le_mul_of_nonneg_left (dyadicRadius_antitone hgap) (by positivity)
  have hobs := (euclidean_coordinate_dist_le (rationalEuclideanPoint u) (linePoint a b x) 0).trans hu.le
  have h := hshort A a b x r (rationalEuclideanVectorCode 2 u) (rationalEuclideanVectorCode 2 v)
    (by simpa only [rationalEuclideanVectorDecode_code,rationalEuclideanPoint_apply,linePoint_zero,Real.dist_eq] using hobs)
    (by simpa only [rationalEuclideanVectorDecode_code] using hv.le.trans hrad)
  nlinarith only [h,hp,mul_le_mul_of_nonneg_left (scaleError_one r) (Nat.cast_nonneg (α:=ℝ) c)]
private theorem observed_grid_error (a b x : ℝ) (r : ℕ) : |(rationalEuclideanVectorDecode 2 (linePointGridCode a b x r) 0:ℝ)-x|≤dyadicRadius r := by
  obtain ⟨hlo,hhi⟩ := realDyadicFloor_error x r
  rw [linePointGridCode,rationalEuclideanVectorDecode_code]
  change |(realDyadicFloor ((linePoint a b x) 0) r:ℝ)-x|≤dyadicRadius r
  rw [linePoint_zero,abs_sub_comm,abs_of_nonneg hlo]
  exact hhi.le
section
attribute [local irreducible] pairCode decodeFirst decodeSecond rationalEuclideanVectorCode rationalEuclideanVectorDecode realDyadicGrid linePointGridCode lineParameterMidpointCode lineMidpointTestWord cellPool cellTest
private theorem midpoint_pair_cost : ∃ c : ℕ, ∀ (A : Set ℕ) (X Y : BitString) (r m : ℕ) (w : BitString),
    let q := lineMidpointTestWord X Y r m; (uK A (pairCode X w) []:ℝ) ≤ (uK A q []:ℝ)+(uK A w q:ℝ)+c := by
  obtain ⟨c,hc⟩ := uniform_pair_cost; let extract (w : BitString) := pairCode (decodeFirst (decodeFirst (decodeFirst w))) (decodeSecond w)
  have hext : Computable extract := pairCode_computable.comp ((decodeFirst_computable.comp (decodeFirst_computable.comp decodeFirst_computable)).pair decodeSecond_computable)
  obtain ⟨d,hd⟩ := transform_cost extract hext; refine ⟨c+d,?_⟩
  intro A X Y r m w q
  have h : extract (pairCode q w) = pairCode X w := by simp only [extract,q,lineMidpointTestWord,decodeFirst_pairCode,decodeSecond_pairCode]
  have h₁ := hd A (pairCode q w); rw [h] at h₁; have h₂ := hc A q w
  have h₃ : uK A (pairCode X w) [] ≤ uK A q []+uK A w q+(c+d) := by omega
  exact_mod_cast h₃
private theorem localized_query_budget : ∃ C : ℝ, 0≤C ∧ ∀ A a b x r m, m≤r → (uK A (lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m) []:ℝ) ≤
    (uPrecisionComplexityNat 2 A (linePoint a b x) r:ℝ)+(uConditionalPrecisionComplexityNat 2 2 A (lineParameters a b) (linePoint a b x) m r:ℝ)+C*scaleError r := by
  obtain ⟨c,hpair⟩ := pair_approximants; obtain ⟨C,hC,hquery⟩ := query_cost; refine ⟨C+c,by positivity,?_⟩
  intro A a b x r m hm
  obtain ⟨u,v,hu,hv,hp⟩ := hpair A (lineParameters a b) (linePoint a b x) r m; have hq := hquery A a b x r m u v hm hu hv
  rw [add_mul]
  linarith only [hp,hq,mul_le_mul_of_nonneg_left (scaleError_one r) (Nat.cast_nonneg (α:=ℝ) c)]
private theorem localized_rank_estimate (p₀ : Fin 2 → ℚ) (M : ℚ) (D : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ A a b x r m, m≤r → let w := rationalEuclideanVectorCode 2 (realDyadicGrid (lineParameters a b) (r+3))
      let q := lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m; let k := uK A w []; let P := cellPool A k (cellTest p₀ M q)
      k≤D*(r+2) → w∈P →
      (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r:ℝ) ≤ (uPrecisionComplexityNat 2 A (linePoint a b x) r:ℝ)+
        (uConditionalPrecisionComplexityNat 2 2 A (lineParameters a b) (linePoint a b x) m r:ℝ)+Real.logb 2 (P.card:ℝ)+C*scaleError r := by
  obtain ⟨C₃,hC₃,hquery⟩ := localized_query_budget; obtain ⟨c,hpair⟩ := midpoint_pair_cost
  obtain ⟨C₄,hC₄,htriple⟩ := triple_cost 1 (by norm_num); obtain ⟨C₆,hC₆,hrank⟩ := conditional_rank (fun t => cellTest p₀ M t.1 t.2) (cellTest_computable p₀ M) D
  refine ⟨C₃+C₄+C₆+c,by positivity,?_⟩
  intro A a b x r m hm w q k P hk hwP
  have hq : (uK A q []:ℝ) ≤ (uPrecisionComplexityNat 2 A (linePoint a b x) r:ℝ)+(uConditionalPrecisionComplexityNat 2 2 A (lineParameters a b) (linePoint a b x) m r:ℝ)+C₃*scaleError r := hquery A a b x r m hm
  have hr : (uK A w q:ℝ) ≤ Real.logb 2 (P.card:ℝ)+C₆*scaleError r := hrank A r k q w hk hwP
  have hp : (uK A (pairCode (linePointGridCode a b x r) w) []:ℝ) ≤ (uK A q []:ℝ)+(uK A w q:ℝ)+c := hpair A (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m w
  have ht := htriple A a b x r (linePointGridCode a b x r) w (observed_grid_error a b x r)
    (by simpa only [w,rationalEuclideanVectorDecode_code,one_mul] using (grid_ball_two (lineParameters a b) r).le)
  rw [add_mul,add_mul,add_mul]; linarith only [hq,hr,hp,ht,mul_le_mul_of_nonneg_left (scaleError_one r) (Nat.cast_nonneg (α:=ℝ) c)]
end
private theorem cell_grid_pass (p₀ : Fin 2 → ℚ) (M : ℚ) (a b x : ℝ) (r m : ℕ)
    (h : localizedLineTest p₀ M (lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m)
      (rationalEuclideanVectorCode 2 (realDyadicGrid (lineParameters a b) (r+3))) = true) :
    cellTest p₀ M (lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m)
      (rationalEuclideanVectorCode 2 (realDyadicGrid (lineParameters a b) (r+3))) = true := by
  unfold cellTest; rw [h,Bool.true_and]
  apply decide_eq_true
  have hNatDecode : ∀ n : ℕ, decodeBits (natBits n) = n := (by intro n; unfold natBits; exact decodeBits_natBits n); rw [lineMidpointTestWord,decodeFirst_pairCode,decodeSecond_pairCode,hNatDecode r,rationalEuclideanVectorDecode_code,rationalCoarseGridCode_vector,signed_grid_id]
private theorem localized_far_estimate (B D : ℕ) (a b x : ℝ) (p₀ : Fin 2 → ℚ) (M : ℚ)
    (hp₀ : dist (rationalEuclideanPoint p₀) (lineParameters a b) < (1/8:ℝ)) (hM : 0≤M)
    (ha : |a| < B) (hb : |b| < B) (hx : |x| < B) (hy : |a*x+b| < B) (hD : (2*B+1)^2+10≤D) :
    ∃ L : ℕ, 4≤L ∧ ∃ C G : ℝ, 0≤C ∧ 0≤G ∧ ∀ A r m, m+L≤r → let w := rationalEuclideanVectorCode 2 (realDyadicGrid (lineParameters a b) (r+3))
      let q := lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m
      let k := uK A w []
      let N := (cellPool A k (cellTest p₀ M q)).card
      k≤D*(r+2) → 0<N → (Real.logb 2 (N:ℝ)≤G ∨ ∃ u v : ℝ, u*x+v=a*x+b ∧ dyadicRadius r≤dist (lineParameters u v) (lineParameters a b) ∧ dist (lineParameters u v) (lineParameters a b)<dyadicRadius m ∧ Real.logb 2 (N:ℝ)/2-G≤(r:ℝ)+Real.logb 2 (dist (lineParameters u v) (lineParameters a b)) ∧ (uPrecisionComplexityNat 2 A (lineParameters u v) r:ℝ)+Real.logb 2 (N:ℝ)≤(k:ℝ)+C*scaleError r) := by
  obtain ⟨H,hH⟩ := localizedLine_test_incident_locality a b x p₀ M hM
  obtain ⟨J,_,hJ,_,hinc⟩ := localizedLine_incident_code_bounds ∅ a b x p₀ M hp₀ hM
  obtain ⟨C₂,hC₂,hincident⟩ := grid_cost 2 3 J
  obtain ⟨E,hE⟩ := exists_nat_gt (16*(J+2))
  obtain ⟨C₇,hC₇,hselect⟩ := far_pool_selection B D E a b x p₀ M ha hb hx hy hD
  let G : ℝ := 2*((E:ℝ)+5)+10
  refine ⟨H+4,by omega,C₂+C₇,G,by positivity,by positivity,?_⟩
  intro A r m hgap w q k N hk hN
  by_cases hsmall : Real.logb 2 (N:ℝ)≤G
  · exact Or.inl hsmall
  right
  obtain ⟨y,hyP,e,heE,hlogN,hfar,hycost⟩ := hselect A r m k (by omega) hk hN (lt_of_not_ge hsmall)
  have hcell := ((mem_cellPool A k _ y).mp hyP).2
  have hpass : localizedLineTest p₀ M q y = true := by
    have h := hcell
    unfold cellTest at h
    rw [Bool.and_eq_true] at h
    exact h.1
  let t := rationalEuclideanVectorDecode 2 y
  let u' : ℝ := t 0
  let v' := a*x+b-u'*x
  let p := lineParameters a b
  let p' := lineParameters u' v'
  have hloc : dist p' p < dyadicRadius m := by
    have ht := hH m r (rationalEuclideanVectorDecode 2 (lineParameterMidpointCode a b m)) y (by omega) (lineParameterMidpoint_coordinate_error a b m)
    have htest : localizedLineTest p₀ M (pairCode (pairCode (rationalEuclideanVectorCode 2 (realDyadicGrid (linePoint a b x) r)) (natBits r)) (pairCode (rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 (lineParameterMidpointCode a b m))) (natBits m))) y = true := by
      rw [lineParameterMidpointCode_canonical]
      exact hpass
    exact (ht htest).2
  have hI : dist (rationalEuclideanPoint t) p' ≤ J*dyadicRadius r := (hinc [] m r y hpass).1
  have hpowE : (16:ℝ)*(J+2)≤(2:ℝ)^e := by
    have hh : E≤2^e := (Nat.lt_two_pow_self : E < 2^E).le.trans (Nat.pow_le_pow_right (by decide) heE)
    exact hE.le.trans (by exact_mod_cast hh)
  have hf := (farTest_dist r e w y).mp hfar
  rw [show rationalEuclideanVectorDecode 2 w = realDyadicGrid p (r+3) from rationalEuclideanVectorDecode_code 2 _] at hf
  obtain ⟨hsep,hgeometric⟩ := far_incident_distance r e E N J p p' (rationalEuclideanPoint t) (rationalEuclideanPoint (realDyadicGrid p (r+3))) hJ (grid_ball_two p r) hI hpowE hf hlogN
  have hcanon : rationalEuclideanVectorCode 2 t = y := by
    have h := cellTest_grid p₀ M (linePointGridCode a b x r) (lineParameterMidpointCode a b m) y r m hcell
    have heq := congrArg (fun v => rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 v)) h
    rw [rationalEuclideanVectorDecode_code] at heq
    exact heq.trans h.symm
  have hg := hincident A p' t r hI
  rw [hcanon] at hg
  have hprec := uniformPrecision_le_rationalCode 2 A p' (realDyadicGrid p' (r+3)) r (grid_ball_two p' r)
  have hprec' : (uPrecisionComplexityNat 2 A p' r:ℝ)≤(uK A (rationalEuclideanVectorCode 2 (realDyadicGrid p' (r+3))) []:ℝ) := by exact_mod_cast hprec
  refine ⟨u',v',by dsimp only [v']; ring,hsep,hloc,hgeometric,?_⟩
  change (uK A y []:ℝ)+Real.logb 2 (N:ℝ) ≤ (k:ℝ)+C₇*scaleError r at hycost
  nlinarith only [hprec',hg,hycost]
/-- For fixed line and abscissa, uniformly over the oracle and both precisions, a positive integer `N` pays for the incidence-triple description.
Either its logarithm is bounded by a fixed constant, or the same `N` certifies the distance and complexity of a local incident competitor.
In the long-gap proof `N` is the canonical-cell pool cardinality; in the short-gap proof `N = 1`.
An intermediate estimate for Stull, arXiv:2102.00134v3, Lemma 6, not the final rate inequality. -/
theorem localized_incident_rank_or_far_hit (a b x : ℝ) :
    ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧
      ∀ (A : Set ℕ) (r m : ℕ),
        ∃ N : ℕ, 0 < N ∧
          (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r : ℝ) ≤
            (uPrecisionComplexityNat 2 A (linePoint a b x) r : ℝ) +
            (uConditionalPrecisionComplexityNat 2 2 A
              (lineParameters a b) (linePoint a b x) m r : ℝ) +
            Real.logb 2 (N : ℝ) +
            C * (Real.logb 2 ((r : ℝ) + 2) + 1) ∧
          (Real.logb 2 (N : ℝ) ≤ G ∨
            ∃ u v : ℝ, u * x + v = a * x + b ∧
              dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) ∧
              dist (lineParameters u v) (lineParameters a b) < dyadicRadius m ∧
              Real.logb 2 (N : ℝ) / 2 - G ≤
                (r : ℝ) + Real.logb 2
                  (dist (lineParameters u v) (lineParameters a b)) ∧
              (uPrecisionComplexityNat 2 A (lineParameters u v) r : ℝ) +
                Real.logb 2 (N : ℝ) ≤ (uPrecisionComplexityNat 2 A (lineParameters a b) r : ℝ) +
                C * (Real.logb 2 ((r : ℝ) + 2) + 1)) := by
  classical
  obtain ⟨p₀,M,hp₀,hM,hcomplete⟩ := localizedLine_midpoint_test_complete a b x
  obtain ⟨C₀,hC₀,D₀,hbudget⟩ := parameter_grid_budget (lineParameters a b)
  obtain ⟨B,hB⟩ := exists_nat_gt (|a|+|b|+|x|+|a*x+b|+1)
  let D := D₀+(2*B+1)^2+10
  have ha : |a| < (B:ℝ) := by linarith only [hB,abs_nonneg b,abs_nonneg x,abs_nonneg (a*x+b)]
  have hb : |b| < (B:ℝ) := by linarith only [hB,abs_nonneg a,abs_nonneg x,abs_nonneg (a*x+b)]
  have hx : |x| < (B:ℝ) := by linarith only [hB,abs_nonneg a,abs_nonneg b,abs_nonneg (a*x+b)]
  have hy : |a*x+b| < (B:ℝ) := by linarith only [hB,abs_nonneg a,abs_nonneg b,abs_nonneg x]
  obtain ⟨L,hL,F,G,hF,hG,hfar⟩ := localized_far_estimate B D a b x p₀ M hp₀ hM ha hb hx hy (by dsimp only [D]; omega)
  obtain ⟨R,hR,hrank⟩ := localized_rank_estimate p₀ M D
  obtain ⟨S,hS,hshort⟩ := short_incidence_cost L
  let C := C₀+F+R+S
  refine ⟨C,G,by positivity,hG,?_⟩
  intro A r m
  have herr : 0≤scaleError r := (by norm_num : (0:ℝ)≤1).trans (scaleError_one r)
  by_cases hgap : m+L≤r
  · let p := lineParameters a b
    let w := rationalEuclideanVectorCode 2 (realDyadicGrid p (r+3))
    let q := lineMidpointTestWord (linePointGridCode a b x r) (lineParameterMidpointCode a b m) r m
    let k := uK A w []
    let P := cellPool A k (cellTest p₀ M q)
    let N := P.card
    obtain ⟨hgrid,hk₀⟩ := hbudget A r
    have hk : k≤D*(r+2) := hk₀.trans (Nat.mul_le_mul_right (r+2) (show D₀≤D by dsimp only [D]; omega))
    have htest : localizedLineTest p₀ M q w = true := by
      let i := decodeBits w
      have hh : dist ((euclideanPresentation 2).ι i) p < dyadicRadius r := by
        simpa only [i,w,euclideanPresentation_rationalVectorCode_center] using grid_ball_two p r
      have h := hcomplete m r i (by omega) hh
      have hc : natBits (euclideanCanonicalIndex 2 i) = w := by
        dsimp only [i,w]; rw [euclideanCanonicalIndex_rationalVectorCode]
        have hNatDecode : ∀ n : ℕ, decodeBits (natBits n) = n := (by intro n; unfold natBits; exact decodeBits_natBits n); unfold rationalEuclideanVectorCode; rw [hNatDecode]
      rwa [hc] at h
    have hwP : w∈P := (mem_cellPool A k _ w).mpr ⟨le_rfl,cell_grid_pass p₀ M a b x r m htest⟩
    have hN : 0<N := Finset.card_pos.mpr ⟨w,hwP⟩
    refine ⟨N,hN,?_,?_⟩
    · have h := hrank A a b x r m (by omega) hk hwP
      change _ ≤ _ + Real.logb 2 (N:ℝ)+C*scaleError r
      dsimp only [C]
      nlinarith only [h,mul_nonneg (show 0≤C₀+F+S by positivity) herr]
    obtain h | ⟨u,v,hi,hs,hl,hgeo,hcost⟩ := hfar A r m hgap hk hN
    · exact Or.inl h
    right
    refine ⟨u,v,hi,hs,hl,hgeo,?_⟩
    change _ ≤ _+C*scaleError r
    dsimp only [C]
    change (uK A w []:ℝ) ≤ (uPrecisionComplexityNat 2 A p r:ℝ)+C₀*scaleError r at hgrid
    change (uPrecisionComplexityNat 2 A (lineParameters u v) r:ℝ)+Real.logb 2 (N:ℝ)≤(uK A w []:ℝ)+F*scaleError r at hcost
    nlinarith only [hcost,hgrid,mul_nonneg (show 0≤R+S by positivity) herr]
  · refine ⟨1,by decide,?_,Or.inl (by simpa only [Nat.cast_one,Real.logb_one] using hG)⟩
    have h := hshort A a b x r m (by omega)
    simp only [Nat.cast_one,Real.logb_one,add_zero]
    change _ ≤ _+C*scaleError r
    dsimp only [C]
    nlinarith only [h,mul_nonneg (show 0≤C₀+F+R by positivity) herr]
end
end
end Kolmogorov.PointToSet
