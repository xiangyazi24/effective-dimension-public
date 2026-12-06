/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullLemma14
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Fiedler–Stull, Lemma 14 with a uniform oracle machine

The fibre enumeration uses only the fixed oracle B. The projection-to-fibre
chain uses one universal oracle functional, so its overhead is independent of
the additional oracle A.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

private def fibreContext (z v : BitString) (_ : ℕ) : BitString :=
  pairCode (pairCode v (decodeFirst z)) (decodeSecond z)

private def fibrePairMachine (O : Set ℕ) : Map :=
  fun wz => (condTwoStagePairBuilder (uniformOraclePrefix O) fibreContext wz).map decodeSecond

private theorem fibrePairMachine_prefix (O : Set ℕ) :
    IsPrefixMachine (fibrePairMachine O) := by
  intro z p hp q hq hpre
  change (condTwoStagePairBuilder (uniformOraclePrefix O) fibreContext (p,z)).Dom at hp
  change (condTwoStagePairBuilder (uniformOraclePrefix O) fibreContext (q,z)).Dom at hq
  exact condTwoStagePairBuilder_isPrefixMachine (uniformOraclePrefix_isPrefixMachine O)
    z hp hq hpre

private theorem fibrePairMachine_spec (O : Set ℕ) (w z y : BitString) :
    y ∈ fibrePairMachine O (w,z) ↔
    ∃ p q v : BitString, w = p ++ q ∧
      v ∈ uniformOraclePrefix O (p,z) ∧
      y ∈ uniformOraclePrefix O (q,fibreContext z v p.length) := by
  unfold fibrePairMachine
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨out, ho, hy⟩
    have h := (mem_condTwoStagePairBuilder_iff (uniformOraclePrefix_isPrefixMachine O)).mp ho
    obtain ⟨p,q,v,y',hw,hp,hq,rfl⟩ := h
    rw [decodeSecond_pairCode] at hy
    exact ⟨p,q,v,hw,hp,hy ▸ hq⟩
  · rintro ⟨p,q,v,hw,hp,hq⟩
    exact ⟨pairCode v y,
      (mem_condTwoStagePairBuilder_iff (uniformOraclePrefix_isPrefixMachine O)).mpr
        ⟨p,q,v,y,hw,hp,hq,rfl⟩, decodeSecond_pairCode v y⟩

private def fibreCandidate (l : List ℕ) (wz : BitString × BitString) (i : ℕ) :
    Option BitString :=
  (uApprox l (wz.1.take i,wz.2)).bind fun v =>
    uApprox l (wz.1.drop i,fibreContext wz.2 v i)

private theorem fibreCandidate_primrec :
    Primrec₂ (fun a : List ℕ × (BitString × BitString) => fibreCandidate a.1 a.2) := by
  let X := (List ℕ × (BitString × BitString)) × ℕ
  let Y := X × BitString
  have hl : Primrec (fun z : X => z.1.1) := Primrec.fst.comp Primrec.fst
  have hw : Primrec (fun z : X => z.1.2.1) := (Primrec.fst.comp Primrec.snd).comp Primrec.fst
  have hz : Primrec (fun z : X => z.1.2.2) := (Primrec.snd.comp Primrec.snd).comp Primrec.fst
  have hi : Primrec (fun z : X => z.2) := Primrec.snd
  have ht := Primrec.list_take.comp hi hw
  have hd := Primrec.list_drop.comp hi hw
  have h₁ := primrec_uApprox hl (ht.pair hz)
  have hctx : Primrec (fun z : Y => fibreContext z.1.1.2.2 z.2 z.1.2) := by
    unfold fibreContext
    have h := hz.comp (Primrec.fst : Primrec (fun z : Y => z.1))
    exact CodedFiniteDistribution.pairCode_primrec.comp
      (CodedFiniteDistribution.pairCode_primrec.comp Primrec.snd
        (CodedFiniteDistribution.decodeFirst_primrec.comp h))
      (CodedFiniteDistribution.decodeSecond_primrec.comp h)
  have h₂ := primrec_uApprox (hl.comp (Primrec.fst : Primrec (fun z : Y => z.1)))
    ((hd.comp Primrec.fst).pair hctx)
  exact (Primrec.option_bind h₁ h₂.to₂).to₂

private def fibreScan (l : List ℕ) (wz : BitString × BitString) : Option BitString :=
  (List.range (wz.1.length+1)).findSome? (fibreCandidate l wz)

private theorem fibreScan_primrec : Primrec₂ fibreScan :=
  (primrec_findSome_range
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
    fibreCandidate_primrec).to₂

private theorem fibreScan_sound (O : Set ℕ) (t : ℕ) (wz : BitString × BitString)
    (y : BitString) (h : fibreScan (charPrefix O t) wz = some y) :
    y ∈ fibrePairMachine O wz := by
  obtain ⟨w,z⟩ := wz
  obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨v,hv,hy⟩ := Option.bind_eq_some_iff.mp hi
  apply (fibrePairMachine_spec O w z y).mpr
  refine ⟨w.take i,w.drop i,v,(List.take_append_drop _ _).symm,
    uApprox_sound O t _ _ hv,?_⟩
  -- A candidate past the end cannot occur, as the scan is bounded.
  -- The context in fact does not depend on the split length.
  exact uApprox_sound O t _ _ hy

private theorem fibreScan_complete (O : Set ℕ) (wz : BitString × BitString)
    (y : BitString) (h : y ∈ fibrePairMachine O wz) :
    ∃ t, fibreScan (charPrefix O t) wz = some y := by
  obtain ⟨w,z⟩ := wz
  obtain ⟨p,q,v,rfl,hp,hq⟩ := (fibrePairMachine_spec O w z y).mp h
  obtain ⟨i,hi⟩ := uApprox_complete O (p,z) v hp
  obtain ⟨j,hj⟩ := uApprox_complete O (q,fibreContext z v p.length) y hq
  let t := max i j
  have hs : fibreCandidate (charPrefix O t) (p++q,z) p.length = some y := by
    simp only [fibreCandidate, List.take_left, List.drop_left,
      hi t (le_max_left _ _), Option.bind_some, hj t (le_max_right _ _)]
  refine ⟨t,?_⟩
  cases he : fibreScan (charPrefix O t) (p++q,z) with
  | none =>
    have hn := List.findSome?_eq_none_iff.mp he p.length
      (List.mem_range.mpr (by simp [List.length_append]))
    rw [hs] at hn
    contradiction
  | some y' =>
    exact congrArg some (Part.mem_unique (fibreScan_sound O t _ y' he) h)

private def fibreOperator (a : List ℕ × ℕ) : Option ℕ :=
  (Encodable.decode (α := BitString × BitString) a.2).bind fun q =>
    (fibreScan a.1 q).map Encodable.encode

private theorem fibreOperator_computable : Computable fibreOperator := by
  unfold fibreOperator
  refine (Primrec.option_bind (Primrec.decode.comp Primrec.snd) ?_).to_comp
  exact (Primrec.option_map
    (fibreScan_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.encode.comp Primrec.snd).to₂).to₂

private theorem fibreOperator_spec (O : Set ℕ) (i v : ℕ) :
    v ∈ mapToNatFun (fibrePairMachine O) i ↔
      ∃ t, v ∈ Part.ofOption (fibreOperator (charPrefix O t,i)) := by
  simp only [mapToNatFun, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_ofOption,
    Option.mem_def]
  constructor
  · rintro ⟨q,hq,y,hy,rfl⟩
    obtain ⟨t,ht⟩ := fibreScan_complete O q y hy
    exact ⟨t,by rw [fibreOperator,hq,Option.bind_some,ht,Option.map_some]⟩
  · rintro ⟨t,ht⟩
    unfold fibreOperator at ht
    obtain ⟨q,hq,hscan⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨y,hy,hcode⟩ := Option.map_eq_some_iff.mp hscan
    exact ⟨q,hq,y,fibreScan_sound O t q y hy,hcode⟩

private theorem uniform_fibre_string_chain :
    ∃ c : ℕ, ∀ (O : Set ℕ) (v y z : BitString),
      uK O y z ≤ uK O v z + uK O y (fibreContext z v 0) + c := by
  obtain ⟨c,hc⟩ := uniform_invariance (fun a => Part.ofOption (fibreOperator a))
    (Computable.ofOption fibreOperator_computable)
  refine ⟨c,fun O v y z => ?_⟩
  obtain ⟨p,hp,hpl⟩ := exists_program_of_KP_ne_top (KP_uniformOraclePrefix_ne_top O v z)
  obtain ⟨q,hq,hql⟩ := exists_program_of_KP_ne_top
    (KP_uniformOraclePrefix_ne_top O y (fibreContext z v 0))
  have hprod : produces (fibrePairMachine O) (p++q) z y :=
    (fibrePairMachine_spec O _ _ _).mpr ⟨p,q,v,rfl,hp,hq⟩
  have h := (hc O (fibrePairMachine O) (fibrePairMachine_prefix O)
    (fibreOperator_spec O) y z).trans
      (add_le_add (KP_le_programLength_of_produces hprod) (le_refl (c : ENat)))
  rw [← uK_coe] at h hpl hql
  simp only [programLength, List.length_append, Nat.cast_add, hpl, hql] at h
  exact_mod_cast h

private theorem uniform_right_simulation :
    ∃ c : ℕ, ∀ (A B : Set ℕ) (x z : BitString),
      uK (oracleJoin A B) x z ≤ uK B x z + c := by
  obtain ⟨F,hF,h⟩ := uniformOraclePrefix_stringOperator
  let g (a : List ℕ × ℕ) := (oddPart a.1,a.2)
  have hg : Computable g :=
    (primrec_oddPart.comp Primrec.fst).to_comp.pair Computable.snd
  obtain ⟨c,hc⟩ := uniform_invariance (F ∘ g) (hF.comp hg)
  refine ⟨c,fun A B x z => uK_le_of_KP_le
    (hc (oracleJoin A B) (uniformOraclePrefix B)
      (uniformOraclePrefix_isPrefixMachine B) ?_ x z)⟩
  intro n v
  rw [h]
  change (∃ u, v ∈ F (charPrefix B u,n)) ↔
    ∃ u, v ∈ F (oddPart (charPrefix (oracleJoin A B) u),n)
  simp only [oddPart_charPrefix_oracleJoin]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨2*u,by simpa using hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u/2,hu⟩

/-- Fiedler–Stull, Lemma 14: two-condition precision complexity with the
single uniform oracle machine, over exactly the original rational centres. -/
def uTwoConditionComplexity (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u : ℕ) : ENat :=
  ⨆ v : Fin n → ℚ, ⨆ (_hv : dist (rationalEuclideanPoint v) e < dyadicRadius r),
  ⨆ q : Fin k → ℚ, ⨆ (_hq : dist (rationalEuclideanPoint q) x < dyadicRadius u),
  ⨅ p : Fin m → ℚ, ⨅ (_hp : dist (rationalEuclideanPoint p) y < dyadicRadius t),
    (uK O (rationalEuclideanVectorCode m p)
      (pairCode (rationalEuclideanVectorCode n v)
        (rationalEuclideanVectorCode k q)) : ENat)

/-- Fiedler–Stull, Lemma 14: the natural value of uniform two-condition complexity. -/
def uTwoConditionComplexityNat (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u : ℕ) : ℕ :=
  (uTwoConditionComplexity m n k O y e x t r u).toNat

private theorem uTwoCondition_ne_top (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u : ℕ) :
    uTwoConditionComplexity m n k O y e x t r u ≠ ⊤ := by
  obtain ⟨c,hc⟩ := exists_uK_oraclePrefixComplexityNat_comparison O
  obtain ⟨d,hd⟩ := oracle_condition_map_le O
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let p := realDyadicGrid y (t + dyadicGridShift m)
  have hp : dist (rationalEuclideanPoint p) y < dyadicRadius t :=
    Metric.mem_ball.mp (realDyadicGrid_mem_ball y t)
  let N := oraclePrefixComplexityNat O (rationalEuclideanVectorCode m p) [] + d + c
  have h : uTwoConditionComplexity m n k O y e x t r u ≤ (N : ENat) := by
    unfold uTwoConditionComplexity
    refine iSup_le fun v => iSup_le fun _ => iSup_le fun q => iSup_le fun _ => ?_
    apply (iInf₂_le p hp).trans
    have h₁ := (hc (rationalEuclideanVectorCode m p)
      (pairCode (rationalEuclideanVectorCode n v) (rationalEuclideanVectorCode k q))).1
    have h₂ := hd (rationalEuclideanVectorCode m p)
      (pairCode (rationalEuclideanVectorCode n v) (rationalEuclideanVectorCode k q))
    exact_mod_cast (show _ ≤ N by dsimp [N]; omega)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top N) h

private theorem uTwoCondition_attained (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u : ℕ)
    (v : Fin n → ℚ) (hv : dist (rationalEuclideanPoint v) e < dyadicRadius r)
    (q : Fin k → ℚ) (hq : dist (rationalEuclideanPoint q) x < dyadicRadius u) :
    ∃ p : Fin m → ℚ, dist (rationalEuclideanPoint p) y < dyadicRadius t ∧
      uK O (rationalEuclideanVectorCode m p)
        (pairCode (rationalEuclideanVectorCode n v) (rationalEuclideanVectorCode k q)) ≤
          uTwoConditionComplexityNat m n k O y e x t r u := by
  by_contra hn
  push Not at hn
  let N := uTwoConditionComplexityNat m n k O y e x t r u
  have h : ((N+1 : ℕ) : ENat) ≤ uTwoConditionComplexity m n k O y e x t r u := by
    unfold uTwoConditionComplexity
    refine le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le q (le_iSup_of_le hq ?_)))
    exact le_iInf₂ fun p hp => by exact_mod_cast (hn p hp)
  have hf := uTwoCondition_ne_top m n k O y e x t r u
  have hh := ENat.toNat_le_toNat h hf
  simp only [ENat.toNat_natCast] at hh
  change N+1 ≤ N at hh
  omega

private theorem uTwoCondition_le_of_centres (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u N : ℕ)
    (h : ∀ v : Fin n → ℚ, dist (rationalEuclideanPoint v) e < dyadicRadius r →
      ∀ q : Fin k → ℚ, dist (rationalEuclideanPoint q) x < dyadicRadius u →
      ∃ p : Fin m → ℚ, dist (rationalEuclideanPoint p) y < dyadicRadius t ∧
      uK O (rationalEuclideanVectorCode m p)
        (pairCode (rationalEuclideanVectorCode n v) (rationalEuclideanVectorCode k q)) ≤ N) :
    uTwoConditionComplexityNat m n k O y e x t r u ≤ N := by
  have hh : uTwoConditionComplexity m n k O y e x t r u ≤ (N : ENat) := by
    unfold uTwoConditionComplexity
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun q => iSup_le fun hq => ?_
    obtain ⟨p,hp,hcost⟩ := h v hv q hq
    exact (iInf₂_le p hp).trans (by exact_mod_cast hcost)
  exact_mod_cast ENat.toNat_le_toNat hh (ENat.natCast_ne_top N)

/-- Fiedler–Stull, Lemma 14: the projection chain has a constant independent
of the additional oracle A. The fibre information uses the fixed base B. -/
theorem lemma14_uniform_chain_separate (B : Set ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x e : PlanePoint) (b a : ℕ),
      uTwoConditionComplexityNat 2 2 2 (oracleJoin A B) x e x b b a ≤
        uTwoConditionComplexityNat 1 2 2 (oracleJoin A B)
          (euclideanOne (projectionScalar e x)) e x b b a +
        finiteFibreSeparateComplexityNat B x e b a + c := by
  obtain ⟨c,hc⟩ := uniform_fibre_string_chain
  obtain ⟨d,hd⟩ := uniform_right_simulation
  obtain ⟨f,hf⟩ := exists_uK_oraclePrefixComplexityNat_comparison B
  refine ⟨c+d+f,fun A x e b a => ?_⟩
  let J := oracleJoin A B
  apply uTwoCondition_le_of_centres
  intro v hv q hq
  obtain ⟨p₁,hp₁,hcost₁⟩ := uTwoCondition_attained 1 2 2 J
    (euclideanOne (projectionScalar e x)) e x b b a v hv q hq
  obtain ⟨i,hi,hcost₂⟩ := finiteFibreSeparateComplexity_attained B x e b a p₁ hp₁ v hv q hq
  let p₂ : Fin 2 → ℚ := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
  refine ⟨p₂,?_ ,?_⟩
  · rw [← euclideanPresentation_center_rationalVector]
    exact hi
  · let z := pairCode (rationalEuclideanVectorCode 2 v) (rationalEuclideanVectorCode 2 q)
    let V := rationalEuclideanVectorCode 1 p₁
    let u := natBits (euclideanCanonicalIndex 2 i)
    let w := pairCode (pairCode V (rationalEuclideanVectorCode 2 v))
      (rationalEuclideanVectorCode 2 q)
    have hu : rationalEuclideanVectorCode 2 p₂ = u := rfl
    have hw : fibreContext z V 0 = w := by
      simp only [fibreContext,z,w,decodeFirst_pairCode,decodeSecond_pairCode]
    have h₁ := hc J V u z
    rw [hw] at h₁
    have h₂ := hd A B u w
    have h₃ := (hf u w).1
    change uK J V z ≤ _ at hcost₁
    change oraclePrefixComplexityNat B u w ≤ _ at hcost₂
    rw [hu]
    change uK J u z ≤ _
    dsimp only [J] at h₁ hcost₁ ⊢
    omega

private theorem lemma14_uniform_log_facts (b : ℕ) (hb : 2 ≤ b) :
    1 ≤ Real.logb 2 (b : ℝ) ∧ finiteConditionedLog b ≤ Real.logb 2 (b : ℝ) + 1 := by
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  constructor
  · have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hbR
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  · have hshift := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (b : ℝ) + 2)
      (show (b : ℝ) + 2 ≤ 2 * (b : ℝ) by linarith)
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hbpos.ne',
      Real.logb_self_eq_one (by norm_num)] at hshift
    unfold finiteConditionedLog
    linarith

private theorem lemma14_uniform_literal_eventually (K : ℝ) :
    ∃ X : ℝ, ∀ ℓ : ℝ, X ≤ ℓ → 4 * Real.logb 2 (ℓ + 3) + K ≤ ℓ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.isLittleO_log_id_atTop.bound (c := Real.log 2 / 8) (by positivity)
  have h' := (Filter.tendsto_atTop_add_const_right Filter.atTop (3 : ℝ)
    Filter.tendsto_id).eventually h
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
    (h'.and (Filter.eventually_ge_atTop (max 1 (2 * K + 3))))
  refine ⟨X, fun ℓ hℓ => ?_⟩
  obtain ⟨hb, hge⟩ := hX ℓ hℓ
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left _ _) hge
  have hℓK : 2 * K + 3 ≤ ℓ := le_trans (le_max_right _ _) hge
  have hpos : 0 < ℓ + 3 := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hpos] at hb
  have hlogpos : 0 ≤ Real.log (ℓ + 3) := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlogpos] at hb
  have hlb : 8 * Real.logb 2 (ℓ + 3) ≤ ℓ + 3 := by
    rw [Real.logb, mul_div_assoc']
    rw [div_le_iff₀ hlog2]
    nlinarith only [hb, hlog2]
  linarith


/-- Fiedler–Stull, Lemma 14, in the uniform oracle machine model: the
large-precision threshold is chosen before the additional oracle A, with the
printed coefficient and without the nonnegative parameter-description term. -/
theorem fiedlerStullLemma14_uniformOracle (B : Set ℕ) (x : PlanePoint) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
      ∃ b₀ : ℕ, ∀ (A : Set ℕ) (σ : ℝ) (e : PlanePoint) (η : ℝ) (a b : ℕ),
        0 < σ → ‖e‖ = 1 → 1 ≤ a → a ≤ b → b₀ ≤ b →
        (uPrecisionComplexityNat 2 B x b : ℝ) ≤
          η * b + c₁ * Real.logb 2 (b : ℝ) →
        (∀ (w : PlanePoint) (s : ℝ), s = -Real.logb 2 (dist x w) → w ≠ x →
          dist x w < dyadicRadius a →
          projectionScalar e w = projectionScalar e x →
          (a : ℝ) < s → s ≤ (b : ℝ) →
          η * b + min (c₂ * (Real.logb 2 (b : ℝ)) ^ 2)
              (σ * ((b : ℝ) - s) - c₁ * Real.logb 2 (b : ℝ)) ≤
            (uPrecisionComplexityNat 2 B w b : ℝ)) →
        (uTwoConditionComplexityNat 2 2 2 (oracleJoin A B) x e x b b a : ℝ) ≤
          (uTwoConditionComplexityNat 1 2 2 (oracleJoin A B)
            (euclideanOne (projectionScalar e x)) e x b b a : ℝ) +
          (4 * (c₁ + 1) / σ + C₀) * Real.logb 2 (b : ℝ) := by
  obtain ⟨cadv, C, E, crm, Cs, hcadv, hC, hE, hcrm, hCs, hFib⟩ :=
    lemma14_separate_fibre_bound_literal B x
  obtain ⟨cA,hChain⟩ := lemma14_uniform_chain_separate B
  obtain ⟨D,hD⟩ := exists_uPrecisionComplexityNat_precisionComplexityNat_comparison 2 B
  let C₀ : ℝ := 3 * E + crm + 3 * Cs + cA
  refine ⟨C₀, by positivity, ?_⟩
  intro c₁ c₂ hc₁ hc₂
  obtain ⟨X,hX⟩ := lemma14_uniform_literal_eventually (4 + 4 * cadv + 2 * C)
  let T : ℝ := (c₁ + 1/4 + cadv + C + 2) / (c₂/2)
  let S : ℝ := 2 * D / c₂
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  obtain ⟨N,hN⟩ := exists_nat_gt (1 + |X| + 4 * (D : ℝ) + S + T)
  refine ⟨2 ^ N, ?_⟩
  intro A σ e η a b hσ he ha hab hb h1 h2
  have hN1 : (1 : ℝ) < N := by linarith [abs_nonneg X]
  have hN2 : 2 ≤ N := by
    have : (1 : ℕ) < N := by exact_mod_cast hN1
    omega
  have hb2 : 2 ≤ b := by
    have : 2 ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN2)
    omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  obtain ⟨hℓ1, hLℓ⟩ := lemma14_uniform_log_facts b hb2
  set ℓ := Real.logb 2 (b : ℝ) with hℓdef
  have hℓN : (N : ℝ) ≤ ℓ := by
    have hpow : (2 : ℝ) ^ N ≤ (b : ℝ) := by exact_mod_cast hb
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hXℓ : X ≤ ℓ := by linarith [le_abs_self X]
  have hDℓ : (D : ℝ) ≤ ℓ/4 := by linarith [abs_nonneg X]
  have hSℓ : S ≤ ℓ := by linarith [abs_nonneg X]
  have hDS : 2 * (D : ℝ) ≤ ℓ * c₂ := (div_le_iff₀ hc₂).mp hSℓ
  have hDquad : (D : ℝ) ≤ (c₂/2) * ℓ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hDS (show 0 ≤ ℓ by linarith)
    nlinarith only [hh, hℓ1, hD0, mul_nonneg hD0 (show 0 ≤ ℓ-1 by linarith)]
  have hTℓ : T < ℓ := by linarith [abs_nonneg X]
  have hthr : c₁ + 1/4 + cadv + C + 2 < (c₂/2) * ℓ := by
    have := (div_lt_iff₀ (show 0 < c₂/2 by positivity)).mp hTℓ
    linarith
  set W := literalPrecisionLength b with hWdef
  have hlen : ((natBits b).length : ℝ) ≤ ℓ + 2 := by
    have h := length_bits_le_logb_add_one b
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (b : ℝ) + 1)
      (show (b : ℝ) + 1 ≤ 2 * (b : ℝ) by
        have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
        linarith)
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hbpos.ne',
      Real.logb_self_eq_one (by norm_num)] at hmono
    simp only [natBits]
    linarith
  have hlenlog : Real.logb 2 (((natBits b).length : ℝ) + 1) ≤ Real.logb 2 (ℓ + 3) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) (natBits b).length; linarith) (by linarith)
  have hW : W ≤ ℓ + 2 + 2 * Real.logb 2 (ℓ + 3) := by
    simp only [hWdef, literalPrecisionLength]
    linarith
  have hWnum : 4 * cadv + 2 * W + 2 * C ≤ 3 * ℓ := by
    linarith [hX ℓ hXℓ]
  have hW2 : W ≤ 2 * ℓ := by linarith
  have hwindow : (c₁+1/4) * ℓ + cadv + W + C < (c₂/2) * ℓ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hthr (by linarith : (0 : ℝ) < ℓ)
    have hCℓ : C ≤ C * ℓ := by nlinarith only [hC, hℓ1]
    have hcℓ : cadv ≤ cadv * ℓ := by nlinarith only [hcadv, hℓ1]
    nlinarith only [hmul, hCℓ, hcℓ, hW2]
  have h1' : (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius b) : ℝ) ≤
      η * b + (c₁+1/4) * ℓ := by
    have hh : (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius b) : ℝ) ≤
        (uPrecisionComplexityNat 2 B x b : ℝ) + D := by exact_mod_cast (hD x b).2
    linarith
  have h2' (w : PlanePoint) (s : ℝ) (hs : s = -Real.logb 2 (dist x w)) (hne : w ≠ x)
      (hw : dist x w < dyadicRadius a) (hp : projectionScalar e w = projectionScalar e x)
      (has : (a : ℝ) < s) (hsb : s ≤ (b : ℝ)) :
      η * b + min ((c₂/2) * ℓ ^ 2) (σ * ((b : ℝ)-s) - (c₁+1/4)*ℓ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B w (dyadicRadius b) : ℝ) := by
    have hh : (uPrecisionComplexityNat 2 B w b : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B w (dyadicRadius b) : ℝ) + D := by
      exact_mod_cast (hD w b).1
    have hlow := h2 w s hs hne hw hp has hsb
    apply le_trans _ (show η*b + min (c₂*ℓ^2) (σ*((b:ℝ)-s)-c₁*ℓ) - D ≤ _ by linarith)
    have hm : min ((c₂/2)*ℓ^2) (σ*((b:ℝ)-s)-(c₁+1/4)*ℓ) + D ≤
        min (c₂*ℓ^2) (σ*((b:ℝ)-s)-c₁*ℓ) := by
      apply le_min
      · have := min_le_left ((c₂/2)*ℓ^2) (σ*((b:ℝ)-s)-(c₁+1/4)*ℓ)
        linarith
      · have := min_le_right ((c₂/2)*ℓ^2) (σ*((b:ℝ)-s)-(c₁+1/4)*ℓ)
        linarith
    linarith
  have hF := hFib σ e η (c₁+1/4) (c₂/2) a b hσ (by positivity) he ha hab hb2
    hwindow h1' h2'
  have hChR : (uTwoConditionComplexityNat 2 2 2 (oracleJoin A B) x e x b b a : ℝ) ≤
      (uTwoConditionComplexityNat 1 2 2 (oracleJoin A B)
        (euclideanOne (projectionScalar e x)) e x b b a : ℝ) +
      (finiteFibreSeparateComplexityNat B x e b a : ℝ) + cA := by
    exact_mod_cast hChain A x e b a
  set U := finiteFibreAllowance b with hUdef
  have hU : U ≤ 3 * ℓ := by
    simp only [hUdef, finiteFibreAllowance]
    linarith
  have hdiv : (4 * cadv + 2 * W + 2 * C) / σ ≤ 3 * ℓ / σ :=
    div_le_div_of_nonneg_right hWnum hσ.le
  have hrest : E * U + crm + Cs * U + cA ≤ C₀ * ℓ := by
    have hEU : E * U ≤ E * (3 * ℓ) := mul_le_mul_of_nonneg_left hU hE
    have hCsU : Cs * U ≤ Cs * (3 * ℓ) := mul_le_mul_of_nonneg_left hU hCs
    have hcrmℓ : crm ≤ crm * ℓ := by nlinarith only [hcrm, hℓ1]
    have hcAℓ : (cA : ℝ) ≤ cA * ℓ := by nlinarith only [Nat.cast_nonneg (α := ℝ) cA, hℓ1]
    simp only [C₀]
    nlinarith only [hEU, hCsU, hcrmℓ, hcAℓ]
  have hsplit : (4 * (c₁ + 1) / σ + C₀) * ℓ =
      4 * (c₁+1/4) * ℓ / σ + 3 * ℓ / σ + C₀ * ℓ := by
    field_simp
    ring
  rw [hsplit]
  linarith only [hChR, hF, hdiv, hrest]

end

end Kolmogorov.PointToSet
