/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionPrecision
import EffectiveDimension.UniformOracle.Precision

/-!
# Uniform oracle versus finite conditioning

Lutz–Stull, arXiv:1612.00143, Lemma 5. A program for the condition precision is
followed by a program for the output conditioned on the resulting rational
approximation. Both programs run with the base oracle. The second one receives
a rational approximation found in the graph encoded by the point oracle.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private theorem decodeBits_natBits_eq (i : ℕ) : decodeBits (natBits i) = i :=
  decodeBits_natBits i

private def pointIndexInPrefix (l : List ℕ) (s : ℕ) : Option ℕ :=
  (List.range l.length).findSome? fun j =>
    bif decide (l.getD (Nat.pair s j) 0 = 1) then some j else none

private theorem primrec_pointIndexInPrefix : Primrec₂ pointIndexInPrefix := by
  unfold pointIndexInPrefix
  have hread : Primrec (fun a : (List ℕ × ℕ) × ℕ =>
      a.1.1.getD (Nat.pair a.1.2 a.2) 0) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have htest : Primrec₂ (fun x : List ℕ × ℕ => fun j : ℕ =>
      bif decide (x.1.getD (Nat.pair x.2 j) 0 = 1) then some j else none) :=
    (Primrec.cond (Primrec.eq.decide.comp hread (Primrec.const 1))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  exact (primrec_findSome_range (Primrec.list_length.comp Primrec.fst) htest).to₂

private theorem pointIndexInPrefix_sound
    {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (u s j : ℕ)
    (h : pointIndexInPrefix (charPrefix (pointOracle y) u) s = some j) :
    j = euclideanPointIndex y s := by
  unfold pointIndexInPrefix at h
  obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hval, heq⟩ := cond_some_none_eq_some.mp hi
  subst i
  have hread : (charPrefix (pointOracle y) u).getD (Nat.pair s j) 0 = 1 :=
    of_decide_eq_true hval
  rw [getD_charPrefix] at hread
  split_ifs at hread with hbound hmem
  exact (pointOracle_graph y s j).mp hmem

private theorem pointIndexInPrefix_complete
    {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (s u : ℕ)
    (h : Nat.pair s (euclideanPointIndex y s) < u) :
    pointIndexInPrefix (charPrefix (pointOracle y) u) s =
      some (euclideanPointIndex y s) := by
  let j := euclideanPointIndex y s
  have hj : j < (charPrefix (pointOracle y) u).length := by
    rw [length_charPrefix]
    exact (Nat.right_le_pair s j).trans_lt h
  have hread : (charPrefix (pointOracle y) u).getD (Nat.pair s j) 0 = 1 := by
    rw [getD_charPrefix]
    have hmem : Nat.pair s j ∈ pointOracle y := (pointOracle_graph y s j).mpr rfl
    have hbound : Nat.pair s j < u := h
    rw [ite_eq_left hbound, ite_eq_left hmem]
  generalize heq : pointIndexInPrefix (charPrefix (pointOracle y) u) s = a
  cases a with
  | none =>
    unfold pointIndexInPrefix at heq
    have hno := List.findSome?_eq_none_iff.mp heq j (List.mem_range.mpr hj)
    have hs : (bif decide ((charPrefix (pointOracle y) u).getD (Nat.pair s j) 0 = 1)
        then some j else none) = some j :=
      cond_some_none_eq_some.mpr ⟨decide_eq_true hread, rfl⟩
    rw [hs] at hno
    cases hno
  | some i =>
    exact congrArg some (pointIndexInPrefix_sound y u s i heq)

private noncomputable def pointOracleCondition {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (s : BitString) : BitString :=
  natBits (euclideanCanonicalIndex n (euclideanPointIndex y (decodeBits s)))

private noncomputable def pointOracleProgram {n : ℕ} (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : Map := fun pr =>
  (twoStagePairBuilder (uniformOraclePrefix A) (fun s _ => pointOracleCondition y s) pr).map
    decodeSecond

private theorem pointOracleProgram_isPrefixMachine
    {n : ℕ} (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    IsPrefixMachine (pointOracleProgram A y) := by
  intro ctx p hp q hq hpre
  change (twoStagePairBuilder (uniformOraclePrefix A)
    (fun s _ => pointOracleCondition y s) (p, ctx)).Dom at hp
  change (twoStagePairBuilder (uniformOraclePrefix A)
    (fun s _ => pointOracleCondition y s) (q, ctx)).Dom at hq
  exact twoStagePairBuilder_isPrefixMachine (uniformOraclePrefix_isPrefixMachine A)
    ctx hp hq hpre

private theorem mem_pointOracleProgram_iff
    {n : ℕ} (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) (w ctx x : BitString) :
    x ∈ pointOracleProgram A y (w, ctx) ↔
      ∃ p q s : BitString, w = p ++ q ∧
        s ∈ uniformOraclePrefix A (p, []) ∧
        x ∈ uniformOraclePrefix A (q, pointOracleCondition y s) := by
  simp only [pointOracleProgram, Part.mem_map_iff,
    mem_twoStagePairBuilder_iff (uniformOraclePrefix_isPrefixMachine A), twoStagePairSpec]
  constructor
  · rintro ⟨_, ⟨p, q, s, x', h, hp, hq, rfl⟩, hx⟩
    rw [decodeSecond_pairCode] at hx
    exact ⟨p, q, s, h, hp, hx ▸ hq⟩
  · rintro ⟨p, q, s, h, hp, hq⟩
    exact ⟨pairCode s x, ⟨p, q, s, x, h, hp, hq, rfl⟩, decodeSecond_pairCode s x⟩

private def pointOracleSplit (n : ℕ) (l : List ℕ) (w : BitString) (k : ℕ) :
    Option BitString :=
  (uApprox (evenPart l) (w.take k, [])).bind fun s =>
    (pointIndexInPrefix (oddPart l) (decodeBits s)).bind fun j =>
      uApprox (evenPart l) (w.drop k, natBits (euclideanCanonicalIndex n j))

private theorem primrec_euclideanCanonicalIndex (n : ℕ) :
    Primrec (euclideanCanonicalIndex n) := by
  have hDecode : Primrec (fun i : ℕ =>
      @Encodable.decode (Fin n → ℚ) (@Primcodable.toEncodable _ _) i) :=
    Primrec.decode
  exact Primrec.encode.comp (Primrec.option_getD.comp hDecode (Primrec.const 0))

private theorem primrec_pointOracleSplit (n : ℕ) :
    Primrec₂ (fun a : List ℕ × BitString => pointOracleSplit n a.1 a.2) := by
  unfold pointOracleSplit
  let β := (List ℕ × BitString) × ℕ
  have hl : Primrec (fun a : β => a.1.1) := Primrec.fst.comp Primrec.fst
  have hw : Primrec (fun a : β => a.1.2) := Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun a : β => a.2) := Primrec.snd
  have heven := primrec_evenPart.comp hl
  have hodd := primrec_oddPart.comp hl
  have hfirst : Primrec (fun a : β => uApprox (evenPart a.1.1) (a.1.2.take a.2, [])) :=
    primrec_uApprox heven ((Primrec.list_take.comp hk hw).pair (Primrec.const []))
  have hlookup : Primrec (fun a : β × BitString =>
      pointIndexInPrefix (oddPart a.1.1.1) (decodeBits a.2)) :=
    primrec_pointIndexInPrefix.comp (hodd.comp Primrec.fst)
      (primrec_decodeBits.comp Primrec.snd)
  have hsecond : Primrec (fun a : (β × BitString) × ℕ =>
      uApprox (evenPart a.1.1.1.1)
        (a.1.1.1.2.drop a.1.1.2, natBits (euclideanCanonicalIndex n a.2))) := by
    have hbase : Primrec (fun a : (β × BitString) × ℕ => a.1.1) :=
      Primrec.fst.comp Primrec.fst
    exact primrec_uApprox (heven.comp hbase)
      (((Primrec.list_drop.comp hk hw).comp hbase).pair
        (primrec_natBits.comp ((primrec_euclideanCanonicalIndex n).comp Primrec.snd)))
  exact (Primrec.option_bind hfirst (Primrec.option_bind hlookup hsecond.to₂).to₂).to₂

private def pointOracleScan (n : ℕ) (l : List ℕ) (w : BitString) : Option BitString :=
  (List.range (w.length + 1)).findSome? (pointOracleSplit n l w)

private theorem primrec_pointOracleScan (n : ℕ) :
    Primrec₂ (pointOracleScan n) :=
  (primrec_findSome_range (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
    (primrec_pointOracleSplit n)).to₂

private theorem pointOracleSplit_sound
    {n : ℕ} (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) (u k : ℕ)
    (w ctx x : BitString)
    (h : pointOracleSplit n (charPrefix (oracleJoin A (pointOracle y)) u) w k = some x) :
    x ∈ pointOracleProgram A y (w, ctx) := by
  unfold pointOracleSplit at h
  rw [evenPart_charPrefix_oracleJoin, oddPart_charPrefix_oracleJoin] at h
  obtain ⟨s, hs, hout⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j, hj, hx⟩ := Option.bind_eq_some_iff.mp hout
  have hj' := pointIndexInPrefix_sound y (u / 2) (decodeBits s) j hj
  rw [hj'] at hx
  apply (mem_pointOracleProgram_iff A y w ctx x).mpr
  refine ⟨w.take k, w.drop k, s, (List.take_append_drop k w).symm, ?_, ?_⟩
  · exact uApprox_sound A _ _ s hs
  · exact uApprox_sound A _ _ x hx

private theorem pointOracleScan_complete
    {n : ℕ} (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n))
    (w ctx x : BitString) (h : x ∈ pointOracleProgram A y (w, ctx)) :
    ∃ u, pointOracleScan n (charPrefix (oracleJoin A (pointOracle y)) u) w = some x := by
  obtain ⟨p, q, s, rfl, hp, hq⟩ := (mem_pointOracleProgram_iff A y w ctx x).mp h
  obtain ⟨a, ha⟩ := uApprox_complete A (p, []) s hp
  obtain ⟨b, hb⟩ := uApprox_complete A (q, pointOracleCondition y s) x hq
  let j := euclideanPointIndex y (decodeBits s)
  let u := 2 * (a + b + Nat.pair (decodeBits s) j + 1)
  have hj : Nat.pair (decodeBits s) j < u / 2 := by dsimp [u]; omega
  have hs : pointOracleSplit n (charPrefix (oracleJoin A (pointOracle y)) u)
      (p ++ q) p.length = some x := by
    unfold pointOracleSplit
    rw [evenPart_charPrefix_oracleJoin, oddPart_charPrefix_oracleJoin]
    have hp' : (p ++ q).take p.length = p := by simp
    have hq' : (p ++ q).drop p.length = q := by simp
    rw [hp', hq', ha _ (by dsimp [u]; omega), Option.bind_some,
      pointIndexInPrefix_complete y (decodeBits s) (u / 2) hj, Option.bind_some]
    exact hb _ (by dsimp [u]; omega)
  refine ⟨u, ?_⟩
  generalize heq : pointOracleScan n (charPrefix (oracleJoin A (pointOracle y)) u) (p ++ q) = o
  cases o with
  | none =>
    unfold pointOracleScan at heq
    have hno := List.findSome?_eq_none_iff.mp heq p.length
      (List.mem_range.mpr (by simp [List.length_append]))
    rw [hs] at hno
    cases hno
  | some x' =>
    unfold pointOracleScan at heq
    obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some heq
    exact congrArg some (Part.mem_unique (pointOracleSplit_sound A y u k (p ++ q) ctx x' hk) h)

private def pointOracleStringOperator (n : ℕ) (a : List ℕ × ℕ) : Option ℕ :=
  (Encodable.decode (α := BitString × BitString) a.2).bind fun q =>
    (pointOracleScan n a.1 q.1).map Encodable.encode

private theorem computable_pointOracleStringOperator (n : ℕ) :
    Computable (pointOracleStringOperator n) := by
  unfold pointOracleStringOperator
  refine (Primrec.option_bind (Primrec.decode.comp Primrec.snd) ?_).to_comp
  exact (Primrec.option_map
    ((primrec_pointOracleScan n).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd))
    (Primrec.encode.comp Primrec.snd).to₂).to₂

private theorem pointOracleStringOperator_spec
    {n : ℕ} (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) (i v : ℕ) :
    v ∈ mapToNatFun (pointOracleProgram A y) i ↔
      ∃ u, v ∈ Part.ofOption
        (pointOracleStringOperator n (charPrefix (oracleJoin A (pointOracle y)) u, i)) := by
  simp only [mapToNatFun, Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def,
    Part.mem_map_iff, pointOracleStringOperator]
  constructor
  · rintro ⟨q, hq, x, hx, rfl⟩
    obtain ⟨u, hu⟩ := pointOracleScan_complete A y q.1 q.2 x hx
    exact ⟨u, by rw [hq, Option.bind_some, hu]; rfl⟩
  · rintro ⟨u, hu⟩
    obtain ⟨q, hq, hscan⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hscan
    obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some hx
    exact ⟨q, hq, x, pointOracleSplit_sound A y u k q.1 q.2 x hk, rfl⟩

private theorem uK_pointOracle_le_add_scale (n : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) (w : BitString) (s : ℕ),
      uK (oracleJoin A (pointOracle y)) w [] ≤
        uK A w (natBits (euclideanCanonicalIndex n (euclideanPointIndex y s))) +
          uK A (natBits s) [] + c := by
  obtain ⟨c, hc⟩ := uniform_invariance
    (fun a => Part.ofOption (pointOracleStringOperator n a))
    (Computable.ofOption (computable_pointOracleStringOperator n))
  refine ⟨c, fun A y w s => ?_⟩
  let v := natBits (euclideanCanonicalIndex n (euclideanPointIndex y s))
  have hv : pointOracleCondition y (natBits s) = v := by
    simp only [pointOracleCondition, decodeBits_natBits_eq, v]
  obtain ⟨p, hp, hpLen⟩ := exists_program_of_KP_ne_top
    (KP_uniformOraclePrefix_ne_top A (natBits s) [])
  obtain ⟨q, hq, hqLen⟩ := exists_program_of_KP_ne_top
    (KP_uniformOraclePrefix_ne_top A w v)
  have hprog : produces (pointOracleProgram A y) (p ++ q) [] w :=
    (mem_pointOracleProgram_iff A y _ _ _).mpr
      ⟨p, q, natBits s, rfl, hp, hv.symm ▸ hq⟩
  have hinv := hc (oracleJoin A (pointOracle y)) (pointOracleProgram A y)
    (pointOracleProgram_isPrefixMachine A y) (pointOracleStringOperator_spec A y) w []
  have h :=
    hinv.trans (add_le_add (KP_le_programLength_of_produces hprog) (le_refl (c : ENat)))
  rw [← uK_coe] at h hpLen hqLen
  simp only [programLength] at hpLen hqLen
  simp only [programLength, List.length_append, Nat.cast_add, hpLen, hqLen] at h
  change uK (oracleJoin A (pointOracle y)) w [] ≤ uK A w v + uK A (natBits s) [] + c
  apply ENat.natCast_le_natCast.mp
  push_cast
  simpa only [add_comm (uK A (natBits s) [] : ENat) (uK A w v : ENat)] using h

/-- Lutz–Stull, arXiv:1612.00143, Lemma 5, for one fixed universal oracle
machine and with a constant uniform in the base oracle and both points. -/
theorem lutzStull_lemma5 (m n : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r t : ℕ),
      uPrecisionComplexityNat m (oracleJoin A (pointOracle y)) x r ≤
        uConditionalPrecisionComplexityNat m n A x y r t + uK A (natBits t) [] + c := by
  obtain ⟨c, hc⟩ := uK_pointOracle_le_add_scale n
  refine ⟨c, fun A x y r t => ?_⟩
  let j := euclideanPointIndex y t
  have hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius t :=
    euclideanPointIndex_spec y t
  let B := oracleJoin A (pointOracle y)
  have hfinite : uConditionalPrecisionComplexity m n A x y r t ≠ ⊤ := by
    obtain ⟨d, hd⟩ := exists_uK_oraclePrefixComplexityNat_comparison A
    have hcomp : uConditionalPrecisionComplexity m n A x y r t ≤
        euclideanConditionPrecision m n A x y r t + d :=
      iSup₂_le_iSup₂_add fun j' _ => iInf₂_le_iInf₂_add fun i _ =>
        by exact_mod_cast (hd (natBits (euclideanCanonicalIndex m i))
          (natBits (euclideanCanonicalIndex n j'))).1
    exact ne_top_of_le_ne_top
      (WithTop.add_ne_top.mpr
        ⟨euclideanConditionPrecision_finite m n A x y r t, ENat.natCast_ne_top d⟩) hcomp
  have h : uPrecisionComplexity m B x r ≤
      uConditionalPrecisionComplexity m n A x y r t + ((uK A (natBits t) [] + c : ℕ) : ENat) := by
    let Q : ℕ → ENat := fun i => (uK A (natBits (euclideanCanonicalIndex m i))
      (natBits (euclideanCanonicalIndex n j)) : ENat)
    let k := uK A (natBits t) [] + c
    have hInner : uPrecisionComplexity m B x r ≤
        (⨅ i : ℕ, ⨅ (_ : dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          Q i) + (k : ENat) := by
      unfold uPrecisionComplexity
      apply iInf₂_le_iInf₂_add
      intro i _
      dsimp only [Q]
      exact_mod_cast (show uK B (natBits (euclideanCanonicalIndex m i)) [] ≤
        uK A (natBits (euclideanCanonicalIndex m i)) (natBits (euclideanCanonicalIndex n j)) +
          k by
        have hcode := hc A y (natBits (euclideanCanonicalIndex m i)) t
        simpa only [j, k, B, add_assoc] using hcode)
    have hOuter : (⨅ i : ℕ, ⨅ (_ : dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
        Q i) ≤ uConditionalPrecisionComplexity m n A x y r t := by
      unfold uConditionalPrecisionComplexity
      exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
    exact hInner.trans (add_le_add hOuter le_rfl)
  have hnat := ENat.toNat_le_toNat h
    (WithTop.add_ne_top.mpr ⟨hfinite, ENat.natCast_ne_top _⟩)
  rw [ENat.toNat_add hfinite (ENat.natCast_ne_top _), ENat.toNat_natCast] at hnat
  exact hnat.trans_eq (Nat.add_assoc _ _ _).symm

end Kolmogorov.PointToSet
