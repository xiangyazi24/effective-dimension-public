/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Oracle.ShortestProgram
import EffectiveDimension.Euclidean.PointChainRule
import EffectiveDimension.Euclidean.PointChainUniform
import EffectiveDimension.Kakeya.FiniteConditionTransfer
import EffectiveDimension.Projections.UniformSummation

/-! # Oracle tables for finite block descriptions

Finite block descriptions for the quantifier order in Fiedler–Stull,
Proposition 38 (arXiv:2408.00889v2). The table may be fixed before
the choice of any of the random reals. Its row and entry are parameters
of a single decoder, so the complexity constants do not depend on them.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Fiedler–Stull, Proposition 38: an entire table of finite strings
can be read uniformly relative to one fixed oracle. -/
theorem exists_fiedlerStullNatTableOracle (F : ℕ → ℕ → BitString) :
    ∃ A : Set ℕ, ComputableIn {charOracle A}
      (fun p : ℕ × ℕ => F p.1 p.2) := by
  classical
  let A : Set ℕ :=
    {n | Encodable.encode
      (F (Nat.unpair (Nat.unpair n).1).1 (Nat.unpair (Nat.unpair n).1).2) =
        (Nat.unpair n).2}
  have hquery : PartrecIn {charOracle A}
      (fun q : (ℕ × ℕ) × ℕ =>
        charOracle A (Nat.pair (Nat.pair q.1.1 q.1.2) q.2)) := by
    apply PartrecIn.comp (PartrecIn.oracle _ (Set.mem_singleton _))
    exact (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)) Primrec.snd).computableIn
  have htest : ComputableIn₂ {charOracle A}
      (fun (_ : (ℕ × ℕ) × ℕ) (r : ℕ) => decide (r = 1)) :=
    (PrimrecPred.decide
      (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 1))).to₂.to_comp.computableIn₂
  have hsearch := PartrecIn.rfind (hquery.map htest).to₂
  have hdecode : PartrecIn₂ {charOracle A}
      (fun (_ : ℕ × ℕ) (k : ℕ) =>
        Part.ofOption (Encodable.decode (α := BitString) k)) :=
    (Computable.ofOption (Computable.decode.comp Computable.snd)).partrecIn.to₂
  refine ⟨A, PartrecIn.of_eq_tot (hsearch.bind hdecode) ?_⟩
  intro p
  refine Part.mem_bind_iff.mpr ⟨Encodable.encode (F p.1 p.2), ?_, ?_⟩
  · apply Nat.mem_rfind.mpr
    constructor
    · simp [charOracle, A, Nat.unpair_pair]
    · intro m hm
      have hne : Encodable.encode (F p.1 p.2) ≠ m := Nat.ne_of_gt hm
      simp [charOracle, A, Nat.unpair_pair, hne]
  · rw [Encodable.encodek]
    simp

/-- Fiedler–Stull, Proposition 38: the table may equivalently have
finite words as its entry addresses. -/
theorem exists_fiedlerStullWordTableOracle (F : ℕ → BitString → BitString) :
    ∃ A : Set ℕ, ComputableIn {charOracle A}
      (fun p : ℕ × BitString => F p.1 p.2) := by
  let G : ℕ → ℕ → BitString := fun j n =>
    F j ((Encodable.decode (α := BitString) n).getD [])
  obtain ⟨A, hG⟩ := exists_fiedlerStullNatTableOracle G
  have harg : Computable (fun p : ℕ × BitString =>
      (p.1, Encodable.encode p.2)) :=
    Computable.fst.pair (Computable.encode.comp Computable.snd)
  refine ⟨A, (hG.comp harg.computableIn).of_eq ?_⟩
  intro p
  simp [G, Encodable.encodek]

/-- Fiedler–Stull, Proposition 38: an operation computable in the base
oracle costs one uniform constant in transforming prefix descriptions. -/
theorem fiedlerStull_oracle_output_map_le (A : Set ℕ)
    (F : BitString → BitString) (hF : ComputableIn {charOracle A} F) :
    ∃ c : ℕ, ∀ x y,
      oraclePrefixComplexityNat A (F x) y ≤ oraclePrefixComplexityNat A x y + c := by
  obtain ⟨c, hc⟩ := oracle_partial_map_le A
    (fun p : BitString × BitString => Part.some (F p.1))
    (hF.comp ComputableIn.fst).partrecIn
  refine ⟨c, fun x y => hc x y (F x) ?_⟩
  simp

/-- Fiedler–Stull, Proposition 38: the same transformation of a literal
word has a description costing its length and logarithmic overhead. -/
theorem fiedlerStull_table_literal_bound (A : Set ℕ)
    (F : BitString → BitString) (hF : ComputableIn {charOracle A} F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : BitString,
      (oracleComplexity A (F w) : ℝ) ≤
        (w.length : ℝ) + 2 * Real.logb 2 ((w.length : ℝ) + 1) + D := by
  obtain ⟨c, hc⟩ := fiedlerStull_oracle_output_map_le A F hF
  obtain ⟨d, hd⟩ := oracleComplexity_le_length_add_log A
  refine ⟨(c : ℝ) + max 0 d, by positivity, ?_⟩
  intro w
  have hm : (oracleComplexity A (F w) : ℝ) ≤
      (oracleComplexity A w : ℝ) + (c : ℝ) := by
    exact_mod_cast hc w []
  linarith only [hm, hd w, le_max_right 0 d]

/-- Fiedler–Stull, Proposition 38: the operation indexed by a short
natural-number row may act on an existing description. Only a logarithmic
cost is paid for the row, with one constant for the entire table. -/
theorem fiedlerStull_word_table_map_bound (A : Set ℕ)
    (F : ℕ → BitString → BitString)
    (hF : ComputableIn {charOracle A} (fun p : ℕ × BitString => F p.1 p.2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : ℕ) (w : BitString),
      (oracleComplexity A (F j w) : ℝ) ≤
        (oracleComplexity A w : ℝ) + 2 * Real.logb 2 ((j : ℝ) + 2) + D := by
  let G : List BitString → BitString := fun ws =>
    F (decodeBits (ws.getD 0 [])) (ws.getD 1 [])
  have hzero : Primrec (fun ws : List BitString => ws.getD 0 []) :=
    (Primrec.list_getD ([] : BitString)).comp Primrec.id (Primrec.const 0)
  have hone : Primrec (fun ws : List BitString => ws.getD 1 []) :=
    (Primrec.list_getD ([] : BitString)).comp Primrec.id (Primrec.const 1)
  have harg : Computable (fun ws : List BitString =>
      (decodeBits (ws.getD 0 []), ws.getD 1 [])) :=
    (decodeBits_computable.comp hzero.to_comp).pair hone.to_comp
  have hG : ComputableIn {charOracle A} G :=
    hF.comp harg.computableIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 2
    (fun ws => Part.some (G ws)) hG.partrecIn
  obtain ⟨d, hd⟩ := oracleNatComplexity_log_bound A
  refine ⟨(c : ℝ) + max 0 d, by positivity, ?_⟩
  intro j w
  have hm : F j w ∈ Part.some (G [natBits j, w]) := by
    simp [G, natBits]
  have hcost := hc [natBits j, w] (F j w) rfl hm
  have hcost' : (oracleComplexity A (F j w) : ℝ) ≤
      (oracleNatComplexity A j : ℝ) + (oracleComplexity A w : ℝ) + (c : ℝ) := by
    exact_mod_cast (show oracleComplexity A (F j w) ≤
      oracleNatComplexity A j + oracleComplexity A w + c from by
        simpa [oracleNatComplexity] using hcost)
  have hlog : Real.logb 2 ((j : ℝ) + 1) ≤ Real.logb 2 ((j : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  linarith only [hcost', hd j, hlog, le_max_right 0 d]

/-- Fiedler–Stull, Proposition 38: a finite family of cardinality at most
`2^k`, in row `j` of one fixed oracle table, has descriptions of length
`k` plus logarithmic overhead in the row and length. -/
theorem fiedlerStull_nat_table_bound (A : Set ℕ)
    (F : ℕ → ℕ → BitString)
    (hF : ComputableIn {charOracle A} (fun p : ℕ × ℕ => F p.1 p.2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j k i : ℕ, i < 2 ^ k →
      (oracleComplexity A (F j i) : ℝ) ≤
        (k : ℝ) + 2 * Real.logb 2 ((j : ℝ) + 2) +
          2 * Real.logb 2 ((k : ℝ) + 2) + D := by
  let G : ℕ → BitString → BitString := fun j w => F j (decodeBits w)
  have harg : Computable (fun p : ℕ × BitString =>
      (p.1, decodeBits p.2)) :=
    Computable.fst.pair (decodeBits_computable.comp Computable.snd)
  have hG : ComputableIn {charOracle A} (fun p : ℕ × BitString => G p.1 p.2) :=
    hF.comp harg.computableIn
  obtain ⟨c, hc, hmap⟩ := fiedlerStull_word_table_map_bound A G hG
  obtain ⟨d, hd⟩ := oracleComplexity_le_length_add_log A
  refine ⟨c + max 0 d, by positivity, ?_⟩
  intro j k i hi
  have hlen : (natBits i).length ≤ k := by
    rw [natBits, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hi
  have hlen' : ((natBits i).length : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hlen
  have hlog : Real.logb 2 (((natBits i).length : ℝ) + 1) ≤
      Real.logb 2 ((k : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hm := hmap j (natBits i)
  have hEq : G j (natBits i) = F j i := by simp [G, natBits]
  rw [hEq] at hm
  linarith only [hm, hd (natBits i), hlen', hlog, le_max_right 0 d]


/-- The source-direction joint grid pays for the finite source information
and the direction information conditional on the fixed source oracle. -/
private theorem fs38_sourceDirection_payment (A : Set ℕ) (x : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (v : PlanePoint) (r : ℕ),
      pinnedDistancePrecisionProfile A x r +
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (pairCode (rationalEuclideanVectorCode 2 (realDyadicGrid x r))
          (rationalEuclideanVectorCode 2 (realDyadicGrid v r))) : ℝ) +
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨P, cP, hP, hcP, hPo⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_lower 2 2 (by decide) (by decide) A x
  obtain ⟨cJ, hJ⟩ := euclideanPointChain_uniform 2 2 (by decide) (by decide) A
  obtain ⟨cG, hG⟩ := euclideanAppend_coarseGridCode_equiv A 2 2
  let E : ℝ := 2 * Real.logb 2 (Real.logb 2 (‖x‖ + 2) + 1)
  let D : ℝ := P + 22 + cP + |E| + |cJ| + |cG|
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro v r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hp := hPo v r
  have hj := (hJ v x r).2
  have hg := (hG v x r).1
  have hdCoef : P + 22 ≤ D := by
    dsimp only [D]
    linarith only [hcP, abs_nonneg E, abs_nonneg cJ, abs_nonneg cG]
  have hdConst : cP + E + cJ + cG ≤ D := by
    dsimp only [D]
    linarith only [hP, le_abs_self E, le_abs_self cJ, le_abs_self cG]
  have hdLog := mul_le_mul_of_nonneg_right hdCoef hL
  change _ + _ ≤ _ + 18 * L + E + cJ at hj
  change _ ≤ _ + P * L + cP at hp
  change _ ≤ _ + 4 * L + cG at hg
  change (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) +
    _ ≤ _ + D * L + D
  linarith only [hp, hj, hg, hdLog, hdConst]

/-- Dropping the scalar coordinate of the projection-direction grid and
pairing the remaining direction with the source is a fixed output map. -/
private theorem fs38_projection_grid_map (A : Set ℕ) :
    ∃ c : ℕ, ∀ (x v : PlanePoint) (r : ℕ),
      oracleComplexity A
        (pairCode (rationalEuclideanVectorCode 2 (realDyadicGrid x r))
          (rationalEuclideanVectorCode 2 (realDyadicGrid v r))) ≤
      oracleComplexity A
        (pairCode (rationalEuclideanVectorCode 3
          (realDyadicGrid (stullProjectionConditionPoint x v) r))
          (rationalEuclideanVectorCode 2 (realDyadicGrid x r))) + c := by
  let f : BitString → BitString := fun s =>
    pairCode (decodeSecond s)
      (decodeSecond (rationalEuclideanSplitCode 1 2 (decodeFirst s)))
  have hSplitC : Computable (fun s : BitString =>
      rationalEuclideanSplitCode 1 2 (decodeFirst s)) :=
    (rationalEuclideanSplitCode_computable 1 2).comp decodeFirst_computable
  have hV : Computable (fun s : BitString =>
      decodeSecond (rationalEuclideanSplitCode 1 2 (decodeFirst s))) :=
    decodeSecond_computable.comp hSplitC
  have hf : Computable f := by
    unfold f
    exact Computable₂.comp (pairCode_computable : Computable₂ pairCode)
      decodeSecond_computable hV
  obtain ⟨cM, hM⟩ := oracle_output_map_le A f hf
  refine ⟨cM, ?_⟩
  intro x v r
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid x r)
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid v r)
  let W := rationalEuclideanVectorCode 3
    (realDyadicGrid (stullProjectionConditionPoint x v) r)
  have hsplit : rationalEuclideanSplitCode 1 2 W =
      pairCode (rationalEuclideanVectorCode 1
        (realDyadicGrid (euclideanOne (projectionScalar v x)) r)) V := by
    dsimp only [W, stullProjectionConditionPoint, V]
    rw [realDyadicGrid_append]
    exact rationalEuclideanSplitCode_vector 1 2 _ _
  have hfEq : f (pairCode W X) = pairCode X V := by
    simp only [f, decodeFirst_pairCode, decodeSecond_pairCode, hsplit]
  change oracleComplexity A (pairCode X V) ≤ oracleComplexity A (pairCode W X) + cM
  simpa only [hfEq, oracleComplexity] using hM (pairCode W X) []

/-- The source-direction joint grid has a description through the
projection-direction grid and the conditional source description. -/
private theorem fs38_projection_grid_payment (A : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x v : PlanePoint) (r : ℕ),
      (oracleComplexity A
        (pairCode (rationalEuclideanVectorCode 2 (realDyadicGrid x r))
          (rationalEuclideanVectorCode 2 (realDyadicGrid v r))) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) A
        (stullProjectionConditionPoint x v) (dyadicRadius r) : ℝ) +
        stullProjectionConditionalInformation A x v r +
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨cT, hT⟩ := oracle_string_chain_quantitative A
  obtain ⟨cW, hW⟩ := oracle_coarseGridCode_le_euclideanPrecisionComplexity A 3
  obtain ⟨cC, hC⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv 2 3 (by decide) (by decide) A
  obtain ⟨cM, hM⟩ := fs38_projection_grid_map A
  let D : ℝ := 12 + |cT| + |cW| + |cC| + (cM : ℝ)
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro x v r
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid x r)
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid v r)
  let z := stullProjectionConditionPoint x v
  let W := rationalEuclideanVectorCode 3 (realDyadicGrid z r)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hm : (oracleComplexity A (pairCode X V) : ℝ) ≤
      (oracleComplexity A (pairCode W X) : ℝ) + (cM : ℝ) := by
    exact_mod_cast hM x v r
  have ht := (hT W X).1
  have hw := hW z r
  change (oracleComplexity A W : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 3) A z (dyadicRadius r) : ℝ) +
      4 * L + cW at hw
  have hc := (hC x z r).2
  change (oraclePrefixComplexityNat A X W : ℝ) ≤
    stullProjectionConditionalInformation A x v r + 8 * L + cC at hc
  have hdCoef : 12 ≤ D := by
    dsimp only [D]
    linarith only [abs_nonneg cT, abs_nonneg cW, abs_nonneg cC, Nat.cast_nonneg (α := ℝ) cM]
  have hdConst : cT + cW + cC + (cM : ℝ) ≤ D := by
    dsimp only [D]
    linarith only [le_abs_self cT, le_abs_self cW, le_abs_self cC]
  have hdLog := mul_le_mul_of_nonneg_right hdCoef hL
  change (oracleComplexity A (pairCode X V) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 3) A z (dyadicRadius r) : ℝ) +
      stullProjectionConditionalInformation A x v r + D * L + D
  linarith only [hm, ht, hw, hc, hdLog, hdConst]

/-- Fiedler–Stull, Proposition 38: the information in a source point
and in the direction relative to that point must be paid for by the
projection-direction pair and the conditional reconstruction cost.
The logarithmic constant is uniform over directions for each fixed
source and oracle. -/
theorem fiedlerStull_projection_joint_payment (A : Set ℕ) (x : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (v : PlanePoint) (r : ℕ),
      pinnedDistancePrecisionProfile A x r +
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) v (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 3) A
        (stullProjectionConditionPoint x v) (dyadicRadius r) : ℝ) +
        stullProjectionConditionalInformation A x v r +
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨P, hP, hsrc⟩ := fs38_sourceDirection_payment A x
  obtain ⟨Q, hQ, hproj⟩ := fs38_projection_grid_payment A
  refine ⟨P+Q, by positivity, fun v r => ?_⟩
  linarith only [hsrc v r, hproj x v r]

end Kolmogorov.PointToSet
