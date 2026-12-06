/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Line.AdvisedPointChain
import EffectiveDimension.Line.AdviceInformation
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Line.AdvisedPrecisionSymmetry

/-!
# Finite-string advice and a pointwise information cap

For a fixed oracle, a shortest conditional description between dyadic
grid codes supplies a finite condition whose effect on all coarser
precision complexities is controlled by a logarithmic error.

Reference: Lutz–Stull (2020), Lemma 3.3 and Observation 3.4.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private noncomputable def capGridCode {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n)) (t : ℕ) : BitString :=
  rationalEuclideanVectorCode n (realDyadicGrid p t)

private theorem capGridCode_coarse {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n))
    {s r : ℕ} (hsr : s ≤ r) :
    rationalCoarseGridCode n (capGridCode p r) s =
      capGridCode p s := by
  unfold capGridCode
  rw [rationalCoarseGridCode_vector,
    rationalDyadicGrid_realDyadicGrid p hsr]

private theorem capGridCode_plain_coarse_cost
    (n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ s r : ℕ, s ≤ r →
      (oracleComplexity A (capGridCode p s) : ℝ) ≤
        (oracleComplexity A (capGridCode p r) : ℝ) +
          2 * Real.logb 2 ((s : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ :=
    oracle_precision_parameter_cost A
      (fun z : BitString × ℕ => rationalCoarseGridCode n z.1 z.2)
      (rationalCoarseGridCode_computable n)
  refine ⟨c, ?_⟩
  intro s r hsr
  have h := hc (capGridCode p r) s
  rw [capGridCode_coarse p hsr] at h
  exact h

private theorem capGridCode_conditional_coarse_cost
    (n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ (σ : BitString) (s r : ℕ), s ≤ r →
      (oraclePrefixComplexityNat A (capGridCode p s) σ : ℝ) ≤
        (oraclePrefixComplexityNat A (capGridCode p r) σ : ℝ) +
          2 * Real.logb 2 ((s : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ :=
    oracle_precision_parameter_conditional_cost A
      (fun z : BitString × ℕ => rationalCoarseGridCode n z.1 z.2)
      (rationalCoarseGridCode_computable n)
  refine ⟨c, ?_⟩
  intro σ s r hsr
  have h := hc (capGridCode p r) σ s
  rw [capGridCode_coarse p hsr] at h
  exact h

private noncomputable def capNextGridCode (n : ℕ)
    (a : Fin (refinementAdviceBound n + 1))
    (z : BitString × ℕ) : BitString :=
  rationalCoarseGridCode n
    (rationalConditionalRefinementCode n z.1 z.2 a.val) (z.2 + 1)

private theorem capNextGridCode_computable (n : ℕ)
    (a : Fin (refinementAdviceBound n + 1)) :
    Computable (capNextGridCode n a) := by
  have hargs :
      Computable (fun z : BitString × ℕ => ((z.1, z.2), a.val)) :=
    (Computable.fst.pair Computable.snd).pair (Computable.const a.val)
  have hrefinement :
      Computable (fun z : BitString × ℕ =>
        rationalConditionalRefinementCode n z.1 z.2 a.val) := by
    have h := (rationalConditionalRefinementCode_computable n).comp hargs
    exact h
  have hsuccessor : Computable (fun z : BitString × ℕ => z.2 + 1) := by
    have hsnd : Computable (fun z : BitString × ℕ => z.2) := Computable.snd
    have h := Primrec.succ.to_comp.comp hsnd
    exact h
  have hcode := (rationalCoarseGridCode_computable n).comp
    (hrefinement.pair hsuccessor)
  exact hcode

private theorem capGridCode_next_cost
    (n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ t : ℕ,
      (oracleComplexity A (capGridCode p (t + 1)) : ℝ) ≤
        (oracleComplexity A (capGridCode p t) : ℝ) +
          2 * Real.logb 2 ((t : ℝ) + 1) + c := by
  let : Nonempty (Fin (refinementAdviceBound n + 1)) :=
    ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  obtain ⟨c, hc⟩ := oracle_precision_parameter_finite_cost A
    (fun a : Fin (refinementAdviceBound n + 1) =>
      capNextGridCode n a)
    (capNextGridCode_computable n)
  refine ⟨c, ?_⟩
  intro t
  obtain ⟨a, ha, hrefinement⟩ :=
    rationalConditionalRefinementCode_exists p t
  let j : Fin (refinementAdviceBound n + 1) :=
    ⟨a, Nat.lt_succ_of_lt ha⟩
  have hshift : t + 1 ≤ t + dyadicGridShift n := by
    unfold dyadicGridShift
    omega
  have hnext :
      capNextGridCode n j (capGridCode p t, t) =
        capGridCode p (t + 1) := by
    dsimp only [capNextGridCode, j]
    rw [show rationalConditionalRefinementCode n (capGridCode p t) t a =
        capGridCode p (t + dyadicGridShift n) from hrefinement]
    exact capGridCode_coarse p hshift
  have h := hc j (capGridCode p t) t
  rw [hnext] at h
  exact h

private noncomputable def capPairGridCode (n : ℕ) (z : BitString × ℕ) :
    BitString :=
  pairCode (rationalCoarseGridCode n z.1 z.2) z.1

private theorem capPairGridCode_computable (n : ℕ) :
    Computable (capPairGridCode n) := by
  have hfirst := rationalCoarseGridCode_computable n
  have hpair : Computable (fun z : BitString × ℕ =>
      (rationalCoarseGridCode n z.1 z.2, z.1)) :=
    hfirst.pair Computable.fst
  have h := pairCode_computable.comp hpair
  exact h

private theorem capGridCode_pair_cost
    (n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ s r : ℕ, s ≤ r →
      (oracleComplexity A
          (pairCode (capGridCode p s) (capGridCode p r)) : ℝ) ≤
        (oracleComplexity A (capGridCode p r) : ℝ) +
          2 * Real.logb 2 ((s : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ :=
    oracle_precision_parameter_cost A
      (capPairGridCode n) (capPairGridCode_computable n)
  refine ⟨c, ?_⟩
  intro s r hsr
  have h := hc (capGridCode p r) s
  have hp : capPairGridCode n (capGridCode p r, s) =
      pairCode (capGridCode p s) (capGridCode p r) := by
    simp only [capPairGridCode, capGridCode_coarse p hsr]
  rw [hp] at h
  exact h

private theorem capGridCode_self_cost (A : Set ℕ) :
    ∃ c : ℝ, ∀ u : BitString,
      (oraclePrefixComplexityNat A u u : ℝ) ≤ c := by
  let F : BitString × BitString →. BitString :=
    fun sa => Part.some sa.2
  have hF : PartrecIn {charOracle A} F := by
    have h : Computable (fun sa : BitString × BitString => sa.2) :=
      Computable.snd
    exact h.partrecIn
  obtain ⟨cmap, hmap⟩ := oracle_partial_map_le A F hF
  obtain ⟨clit, hlit⟩ := oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨(cmap : ℝ) + clit, ?_⟩
  intro u
  have hu : u ∈ F ([], u) := Part.mem_some u
  have hmapNat :
      oraclePrefixComplexityNat A u u ≤
        oraclePrefixComplexityNat A [] u + cmap :=
    hmap [] u u hu
  have hmapReal :
      (oraclePrefixComplexityNat A u u : ℝ) ≤
        (oraclePrefixComplexityNat A [] u : ℝ) + (cmap : ℝ) := by
    exact_mod_cast hmapNat
  have hlitReal :
      (oraclePrefixComplexityNat A [] u : ℝ) ≤ clit := by
    have h := hlit ([] : BitString) u
    simpa using h
  linarith only [hmapReal, hlitReal]

private theorem capGridCode_conditional_from_fine
    (n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ s r : ℕ, s ≤ r →
      (oraclePrefixComplexityNat A
        (capGridCode p s) (capGridCode p r) : ℝ) ≤
        2 * Real.logb 2 ((s : ℝ) + 1) + c := by
  obtain ⟨cgrid, hgrid⟩ :=
    capGridCode_conditional_coarse_cost n A p
  obtain ⟨cself, hself⟩ := capGridCode_self_cost A
  refine ⟨cgrid + cself, ?_⟩
  intro s r hsr
  have hg := hgrid (capGridCode p r) s r hsr
  have hs := hself (capGridCode p r)
  linarith only [hg, hs]

private theorem capLog_monotone {s r : ℕ} (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have hs : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith

private theorem capLog_two_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by have := Nat.cast_nonneg (α := ℝ) r; linarith)

private theorem capLog_linear (M : ℝ) (hM : 0 < M)
    (k r : ℕ)
    (hcost : (k : ℝ) + 1 ≤ M * ((r : ℝ) + 2)) :
    Real.logb 2 ((k : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) + |Real.logb 2 M| := by
  have hle :
      Real.logb 2 ((k : ℝ) + 1) ≤
        Real.logb 2 (M * ((r : ℝ) + 2)) :=
    Real.logb_le_logb_of_le (by norm_num)
      (by positivity) hcost
  have hmne : M ≠ 0 := ne_of_gt hM
  have hrne : ((r : ℝ) + 2) ≠ 0 := by positivity
  rw [Real.logb_mul hmne hrne] at hle
  linarith only [hle, le_abs_self (Real.logb 2 M)]



private theorem capGridCode_shortest_length_difference
    (n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ s r : ℕ, s ≤ r →
      ((shortestConditionalProgram A
          (capGridCode p s) (capGridCode p r)).length : ℝ) ≤
        (oracleComplexity A (capGridCode p r) : ℝ) -
          (oracleComplexity A (capGridCode p s) : ℝ) +
        2 * Real.logb 2
          ((oracleComplexity A (capGridCode p s) : ℝ) + 1) +
        2 * Real.logb 2 ((s : ℝ) + 1) + c := by
  obtain ⟨cchain, hchain⟩ := oracle_string_chain_in_context A
  obtain ⟨cpair, hpair⟩ := capGridCode_pair_cost n A p
  have hfirst : Computable
      (fun u : BitString => pairCode ([] : BitString) u) := by
    have hargs : Computable
        (fun u : BitString => (([] : BitString), u)) :=
      (Computable.const []).pair Computable.id
    have h := pairCode_computable.comp hargs
    exact h
  obtain ⟨ccond, hcond⟩ :=
    oracle_condition_map_le A
      (fun u : BitString => pairCode [] u) hfirst
  refine ⟨cchain + cpair + (ccond : ℝ), ?_⟩
  intro s r hsr
  let w : BitString := capGridCode p s
  let x : BitString := capGridCode p r
  have hlower :
      (oracleComplexity A w : ℝ) +
        (oraclePrefixComplexityNat A x (pairCode [] w) : ℝ) ≤
        (oracleComplexity A (pairCode w x) : ℝ) +
        2 * Real.logb 2 ((oracleComplexity A w : ℝ) + 1) +
          cchain := by
    simpa only [oracleComplexity] using
      (hchain ([] : BitString) w x).2
  have hcondNat :
      oraclePrefixComplexityNat A x w ≤
        oraclePrefixComplexityNat A x (pairCode [] w) + ccond :=
    hcond x w
  have hcondReal :
      (oraclePrefixComplexityNat A x w : ℝ) ≤
        (oraclePrefixComplexityNat A x (pairCode [] w) : ℝ) +
          (ccond : ℝ) := by
    exact_mod_cast hcondNat
  have hpairReal :
      (oracleComplexity A (pairCode w x) : ℝ) ≤
        (oracleComplexity A x : ℝ) +
          2 * Real.logb 2 ((s : ℝ) + 1) + cpair :=
    hpair s r hsr
  have hlen :
      ((shortestConditionalProgram A w x).length : ℝ) =
        (oraclePrefixComplexityNat A x w : ℝ) := by
    exact_mod_cast shortestConditionalProgram_length A w x
  change
    ((shortestConditionalProgram A w x).length : ℝ) ≤
      (oracleComplexity A x : ℝ) -
        (oracleComplexity A w : ℝ) +
      2 * Real.logb 2 ((oracleComplexity A w : ℝ) + 1) +
      2 * Real.logb 2 ((s : ℝ) + 1) +
        (cchain + cpair + (ccond : ℝ))
  rw [hlen]
  linarith only [hlower, hcondReal, hpairReal]

private theorem capGridCode_shortest_length_log
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ s r : ℕ, s ≤ r →
      ((shortestConditionalProgram A
          (capGridCode p s) (capGridCode p r)).length : ℝ) ≤
        (oracleComplexity A (capGridCode p r) : ℝ) -
          (oracleComplexity A (capGridCode p s) : ℝ) +
        4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := capGridCode_shortest_length_difference n A p
  obtain ⟨M, hM, hlinear⟩ :=
    advisedGridCode_complexity_linear_at_point n hn A p
  refine ⟨c + 2 * |Real.logb 2 M|, ?_⟩
  intro s r hsr
  have hcost :
      (oracleComplexity A (capGridCode p s) : ℝ) + 1 ≤
        M * ((s : ℝ) + 2) := by
    simpa only [oracleComplexity, capGridCode] using
      hlinear ([] : BitString) s
  have hscale : M * ((s : ℝ) + 2) ≤
      M * ((r : ℝ) + 2) := by
    apply mul_le_mul_of_nonneg_left _ hM.le
    have hsrReal : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
    linarith
  have hlogCode :
      Real.logb 2 ((oracleComplexity A
        (capGridCode p s) : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) +
          |Real.logb 2 M| :=
    capLog_linear M hM _ r (hcost.trans hscale)
  have hlogScale := capLog_monotone hsr
  have hlen := hc s r hsr
  linarith only [hlen, hlogCode, hlogScale]

private theorem capGridCode_shortest_logarithms
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ s t r : ℕ, s ≤ r → t ≤ r →
      2 * Real.logb 2
        (((shortestConditionalProgram A
          (capGridCode p s) (capGridCode p r)).length : ℝ) + 1) +
      2 * Real.logb 2
        ((oracleComplexity A (capGridCode p t) : ℝ) + 1) ≤
          4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨M, hM, hlinear⟩ :=
    advisedGridCode_complexity_linear_at_point n hn A p
  obtain ⟨cignore, hignore⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  let M' : ℝ := M + (cignore : ℝ) + 1
  have hM' : 0 < M' := by dsimp [M']; positivity
  refine ⟨2 * |Real.logb 2 M'| + 2 * |Real.logb 2 M|, ?_⟩
  intro s t r hsr htr
  let w : BitString := capGridCode p s
  let x : BitString := capGridCode p r
  have hignoreNat :
      oraclePrefixComplexityNat A x w ≤
        oracleComplexity A x + cignore := by
    simpa only [oracleComplexity] using hignore x w
  have hlengthNat :
      (shortestConditionalProgram A w x).length ≤
        oracleComplexity A x + cignore := by
    rw [shortestConditionalProgram_length]
    exact hignoreNat
  have hlengthReal :
      ((shortestConditionalProgram A w x).length : ℝ) ≤
        (oracleComplexity A x : ℝ) + (cignore : ℝ) := by
    exact_mod_cast hlengthNat
  have hlinear_r :
      (oracleComplexity A x : ℝ) + 1 ≤ M * ((r : ℝ) + 2) := by
    simpa only [oracleComplexity, x, capGridCode] using
      hlinear ([] : BitString) r
  have hrScale : 1 ≤ ((r : ℝ) + 2) := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hlengthBound :
      ((shortestConditionalProgram A w x).length : ℝ) + 1 ≤
        M' * ((r : ℝ) + 2) := by
    dsimp [M']
    have hfac :
        (cignore : ℝ) ≤ ((cignore : ℝ) + 1) * ((r : ℝ) + 2) := by
      have hc : (0 : ℝ) ≤ (cignore : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (cignore : ℝ) + 1 by positivity)
        (sub_nonneg.mpr hrScale)]
    nlinarith only [hlengthReal, hlinear_r, hfac]
  have hlinear_t :
      (oracleComplexity A (capGridCode p t) : ℝ) + 1 ≤
        M * ((t : ℝ) + 2) := by
    simpa only [oracleComplexity, capGridCode] using
      hlinear ([] : BitString) t
  have hscale : M * ((t : ℝ) + 2) ≤
      M * ((r : ℝ) + 2) := by
    apply mul_le_mul_of_nonneg_left _ hM.le
    have htrReal : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
    linarith
  have hlogLen :
      Real.logb 2 (((shortestConditionalProgram A w x).length : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) +
          |Real.logb 2 M'| :=
    capLog_linear M' hM' _ r hlengthBound
  have hlogCode :
      Real.logb 2 ((oracleComplexity A
        (capGridCode p t) : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) +
          |Real.logb 2 M| :=
    capLog_linear M hM _ r (hlinear_t.trans hscale)
  change
    2 * Real.logb 2
      (((shortestConditionalProgram A w x).length : ℝ) + 1) +
    2 * Real.logb 2 ((oracleComplexity A (capGridCode p t) : ℝ) + 1) ≤
      4 * Real.logb 2 ((r : ℝ) + 2) +
        (2 * |Real.logb 2 M'| + 2 * |Real.logb 2 M|)
  linarith only [hlogLen, hlogCode]


private theorem capGridCode_information_below
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ t s r : ℕ, t ≤ s → s ≤ r →
      (oracleComplexity A (capGridCode p t) : ℝ) ≤
        (oraclePrefixComplexityNat A (capGridCode p t)
          (shortestConditionalProgram A
            (capGridCode p s) (capGridCode p r)) : ℝ) +
          6 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cpres, hpres⟩ :=
    shortestConditionalProgram_preserves_information A
  obtain ⟨cdec, hdec⟩ :=
    capGridCode_conditional_from_fine n A p
  obtain ⟨clog, hlog⟩ :=
    capGridCode_shortest_logarithms n hn A p
  refine ⟨cpres + cdec + clog, ?_⟩
  intro t s r hts hsr
  let w : BitString := capGridCode p s
  let x : BitString := capGridCode p r
  let y : BitString := capGridCode p t
  let σ : BitString := shortestConditionalProgram A w x
  have hp := hpres w x y
  have hlen : σ.length =
      oraclePrefixComplexityNat A x w :=
    shortestConditionalProgram_length A w x
  have hPreserve :
      (oracleComplexity A y : ℝ) ≤
        (oraclePrefixComplexityNat A y σ : ℝ) +
          (oraclePrefixComplexityNat A y w : ℝ) +
        2 * Real.logb 2 ((σ.length : ℝ) + 1) +
        2 * Real.logb 2 ((oracleComplexity A y : ℝ) + 1) +
          cpres := by
    simpa only [σ, hlen] using hp
  have hDecode :
      (oraclePrefixComplexityNat A y w : ℝ) ≤
        2 * Real.logb 2 ((t : ℝ) + 1) + cdec :=
    hdec t s hts
  have hLogs :
      2 * Real.logb 2 ((σ.length : ℝ) + 1) +
        2 * Real.logb 2 ((oracleComplexity A y : ℝ) + 1) ≤
          4 * Real.logb 2 ((r : ℝ) + 2) + clog :=
    hlog s t r hsr (hts.trans hsr)
  have hScale := capLog_monotone (hts.trans hsr)
  change (oracleComplexity A y : ℝ) ≤
    (oraclePrefixComplexityNat A y σ : ℝ) +
      6 * Real.logb 2 ((r : ℝ) + 2) +
        (cpres + cdec + clog)
  linarith only [hPreserve, hDecode, hLogs, hScale]

private theorem capGridCode_information_above
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ s t r : ℕ, s ≤ t → t ≤ r →
      (oracleComplexity A (capGridCode p s) : ℝ) ≤
        (oraclePrefixComplexityNat A (capGridCode p t)
          (shortestConditionalProgram A
            (capGridCode p s) (capGridCode p r)) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨csmall, hsmall⟩ :=
    capGridCode_information_below n hn A p
  obtain ⟨ccoarse, hcoarse⟩ :=
    capGridCode_conditional_coarse_cost n A p
  refine ⟨csmall + ccoarse, ?_⟩
  intro s t r hst htr
  let σ : BitString :=
    shortestConditionalProgram A (capGridCode p s) (capGridCode p r)
  have hSmall :
      (oracleComplexity A (capGridCode p s) : ℝ) ≤
        (oraclePrefixComplexityNat A (capGridCode p s) σ : ℝ) +
        6 * Real.logb 2 ((r : ℝ) + 2) + csmall :=
    hsmall s s r le_rfl (hst.trans htr)
  have hCoarse :
      (oraclePrefixComplexityNat A (capGridCode p s) σ : ℝ) ≤
        (oraclePrefixComplexityNat A (capGridCode p t) σ : ℝ) +
        2 * Real.logb 2 ((s : ℝ) + 1) + ccoarse :=
    hcoarse σ s t hst
  have hScale := capLog_monotone (hst.trans htr)
  change
    (oracleComplexity A (capGridCode p s) : ℝ) ≤
      (oraclePrefixComplexityNat A (capGridCode p t) σ : ℝ) +
        8 * Real.logb 2 ((r : ℝ) + 2) + (csmall + ccoarse)
  linarith only [hSmall, hCoarse, hScale]

private theorem capGridCode_information_upper
    (n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ s t r : ℕ, s ≤ r → t ≤ r →
      (oraclePrefixComplexityNat A (capGridCode p t)
          (shortestConditionalProgram A
            (capGridCode p s) (capGridCode p r)) : ℝ) ≤
        (oracleComplexity A (capGridCode p s) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨ccap, hcap⟩ :=
    shortestConditionalProgram_caps_information A
  obtain ⟨cdec, hdec⟩ :=
    capGridCode_conditional_from_fine n A p
  refine ⟨(ccap : ℝ) + cdec, ?_⟩
  intro s t r _hsr htr
  let w : BitString := capGridCode p s
  let x : BitString := capGridCode p r
  let y : BitString := capGridCode p t
  have hCapNat :
      oraclePrefixComplexityNat A y
          (shortestConditionalProgram A w x) ≤
        oracleComplexity A w +
          oraclePrefixComplexityNat A y x + ccap :=
    hcap w x y
  have hCapReal :
      (oraclePrefixComplexityNat A y
          (shortestConditionalProgram A w x) : ℝ) ≤
        (oracleComplexity A w : ℝ) +
          (oraclePrefixComplexityNat A y x : ℝ) +
            (ccap : ℝ) := by
    exact_mod_cast hCapNat
  have hDec :
      (oraclePrefixComplexityNat A y x : ℝ) ≤
        2 * Real.logb 2 ((t : ℝ) + 1) + cdec :=
    hdec t r htr
  have hScale := capLog_monotone htr
  change
    (oraclePrefixComplexityNat A y
        (shortestConditionalProgram A w x) : ℝ) ≤
      (oracleComplexity A w : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 2) +
          ((ccap : ℝ) + cdec)
  linarith only [hCapReal, hDec, hScale]

private theorem capGridCode_information_ignore
    (A : Set ℕ) :
    ∃ c : ℝ, ∀ (u σ : BitString),
      (oraclePrefixComplexityNat A u σ : ℝ) ≤
        (oracleComplexity A u : ℝ) + c := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  refine ⟨(c : ℝ), ?_⟩
  intro u σ
  have hnat :
      oraclePrefixComplexityNat A u σ ≤
        oracleComplexity A u + c := by
    simpa only [oracleComplexity] using hc u σ
  exact_mod_cast hnat

private theorem capGridCode_threshold
    (H : ℕ → ℝ) (η : ℝ)
    (r : ℕ) (hr : η * (r : ℝ) < H r) :
    ∃ s : ℕ, s ≤ r ∧ η * (r : ℝ) ≤ H s ∧
      (s = 0 ∨ H (s - 1) < η * (r : ℝ)) := by
  classical
  let Q : ℕ → Prop :=
    fun t => t ≤ r ∧ η * (r : ℝ) ≤ H t
  let : DecidablePred Q := Classical.decPred Q
  have hex : ∃ t : ℕ, Q t :=
    ⟨r, le_rfl, hr.le⟩
  let s : ℕ := Nat.find hex
  have hs : Q s := Nat.find_spec hex
  refine ⟨s, hs.1, hs.2, ?_⟩
  by_cases hz : s = 0
  · exact Or.inl hz
  · right
    have hpos : 0 < s := Nat.pos_of_ne_zero hz
    have hnot : ¬ Q (s - 1) := by
      intro h
      have hle : s ≤ s - 1 := Nat.find_min' hex h
      omega
    have hle : s - 1 ≤ r := by omega
    have hnotlower : ¬ η * (r : ℝ) ≤ H (s - 1) := by
      intro h
      exact hnot ⟨hle, h⟩
    exact lt_of_not_ge hnotlower


/-- The first dyadic grid scale reaching a prescribed information
level. Lutz–Stull (2020), Lemma 3.3. -/
private noncomputable def capGridCode_thresholdIndex
    (H : ℕ → ℝ) (η : ℝ) (r : ℕ)
    (hr : η * (r : ℝ) < H r) : ℕ := by
  classical
  exact Nat.find (show ∃ t : ℕ,
    t ≤ r ∧ η * (r : ℝ) ≤ H t from ⟨r, le_rfl, hr.le⟩)

private theorem capGridCode_thresholdIndex_spec
    (H : ℕ → ℝ) (η : ℝ) (r : ℕ)
    (hr : η * (r : ℝ) < H r) :
    let s := capGridCode_thresholdIndex H η r hr
    s ≤ r ∧ η * (r : ℝ) ≤ H s ∧
      (s = 0 ∨ H (s - 1) < η * (r : ℝ)) := by
  classical
  let Q : ℕ → Prop := fun t => t ≤ r ∧ η * (r : ℝ) ≤ H t
  have hex : ∃ t : ℕ, Q t := ⟨r, le_rfl, hr.le⟩
  let s : ℕ := capGridCode_thresholdIndex H η r hr
  have hfind : s = Nat.find hex := by
    dsimp [s, capGridCode_thresholdIndex]
  have hs : Q s := by
    rw [hfind]
    exact Nat.find_spec hex
  dsimp only
  refine ⟨hs.1, hs.2, ?_⟩
  by_cases hz : s = 0
  · exact Or.inl hz
  · right
    have hpos : 0 < s := Nat.pos_of_ne_zero hz
    have hnot : ¬ Q (s - 1) := by
      intro h
      have hle : s ≤ s - 1 := by
        rw [hfind] at h ⊢
        exact Nat.find_min' hex h
      omega
    have hle : s - 1 ≤ r := by omega
    have hnotlower : ¬ η * (r : ℝ) ≤ H (s - 1) := by
      intro h
      exact hnot ⟨hle, h⟩
    exact lt_of_not_ge hnotlower

/-- The threshold cap advice is empty below the prescribed
information level and otherwise is a shortest conditional program
for the first threshold-crossing grid relative to the fine grid.
All oracle computations use the same oracle A.
Lutz–Stull (2020), Lemma 3.3 and Observation 3.4. -/
noncomputable def advisedCapAdvice
    (n : ℕ) (_hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) (η : ℝ) (r : ℕ) : BitString :=
  let H : ℕ → ℝ :=
    fun t => (oracleComplexity A (capGridCode p t) : ℝ)
  if h : H r ≤ η * (r : ℝ) then []
  else shortestConditionalProgram A
    (capGridCode p
      (capGridCode_thresholdIndex H η r (lt_of_not_ge h)))
    (capGridCode p r)

private theorem capGridCode_threshold_overshoot
    (n : ℕ) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ (η : ℝ), 0 ≤ η →
      ∀ (r s : ℕ), s ≤ r →
      η * (r : ℝ) ≤
        (oracleComplexity A (capGridCode p s) : ℝ) →
      (s = 0 ∨
        (oracleComplexity A (capGridCode p (s - 1)) : ℝ) <
          η * (r : ℝ)) →
      (oracleComplexity A (capGridCode p s) : ℝ) ≤
        η * (r : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cnext, hnext⟩ :=
    capGridCode_next_cost n A p
  let H0 : ℝ := oracleComplexity A (capGridCode p 0)
  refine ⟨|cnext| + H0, ?_⟩
  intro η hη r s hsr hthreshold hfirst
  have hlog0 := capLog_two_nonneg r
  have hηr : 0 ≤ η * (r : ℝ) :=
    mul_nonneg hη (Nat.cast_nonneg r)
  rcases hfirst with hs | hs
  · subst s
    dsimp [H0]
    linarith only [hηr, hlog0, abs_nonneg cnext]
  · have hne : s ≠ 0 := by
      intro hz
      subst s
      have hbad :
          (oracleComplexity A (capGridCode p 0) : ℝ) <
            η * (r : ℝ) := by
        simpa using hs
      exact (not_lt_of_ge hthreshold) hbad
    have hpos : 0 < s := Nat.pos_of_ne_zero hne
    have hpred : s - 1 + 1 = s := by omega
    have hstep := hnext (s - 1)
    rw [hpred] at hstep
    have hlog := capLog_monotone (by omega : s - 1 ≤ r)
    have h0 : 0 ≤ H0 := Nat.cast_nonneg _
    linarith only [hstep, hs, hlog, le_abs_self cnext, h0]


private theorem capGridCode_profile
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
      ((advisedCapAdvice n hn A p η r).length : ℝ) ≤
        max 0 ((oracleComplexity A (capGridCode p r) : ℝ) -
          η * r) + C * Real.logb 2 ((r : ℝ) + 2) + C ∧
      ∀ t : ℕ, t ≤ r →
        |(oraclePrefixComplexityNat A (capGridCode p t)
          (advisedCapAdvice n hn A p η r) : ℝ) -
          min (η * r) (oracleComplexity A (capGridCode p t) : ℝ)| ≤
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cCoarse, hCoarse⟩ :=
    capGridCode_plain_coarse_cost n A p
  obtain ⟨cSmall, hSmall⟩ :=
    capGridCode_information_below n hn A p
  obtain ⟨cLarge, hLarge⟩ :=
    capGridCode_information_above n hn A p
  obtain ⟨cCap, hCap⟩ :=
    capGridCode_information_upper n A p
  obtain ⟨cThreshold, hThreshold⟩ :=
    capGridCode_threshold_overshoot n A p
  obtain ⟨cLength, hLength⟩ :=
    capGridCode_shortest_length_log n hn A p
  obtain ⟨cIgnore, hIgnore⟩ :=
    capGridCode_information_ignore A
  let B : ℝ := 100 + |cCoarse| + |cSmall| + |cLarge| +
    |cCap| + |cThreshold| + |cLength| + |cIgnore|
  let C : ℝ := 8 * B
  have hBpos : 0 ≤ B := by dsimp [B]; positivity
  have hB8 : 8 ≤ B := by
    dsimp [B]
    nlinarith [abs_nonneg cCoarse, abs_nonneg cSmall,
      abs_nonneg cLarge, abs_nonneg cCap,
      abs_nonneg cThreshold, abs_nonneg cLength,
      abs_nonneg cIgnore]
  have hconstants :
      cCoarse ≤ B ∧ cSmall ≤ B ∧ cLarge ≤ B ∧
      cCap ≤ B ∧ cThreshold ≤ B ∧
      cLength ≤ B ∧ cIgnore ≤ B := by
    dsimp [B]
    constructor
    · nlinarith [le_abs_self cCoarse, abs_nonneg cSmall,
        abs_nonneg cLarge, abs_nonneg cCap, abs_nonneg cThreshold,
        abs_nonneg cLength, abs_nonneg cIgnore]
    constructor
    · nlinarith [le_abs_self cSmall, abs_nonneg cCoarse,
        abs_nonneg cLarge, abs_nonneg cCap, abs_nonneg cThreshold,
        abs_nonneg cLength, abs_nonneg cIgnore]
    constructor
    · nlinarith [le_abs_self cLarge, abs_nonneg cCoarse,
        abs_nonneg cSmall, abs_nonneg cCap, abs_nonneg cThreshold,
        abs_nonneg cLength, abs_nonneg cIgnore]
    constructor
    · nlinarith [le_abs_self cCap, abs_nonneg cCoarse,
        abs_nonneg cSmall, abs_nonneg cLarge, abs_nonneg cThreshold,
        abs_nonneg cLength, abs_nonneg cIgnore]
    constructor
    · nlinarith [le_abs_self cThreshold, abs_nonneg cCoarse,
        abs_nonneg cSmall, abs_nonneg cLarge, abs_nonneg cCap,
        abs_nonneg cLength, abs_nonneg cIgnore]
    constructor
    · nlinarith [le_abs_self cLength, abs_nonneg cCoarse,
        abs_nonneg cSmall, abs_nonneg cLarge, abs_nonneg cCap,
        abs_nonneg cThreshold, abs_nonneg cIgnore]
    · nlinarith [le_abs_self cIgnore, abs_nonneg cCoarse,
        abs_nonneg cSmall, abs_nonneg cLarge, abs_nonneg cCap,
        abs_nonneg cThreshold, abs_nonneg cLength]
  obtain ⟨hCoarseB, hSmallB, hLargeB,
    hCapB, hThresholdB, hLengthB, hIgnoreB⟩ := hconstants
  refine ⟨C, ?_⟩
  intro η hη r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let D : ℝ := B * L + B
  have hL : 0 ≤ L := capLog_two_nonneg r
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hDlen : D ≤ C * L + C := by
    dsimp [D, C]
    nlinarith [mul_nonneg hBpos hL]
  have hDthree : 3 * D ≤ C * L + C := by
    dsimp [D, C]
    nlinarith [mul_nonneg hBpos hL]
  have herror (k c : ℝ) (hk : k ≤ B) (hc : c ≤ B) :
      k * L + c ≤ D := by
    dsimp [D]
    exact add_le_add (mul_le_mul_of_nonneg_right hk hL) hc
  have hcoarseError : 2 * L + cCoarse ≤ D :=
    herror 2 cCoarse (by linarith only [hB8]) hCoarseB
  have hsmallError : 6 * L + cSmall ≤ D :=
    herror 6 cSmall (by linarith only [hB8]) hSmallB
  have hlargeError : 8 * L + cLarge ≤ D :=
    herror 8 cLarge hB8 hLargeB
  have hcapError : 2 * L + cCap ≤ D :=
    herror 2 cCap (by linarith only [hB8]) hCapB
  have hthresholdError : 2 * L + cThreshold ≤ D :=
    herror 2 cThreshold (by linarith only [hB8]) hThresholdB
  have hlengthError : 4 * L + cLength ≤ D :=
    herror 4 cLength (by linarith only [hB8]) hLengthB
  have hignoreError : cIgnore ≤ D := by
    linarith only [hIgnoreB, mul_nonneg hBpos hL]
  let H : ℕ → ℝ :=
    fun t => (oracleComplexity A (capGridCode p t) : ℝ)
  by_cases hsmall : H r ≤ η * (r : ℝ)
  · have hAdvice :
        advisedCapAdvice n hn A p η r = ([] : BitString) := by
      simp [advisedCapAdvice, H, hsmall]
    constructor
    · rw [hAdvice]
      have hmax : 0 ≤ max 0 (H r - η * (r : ℝ)) :=
        le_max_left _ _
      have hC : 0 ≤ C * L + C := by
        have := hDlen
        linarith only [hD, this]
      simpa [H, L] using
        (show (0 : ℝ) ≤
          max 0 (H r - η * (r : ℝ)) + C * L + C by
            linarith only [hmax, hC])
    · intro t htr
      rw [hAdvice]
      have hcost := hCoarse t r htr
      have hlog := capLog_monotone htr
      have hsmallReal :
          (oracleComplexity A (capGridCode p r) : ℝ) ≤
            η * (r : ℝ) := hsmall
      have hHt : H t ≤ η * (r : ℝ) + D := by
        change (oracleComplexity A (capGridCode p t) : ℝ) ≤
          η * (r : ℝ) + D
        linarith only [hcost, hlog, hsmallReal, hcoarseError]
      have hminLower : H t - D ≤ min (η * (r : ℝ)) (H t) := by
        apply le_min
        · linarith only [hHt]
        · linarith only [hD]
      have hminUpper : min (η * (r : ℝ)) (H t) ≤ H t :=
        min_le_right _ _
      change |H t - min (η * (r : ℝ)) (H t)| ≤
        C * L + C
      apply abs_le.mpr
      constructor
      · linarith only [hminUpper, hDthree, hD]
      · linarith only [hminLower, hDthree]
  · have hbig : η * (r : ℝ) < H r := lt_of_not_ge hsmall
    let s : ℕ := capGridCode_thresholdIndex H η r hbig
    obtain ⟨hsr, hthreshold, hfirst⟩ :=
      capGridCode_thresholdIndex_spec H η r hbig
    let σ : BitString :=
      shortestConditionalProgram A (capGridCode p s) (capGridCode p r)
    have hAdvice : advisedCapAdvice n hn A p η r = σ := by
      simp [advisedCapAdvice, H, s, σ, hsmall]
    have hsup0 :
        H s ≤ η * (r : ℝ) + 2 * L + cThreshold := by
      have h := hThreshold η hη r s hsr hthreshold hfirst
      simpa only [H, L] using h
    have hsup : H s ≤ η * (r : ℝ) + D := by
      linarith only [hsup0, hthresholdError]
    have hlen0 :
        (σ.length : ℝ) ≤ H r - H s + 4 * L + cLength := by
      have h := hLength s r hsr
      simpa only [H, σ, L] using h
    have hlen : (σ.length : ℝ) ≤ H r - η * (r : ℝ) + D := by
      linarith only [hlen0, hthreshold, hlengthError]
    constructor
    · rw [hAdvice]
      have hmax :
          H r - η * (r : ℝ) ≤ max 0 (H r - η * (r : ℝ)) :=
        le_max_right _ _
      change (σ.length : ℝ) ≤
        max 0 (H r - η * (r : ℝ)) + C * L + C
      linarith only [hlen, hmax, hDlen]
    · intro t htr
      rw [hAdvice]
      let K : ℝ :=
        (oraclePrefixComplexityNat A (capGridCode p t) σ : ℝ)
      have hKupper : K ≤ H t + D := by
        have h := hIgnore (capGridCode p t) σ
        dsimp [K, H]
        linarith only [h, hignoreError]
      by_cases hts : t ≤ s
      · have hsmall0 :
            H t ≤ K + 6 * L + cSmall := by
          have h := hSmall t s r hts hsr
          simpa only [H, K, σ, L] using h
        have hsmallLower : H t ≤ K + D := by
          linarith only [hsmall0, hsmallError]
        have hcoarse0 :
            H t ≤ H s + 2 * Real.logb 2 ((t : ℝ) + 1) +
              cCoarse :=
          hCoarse t s hts
        have hlog := capLog_monotone (hts.trans hsr)
        have hcoarseB : H t ≤ H s + D := by
          linarith only [hcoarse0, hlog, hcoarseError]
        have hHt : H t ≤ η * (r : ℝ) + 2 * D := by
          linarith only [hcoarseB, hsup]
        have hminLower :
            H t - 2 * D ≤ min (η * (r : ℝ)) (H t) := by
          apply le_min
          · linarith only [hHt]
          · linarith only [hD]
        have hminUpper :
            min (η * (r : ℝ)) (H t) ≤ H t :=
          min_le_right _ _
        change |K - min (η * (r : ℝ)) (H t)| ≤
          C * L + C
        apply abs_le.mpr
        constructor
        · linarith only [hsmallLower, hminUpper, hDthree]
        · linarith only [hKupper, hminLower, hDthree]
      · have hst : s ≤ t := by omega
        have hlarge0 : H s ≤ K + 8 * L + cLarge := by
          have h := hLarge s t r hst htr
          simpa only [H, K, σ, L] using h
        have hKlower : η * (r : ℝ) ≤ K + D := by
          linarith only [hlarge0, hthreshold, hlargeError]
        have hcap0 : K ≤ H s + 2 * L + cCap := by
          have h := hCap s t r hsr htr
          simpa only [H, K, σ, L] using h
        have hKcapped : K ≤ η * (r : ℝ) + 2 * D := by
          linarith only [hcap0, hcapError, hsup]
        have hcoarse0 :
            H s ≤ H t +
              2 * Real.logb 2 ((s : ℝ) + 1) + cCoarse :=
          hCoarse s t hst
        have hlog := capLog_monotone (hst.trans htr)
        have hHlower : η * (r : ℝ) ≤ H t + D := by
          linarith only [hcoarse0, hthreshold, hlog, hcoarseError]
        have hminLower :
            η * (r : ℝ) - D ≤ min (η * (r : ℝ)) (H t) := by
          apply le_min
          · linarith only [hD]
          · linarith only [hHlower]
        have hminUpper :
            min (η * (r : ℝ)) (H t) ≤ η * (r : ℝ) :=
          min_le_left _ _
        change |K - min (η * (r : ℝ)) (H t)| ≤
          C * L + C
        apply abs_le.mpr
        constructor
        · linarith only [hKlower, hminUpper, hDthree]
        · linarith only [hKcapped, hminLower, hDthree]


private theorem capLog_two_mono {s r : ℕ} (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have hsrReal : (s : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hsr
  linarith

private theorem cap_min_stability (a b c : ℝ) :
    |min a b - min a c| ≤ |b - c| := by
  have h := abs_min_sub_min_le_max a b a c
  have hmax : max (0 : ℝ) |b - c| = |b - c| :=
    max_eq_right (abs_nonneg (b - c))
  simpa only [sub_self, abs_zero, hmax] using h

private theorem cap_max_stability (a b c : ℝ) :
    |max a b - max a c| ≤ |b - c| := by
  have h := abs_max_sub_max_le_max a b a c
  have hmax : max (0 : ℝ) |b - c| = |b - c| :=
    max_eq_right (abs_nonneg (b - c))
  simpa only [sub_self, abs_zero, hmax] using h

/-- The threshold-selected advice satisfies the length and
pointwise cap estimates at every dyadic precision, for the same
advice string in both inequalities. Lutz–Stull (2020),
Lemma 3.3 and Observation 3.4. -/
theorem advisedCapAdvice_profile_uniform
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
      ((advisedCapAdvice n hn A p η r).length : ℝ) ≤
          max 0 ((precisionComplexityNat (euclideanPresentation n) A p
            (dyadicRadius r) : ℝ) - η * r) +
            C * Real.logb 2 ((r : ℝ) + 2) + C ∧
      ∀ t : ℕ, t ≤ r →
        |(advisedPrecisionComplexityNat n A p t
          (advisedCapAdvice n hn A p η r) : ℝ) -
            min (η * r) (precisionComplexityNat
              (euclideanPresentation n) A p (dyadicRadius t) : ℝ)| ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cOrd, hOrd⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A n
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv n hn A
  obtain ⟨cProfile, hProfile⟩ :=
    capGridCode_profile n hn A p
  let C : ℝ := 24 + |cOrd| + |cGrid| + |cProfile|
  have hCoeffLength : |cProfile| + 4 + |cOrd| ≤ C := by
    dsimp [C]
    linarith [abs_nonneg cGrid]
  have hCoeffProfile :
      |cGrid| + |cProfile| + 4 ≤ C := by
    dsimp [C]
    linarith [abs_nonneg cOrd]
  have hConstLength : |cProfile| + |cOrd| ≤ C := by
    dsimp [C]
    linarith [abs_nonneg cGrid]
  have hConstProfile :
      |cGrid| + |cProfile| + |cOrd| ≤ C := by
    dsimp [C]
    linarith
  let P : ℕ → ℝ := fun t =>
    (precisionComplexityNat (euclideanPresentation n) A p
      (dyadicRadius t) : ℝ)
  let H : ℕ → ℝ := fun t =>
    (oracleComplexity A (capGridCode p t) : ℝ)
  let K : BitString → ℕ → ℝ := fun σ t =>
    (oraclePrefixComplexityNat A (capGridCode p t) σ : ℝ)
  let Q : BitString → ℕ → ℝ := fun σ t =>
    (advisedPrecisionComplexityNat n A p t σ : ℝ)
  have hOrdCost (t r : ℕ) (htr : t ≤ r) :
      |H t - P t| ≤
        4 * Real.logb 2 ((r : ℝ) + 2) + |cOrd| := by
    have hpoint := hOrd p t
    have hmono := capLog_two_mono htr
    have hupper : H t ≤ P t +
        4 * Real.logb 2 ((t : ℝ) + 2) + cOrd := by
      simpa only [H, P, capGridCode] using hpoint.2
    have hlower : P t ≤ H t +
        4 * Real.logb 2 ((t : ℝ) + 2) + cOrd := by
      simpa only [H, P, capGridCode] using hpoint.1
    apply abs_le.mpr
    constructor
    · linarith only [hlower, hmono, le_abs_self cOrd]
    · linarith only [hupper, hmono, le_abs_self cOrd]
  have hGridCost (σ : BitString) (t r : ℕ) (htr : t ≤ r) :
      |Q σ t - K σ t| ≤
        |cGrid| * Real.logb 2 ((r : ℝ) + 2) + |cGrid| := by
    have hpoint := hGrid σ p t
    have hmono := capLog_two_mono htr
    have hlog : 0 ≤ Real.logb 2 ((t : ℝ) + 2) :=
      capLog_two_nonneg t
    have hnonneg : 0 ≤ |cGrid| := abs_nonneg cGrid
    have hmult :
        cGrid * Real.logb 2 ((t : ℝ) + 2) + cGrid ≤
          |cGrid| * Real.logb 2 ((r : ℝ) + 2) + |cGrid| := by
      have hfirst := mul_le_mul_of_nonneg_right
        (le_abs_self cGrid) hlog
      have hsecond := mul_le_mul_of_nonneg_left hmono hnonneg
      linarith only [hfirst, hsecond, le_abs_self cGrid]
    have hupper : Q σ t ≤ K σ t +
        cGrid * Real.logb 2 ((t : ℝ) + 2) + cGrid := by
      simpa only [Q, K, capGridCode] using hpoint.1
    have hlower : K σ t ≤ Q σ t +
        cGrid * Real.logb 2 ((t : ℝ) + 2) + cGrid := by
      simpa only [Q, K, capGridCode] using hpoint.2
    apply abs_le.mpr
    constructor
    · linarith only [hlower, hmult]
    · linarith only [hupper, hmult]
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hCnonneg, ?_⟩
  intro η hη r
  let σ : BitString := advisedCapAdvice n hn A p η r
  have hlength := (hProfile η hη r).1
  have hcap := (hProfile η hη r).2
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := capLog_two_nonneg r
  have hlengthReal :
      (σ.length : ℝ) ≤
        max 0 (H r - η * (r : ℝ)) +
          cProfile * L + cProfile := by
    simpa only [H, L] using hlength
  have hOrdR : |H r - P r| ≤ 4 * L + |cOrd| := hOrdCost r r le_rfl
  have hMaxDifference :
      max 0 (H r - η * (r : ℝ)) ≤
        max 0 (P r - η * (r : ℝ)) + |H r - P r| := by
    have habs := cap_max_stability 0
      (H r - η * (r : ℝ)) (P r - η * (r : ℝ))
    have hsub :
        |(H r - η * (r : ℝ)) -
           (P r - η * (r : ℝ))| = |H r - P r| := by
      congr 1
      ring
    rw [hsub] at habs
    have hle := le_abs_self
      (max 0 (H r - η * (r : ℝ)) -
        max 0 (P r - η * (r : ℝ)))
    linarith only [habs, hle]
  have hLenBound :
      (σ.length : ℝ) ≤
        max 0 (P r - η * (r : ℝ)) +
          (|cProfile| + 4 + |cOrd|) * L +
            (|cProfile| + |cOrd|) := by
    have hprofileMultiply :=
      mul_le_mul_of_nonneg_right (le_abs_self cProfile) hL
    have hOrdNonneg : 0 ≤ |cOrd| * L := mul_nonneg (abs_nonneg cOrd) hL
    linarith only [hlengthReal, hMaxDifference, hOrdR,
      hprofileMultiply, le_abs_self cProfile, hOrdNonneg]
  constructor
  · change (σ.length : ℝ) ≤
      max 0 (P r - η * (r : ℝ)) + C * L + C
    have hCoeff := mul_le_mul_of_nonneg_right hCoeffLength hL
    linarith only [hLenBound, hCoeff, hConstLength]
  · intro t htr
    let R : ℝ := min (η * (r : ℝ)) (H t)
    let S : ℝ := min (η * (r : ℝ)) (P t)
    have hcode := hcap t htr
    have hprofile :
        |K σ t - R| ≤ cProfile * L + cProfile := by
      simpa only [K, H, R, L] using hcode
    have hProfileBound :
        |K σ t - R| ≤
          |cProfile| * L + |cProfile| := by
      have hmul :=
        mul_le_mul_of_nonneg_right (le_abs_self cProfile) hL
      linarith only [hprofile, hmul, le_abs_self cProfile]
    have hAdvised := hGridCost σ t r htr
    have hOrd := hOrdCost t r htr
    have hMin : |R - S| ≤ |H t - P t| :=
      cap_min_stability (η * (r : ℝ)) (H t) (P t)
    have hTriangle :
        |Q σ t - S| ≤
          |Q σ t - K σ t| + |K σ t - R| + |R - S| := by
      have hEq : Q σ t - S =
          (Q σ t - K σ t) + ((K σ t - R) + (R - S)) := by
        ring
      rw [hEq]
      have hfirst := abs_add_le
        (Q σ t - K σ t) ((K σ t - R) + (R - S))
      have hsecond := abs_add_le (K σ t - R) (R - S)
      linarith only [hfirst, hsecond]
    have hTotal :
        |Q σ t - S| ≤
          (|cGrid| + |cProfile| + 4) * L +
            (|cGrid| + |cProfile| + |cOrd|) := by
      have hAdvisedReal :
          |Q σ t - K σ t| ≤ |cGrid| * L + |cGrid| := hAdvised
      have hOrdReal :
          |H t - P t| ≤ 4 * L + |cOrd| := hOrd
      linarith only [hTriangle, hAdvisedReal, hProfileBound,
        hMin, hOrdReal]
    have hCoeff := mul_le_mul_of_nonneg_right hCoeffProfile hL
    have hResult :
        |Q σ t - S| ≤ C * L + C := by
      linarith only [hTotal, hCoeff, hConstProfile]
    simpa only [Q, S, P, L] using hResult

/-- The cap-advice length and pointwise bounds for one prescribed
nonnegative information cap. Lutz–Stull (2020), Lemma 3.3 and
Observation 3.4. -/
theorem advisedCapAdvice_profile
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n))
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, ∀ r : ℕ,
      ((advisedCapAdvice n hn A p η r).length : ℝ) ≤
          max 0 ((precisionComplexityNat (euclideanPresentation n) A p
            (dyadicRadius r) : ℝ) - η * r) +
            C * Real.logb 2 ((r : ℝ) + 2) + C ∧
      ∀ t : ℕ, t ≤ r →
        |(advisedPrecisionComplexityNat n A p t
          (advisedCapAdvice n hn A p η r) : ℝ) -
            min (η * r) (precisionComplexityNat
              (euclideanPresentation n) A p (dyadicRadius t) : ℝ)| ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, _hC, hUniform⟩ :=
    advisedCapAdvice_profile_uniform n hn A p
  exact ⟨C, hUniform η hη⟩

/-- For a fixed oracle and a fixed Euclidean point, finite advice
of length at most the excess precision complexity over ηr, up to
a logarithmic error, makes every precision t≤r have complexity
within logarithmic error of min(ηr,P_t).
See Lutz–Stull (2020), Lemma 3.3 and Observation 3.4. -/
theorem advisedCap_profile
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n))
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, ∀ r : ℕ, ∃ σ : BitString,
      (σ.length : ℝ) ≤
          max 0 ((precisionComplexityNat (euclideanPresentation n) A p
            (dyadicRadius r) : ℝ) - η * r) +
            C * Real.logb 2 ((r : ℝ) + 2) + C ∧
      ∀ t : ℕ, t ≤ r →
        |(advisedPrecisionComplexityNat n A p t σ : ℝ) -
            min (η * r) (precisionComplexityNat
              (euclideanPresentation n) A p (dyadicRadius t) : ℝ)| ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC⟩ := advisedCapAdvice_profile n hn A p η hη
  refine ⟨C, ?_⟩
  intro r
  refine ⟨advisedCapAdvice n hn A p η r, ?_⟩
  exact hC r


private theorem capNearbyCode_computable (n a : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalConditionalNearbyCode n z.1 z.2 a) := by
  have hargs :
      Computable (fun z : BitString × ℕ => ((z.1, z.2), a)) :=
    (Computable.fst.pair Computable.snd).pair (Computable.const a)
  have h := (rationalConditionalNearbyCode_computable n).comp hargs
  exact h

private def capProgramParameterCode (z : BitString × ℕ) : BitString :=
  pairCode z.1 (natBits z.2)

private theorem capProgramParameterCode_computable :
    Computable capProgramParameterCode := by
  have hargs : Computable (fun z : BitString × ℕ =>
      (z.1, natBits z.2)) :=
    Computable.fst.pair (natBits_computable.comp Computable.snd)
  have h := pairCode_computable.comp hargs
  exact h

/-- A rational center for the parameter point at precision r
computes its threshold advice with a self-delimiting logarithmic
description. In particular the selected shortest conditional
program has uniformly logarithmic complexity relative to every
valid condition-center code. Lutz–Stull (2020), Lemma 3.3. -/
theorem advisedCapAdvice_recoverable_uniform
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η → ∀ (r j : ℕ),
      dist ((euclideanPresentation n).ι j) p < dyadicRadius r →
      (oraclePrefixComplexityNat A
        (advisedCapAdvice n hn A p η r)
        (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  classical
  let : Nonempty (Fin (nearbyAdviceBound n + 1)) :=
    ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  obtain ⟨cNear, hNear⟩ :=
    oracle_precision_parameter_conditional_finite_cost A
      (fun a : Fin (nearbyAdviceBound n + 1) =>
        fun z : BitString × ℕ =>
          rationalConditionalNearbyCode n z.1 z.2 a.val)
      (fun a => capNearbyCode_computable n a.val)
  obtain ⟨cPair, hPair⟩ :=
    oracle_precision_parameter_conditional_cost A
      (capPairGridCode n) (capPairGridCode_computable n)
  obtain ⟨cPacked, hPacked⟩ :=
    oracle_precision_parameter_conditional_cost A
      capProgramParameterCode capProgramParameterCode_computable
  obtain ⟨cSelf, hSelf⟩ := capGridCode_self_cost A
  obtain ⟨cEmpty, hEmpty⟩ :=
    oraclePrefixComplexityNat_le_length_add_log A
  obtain ⟨cRecover, hRecover⟩ :=
    shortestConditionalProgram_recoverable A
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  obtain ⟨M, hM, hLinear⟩ :=
    advisedGridCode_complexity_linear_at_point n hn A p
  let M' : ℝ := M + (cIgnore : ℝ) + 1
  have hM' : 0 < M' := by
    dsimp [M']
    positivity
  let C : ℝ := 20 + |cNear| + |cPair| + |cPacked| +
    |cSelf| + |cEmpty| + (cRecover : ℝ) +
    2 * |Real.logb 2 M'|
  have hCpos : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro η hη r j hj
  let H : ℕ → ℝ :=
    fun t => (oracleComplexity A (capGridCode p t) : ℝ)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let z : BitString := natBits (euclideanCanonicalIndex n j)
  have hL : 0 ≤ L := capLog_two_nonneg r
  by_cases hsmall : H r ≤ η * (r : ℝ)
  · have hAdvice : advisedCapAdvice n hn A p η r = [] := by
      simp [advisedCapAdvice, H, hsmall]
    have hEmptyReal :
        (oraclePrefixComplexityNat A [] z : ℝ) ≤ cEmpty := by
      simpa using hEmpty ([] : BitString) z
    have hCempty : cEmpty ≤ C := by
      dsimp [C]
      linarith [le_abs_self cEmpty, abs_nonneg cNear,
        abs_nonneg cPair, abs_nonneg cPacked,
        abs_nonneg cSelf, abs_nonneg (Real.logb 2 M'),
        (Nat.cast_nonneg cRecover : (0 : ℝ) ≤ (cRecover : ℝ))]
    have hmul : 0 ≤ C * L := mul_nonneg hCpos hL
    change
      (oraclePrefixComplexityNat A
        (advisedCapAdvice n hn A p η r) z : ℝ) ≤ C * L + C
    rw [hAdvice]
    linarith only [hEmptyReal, hCempty, hmul]
  · have hbig : η * (r : ℝ) < H r := lt_of_not_ge hsmall
    let s : ℕ := capGridCode_thresholdIndex H η r hbig
    have hsr : s ≤ r :=
      (capGridCode_thresholdIndex_spec H η r hbig).1
    let W : BitString := capGridCode p s
    let E : BitString := capGridCode p r
    let h : ℕ := oraclePrefixComplexityNat A E W
    have hAdvice :
        advisedCapAdvice n hn A p η r =
          shortestConditionalProgram A W E := by
      simp [advisedCapAdvice, H, s, W, E, hsmall]
    let q : Fin n → ℚ :=
      ((@Encodable.decode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) j).getD 0)
    have hcenter :
        (euclideanPresentation n).ι j = rationalEuclideanPoint q :=
      euclideanPresentation_center_rationalVector n j
    have hball :
        rationalEuclideanPoint q ∈ Metric.ball p (dyadicRadius r) := by
      apply Metric.mem_ball.mpr
      rw [← hcenter]
      exact hj
    have hcode :
        z = rationalEuclideanVectorCode n q := by
      simp [z, q, euclideanCanonicalIndex,
        rationalEuclideanVectorCode, natBits]
    obtain ⟨a, ha, hnearCode⟩ :=
      rationalConditionalNearbyCode_exists p q r hball
    let joffset : Fin (nearbyAdviceBound n + 1) :=
      ⟨a, Nat.lt_succ_of_lt ha⟩
    have hNearCost :
        (oraclePrefixComplexityNat A E z : ℝ) ≤
          (oraclePrefixComplexityNat A
            (rationalEuclideanVectorCode n q) z : ℝ) +
            2 * Real.logb 2 ((r : ℝ) + 1) + cNear := by
      have hh := hNear joffset
        (rationalEuclideanVectorCode n q) z r
      change
        (oraclePrefixComplexityNat A
          (rationalConditionalNearbyCode n
            (rationalEuclideanVectorCode n q) r a) z : ℝ) ≤
          (oraclePrefixComplexityNat A
            (rationalEuclideanVectorCode n q) z : ℝ) +
            2 * Real.logb 2 ((r : ℝ) + 1) + cNear at hh
      rw [hnearCode] at hh
      exact hh
    have hSelfCost :
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode n q) z : ℝ) ≤ cSelf := by
      rw [hcode]
      exact hSelf (rationalEuclideanVectorCode n q)
    have hPairCode :
        capPairGridCode n (E, s) = pairCode W E := by
      dsimp only [capPairGridCode, E, W]
      exact congrArg
        (fun x : BitString => pairCode x (capGridCode p r))
        (capGridCode_coarse p hsr)
    have hPairCost :
        (oraclePrefixComplexityNat A (pairCode W E) z : ℝ) ≤
          (oraclePrefixComplexityNat A E z : ℝ) +
            2 * Real.logb 2 ((s : ℝ) + 1) + cPair := by
      have hh := hPair E z s
      rw [hPairCode] at hh
      exact hh
    have hPackedCost :
        (oraclePrefixComplexityNat A
          (pairCode (pairCode W E) (natBits h)) z : ℝ) ≤
          (oraclePrefixComplexityNat A (pairCode W E) z : ℝ) +
            2 * Real.logb 2 ((h : ℝ) + 1) + cPacked := by
      exact hPacked (pairCode W E) z h
    have hRecoverCost :
        (oraclePrefixComplexityNat A
          (advisedCapAdvice n hn A p η r) z : ℝ) ≤
          (oraclePrefixComplexityNat A
            (pairCode (pairCode W E) (natBits h)) z : ℝ) +
            (cRecover : ℝ) := by
      rw [hAdvice]
      have hh := hRecover W E z
      simpa only [h] using (show
        (oraclePrefixComplexityNat A
          (shortestConditionalProgram A W E) z : ℝ) ≤
        (oraclePrefixComplexityNat A
          (pairCode (pairCode W E) (natBits
            (oraclePrefixComplexityNat A E W))) z : ℝ) +
          (cRecover : ℝ) by exact_mod_cast hh)
    have hIgnoreNat :
        h ≤ oracleComplexity A E + cIgnore := by
      simpa only [h, oracleComplexity] using hIgnore E W
    have hIgnoreReal :
        (h : ℝ) ≤ (oracleComplexity A E : ℝ) +
          (cIgnore : ℝ) := by exact_mod_cast hIgnoreNat
    have hLinearReal :
        (oracleComplexity A E : ℝ) + 1 ≤
          M * ((r : ℝ) + 2) := by
      simpa only [E, capGridCode, oracleComplexity] using
        hLinear ([] : BitString) r
    have hscale : 1 ≤ ((r : ℝ) + 2) := by
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    have hIgnoreScale :
        (cIgnore : ℝ) ≤
          ((cIgnore : ℝ) + 1) * ((r : ℝ) + 2) := by
      have hc : (0 : ℝ) ≤ (cIgnore : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg
        (show (0 : ℝ) ≤ (cIgnore : ℝ) + 1 by positivity)
        (sub_nonneg.mpr hscale)]
    have hLinearH :
        (h : ℝ) + 1 ≤ M' * ((r : ℝ) + 2) := by
      dsimp only [M']
      nlinarith only [hIgnoreReal, hLinearReal, hIgnoreScale]
    have hLogH :
        Real.logb 2 ((h : ℝ) + 1) ≤
          L + |Real.logb 2 M'| := by
      simpa only [L] using capLog_linear M' hM' h r hLinearH
    have hLogS :
        Real.logb 2 ((s : ℝ) + 1) ≤ L := by
      simpa only [L] using capLog_monotone hsr
    have hLogR :
        Real.logb 2 ((r : ℝ) + 1) ≤ L := by
      simpa only [L] using capLog_monotone (le_refl r)
    have hLogs :
        2 * Real.logb 2 ((r : ℝ) + 1) +
        2 * Real.logb 2 ((s : ℝ) + 1) +
        2 * Real.logb 2 ((h : ℝ) + 1) ≤
          6 * L + 2 * |Real.logb 2 M'| := by
      linarith only [hLogH, hLogS, hLogR]
    have hCoeff : 6 ≤ C := by
      dsimp [C]
      linarith [abs_nonneg cNear, abs_nonneg cPair,
        abs_nonneg cPacked, abs_nonneg cSelf, abs_nonneg cEmpty,
        abs_nonneg (Real.logb 2 M'),
        (Nat.cast_nonneg cRecover : (0 : ℝ) ≤ (cRecover : ℝ))]
    have hConstant :
        cNear + cPair + cPacked + cSelf +
            (cRecover : ℝ) + 2 * |Real.logb 2 M'| ≤ C := by
      dsimp [C]
      linarith [le_abs_self cNear, le_abs_self cPair,
        le_abs_self cPacked, le_abs_self cSelf,
        abs_nonneg cEmpty]
    have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
    change
      (oraclePrefixComplexityNat A
        (advisedCapAdvice n hn A p η r) z : ℝ) ≤ C * L + C
    linarith only [hNearCost, hSelfCost, hPairCost, hPackedCost,
      hRecoverCost, hLogs, hScaled, hConstant]



/-- The logarithmic condition-center recovery bound for threshold advice
at a prescribed information cap. Lutz–Stull (2020), Lemma 3.3. -/
theorem advisedCapAdvice_recoverable
    (n : ℕ) (hn : 0 < n) (A : Set ℕ)
    (p : EuclideanSpace ℝ (Fin n))
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, ∀ (r j : ℕ),
      dist ((euclideanPresentation n).ι j) p < dyadicRadius r →
      (oraclePrefixComplexityNat A
        (advisedCapAdvice n hn A p η r)
        (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, _hC, hUniform⟩ :=
    advisedCapAdvice_recoverable_uniform n hn A p
  exact ⟨C, hUniform η hη⟩

private theorem capNaturalOverhead
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ B : ℕ, x ≤ (B : ℝ) ∧ (B : ℝ) ≤ x + 1 := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt x
  let Q : ℕ → Prop := fun B => x ≤ (B : ℝ)
  have hex : ∃ B : ℕ, Q B := ⟨k, hk.le⟩
  let B : ℕ := Nat.find hex
  have hB : x ≤ (B : ℝ) := Nat.find_spec hex
  refine ⟨B, hB, ?_⟩
  by_cases hz : B = 0
  · rw [hz] at hB ⊢
    simp only [Nat.cast_zero] at hB ⊢
    linarith only [hx, hB]
  · have hp : B - 1 + 1 = B := by omega
    have hnot : ¬ Q (B - 1) := by
      intro hb
      have hle : B ≤ B - 1 := Nat.find_min' hex hb
      omega
    have hlt : ((B - 1 : ℕ) : ℝ) < x := lt_of_not_ge hnot
    have hcast : ((B - 1 : ℕ) : ℝ) + 1 = (B : ℝ) := by
      exact_mod_cast hp
    linarith only [hlt, hcast]

private theorem capAdvisedConditionalMinimum
    (m n : ℕ) (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (t j : ℕ) (σ : BitString) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) y < dyadicRadius t ∧
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i'))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat)) =
      (oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) y < dyadicRadius t ∧
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) = k
  let i₀ := euclideanPointIndex y t
  have hi₀ :
      dist ((euclideanPresentation m).ι i₀) y < dyadicRadius t :=
    euclideanPointIndex_spec y t
  have hP : ∃ k : ℕ, P k := by
    refine ⟨oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex m i₀))
      (pairCode (natBits (euclideanCanonicalIndex n j)) σ),
      i₀, hi₀, rfl⟩
  let k₀ := Nat.find hP
  obtain ⟨i, hi, hk⟩ : P k₀ := Nat.find_spec hP
  have hleast (i' : ℕ)
      (hi' : dist ((euclideanPresentation m).ι i') y < dyadicRadius t) :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i'))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) := by
    rw [hk]
    exact Nat.find_min' hP ⟨i', hi', rfl⟩
  refine ⟨i, hi, ?_⟩
  apply le_antisymm
  · exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  · apply le_iInf
    intro i'
    apply le_iInf
    intro hi'
    exact_mod_cast hleast i' hi'

/-- The threshold advice does not reduce the conditional precision
complexity of any output point by more than a logarithmic amount,
uniformly in the output point and its precision. The same finite
condition string is used as in the pointwise cap profile.
Lutz–Stull (2020), Lemma 3.3, conditional preservation. -/
theorem advisedCap_condition_preservation_uniform
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η →
        ∀ (y : EuclideanSpace ℝ (Fin m)) (t r : ℕ),
      (conditionalPrecisionComplexityNat m n hm hn A y p t r : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat m n hm hn
          A y p t r (advisedCapAdvice n hn A p η r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  classical
  obtain ⟨cAdvice, _hAdviceNonneg, hAdvice⟩ :=
    advisedCapAdvice_recoverable_uniform n hn A p
  obtain ⟨cRecover, hRecover⟩ := oracle_recover_advice A
  let C : ℝ := |cAdvice| + (cRecover : ℝ) + 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro η hη y t r
  let σ : BitString := advisedCapAdvice n hn A p η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  let E : ℝ := |cAdvice| * L + |cAdvice|
  have hL : 0 ≤ L := capLog_two_nonneg r
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨B, hBE, hBupper⟩ := capNaturalOverhead E hE
  have hAdviceBound (j : ℕ)
      (hj : dist ((euclideanPresentation n).ι j) p < dyadicRadius r) :
      oraclePrefixComplexityNat A σ
        (natBits (euclideanCanonicalIndex n j)) ≤ B := by
    have hAdviceReal :
        (oraclePrefixComplexityNat A σ
          (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
            cAdvice * L + cAdvice := by
      simpa only [σ, L] using hAdvice η hη r j hj
    have hScale :=
      mul_le_mul_of_nonneg_right (le_abs_self cAdvice) hL
    have hBound :
        cAdvice * L + cAdvice ≤ E := by
      dsimp [E]
      linarith only [hScale, le_abs_self cAdvice]
    have hCast :
        (oraclePrefixComplexityNat A σ
          (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤
            (B : ℝ) := by
      linarith only [hAdviceReal, hBound, hBE]
    exact_mod_cast hCast
  have hCost (j i : ℕ)
      (hj : dist ((euclideanPresentation n).ι j) p < dyadicRadius r) :
      oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) +
            (B + cRecover) := by
    have h := hRecover σ
      (natBits (euclideanCanonicalIndex m i))
      (natBits (euclideanCanonicalIndex n j))
    have hB := hAdviceBound j hj
    change
      oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (natBits (euclideanCanonicalIndex n j)) ≤
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) +
            (B + cRecover)
    omega
  have hENat :
      conditionalPrecisionComplexity m n hm hn A y p t r ≤
        advisedConditionalPrecisionComplexity m n hm hn A y p t r σ +
          ((B + cRecover : ℕ) : ENat) := by
    unfold conditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨i, hi, hmin⟩ :=
      capAdvisedConditionalMinimum m n A y t j σ
    have hpointNat :=
      hCost j i hj
    have hpoint :
        (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat) ≤
          (oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i))
            (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat) +
            ((B + cRecover : ℕ) : ENat) := by
      exact_mod_cast hpointNat
    calc
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i')
          (euclideanCanonicalIndex n j) : ENat)) ≤
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) : ENat) :=
            iInf_le_of_le i (iInf_le_of_le hi le_rfl)
      _ ≤
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat) +
          ((B + cRecover : ℕ) : ENat) := hpoint
      _ ≤ advisedConditionalPrecisionComplexity
          m n hm hn A y p t r σ + ((B + cRecover : ℕ) : ENat) := by
        apply add_le_add ?_ le_rfl
        rw [← hmin]
        unfold advisedConditionalPrecisionComplexity
        exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  have hsumFinite :
      advisedConditionalPrecisionComplexity m n hm hn A y p t r σ +
          ((B + cRecover : ℕ) : ENat) ≠ ⊤ := by
    simp [advisedConditionalPrecisionComplexity_finite
      m n hm hn A y p t r σ]
  have hNat :
      conditionalPrecisionComplexityNat m n hm hn A y p t r ≤
        advisedConditionalPrecisionComplexityNat m n hm hn
          A y p t r σ + B + cRecover := by
    unfold conditionalPrecisionComplexityNat
      advisedConditionalPrecisionComplexityNat
    calc
      (conditionalPrecisionComplexity m n hm hn A y p t r).toNat ≤
        (advisedConditionalPrecisionComplexity m n hm hn A y p t r σ +
          ((B + cRecover : ℕ) : ENat)).toNat :=
        ENat.toNat_le_toNat hENat hsumFinite
      _ =
        (advisedConditionalPrecisionComplexity
          m n hm hn A y p t r σ).toNat + B + cRecover := by
        rw [ENat.toNat_add
          (advisedConditionalPrecisionComplexity_finite
            m n hm hn A y p t r σ)
          (ENat.natCast_ne_top (B + cRecover))]
        simp only [ENat.toNat_natCast]
        omega
  have hNatReal :
      (conditionalPrecisionComplexityNat m n hm hn A y p t r : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ : ℝ) +
          (B : ℝ) + (cRecover : ℝ) := by
    exact_mod_cast hNat
  have hCoeff : |cAdvice| ≤ C := by
    dsimp [C]
    have hc : (0 : ℝ) ≤ (cRecover : ℝ) := Nat.cast_nonneg _
    linarith
  have hConst : |cAdvice| + (cRecover : ℝ) + 1 ≤ C := by
    dsimp [C]
    linarith
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  change
    (conditionalPrecisionComplexityNat m n hm hn A y p t r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat m n hm hn A y p t r σ : ℝ) +
        C * L + C
  dsimp only [E] at hBupper
  linarith only [hNatReal, hBupper, hScaled, hConst]
/-- The conditional information preservation of cap advice at a
prescribed threshold. Lutz–Stull (2020), Lemma 3.3. -/
theorem advisedCap_condition_preservation
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (p : EuclideanSpace ℝ (Fin n))
    (η : ℝ) (hη : 0 ≤ η) :
    ∃ C : ℝ, ∀ (y : EuclideanSpace ℝ (Fin m)) (t r : ℕ),
      (conditionalPrecisionComplexityNat m n hm hn A y p t r : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat m n hm hn
          A y p t r (advisedCapAdvice n hn A p η r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, _hC, hUniform⟩ :=
    advisedCap_condition_preservation_uniform m n hm hn A p
  exact ⟨C, hUniform η hη⟩


end Kolmogorov.PointToSet
