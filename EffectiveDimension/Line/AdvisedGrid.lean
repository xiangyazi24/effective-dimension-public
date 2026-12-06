/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.AdvisedComplexity
import EffectiveDimension.Euclidean.PointChainTheorem

/-!
# Uniform finite-advice comparisons with Euclidean dyadic grid codes

All complexities use one fixed oracle and a finite condition string.
Dyadic rational grids are compared with precision descriptions and
maximum-over-condition descriptions without constants depending on
the condition string.

See Lutz–Stull (2020), Section 2, and the finite-precision coding
lemmas used in Section 3; Lutz–Lutz (2018), Theorem 3 and Appendix A.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private theorem advisedPrecisionComplexityNat_le_of_center
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d))
    (r : ℕ) (σ : BitString) (i : ℕ)
    (hi : dist ((euclideanPresentation d).ι i) z < dyadicRadius r) :
    advisedPrecisionComplexityNat d A z r σ ≤
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex d i)) σ := by
  have hle :
      advisedPrecisionComplexity d A z r σ ≤
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ : ENat) := by
    unfold advisedPrecisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  unfold advisedPrecisionComplexityNat
  exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans_eq
    (ENat.toNat_natCast _)

private theorem advisedPrecisionComplexityNat_attained
    (d : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin d))
    (r : ℕ) (σ : BitString) :
    ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
      advisedPrecisionComplexityNat d A z r σ =
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ := by
  classical
  let S : Set ℕ :=
    {k | ∃ i : ℕ,
      dist ((euclideanPresentation d).ι i) z < dyadicRadius r ∧
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ = k}
  let i₀ : ℕ := euclideanPointIndex z r
  have hi₀ :
      dist ((euclideanPresentation d).ι i₀) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  have hS : S.Nonempty := by
    refine ⟨_, i₀, hi₀, rfl⟩
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := S) hS
  have hleast (j : ℕ)
      (hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius r) :
      oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ ≤
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d j)) σ := by
    rw [hmin]
    exact Nat.sInf_le ⟨j, hj, rfl⟩
  have hvalue :
      advisedPrecisionComplexity d A z r σ =
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex d i)) σ : ENat) := by
    apply le_antisymm
    · unfold advisedPrecisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    · unfold advisedPrecisionComplexity
      refine le_iInf fun j => le_iInf fun hj => ?_
      exact_mod_cast hleast j hj
  refine ⟨i, hi, ?_⟩
  change (advisedPrecisionComplexity d A z r σ).toNat =
    oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex d i)) σ
  rw [hvalue]
  rfl

private theorem canonical_rationalVectorCode
    (d : ℕ) (p : Fin d → ℚ) :
    natBits (euclideanCanonicalIndex d
        (decodeBits (rationalEuclideanVectorCode d p))) =
      rationalEuclideanVectorCode d p := by
  rw [euclideanCanonicalIndex_rationalVectorCode]
  simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]

private theorem grid_precision_log_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by have := Nat.cast_nonneg (α := ℝ) r; linarith)

/-- A finite refinement of the coarse dyadic grid controls advised
precision complexity, uniformly in the advice condition.
See Lutz–Stull (2020), Section 2, and Lutz–Lutz (2018), Theorem 3. -/
private theorem advisedPrecisionComplexityNat_le_gridCode
    (d : ℕ) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      (advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode d (realDyadicGrid z r)) σ : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := oracle_advice_cost_conditional A
    (rationalConditionalRefinementCode d)
    (rationalConditionalRefinementCode_computable d)
    (refinementAdviceBound d)
  refine ⟨c, ?_⟩
  intro σ z r
  let U := rationalEuclideanVectorCode d (realDyadicGrid z r)
  let V := rationalEuclideanVectorCode d
    (realDyadicGrid z (r + dyadicGridShift d))
  let i : ℕ := decodeBits V
  have hi : dist ((euclideanPresentation d).ι i) z < dyadicRadius r := by
    simpa only [i, V, euclideanPresentation_rationalVectorCode_center] using
      (Metric.mem_ball.mp (realDyadicGrid_mem_ball z r))
  obtain ⟨a, ha, hcode⟩ := rationalConditionalRefinementCode_exists z r
  have hcenter := advisedPrecisionComplexityNat_le_of_center
    d A z r σ i hi
  have hcan :
      natBits (euclideanCanonicalIndex d i) = V := by
    exact canonical_rationalVectorCode d
      (realDyadicGrid z (r + dyadicGridShift d))
  rw [hcan] at hcenter
  have hcenterReal :
      (advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
        (oraclePrefixComplexityNat A V σ : ℝ) := by
    exact_mod_cast hcenter
  have href := hc U σ r a ha
  rw [hcode] at href
  exact hcenterReal.trans href

/-- A bounded dyadic offset reconstructs the coarse grid from any
admissible precision center, uniformly in the advice condition.
See Lutz–Stull (2020), Section 2, and Lutz–Lutz (2018), Theorem 3. -/
private theorem gridCode_le_advisedPrecisionComplexityNat
    (d : ℕ) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) σ : ℝ) ≤
        (advisedPrecisionComplexityNat d A z r σ : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := oracle_advice_cost_conditional A
    (rationalConditionalNearbyCode d)
    (rationalConditionalNearbyCode_computable d)
    (nearbyAdviceBound d)
  refine ⟨c, ?_⟩
  intro σ z r
  obtain ⟨i, hi, hcost⟩ :=
    advisedPrecisionComplexityNat_attained d A z r σ
  let p : Fin d → ℚ :=
    (@Encodable.decode (Fin d → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hp :
      rationalEuclideanPoint p ∈ Metric.ball z (dyadicRadius r) := by
    exact Metric.mem_ball.mpr (by
      simpa only [p, euclideanPresentation_center_rationalVector] using hi)
  obtain ⟨a, ha, hcode⟩ :=
    rationalConditionalNearbyCode_exists z p r hp
  have hcenter :
      natBits (euclideanCanonicalIndex d i) =
        rationalEuclideanVectorCode d p := rfl
  have hcostReal :
      (oraclePrefixComplexityNat A (rationalEuclideanVectorCode d p) σ : ℝ) =
        (advisedPrecisionComplexityNat d A z r σ : ℝ) := by
    rw [← hcenter]
    exact_mod_cast hcost.symm
  have hnear := hc (rationalEuclideanVectorCode d p) σ r a ha
  rw [hcode, hcostReal] at hnear
  exact hnear

/-- Advised precision complexity and the coarse rational-grid
code complexity differ by at most logarithmic precision overhead,
uniformly over all finite advice strings.
See Lutz–Stull (2020), Section 2, and Lutz–Lutz (2018), Theorem 3. -/
theorem advisedPrecisionComplexity_gridCode_equiv
    (d : ℕ) (_hd : 0 < d) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      ((advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode d (realDyadicGrid z r)) σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode d (realDyadicGrid z r)) σ : ℝ) ≤
        (advisedPrecisionComplexityNat d A z r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨c₁, h₁⟩ := advisedPrecisionComplexityNat_le_gridCode d A
  obtain ⟨c₂, h₂⟩ := gridCode_le_advisedPrecisionComplexityNat d A
  let c : ℝ := 4 + |c₁| + |c₂|
  refine ⟨c, ?_⟩
  intro σ z r
  have hlog := grid_precision_log_nonneg r
  have hcoeff : 4 ≤ c := by dsimp [c]; linarith [abs_nonneg c₁, abs_nonneg c₂]
  have hconst₁ : c₁ ≤ c := by dsimp [c]; linarith [le_abs_self c₁, abs_nonneg c₂]
  have hconst₂ : c₂ ≤ c := by dsimp [c]; linarith [le_abs_self c₂, abs_nonneg c₁]
  have hslack₁ :
      4 * Real.logb 2 ((r : ℝ) + 2) + c₁ ≤
        c * Real.logb 2 ((r : ℝ) + 2) + c :=
    add_le_add (mul_le_mul_of_nonneg_right hcoeff hlog) hconst₁
  have hslack₂ :
      4 * Real.logb 2 ((r : ℝ) + 2) + c₂ ≤
        c * Real.logb 2 ((r : ℝ) + 2) + c :=
    add_le_add (mul_le_mul_of_nonneg_right hcoeff hlog) hconst₂
  constructor
  · have h := h₁ σ z r
    linarith only [h, hslack₁]
  · have h := h₂ σ z r
    linarith only [h, hslack₂]



private def rationalVectorPairSwap (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem rationalVectorPairSwap_computable :
    Computable rationalVectorPairSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h

private theorem rationalVectorPair_advised_equiv
    (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℕ, ∀ (σ : BitString)
      (u : Fin m → ℚ) (v : Fin n → ℚ),
      (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode (m + n) (Fin.append u v)) σ ≤
        oraclePrefixComplexityNat A
          (pairCode (rationalEuclideanVectorCode n v)
            (rationalEuclideanVectorCode m u)) σ + c) ∧
      (oraclePrefixComplexityNat A
          (pairCode (rationalEuclideanVectorCode n v)
            (rationalEuclideanVectorCode m u)) σ ≤
        oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode (m + n) (Fin.append u v)) σ + c) := by
  let f : BitString → BitString := fun s =>
    rationalEuclideanJoinCode m n (rationalVectorPairSwap s)
  let g : BitString → BitString := fun s =>
    rationalVectorPairSwap (rationalEuclideanSplitCode m n s)
  have hf : Computable f :=
    (rationalEuclideanJoinCode_computable m n).comp
      rationalVectorPairSwap_computable
  have hg : Computable g :=
    rationalVectorPairSwap_computable.comp
      (rationalEuclideanSplitCode_computable m n)
  obtain ⟨cf, hforward⟩ := oracle_output_map_le A f hf
  obtain ⟨cg, hreverse⟩ := oracle_output_map_le A g hg
  refine ⟨max cf cg, ?_⟩
  intro σ u v
  have hjoin :
      f (pairCode (rationalEuclideanVectorCode n v)
          (rationalEuclideanVectorCode m u)) =
        rationalEuclideanVectorCode (m + n) (Fin.append u v) := by
    simp [f, rationalVectorPairSwap, rationalEuclideanJoinCode_pair,
      decodeFirst_pairCode, decodeSecond_pairCode]
  have hsplit :
      g (rationalEuclideanVectorCode (m + n) (Fin.append u v)) =
        pairCode (rationalEuclideanVectorCode n v)
          (rationalEuclideanVectorCode m u) := by
    simp [g, rationalVectorPairSwap, rationalEuclideanSplitCode_vector,
      decodeFirst_pairCode, decodeSecond_pairCode]
  have h₁ := hforward
    (pairCode (rationalEuclideanVectorCode n v)
      (rationalEuclideanVectorCode m u)) σ
  have h₂ := hreverse
    (rationalEuclideanVectorCode (m + n) (Fin.append u v)) σ
  rw [hjoin] at h₁
  rw [hsplit] at h₂
  constructor
  · exact h₁.trans (Nat.add_le_add_left (le_max_left cf cg) _)
  · exact h₂.trans (Nat.add_le_add_left (le_max_right cf cg) _)

/-- The advised complexity of an appended Euclidean point and that
of the condition-first pair of its dyadic coordinate-block codes
agree up to logarithmic precision overhead, uniformly in advice.
The blocks are ordered as the output point followed by the
conditioning point in Euclidean coordinates, but with the condition
first in the pair code.
See Lutz–Stull (2020), Section 2, and Lutz–Lutz (2018), Theorem 3. -/
theorem advisedEuclideanAppend_gridCode_equiv
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m))
      (p : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid p r))
            (rationalEuclideanVectorCode m (realDyadicGrid y r))) σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((oraclePrefixComplexityNat A
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid p r))
            (rationalEuclideanVectorCode m (realDyadicGrid y r))) σ : ℝ) ≤
        (advisedPrecisionComplexityNat (m + n) A
          (euclideanAppend y p) r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) := by
  have hmn : 0 < m + n := by omega
  obtain ⟨cgrid, hgrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv (m + n) hmn A
  obtain ⟨cpair, hpair⟩ :=
    rationalVectorPair_advised_equiv A m n
  let c : ℝ := |cgrid| + (cpair : ℝ)
  refine ⟨c, ?_⟩
  intro σ y p r
  have hlog := grid_precision_log_nonneg r
  have hcoeff : cgrid ≤ c := by
    dsimp [c]
    linarith [le_abs_self cgrid, Nat.cast_nonneg (α := ℝ) cpair]
  have hconst : cgrid + (cpair : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cgrid]
  have hslack :
      cgrid * Real.logb 2 ((r : ℝ) + 2) +
        cgrid + (cpair : ℝ) ≤
      c * Real.logb 2 ((r : ℝ) + 2) + c := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hlog
    linarith only [hmul, hconst]
  have hsingle := hgrid σ (euclideanAppend y p) r
  rw [realDyadicGrid_append] at hsingle
  have hpairNat := hpair σ
    (realDyadicGrid y r) (realDyadicGrid p r)
  have hpairR₁ :
      (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode (m + n)
            (Fin.append (realDyadicGrid y r) (realDyadicGrid p r))) σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid p r))
            (rationalEuclideanVectorCode m (realDyadicGrid y r))) σ : ℝ) +
          (cpair : ℝ) := by
    exact_mod_cast hpairNat.1
  have hpairR₂ :
      (oraclePrefixComplexityNat A
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid p r))
            (rationalEuclideanVectorCode m (realDyadicGrid y r))) σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode (m + n)
            (Fin.append (realDyadicGrid y r) (realDyadicGrid p r))) σ : ℝ) +
          (cpair : ℝ) := by
    exact_mod_cast hpairNat.2
  constructor
  · linarith only [hsingle.1, hpairR₁, hslack]
  · linarith only [hsingle.2, hpairR₂, hslack]


private noncomputable def nearbyGridConditionCode (d a : ℕ) (z : BitString × ℕ) :
    BitString :=
  pairCode
    (rationalConditionalNearbyCode d (decodeFirst z.1) z.2 a)
    (decodeSecond z.1)

private theorem gridConditionArguments_computable (a : ℕ) :
    Computable (fun z : BitString × ℕ => ((decodeFirst z.1, z.2), a)) :=
  ((decodeFirst_computable.comp Computable.fst).pair Computable.snd).pair
    (Computable.const a)

private theorem nearbyGridFirst_computable (d a : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalConditionalNearbyCode d (decodeFirst z.1) z.2 a) := by
  have h := (rationalConditionalNearbyCode_computable d).comp (gridConditionArguments_computable a)
  exact h

private theorem nearbyGridConditionCode_computable (d a : ℕ) :
    Computable (nearbyGridConditionCode d a) := by
  have hsecond : Computable (fun z : BitString × ℕ => decodeSecond z.1) :=
    decodeSecond_computable.comp Computable.fst
  have h := pairCode_computable.comp
    ((nearbyGridFirst_computable d a).pair hsecond)
  exact h

private def refinementGridConditionCode (d a : ℕ) (z : BitString × ℕ) :
    BitString :=
  pairCode
    (rationalConditionalRefinementCode d (decodeFirst z.1) z.2 a)
    (decodeSecond z.1)

private theorem refinementGridFirst_computable (d a : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalConditionalRefinementCode d (decodeFirst z.1) z.2 a) := by
  have h := (rationalConditionalRefinementCode_computable d).comp (gridConditionArguments_computable a)
  exact h

private theorem refinementGridConditionCode_computable (d a : ℕ) :
    Computable (refinementGridConditionCode d a) := by
  have hsecond : Computable (fun z : BitString × ℕ => decodeSecond z.1) :=
    decodeSecond_computable.comp Computable.fst
  have h := pairCode_computable.comp
    ((refinementGridFirst_computable d a).pair hsecond)
  exact h

private theorem nearbyGridCondition_cost
    (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀ (u v σ : BitString) (r a : ℕ),
      a < nearbyAdviceBound d →
      (oraclePrefixComplexityNat A u (pairCode v σ) : ℝ) ≤
        (oraclePrefixComplexityNat A u
          (pairCode (rationalConditionalNearbyCode d v r a) σ) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  let : Nonempty (Fin (nearbyAdviceBound d + 1)) :=
    ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  obtain ⟨c, hc⟩ := oracle_condition_precision_finite_cost A
    (fun a : Fin (nearbyAdviceBound d + 1) =>
      nearbyGridConditionCode d a.val)
    (fun a => nearbyGridConditionCode_computable d a.val)
  refine ⟨c, ?_⟩
  intro u v σ r a ha
  have h := hc
    (⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (nearbyAdviceBound d + 1))
    u (pairCode v σ) r
  simpa only [nearbyGridConditionCode, decodeFirst_pairCode,
    decodeSecond_pairCode] using h

private theorem refinementGridCondition_cost
    (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀ (u v σ : BitString) (r a : ℕ),
      a < refinementAdviceBound d →
      (oraclePrefixComplexityNat A u (pairCode v σ) : ℝ) ≤
        (oraclePrefixComplexityNat A u
          (pairCode (rationalConditionalRefinementCode d v r a) σ) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  let : Nonempty (Fin (refinementAdviceBound d + 1)) :=
    ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  obtain ⟨c, hc⟩ := oracle_condition_precision_finite_cost A
    (fun a : Fin (refinementAdviceBound d + 1) =>
      refinementGridConditionCode d a.val)
    (fun a => refinementGridConditionCode_computable d a.val)
  refine ⟨c, ?_⟩
  intro u v σ r a ha
  have h := hc
    (⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (refinementAdviceBound d + 1))
    u (pairCode v σ) r
  simpa only [refinementGridConditionCode, decodeFirst_pairCode,
    decodeSecond_pairCode] using h

private theorem two_scale_grid_log_bound (t r : ℕ) :
    4 * Real.logb 2 ((t : ℝ) + 2) +
        2 * Real.logb 2 ((r : ℝ) + 1) ≤
      6 * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) := by
  have hleft :
      (t : ℝ) ≤ ((max t r : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_max_left t r
  have hright :
      (r : ℝ) ≤ ((max t r : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_max_right t r
  have hlogleft :
      Real.logb 2 ((t : ℝ) + 2) ≤
        Real.logb 2 (((max t r : ℕ) : ℝ) + 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) (by linarith)
  have hlogright :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 (((max t r : ℕ) : ℝ) + 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity) (by linarith)
  linarith

private theorem advisedConditionalPrecisionComplexityNat_le_of_approximants
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (t r : ℕ) (σ : BitString) (B : ℕ)
    (h : ∀ j : ℕ,
      dist ((euclideanPresentation n).ι j) p < dyadicRadius r →
        ∃ i : ℕ,
          dist ((euclideanPresentation m).ι i) y < dyadicRadius t ∧
          oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i))
            (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤ B) :
    advisedConditionalPrecisionComplexityNat m n hm hn A y p t r σ ≤ B := by
  have hb :
      advisedConditionalPrecisionComplexity m n hm hn A y p t r σ ≤
        (B : ENat) := by
    unfold advisedConditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨i, hi, hcost⟩ := h j hj
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hcost)
  change
    (advisedConditionalPrecisionComplexity
      m n hm hn A y p t r σ).toNat ≤ B
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (advisedConditionalPrecisionComplexity_finite
      m n hm hn A y p t r σ)]
  exact hb

private theorem advisedConditionalPrecisionComplexityNat_ge_of_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (t r : ℕ) (σ : BitString) (B j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) p < dyadicRadius r)
    (h : ∀ i : ℕ,
      dist ((euclideanPresentation m).ι i) y < dyadicRadius t →
        B ≤ oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ)) :
    B ≤ advisedConditionalPrecisionComplexityNat m n hm hn A y p t r σ := by
  have hinner :
      (B : ENat) ≤
        (⨅ i : ℕ,
          ⨅ (_hi :
            dist ((euclideanPresentation m).ι i) y < dyadicRadius t),
            (oraclePrefixComplexityNat A
              (natBits (euclideanCanonicalIndex m i))
              (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat)) := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact_mod_cast h i hi
  have hb :
      (B : ENat) ≤
        advisedConditionalPrecisionComplexity m n hm hn A y p t r σ := by
    unfold advisedConditionalPrecisionComplexity
    exact le_iSup_of_le j (le_iSup_of_le hj hinner)
  change B ≤
    (advisedConditionalPrecisionComplexity
      m n hm hn A y p t r σ).toNat
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (advisedConditionalPrecisionComplexity_finite
      m n hm hn A y p t r σ)]
  exact hb

private theorem advisedConditionalPrecisionComplexityNat_output_for_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (t r : ℕ) (σ : BitString) (j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) p < dyadicRadius r) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) y < dyadicRadius t ∧
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤
          advisedConditionalPrecisionComplexityNat m n hm hn A y p t r σ := by
  let B := advisedConditionalPrecisionComplexityNat
    m n hm hn A y p t r σ
  by_contra hnone
  have hbound (i : ℕ)
      (hi : dist ((euclideanPresentation m).ι i) y < dyadicRadius t) :
      B + 1 ≤ oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) := by
    have hnot :
        ¬ oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i))
            (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤ B := by
      intro hle
      exact hnone ⟨i, hi, hle⟩
    omega
  have hcontra :=
    advisedConditionalPrecisionComplexityNat_ge_of_condition
      m n hm hn A y p t r σ (B + 1) j hj hbound
  change B + 1 ≤ B at hcontra
  omega


/-- The advised max-over-conditions complexity is bounded by the
coarse output-grid code conditioned on the coarse condition-grid
code and the same advice string, with logarithmic costs at the
two precision scales. See Lutz–Stull (2020), Section 3,
and Lutz–Lutz (2018), Theorem 3, conditional grid comparison. -/
private theorem advisedConditionalPrecisionComplexityNat_le_gridCode
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m))
      (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid y t))
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid p r)) σ) : ℝ) +
          6 * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) + c := by
  classical
  obtain ⟨cRef, hRef⟩ := oracle_advice_cost_conditional A
    (rationalConditionalRefinementCode m)
    (rationalConditionalRefinementCode_computable m)
    (refinementAdviceBound m)
  obtain ⟨cNear, hNear⟩ := nearbyGridCondition_cost A n
  refine ⟨|cRef| + |cNear| + 1, ?_⟩
  intro σ y p t r
  let U := rationalEuclideanVectorCode m (realDyadicGrid y t)
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let slack : ℝ :=
    6 * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) +
      |cRef| + |cNear|
  have hslack : 0 ≤ slack := by
    dsimp [slack]
    have hlog := grid_precision_log_nonneg (max t r)
    linarith [abs_nonneg cRef, abs_nonneg cNear]
  have hall (j : ℕ)
      (hj : dist ((euclideanPresentation n).ι j) p < dyadicRadius r) :
      ∃ i : ℕ,
        dist ((euclideanPresentation m).ι i) y < dyadicRadius t ∧
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤
            oraclePrefixComplexityNat A U (pairCode V σ) + ⌈slack⌉₊ := by
    let q : Fin n → ℚ :=
      (@Encodable.decode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) j).getD 0
    have hq : rationalEuclideanPoint q ∈
        Metric.ball p (dyadicRadius r) := by
      exact Metric.mem_ball.mpr (by
        simpa only [q, euclideanPresentation_center_rationalVector] using hj)
    obtain ⟨aNear, haNear, hbNear⟩ :=
      rationalConditionalNearbyCode_exists p q r hq
    obtain ⟨aRef, haRef, hbRef⟩ :=
      rationalConditionalRefinementCode_exists y t
    let i : ℕ := decodeBits
      (rationalEuclideanVectorCode m
        (realDyadicGrid y (t + dyadicGridShift m)))
    have hi :
        dist ((euclideanPresentation m).ι i) y < dyadicRadius t := by
      simpa only [i, euclideanPresentation_rationalVectorCode_center] using
        (Metric.mem_ball.mp (realDyadicGrid_mem_ball y t))
    refine ⟨i, hi, ?_⟩
    have hcodei :
        natBits (euclideanCanonicalIndex m i) =
          rationalEuclideanVectorCode m
            (realDyadicGrid y (t + dyadicGridShift m)) := by
      exact canonical_rationalVectorCode m
        (realDyadicGrid y (t + dyadicGridShift m))
    have hcodej :
        natBits (euclideanCanonicalIndex n j) =
          rationalEuclideanVectorCode n q := rfl
    have href :=
      hRef U (pairCode (rationalEuclideanVectorCode n q) σ)
        t aRef haRef
    rw [hbRef] at href
    have hnear :=
      hNear U (rationalEuclideanVectorCode n q) σ r aNear haNear
    rw [hbNear] at hnear
    have hcostReal :
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ℝ) ≤
          (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
            slack := by
      rw [hcodei, hcodej]
      dsimp [slack]
      linarith only [href, hnear,
        two_scale_grid_log_bound t r,
        le_abs_self cRef, le_abs_self cNear]
    have hceil : slack ≤ (⌈slack⌉₊ : ℝ) := Nat.le_ceil slack
    have hcast :
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ℝ) ≤
          (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
            (⌈slack⌉₊ : ℝ) := by
      linarith only [hcostReal, hceil]
    exact_mod_cast hcast
  have hupper :=
    advisedConditionalPrecisionComplexityNat_le_of_approximants
      m n hm hn A y p t r σ
        (oraclePrefixComplexityNat A U (pairCode V σ) + ⌈slack⌉₊)
      hall
  have hupperReal :
      (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ : ℝ) ≤
        (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) +
          (⌈slack⌉₊ : ℝ) := by
    exact_mod_cast hupper
  have hceilUpper : (⌈slack⌉₊ : ℝ) < slack + 1 :=
    Nat.ceil_lt_add_one hslack
  dsimp [slack] at hceilUpper
  linarith only [hupperReal, hceilUpper]


/-- The conditional coarse output-grid code, given the coarse
condition-grid code and finite advice, is bounded by advised
conditional precision complexity with logarithmic overhead in the
two scales. See Lutz–Stull (2020), Section 3, and
Lutz–Lutz (2018), Theorem 3, conditional grid comparison. -/
private theorem gridCode_le_advisedConditionalPrecisionComplexityNat
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m))
      (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode m (realDyadicGrid y t))
        (pairCode
          (rationalEuclideanVectorCode n (realDyadicGrid p r)) σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ : ℝ) +
          6 * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) + c := by
  classical
  obtain ⟨cOut, hOut⟩ := oracle_advice_cost_conditional A
    (rationalConditionalNearbyCode m)
    (rationalConditionalNearbyCode_computable m)
    (nearbyAdviceBound m)
  obtain ⟨cCond, hCond⟩ := refinementGridCondition_cost A n
  refine ⟨|cOut| + |cCond|, ?_⟩
  intro σ y p t r
  let U := rationalEuclideanVectorCode m (realDyadicGrid y t)
  let V := rationalEuclideanVectorCode n (realDyadicGrid p r)
  let q : Fin n → ℚ :=
    realDyadicGrid p (r + dyadicGridShift n)
  let j : ℕ := decodeBits (rationalEuclideanVectorCode n q)
  have hj :
      dist ((euclideanPresentation n).ι j) p < dyadicRadius r := by
    simpa only [j, q, euclideanPresentation_rationalVectorCode_center] using
      (Metric.mem_ball.mp (realDyadicGrid_mem_ball p r))
  obtain ⟨i, hi, hcondition⟩ :=
    advisedConditionalPrecisionComplexityNat_output_for_condition
      m n hm hn A y p t r σ j hj
  let s : Fin m → ℚ :=
    (@Encodable.decode (Fin m → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hs :
      rationalEuclideanPoint s ∈ Metric.ball y (dyadicRadius t) := by
    exact Metric.mem_ball.mpr (by
      simpa only [s, euclideanPresentation_center_rationalVector] using hi)
  obtain ⟨aOut, haOut, hbOut⟩ :=
    rationalConditionalNearbyCode_exists y s t hs
  obtain ⟨aCond, haCond, hbCond⟩ :=
    rationalConditionalRefinementCode_exists p r
  have hcodei :
      natBits (euclideanCanonicalIndex m i) =
        rationalEuclideanVectorCode m s := rfl
  have hcodej :
      natBits (euclideanCanonicalIndex n j) =
        rationalEuclideanVectorCode n q := by
    dsimp only [j]
    exact canonical_rationalVectorCode n q
  have hconditionNat :
      oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m s)
          (pairCode (rationalEuclideanVectorCode n q) σ) ≤
        advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ := by
    simpa only [hcodei, hcodej] using hcondition
  have hconditionReal :
      (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m s)
          (pairCode (rationalEuclideanVectorCode n q) σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ : ℝ) := by
    exact_mod_cast hconditionNat
  have hout :=
    hOut (rationalEuclideanVectorCode m s)
      (pairCode (rationalEuclideanVectorCode n q) σ) t aOut haOut
  rw [hbOut] at hout
  have hcond := hCond U V σ r aCond haCond
  rw [hbCond] at hcond
  have hlog := two_scale_grid_log_bound t r
  change
    (oraclePrefixComplexityNat A U (pairCode V σ) : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        m n hm hn A y p t r σ : ℝ) +
        6 * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) +
          (|cOut| + |cCond|)
  linarith only [hout, hcond, hconditionReal,
    hlog, le_abs_self cOut, le_abs_self cCond]

/-- Advised conditional precision complexity at output scale t and
condition scale r is equivalent, up to logarithmic overhead depending
on max(t,r), to the coarse output-grid code conditioned on the paired
coarse condition-grid code and the original advice string.
The oracle and constants are fixed independently of the advice.
See Lutz–Stull (2020), Section 3, and
Lutz–Lutz (2018), Theorem 3 and Appendix A. -/
theorem advisedConditionalPrecisionComplexity_gridCode_equiv
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m))
      (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      ((advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid y t))
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid p r)) σ) : ℝ) +
          c * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) + c) ∧
      ((oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid y t))
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid p r)) σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          m n hm hn A y p t r σ : ℝ) +
          c * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) + c) := by
  obtain ⟨c₁, h₁⟩ :=
    advisedConditionalPrecisionComplexityNat_le_gridCode
      m n hm hn A
  obtain ⟨c₂, h₂⟩ :=
    gridCode_le_advisedConditionalPrecisionComplexityNat
      m n hm hn A
  let c : ℝ := 6 + |c₁| + |c₂|
  refine ⟨c, ?_⟩
  intro σ y p t r
  have hlog := grid_precision_log_nonneg (max t r)
  have hcoeff : 6 ≤ c := by
    dsimp [c]
    linarith [abs_nonneg c₁, abs_nonneg c₂]
  have hconst₁ : c₁ ≤ c := by
    dsimp [c]
    linarith [le_abs_self c₁, abs_nonneg c₂]
  have hconst₂ : c₂ ≤ c := by
    dsimp [c]
    linarith [le_abs_self c₂, abs_nonneg c₁]
  have hslack₁ :
      6 * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) + c₁ ≤
        c * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) + c :=
    add_le_add (mul_le_mul_of_nonneg_right hcoeff hlog) hconst₁
  have hslack₂ :
      6 * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) + c₂ ≤
        c * Real.logb 2 (((max t r : ℕ) : ℝ) + 2) + c :=
    add_le_add (mul_le_mul_of_nonneg_right hcoeff hlog) hconst₂
  constructor
  · have h := h₁ σ y p t r
    linarith only [h, hslack₁]
  · have h := h₂ σ y p t r
    linarith only [h, hslack₂]

end Kolmogorov.PointToSet

