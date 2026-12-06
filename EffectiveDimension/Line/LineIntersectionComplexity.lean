/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineSeparation
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Complexity of a line through a point of another line

Lutz–Stull, "Bounding the dimension of points on a line" (arXiv:1612.00143),
Lemma 7, also cited as Lemma 7 of Stull, "The dimension spectrum conjecture
for planar lines" (arXiv:2102.00134).

Let `a, b, x` be real. For every `(u, v)` in the open unit ball around `(a, b)`
with `u x + v = a x + b`, and every `r ≥ t := -log ‖(a, b) - (u, v)‖`,
`K_r(u, v) ≥ K_t(a, b) + K_{r-t,r}(x | a, b) - O(log r)`.
The implied constant depends on `a, b, x` and the oracle only. A non-integral
precision is rounded up to the next integer, as in the paper.
-/

namespace Kolmogorov.PointToSet

private theorem lineIntersectionComplexity_conditional_le_advised_nil
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (y : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      conditionalPrecisionComplexityNat m n hm hn A y p t r ≤
        advisedConditionalPrecisionComplexityNat m n hm hn A y p t r [] + c := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A (fun w : BitString => pairCode w [])
    (pairCode_computable.comp (Computable.id.pair (Computable.const [])))
  refine ⟨c, fun y p t r => ?_⟩
  have h : conditionalPrecisionComplexity m n hm hn A y p t r ≤
      advisedConditionalPrecisionComplexity m n hm hn A y p t r [] + (c : ENat) := by
    unfold conditionalPrecisionComplexity advisedConditionalPrecisionComplexity
    refine iSup₂_le fun j hj => ?_
    refine le_trans ?_ (add_le_add (le_iSup₂_of_le j hj le_rfl) le_rfl)
    rw [ENat.iInf_add]
    refine le_iInf fun i => ?_
    rw [ENat.iInf_add]
    refine le_iInf fun hi => ?_
    refine iInf₂_le_of_le i hi ?_
    have := hc (natBits (euclideanCanonicalIndex m i)) (natBits (euclideanCanonicalIndex n j))
    simp only [oracleConditionalIndexComplexity]
    exact_mod_cast this
  unfold conditionalPrecisionComplexityNat advisedConditionalPrecisionComplexityNat
  have hfin := advisedConditionalPrecisionComplexity_finite m n hm hn A y p t r []
  have := ENat.toNat_le_toNat h (by simpa using hfin)
  rwa [ENat.toNat_add hfin (ENat.natCast_ne_top c), ENat.toNat_natCast] at this

private theorem lineIntersectionComplexity_radius (n : ℕ) :
    dyadicRadius n = (2 : ℝ) ^ (-(n : ℝ)) := by
  unfold dyadicRadius
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

/-- Lutz–Stull, arXiv:1612.00143, Lemma 7, as printed (also Lemma 7 of
arXiv:2102.00134). For real `a, b, x` there is a constant `c`, depending only on
`a, b, x` and the oracle `A` (the printed statement is the case `A = ∅`), such
that for all `(u, v)` in the open unit ball around `(a, b)` with
`u x + v = a x + b`, `(u, v) ≠ (a, b)`, `t = -log ‖(a, b) - (u, v)‖`, and all
`r ≥ t`,
`K_t(a, b) + K_{r-t,r}(x | a, b) ≤ K_r(u, v) + c log r`,
where `K_t` and `K_{r-t,r}` are taken at the rounded-up precisions `⌈t⌉` and
`⌈r - t⌉`, and the term `c log r` is written `c log (r + 2) + c`. For
`(u, v) = (a, b)` the number `t` is infinite and no `r` satisfies `r ≥ t`. -/
theorem lutzStull1612_lemma7 (A : Set ℕ) (a b x : ℝ) :
    ∃ c : ℝ, ∀ (u v : ℝ) (r : ℕ) (t : ℝ),
      dist (lineParameters a b) (lineParameters u v) < 1 →
      u * x + v = a * x + b →
      (u, v) ≠ (a, b) →
      t = -Real.logb 2 (dist (lineParameters a b) (lineParameters u v)) →
      t ≤ r →
      (precisionComplexityNat (euclideanPresentation 2) A (lineParameters a b)
          (dyadicRadius ⌈t⌉₊) : ℝ) +
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) ⌈(r : ℝ) - t⌉₊ r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A (lineParameters u v)
          (dyadicRadius r) : ℝ) + c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨C, hC⟩ := lineAlternative_complexity_with_advice A a b x
  obtain ⟨cStep, hStep⟩ := linePrecision_step_with_advice A (lineParameters a b)
  obtain ⟨cP, hP⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  obtain ⟨cQ, hQ⟩ :=
    lineIntersectionComplexity_conditional_le_advised_nil 1 2 (by decide) (by decide) A
  refine ⟨|C| + |cStep| + cP + cQ, ?_⟩
  intro u v r t hlt hinc hne ht htr
  have hdpos : 0 < dist (lineParameters a b) (lineParameters u v) := by
    refine dist_pos.mpr fun h => hne ?_
    have h0 := congrArg (fun z : PlanePoint => z 0) h
    have h1 := congrArg (fun z : PlanePoint => z 1) h
    simp only [lineParameters_zero, lineParameters_one] at h0 h1
    exact Prod.ext h0.symm h1.symm
  have htpos : 0 < t := by
    have := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hdpos hlt
    linarith
  have hdt : (2 : ℝ) ^ (-t) = dist (lineParameters a b) (lineParameters u v) := by
    have : -t = Real.logb 2 (dist (lineParameters a b) (lineParameters u v)) := by
      rw [ht]; ring
    rw [this, Real.rpow_logb (by norm_num) (by norm_num) hdpos]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊t⌋₊ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ t := by rw [hk]; exact Nat.floor_le htpos.le
  have hk2 : t < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one t
  have hkr : k ≤ r := by exact_mod_cast hk1.trans htr
  have hsep1 : dyadicRadius (k + 1) ≤
      dist (lineParameters a b) (lineParameters u v) := by
    rw [lineIntersectionComplexity_radius, ← hdt]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hsep2 : dist (lineParameters a b) (lineParameters u v) ≤ dyadicRadius k := by
    rw [lineIntersectionComplexity_radius, ← hdt]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hmain := hC [] u v r k hinc hne hsep1 hsep2 hkr
  have hceilK : ⌈t⌉₊ = k ∨ ⌈t⌉₊ = k + 1 := by
    have h1 := Nat.floor_le_ceil t
    have h2 := Nat.ceil_le_floor_add_one t
    omega
  have hceilR : ⌈(r : ℝ) - t⌉₊ = r - k := by
    apply le_antisymm
    · apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hkr]
      linarith
    · by_contra hlt'
      have hlt'' := not_le.mp hlt'
      have h1 : (r : ℝ) - t ≤ ⌈(r : ℝ) - t⌉₊ := Nat.le_ceil _
      have h2 : ⌈(r : ℝ) - t⌉₊ + 1 + k ≤ r := by omega
      have h3 : (⌈(r : ℝ) - t⌉₊ : ℝ) + 1 + k ≤ r := by exact_mod_cast h2
      linarith
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hLk : 0 ≤ Real.logb 2 ((k : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hLkr : Real.logb 2 ((k : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (k : ℝ) ≤ r := by exact_mod_cast hkr
    linarith
  have hK1 : (advisedPrecisionComplexityNat 2 A (lineParameters a b) ⌈t⌉₊ [] : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A (lineParameters a b) k [] : ℝ) +
        |cStep| * Real.logb 2 ((r : ℝ) + 2) + |cStep| := by
    have hnn : 0 ≤ |cStep| * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg (abs_nonneg _) hL
    rcases hceilK with h | h
    · rw [h]
      linarith [abs_nonneg cStep]
    · rw [h]
      have hs := hStep [] k
      have h1 : cStep * Real.logb 2 ((k : ℝ) + 2) ≤ |cStep| * Real.logb 2 ((k : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hLk
      have h2 : |cStep| * Real.logb 2 ((k : ℝ) + 2) ≤ |cStep| * Real.logb 2 ((r : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hLkr (abs_nonneg _)
      linarith [le_abs_self cStep]
  have hA : (precisionComplexityNat (euclideanPresentation 2) A (lineParameters a b)
      (dyadicRadius ⌈t⌉₊) : ℝ) ≤
      (advisedPrecisionComplexityNat 2 A (lineParameters a b) ⌈t⌉₊ [] : ℝ) := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 A
      (lineParameters a b) ⌈t⌉₊
  have hCond : (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
      (euclideanOne x) (lineParameters a b) (r - k) r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 2 (by decide) (by decide) A
        (euclideanOne x) (lineParameters a b) (r - k) r [] : ℝ) + cQ := by
    exact_mod_cast hQ (euclideanOne x) (lineParameters a b) (r - k) r
  have hUV : (advisedPrecisionComplexityNat 2 A (lineParameters u v) r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A (lineParameters u v)
        (dyadicRadius r) : ℝ) + cP := by
    exact_mod_cast hP [] (lineParameters u v) r
  rw [hceilR]
  have hC1 : C * Real.logb 2 ((r : ℝ) + 2) ≤ |C| * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hL
  have hP0 : (0 : ℝ) ≤ cP := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ cQ := Nat.cast_nonneg _
  have hcL : (|C| + |cStep|) * Real.logb 2 ((r : ℝ) + 2) ≤
      (|C| + |cStep| + cP + cQ) * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hL
  linarith [le_abs_self C, abs_nonneg cStep, abs_nonneg C]

end Kolmogorov.PointToSet
