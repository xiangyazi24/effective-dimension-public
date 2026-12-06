/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma31Chain
import EffectiveDimension.Line.AdvisedGrid

/-! # Mixed-precision conditional chain for Fiedler–Stull Lemma 34 -/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

theorem ordinaryConditional_le_emptyAdvice (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
      (s r : ℕ), conditionalPrecisionComplexityNat m n hm hn A x y s r ≤
      advisedConditionalPrecisionComplexityNat m n hm hn A x y s r [] + c := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A (fun b => pairCode b [])
    (pairCode_computable.comp (Computable.id.pair (Computable.const [])))
  refine ⟨c, fun x y s r => ?_⟩
  have hfinite := advisedConditionalPrecisionComplexity_finite m n hm hn A x y s r []
  have htop : advisedConditionalPrecisionComplexity m n hm hn A x y s r [] + (c:ENat) ≠ ⊤ := by
    simp [hfinite]
  have hbound : conditionalPrecisionComplexity m n hm hn A x y s r ≤
      advisedConditionalPrecisionComplexity m n hm hn A x y s r [] + (c : ENat) := by
    unfold conditionalPrecisionComplexity advisedConditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    let q (j : ℕ) : ENat :=
      ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius s),
        (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) []) : ENat)
    have hJ : q j ≤ ⨆ j' : ℕ,
        ⨆ (_hj' : dist ((euclideanPresentation n).ι j') y < dyadicRadius r), q j' :=
      le_iSup₂ (f := fun j' (_h : dist ((euclideanPresentation n).ι j') y < dyadicRadius r) => q j') j hj
    refine le_trans ?_ (add_le_add_left hJ _)
    dsimp only [q]
    rw [ENat.iInf₂_add]
    refine le_iInf fun i => le_iInf fun hi => ?_
    have hN := hc (natBits (euclideanCanonicalIndex m i)) (natBits (euclideanCanonicalIndex n j))
    exact iInf_le_of_le i (iInf_le_of_le hi (by exact_mod_cast hN))
  have h := ENat.toNat_le_toNat hbound htop
  rw [ENat.toNat_add hfinite (ENat.natCast_ne_top c)] at h
  exact h

theorem conditionalGrid_mixed_equiv (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
      (s r : ℕ),
      let X := rationalEuclideanVectorCode m (realDyadicGrid x s)
      let Y := rationalEuclideanVectorCode n (realDyadicGrid y r)
      let L := Real.logb 2 (((max s r : ℕ) : ℝ) + 2)
      ((conditionalPrecisionComplexityNat m n hm hn A x y s r : ℝ) ≤
        (oraclePrefixComplexityNat A X Y : ℝ) + C * L + C) ∧
      ((oraclePrefixComplexityNat A X Y : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y s r : ℝ) + C * L + C) := by
  obtain ⟨cG,hG⟩ := advisedConditionalPrecisionComplexity_gridCode_equiv m n hm hn A
  obtain ⟨c₁,h₁⟩ := ordinaryConditional_le_emptyAdvice m n hm hn A
  obtain ⟨c₂,h₂⟩ := advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
    m n hm hn A
  obtain ⟨c₃,h₃⟩ := oracle_condition_map_le A decodeFirst decodeFirst_computable
  obtain ⟨c₄,h₄⟩ := oracle_condition_map_le A (fun b => pairCode b [])
    (pairCode_computable.comp (Computable.id.pair (Computable.const [])))
  let C : ℝ := |cG| + c₁ + c₂ + c₃ + c₄
  refine ⟨C, by dsimp [C]; positivity, fun x y s r => ?_⟩
  dsimp only
  let X := rationalEuclideanVectorCode m (realDyadicGrid x s)
  let Y := rationalEuclideanVectorCode n (realDyadicGrid y r)
  let L := Real.logb 2 (((max s r : ℕ) : ℝ) + 2)
  change _ ≤ (oraclePrefixComplexityNat A X Y : ℝ) + C * L + C ∧
    (oraclePrefixComplexityNat A X Y : ℝ) ≤ _ + C * L + C
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.logb_nonneg (by norm_num) (by
      have h := Nat.cast_nonneg (α := ℝ) (max s r)
      linarith)
  have hc₁ : (0:ℝ) ≤ c₁ := Nat.cast_nonneg _
  have hc₂ : (0:ℝ) ≤ c₂ := Nat.cast_nonneg _
  have hc₃ : (0:ℝ) ≤ c₃ := Nat.cast_nonneg _
  have hc₄ : (0:ℝ) ≤ c₄ := Nat.cast_nonneg _
  have hC : cG ≤ C := by
    dsimp [C]
    linarith only [le_abs_self cG, hc₁,hc₂,hc₃,hc₄]
  have hCL := mul_le_mul_of_nonneg_right hC hL
  have h₁' : (conditionalPrecisionComplexityNat m n hm hn A x y s r : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat m n hm hn A x y s r [] : ℝ) + c₁ := by
    exact_mod_cast h₁ x y s r
  have h₂' : (advisedConditionalPrecisionComplexityNat m n hm hn A x y s r [] : ℝ) ≤
      (conditionalPrecisionComplexityNat m n hm hn A x y s r : ℝ) + c₂ := by
    exact_mod_cast h₂ [] x y s r
  have h₃' : (oraclePrefixComplexityNat A X (pairCode Y []) : ℝ) ≤
      (oraclePrefixComplexityNat A X Y : ℝ) + c₃ := by
    have hh := h₃ X (pairCode Y [])
    rw [decodeFirst_pairCode] at hh
    exact_mod_cast hh
  have h₄' : (oraclePrefixComplexityNat A X Y : ℝ) ≤
      (oraclePrefixComplexityNat A X (pairCode Y []) : ℝ) + c₄ := by
    exact_mod_cast h₄ X Y
  obtain ⟨hGl,hGr⟩ := hG [] x y s r
  change _ ≤ (oraclePrefixComplexityNat A X (pairCode Y []) : ℝ) + cG * L + cG at hGl
  change (oraclePrefixComplexityNat A X (pairCode Y []) : ℝ) ≤ _ + cG * L + cG at hGr
  dsimp only [C] at *
  exact ⟨by linarith only [h₁',h₃',hGl,hCL,le_abs_self cG,hc₂,hc₄],
    by linarith only [h₄',hGr,h₂',hCL,le_abs_self cG,hc₁,hc₃]⟩

private noncomputable def mixedConditionCoarsening (m : ℕ) (p : BitString × ℕ) : BitString :=
  pairCode (rationalCoarseGridCode m (decodeFirst p.1) p.2) (decodeSecond p.1)

private theorem mixedConditionCoarsening_computable (m : ℕ) :
    Computable (mixedConditionCoarsening m) := by
  have hFst : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hSnd : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hCoarse := (rationalCoarseGridCode_computable m).comp
    ((decodeFirst_computable.comp hFst).pair hSnd)
  have hRest := decodeSecond_computable.comp hFst
  have h := pairCode_computable.comp (hCoarse.pair hRest)
  exact h.of_eq (fun _ => rfl)

private noncomputable def mixedConditionGrid (m n : ℕ) (p : BitString × ℕ) : BitString :=
  rationalEuclideanJoinCode m n (mixedConditionCoarsening m p)

private theorem mixedConditionGrid_computable (m n : ℕ) : Computable (mixedConditionGrid m n) := by
  have hj := rationalEuclideanJoinCode_computable m n
  have hc := mixedConditionCoarsening_computable m
  have h := hj.comp hc
  exact h.of_eq (fun _ => rfl)

/-- Finite conditional information in the coarse output scale can be
split into the direction information conditioned on the fine target
and the remaining point information conditioned on the coarser
target-direction pair. This is the mixed-scale chain step in
Fiedler–Stull, Lemma 34; the overhead is uniform in both precisions
and all three points. -/
theorem fiedlerStull_mixedConditionalChain (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y e : PlanePoint) (t r : ℕ), t ≤ r →
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y t r : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y t r : ℝ) +
        (conditionalPrecisionComplexityNat 2 4 (by decide) (by decide) A x
          (euclideanAppend y e) t t : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cP,hcP,hP⟩ := conditionalGrid_mixed_equiv 2 2 (by decide) (by decide) A
  obtain ⟨cQ,hcQ,hQ⟩ := conditionalGrid_mixed_equiv 2 4 (by decide) (by decide) A
  obtain ⟨cChain,hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cProj,hProj⟩ := oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cCoarse,hCoarse⟩ := oracle_condition_precision_finite_cost A
    (fun _ : Unit => mixedConditionGrid 2 2) (fun _ => mixedConditionGrid_computable 2 2)
  let C := 2*cP + cQ + |cChain| + |cCoarse| + (cProj : ℝ) + 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x y e t r htr
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid x t)
  let Y := rationalEuclideanVectorCode 2 (realDyadicGrid y r)
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid e t)
  let W := rationalEuclideanVectorCode 4 (realDyadicGrid (euclideanAppend y e) t)
  let L := Real.logb 2 ((r : ℝ) + 2)
  let L' := Real.logb 2 ((t : ℝ) + 2)
  have hLt : L' ≤ L := by
    dsimp [L,L']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right htr 2)
  have hLog : Real.logb 2 ((t : ℝ) + 1) ≤ L := by
    refine le_trans ?_ hLt
    dsimp [L']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.logb_nonneg (by norm_num) (by
      have h := Nat.cast_nonneg (α := ℝ) r
      linarith)
  have hcode : mixedConditionGrid 2 2 (pairCode Y V,t) = W := by
    dsimp only [mixedConditionGrid, mixedConditionCoarsening, X, Y, V, W]
    rw [decodeFirst_pairCode, decodeSecond_pairCode,
      rationalCoarseGridCode_vector, rationalDyadicGrid_realDyadicGrid y htr,
      realDyadicGrid_append, rationalEuclideanJoinCode_pair]
  have hC := hCoarse () X (pairCode Y V) t
  change _ ≤ (oraclePrefixComplexityNat A X (mixedConditionGrid 2 2 (pairCode Y V,t)) : ℝ) + _ + _ at hC
  rw [hcode] at hC
  have hproj : (oraclePrefixComplexityNat A X Y : ℝ) ≤
      (oraclePrefixComplexityNat A (pairCode V X) Y : ℝ) + cProj := by
    have hh := hProj (pairCode V X) Y
    rw [decodeSecond_pairCode] at hh
    exact_mod_cast hh
  have hXY := (hP x y t r).1
  have hVY := (hP e y t r).2
  have hXW := (hQ x (euclideanAppend y e) t t).2
  simp only [max_eq_right htr] at hXY hVY
  simp only [max_self] at hXW
  have hSlope := mul_le_mul_of_nonneg_left hLt hcQ
  have hBigL : 2*cP + cQ + 2 ≤ C := by
    dsimp [C]
    linarith only [abs_nonneg cChain, abs_nonneg cCoarse, Nat.cast_nonneg (α := ℝ) cProj]
  have hBig := mul_le_mul_of_nonneg_right hBigL hL
  dsimp only [L,L'] at *
  linarith only [hXY, hVY, hXW, hC, hproj, (hChain Y V X).1,
    hLog, hSlope, hBig, le_abs_self cChain, le_abs_self cCoarse,
    show 2*cP+cQ+cChain+cCoarse+(cProj : ℝ) ≤ C by
      dsimp [C]; linarith [le_abs_self cChain, le_abs_self cCoarse]]

end Kolmogorov.PointToSet
