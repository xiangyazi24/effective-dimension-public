/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceIntervalRows
import EffectiveDimension.Distance.PinnedDistanceHalf
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.Euclidean.ConditionalOutputMap

/-!
# Stull, pinned distances, Theorem 22 under the printed hypotheses D1–D3

Stull, "Pinned Distance Sets Using Effective Dimension"
(arXiv:2207.12501v2), Theorem 22, Section 4:
if `x ≠ y`, `e = (x - y)/‖x - y‖` and for every `r`

* (D1) `K_r(y) > r - C log r`,
* (D2) `K^x_r(y) > K_r(y) - C log r`,
* (D3) `K_r(e | y) = r - o(r)`,

then for every positive rational `ε` and all large `r`,
`K^x_r(‖x - y‖) ≥ K_r(y)/2 - εr`.

The library already proves the conclusion under Stull's Theorem 28
conditions C1–C5 (`pinnedDistanceTheorem22Conclusion_of_conditions`).
Inspection of that proof shows it uses only three of them:
distinctness, C4 (the retention estimate) and C5 for the radial
direction `(y - x)/‖y - x‖`.  D2 gives C4 directly.  D3 is C5 for the
*opposite* direction `(x - y)/‖x - y‖`; conditional complexity is
invariant, up to `O(log r)`, under the computable negation of
rational centres, so D3 gives C5 for the radial direction.

D1 is not used, exactly as in the printed proof (pp. 22–31), where D1
is never invoked.  The result is relativized to a base oracle `A`;
`A = ∅` is the printed unrelativized statement.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- Negation of rational centre indices in the Euclidean numbering. -/
def euclideanNegIndex (d : ℕ) (i : ℕ) : ℕ :=
  @Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _)
    (-((@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) i).getD 0))

private theorem computable_rational_vector_neg (d : ℕ) :
    Computable (fun p : Fin d → ℚ => -p) := by
  have hcoordinate : ∀ j : Fin d,
      Computable (fun p : Fin d → ℚ => (0 : ℚ) - p j) := by
    intro j
    have heval : Computable (fun p : Fin d → ℚ => p j) :=
      Computable.fin_app.comp Computable.id (Computable.const j)
    exact computable₂_ratSub.comp (Computable.const 0) heval
  have hvector : Computable (fun p : Fin d → ℚ =>
      List.Vector.ofFn (fun j : Fin d => (0 : ℚ) - p j)) :=
    Computable.vector_ofFn hcoordinate
  refine ((Primrec.vector_get'.to_comp).comp hvector).of_eq ?_
  intro p
  funext j
  simp

theorem euclideanNegIndex_computable (d : ℕ) :
    Computable (euclideanNegIndex d) :=
  euclideanPresentation_ratVectorIndex_computable
    (fun p : Fin d → ℚ => -p) (computable_rational_vector_neg d)

/-- The negated index names the negated centre. -/
theorem euclideanNegIndex_center (d i : ℕ) :
    (euclideanPresentation d).ι (euclideanNegIndex d i) =
      -(euclideanPresentation d).ι i := by
  unfold euclideanNegIndex
  rw [euclideanPresentation_ratVectorIndex_center
    (fun p : Fin d → ℚ => -p) i]
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  funext j
  simp [euclideanPresentation]

/-- Conditional precision complexity of `-e` given `y` is at most that
of `e` given `y`, plus `O(log r)`, uniformly. -/
theorem conditionalPrecisionComplexityNat_neg_le (A : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (e y : PlanePoint) (r a : ℕ),
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (-e) y r a : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A e y r a : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D := by
  let g : ℕ → BitString → BitString → BitString :=
    fun _ X _ => natBits (euclideanNegIndex 2 (decodeBits X))
  have hg : Computable (fun u : (ℕ × BitString) × BitString =>
      g u.1.1 u.1.2 u.2) :=
    natBits_computable.comp
      ((euclideanNegIndex_computable 2).comp
        (decodeBits_computable.comp (Computable.snd.comp Computable.fst)))
  obtain ⟨D, hD, hMap⟩ :=
    advisedConditionalPrecisionComplexityNat_le_of_output_map
      2 2 2 (by decide) (by decide) (by decide) A g hg
  obtain ⟨c₁, h₁⟩ := ordinaryConditional_le_emptyAdvice 2 2 (by decide) (by decide) A
  obtain ⟨c₂, h₂⟩ :=
    advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
      2 2 (by decide) (by decide) A
  refine ⟨D + c₁ + c₂, by positivity, ?_⟩
  intro e y r a
  have hcentre : ∀ i j : ℕ,
      dist ((euclideanPresentation 2).ι i) e < dyadicRadius r →
      dist ((euclideanPresentation 2).ι j) y < dyadicRadius a →
      dist ((euclideanPresentation 2).ι
        (decodeBits
          (g r
            (natBits (euclideanCanonicalIndex 2 i))
            (natBits (euclideanCanonicalIndex 2 j))))) (-e) <
        dyadicRadius r := by
    intro i j hi _
    have hrt : ∀ n : ℕ, decodeBits (natBits n) = n := fun n => by
      simp [natBits, decodeBits_natBits]
    simp only [g, hrt]
    rw [euclideanNegIndex_center, euclideanCanonicalIndex_center, dist_neg_neg]
    exact hi
  have hm := hMap [] r r a (-e) e y hcentre
  have h1 := h₁ (-e) y r a
  have h2 := h₂ [] e y r a
  have h1R : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A (-e) y r a : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (-e) y r a [] : ℝ) + c₁ := by exact_mod_cast h1
  have h2R : (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A e y r a [] : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A e y r a : ℝ) + c₂ := by exact_mod_cast h2
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hc₁ : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  nlinarith [hm, h1R, h2R, hlog, hc₁, hc₂]

/-- C5 is invariant under negating the direction. -/
theorem PinnedConditionC5.neg {A : Set ℕ} {e y : PlanePoint}
    (h : PinnedConditionC5 A e y) : PinnedConditionC5 A (-e) y := by
  obtain ⟨D, _hD, hneg⟩ := conditionalPrecisionComplexityNat_neg_le A
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := h (ε / 2) (by positivity)
  obtain ⟨R₂, hR₂⟩ :=
    eventually_logarithmic_precision_bound D (ε / 2) (by positivity)
  refine ⟨max R₁ R₂, fun r hr => ?_⟩
  have h₁ := hR₁ r (le_trans (le_max_left _ _) hr)
  have h₂ := hR₂ r (le_trans (le_max_right _ _) hr)
  have hup := hneg e y r r
  have hdown := hneg (-e) y r r
  rw [neg_neg] at hdown
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith [h₁.1, h₁.2]

/-- D2 gives the retention condition C4. -/
theorem PinnedDistanceD2.conditionC4 {A : Set ℕ} {x y : PlanePoint} {C : ℕ}
    (h : PinnedDistanceD2 A x y C) : PinnedConditionC4 A x y := by
  refine ⟨C, Nat.cast_nonneg _, 1, fun r hr => ?_⟩
  have hb := PinnedDistanceD2.log_bound h r (by omega)
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  linarith

/-- The paid colored-interval reconstruction (the library's substitute
for Corollary 25) needs only distinctness and D3. -/
theorem pinnedDistanceIntervalReconstruction_of_D3 (A : Set ℕ) (x y : PlanePoint)
    (hxy : x ≠ y) (hD3 : PinnedDistanceD3 A x y) :
    PinnedDistanceIntervalReconstruction A x y := by
  have hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y := by
    have := PinnedConditionC5.neg hD3
    simpa [pinnedOppositeRadialDirection] using this
  apply pinnedDistanceIntervalReconstruction_of_clippedCompetitors A x y
  apply pinnedDistanceClippedCompetitors_of_signedChordCoding A x y
  · exact pinnedConditionC5_mixed_lower (pinnedRadialDirection_unit x y hxy) hC5
  · exact pinnedDistanceSignedChordCoding_of_distinct A x y hxy

/-- **Stull, pinned distances, Theorem 22** (printed hypotheses
D1–D3, relativized to a base oracle `A`).  D1 is carried but unused,
as in the printed proof. -/
theorem stull_pinned_theorem22 (A : Set ℕ) (x y : PlanePoint) (C : ℕ)
    (h : PinnedDistanceTheorem22Hypotheses A x y C) :
    PinnedDistanceTheorem22Conclusion A x y := by
  obtain ⟨hxy, _hD1, hD2, hD3⟩ := h
  have hLocal := pinnedDistanceIntervalReconstruction_of_D3 A x y hxy hD3
  exact PinnedDistanceTheorem22Conclusion.of_eventual_conditional_half A x y
    hD2.conditionC4
    (pinnedDistance_conditional_half_of_interval_reconstruction A x y hLocal)

/-- The printed, unrelativized form (`A = ∅`). -/
theorem stull_pinned_theorem22_printed (x y : PlanePoint) (C : ℕ)
    (h : PinnedDistanceTheorem22Hypotheses ∅ x y C) :
    PinnedDistanceTheorem22Conclusion ∅ x y :=
  stull_pinned_theorem22 ∅ x y C h

end

end Kolmogorov.PointToSet
