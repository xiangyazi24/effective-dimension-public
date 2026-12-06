/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.CoarseRefinement
import EffectiveDimension.Projections.FibreSearch
import Mathlib.Tactic.Linarith

/-! # Dyadic annulus selection and fibre refinement -/

namespace Kolmogorov.PointToSet

/-- A distance below one either is within the finest radius or lies in
exactly the type of dyadic annulus used by the competitor inequality. -/
theorem dyadicAnnulus_or_near {x : ℝ} {r : ℕ} (hx : x < 1) :
    x < dyadicRadius r ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ dyadicRadius k ≤ x ∧ x < dyadicRadius (k - 1) := by
  classical
  by_cases hnear : x < dyadicRadius r
  · exact Or.inl hnear
  right
  have hhit : ∃ k : ℕ, dyadicRadius k ≤ x := ⟨r, le_of_not_gt hnear⟩
  let k := Nat.find hhit
  have hkr : k ≤ r := Nat.find_min' hhit (le_of_not_gt hnear)
  have hl : dyadicRadius k ≤ x := Nat.find_spec hhit
  have hk : 1 ≤ k := by
    by_contra! hk
    have hzero : k = 0 := by omega
    rw [hzero] at hl
    have h0 : dyadicRadius 0 = 1 := by simp [dyadicRadius]
    linarith
  have hprev : ¬ dyadicRadius (k - 1) ≤ x :=
    Nat.find_min hhit (by change k - 1 < k; omega)
  exact ⟨k, hk, hkr, hl, lt_of_not_ge hprev⟩

private theorem fibreRadius_prev {k : ℕ} (hk : 1 ≤ k) :
    dyadicRadius (k - 1) = 2 * dyadicRadius k := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_one_sub_one, dyadicRadius, pow_succ]
    field_simp

/-- Choose the fine scale for a near hit and the first qualifying
annular scale otherwise. The rational centre of the hit is then
within a fixed multiple of the chosen radius. -/
theorem fibreCentre_coarse_scale {d : ℕ}
    (z w : EuclideanSpace ℝ (Fin d)) (p : Fin d → ℚ)
    (r : ℕ) (M δ W : ℝ) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hunit : dist z w < 1)
    (hclose : dist (rationalEuclideanPoint p) w ≤ M * dyadicRadius r)
    (hann : ∀ k : ℕ, 1 ≤ k → k ≤ r → dyadicRadius k ≤ dist z w →
      dist z w < dyadicRadius (k - 1) → δ * ((r - k : ℕ) : ℝ) ≤ W) :
    ∃ s : ℕ, s ≤ r ∧ δ * ((r - s : ℕ) : ℝ) ≤ W ∧
      dist (rationalEuclideanPoint p) z ≤ (M + 2) * dyadicRadius s := by
  have hrad : ∀ u : ℕ, 0 < dyadicRadius u := dyadicRadius_pos
  have htri := dist_triangle (rationalEuclideanPoint p) w z
  rw [dist_comm w z] at htri
  rcases dyadicAnnulus_or_near (r := r) hunit with hn | ⟨k, hk, hkr, hlo, hhi⟩
  · refine ⟨r, le_rfl, by simpa using hW, ?_⟩
    linarith only [hclose, htri, hn, hrad r]
  · refine ⟨k, hkr, hann k hk hkr hlo hhi, ?_⟩
    have hc := hclose.trans <|
      mul_le_mul_of_nonneg_left (dyadicRadius_antitone hkr) hM
    rw [fibreRadius_prev hk] at hhi
    linarith only [hc, htri, hhi]

/-- The actual rational hit centre, rather than its noncomputable
exact-fibre correction, can be used for refinement of the source.
The annular loss budget is charged once; near hits spend no bits
in the dimension-times-extra-precision term. -/
theorem advisedPrecisionComplexityNat_le_fibreCentre
    (d : ℕ) (hd : 0 < d) (A : Set ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : BitString) (z w : EuclideanSpace ℝ (Fin d)) (p : Fin d → ℚ)
        (r : ℕ) (δ W : ℝ), 0 < δ → 0 ≤ W →
        dist z w < 1 →
        dist (rationalEuclideanPoint p) w ≤ M * dyadicRadius r →
        (∀ k : ℕ, 1 ≤ k → k ≤ r → dyadicRadius k ≤ dist z w →
          dist z w < dyadicRadius (k - 1) → δ * ((r - k : ℕ) : ℝ) ≤ W) →
        (advisedPrecisionComplexityNat d A z r σ : ℝ) ≤
          (oraclePrefixComplexityNat A (rationalEuclideanVectorCode d p) σ : ℝ) +
            (d : ℝ) * (W / δ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := advisedPrecisionComplexityNat_le_coarse_rationalCode
    d hd A (M + 2)
  refine ⟨|c|, abs_nonneg c, ?_⟩
  intro σ z w p r δ W hδ hW hunit hclose hann
  obtain ⟨s, hsr, hs, hp⟩ := fibreCentre_coarse_scale z w p r M δ W
    hM hW hunit hclose hann
  have hstep : (r : ℝ) - (s : ℝ) ≤ W / δ := by
    apply (le_div_iff₀ hδ).2
    rw [← Nat.cast_sub hsr, mul_comm]
    exact hs
  have hdstep := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) d)
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  linarith only [hc σ z p r s hsr hp, hdstep, le_abs_self c,
    mul_le_mul_of_nonneg_right (le_abs_self c) hl]


/-- Refine the source from the actual first-hit output under the
annular competitor inequality. The hit is described over the chosen
output oracle; the search and competitor budget use the base oracle. -/
theorem fibreSearchOutput_source_refinement
    (d : ℕ) (hd : 0 < d) (B A : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (hM : 0 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (v : Fin d → ℚ) (t : ℚ) (r : ℕ) (σ τ word : BitString) (budget : ℕ)
        (e z : EuclideanSpace ℝ (Fin d)) (η α β δ J D : ℝ),
      let L := Real.logb 2 ((r : ℝ) + 2)
      ‖e‖ = 1 →
      dist (rationalEuclideanPoint v) e ≤ dyadicRadius r →
      |inner ℝ e z - (t : ℝ)| < dyadicRadius r →
      dist (rationalEuclideanPoint c) z < 1/8 →
      ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
      word ∈ fibreSearchOutput d B c M σ (fibreSearchQuery v t r) budget →
      0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
      (budget : ℝ) ≤ (η + α) * (r : ℝ) + J * L + J →
      (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
        inner ℝ e w = inner ℝ e z →
        dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
        η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
          (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
      (advisedPrecisionComplexityNat d A z r τ : ℝ) ≤
        (oraclePrefixComplexityNat A word τ : ℝ) +
          (d : ℝ) * (((α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)) / δ) +
          E * L + E := by
  let Q : ℝ := (M : ℝ) + ‖rationalEuclideanPoint c‖ + 2
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    linarith only [hM, norm_nonneg (rationalEuclideanPoint c)]
  obtain ⟨C, hC, hcost⟩ := fibreSearchOutput_exact_cost d hd B c M hM
  obtain ⟨F, hF, href⟩ := advisedPrecisionComplexityNat_le_fibreCentre d hd A Q hQ
  let canon : BitString → BitString :=
    fun s => rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d s)
  obtain ⟨a, ha⟩ := oracle_output_map_le A canon
    ((rationalEuclideanVectorCode_computable d).comp (rationalEuclideanVectorDecode_computable d))
  refine ⟨C, F + (a : ℝ), hC, add_nonneg hF (Nat.cast_nonneg a), ?_⟩
  intro v t r σ τ word budget e z η α β δ J D
  dsimp only
  intro he hv ht hc hsmall hw hδ hα hβ hJ hD hup hlo
  obtain ⟨w, hproj, hdist, hbudget⟩ := hcost v t r σ word budget e z he hv ht hw
  obtain ⟨hcoarse, _⟩ := (fibreSearchTest_query_iff d c v M t r word).1
    (fibreSearchOutput_sound d B c M σ (fibreSearchQuery v t r) budget word hw).1
  let p := rationalEuclideanVectorDecode d word
  have hwp : dist w (rationalEuclideanPoint p) ≤ 1/2 := by
    rw [dist_comm]
    exact hdist.trans hsmall
  have hunit : dist w z < 1 := by
    linarith only [dist_triangle w (rationalEuclideanPoint p) z,
      dist_triangle (rationalEuclideanPoint p) (rationalEuclideanPoint c) z, hwp, hcoarse, hc]
  let L := Real.logb 2 ((r : ℝ) + 2)
  let W := (α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcoef : 0 ≤ J + C + D := by linarith only [hJ, hC, hD]
  have hW : 0 ≤ W :=
    add_nonneg (add_nonneg
      (mul_nonneg (add_nonneg hα hβ) (Nat.cast_nonneg r)) (mul_nonneg hcoef hL)) hcoef
  have hann : ∀ k : ℕ, 1 ≤ k → k ≤ r → dyadicRadius k ≤ dist z w →
      dist z w < dyadicRadius (k - 1) → δ * ((r - k : ℕ) : ℝ) ≤ W := by
    intro k hk hkr hlo' hhi'
    dsimp [W, L]
    linarith only [hbudget, hup, hlo w k hk hkr hproj hunit hlo' hhi']
  have hprec := href τ z w p r δ W hδ hW (by simpa only [dist_comm] using hunit) hdist hann
  have hcode :
      (oraclePrefixComplexityNat A (rationalEuclideanVectorCode d p) τ : ℝ) ≤
        (oraclePrefixComplexityNat A word τ : ℝ) + a := by
    change (oraclePrefixComplexityNat A (canon word) τ : ℝ) ≤ _
    exact_mod_cast ha word τ
  change (advisedPrecisionComplexityNat d A z r τ : ℝ) ≤
    (oraclePrefixComplexityNat A word τ : ℝ) + (d : ℝ) * (W / δ) +
      (F + (a : ℝ)) * L + (F + (a : ℝ))
  linarith only [hprec, hcode, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hL]

end Kolmogorov.PointToSet
