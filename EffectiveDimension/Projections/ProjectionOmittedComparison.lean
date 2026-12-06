/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionGridReindex
import EffectiveDimension.Projections.OmittedGridTransfer
import EffectiveDimension.Projections.FibreInformation

/-! # The omitted-grid comparison in the actual spherical coordinates -/

namespace Kolmogorov.PointToSet

open scoped Computability
open Finset

private def projectionRetainedContext {n : ℕ} (π : Equiv.Perm (Fin (2+n)))
    (s : BitString) : BitString :=
  pairCode
    (rationalEuclideanVectorCode (2+n)
      (directionGrid_pad π (rationalEuclideanVectorDecode n (decodeFirst (decodeFirst s)))))
    (pairCode (decodeSecond (decodeFirst s)) (decodeSecond s))

private theorem projectionRetainedContext_computable {n : ℕ}
    (π : Equiv.Perm (Fin (2+n))) :
    Computable (projectionRetainedContext π) := by
  have hA := (directionGrid_pad_computable π).comp
    (decodeFirst_computable.comp decodeFirst_computable)
  have hB := pairCode_computable.comp
    ((decodeSecond_computable.comp decodeFirst_computable).pair decodeSecond_computable)
  exact (pairCode_computable.comp (hA.pair hB)).of_eq (fun _ => rfl)

private theorem projectionRetainedContext_pair {n : ℕ}
    (π : Equiv.Perm (Fin (2+n))) (v : Fin n → ℚ) (Z σ : BitString) :
    projectionRetainedContext π (pairCode (pairCode (rationalEuclideanVectorCode n v) Z) σ) =
      pairCode (rationalEuclideanVectorCode (2+n) (directionGrid_pad π v)) (pairCode Z σ) := by
  simp only [projectionRetainedContext, decodeFirst_pairCode, decodeSecond_pairCode,
    rationalEuclideanVectorDecode_code]

private theorem projectionRadius_eq_zpow (r : ℕ) :
    dyadicRadius r = (2 : ℝ)^(-(r : ℤ)) := by
  rw [zpow_neg, zpow_natCast, dyadicRadius, inv_pow]

/-- The actual omitted canonical word has a logarithmic description
from the competitor grid conditional on the retained canonical
word, source grid and finite advice. The chosen permutation
matches the transverse pair. The small-scale cutoff concerns
only the chosen direction. -/
theorem projectionOmitted_grid_comparison {n : ℕ} (B : Set ℕ)
    (e z : EuclideanSpace ℝ (Fin (2+n))) (hne : ∀ i, e i ≠ 0)
    (heu : ∑ i, (e i)^2 = 1) :
    ∃ (G : ℝ) (U : ℕ), 0 ≤ G ∧
      ∀ (w : EuclideanSpace ℝ (Fin (2+n))) (r k : ℕ) (σ : BitString),
        k ≤ r → U ≤ r - k → inner ℝ e w = inner ℝ e z →
        dyadicRadius k ≤ dist z w →
        ∃ π : Equiv.Perm (Fin (2+n)),
          let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
          let u := r - k
          let Y := rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) u)
          let X := rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) u)
          let Z := rationalEuclideanVectorCode (2+n) (realDyadicGrid z r)
          (oraclePrefixComplexityNat B X (pairCode (pairCode Y Z) σ) : ℝ) ≤
            (advisedConditionalPrecisionComplexityNat (2+n) (2+n) (by omega) (by omega)
              B w z r r σ : ℝ) + G * Real.logb 2 ((r : ℝ) + 2) + G := by
  classical
  let d := 2+n
  have hd : 0 < d := by dsimp [d]; omega
  obtain ⟨l, Q, hl, horacle⟩ := oracle_annular_omitted_grid_le hd B e hne heu
  have ht : Filter.Tendsto dyadicRadius Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : ∀ᶠ a : ℕ in Filter.atTop, dyadicRadius a < l := ht.eventually (gt_mem_nhds hl)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hu
  let I := Equiv.Perm (Fin (2+n))
  choose b hb using fun (π : I) => oracle_condition_map_le B
    (projectionRetainedContext π) (projectionRetainedContext_computable π)
  let S := ∑ π : I, b π
  obtain ⟨K, hK⟩ := advisedConditionalPrecisionComplexity_gridCode_equiv d d hd hd B
  let G := 4 + |Q| + |K| + (S : ℝ)
  refine ⟨G,U,by dsimp only [G]; positivity,?_⟩
  intro w r k σ hkr hUf heq hsep
  have horth : inner ℝ (w-z) e = 0 := by
    rw [inner_sub_left, real_inner_comm e w, real_inner_comm e z, heq, sub_self]
  have hdist : (2 : ℝ)^(-(k : ℤ)) ≤ ‖w-z‖ := by
    rw [← projectionRadius_eq_zpow, ← dist_eq_norm, dist_comm w z]
    exact hsep
  have hprec : (2 : ℝ)^(-((r-k : ℕ) : ℤ)) ≤ l := by
    rw [← projectionRadius_eq_zpow]
    exact (hU (r-k) hUf).le
  obtain ⟨i,j,hij,homit⟩ := horacle w z k r hkr horth hdist hprec
  obtain ⟨π,_,_,hplace⟩ := directionGrid_places_pair e i j hij
  let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
  let u := r-k
  let y := realDyadicGrid (sphereRetainedBlock v) u
  let f := directionGrid_pad π y
  have hcoord (a : Fin (2+n)) (ha : a ≠ i) (hb' : a ≠ j) :
      |e a - (f a : ℝ)| ≤ (2 : ℝ)^(-(u : ℤ)) := by
    have hq : f a = realDyadicGrid e u a := (hplace u).2.2.2.2 a ha hb'
    rw [hq, ← projectionRadius_eq_zpow]
    obtain ⟨h₀,h₁⟩ := realDyadicFloor_error (e a) u
    change |e a - (realDyadicFloor (e a) u : ℝ)| ≤ dyadicRadius u
    rw [abs_of_nonneg h₀]
    exact h₁.le
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun a => if a = 0 then e i else e j)
  have hp : realDyadicGrid (sphereOmittedPair v) u = realDyadicGrid p u := by
    funext a
    fin_cases a
    · exact (hplace u).1
    · exact (hplace u).2.1
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) u)
  let Y := rationalEuclideanVectorCode n y
  let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
  let W := rationalEuclideanVectorCode d (realDyadicGrid w r)
  let L := Real.logb 2 ((r : ℝ)+2)
  have hdecode := homit f σ hcoord
  change (oraclePrefixComplexityNat B (rationalEuclideanVectorCode 2 (realDyadicGrid p u))
      (pairCode (rationalEuclideanVectorCode d f) (pairCode Z σ)) : ℝ) ≤
    (oraclePrefixComplexityNat B W (pairCode Z σ) : ℝ) + 4*L + Q at hdecode
  rw [← hp] at hdecode
  have hpad := hb π X (pairCode (pairCode Y Z) σ)
  rw [projectionRetainedContext_pair] at hpad
  have hpad' : (oraclePrefixComplexityNat B X (pairCode (pairCode Y Z) σ) : ℝ) ≤
      (oraclePrefixComplexityNat B X (pairCode (rationalEuclideanVectorCode d f) (pairCode Z σ)) : ℝ) + b π := by
    exact_mod_cast hpad
  have hsum : (b π : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast (single_le_sum (f := b) (fun a _ => Nat.zero_le (b a)) (mem_univ π))
  have hcond := (hK σ w z r r).2
  simp only [max_self] at hcond
  change (oraclePrefixComplexityNat B W (pairCode Z σ) : ℝ) ≤
    (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ) + K*L+K at hcond
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  refine ⟨π,?_⟩
  change (oraclePrefixComplexityNat B X (pairCode (pairCode Y Z) σ) : ℝ) ≤
    (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ) + G*L+G
  dsimp only [G]
  linarith only [hpad', hdecode, hcond, hsum, le_abs_self Q, le_abs_self K,
    mul_le_mul_of_nonneg_right (le_abs_self K) hL,
    mul_nonneg (abs_nonneg Q) hL, mul_nonneg (Nat.cast_nonneg (α := ℝ) S) hL]

end Kolmogorov.PointToSet
