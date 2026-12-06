/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FibreQuery
import EffectiveDimension.Projections.FibreRefinement
import EffectiveDimension.Projections.FibreAdvice
import Mathlib.Tactic.Linarith

/-! # Scalar max–min and first-hit refinement -/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- Given the annular competitor lower bound, scalar precision and the
direction oracle suffice to refine the source. The fixed base oracle
performs the enumeration under its source budget. The stronger oracle
describes the selected hit from the scalar word and the finite advice. -/
theorem fibreScalar_source_refinement {d : ℕ} (hd : 0 < d) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (σ : BitString) (r a j : ℕ) (η α β δ J D : ℝ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        dist ((euclideanPresentation d).ι j) z < dyadicRadius a →
        0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
        (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
          (η + α) * (r : ℝ) + J * L + J →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        (advisedPrecisionComplexityNat d O z r
          (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) z r a σ : ℝ) +
          (d : ℝ) * (((α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)) / δ) +
          E * L + E := by
  have hM0 : 0 ≤ (M : ℝ) := by
    linarith only [hM, norm_nonneg (rationalEuclideanPoint c)]
  obtain ⟨C, E, hC, hE, href⟩ :=
    fibreSearchOutput_source_refinement d hd B O c M hM0
  obtain ⟨Q, hquery⟩ := fibreQuery_from_scalar_maxMin hd B O hBO e z he heO c M hc hM
  refine ⟨C, E + 6 + |Q|, hC, by linarith only [hE, abs_nonneg Q], ?_⟩
  intro σ r a j η α β δ J D
  dsimp only
  intro hr hsmall hj hδ hα hβ hJ hD hup hlo
  obtain ⟨v, t, word, hv, ht, hw, hdesc⟩ := hquery σ r a j hr hj
  have h' :=
    href v t r σ (pairCode (natBits (euclideanCanonicalIndex d j)) σ)
      word _ e z η α β δ J D he hv.le ht hc hsmall hw hδ hα hβ hJ hD hup hlo
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  linarith only [h', hdesc, le_abs_self Q, mul_nonneg (abs_nonneg Q) hlog]


/-- No centre code remains in the description. A chosen centre is used
inside the scalar max–min and then eliminated at constant cost.
This closes the decoder side of the relative projection inequality;
the annular lower bound remains a hypothesis. -/
theorem fibreScalar_source_refinement_centreFree {d : ℕ}
    (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (σ : BitString) (r : ℕ) (η α β δ J D : ℝ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
        (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
          (η + α) * (r : ℝ) + J * L + J →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        (advisedPrecisionComplexityNat d O z r σ : ℝ) ≤
          (advisedPrecisionComplexityNat 1 O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) r σ : ℝ) +
          (d : ℝ) * (((α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)) / δ) +
          E * L + E := by
  obtain ⟨C, E, hC, hE, href⟩ := fibreScalar_source_refinement hd B O hBO e z he heO c M hc hM
  let j := euclideanPointIndex z 0
  have hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius 0 :=
    euclideanPointIndex_spec z 0
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_fix_condition O
    (natBits (euclideanCanonicalIndex d j))
  obtain ⟨b, hb⟩ := advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat_uniform O
  let F := E + (a : ℝ) + (b : ℝ)
  refine ⟨C, F, hC, by dsimp [F]; positivity, ?_⟩
  intro σ r η α β δ J D
  dsimp only
  intro hr hsmall hδ hα hβ hJ hD hup hlo
  have h := href σ r 0 j η α β δ J D hr hsmall hj hδ hα hβ hJ hD hup hlo
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)
  have ha' : (advisedPrecisionComplexityNat d O z r σ : ℝ) ≤
      (advisedPrecisionComplexityNat d O z r
        (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) + a := by
    exact_mod_cast ha d z r σ
  have hb' : (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O y z r 0 σ : ℝ) ≤
      (advisedPrecisionComplexityNat 1 O y r σ : ℝ) + b := by
    exact_mod_cast hb 1 d (by decide) hd y z r 0 σ
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change _ ≤ (advisedPrecisionComplexityNat 1 O y r σ : ℝ) + _ + F * _ + F
  dsimp only [F]
  linarith only [h, ha', hb',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hlog,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hlog]

end Kolmogorov.PointToSet
