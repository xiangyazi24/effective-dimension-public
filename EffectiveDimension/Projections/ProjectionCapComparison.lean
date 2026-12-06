/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.ProjectionCapProfile
import EffectiveDimension.Projections.FibreScalarRefinement
import EffectiveDimension.Projections.RetainRow
import EffectiveDimension.Projections.FibreChain

/-! # Projection scale inequality from the annular comparison -/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

/-- At any noninterference scale the capped fibre decoder transfers
complexity to the ordinary scalar projection. This uses the
finite-grid direction slope of one minus loss, not an assumption
of logarithmic deficiency. The annular information inequality is
the remaining input from direction reconstruction. -/
theorem projection_precision_lower_of_annular
    {d : ℕ} (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (η loss : ℝ) (hη : 0 ≤ η) (hδ : 0 < 1 - loss - η)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation d) B z).1)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (D ε : ℝ) (r : ℕ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        let δ := 1 - loss - η
        let E := H + ((d : ℝ) / δ) * D
        let σ := advisedCapAdvice d hd B z η r
        0 ≤ D → 0 ≤ ε →
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (k : ℝ) + (1 - loss) * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        η * (r : ℝ) - (1 + (d : ℝ) / δ) * (ε * (r : ℝ)) - (E * L + E) ≤
          (precisionComplexityNat (euclideanPresentation 1) O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  let δ : ℝ := 1 - loss - η
  have hΔ : 0 < δ := hδ
  let Q : ℝ := (d : ℝ) / δ
  have hQ : 0 ≤ Q := div_nonneg (Nat.cast_nonneg d) hΔ.le
  obtain ⟨J, hJ, hprof⟩ := projectionCapProfile_of_lowerDimension d hd B z η hη hηdim
  obtain ⟨T, hT, hretain⟩ := advisedCap_retention_at d hd B O hBO z
  obtain ⟨C, E, hC, hE, href⟩ :=
    fibreScalar_source_refinement_centreFree hd B O hBO e z he heO c M hc hM
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 1 O
  let H : ℝ := J + T + E + Q * (J + C) + (a : ℝ)
  refine ⟨H, ?_, ?_⟩
  · dsimp only [H]
    have h := mul_nonneg hQ (add_nonneg hJ hC)
    linarith only [hJ, hT, hE, h, Nat.cast_nonneg (α := ℝ) a]
  intro D ε r
  dsimp only
  intro hD hε hr hsmall hni hann
  let L := Real.logb 2 ((r : ℝ) + 2)
  let σ := advisedCapAdvice d hd B z η r
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hupper :
      (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
        (η + 0) * (r : ℝ) + J * L + J := by
    simpa only [add_zero, σ, L] using (hprof r).1
  have hlow := (hprof r).2 r le_rfl
  have hret := hretain η ε hη r hni
  have hann' (w : EuclideanSpace ℝ (Fin d)) (k : ℕ)
      (hk : 1 ≤ k) (hkr : k ≤ r) (heq : inner ℝ e w = inner ℝ e z)
      (hu : dist w z < 1) (hlo : dyadicRadius k ≤ dist z w)
      (hhi : dist z w < dyadicRadius (k - 1)) :
      η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (D * L + D) ≤
        (advisedPrecisionComplexityNat d B w r σ : ℝ) := by
    have h := hann w k hk hkr heq hu hlo hhi
    convert h using 1
    rw [Nat.cast_sub hkr]
    dsimp only [δ]
    ring
  have hh := href σ r η 0 ε δ J D hr hsmall hΔ le_rfl hε hJ hD hupper hann'
  have hh' :
      (advisedPrecisionComplexityNat d O z r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 1 O y r σ : ℝ) +
          Q * ((ε * (r : ℝ)) + (J + C + D) * L + (J + C + D)) + E * L + E := by
    simpa only [y, L, zero_add, ← mul_div_assoc, Q, div_mul_eq_mul_div] using hh
  have hscalar : (advisedPrecisionComplexityNat 1 O y r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) O y (dyadicRadius r) : ℝ) + a := by
    exact_mod_cast ha σ y r
  change η * (r : ℝ) - (1 + Q) * (ε * (r : ℝ)) - ((H + Q * D) * L + (H + Q * D)) ≤ _
  dsimp only [H]
  linarith only [hh', hret, hlow, hscalar, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hL]


/-- Package the two-scale chain rule, the capped source profile, and
the scalar reconstruction. The sole pointwise information hypothesis
is now the mixed-precision conditional competitor lower bound with
finite direction slope. No direction-oracle deficiency assertion is
hidden in the use of the cap or refinement. -/
theorem projection_precision_lower_of_conditional
    {d : ℕ} (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (η loss : ℝ) (hη : 0 ≤ η) (hδ : 0 < 1 - loss - η)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation d) B z).1)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (D ε : ℝ) (r : ℕ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        let Q := (d : ℝ) / (1 - loss - η)
        let E := H + Q * D
        let σ := advisedCapAdvice d hd B z η r
        0 ≤ D → 0 ≤ ε →
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          (1 - loss) * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (D * L + D) ≤
            (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ)) →
        η * (r : ℝ) - (1 + Q) * (ε * (r : ℝ)) - (E * L + E) ≤
          (precisionComplexityNat (euclideanPresentation 1) O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  obtain ⟨C, hC, hproj⟩ :=
    projection_precision_lower_of_annular hd B O hBO e z he heO η loss hη hδ hηdim c M hc hM
  obtain ⟨J, hJ, hprof⟩ := projectionCapProfile_of_lowerDimension d hd B z η hη hηdim
  obtain ⟨T, hT, hchain⟩ := advisedCoarse_add_conditional_le_nearby_precision hd B z
  let Q : ℝ := (d : ℝ) / (1 - loss - η)
  have hQ : 0 ≤ Q := div_nonneg (Nat.cast_nonneg d) hδ.le
  refine ⟨C + Q * (J + T), add_nonneg hC (mul_nonneg hQ (add_nonneg hJ hT)), ?_⟩
  intro D ε r
  dsimp only
  intro hD hε hr hsmall hni hcond
  have htot : 0 ≤ J + T + D := add_nonneg (add_nonneg hJ hT) hD
  let L := Real.logb 2 ((r : ℝ) + 2)
  let σ := advisedCapAdvice d hd B z η r
  have hAnn (w : EuclideanSpace ℝ (Fin d)) (k : ℕ)
      (hk : 1 ≤ k) (hkr : k ≤ r) (heq : inner ℝ e w = inner ℝ e z)
      (hunit : dist w z < 1) (hlo : dyadicRadius k ≤ dist z w)
      (hhi : dist z w < dyadicRadius (k - 1)) :
      η * (k : ℝ) + (1 - loss) * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) -
        ((J + T + D) * L + (J + T + D)) ≤
          (advisedPrecisionComplexityNat d B w r σ : ℝ) := by
    have hh : dyadicRadius (k - 1) = 2 * dyadicRadius k := by
      cases k with
      | zero => omega
      | succ k =>
        simp only [Nat.add_one_sub_one, dyadicRadius, pow_succ]
        field_simp
    have hnear : dist w z < 2 * dyadicRadius k := by
      rw [dist_comm, ← hh]
      exact hhi
    linarith only [(hprof r).2 k hkr, hchain w σ k r hkr hnear,
      hcond w k hk hkr heq hunit hlo hhi]
  have hfinal := hproj (J + T + D) ε r htot hε hr hsmall hni hAnn
  have hcombine : C + Q * (J + T) + Q * D = C + Q * (J + T + D) := by ring
  change _ - ((C + Q * (J + T) + Q * D) * L + (C + Q * (J + T) + Q * D)) ≤ _
  rw [hcombine]
  exact hfinal

end Kolmogorov.PointToSet
