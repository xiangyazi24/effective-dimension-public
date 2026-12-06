/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidencePrecision
import EffectiveDimension.Projections.RadialLineCharts

/-!
# Chart changes and logarithmic perturbations of the window hypotheses

The joining line of a pin and a target is read in one of two coordinate
charts (`radialChartPoint`). Theorems 3.5 and 3.7 are applied to the chart
points, while the line-information inequalities use the original points.
The chart change is a computable map of grid codes, so it changes
complexities by `O(log)`; and the window hypotheses `hT35`, `hT37` of
`radial_window_elimination` are stable under such perturbations.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The chart change on rational grid codes. -/
noncomputable def chartCode (t : Bool) (s : BitString) : BitString :=
  if t then rationalEuclideanVectorCode 2 (fun j => rationalEuclideanVectorDecode 2 s (Fin.rev j))
  else s

theorem chartCode_computable (t : Bool) : Computable (chartCode t) := by
  cases t
  · exact Computable.id.of_eq (fun s => by simp [chartCode])
  · have hv : Computable (fun s : BitString => fun j : Fin 2 =>
        rationalEuclideanVectorDecode 2 s (Fin.rev j)) := by
      apply computable_rational_coordinates
      intro j
      exact Computable.fin_app.comp (rationalEuclideanVectorDecode_computable 2)
        (Computable.const (Fin.rev j))
    exact ((rationalEuclideanVectorCode_computable 2).comp hv).of_eq
      (fun s => by simp [chartCode])

theorem planeGridCode_chart (t : Bool) (z : PlanePoint) (r : ℕ) :
    planeGridCode (radialChartPoint t z) r = chartCode t (planeGridCode z r) := by
  cases t
  · simp [chartCode, radialChartPoint]
  · simp only [chartCode, planeGridCode, rationalEuclideanVectorDecode_code, ite_true]
    congr 1
    funext j
    fin_cases j <;> simp [realDyadicGrid, radialChartPoint]

/-- The chart change costs `O(log r)` in precision complexity. -/
theorem chart_precision_transfer (A : Set ℕ) (t : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : PlanePoint) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation 2) A (radialChartPoint t z)
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) +
          C * windowLog r + C := by
  obtain ⟨cE, hE⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨co, ho⟩ := oracle_output_map_le A (chartCode t) (chartCode_computable t)
  refine ⟨8 + 2 * |cE| + co, by positivity, fun z r => ?_⟩
  have e1 := (hE (radialChartPoint t z) r).1
  have e2 := (hE z r).2
  have e3 := ho (planeGridCode z r) []
  rw [← planeGridCode_chart] at e3
  have e3' : (oracleComplexity A (planeGridCode (radialChartPoint t z) r) : ℝ) ≤
      (oracleComplexity A (planeGridCode z r) : ℝ) + co := by exact_mod_cast e3
  change _ ≤ (oracleComplexity A (planeGridCode (radialChartPoint t z) r) : ℝ) + _ + _ at e1
  change (oracleComplexity A (planeGridCode z r) : ℝ) ≤ _ at e2
  have hL := windowLog_nonneg r
  have hw : Real.logb 2 ((r:ℝ) + 2) = windowLog r := rfl
  rw [hw] at e1 e2
  have : 8 * windowLog r ≤ (8 + 2 * |cE| + co) * windowLog r :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg cE, Nat.cast_nonneg (α := ℝ) co]) hL
  linarith [le_abs_self cE]

/-- The chart change of the condition costs `O(log)` in conditional
precision complexity. -/
theorem chart_conditional_transfer (A : Set ℕ) (t : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ z : PlanePoint) (m n : ℕ), m ≤ n →
      (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ℓ z m n : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ℓ (radialChartPoint t z) m n : ℝ) +
          C * windowLog n + C := by
  obtain ⟨CM, hCM0, hCM⟩ := conditionalGrid_mixed_equiv 2 2 two_pos two_pos A
  obtain ⟨co, ho⟩ := oracle_condition_map_le A (chartCode t) (chartCode_computable t)
  refine ⟨2 * CM + co, by positivity, fun ℓ z m n hmn => ?_⟩
  obtain ⟨e1, -⟩ := hCM ℓ z m n
  obtain ⟨-, e2⟩ := hCM ℓ (radialChartPoint t z) m n
  simp only [Nat.max_eq_right hmn] at e1 e2
  have e3 := ho (planeGridCode ℓ m) (planeGridCode z n)
  rw [← planeGridCode_chart] at e3
  have e3' : (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode z n) : ℝ) ≤
      (oraclePrefixComplexityNat A (planeGridCode ℓ m)
        (planeGridCode (radialChartPoint t z) n) : ℝ) + co := by exact_mod_cast e3
  change _ ≤ (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode z n) : ℝ) + _ + _
    at e1
  change (oraclePrefixComplexityNat A (planeGridCode ℓ m)
    (planeGridCode (radialChartPoint t z) n) : ℝ) ≤ _ at e2
  have hw : Real.logb 2 ((n:ℝ) + 2) = windowLog n := rfl
  rw [hw] at e1 e2
  have hL := windowLog_nonneg n
  have : CM * windowLog n + CM * windowLog n = (2 * CM) * windowLog n := by ring
  have : (2 * CM) * windowLog n ≤ (2 * CM + co) * windowLog n :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) co]) hL
  linarith

/-! ### Stability of the window hypotheses -/

/-- `hT37` survives a logarithmic increase of the conditional sequence. -/
theorem hT37_of_log_le (KL : ℕ → ℝ) (KLy KLy' : ℕ → ℕ → ℝ) (b C : ℝ) (hC : 0 ≤ C)
    (hle : ∀ m n : ℕ, m ≤ n → KLy m n ≤ KLy' m n + C * windowLog n + C)
    (hT : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ((∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n → s * m ≤ KLy' m n) →
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → KLy' n n + (phi b s - ε) * n ≤ KL n)) :
    ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ((∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n → s * m ≤ KLy m n) →
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → KLy n n + (phi b s - ε) * n ≤ KL n) := by
  intro s hs ε hε
  set μ := min (s/2) (ε/4) with hμ
  have hμ0 : 0 < μ := lt_min (by linarith) (by linarith)
  have hμ1 : μ ≤ s/2 := min_le_left _ _
  have hμ2 : μ ≤ ε/4 := min_le_right _ _
  have hphi : phi b s - ε/4 ≤ phi b (s - μ) :=
    renWangExponent_perturb (s := s) (t := b) (by linarith) (by linarith) hε
  obtain ⟨θ, hθ, hθ₁, himp⟩ := hT (s - μ) (by linarith) (ε/2) (by linarith)
  refine ⟨θ, hθ, hθ₁, ?_⟩
  rintro ⟨N, hwin⟩
  obtain ⟨R₁, hR₁⟩ := eventually_log_add_le C C (μ * θ) hC (by positivity)
  obtain ⟨N', hN'⟩ := himp ⟨N + R₁, fun n m hn hm1 hm2 => by
    have h := hwin n m (by omega) hm1 hm2
    have h' := hle m n hm2
    have hR := hR₁ n (by omega)
    have hθm : μ * (θ * n) ≤ μ * m := mul_le_mul_of_nonneg_left hm1 hμ0.le
    have e : μ * θ * (n:ℝ) = μ * (θ * n) := by ring
    have e' : (s - μ) * (m:ℝ) = s * m - μ * m := by ring
    unfold windowLog at h'
    linarith⟩
  obtain ⟨R₂, hR₂⟩ := eventually_log_add_le C C (ε/4) hC (by positivity)
  refine ⟨N' + R₂, fun n hn => ?_⟩
  have h := hN' n (by omega)
  have h' := hle n n le_rfl
  have hR := hR₂ n (by omega)
  have hmul : (phi b s - ε) * (n:ℝ) + (ε/4) * n ≤ (phi b (s - μ) - ε/2) * n := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  unfold windowLog at h'
  linarith

/-- `hT35` survives a logarithmic increase of the conditional sequence. -/
theorem hT35_of_log_le (KL KLx KLx' : ℕ → ℝ) (a u C : ℝ) (hC : 0 ≤ C)
    (hle : ∀ m : ℕ, KLx m ≤ KLx' m + C * windowLog m + C)
    (hT : ∀ s : ℝ, 0 < s → s < u → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → KLx' m + (phi a s - ε) * m ≤ KL m) :
    ∀ s : ℝ, 0 < s → s < u → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → KLx m + (phi a s - ε) * m ≤ KL m := by
  intro s hs hsu ε hε
  obtain ⟨N, hN⟩ := hT s hs hsu (ε/2) (by linarith)
  obtain ⟨R, hR⟩ := eventually_log_add_le C C (ε/2) hC (by positivity)
  refine ⟨N + R, fun m hm => ?_⟩
  have h := hN m (by omega)
  have h' := hle m
  have hr := hR m (by omega)
  have e : (phi a s - ε) * (m:ℝ) = (phi a s - ε/2) * m - ε/2 * m := by ring
  unfold windowLog at h'
  linarith

/-- An eventual linear lower bound survives a logarithmic loss. -/
theorem dim_lower_of_log_le (K K' : ℕ → ℝ) (b C : ℝ) (hC : 0 ≤ C)
    (hle : ∀ m : ℕ, K m ≤ K' m + C * windowLog m + C)
    (h : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (b - δ) * (m:ℝ) ≤ K m) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (b - δ) * (m:ℝ) ≤ K' m := by
  intro δ hδ
  obtain ⟨N, hN⟩ := h (δ/2) (by linarith)
  obtain ⟨R, hR⟩ := eventually_log_add_le C C (δ/2) hC (by positivity)
  refine ⟨N + R, fun m hm => ?_⟩
  have h1 := hN m (by omega)
  have h2 := hle m
  have h3 := hR m (by omega)
  have e : (b - δ) * (m:ℝ) = (b - δ/2) * m - δ/2 * m := by ring
  unfold windowLog at h2
  linarith

end Kolmogorov.PointToSet
