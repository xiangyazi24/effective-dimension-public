/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullLineCharts
import EffectiveDimension.Projections.RadialLineCharts
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Line.PointsOnLines

/-!
# Pointwise effective dimension in line charts

Csörnyei–Stull, arXiv:2508.18228v4, Theorems 3.5 and 3.7.
Changing the chart of the pin permutes its dyadic grid coordinates.
The line can be encoded in either chart, including the vertical chart.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal

noncomputable section

local notation "K[" A "," z "," r "]" =>
  (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ)

local notation "C[" A "," z "," x "," m "," n "]" =>
  (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A z x m n : ℝ)

local notation "L[" n "]" => Real.logb 2 ((n : ℝ) + 2)

local notation "dim[" A "," x "]" =>
  Prod.fst (staticPointDimensions (euclideanPresentation 2) A x)

/-- Computing the swapped grid code just interchanges its two rational
coordinates. -/
private def chartGridSwap (code : BitString) : BitString :=
  rationalEuclideanVectorCode 2 (fun i => rationalEuclideanVectorDecode 2 code (if i = 0 then 1 else 0))

private theorem chartGridSwap_computable : Computable chartGridSwap :=
  (rationalEuclideanVectorCode_computable 2).comp
    (computable_rational_coordinates _ (fun i =>
      Computable.fin_app.comp (rationalEuclideanVectorDecode_computable 2)
        (Computable.const (if i = 0 then 1 else 0))))

private theorem chartGridSwap_spec (x : PlanePoint) (n : ℕ) :
    chartGridSwap (planeGridCode x n) = planeGridCode (radialChartPoint true x) n := by
  unfold chartGridSwap planeGridCode
  rw [show rationalEuclideanVectorDecode 2
      (rationalEuclideanVectorCode 2 (realDyadicGrid x n)) = realDyadicGrid x n from
        rationalEuclideanVectorDecode_code 2 _]
  congr 1
  funext i
  fin_cases i <;> simp [radialChartPoint, realDyadicGrid]

/-- A coordinate interchange of the pin changes unconditional complexity
of the pin, and mixed precision conditioning on it, by logarithmic
overhead in either direction. -/
theorem radialChartPoint_precision_transfer (A : Set ℕ) (t : Bool) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ x n, K[A,radialChartPoint t x,n] ≤ K[A,x,n] + c * L[n] + c) ∧
      (∀ ℓ x m n, m ≤ n →
        C[A,ℓ,x,m,n] ≤ C[A,ℓ,radialChartPoint t x,m,n] + c * L[n] + c) := by
  cases t
  · exact ⟨0, le_rfl, fun x n => by simp [radialChartPoint],
      fun ℓ x m n _ => by simp [radialChartPoint]⟩
  · obtain ⟨a, ha⟩ := oracle_output_map_le A _ chartGridSwap_computable
    obtain ⟨b, hb⟩ := oracle_condition_map_le A _ chartGridSwap_computable
    obtain ⟨e, he⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
    obtain ⟨d, hd, hmix⟩ := conditionalGrid_mixed_equiv 2 2 two_pos two_pos A
    let c := 8 + 2 * d + (a : ℝ) + b + 2 * |e|
    have hc₁ : 8 ≤ c := by
      dsimp [c]
      linarith [abs_nonneg e, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    have hc₂ : 2 * d ≤ c := by
      dsimp [c]
      linarith [abs_nonneg e, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    refine ⟨c, by linarith, ?_, ?_⟩
    · intro x n
      have h := ha (planeGridCode x n) []
      rw [chartGridSwap_spec] at h
      have h' : (oraclePrefixComplexityNat A (planeGridCode (radialChartPoint true x) n) [] : ℝ) ≤
          (oraclePrefixComplexityNat A (planeGridCode x n) [] : ℝ) + a := by exact_mod_cast h
      have h₁ := (he (radialChartPoint true x) n).1
      have h₂ := (he x n).2
      change K[A,radialChartPoint true x,n] ≤
        (oraclePrefixComplexityNat A (planeGridCode (radialChartPoint true x) n) [] : ℝ) +
          4 * L[n] + e at h₁
      change (oraclePrefixComplexityNat A (planeGridCode x n) [] : ℝ) ≤
        K[A,x,n] + 4 * L[n] + e at h₂
      have hlog : 0 ≤ L[n] :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hce : (a : ℝ) + 2 * e ≤ c := by
        dsimp [c]
        linarith [le_abs_self e, Nat.cast_nonneg (α := ℝ) b]
      linarith [mul_le_mul_of_nonneg_right hc₁ hlog]
    · intro ℓ x m n hmn
      have h := hb (planeGridCode ℓ m) (planeGridCode x n)
      rw [chartGridSwap_spec] at h
      have h' : (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode x n) : ℝ) ≤
          (oraclePrefixComplexityNat A (planeGridCode ℓ m)
            (planeGridCode (radialChartPoint true x) n) : ℝ) + b := by exact_mod_cast h
      have h₁ := (hmix ℓ x m n).1
      have h₂ := (hmix ℓ (radialChartPoint true x) m n).2
      rw [Nat.max_eq_right hmn] at h₁ h₂
      change C[A,ℓ,x,m,n] ≤
        (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode x n) : ℝ) +
          d * L[n] + d at h₁
      change (oraclePrefixComplexityNat A (planeGridCode ℓ m)
          (planeGridCode (radialChartPoint true x) n) : ℝ) ≤
        C[A,ℓ,radialChartPoint true x,m,n] + d * L[n] + d at h₂
      have hlog : 0 ≤ L[n] :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hcb : (b : ℝ) + 2 * d ≤ c := by
        dsimp [c]
        linarith [abs_nonneg e, Nat.cast_nonneg (α := ℝ) a]
      linarith [mul_le_mul_of_nonneg_right hc₂ hlog]

/-- An effective lower dimension bound implies every strictly subcritical
eventual precision lower rate. -/
theorem plane_precision_rate_of_dimension (A : Set ℕ) (x : PlanePoint)
    {t : ℝ} (ht : 0 ≤ t) (h : ENNReal.ofReal t ≤ dim[A,x]) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, (t - δ) * (n : ℝ) ≤ K[A,x,n] := by
  intro δ hδ
  rw [staticPointDimension_dyadic_succ_liminf 2 A x] at h
  obtain ⟨c, hc⟩ := natural_cost_linear_lower_of_liminf
    (fun k => precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius (k + 1)))
    (ENNReal.ofReal t) ENNReal.ofReal_ne_top
    h (δ / 2) (by positivity)
  have habsorb := hausdorffRet_eventually_cost (by positivity : 0 < δ / 2) (c + t - δ / 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp habsorb
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    have he := hc m
    rw [ENNReal.toReal_ofReal ht] at he
    have hN' := hN (m + 1) (by omega)
    push_cast at hN' ⊢
    linarith

/-- In the plane the lower effective point dimension does not exceed two. -/
theorem plane_effective_lower_dimension_le_two (A : Set ℕ) (x : PlanePoint) :
    dim[A,x] ≤ 2 := by
  have h : dim[A,x] ≤ (staticPointDimensions (euclideanPresentation 2) A x).2 :=
    liminf_le_limsup
  exact h.trans (by simpa using euclidean_upper_relative_dimension_le_ambient 2 A x)

/-- **Csörnyei–Stull, Theorem 3.7, with separate accuracy and window.**
The pin is in physical coordinates and the line parameters are in the
chosen chart. The conditional window uses line parameters. -/
theorem csornyeiStull_theorem3_7_line (A : Set ℕ) (chart : Bool)
    (x ℓ : PlanePoint)
    (hinc : (radialChartPoint chart x) 1 = ℓ 0 * (radialChartPoint chart x) 0 + ℓ 1)
    {t s : ℝ} (ht : 0 < t) (hdim : ENNReal.ofReal t < dim[A,x]) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ((∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n →
          s * m ≤ C[A,ℓ,x,m,n]) →
        ∃ N : ℕ, ∀ n ≥ N, C[A,ℓ,x,n,n] + (phi t s - ε) * n ≤ K[A,ℓ,n]) := by
  let y := radialChartPoint chart x
  have ht₂ : t ≤ 2 := by
    have h := (ENNReal.ofReal_lt_iff_lt_toReal ht.le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp
      (hdim.trans_le (plane_effective_lower_dimension_le_two A x))
    simpa using h.le
  obtain ⟨a, ha, hK, hC⟩ := radialChartPoint_precision_transfer A chart
  have hdim' : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, (t - δ) * (n : ℝ) ≤ K[A,y,n] := by
    intro δ hδ
    obtain ⟨N, hN⟩ := plane_precision_rate_of_dimension A x ht.le hdim.le (δ / 2) (by positivity)
    obtain ⟨R, hR⟩ := eventually_log_add_le a a (δ / 2) ha (by positivity)
    refine ⟨N + R, fun n hn => ?_⟩
    have h := hK y n
    rw [show radialChartPoint chart y = x from radialChartPoint_involutive chart x] at h
    linarith [hN n (by omega), hR n (by omega)]
  let d := min (s / 2) (ε / 4)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hds : d ≤ s / 2 := min_le_left _ _
  have hdε : d ≤ ε / 4 := min_le_right _ _
  obtain ⟨θ, hθ, hθ₁, H⟩ := lineIncidence_precision_T37_graph A y ℓ hinc ht ht₂ hdim'
    (s - d) (by linarith) (ε / 2) (by positivity)
  refine ⟨θ, hθ, hθ₁, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨R, hR⟩ := eventually_log_add_le a a (d * θ) ha (by positivity)
  have hwin : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n →
      (s - d) * m ≤ C[A,ℓ,y,m,n] := by
    refine ⟨N + R, fun n m hn hθm hmn => ?_⟩
    have hc := hC ℓ x m n hmn
    change C[A,ℓ,x,m,n] ≤ C[A,ℓ,y,m,n] + a * L[n] + a at hc
    have hm := mul_le_mul_of_nonneg_left hθm hd.le
    have hprod : d * (θ * (n : ℝ)) = d * θ * n := by ring
    have hdiff : (s - d) * (m : ℝ) = s * m - d * m := by ring
    linarith [hN n m (by omega) hθm hmn, hR n (by omega)]
  obtain ⟨N', hN'⟩ := H hwin
  obtain ⟨S, hS⟩ := eventually_log_add_le a a (ε / 4) ha (by positivity)
  refine ⟨N' + S, fun n hn => ?_⟩
  have hc := hC ℓ x n n le_rfl
  have hφ := phi_sub_le_phi_of_le (t := t) (show s - d ≤ s by linarith)
  have hgain : (phi t s - ε) * (n : ℝ) + ε / 4 * n ≤
      (phi t (s - d) - ε / 2) * n := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  change C[A,ℓ,x,n,n] ≤ C[A,ℓ,y,n,n] + a * L[n] + a at hc
  linarith [hN' n (by omega), hS n (by omega)]

/-- **Csörnyei–Stull, Theorem 3.5**, in either graph chart, with the
physical pin as the condition and as the relative oracle. -/
theorem csornyeiStull_theorem3_5 (A : Set ℕ) (chart : Bool)
    (x ℓ : PlanePoint)
    (hinc : (radialChartPoint chart x) 1 = ℓ 0 * (radialChartPoint chart x) 0 + ℓ 1)
    {t s : ℝ} (ht : 0 < t) (hdim : ENNReal.ofReal t < dim[A,x]) (hs : 0 < s)
    (hrel : ENNReal.ofReal s < dim[oracleJoin A (pointOracle x),ℓ])
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C[A,ℓ,x,n,n] + (phi t s - ε) * n ≤ K[A,ℓ,n] := by
  obtain ⟨θ, hθ, -, H⟩ := csornyeiStull_theorem3_7_line A chart x ℓ hinc ht hdim hs ε hε
  apply H
  obtain ⟨u, hu₀, hsu, hu⟩ := ENNReal.lt_iff_exists_real_btwn.mp hrel
  have hsu' : s < u := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).mp hsu
  let d := (u - s) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨N, hN⟩ := plane_precision_rate_of_dimension _ ℓ hu₀ hu.le d hd
  obtain ⟨c, hc, hC⟩ := pointOracle_line_bound A x ℓ _ (TuringReducible.refl _)
  obtain ⟨R, hR⟩ := eventually_log_add_le c c (d * θ) hc (by positivity)
  refine ⟨⌈(N : ℝ) / θ⌉₊ + R, fun n m hn hθm hmn => ?_⟩
  have hNθ : (N : ℝ) ≤ θ * n := by
    have h₁ := Nat.le_ceil ((N : ℝ) / θ)
    have h₂ : ((⌈(N : ℝ) / θ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
    have := (div_le_iff₀ hθ).mp (h₁.trans h₂)
    linarith
  have hm : N ≤ m := by exact_mod_cast hNθ.trans hθm
  have hθm' := mul_le_mul_of_nonneg_left hθm hd.le
  have hdu : u - d = s + d := by dsimp [d]; ring
  have he := hN m hm
  rw [hdu, add_mul] at he
  linarith [he, hC m n hmn, hR n (by omega)]

end

end Kolmogorov.PointToSet
