/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowWords
import EffectiveDimension.Projections.LineIncidenceNormalize

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

local notation "KP[" A "," z "," r "]" =>
  (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ)

local notation "CP[" A "," z "," x "," m "," n "]" =>
  (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A z x m n : ℝ)

local notation "KG[" A "," z "," r "]" =>
  (oracleComplexity A (planeGridCode z r) : ℝ)

local notation "CG[" A "," z "," x "," m "," n "]" =>
  (oraclePrefixComplexityNat A (planeGridCode z m) (planeGridCode x n) : ℝ)

private theorem graph_log_one_le (n : ℕ) : 1 ≤ windowLog n := by
  unfold windowLog
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem graph_log_succ_le (n : ℕ) :
    Real.logb 2 ((n : ℝ) + 1) ≤ windowLog n := by
  unfold windowLog
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)

private theorem graph_log_budget (n : ℕ) (p q D : ℝ)
    (hq : 0 ≤ q) (h : p + q ≤ D) :
    p * windowLog n + q ≤ D * windowLog n := by
  have hq' : q ≤ q * windowLog n :=
    le_mul_of_one_le_right hq (graph_log_one_le n)
  have hL : 0 ≤ windowLog n := le_trans (by norm_num) (graph_log_one_le n)
  calc
    p * windowLog n + q ≤ p * windowLog n + q * windowLog n :=
      by linarith only [hq']
    _ = (p + q) * windowLog n := by ring
    _ ≤ D * windowLog n := mul_le_mul_of_nonneg_right h hL

-- Same-scale specialization of the existing affine-grid transfer.
-- The bound on the two fixed rational multipliers is chosen once.
private theorem graph_affine_grid_cost (A : Set ℕ) (α β : Fin 2 → ℚ) :
    ∃ c : ℝ, ∀ (z : PlanePoint) (r : ℕ),
      (∀ v : BitString,
        (oraclePrefixComplexityNat A (planeGridCode (coordAffine α β z) r) v : ℝ) ≤
          (oraclePrefixComplexityNat A (planeGridCode z r) v : ℝ) +
            4 * windowLog r + c) ∧
      (∀ u : BitString,
        (oraclePrefixComplexityNat A u (planeGridCode z r) : ℝ) ≤
          (oraclePrefixComplexityNat A u (planeGridCode (coordAffine α β z) r) : ℝ) +
            4 * windowLog r + c) := by
  let M : ℕ := ⌈max |(α 0 : ℝ)| |(α 1 : ℝ)|⌉₊
  have hM : ∀ i : Fin 2, |(α i : ℝ)| ≤ (M : ℝ) := by
    intro i
    fin_cases i
    · exact (le_max_left _ _).trans (Nat.le_ceil _)
    · exact (le_max_right _ _).trans (Nat.le_ceil _)
  obtain ⟨c, hc⟩ := coordAffine_grid_transfer A α β M
  refine ⟨c, fun z r => ?_⟩
  exact hc z r r (fun i => abs_mul_le_of_le (hM i) r)

/-- For a fixed incident graph pair, there exist incident normalized point and
line-parameter witnesses in the half-open unit square satisfying the following
three complexity comparisons. The proof constructs the witnesses by fixed
invertible rational coordinatewise affine maps; the statement exports the
witnesses and comparisons, not the affine maps themselves.
At every precision the original point complexity is bounded by the
normalized point-word complexity up to a logarithmic term; the same holds
for the original mixed conditional line complexity when the output scale
does not exceed the condition scale. The normalized unconditional line
complexity is at most the original unconditional line complexity plus a
logarithmic term. The chart and the common error coefficient are chosen
before the precisions, and may depend on the fixed graph pair and oracle.
Csörnyei–Stull (2025), §2.2 and Theorem 3.7, equation (14);
fixed-chart reduction for the literal-window estimate. -/
theorem fw_fixed_graph_normalize
    (A : Set ℕ) (x ell : PlanePoint)
    (hi : x 1 = ell 0*x 0+ell 1) :
    ∃ (x' ell' : PlanePoint) (D : ℝ),
      0 ≤ D ∧ InUnitSquare x' ∧ InUnitSquare ell' ∧
      x' 1 = ell' 0*x' 0+ell' 1 ∧
      (∀ n : ℕ,
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius n) : ℝ) ≤ fwK A x' n + D*windowLog n) ∧
      (∀ m n : ℕ, m ≤ n →
        (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A
          ell x m n : ℝ) ≤ fwC A ell' x' m n + D*windowLog n) ∧
      (∀ n : ℕ, fwK A ell' n ≤
        (precisionComplexityNat (euclideanPresentation 2) A ell
          (dyadicRadius n) : ℝ) + D*windowLog n) := by
  -- First make the absolute slope at most one by a fixed vertical scaling.
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |ell 0| (by norm_num : (1 : ℝ) < 2)
  let q : ℚ := ((2 : ℚ)^k)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  have hqR : (q : ℝ) = ((2 : ℝ)^k)⁻¹ := by simp [q]
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let p : Fin 2 → ℚ := ![1, q]
  let pInv : Fin 2 → ℚ := ![1, q⁻¹]
  let l : Fin 2 → ℚ := fun _ => q
  let lInv : Fin 2 → ℚ := fun _ => q⁻¹
  let Z : Fin 2 → ℚ := fun _ => 0
  let y := coordAffine p Z x
  let L := coordAffine l Z ell
  have hy0 : y 0 = x 0 := by simp [y, p, Z]
  have hy1 : y 1 = (q : ℝ) * x 1 := by simp [y, p, Z]
  have hL0 : L 0 = (q : ℝ) * ell 0 := by simp [L, l, Z]
  have hL1 : L 1 = (q : ℝ) * ell 1 := by simp [L, l, Z]
  have hiL : y 1 = L 0 * y 0 + L 1 := by
    rw [hy0, hy1, hL0, hL1, hi]
    ring
  have hSlope : |L 0| ≤ 1 := by
    rw [hL0, abs_mul, hqR, abs_of_pos (by positivity), ← div_eq_inv_mul]
    exact (div_le_one (by positivity)).2 hk.le
  have hyInv : coordAffine pInv Z y = x := by
    ext i
    fin_cases i <;> simp [y, p, pInv, Z, hqne]
  have hLInv : coordAffine lInv Z L = ell := by
    ext i
    simp [L, l, lInv, Z, hqne]
  obtain ⟨a, ha⟩ := graph_affine_grid_cost A pInv Z
  obtain ⟨b, hb⟩ := graph_affine_grid_cost A l Z
  obtain ⟨c, hc⟩ := graph_affine_grid_cost A lInv Z
  obtain ⟨pC, hP⟩ := graph_affine_grid_cost A p Z

  -- Then move this bounded-slope pair into the unit-square charts.
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt
    (max |y 0| (max |y 1| |L 1|)) (by norm_num : (1 : ℝ) < 2)
  have hy0' : |y 0| < (2 : ℝ)^j :=
    lt_of_le_of_lt (le_max_left _ _) hj
  have hy1' : |y 1| < (2 : ℝ)^j :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hj
  have hL1' : |L 1| < (2 : ℝ)^j :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hj
  set τ : ℚ := if 0 ≤ y 0 then 1 else -1 with hτdef
  have hτ : τ = 1 ∨ τ = -1 := by
    rw [hτdef]
    split_ifs <;> simp
  have hτy : (τ : ℝ) * y 0 = |y 0| := by
    rw [hτdef]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h
      simp [abs_of_neg h]
  set σ : ℚ := if 0 ≤ (τ : ℝ) * L 0 then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    rw [hσdef]
    split_ifs <;> simp
  have hσL : (σ : ℝ) * τ * L 0 = |L 0| := by
    have hτa : |(τ : ℝ) * L 0| = |L 0| := by
      rw [abs_mul, abs_sigma hτ, one_mul]
    rw [mul_assoc, ← hτa, hσdef]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h
      simp [abs_of_neg h]
  let x' := coordAffine (normPtα σ τ j) normPtβ y
  let ell' := coordAffine (normLnα σ τ j) normPtβ L
  obtain ⟨hxU, hEllU, hi'⟩ :=
    normalize_inUnitSquare hσ hτ j y L hτy hσL hy0' hy1' hSlope hL1' hiL
  change InUnitSquare x' at hxU
  change InUnitSquare ell' at hEllU
  change x' 1 = ell' 0 * x' 0 + ell' 1 at hi'

  -- Work entirely with grid words between the endpoint precision
  -- comparisons. No incidence estimate is needed for these transfers.
  obtain ⟨cN, hN⟩ := normalization_transfer A j hσ hτ
  obtain ⟨e, hE⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨d, hd, hM⟩ := conditionalGrid_mixed_equiv 2 2 two_pos two_pos A
  obtain ⟨g, hG⟩ := grid_le_cellWord A
  obtain ⟨f, hF⟩ := cellWord_le_grid A
  obtain ⟨h, hH⟩ := cond_grid_le_cond_cellWord A

  let D : ℝ := 18 + 2 * (d + |a| + |b| + |c| + |pC| + |cN| +
    |e| + |f| + |h| + (g : ℝ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hg0 : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  refine ⟨x', ell', D, hD, hxU, hEllU, hi', ?_, ?_, ?_⟩
  · intro n
    have h1 := (hE x n).1
    change KP[A,x,n] ≤ KG[A,x,n] + 4 * windowLog n + e at h1
    have h2 := (ha y n).1 []
    rw [hyInv] at h2
    change KG[A,x,n] ≤ KG[A,y,n] + 4 * windowLog n + a at h2
    have h3 := (hN y L n n [] []).1
    change KG[A,y,n] ≤ KG[A,x',n] + 4 * windowLog n + cN at h3
    have h4 : KG[A,x',n] ≤ fwK A x' n + (g : ℝ) := by
      change (oraclePrefixComplexityNat A (planeGridCode x' n) [] : ℝ) ≤
        (oraclePrefixComplexityNat A (fwWord x' n) [] : ℝ) + (g : ℝ)
      exact_mod_cast hG n x' [] (fun i => (coord_normalized_of_unit hxU n i).1)
    have hcost := graph_log_budget n 12 (|e| + |a| + |cN| + (g : ℝ)) D
      (by positivity) (by
        dsimp [D]
        linarith only [hd, hg0, abs_nonneg a, abs_nonneg b, abs_nonneg c,
          abs_nonneg pC, abs_nonneg cN, abs_nonneg e, abs_nonneg f, abs_nonneg h])
    linarith only [h1, h2, h3, h4, hcost,
      le_abs_self e, le_abs_self a, le_abs_self cN]
  · intro m n hmn
    have h1 := (hM ell x m n).1
    rw [Nat.max_eq_right hmn] at h1
    change CP[A,ell,x,m,n] ≤ CG[A,ell,x,m,n] + d * windowLog n + d at h1
    have h2 := (hP x n).2 (planeGridCode ell m)
    change CG[A,ell,x,m,n] ≤ CG[A,ell,y,m,n] + 4 * windowLog n + pC at h2
    have h3 := (hc L m).1 (planeGridCode y n)
    rw [hLInv] at h3
    change CG[A,ell,y,m,n] ≤ CG[A,L,y,m,n] + 4 * windowLog m + c at h3
    have h4 := (hN y L m n (planeGridCode L m) []).2.1
    change CG[A,L,y,m,n] ≤ CG[A,L,x',m,n] + 4 * windowLog n + cN at h4
    have h5 := (hN y L m n [] (planeGridCode x' n)).2.2.1
    change CG[A,L,x',m,n] ≤ CG[A,ell',x',m,n] + 4 * windowLog m + cN at h5
    have h6 := hH (planeGridCode ell' m) n x'
    change CG[A,ell',x',m,n] ≤
      (oraclePrefixComplexityNat A (planeGridCode ell' m) (fwWord x' n) : ℝ) +
        2 * Real.logb 2 ((n : ℝ) + 1) + h at h6
    have h7 :
        (oraclePrefixComplexityNat A (planeGridCode ell' m) (fwWord x' n) : ℝ) ≤
          fwC A ell' x' m n + (g : ℝ) := by
      change (oraclePrefixComplexityNat A (planeGridCode ell' m) (fwWord x' n) : ℝ) ≤
        (oraclePrefixComplexityNat A (fwWord ell' m) (fwWord x' n) : ℝ) + (g : ℝ)
      exact_mod_cast hG m ell' (fwWord x' n)
        (fun i => (coord_normalized_of_unit hEllU m i).1)
    have hcost := graph_log_budget n (d + 18)
      (d + |pC| + |c| + 2 * |cN| + |h| + (g : ℝ)) D (by positivity) (by
        dsimp [D]
        linarith only [hd, hg0, abs_nonneg a, abs_nonneg b, abs_nonneg c,
          abs_nonneg pC, abs_nonneg cN, abs_nonneg e, abs_nonneg f, abs_nonneg h])
    linarith only [h1, h2, h3, h4, h5, h6, h7, hcost, windowLog_mono hmn,
      graph_log_succ_le n, le_abs_self pC, le_abs_self c, le_abs_self cN,
      le_abs_self h]
  · intro n
    have h1 := hF n ell' []
    change fwK A ell' n ≤ KG[A,ell',n] + 2 * Real.logb 2 ((n : ℝ) + 1) + f at h1
    have h2 := (hN y L n n [] []).2.2.2
    change KG[A,ell',n] ≤ KG[A,L,n] + 4 * windowLog n + cN at h2
    have h3 := (hb ell n).1 []
    change KG[A,L,n] ≤ KG[A,ell,n] + 4 * windowLog n + b at h3
    have h4 := (hE ell n).2
    change KG[A,ell,n] ≤ KP[A,ell,n] + 4 * windowLog n + e at h4
    have hcost := graph_log_budget n 14 (|f| + |cN| + |b| + |e|) D
      (by positivity) (by
        dsimp [D]
        linarith only [hd, hg0, abs_nonneg a, abs_nonneg b, abs_nonneg c,
          abs_nonneg pC, abs_nonneg cN, abs_nonneg e, abs_nonneg f, abs_nonneg h])
    linarith only [h1, h2, h3, h4, hcost, graph_log_succ_le n,
      le_abs_self f, le_abs_self cN, le_abs_self b, le_abs_self e]

end
end Kolmogorov.PointToSet
