/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformDirectionalYellow

/-! # Approximate-yellow blocks for a near-linear information profile -/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability RealInnerProductSpace BigOperators

/-- A two-sided linear strip gives approximate yellow growth throughout a
block whose left endpoint and intermediate precision lie in the strip. -/
theorem fiedlerStull_yellowProfile_of_strip
    (A : Set ℕ) (x : PlanePoint) {d σ γ : ℝ} (hσ : σ ≤ d) (hγ : 0 ≤ γ)
    {p u r : ℕ} (hpu : p ≤ u) (hur : u ≤ r)
    (hp : pinnedDistancePrecisionProfile A x p ≤ (d + γ) * (p : ℝ))
    (hu : (d - γ) * (u : ℝ) ≤ pinnedDistancePrecisionProfile A x u) :
    σ * ((u : ℝ) - (p : ℝ)) - 2 * γ * (r : ℝ) ≤
      pinnedDistancePrecisionProfile A x u - pinnedDistancePrecisionProfile A x p := by
  have hpu' : (p : ℝ) ≤ (u : ℝ) := by exact_mod_cast hpu
  have hur' : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hur
  nlinarith only [hp, hu,
    mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr hpu'),
    mul_nonneg hγ (sub_nonneg.mpr (hpu'.trans hur')),
    mul_nonneg hγ (sub_nonneg.mpr hur')]

/-- The near-linear strip also gives approximate yellow growth for the
mixed-precision conditional information in Fiedler–Stull, Lemma 14.
Its additive constant is independent of the strip and all precisions. -/
theorem fiedlerStull_yellowConditional_of_strip (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : PlanePoint) (d σ γ : ℝ), σ ≤ d → 0 ≤ γ →
      ∀ (p u r : ℕ), p ≤ u → u ≤ r →
        pinnedDistancePrecisionProfile A x p ≤ (d + γ) * (p : ℝ) →
        (d - γ) * (u : ℝ) ≤ pinnedDistancePrecisionProfile A x u →
        σ * ((u : ℝ) - (p : ℝ)) - (2 * γ * (r : ℝ) + c) ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
            A x x u p : ℝ) := by
  obtain ⟨C,hC⟩ := precisionComplexity_le_coarse_add_conditional 2 (by decide) A
  refine ⟨|C|,abs_nonneg _,fun x d σ γ hσ hγ p u r hpu hur hp hu => ?_⟩
  have hprofile := fiedlerStull_yellowProfile_of_strip A x hσ hγ hpu hur hp hu
  have hchain := hC x u p
  change pinnedDistancePrecisionProfile A x u ≤
    pinnedDistancePrecisionProfile A x p + _ + _ at hchain
  linarith only [hprofile,hchain,le_abs_self C]

/-- Balanced integer endpoints starting at an arbitrary coarse precision.
The remainder supplies one extra precision step to the earliest blocks. -/
def fiedlerStullBlockEndpoint (a r m j : ℕ) : ℕ :=
  a + j * ((r-a)/m) + min j ((r-a)%m)

/-- A scale budget of `C` permits `2*C` balanced blocks. Their
lengths are at most the available direction cutoff, and the first right
endpoint is at least a constant positive fraction of the final precision.
The coarse prefix has length `a` and is not part of the blocks. -/
theorem fiedlerStullBlockEndpoint_spec
    (a r C t : ℕ) (hC : 0 < C) (hr : 2 * (a + 2*C) ≤ r) (ht : r ≤ C*t) :
    let m := 2*C
    let s := fiedlerStullBlockEndpoint a r m
    s 0 = a ∧ s m = r ∧
      ∀ j < m, a ≤ s j ∧ s j < s (j+1) ∧ s (j+1) ≤ r ∧
        s (j+1) - s j ≤ t ∧ r ≤ (2*m) * s (j+1) := by
  dsimp only
  let m := 2*C
  let k := (r-a)/m
  let u := (r-a)%m
  change fiedlerStullBlockEndpoint a r m 0 = a ∧
    fiedlerStullBlockEndpoint a r m m = r ∧ _
  have hm : 0 < m := by dsimp [m]; omega
  have ha : a ≤ r := by omega
  have hu : u < m := Nat.mod_lt _ hm
  have hsplit : r = a + m*k + u := by
    have hdiv := Nat.div_add_mod (r-a) m
    dsimp only [k,u]
    omega
  have hmk : m ≤ r-a := by omega
  have hkpos : 0 < k := Nat.div_pos hmk hm
  have hkt : k < t := by
    by_contra! hk
    have hmt := Nat.mul_le_mul_left m hk
    have hf : m*t ≤ C*t := by omega
    change (2*C)*t ≤ C*t at hf
    rw [Nat.mul_assoc] at hf
    have htpos : 0 < t := by
      by_contra! ht₀
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      omega
    have hct : 0 < C*t := Nat.mul_pos hC htpos
    omega
  constructor
  · simp [fiedlerStullBlockEndpoint]
  constructor
  · change a + m*k + min m u = r
    rw [min_eq_right hu.le, ← hsplit]
  intro j hj
  change a ≤ a+j*k+min j u ∧
    a+j*k+min j u < a+(j+1)*k+min (j+1) u ∧
    a+(j+1)*k+min (j+1) u ≤ r ∧
    a+(j+1)*k+min (j+1) u - (a+j*k+min j u) ≤ t ∧
    r ≤ (2*m)*(a+(j+1)*k+min (j+1) u)
  have hh : min j u ≤ min (j+1) u := min_le_min (by omega) le_rfl
  have hh' : min (j+1) u ≤ min j u + 1 := by omega
  have hb := Nat.mul_le_mul_right k (show j+1 ≤ m by omega)
  have hcheck : r ≤ 2*(m*k) := by omega
  have hlarge : k ≤ a+(j+1)*k+min (j+1) u := by
    rw [Nat.add_mul, one_mul]
    omega
  have hlarge' := Nat.mul_le_mul_left (2*m) hlarge
  rw [Nat.mul_assoc] at hlarge'
  refine ⟨by omega,by rw [Nat.add_mul,one_mul]; omega,by omega,?_, by omega⟩
  rw [Nat.add_mul,one_mul]
  omega

private theorem sum_adjacent_sub_real (g : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (g (j+1) - g j)) = g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; ring

/-- Canonical local block bounds telescope into full conditional projection
information. The initial coarse code cancels its profile term, and all
coarsening/coding losses have a single logarithmic coefficient selected
before the direction, endpoints and terminal precision. -/
theorem fiedlerStull_projection_sumBlocks (A : Set ℕ) (M : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x v : PlanePoint) (m a r : ℕ) (p : ℕ → ℕ) (σ δ : ℝ),
        m ≤ M → a ≤ r → p 0 = a → p m = r →
        (∀ j < m, p (j+1) ≤ r) →
        (∀ j < m, stullProjectionCanonicalLocalInformation A x v (p (j+1)) (p j) ≤
          pinnedDistancePrecisionProfile A x (p (j+1)) -
            pinnedDistancePrecisionProfile A x (p j) -
            σ * ((p (j+1) : ℝ) - (p j : ℝ)) + δ +
            D * Real.logb 2 ((r : ℝ) + 2) + D) →
        stullProjectionConditionalInformation A x v r ≤
          pinnedDistancePrecisionProfile A x r - σ * ((r : ℝ) - (a : ℝ)) +
            (m : ℝ) * δ + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cChain,hcChain,hChain⟩ := oracle_conditional_prefix_partition_le A
  obtain ⟨cCoarse,hCoarse⟩ := stullProjectionLocalGrid_conditionCoarsening A
  obtain ⟨cGrid,hGrid⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv 2 3 (by decide) (by decide) A
  obtain ⟨cStart,hStart⟩ := oracle_coarseGridCode_le_euclideanPrecisionComplexity A 2
  obtain ⟨cIgnore,hIgnore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let C : ℝ := 16 + |cGrid| + |cStart| + (cIgnore : ℝ) +
    (M : ℝ) * (D + 4 + |cCoarse| + cChain)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x v m a r p σ δ hm har hp₀ hp₁ hend hlocal
  let L := Real.logb 2 ((r : ℝ) + 2)
  let K := pinnedDistancePrecisionProfile A x
  let U := stullProjectionOutputCode x
  let Y := stullProjectionConditionCode x v r
  let g (j : ℕ) := K (p j) - σ * (p j : ℝ)
  let E := (D+4)*L + D+|cCoarse|
  have hL : 0 ≤ L := stullLocal_log_nonneg r
  have hEach (j : ℕ) (hj : j < m) :
      (oraclePrefixComplexityNat A (U (p (j+1))) (pairCode Y (U (p j))) : ℝ)
        ≤ (g (j+1)-g j)+ (δ+E) := by
    have h := hCoarse x v r (p j) (p (j+1)) (hend j hj)
    change (oraclePrefixComplexityNat A (U (p (j+1))) (pairCode Y (U (p j))) : ℝ) ≤
      stullProjectionCanonicalLocalInformation A x v (p (j+1)) (p j) + 4*L+cCoarse at h
    dsimp only [g,K,E]
    linarith only [h,hlocal j hj,le_abs_self cCoarse]
  have hsum : (∑ j ∈ Finset.range m,
      (oraclePrefixComplexityNat A (U (p (j+1))) (pairCode Y (U (p j))) : ℝ)) ≤
      g m - g 0 + (m : ℝ)*(δ+E) := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, ((g (j+1)-g j)+(δ+E)) :=
        Finset.sum_le_sum fun j hj => hEach j (Finset.mem_range.mp hj)
      _ = _ := by rw [Finset.sum_add_distrib,sum_adjacent_sub_real]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsChain := hChain Y (fun j => U (p j)) m
  rw [hp₀,hp₁] at hsChain
  have hS : (oracleComplexity A (U a) : ℝ) ≤ K a + 4*L+cStart := by
    have hh := hStart x a
    have hLog := stullLocal_log_mono a r har
    change (oracleComplexity A (U a) : ℝ) ≤
      K a + 4 * Real.logb 2 ((a : ℝ) + 2) + cStart at hh
    linarith only [hh,hLog]
  have hI : (oraclePrefixComplexityNat A (U a) Y : ℝ) ≤
      (oracleComplexity A (U a) : ℝ) + (cIgnore : ℝ) := by
    have h := hIgnore (U a) Y
    exact_mod_cast h
  have hG : stullProjectionConditionalInformation A x v r ≤
      (oraclePrefixComplexityNat A (U r) Y : ℝ) + 8*L+cGrid :=
    (hGrid x (stullProjectionConditionPoint x v) r).1
  have hRaw : stullProjectionConditionalInformation A x v r ≤
      K r - σ*((r : ℝ) - (a : ℝ)) + (m:ℝ)*δ +
      (12 + (m:ℝ)*(D+4))*L +
      cGrid + cStart + (cIgnore : ℝ) + (m:ℝ)*(D+|cCoarse|+cChain) := by
    dsimp only [g,E] at hsum
    rw [hp₀,hp₁] at hsum
    linarith only [hG,hsChain,hsum,hI,hS]
  have hmr : (m : ℝ) ≤ M := by exact_mod_cast hm
  have hh₁ := mul_le_mul_of_nonneg_right hmr (show 0 ≤ D+4 by positivity)
  have hh₂ := mul_le_mul_of_nonneg_right hmr (show 0 ≤ D+|cCoarse|+cChain by positivity)
  have hh₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (add_nonneg (abs_nonneg cCoarse) hcChain)
  have hh₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (show 0 ≤ (4:ℝ) by norm_num)
  have hh₅ : 12 + (m:ℝ)*(D+4) ≤ C := by
    dsimp only [C]
    nlinarith only [hh₁,hh₃,abs_nonneg cGrid,abs_nonneg cStart,Nat.cast_nonneg (α := ℝ) cIgnore]
  have hh₆ : cGrid + cStart + (cIgnore:ℝ) + (m:ℝ)*(D+|cCoarse|+cChain) ≤ C := by
    dsimp only [C]
    nlinarith only [hh₂,hh₄,le_abs_self cGrid,le_abs_self cStart]
  change _ ≤ K r - σ*((r : ℝ) - (a : ℝ)) + (m:ℝ)*δ + C*L+C
  linarith only [hRaw, mul_le_mul_of_nonneg_right hh₅ hL, hh₆]

end Kolmogorov.PointToSet
