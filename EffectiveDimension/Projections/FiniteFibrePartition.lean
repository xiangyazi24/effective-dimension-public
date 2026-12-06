/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreBudget
import EffectiveDimension.Projections.UniformCanonicalComparison
import EffectiveDimension.Projections.UniformDirectionalYellow
import EffectiveDimension.Projections.DirectionInformation

/-!
# Finite fibre partition estimates

Fiedler--Stull, Universal Sets for Projections, Section 3 and
Propositions 20, 23 and 25. Local finite-condition bounds are
transported to grid words and summed at the common terminal
condition precision. The number of intervals is not bounded
by a constant in these statements.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability BigOperators

noncomputable section

private theorem allowance_mono {b r : ℕ} (h : b ≤ r) :
    finiteFibreAllowance b ≤ finiteFibreAllowance r := by
  change finiteConditionedLog b+1 ≤ finiteConditionedLog r+1
  have hh := stullLocal_log_mono b r h
  change finiteConditionedLog b ≤ finiteConditionedLog r at hh
  linarith only [hh]

private theorem allowance_one_le (r : ℕ) :
    1 ≤ finiteFibreAllowance r := by
  have hh := finiteConditionedLog_one_le r
  change 1 ≤ finiteConditionedLog r+1
  linarith only [hh]

private theorem partition_sum_adjacent_sub (g : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (g (j+1) - g j)) = g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; ring

/-- Sum actual joint finite fibre information over any monotone integer
partition, with a logarithmic cost per interval and one initial word.
The constant is uniform in the number of intervals. -/
theorem finiteFibre_partition_sum (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x e : PlanePoint) (r a m : ℕ) (p : ℕ → ℕ),
        a ≤ r → p 0 = a → p m = r →
        (∀ i < m, p i ≤ p (i+1) ∧ p (i+1) ≤ r) →
        stullProjectionConditionalInformation A x e r ≤
          finiteFibrePointCost A x a +
            (∑ i ∈ Finset.range m,
              (fibreConditionalComplexityNat A x e (p (i+1)) (p i) : ℝ)) +
            C*((m : ℝ)+1)*finiteFibreAllowance r := by
  obtain ⟨cChain,hcChain,hChain⟩ := oracle_conditional_prefix_partition_le A
  obtain ⟨cCoarse,hCoarse⟩ := stullProjectionLocalGrid_conditionCoarsening A
  obtain ⟨cGrid,hGrid⟩ :=
    conditionalPrecisionComplexity_coarseGridCode_equiv 2 3 (by decide) (by decide) A
  obtain ⟨cStart,hStart⟩ := oracle_coarseGridCode_le_euclideanPrecisionComplexity A 2
  obtain ⟨cIgnore,hIgnore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨cCanon,hcCanon,hCanon⟩ :=
    stullProjection_canonicalLocalInformation_le_fibre A
  let B₀ : ℝ := 12+|cGrid|+|cStart|+(cIgnore : ℝ)
  let B₁ : ℝ := 4+|cCoarse|+cCanon
  let C : ℝ := B₀+B₁+cChain
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x e r a m p har hp₀ hp₁ hend
  let L := finiteConditionedLog r
  let U := finiteFibreAllowance r
  let W := stullProjectionOutputCode x
  let Y := stullProjectionConditionCode x e r
  let f (j : ℕ) : ℝ :=
    (fibreConditionalComplexityNat A x e (p (j+1)) (p j) : ℝ)
  have hU : U = L+1 := rfl
  have hUone : 1 ≤ U := allowance_one_le r
  have hUn : 0 ≤ U := by linarith only [hUone]
  have hL : 0 ≤ L := stullLocal_log_nonneg r
  have hEach (j : ℕ) (hj : j < m) :
      (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ)
        ≤ f j+B₁*U := by
    have h := hCoarse x e r (p j) (p (j+1)) (hend j hj).2
    have hK := hCanon x e (p (j+1)) (p j) (hend j hj).1
    have hLog := stullLocal_log_mono (p (j+1)) r (hend j hj).2
    have hh := mul_le_mul_of_nonneg_left hLog hcCanon
    change _ ≤ stullProjectionCanonicalLocalInformation A x e (p (j+1)) (p j)
      +4*L+cCoarse at h
    change _ ≤ f j+cCanon*Real.logb 2 ((p (j+1) : ℝ)+2)+cCanon at hK
    change cCanon*Real.logb 2 ((p (j+1) : ℝ)+2) ≤ cCanon*L at hh
    change (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ)
      ≤ f j+B₁*U
    dsimp only [B₁]
    rw [hU]
    nlinarith only [h,hK,hh,le_abs_self cCoarse,
      mul_nonneg (abs_nonneg cCoarse) hL]
  have hSum :
      (∑ j ∈ Finset.range m,
        (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ))
      ≤ (∑ j ∈ Finset.range m, f j)+(m : ℝ)*(B₁*U) := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (f j+B₁*U) :=
        Finset.sum_le_sum fun j hj => hEach j (Finset.mem_range.mp hj)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hsChain := hChain Y (fun j => W (p j)) m
  change (oraclePrefixComplexityNat A (W (p m)) Y : ℝ) ≤
    (oraclePrefixComplexityNat A (W (p 0)) Y : ℝ) +
      (∑ j ∈ Finset.range m,
        (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ))
      +(m : ℝ)*cChain at hsChain
  rw [hp₀,hp₁] at hsChain
  have hS : (oracleComplexity A (W a) : ℝ) ≤
      finiteFibrePointCost A x a+4*L+cStart := by
    have hh := hStart x a
    have hLog := stullLocal_log_mono a r har
    change (oracleComplexity A (W a) : ℝ) ≤
      finiteFibrePointCost A x a+4*Real.logb 2 ((a : ℝ)+2)+cStart at hh
    change Real.logb 2 ((a : ℝ)+2) ≤ L at hLog
    linarith only [hh,hLog]
  have hI : (oraclePrefixComplexityNat A (W a) Y : ℝ) ≤
      (oracleComplexity A (W a) : ℝ)+(cIgnore : ℝ) := by
    exact_mod_cast hIgnore (W a) Y
  have hG : stullProjectionConditionalInformation A x e r ≤
      (oraclePrefixComplexityNat A (W r) Y : ℝ)+8*L+cGrid :=
    (hGrid x (stullProjectionConditionPoint x e) r).1
  have hBase : 12*L+cStart+cGrid+(cIgnore : ℝ) ≤ B₀*U := by
    dsimp only [B₀]
    rw [hU]
    have h₁ := mul_nonneg (abs_nonneg cGrid) hL
    have h₂ := mul_nonneg (abs_nonneg cStart) hL
    have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) cIgnore) hL
    nlinarith only [h₁,h₂,h₃,le_abs_self cGrid,le_abs_self cStart]
  have hRaw : stullProjectionConditionalInformation A x e r ≤
      finiteFibrePointCost A x a+(∑ j ∈ Finset.range m, f j) +
        B₀*U+(m : ℝ)*(B₁*U)+(m : ℝ)*cChain := by
    linarith only [hG,hsChain,hSum,hS,hI,hBase]
  have hChainU : cChain ≤ cChain*U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hUone hcChain
  have hChainM := mul_le_mul_of_nonneg_left hChainU (Nat.cast_nonneg (α := ℝ) m)
  have hExtra₀ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hB₀) hUn
  have hExtra₁ := mul_nonneg (add_nonneg hB₁ hcChain) hUn
  change _ ≤ finiteFibrePointCost A x a+(∑ j ∈ Finset.range m,f j)+C*((m : ℝ)+1)*U
  dsimp only [C]
  nlinarith only [hRaw,hChainM,hExtra₀,hExtra₁]

/-- A yellow interval charges its self-information excess; a teal
interval has no such charge. -/
def finiteFibreColourCharge (A : Set ℕ) (x : PlanePoint)
    (σ : ℝ) (p : ℕ → ℕ) (yellow : ℕ → Bool) (i : ℕ) : ℝ :=
  if yellow i = true then
    finiteFibreConditionCost A x x (p (i+1)) (p i) -
      σ*((p (i+1)-p i : ℕ) : ℝ)
  else 0

/-- The joint finite-condition interval estimates sum over any mixture
of yellow and teal intervals. Direction allowance U and colour
allowance gamma are shared budgets, and every interval is charged.
The initial precision a need not be zero. -/
theorem finiteFibre_colour_partition_bound
    (A : Set ℕ) (x : PlanePoint) (σ c : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (r a m : ℕ) (p : ℕ → ℕ)
        (yellow : ℕ → Bool) (U γ : ℝ),
        ‖e‖ = 1 → a ≤ r → p 0 = a → p m = r →
        finiteFibreAllowance r ≤ U → 0 ≤ γ →
        (∀ i < m, 1 ≤ p i ∧ p i ≤ p (i+1) ∧ p (i+1) ≤ r) →
        (∀ i < m, ∀ u : ℕ, u ≤ p (i+1)-p i →
          σ*(u : ℝ)-c*U ≤ finiteFibreConditionCost A e x u (p (i+1))) →
        (∀ i < m, if yellow i = true then
          ∀ s : ℕ, p i ≤ s → s ≤ p (i+1) →
            σ*((s-p i : ℕ) : ℝ)-γ ≤ finiteFibreConditionCost A x x s (p i)
          else
          ∀ s : ℕ, p i ≤ s → s ≤ p (i+1) →
            finiteFibreConditionCost A x x (p (i+1)) s
              ≤ σ*((p (i+1)-s : ℕ) : ℝ)+γ) →
        stullProjectionConditionalInformation A x e r ≤
          finiteFibrePointCost A x a+
            (∑ i ∈ Finset.range m, finiteFibreColourCharge A x σ p yellow i) +
            (m : ℝ)*(2*γ)+D*((m : ℝ)+1)*U := by
  obtain ⟨C,hC,hSum⟩ := finiteFibre_partition_sum A
  obtain ⟨D,hD,hBudget⟩ := finiteFibre_yellow_teal_budget A x σ c hσ hc
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro e r a m p yellow U γ he har hp₀ hp₁ hU hγ hend hdir hcolor
  have hUn : 0 ≤ U := le_trans (by
    have hh := allowance_one_le r
    linarith only [hh]) hU
  have hEach (i : ℕ) (hi : i < m) :
      (fibreConditionalComplexityNat A x e (p (i+1)) (p i) : ℝ)
        ≤ finiteFibreColourCharge A x σ p yellow i+2*γ+D*U := by
    have hEnds := hend i hi
    have hA := (allowance_mono hEnds.2.2).trans hU
    obtain ⟨hY,hT⟩ := hBudget e (p i) (p (i+1)) U γ
      he hEnds.1 hEnds.2.1 hA hγ (hdir i hi)
    have hCol := hcolor i hi
    by_cases hy : yellow i = true
    · simp only [hy,↓reduceIte] at hCol
      unfold finiteFibreColourCharge
      simp only [hy,↓reduceIte]
      exact hY hCol
    · have hy' : yellow i = false := by simpa only [Bool.not_eq_true] using hy
      simp only [hy',Bool.false_eq_true,↓reduceIte] at hCol
      unfold finiteFibreColourCharge
      simp only [hy',Bool.false_eq_true,↓reduceIte]
      linarith only [hT hCol,hγ]
  have hLocal :
      (∑ i ∈ Finset.range m,
        (fibreConditionalComplexityNat A x e (p (i+1)) (p i) : ℝ)) ≤
      (∑ i ∈ Finset.range m, finiteFibreColourCharge A x σ p yellow i) +
        (m : ℝ)*(2*γ+D*U) := by
    calc
      _ ≤ ∑ i ∈ Finset.range m,
        (finiteFibreColourCharge A x σ p yellow i+(2*γ+D*U)) :=
        Finset.sum_le_sum fun i hi => by
          linarith only [hEach i (Finset.mem_range.mp hi)]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hGlobal := hSum x e r a m p har hp₀ hp₁ (fun i hi => (hend i hi).2)
  have hCoeff : 0 ≤ C*((m : ℝ)+1) := by positivity
  have hOver := mul_le_mul_of_nonneg_left hU hCoeff
  nlinarith only [hLocal,hGlobal,hOver,mul_nonneg hD hUn]

/-- An all-yellow integer partition gives the point-profile excess
bound, with the full piece-count factor in both error allowances. -/
theorem finiteFibre_yellow_partition_bound
    (A : Set ℕ) (x : PlanePoint) (σ c : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (r a m : ℕ) (p : ℕ → ℕ) (U γ : ℝ),
        ‖e‖ = 1 → a ≤ r → p 0 = a → p m = r →
        finiteFibreAllowance r ≤ U → 0 ≤ γ →
        (∀ i < m, 1 ≤ p i ∧ p i ≤ p (i+1) ∧ p (i+1) ≤ r) →
        (∀ i < m, ∀ u : ℕ, u ≤ p (i+1)-p i →
          σ*(u : ℝ)-c*U ≤ finiteFibreConditionCost A e x u (p (i+1))) →
        (∀ i < m, ∀ s : ℕ, p i ≤ s → s ≤ p (i+1) →
          σ*((s-p i : ℕ) : ℝ)-γ ≤ finiteFibreConditionCost A x x s (p i)) →
        stullProjectionConditionalInformation A x e r ≤
          finiteFibrePointCost A x r-σ*((r : ℝ)-(a : ℝ))+
            (m : ℝ)*(2*γ)+D*((m : ℝ)+1)*U := by
  obtain ⟨D,hD,hCol⟩ := finiteFibre_colour_partition_bound A x σ c hσ hc
  obtain ⟨P,hP,hLower⟩ := finiteFibre_self_chain_lower A x
  refine ⟨D+P,add_nonneg hD hP,?_⟩
  intro e r a m p U γ he har hp₀ hp₁ hU hγ hend hdir hy
  let yellow : ℕ → Bool := fun _ => true
  have hyellow (i : ℕ) : yellow i = true := rfl
  have hBound := hCol e r a m p yellow U γ he har hp₀ hp₁ hU hγ hend hdir (by
    intro i hi
    simp only [hyellow i,↓reduceIte]
    exact hy i hi)
  let g (i : ℕ) := finiteFibrePointCost A x (p i)-σ*(p i : ℝ)
  have hEach (i : ℕ) (hi : i < m) :
      finiteFibreColourCharge A x σ p yellow i ≤ g (i+1)-g i+P*U := by
    have hEnds := hend i hi
    have hSelf := hLower (p i) (p (i+1)) hEnds.2.1
    have hMon := mul_le_mul_of_nonneg_left ((allowance_mono hEnds.2.2).trans hU) hP
    unfold finiteFibreColourCharge
    simp only [hyellow i,↓reduceIte]
    rw [Nat.cast_sub hEnds.2.1]
    dsimp only [g]
    linarith only [hSelf,hMon]
  have hSum :
      (∑ i ∈ Finset.range m, finiteFibreColourCharge A x σ p yellow i)
      ≤ g m-g 0+(m : ℝ)*(P*U) := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, (g (i+1)-g i+P*U) :=
        Finset.sum_le_sum fun i hi => hEach i (Finset.mem_range.mp hi)
      _ = _ := by
        rw [Finset.sum_add_distrib,partition_sum_adjacent_sub]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  dsimp only [g] at hSum
  rw [hp₀,hp₁] at hSum
  have hUn : 0 ≤ U := le_trans (by
    have hh := allowance_one_le r
    linarith only [hh]) hU
  nlinarith only [hBound,hSum,mul_nonneg hP hUn]

/-- Retention of point information in an oracle containing the direction
turns an unconditional direction lower bound into the mixed-scale
finite condition used by the local fibre estimates. -/
theorem finiteFibre_direction_budget_of_retention
    (A J : Set ℕ) (hAJ : charOracle A ≤ᵀ charOracle J)
    (x e : PlanePoint) (heJ : charOracle (pointOracle e) ≤ᵀ charOracle J) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u b : ℕ), u ≤ b → ∀ loss : ℝ,
        finiteFibrePointCost A x b-loss ≤ finiteFibrePointCost J x b →
        finiteFibrePointCost A e u-loss-C*finiteFibreAllowance b
          ≤ finiteFibreConditionCost A e x u b := by
  obtain ⟨C,hC,hSymm⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_symmetry A J hAJ e x heJ
  refine ⟨C,hC,?_⟩
  intro u b hub loss hret
  have h := hSymm u b hub
  change finiteFibrePointCost A e u+finiteFibrePointCost J x b ≤
    finiteFibrePointCost A x b+finiteFibreConditionCost A e x u b+
      C*finiteConditionedLog b+C at h
  change finiteFibrePointCost A e u-loss-C*(finiteConditionedLog b+1) ≤
    finiteFibreConditionCost A e x u b
  linarith only [h,hret]

end

end Kolmogorov.PointToSet
