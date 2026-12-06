/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullProfileDeficit
import EffectiveDimension.Projections.UniformBootstrapPremises

/-!
# Half-information estimates for projection partitions

Fiedler--Stull, Universal Sets for Projections, Proposition 25.
The planar precision profile is nondecreasing and grows at most
two bits per unit of precision, with logarithmic error. Its
endpoint average is a valid cap target up to logarithmic error.
Consequently every block recovers at least half its information
increment, without classifying the block as yellow or teal.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability BigOperators

noncomputable section

private theorem halfInformation_telescope (g : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (g (j+1)-g j)/2) = (g m-g 0)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    ring

/-- A finite partition with an ordinary direction cutoff yields
half the source precision complexity, less a charge for the
initial description and the direction and retention deficits.
The logarithmic coefficient precedes the number of blocks and
both additive deficits. Fiedler--Stull, Proposition 25. -/
theorem fiedlerStull_halfPartition
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a r t m : ℕ) (p : ℕ → ℕ) (d q : ℝ),
        1 ≤ a → a ≤ r → p 0 = a → p m = r → t ≤ r →
        0 ≤ d → 0 ≤ q →
        (∀ j < m, a ≤ p j ∧ p j ≤ p (j+1) ∧
          p (j+1) ≤ r ∧ p (j+1)-p j ≤ t) →
        (∀ u : ℕ, u ≤ t → (u : ℝ)-d ≤ finiteFibrePointCost A e u) →
        (∀ u : ℕ, a ≤ u → u ≤ r →
          finiteFibrePointCost A x u-q ≤ finiteFibrePointCost O x u) →
        finiteFibrePointCost A x r/2-finiteFibrePointCost A x a/2-
          (4*(m : ℝ)*(d+q)+q)-C*((m : ℝ)+1)*finiteFibreAllowance r ≤
          (precisionComplexityNat realPresentation O
            (projectionScalar e x) (dyadicRadius r) : ℝ) := by
  obtain ⟨S,hS,hSym⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry
    A O hAO e x heO
  obtain ⟨G,hG,hGrowth⟩ := stullPrecisionGrowth_le A x
  obtain ⟨P,hP,hProfile⟩ := fiedlerStull_profile_deficit A x 1 zero_lt_one
  obtain ⟨V,hV,hGrid⟩ := stullProjection_canonicalLocalInformation_le_fibre A
  obtain ⟨Q,hQ,hPay⟩ := fiedlerStull_projection_information_payment A O hAO x e heO
  obtain ⟨cChain,hChain0,hChain⟩ := oracle_conditional_prefix_partition_le A
  obtain ⟨cCoarse,hCoarse⟩ := stullProjectionLocalGrid_conditionCoarsening A
  obtain ⟨cGrid,hGridFull⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv
    2 3 (by decide) (by decide) A
  obtain ⟨cStart,hStart⟩ := oracle_coarseGridCode_le_euclideanPrecisionComplexity A 2
  obtain ⟨cIgnore,hIgnore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let H := 4*(S+G)+P+V
  let C := H+16+|cCoarse|+cChain+|cGrid|+|cStart|+(cIgnore : ℝ)+Q
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a r t m p d q ha har hleft hright htr hd hq hblock hdir hret
  let F := finiteFibrePointCost A x
  let L := finiteConditionedLog r
  let U := finiteFibreAllowance r
  let Y := stullProjectionConditionCode x e r
  let W := stullProjectionOutputCode x
  let δ := d+q+(S+G)*U
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans (finiteConditionedLog_one_le r)
  have hU : 1 ≤ U := by change 1 ≤ L+1; linarith
  have hU0 : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 1).trans hU
  have hUL (c : ℝ) : c*L+c=c*U := by change c*L+c=c*(L+1); ring
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hEach (j : ℕ) (hj : j < m) :
      (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ) ≤
        (F (p (j+1))-F (p j))/2+4*(d+q)+(H+4+|cCoarse|)*U := by
    obtain ⟨hai,hib,hbr,hwidth⟩ := hblock j hj
    let i := p j
    let b := p (j+1)
    have hab : a ≤ b := hai.trans hib
    let T := (F i+F b)/2
    have hT : 0 ≤ T := by dsimp only [T,F,finiteFibrePointCost]; positivity
    have hdir' : ∀ u : ℕ, u ≤ b-i →
        (1 : ℝ)*(u : ℝ)-δ ≤ finiteFibreConditionCost A e x u b := by
      intro u hu
      have hh := hSym u b (hu.trans (Nat.sub_le _ _))
      change finiteFibrePointCost A e u+finiteFibrePointCost O x b ≤
        F b+finiteFibreConditionCost A e x u b+S*finiteConditionedLog b+S at hh
      have hs := mul_le_mul_of_nonneg_left (fiedlerStull_log_mono hbr) hS
      have hgu := mul_nonneg hG hU0
      dsimp only [δ]
      nlinarith only [hh,hs,hdir u (hu.trans hwidth),hret b hab hbr,hUL S,hgu]
    have hmono {k l : ℕ} (h : k ≤ l) : F k ≤ F l := by
      show finiteFibrePointCost A x k ≤ finiteFibrePointCost A x l
      exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 A x k l h
    have htarget : ∀ k : ℕ, i ≤ k → k ≤ b →
        T-δ ≤ F k+(1 : ℝ)*((b-k : ℕ) : ℝ) := by
      intro k hik hkb
      have hg := hGrowth k b hkb
      change F b-F k ≤ 2*((b : ℝ)-(k : ℝ))+G*finiteConditionedLog b+G at hg
      have hlog := mul_le_mul_of_nonneg_left (fiedlerStull_log_mono hbr) hG
      have hgU := mul_nonneg hG hU0
      have hsU := mul_nonneg hS hU0
      rw [Nat.cast_sub hkb]
      dsimp only [T,δ]
      nlinarith only [hg,hlog,hmono hik,hUL G,hgU,hsU,hd,hq]
    have h := hProfile e i b T δ he (ha.trans hai) hib hT hδ hdir' htarget
    change _ ≤ max 0 (F b-T)+(2+2/(1 : ℝ))*δ+P*finiteFibreAllowance b at h
    have hTle : T ≤ F b := by dsimp only [T]; linarith only [hmono hib]
    rw [max_eq_right (sub_nonneg.mpr hTle)] at h
    have hv := hGrid x e b i hib
    have hc := hCoarse x e r i b hbr
    change (oraclePrefixComplexityNat A (W b) (pairCode Y (W i)) : ℝ) ≤
      stullProjectionCanonicalLocalInformation A x e b i+4*L+cCoarse at hc
    change _ ≤ (fibreConditionalComplexityNat A x e b i : ℝ)+
      V*finiteConditionedLog b+V at hv
    have hp : P*finiteConditionedLog b ≤ P*L :=
      mul_le_mul_of_nonneg_left (fiedlerStull_log_mono hbr) hP
    have hv' : V*finiteConditionedLog b ≤ V*L :=
      mul_le_mul_of_nonneg_left (fiedlerStull_log_mono hbr) hV
    have hP' : P*finiteFibreAllowance b=P*finiteConditionedLog b+P := by
      unfold finiteFibreAllowance
      ring
    rw [hP'] at h
    have hExtra := mul_le_mul_of_nonneg_left hU (abs_nonneg cCoarse)
    change (oraclePrefixComplexityNat A (W b) (pairCode Y (W i)) : ℝ) ≤
      (F b-F i)/2+4*(d+q)+(H+4+|cCoarse|)*U
    dsimp only [T,δ,H] at h ⊢
    nlinarith only [h,hv,hc,hp,hv',hUL P,hUL V,hUL 4,hExtra,le_abs_self cCoarse]
  have hsum : (∑ j ∈ Finset.range m,
      (oraclePrefixComplexityNat A (W (p (j+1))) (pairCode Y (W (p j))) : ℝ)) ≤
      (F (p m)-F (p 0))/2+(m : ℝ)*(4*(d+q)+(H+4+|cCoarse|)*U) := by
    calc
      _ ≤ ∑ j ∈ Finset.range m,
          ((F (p (j+1))-F (p j))/2+(4*(d+q)+(H+4+|cCoarse|)*U)) :=
        Finset.sum_le_sum fun j hj => by
          have h := hEach j (Finset.mem_range.mp hj)
          linarith only [h]
      _ = _ := by
        rw [Finset.sum_add_distrib,halfInformation_telescope (fun j => F (p j))]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [hleft,hright] at hsum
  have hChain' := hChain Y (fun j => W (p j)) m
  rw [hleft,hright] at hChain'
  have hStart' : (oracleComplexity A (W a) : ℝ) ≤ F a+4*L+cStart := by
    have hh := hStart x a
    change (oracleComplexity A (W a) : ℝ) ≤ F a+4*finiteConditionedLog a+cStart at hh
    have hl : finiteConditionedLog a ≤ L := fiedlerStull_log_mono har
    linarith only [hh,hl]
  have hIgnore' : (oraclePrefixComplexityNat A (W a) Y : ℝ) ≤
      (oracleComplexity A (W a) : ℝ)+(cIgnore : ℝ) := by
    exact_mod_cast hIgnore (W a) Y
  have hGrid' : stullProjectionConditionalInformation A x e r ≤
      (oraclePrefixComplexityNat A (W r) Y : ℝ)+8*L+cGrid :=
    (hGridFull x (stullProjectionConditionPoint x e) r).1
  have hpay := hPay r
  have hBase : 12*L+cStart+cGrid+(cIgnore : ℝ)+Q*U ≤ C*U := by
    have hh₁ := mul_le_mul_of_nonneg_left hU (abs_nonneg cStart)
    have hh₂ := mul_le_mul_of_nonneg_left hU (abs_nonneg cGrid)
    have hh₃ := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) cIgnore)
    have hh₄ := mul_nonneg (show 0 ≤ H+4+|cCoarse|+cChain by positivity) hU0
    dsimp only [C]
    nlinarith only [hh₁,hh₂,hh₃,hh₄,hUL 12,le_abs_self cStart,le_abs_self cGrid]
  have hStep : (H+4+|cCoarse|)*U+cChain ≤ C*U := by
    have hh₁ := mul_le_mul_of_nonneg_left hU hChain0
    have hh₂ := mul_nonneg (show 0 ≤ 12+|cGrid|+|cStart|+(cIgnore : ℝ)+Q by positivity) hU0
    dsimp only [C]
    nlinarith only [hh₁,hh₂]
  have hStep' := mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg (α := ℝ) m)
  change finiteFibrePointCost O x r ≤ _+stullProjectionConditionalInformation A x e r+Q*U at hpay
  change F r/2-F a/2-(4*(m : ℝ)*(d+q)+q)-C*((m : ℝ)+1)*U ≤ _
  nlinarith only [hsum,hChain',hStart',hIgnore',hGrid',hpay,hBase,hStep',hret r har le_rfl]

end

end Kolmogorov.PointToSet
