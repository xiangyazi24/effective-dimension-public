/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FractionalFibreAnnularRank
import EffectiveDimension.Projections.LocalFibreGeometryCoding
import EffectiveDimension.Projections.LocalCapSeed
import EffectiveDimension.Projections.LocalCodeRecovery

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

private theorem budgeted_code_witness
    (A : Set ℕ) (z : PlanePoint) (r : ℕ) (σ w : BitString)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun p : BitString × BitString => T p.1 p.2))
    (h : ∀ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r →
      T w (natBits (euclideanCanonicalIndex 2 i)) = true) :
    ∃ y : BitString,
      y ∈ budgetedSearchOutput A T hT σ w (advisedPrecisionComplexityNat 2 A z r σ) ∧
      T w y = true ∧
      oraclePrefixComplexityNat A y σ ≤ advisedPrecisionComplexityNat 2 A z r σ := by
  obtain ⟨i,hi,p,hp,hprod⟩ := localCapSeed_program A z r σ
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (budgetedSearchOutput_exists A T hT σ w
    (advisedPrecisionComplexityNat 2 A z r σ) ⟨p,_,hp.le,hprod,h i hi⟩)
  exact ⟨y,hy,budgetedSearchOutput_sound A T hT σ w _ y hy⟩

private theorem localCost_from_offset
    (A : Set ℕ) (z : PlanePoint) (K r s : ℕ) (M : ℝ)
    (y cond : BitString) (hs : s ≤ r)
    (hK : M*(2 : ℝ)^(dyadicGridShift 2)+2 ≤ (K : ℝ))
    (hDist : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) z ≤
      M*dyadicRadius s)
    (E : ℝ)
    (hCost : ∀ index : ℕ, index < (2*localOffsetRadius K r s+1)^2 →
      (oraclePrefixComplexityNat A (localVariableOffsetCode K y r s index) cond : ℝ) ≤
        ((natBits index).length : ℝ) + E) :
    ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
      (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) cond : ℝ) ≤
        2*((r-s : ℕ):ℝ) + (2*Real.logb 2 ((2 : ℝ)*K+1)+1) + E := by
  obtain ⟨index,hi,hCode⟩ := localVariableOffsetCode_exists z y M K r s hs hK hDist
  obtain ⟨i,hball,hcanon⟩ := localGrid_precision_index z r
  refine ⟨i,hball,?_⟩
  have hcost := hCost index hi
  have hbits := localVariableOffsetCode_bits K r s index hi
  rw [hCode] at hcost
  rw [hcanon]
  linarith only [hcost,hbits]

private theorem localRaw_linear (K r s index : ℕ)
    (hi : index < (2*localOffsetRadius K r s+1)^2)
    (B : ℝ) (hB : 2 + (2*Real.logb 2 ((2 : ℝ)*K+1)+1) ≤ B) :
    ((natBits index).length : ℝ) ≤ B*((r : ℝ)+2) := by
  let C := 2*Real.logb 2 ((2 : ℝ)*K+1)+1
  have hc : 0 ≤ C := by
    have hC := Real.logb_nonneg (by norm_num : (1 : ℝ)<2)
      (show 1 ≤ (2 : ℝ)*K+1 by have := Nat.cast_nonneg (α := ℝ) K; linarith)
    dsimp [C]
    linarith
  have hb := localVariableOffsetCode_bits K r s index hi
  have hrs : ((r-s : ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le r s
  have h := mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ ↑r+2 by positivity)
  have hmul := mul_nonneg hc (show (0 : ℝ) ≤ r by positivity)
  dsimp only [C] at hmul hc
  nlinarith only [hb,hrs,h,hmul,hc]

/-- Fractional first-hit decoding with separate separation and offset
budgets. The loss is proportional to the cap tolerance divided by
the directional slope. -/
def FractionalFibreLocalCodeBound
    (A : Set ℕ) (z : PlanePoint) (slope : ℝ) (θ : ℚ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, 4 ≤ N ∧
    ∀ η : ℚ, 0 ≤ η → ∀ a r : ℕ, 1 ≤ a → a ≤ r → N ≤ r →
      ∀ e : PlanePoint, ‖e‖ = 1 →
        (advisedPrecisionComplexityNat 2 A z r
          (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
            ((η : ℝ) + (θ : ℝ)/2)*(r : ℝ) →
        FractionalFibreCompetitorCondition A z e slope η θ r a →
        ∀ j : ℕ,
          dist ((euclideanPresentation 3).ι j)
            (euclideanAppend (euclideanOne (projectionScalar e z)) e) < dyadicRadius r →
          ∀ k : ℕ, dist ((euclideanPresentation 2).ι k) z < dyadicRadius a →
            ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
              (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i))
                (pairCode
                  (pairCode (natBits (euclideanCanonicalIndex 3 j))
                    (natBits (euclideanCanonicalIndex 2 k)))
                  (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r)) : ℝ) ≤
                (4*(θ : ℝ)/slope)*(r : ℝ) + D*Real.logb 2 ((r : ℝ)+2)+D

/-- Under the exact finite rational geometry contract, threshold,
rank, first-hit computation, capped seed and variable correction
assemble the per-condition-centre conclusion. -/
theorem fractionalFibreLocalCodeBound_of_geometry
    (A : Set ℕ) (z : PlanePoint) (slope : ℝ) (hsl : 0 < slope)
    (θ : ℚ) (hθ : 0 < θ)
    (M : ℝ) (hM : 0 ≤ M) (gap menu : ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun p : BitString × BitString => T p.1 p.2))
    (query : BitString → BitString → ℕ → ℕ → ℕ → BitString)
    (hq : Computable (fun u : (((BitString × BitString) × ℕ) × ℕ) × ℕ =>
      query u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2 u.2))
    (hGeo : LocalFibreGeometry z M gap menu T query) :
    FractionalFibreLocalCodeBound A z slope θ := by
  obtain ⟨N,hN,hRank⟩ := fractionalFibre_annularRank_bound A z slope hsl θ hθ M hM
  obtain ⟨K,hK⟩ := exists_nat_gt ((M+2)*(2 : ℝ)^(dyadicGridShift 2)+2)
  obtain ⟨Bcap,hBc,hCapLinear⟩ := localCapBudget_linear A z
  let C0 : ℝ := 2*Real.logb 2 ((2 : ℝ)*K+1)+1
  have hC0 : 0 ≤ C0 := by
    have h := Real.logb_nonneg (by norm_num : (1 : ℝ)<2)
      (show 1 ≤ (2 : ℝ)*K+1 by have := Nat.cast_nonneg (α := ℝ) K; linarith)
    dsimp [C0]
    linarith
  let B := Bcap + (menu : ℝ) + C0+3
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) menu]
  have hB0 : 2+C0 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) menu]
  have hBcap : Bcap ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) menu]
  obtain ⟨Dh,hDh,hHit⟩ := localRecover_hit_cost A K B hB T hT query hq
  obtain ⟨Dd,hDd,hDirect⟩ := localRecover_direct_cost A K B hB
  let D := Dh+Dd+C0+2*(gap : ℝ)
  refine ⟨D,by positivity,N,hN,?_⟩
  intro η _ a r ha har hNr e he hCap hComp j hj k hk
  let j0 := natBits (euclideanCanonicalIndex 3 j)
  let k0 := natBits (euclideanCanonicalIndex 2 k)
  let σ := advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r
  let cond := pairCode (pairCode j0 k0) σ
  let L := Real.logb 2 ((r : ℝ)+2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hθr : 0 ≤ (4*(θ : ℝ)/slope)*(r : ℝ) := by positivity
  by_cases hwide : a+gap ≤ r
  · obtain ⟨beta,hbeta,hAccept,hSound⟩ := hGeo e r a j k he ha hwide hj hk
    let b := advisedPrecisionComplexityNat 2 A z r σ
    let w := query j0 k0 a r beta
    obtain ⟨y,hy,hTest,hY⟩ := budgeted_code_witness A z r σ w T hT hAccept
    obtain ⟨x,hx,hn,hproj⟩ := hSound y hTest
    have hY' : (oraclePrefixComplexityNat A y σ : ℝ) ≤
        ((η : ℝ)+(θ : ℝ)/2)*(r : ℝ) :=
      (by exact_mod_cast hY : (oraclePrefixComplexityNat A y σ : ℝ) ≤ (b : ℝ)).trans hCap
    obtain ⟨s,hs,hDist,hsep⟩ := hRank η e x r a y hNr har hx hn hproj hComp hY'
    have hbu : (b : ℝ) ≤ B*((r : ℝ)+2) := (hCapLinear σ r).trans
      (mul_le_mul_of_nonneg_right hBcap (by positivity))
    have hbe : (beta : ℝ) ≤ B*((r : ℝ)+2) := by
      have hb' : (beta : ℝ) ≤ (menu : ℝ) := by exact_mod_cast hbeta
      have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (r : ℝ)+2 by
        have := Nat.cast_nonneg (α := ℝ) r; linarith) (show 0 ≤ B by linarith)
      linarith
    obtain ⟨i,hi,hcost⟩ := localCost_from_offset A z K r s (M+2) y cond hs hK.le hDist
      (Dh*L+Dh) (fun index hib => by
        have hh := hHit j0 k0 σ y r a s b beta index har hs hbu hbe
          (localRaw_linear K r s index hib B hB0) hy
        linarith only [hh])
    refine ⟨i,hi,?_⟩
    have hsc : Dh ≤ D := by
      dsimp [D]
      linarith [Nat.cast_nonneg (α := ℝ) gap]
    have hconst : C0+Dh ≤ D := by
      dsimp [D]
      linarith [Nat.cast_nonneg (α := ℝ) gap]
    have hscaled := mul_le_mul_of_nonneg_right hsc hL
    change (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) cond : ℝ) ≤ _
    change _ ≤ (4*(θ : ℝ)/slope)*(r : ℝ)+D*L+D
    change _ ≤ _+C0+(Dh*L+Dh) at hcost
    linarith only [hcost,hsep,hscaled,hconst]
  · have hDist : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 k0)) z ≤
        (M+2)*dyadicRadius a := by
      rw [localDecode_index_center]
      nlinarith only [hk,mul_nonneg hM (dyadicRadius_pos a).le,(dyadicRadius_pos a).le]
    obtain ⟨i,hi,hcost⟩ := localCost_from_offset A z K r a (M+2) k0 cond har hK.le hDist
      (Dd*L+Dd) (fun index hib => by
        have hh := hDirect j0 k0 σ r a index har (localRaw_linear K r a index hib B hB0)
        linarith only [hh])
    refine ⟨i,hi,?_⟩
    have hsc : Dd ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) gap]
    have hconst : 2*(gap : ℝ)+C0+Dd ≤ D := by dsimp [D]; linarith
    have hscaled := mul_le_mul_of_nonneg_right hsc hL
    have hgap : ((r-a : ℕ):ℝ) ≤ (gap : ℝ) := by exact_mod_cast (show r-a ≤ gap by omega)
    change (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) cond : ℝ) ≤ _
    change _ ≤ (4*(θ : ℝ)/slope)*(r : ℝ)+D*L+D
    change _ ≤ _+C0+(Dd*L+Dd) at hcost
    linarith only [hcost,hgap,hscaled,hconst,hθr]


end
end Kolmogorov.PointToSet
