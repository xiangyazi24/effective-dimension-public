/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LocalizedFarCellEnumeration
import EffectiveDimension.UniformOracle.CapOracleBase
import Batteries.Tactic.OpenPrivate

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal
noncomputable section

open private oracle_ignoring from EffectiveDimension.Line.LocalizedFarCellEnumeration

private theorem empty_oracle_precision_cost :
    ∃ c : ℕ, ∀ (A : Set ℕ) (p z : PlanePoint) (r m : ℕ),
      uPrecisionComplexityNat 2 A z r ≤ uPrecisionComplexityNat 2 ∅ z r + c ∧
      uConditionalPrecisionComplexityNat 2 2 A p z m r ≤
        uConditionalPrecisionComplexityNat 2 2 ∅ p z m r + c := by
  obtain ⟨c,hc⟩ := oracle_ignoring
  refine ⟨c,?_⟩
  intro A p z r m
  have hU : uPrecisionComplexity 2 A z r ≤
      uPrecisionComplexity 2 ∅ z r + c :=
    iInf₂_le_iInf₂_add fun i _ => by
      exact_mod_cast hc A (natBits (euclideanCanonicalIndex 2 i)) []
  have hC : uConditionalPrecisionComplexity 2 2 A p z m r ≤
      uConditionalPrecisionComplexity 2 2 ∅ p z m r + c :=
    iSup₂_le_iSup₂_add fun j _ => iInf₂_le_iInf₂_add fun i _ => by
      exact_mod_cast hc A (natBits (euclideanCanonicalIndex 2 i))
        (natBits (euclideanCanonicalIndex 2 j))
  have hUfin : uPrecisionComplexity 2 ∅ z r ≠ ⊤ := by
    let i := euclideanPointIndex z r
    have h : uPrecisionComplexity 2 ∅ z r ≤
        (uK ∅ (natBits (euclideanCanonicalIndex 2 i)) [] : ENat) := by
      unfold uPrecisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le (euclideanPointIndex_spec z r) le_rfl)
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  -- A single admissible output code supplies a finite bound for every condition.
  let i₀ := euclideanPointIndex p m
  let w₀ := natBits (euclideanCanonicalIndex 2 i₀)
  obtain ⟨b,hb⟩ := exists_uK_oraclePrefixComplexityNat_comparison ∅
  obtain ⟨d,hd⟩ := oracle_condition_map_le ∅
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let B := oraclePrefixComplexityNat ∅ w₀ [] + d + b
  have hw (y : BitString) : uK ∅ w₀ y ≤ B :=
    (hb w₀ y).1.trans (Nat.add_le_add_right (hd w₀ y) b)
  have hbound : uConditionalPrecisionComplexity 2 2 ∅ p z m r ≤ (B : ENat) := by
    unfold uConditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun _ =>
      iInf_le_of_le i₀ (iInf_le_of_le (euclideanPointIndex_spec p m) ?_)
    exact_mod_cast hw (natBits (euclideanCanonicalIndex 2 j))
  have hCfin := ne_top_of_le_ne_top (ENat.natCast_ne_top B) hbound
  exact ⟨toNat_le_toNat_add_of_le_add_of_ne_top hU hUfin,
    toNat_le_toNat_add_of_le_add_of_ne_top hC hCfin⟩

/-- Stull, arXiv:2102.00134v3, Lemma 6, in the uniform oracle model.
For a fixed incident line and abscissa, a low parameter complexity and a
distance-dependent lower bound for local incident competitors give the
triple-description estimate with loss `4 * ε / δ * r` and a logarithmic
coefficient independent of the oracle, both precisions and all rates.
The far-cell rank estimate absorbs the logarithmic cost without division
by the separation rate; the right-hand information quantities are relative
to the same oracle. No numerical rate ceiling or precision ordering is needed. -/
theorem stull2102_lemma6_uniform (a b x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : Set ℕ) (r m : ℕ) (ε η δ : ℝ),
        0 < ε → 0 < η → 0 < δ →
        (uPrecisionComplexityNat 2 A (lineParameters a b) r : ℝ) ≤
          (η + ε) * (r : ℝ) →
        (∀ u v : ℝ, u * x + v = a * x + b →
          dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) < dyadicRadius m →
          (η - ε) * (r : ℝ) + δ * ((r : ℝ) + Real.logb 2
            (dist (lineParameters u v) (lineParameters a b))) ≤
          (uPrecisionComplexityNat 2 A (lineParameters u v) r : ℝ)) →
        (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r : ℝ) ≤
          (uPrecisionComplexityNat 2 A (linePoint a b x) r : ℝ) +
          (uConditionalPrecisionComplexityNat 2 2 A
            (lineParameters a b) (linePoint a b x) m r : ℝ) +
          (4 * ε / δ) * (r : ℝ) +
          C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨C₀,G,hC₀,hG,hpool⟩ := localized_incident_rank_or_far_hit a b x
  refine ⟨2*C₀+2*G,by positivity,?_⟩
  -- The argument does not need positivity of the reference rate η.
  intro A r m ε η δ hε _ hδ hParam hComp
  obtain ⟨N,_,hRank,hFar⟩ := hpool A r m
  let S : ℝ := Real.logb 2 ((r : ℝ) + 2) + 1
  let L : ℝ := Real.logb 2 (N : ℝ)
  let R : ℝ := (4 * ε / δ) * (r : ℝ)
  have hS : 1 ≤ S := by
    dsimp only [S]
    linarith only [capLogScale_nonneg r]
  have hE : 0 ≤ C₀*S := mul_nonneg hC₀ (by linarith only [hS])
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hbudget : L ≤ R + C₀*S + 2*G := by
    rcases hFar with hsmall | ⟨u,v,hi,hs,hl,hgeo,hcost⟩
    · change L ≤ G at hsmall
      linarith only [hsmall,hR,hE,hG]
    · change L/2-G ≤ (r : ℝ) + Real.logb 2
        (dist (lineParameters u v) (lineParameters a b)) at hgeo
      change (uPrecisionComplexityNat 2 A (lineParameters u v) r : ℝ) + L ≤
        (uPrecisionComplexityNat 2 A (lineParameters a b) r : ℝ) + C₀*S at hcost
      have hLower := hComp u v hi hs hl
      have hDist := mul_le_mul_of_nonneg_left hgeo hδ.le
      have hlinear : (1+δ/2)*L ≤ 2*ε*(r : ℝ) + C₀*S + δ*G := by
        nlinarith only [hParam,hLower,hcost,hDist]
      have hcancel : δ*R = 4*ε*(r : ℝ) := by
        dsimp only [R]
        rw [← mul_assoc, mul_comm δ (4*ε/δ), div_mul_cancel₀ _ hδ.ne']
      have hExtra := mul_nonneg (show 0 ≤ δ/2 by positivity) hE
      -- Retain the coefficient one on L when eliminating the distance.
      by_contra! hbad
      have hbad' := mul_lt_mul_of_pos_left hbad (show 0 < 1+δ/2 by positivity)
      nlinarith only [hbad',hlinear,hcancel,hR,hG,hExtra]
  have hGscale : 2*G ≤ 2*G*S := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hS
      (show 0 ≤ 2*G by positivity)
  dsimp only [L,R,S] at hbudget
  dsimp only [S] at hGscale
  nlinarith only [hRank,hbudget,hGscale]

/-- Stull, arXiv:2102.00134v3, Lemma 6, with the ordinary right-hand
information quantities represented by the empty specialization of the
uniform oracle machine. The relative low-complexity and local competitor
hypotheses imply the triple-description bound for all natural precisions
and positive real rates. The logarithmic coefficient depends on the fixed
line and abscissa, not on the oracle or rates; the rate-description charge
and the printed lower threshold on precision are unnecessary in this model. -/
theorem stull2102_lemma6 (a b x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : Set ℕ) (r m : ℕ) (ε η δ : ℝ),
        0 < ε → 0 < η → 0 < δ →
        (uPrecisionComplexityNat 2 A (lineParameters a b) r : ℝ) ≤
          (η + ε) * (r : ℝ) →
        (∀ u v : ℝ, u * x + v = a * x + b →
          dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
          dist (lineParameters u v) (lineParameters a b) < dyadicRadius m →
          (η - ε) * (r : ℝ) + δ * ((r : ℝ) + Real.logb 2
            (dist (lineParameters u v) (lineParameters a b))) ≤
          (uPrecisionComplexityNat 2 A (lineParameters u v) r : ℝ)) →
        (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r : ℝ) ≤
          (uPrecisionComplexityNat 2 ∅ (linePoint a b x) r : ℝ) +
          (uConditionalPrecisionComplexityNat 2 2 ∅
            (lineParameters a b) (linePoint a b x) m r : ℝ) +
          (4 * ε / δ) * (r : ℝ) +
          C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨C,hC,hUniform⟩ := stull2102_lemma6_uniform a b x
  obtain ⟨c,hc⟩ := empty_oracle_precision_cost
  refine ⟨C+2*(c : ℝ),by positivity,?_⟩
  intro A r m ε η δ hε hη hδ hParam hComp
  have h := hUniform A r m ε η δ hε hη hδ hParam hComp
  obtain ⟨hu,hv⟩ := hc A (lineParameters a b) (linePoint a b x) r m
  have hu' : (uPrecisionComplexityNat 2 A (linePoint a b x) r : ℝ) ≤
      (uPrecisionComplexityNat 2 ∅ (linePoint a b x) r : ℝ) + (c : ℝ) := by
    exact_mod_cast hu
  have hv' : (uConditionalPrecisionComplexityNat 2 2 A
      (lineParameters a b) (linePoint a b x) m r : ℝ) ≤
      (uConditionalPrecisionComplexityNat 2 2 ∅
        (lineParameters a b) (linePoint a b x) m r : ℝ) + (c : ℝ) := by
    exact_mod_cast hv
  have hScale : 1 ≤ Real.logb 2 ((r : ℝ) + 2) + 1 := by
    linarith only [capLogScale_nonneg r]
  have hCost : 2*(c : ℝ) ≤ 2*(c : ℝ)*(Real.logb 2 ((r : ℝ)+2)+1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hScale
      (show 0 ≤ 2*(c : ℝ) by positivity)
  nlinarith only [h,hu',hv',hCost]

end

end Kolmogorov.PointToSet
