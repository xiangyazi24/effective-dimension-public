/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma9Fibre
import EffectiveDimension.Projections.FiniteFibreEnumeration
import EffectiveDimension.Line.CompetingLines

/-!
# Ordinary-complexity enumeration on a projection fibre

Stull, Pinned Distance Sets Using Effective Dimension, Lemma 9.
The search uses the empty oracle and empty finite advice. The
printed ordinary competitor inequality bounds its correction rank;
there is no complexity cap to remove.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- Conditioning on the empty word with canonical output codes cannot
reduce ordinary precision complexity. Stull, Section 2.1. -/
theorem pinnedProjection_ordinary_le_empty_advice
    (A : Set ℕ) (z : PlanePoint) (r : ℕ) :
    precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) ≤
      advisedPrecisionComplexityNat 2 A z r [] := by
  have h :
      (precisionComplexityNat (euclideanPresentation 2) A z
        (dyadicRadius r) : ENat) ≤ advisedPrecisionComplexity 2 A z r [] := by
    unfold advisedPrecisionComplexity
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact_mod_cast (euclideanPrecisionComplexity_le_canonical A 2 z r i hi)
  have hfinite := advisedPrecisionComplexity_finite 2 A z r []
  have hcast :
      (advisedPrecisionComplexityNat 2 A z r [] : ENat) =
        advisedPrecisionComplexity 2 A z r [] := by
    unfold advisedPrecisionComplexityNat
    exact ENat.natCast_toNat hfinite
  rw [← hcast] at h
  exact ENat.natCast_le_natCast.mp h

private def pinnedEmptyAdvicePair (v : BitString) : BitString := pairCode v []

private theorem pinnedEmptyAdvicePair_computable :
    Computable pinnedEmptyAdvicePair := by
  have h := pairCode_computable.comp
    ((Computable.id : Computable (fun v : BitString => v)).pair
      (Computable.const ([] : BitString)))
  exact h.of_eq (fun _ => rfl)

/-- Ordinary seed and competitor complexities imply the four-precision
fibre estimate at positive coarse precision. The search budget is the
attained minimum, so the rational cap parameters are not encoded.
Stull, Lemma 9, finite fibre enumeration. -/
theorem pinnedProjection_ordinary_fibre
    (z : PlanePoint) (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (e : PlanePoint) (η : ℚ) (r t : ℕ),
        ‖e‖ = 1 → 1 ≤ t → t ≤ r →
        (precisionComplexityNat (euclideanPresentation 2)
          (∅ : Set ℕ) z (dyadicRadius r) : ℝ) ≤
          ((η : ℝ) + (ε : ℝ)/2)*(r : ℝ) →
        PinnedProjectionFibreSeparation z e η ε r t →
        (fibreConditionalComplexityNat (∅ : Set ℕ) z e r t : ℝ) ≤
          3*(ε : ℝ)*(r : ℝ)+C*finiteConditionedLog r+C := by
  obtain ⟨C,hC,D,hD,hEnum⟩ :=
    finiteFibre_enumeration_log (∅ : Set ℕ) z
  obtain ⟨c,hc⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 (∅ : Set ℕ)
  obtain ⟨d,hd⟩ := oracle_condition_map_le (∅ : Set ℕ)
    pinnedEmptyAdvicePair pinnedEmptyAdvicePair_computable
  let B : ℝ := C+(c : ℝ)
  have _hB : 0 ≤ B := by dsimp only [B]; positivity
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨N,hN⟩ := eventually_logarithmic_precision_bound
    B ((ε : ℝ)/4) (by positivity)
  let Z : ℝ := 2*B+D+2*(N : ℝ)+(d : ℝ)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  refine ⟨Z,hZ,?_⟩
  intro e η r t he ht htr hseed hsep
  let L := finiteConditionedLog r
  let E := B*L+B
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans
    (finiteConditionedLog_one_le r)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let H : ℝ := (3/2 : ℝ)*(ε : ℝ)*(r : ℝ)+E+(N : ℝ)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hseedAdv : (advisedPrecisionComplexityNat 2 (∅ : Set ℕ) z r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2)
        (∅ : Set ℕ) z (dyadicRadius r) : ℝ)+(c : ℝ) := by
    exact_mod_cast hc [] z r
  have hEnumAt := hEnum [] e r t H he ht htr hH (by
    intro s hts hsr w hnear hlow hhigh hproj hw
    by_cases hrN : N ≤ r
    · have hpos : 0 < (r : ℝ) := by
        exact_mod_cast (show 0 < r by omega)
      have hEsmall : E < ((ε : ℝ)/2)*(r : ℝ) := by
        have h := hN r hrN
        change E ≤ ((ε : ℝ)/4)*(r : ℝ) at h
        have hmul := mul_pos hεR hpos
        linarith only [h,hmul]
      have hne : w ≠ z := by
        intro h
        subst w
        rw [dist_self] at hlow
        exact (not_le_of_gt (dyadicRadius_pos s)) hlow
      have hlowK := pinnedProjection_fibre_annular_lower
        z e η ε r t hsep w s hne hnear hproj (by omega) hsr hlow hhigh
      have hwOrd :
          (precisionComplexityNat (euclideanPresentation 2) (∅ : Set ℕ)
            w (dyadicRadius r) : ℝ) ≤
            (advisedPrecisionComplexityNat 2 (∅ : Set ℕ) w r [] : ℝ) := by
        exact_mod_cast pinnedProjection_ordinary_le_empty_advice (∅ : Set ℕ) w r
      have hcost :
          (precisionComplexityNat (euclideanPresentation 2) (∅ : Set ℕ)
            w (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) (∅ : Set ℕ)
            z (dyadicRadius r) : ℝ)+E := by
        have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hL
        change _ ≤ (advisedPrecisionComplexityNat 2 (∅ : Set ℕ) z r [] : ℝ)+C*L+C at hw
        dsimp only [E,B]
        nlinarith only [hwOrd,hw,hseedAdv,h]
      have hUpper : (precisionComplexityNat (euclideanPresentation 2)
          (∅ : Set ℕ) z (dyadicRadius r) : ℝ) ≤
          (η : ℝ)*(r : ℝ)+((ε : ℝ)/2)*(r : ℝ) := by
        linarith only [hseed]
      have hLower : (η : ℝ)*(r : ℝ)+
          min ((ε : ℝ)*(r : ℝ))
            (((r-s : ℕ) : ℝ)-(ε : ℝ)*(r : ℝ)) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (∅ : Set ℕ) z (dyadicRadius r) : ℝ)+E :=
        hlowK.trans hcost
      have hRank := pinnedProjection_twoCoordinate_rank
        (η : ℝ) (ε : ℝ) r s E
        (precisionComplexityNat (euclideanPresentation 2)
          (∅ : Set ℕ) z (dyadicRadius r) : ℝ)
        hEsmall hUpper hLower
      dsimp only [H]
      linarith only [hRank,Nat.cast_nonneg (α := ℝ) N]
    · have hsmall : ((r-s : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show r-s ≤ N by omega)
      have hεr := mul_nonneg hεR.le (Nat.cast_nonneg (α := ℝ) r)
      dsimp only [H]
      linarith only [hsmall,hεr,hE])
  have hRemove := fibreCapWordRemoval_of_string_bound
    (∅ : Set ℕ) z e r t [] d (fun u v => hd u v)
  have hRemoveR :
      (fibreConditionalComplexityNat (∅ : Set ℕ) z e r t : ℝ) ≤
      (advisedFibreConditionalComplexityNat (∅ : Set ℕ) z e r t [] : ℝ)+(d : ℝ) := by
    exact_mod_cast hRemove
  have hExtra := mul_nonneg
    (show 0 ≤ 2*(N : ℝ)+(d : ℝ) by positivity) hL
  change _ ≤ 2*H+D*L+D at hEnumAt
  change _ ≤ 3*(ε : ℝ)*(r : ℝ)+Z*L+Z
  dsimp only [H,E,Z] at hEnumAt ⊢
  nlinarith only [hEnumAt,hRemoveR,hExtra]

end

end Kolmogorov.PointToSet
