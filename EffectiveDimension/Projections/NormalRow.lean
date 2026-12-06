/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RationalNormalReconstruction
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import EffectiveDimension.Euclidean.OneDimensionalPresentation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal information at two precision scales

Finite-advice precision complexity is compared on a bounded Euclidean
coordinate shell, with one coefficient for every point in the shell.
The normal to a planar projection fibre is reconstructed from two
rational centres, with the separation depth distinguished from the
reconstruction precision.

References: Lutz–Stull, *Projection Theorems Using Effective
Dimension*, MFCS 2018, Lemma 9; Lutz–Stull, *Bounding the Dimension
of Points on a Line*, Lemma 2.6(ii).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability Topology

noncomputable section

private theorem normalLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  exact Real.logb_nonneg
    (by norm_num : (1 : ℝ) < 2)
    (by
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr])

private theorem normalLog_mono (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have hcast : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith only [hcast]

private theorem normalLog_succ_le (s r : ℕ) (hsr : s ≤ r) :
    Real.logb 2 ((s : ℝ) + 1) ≤
      Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity)
  have hcast : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  linarith only [hcast]

private theorem normalNat_le_two_pow (s : ℕ) :
    s ≤ 2 ^ s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
      calc
        s + 1 ≤ 2 ^ s + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ (s + 1) := by
          have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
          rw [pow_succ]
          omega

private theorem normalLog_linear (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have hpower : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast normalNat_le_two_pow (r + 2)
  calc
    Real.logb 2 ((r : ℝ) + 2) ≤
        Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hpower
    _ = (r : ℝ) + 2 := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring

private theorem normalLog_abs_slack
    (c : ℝ) (s r : ℕ) (hsr : s ≤ r) :
    c * Real.logb 2 ((s : ℝ) + 2) + c ≤
      |c| * Real.logb 2 ((r : ℝ) + 2) + |c| := by
  have hlog := normalLog_mono s r hsr
  have hnonneg := normalLog_nonneg s
  have hfirst :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hnonneg
  have hsecond :=
    mul_le_mul_of_nonneg_left hlog (abs_nonneg c)
  linarith only [hfirst, hsecond, le_abs_self c]

/-- Increasing the precision of the condition cannot increase the
maximum-over-conditions, minimum-over-outputs conditional information.
Lutz–Stull (2018), Lemma 9, and the precision convention of
Lutz–Stull (2020), Lemma 2.6. -/
theorem advisedConditionalPrecision_condition_antitone
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (B : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (t s r : ℕ) (hsr : s ≤ r) (σ : BitString) :
    advisedConditionalPrecisionComplexityNat
        m n hm hn B y z t r σ ≤
      advisedConditionalPrecisionComplexityNat
        m n hm hn B y z t s σ := by
  unfold advisedConditionalPrecisionComplexityNat
  apply ENat.toNat_le_toNat ?_
    (advisedConditionalPrecisionComplexity_finite
      m n hm hn B y z t s σ)
  have hrad : dyadicRadius r ≤ dyadicRadius s :=
    dyadicRadius_antitone hsr
  unfold advisedConditionalPrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact le_iSup_of_le j
    (le_iSup_of_le (lt_of_lt_of_le hj hrad) le_rfl)

private def normalPairSwap (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem normalPairSwap_computable :
    Computable normalPairSwap := by
  have h := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  exact h.of_eq (fun _ => rfl)

private theorem normalPairSwap_pair (s t : BitString) :
    normalPairSwap (pairCode s t) = pairCode t s := by
  simp [normalPairSwap, decodeFirst_pairCode, decodeSecond_pairCode]

private def normalCoarsenAndPair (n : ℕ) (w : BitString × ℕ) :
    BitString :=
  pairCode (rationalCoarseGridCode n w.1 w.2) w.1

private theorem normalCoarsenAndPair_computable (n : ℕ) :
    Computable (normalCoarsenAndPair n) := by
  have hcoarse : Computable
      (fun w : BitString × ℕ =>
        rationalCoarseGridCode n w.1 w.2) :=
    rationalCoarseGridCode_computable n
  have hfirst : Computable (@Prod.fst BitString ℕ) :=
    Computable.fst
  have h := pairCode_computable.comp (hcoarse.pair hfirst)
  exact h.of_eq (fun _ => rfl)

private theorem normalCoarsenAndPair_grid
    (n : ℕ) (w : EuclideanSpace ℝ (Fin n))
    {s r : ℕ} (hsr : s ≤ r) :
    normalCoarsenAndPair n
        (rationalEuclideanVectorCode n (realDyadicGrid w r), s) =
      pairCode
        (rationalEuclideanVectorCode n (realDyadicGrid w s))
        (rationalEuclideanVectorCode n (realDyadicGrid w r)) := by
  change
    pairCode
        (rationalCoarseGridCode n
          (rationalEuclideanVectorCode n (realDyadicGrid w r)) s)
        (rationalEuclideanVectorCode n (realDyadicGrid w r)) =
      pairCode
        (rationalEuclideanVectorCode n (realDyadicGrid w s))
        (rationalEuclideanVectorCode n (realDyadicGrid w r))
  rw [rationalCoarseGridCode_vector,
    rationalDyadicGrid_realDyadicGrid w hsr]

private theorem normalGridCode_linear_shell
    (B : Set ℕ) (R : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (w : PlanePoint),
        (∀ j : Fin 2, |w j| ≤ (R : ℝ)) →
        ∀ (σ : BitString) (s : ℕ),
          (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2 (realDyadicGrid w s))
            σ : ℝ) + 1 ≤
          M * ((s : ℝ) + 2) := by
  obtain ⟨M₀, hM₀, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell B 2 R
  obtain ⟨cIgnore, hIgnore⟩ :=
    advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) B
  let M : ℝ :=
    M₀ + (cIgnore : ℝ) + 2 * |cGrid| + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, ?_⟩
  intro w hw σ s
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid w s)
  let X : ℝ := (s : ℝ) + 2
  let L : ℝ := Real.logb 2 X
  have hX : 1 ≤ X := by
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    dsimp [X]
    linarith only [hs]
  have hL : 0 ≤ L := by
    dsimp [L, X]
    exact normalLog_nonneg s
  have hLle : L ≤ X := by
    dsimp [L, X]
    exact normalLog_linear s
  have hPrecision :
      (precisionComplexityNat (euclideanPresentation 2) B w
        (dyadicRadius s) : ℝ) ≤ M₀ * X := by
    have hh := hShell w hw s
    dsimp [X]
    linarith only [hh]
  have hIgnoreReal :
      (advisedPrecisionComplexityNat 2 B w s σ : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B w
          (dyadicRadius s) : ℝ) + (cIgnore : ℝ) := by
    exact_mod_cast hIgnore σ w s
  have hGridReal :
      (oraclePrefixComplexityNat B V σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 B w s σ : ℝ) +
          cGrid * L + cGrid := by
    simpa only [V, L, X] using (hGrid σ w s).2
  have hGridSlack :
      cGrid * L + cGrid ≤ 2 * |cGrid| * X := by
    calc
      cGrid * L + cGrid ≤ |cGrid| * L + |cGrid| :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_abs_self cGrid) hL)
          (le_abs_self cGrid)
      _ ≤ |cGrid| * X + |cGrid| * X := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hLle
            (abs_nonneg cGrid)
        · simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hX (abs_nonneg cGrid))
      _ = 2 * |cGrid| * X := by ring
  have hCnonneg : (0 : ℝ) ≤ (cIgnore : ℝ) :=
    Nat.cast_nonneg cIgnore
  have hConstantScale :
      (cIgnore : ℝ) + 1 ≤ (cIgnore : ℝ) * X + X := by
    have hmul :=
      mul_nonneg hCnonneg (sub_nonneg.mpr hX)
    nlinarith only [hmul, hX]
  have hCode :
      (oraclePrefixComplexityNat B V σ : ℝ) + 1 ≤
        M₀ * X + (cIgnore : ℝ) +
          2 * |cGrid| * X + 1 := by
    linarith only [hGridReal, hIgnoreReal, hPrecision, hGridSlack]
  change (oraclePrefixComplexityNat B V σ : ℝ) + 1 ≤ M * X
  dsimp [M]
  nlinarith only [hCode, hConstantScale]

/-- On a bounded coordinate shell the lower two-scale symmetry
inequality has a single constant independent of the point, the
advice condition, and both precision indices.
Lutz–Stull (2020), Lemma 2.6(ii). -/
theorem advisedCoarse_add_conditional_le_precisionComplexity_shell
    (B : Set ℕ) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : PlanePoint),
        (∀ j : Fin 2, |w j| ≤ (R : ℝ)) →
        ∀ (σ : BitString) (r k : ℕ), k ≤ r →
          (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w w r k σ : ℝ) ≤
          (advisedPrecisionComplexityNat 2 B w r σ : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cG, hG⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) B
  obtain ⟨cC, hC⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 2 (by decide) (by decide) B
  obtain ⟨cChain, hChain⟩ :=
    oracle_string_chain_in_context B
  obtain ⟨cSwap, hSwap⟩ :=
    oracle_condition_map_le B normalPairSwap
      normalPairSwap_computable
  obtain ⟨cPair, hPair⟩ :=
    oracle_precision_parameter_conditional_cost B
      (normalCoarsenAndPair 2)
      (normalCoarsenAndPair_computable 2)
  obtain ⟨M, hM, hLinear⟩ :=
    normalGridCode_linear_shell B R
  let coeff : ℝ := 2 * |cG| + |cC| + 4
  let C : ℝ :=
    coeff + (cSwap : ℝ) + |cChain| + |cPair| +
      2 * |Real.logb 2 M| + 1
  have hCpos : 0 ≤ C := by
    dsimp [C, coeff]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro w hw σ r k hkr
  let U := rationalEuclideanVectorCode 2 (realDyadicGrid w r)
  let V := rationalEuclideanVectorCode 2 (realDyadicGrid w k)
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := normalLog_nonneg r
  have hGCoarse :
      (advisedPrecisionComplexityNat 2 B w k σ : ℝ) ≤
        (oraclePrefixComplexityNat B V σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ w k).1
    have hslack := normalLog_abs_slack cG k r hkr
    dsimp only [V, L] at *
    linarith only [hh, hslack]
  have hCAdv :
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) B w w r k σ : ℝ) ≤
        (oraclePrefixComplexityNat B U
          (pairCode V σ) : ℝ) +
          |cC| * L + |cC| := by
    have hh := (hC σ w w r k).1
    have hslack := normalLog_abs_slack cC r r le_rfl
    simp only [max_eq_left hkr] at hh
    dsimp only [U, V, L] at *
    linarith only [hh, hslack]
  have hGFine :
      (oraclePrefixComplexityNat B U σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 B w r σ : ℝ) +
          |cG| * L + |cG| := by
    have hh := (hG σ w r).2
    have hslack := normalLog_abs_slack cG r r le_rfl
    dsimp only [U, L] at *
    linarith only [hh, hslack]
  have hSwapNat :
      oraclePrefixComplexityNat B U (pairCode V σ) ≤
        oraclePrefixComplexityNat B U (pairCode σ V) + cSwap := by
    simpa only [normalPairSwap_pair] using
      hSwap U (pairCode V σ)
  have hSwapReal :
      (oraclePrefixComplexityNat B U (pairCode V σ) : ℝ) ≤
        (oraclePrefixComplexityNat B U (pairCode σ V) : ℝ) +
          (cSwap : ℝ) := by
    exact_mod_cast hSwapNat
  have hChainReal := (hChain σ V U).2
  have hPairReal :
      (oraclePrefixComplexityNat B (pairCode V U) σ : ℝ) ≤
        (oraclePrefixComplexityNat B U σ : ℝ) +
          2 * Real.logb 2 ((k : ℝ) + 1) + cPair := by
    have hh := hPair U σ k
    simpa only [normalCoarsenAndPair_grid 2 w hkr, U, V]
      using hh
  have hPairLog :
      2 * Real.logb 2 ((k : ℝ) + 1) ≤ 2 * L := by
    have hh := normalLog_succ_le k r hkr
    dsimp only [L]
    linarith only [hh]
  have hLin :
      (oraclePrefixComplexityNat B V σ : ℝ) + 1 ≤
        M * ((r : ℝ) + 2) := by
    have hsmall := hLinear w hw σ k
    have hcast : (k : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hkr
    have hle : (k : ℝ) + 2 ≤ (r : ℝ) + 2 := by
      linarith only [hcast]
    exact hsmall.trans
      (mul_le_mul_of_nonneg_left hle hM.le)
  have hKLog :
      2 * Real.logb 2
          ((oraclePrefixComplexityNat B V σ : ℝ) + 1) ≤
        2 * L + 2 * Real.logb 2 M := by
    have hmono :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity) hLin
    calc
      2 * Real.logb 2
          ((oraclePrefixComplexityNat B V σ : ℝ) + 1) ≤
          2 * Real.logb 2 (M * ((r : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 2 * L + 2 * Real.logb 2 M := by
        rw [Real.logb_mul (ne_of_gt hM)
          (show (r : ℝ) + 2 ≠ 0 by positivity)]
        ring
  have hRaw :
      (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) B w w r k σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 B w r σ : ℝ) +
          coeff * L +
          (2 * |cG| + |cC| + (cSwap : ℝ) +
            cChain + cPair + 2 * Real.logb 2 M) := by
    dsimp only [coeff]
    linarith only [hGCoarse, hCAdv, hGFine,
      hSwapReal, hChainReal, hPairReal, hPairLog, hKLog]
  have hCoeff : coeff ≤ C := by
    dsimp [C]
    have hswap : (0 : ℝ) ≤ (cSwap : ℝ) :=
      Nat.cast_nonneg cSwap
    linarith only [hswap, abs_nonneg cChain,
      abs_nonneg cPair, abs_nonneg (Real.logb 2 M)]
  have hConst :
      2 * |cG| + |cC| + (cSwap : ℝ) + cChain +
        cPair + 2 * Real.logb 2 M ≤ C := by
    dsimp [C, coeff]
    linarith only [le_abs_self cChain, le_abs_self cPair,
      le_abs_self (Real.logb 2 M)]
  have hScaled :=
    mul_le_mul_of_nonneg_right hCoeff hL
  change
    (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) B w w r k σ : ℝ) ≤
      (advisedPrecisionComplexityNat 2 B w r σ : ℝ) +
        C * L + C
  dsimp only [L] at hRaw hScaled
  linarith only [hRaw, hScaled, hConst]

/-- At the annular separation scale, dyadically accurate rational
centres recover one of the two oriented unit normals with a
uniform rational reconstruction estimate.
Lutz–Stull (2018), Lemma 9. -/
theorem planarNormalFromCenters_annular
    (z w e : PlanePoint) (he : ‖e‖ = 1)
    (q₁ q₂ : Fin 2 → ℚ)
    (r k : ℕ) (hk : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hprojection :
      projectionScalar e w = projectionScalar e z)
    (hlow : dyadicRadius k ≤ dist z w)
    (hhigh : dist z w < dyadicRadius (k - 1))
    (hq₁ : dist (rationalEuclideanPoint q₁) w ≤ dyadicRadius r)
    (hq₂ : dist (rationalEuclideanPoint q₂) z ≤ dyadicRadius r) :
    ∃ sign : Bool,
      ‖rationalEuclideanPoint
          (rationalNormalFromCenters q₁ q₂ r sign) - e‖ ≤
        32 * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ r := by
  have hpred : k - 1 + 1 = k := by omega
  have hq₁' :
      ‖rationalEuclideanPoint q₁ - w‖ ≤
        ((2 : ℝ) ^ r)⁻¹ := by
    simpa only [dist_eq_norm, dyadicRadius, inv_pow] using hq₁
  have hq₂' :
      ‖rationalEuclideanPoint q₂ - z‖ ≤
        ((2 : ℝ) ^ r)⁻¹ := by
    simpa only [dist_eq_norm, dyadicRadius, inv_pow] using hq₂
  have hlow' :
      ((2 : ℝ) ^ ((k - 1) + 1))⁻¹ ≤ ‖z - w‖ := by
    simpa only [hpred, dist_eq_norm, dyadicRadius, inv_pow] using hlow
  have hhigh' :
      ‖z - w‖ < ((2 : ℝ) ^ (k - 1))⁻¹ := by
    simpa only [dist_eq_norm, dyadicRadius, inv_pow] using hhigh
  have hdepth : k - 1 + 3 ≤ r := by omega
  exact rationalNormalFromCenters_stability
    z w e q₁ q₂ he hprojection.symm
    (k - 1) r hq₁' hq₂' hlow' hhigh' hdepth

/-- The quantitative planar normal-information inequality with a
single coefficient fixed before advice, precision, and competing
points. Lutz–Stull (2018), Lemma 9, planar form. -/
def PlanarNormalInformationRow
    (B : Set ℕ) (z e : PlanePoint) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (σ : BitString) (r k : ℕ),
      1 ≤ k → k + 3 ≤ r →
      ∀ w : PlanePoint,
        projectionScalar e w = projectionScalar e z →
        dyadicRadius k ≤ dist z w →
        dist z w < dyadicRadius (k - 1) →
        (advisedPrecisionComplexityNat 2 B z k σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            2 2 (by decide) (by decide)
            B e z (r - k) r σ : ℝ) -
          C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (advisedPrecisionComplexityNat 2 B w r σ : ℝ)

/-- The four comparisons in Lutz–Stull (2018), Lemma 9, combine
algebraically to yield the uniform normal-information inequality.
The first comparison uses a fine centre of z and the second uses
coarse condition transfer; the last two compare the self-information
and coarse information of the competing point. -/
theorem planar_normal_row_of_conditional_bounds
    (B : Set ℕ) (z e : PlanePoint)
    (D : ℝ) (hD : 0 ≤ D)
    (hBounds :
      ∀ (σ : BitString) (r k : ℕ),
        1 ≤ k → k + 3 ≤ r →
        ∀ w : PlanePoint,
          projectionScalar e w = projectionScalar e z →
          dyadicRadius k ≤ dist z w →
          dist z w < dyadicRadius (k - 1) →
          ((advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B e z (r - k) r σ : ℝ) ≤
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w z r r σ : ℝ) +
              D * Real.logb 2 ((r : ℝ) + 2) + D) ∧
          ((advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w z r r σ : ℝ) ≤
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w w r k σ : ℝ) +
              D * Real.logb 2 ((r : ℝ) + 2) + D) ∧
          ((advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B w w r k σ : ℝ) ≤
            (advisedPrecisionComplexityNat 2 B w r σ : ℝ) +
              D * Real.logb 2 ((r : ℝ) + 2) + D) ∧
          ((advisedPrecisionComplexityNat 2 B z k σ : ℝ) ≤
            (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
              D * Real.logb 2 ((r : ℝ) + 2) + D)) :
    PlanarNormalInformationRow B z e := by
  refine ⟨4 * D, by positivity, ?_⟩
  intro σ r k hk hkr w hprojection hlow hhigh
  obtain ⟨hDecode, hTransfer, hSymmetry, hNear⟩ :=
    hBounds σ r k hk hkr w hprojection hlow hhigh
  change
    (advisedPrecisionComplexityNat 2 B z k σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) B e z (r - k) r σ : ℝ) -
      (4 * D) * Real.logb 2 ((r : ℝ) + 2) - 4 * D ≤
    (advisedPrecisionComplexityNat 2 B w r σ : ℝ)
  linarith only [hDecode, hTransfer, hSymmetry, hNear]

/-- Any finite-advice normal-information row holds with the identical
constant when the advice is the prescribed pointwise cap word.
Lutz–Stull (2018), Lemma 9; Lutz–Stull (2020), Lemma 3.3. -/
theorem planar_normal_row_cap_of_row
    (B : Set ℕ) (z e : PlanePoint)
    (hrow : PlanarNormalInformationRow B z e) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ) (r k : ℕ),
        1 ≤ k → k + 3 ≤ r →
        ∀ w : PlanePoint,
          projectionScalar e w = projectionScalar e z →
          dyadicRadius k ≤ dist z w →
          dist z w < dyadicRadius (k - 1) →
          (advisedPrecisionComplexityNat 2 B z k
            (advisedCapAdvice 2 (by decide) B z η r) : ℝ) +
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide) B e z (r - k) r
              (advisedCapAdvice 2 (by decide) B z η r) : ℝ) -
            C * Real.logb 2 ((r : ℝ) + 2) - C ≤
          (advisedPrecisionComplexityNat 2 B w r
            (advisedCapAdvice 2 (by decide) B z η r) : ℝ) := by
  obtain ⟨C, hC, hrow⟩ := hrow
  refine ⟨C, hC, ?_⟩
  intro η r k hk hkr w hprojection hlow hhigh
  exact hrow (advisedCapAdvice 2 (by decide) B z η r)
    r k hk hkr w hprojection hlow hhigh

end

end Kolmogorov.PointToSet
