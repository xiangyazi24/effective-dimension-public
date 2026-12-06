/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceConditionalChain
import EffectiveDimension.Distance.PinnedTheorem28ConditionCoding
import EffectiveDimension.Distance.PinnedTheorem28DistanceGrid
import EffectiveDimension.Distance.PinnedRadialOracle
import EffectiveDimension.Euclidean.OneDimensionalPresentation

/-!
# Paid reconstruction and mixed distance information

Fiedler–Stull, arXiv:2309.11701v1, Lemmas 31 and 42.
The finite advice is charged under the same oracle as the
three-precision recovery. A finite menu converts each coarse
spatial centre into a legal coarse distance centre.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12

noncomputable section

-- Use the existing rational distance grid and its 17-offset menu.
-- The only oracle-dependent operation is reading the pin name.
private theorem coarseDistance_condition_transfer
    (J : Set ℕ) (x y : PlanePoint)
    (hpin : charOracle (pointOracle x) ≤ᵀ charOracle J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b a : ℕ, a ≤ b →
      (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
        J (euclideanOne (dist x y)) y b a : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        J (euclideanOne (dist x y)) (euclideanOne (dist x y)) b a : ℝ) +
        (C * Real.logb 2 ((b : ℝ) + 2) + C) := by
  let f : Fin 17 → BitString × ℕ → BitString := fun e w =>
    stullVectorCode 1 (fun _ : Fin 1 =>
      pinned28DistanceGridMenu e
        (stullDecodeName (euclideanPointIndex x) (w.2 + 2))
        (stullVectorDecode 2 w.1) (w.2 + 2))
  have hname : ComputableIn {charOracle J}
      (stullDecodeName (euclideanPointIndex x)) := by
    have h := stullDecodeName_computableIn (euclideanPointIndex x)
    rw [stullNameOracle_pointOracle] at h
    apply RecursiveIn.subst h
    intro g hg
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact hpin
  have hf (e : Fin 17) : ComputableIn {charOracle J} (f e) := by
    let X := BitString × ℕ
    have ht : Computable (fun w : X => w.2 + 2) :=
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)).to_comp
    have hq := hname.comp ht.computableIn
    have hp : Computable (fun w : X => stullVectorDecode 2 w.1) :=
      (stullVectorDecode_computable 2).comp Computable.fst
    have h := (pinned28DistanceGridMenu_comp e).computableIn.comp
      ((hq.pair hp.computableIn).pair ht.computableIn)
    have hconst : Computable (fun q : ℚ => fun _ : Fin 1 => q) :=
      computable_rational_coordinates _ (fun _ => Computable.id)
    exact (stullVectorCode_computable 1).computableIn.comp
      (hconst.computableIn.comp h)
  have hcover (t j : ℕ)
      (hj : dist ((euclideanPresentation 2).ι j) y < dyadicRadius t) :
      ∃ (e : Fin 17) (k : ℕ),
        dist ((euclideanPresentation 1).ι k) (euclideanOne (dist x y)) <
          dyadicRadius t ∧
        f e (natBits (euclideanCanonicalIndex 2 j), t) =
          natBits (euclideanCanonicalIndex 1 k) := by
    let q := stullDecodeName (euclideanPointIndex x) (t + 2)
    let p := stullRationalCenter 2 j
    let H : ℝ := ((2 : ℝ) ^ (t + 2))⁻¹
    have hH : 0 < H := by dsimp [H]; positivity
    have hRadius : dyadicRadius t = 4 * H := by
      dsimp only [H]
      unfold dyadicRadius
      rw [pow_add, pow_two]
      change ((2 : ℝ)⁻¹)^t = 4 * ((2 : ℝ)^t * (2*2))⁻¹
      rw [inv_pow]
      field_simp [pow_ne_zero t (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have hx : dist (rationalPoint q) x < H := by
      have h := stullDecodeName_pointOracle_spec x (t + 2)
      simpa only [q, H, stullDyadic, Rat.cast_inv, Rat.cast_pow,
        Rat.cast_ofNat] using h
    have hy : dist (rationalPoint p) y < 4 * H := by
      rw [stullRationalCenter_ι, hRadius] at hj
      exact hj
    have hD : |dist (rationalPoint q) (rationalPoint p) - dist x y| <
        5 * H := by
      have h₁ := abs_dist_sub_le (rationalPoint q) x (rationalPoint p)
      have h₂ := abs_dist_sub_le (rationalPoint p) y x
      rw [dist_comm (rationalPoint p) x, dist_comm y x] at h₂
      calc
        _ = |(dist (rationalPoint q) (rationalPoint p) -
              dist x (rationalPoint p)) +
              (dist x (rationalPoint p) - dist x y)| := by
            congr 1
            ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ dist (rationalPoint q) x + dist (rationalPoint p) y :=
          add_le_add h₁ h₂
        _ < _ := by linarith only [hx, hy]
    obtain ⟨e, he⟩ :=
      pinned28DistanceGridMenu_cover q p (t + 2) (dist x y) hD
    let s := pinned28DistanceGridMenu e q p (t + 2)
    let v : Fin 1 → ℚ := fun _ => s
    let k := decodeBits (stullVectorCode 1 v)
    refine ⟨e, k, ?_, ?_⟩
    · rw [show (euclideanPresentation 1).ι k =
          euclideanOne (s : ℝ) from stullRationalCenter_explicit_ι 1 v,
        euclideanOne_dist, Real.dist_eq, hRadius]
      exact he.trans (by change H < 4 * H; linarith only [hH])
    · rw [stullRationalCenter_explicit_code]
      simp only [f, stullRationalCenter_code, stullVectorDecode_code,
        v, s, p, q]
  exact pinnedRelConditionCenters J 1 2 1 (by decide) (by decide)
    (by decide) (euclideanOne (dist x y)) y (euclideanOne (dist x y))
    f hf hcover

private theorem threePrecision_pay_advice (J : Set ℕ) :
    ∃ c : ℕ, ∀ (y : PlanePoint) (d : ℝ) (b r a M : ℕ)
      (σ : BitString),
      stullThreePrecisionComplexity J y d b r a σ ≤ (M : ENat) →
      stullThreePrecisionComplexity J y d b r a [] ≤
        ((M + oracleComplexity J σ + c : ℕ) : ENat) := by
  obtain ⟨cPay, hPay⟩ := oraclePrefixComplexityNat_remove_finAdvice J
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le J decodeFirst decodeFirst_computable
  refine ⟨cPay + cIgnore, ?_⟩
  intro y d b r a M σ hM
  unfold stullThreePrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => iSup_le fun k =>
    iSup_le fun hk => ?_
  obtain ⟨i, hi, hcost⟩ :=
    stullThreePrecisionComplexity_output_at_approximations
      J y d b r a M σ hM j k hj hk
  let u := natBits (euclideanCanonicalIndex 2 i)
  let q := pairCode (natBits (euclideanCanonicalIndex 1 k))
    (natBits (euclideanCanonicalIndex 2 j))
  have hcost' : oraclePrefixComplexityNat J u (pairCode q σ) ≤ M :=
    hcost
  have hPaid := hPay u q σ
  have hNil : oraclePrefixComplexityNat J u (pairCode q []) ≤
      oraclePrefixComplexityNat J u q + cIgnore := by
    simpa only [decodeFirst_pairCode] using hIgnore u (pairCode q [])
  have hBound : oraclePrefixComplexityNat J u (pairCode q []) ≤
      M + oracleComplexity J σ + (cPay + cIgnore) := by
    omega
  refine iInf_le_of_le i (iInf_le_of_le hi ?_)
  exact ENat.natCast_le_natCast.mpr hBound

-- The ordinary chain has the spatial condition first, whereas the
-- three-precision condition has the scalar first and an empty advice slot.
private def distanceRecoveryContext (p : BitString) : BitString :=
  pairCode (pairCode (decodeSecond p) (decodeFirst p)) []

private theorem distanceRecoveryContext_computable :
    Computable distanceRecoveryContext := by
  have hPair := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  have hNil := Computable.const (α := BitString) ([] : BitString)
  exact (pairCode_computable.comp (hPair.pair hNil)).of_eq (fun _ => rfl)

private theorem threePrecision_compose_distance (J : Set ℕ) :
    ∃ c : ℕ, ∀ (y : PlanePoint) (d : ℝ) (a b L : ℕ),
      stullThreePrecisionComplexity J y d b b a [] ≤ (L : ENat) →
      conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        J y y b a ≤
      conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
        J (euclideanOne d) y b a + L + c := by
  obtain ⟨cChain, hChain⟩ := oraclePrefixComplexityNat_trans_condition J
  obtain ⟨cMap, hMap⟩ := oracle_condition_map_le J
    distanceRecoveryContext distanceRecoveryContext_computable
  refine ⟨cChain + cMap, ?_⟩
  intro y d a b L hL
  apply conditionalPrecisionComplexityNat_le_of_approximants
    2 2 (by decide) (by decide) J y y b a
  intro j hj
  obtain ⟨k, hk, hkCost⟩ :=
    conditionalPrecisionComplexityNat_output_at_approximation
      1 2 (by decide) (by decide) J (euclideanOne d) y b a j hj
  have hk' : dist ((euclideanPresentation 1).ι k) (stullScalarPoint d) <
      dyadicRadius b := hk
  obtain ⟨i, hi, hiCost⟩ :=
    stullThreePrecisionComplexity_output_at_approximations
      J y d b b a L [] hL j k hj hk'
  refine ⟨i, hi, ?_⟩
  let u := natBits (euclideanCanonicalIndex 2 i)
  let v := natBits (euclideanCanonicalIndex 1 k)
  let q := natBits (euclideanCanonicalIndex 2 j)
  change oraclePrefixComplexityNat J u q ≤ _
  change oraclePrefixComplexityNat J v q ≤ _ at hkCost
  change oraclePrefixComplexityNat J u (pairCode (pairCode v q) []) ≤ L
    at hiCost
  have hReorder : oraclePrefixComplexityNat J u (pairCode q v) ≤
      oraclePrefixComplexityNat J u (pairCode (pairCode v q) []) + cMap := by
    simpa only [distanceRecoveryContext, decodeFirst_pairCode,
      decodeSecond_pairCode] using hMap u (pairCode q v)
  have hStep := hChain v u q
  omega

/-- Fiedler–Stull (arXiv:2309.11701v1), Lemmas 31 and 42:
paying for the given recovery advice once produces an unadvised
three-precision recovery bound and transfers actual mixed scalar
distance information to mixed planar information. The single error
constant is independent of both endpoint precisions, the recovery
budget and the advice. Every rational condition centre is covered. -/
theorem fs2309_paid_recovery_transfer (J : Set ℕ) (x y : PlanePoint)
    (hpin : charOracle (pointOracle x) ≤ᵀ charOracle J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b M : ℕ) (σ : BitString), a ≤ b →
      stullThreePrecisionComplexity J y (dist x y) b b a σ ≤ (M : ENat) →
      let E := (M : ℝ) + (oracleComplexity J σ : ℝ) +
        C*Real.logb 2 ((b : ℝ)+2) + C
      (∃ L : ℕ, stullThreePrecisionComplexity J y (dist x y) b b a [] ≤
          (L : ENat) ∧ (L : ℝ) ≤ E) ∧
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
         J y y b a : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          J (euclideanOne (dist x y)) (euclideanOne (dist x y)) b a : ℝ) + E := by
  obtain ⟨P, hP⟩ := threePrecision_pay_advice J
  obtain ⟨Q, hQ⟩ := threePrecision_compose_distance J
  obtain ⟨D, hD, hDistance⟩ := coarseDistance_condition_transfer J x y hpin
  let C : ℝ := D + (P : ℝ) + (Q : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a b M σ hab hM E
  let L : ℕ := M + oracleComplexity J σ + P
  have hL : stullThreePrecisionComplexity J y (dist x y) b b a [] ≤
      (L : ENat) := hP y (dist x y) b b a M σ hM
  have hLog : 0 ≤ Real.logb 2 ((b : ℝ)+2) :=
    Real.logb_nonneg (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) b])
  have hSlack := mul_nonneg (show 0 ≤ (P : ℝ) + (Q : ℝ) by positivity) hLog
  have hLreal : (L : ℝ) = (M : ℝ) + (oracleComplexity J σ : ℝ) +
      (P : ℝ) := by
    dsimp only [L]
    push_cast
    rfl
  have hE : (L : ℝ) + (Q : ℝ) + D * Real.logb 2 ((b : ℝ)+2) + D ≤ E := by
    dsimp only [E, C]
    rw [hLreal, add_mul, add_mul]
    linarith only [hSlack]
  constructor
  · refine ⟨L, hL, ?_⟩
    linarith only [hE, Nat.cast_nonneg (α := ℝ) Q, hD, mul_nonneg hD hLog]
  · have hChain :
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          J y y b a : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
          J (euclideanOne (dist x y)) y b a : ℝ) + (L : ℝ) + (Q : ℝ) := by
      exact_mod_cast hQ y (dist x y) a b L hL
    have hTransfer := hDistance b a hab
    linarith only [hChain, hTransfer, hE]

end

end Kolmogorov.PointToSet
