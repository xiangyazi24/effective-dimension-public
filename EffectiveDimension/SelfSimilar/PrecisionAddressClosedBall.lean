/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.PrecisionAddressLemma
import EffectiveDimension.SelfSimilar.PrecisionAddressReverse
import EffectiveDimension.SelfSimilar.PrecisionAddressForward
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Closed-ball precision addresses

The reverse finite-neighborhood enumeration also covers rational centers
at the boundary of the printed closed precision ball.  The Euclidean
triangle inequality uses the non-strict witness bound, while the extra
unit in the numerator radius absorbs the two contributions.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Lemma 4.4.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric
open scoped Computability ENNReal Topology BigOperators

noncomputable section

/-- The minimum closed-ball joint precision cost is attained.
Lutz--Mayordomo, Observation 4.3. -/
theorem closedJointPrecisionComplexityNat_attained
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    ∃ i : ℕ,
      dist ((euclideanPresentation n).ι i) x ≤ dyadicRadius r ∧
      closedJointPrecisionComplexityNat n x r =
        oraclePairComplexity (∅ : Set ℕ) r i := by
  let P := euclideanPresentation n
  obtain ⟨i₀, hi₀⟩ := (Metric.denseRange_iff.mp P.dense)
    x (dyadicRadius r) (dyadicRadius_pos r)
  let S : Set ℕ :=
    {m | ∃ i,
      dist (P.ι i) x ≤ dyadicRadius r ∧
      oraclePairComplexity (∅ : Set ℕ) r i = m}
  have hS : ∃ m, m ∈ S := by
    refine ⟨oraclePairComplexity (∅ : Set ℕ) r i₀, ?_⟩
    exact ⟨i₀, by simpa only [dist_comm] using hi₀.le, rfl⟩
  classical
  let m : ℕ := Nat.find hS
  have hm : m ∈ S := by
    dsimp only [m]
    exact Nat.find_spec hS
  have hm' : ∃ i,
      dist (P.ι i) x ≤ dyadicRadius r ∧
      oraclePairComplexity (∅ : Set ℕ) r i = m := by
    simpa only [S, Set.mem_ofPred_eq] using hm
  obtain ⟨i, hi, hmin⟩ := hm'
  have hleast : ∀ j : ℕ,
      dist (P.ι j) x ≤ dyadicRadius r →
      m ≤ oraclePairComplexity (∅ : Set ℕ) r j := by
    intro j hj
    dsimp only [m]
    exact Nat.find_min' hS
      (show oraclePairComplexity (∅ : Set ℕ) r j ∈ S from
        ⟨j, hj, rfl⟩)
  refine ⟨i, hi, ?_⟩
  have hcost :
      closedJointPrecisionComplexity n x r = (m : ENat) := by
    apply le_antisymm
    · exact iInf₂_le_of_le i hi (by exact_mod_cast hmin.le)
    · apply le_iInf₂
      intro j hj
      exact_mod_cast hleast j hj
  unfold closedJointPrecisionComplexityNat
  rw [hcost, ENat.toNat_natCast]
  exact hmin.symm

private theorem euclideanAddressDyadic_squared_near_closed
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x ≤ dyadicRadius r) :
    precisionAddressSquaredDistance
        (precisionAddressRationalVectorAtIndex n i)
        (euclideanAddressDyadicVector E r) ≤
      precisionAddressNearbyRadius n r ^ 2 := by
  have hiq :
      dist
        (rationalEuclideanPoint
          (precisionAddressRationalVectorAtIndex n i)) x ≤
        dyadicRadius r := by
    simpa only [precisionAddressRationalVectorAtIndex_point n i] using hi
  have hp := euclideanAddressDyadicPoint_dist_le E r
  have htriangle :
      dist
        (rationalEuclideanPoint
          (precisionAddressRationalVectorAtIndex n i))
        (euclideanAddressDyadicPoint E r) ≤
      dist
        (rationalEuclideanPoint
          (precisionAddressRationalVectorAtIndex n i)) x +
        dist x (euclideanAddressDyadicPoint E r) := by
    exact dist_triangle _ _ _
  have hdist :
      dist
        (rationalEuclideanPoint
          (precisionAddressRationalVectorAtIndex n i))
        (euclideanAddressDyadicPoint E r) ≤
      (precisionAddressNumeratorRadius n : ℝ) *
        dyadicRadius r := by
    calc
      dist
          (rationalEuclideanPoint
            (precisionAddressRationalVectorAtIndex n i))
          (euclideanAddressDyadicPoint E r) ≤
        dist
            (rationalEuclideanPoint
              (precisionAddressRationalVectorAtIndex n i)) x +
          dist x (euclideanAddressDyadicPoint E r) := htriangle
      _ ≤ dyadicRadius r +
          Real.sqrt n * dyadicRadius r := by
        have hp' : dist x (euclideanAddressDyadicPoint E r) ≤
            Real.sqrt n * dyadicRadius r := by
          simpa only [dist_comm] using hp
        exact add_le_add hiq hp'
      _ ≤ (precisionAddressNumeratorRadius n : ℝ) *
          dyadicRadius r := by
        have hsqrt := precisionAddress_sqrt_le_shift n
        unfold precisionAddressNumeratorRadius
        push_cast
        nlinarith [dyadicRadius_pos r]
  have hN : 0 < precisionAddressNumeratorRadius n := by
    unfold precisionAddressNumeratorRadius
    positivity
  have hradius :
      0 < (precisionAddressNumeratorRadius n : ℝ) *
        dyadicRadius r := by
    exact mul_pos (by exact_mod_cast hN) (dyadicRadius_pos r)
  have hsquare :
      dist
          (rationalEuclideanPoint
            (precisionAddressRationalVectorAtIndex n i))
          (euclideanAddressDyadicPoint E r) ^ 2 ≤
        ((precisionAddressNumeratorRadius n : ℝ) *
          dyadicRadius r) ^ 2 := by
    have hnn : 0 ≤ dist
        (rationalEuclideanPoint
          (precisionAddressRationalVectorAtIndex n i))
        (euclideanAddressDyadicPoint E r) := dist_nonneg
    nlinarith [hnn]
  unfold euclideanAddressDyadicPoint at hsquare
  rw [← precisionAddressSquaredDistance_eq] at hsquare
  rw [← precisionAddressNearbyRadius_cast] at hsquare
  exact_mod_cast hsquare

private noncomputable def closedEuclideanAddressDyadicNumerator
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ)
    (j : Fin n) : ℤ :=
  ⌊x j⌋ * (2 : ℤ) ^ r +
    (Kolmogorov.bitsNum (binaryPrefix (E.digits j) r) : ℤ)

private theorem euclideanAddressDyadicVector_eq_closedNumerator
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) :
    euclideanAddressDyadicVector E r =
      precisionAddressDyadicVectorOfNumerators r
        (closedEuclideanAddressDyadicNumerator E r) := by
  funext j
  unfold euclideanAddressDyadicVector
    precisionAddressDyadicVectorOfNumerators
    closedEuclideanAddressDyadicNumerator Kolmogorov.bitsValue
  rw [binaryPrefix_length]
  push_cast
  field_simp

/-- The prefix dyadic point belongs to the canonical nearby list for every
closed-ball rational witness. Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanAddressDyadicVector_mem_nearbyList_closed
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x ≤ dyadicRadius r) :
    euclideanAddressDyadicVector E r ∈
      precisionAddressNearbyDyadicList n r
        (precisionAddressRationalVectorAtIndex n i) := by
  rw [euclideanAddressDyadicVector_eq_closedNumerator E r]
  exact precisionAddressNumerators_mem_nearbyList
    (precisionAddressRationalVectorAtIndex n i)
    (closedEuclideanAddressDyadicNumerator E r)
    (by
      simpa only [euclideanAddressDyadicVector_eq_closedNumerator E r] using
        euclideanAddressDyadic_squared_near_closed E r i hi)

private theorem exists_precisionAddressRankComplexityBound_closed
    (n : ℕ) :
    ∃ b : ℕ, ∀ e : ℕ,
      e < precisionAddressCandidateCount n →
      oracleComplexity (∅ : Set ℕ)
        (precisionAddressSelfDelimitedRank e) ≤ b := by
  have hcount : 0 < precisionAddressCandidateCount n := by
    unfold precisionAddressCandidateCount precisionAddressCoordinateCount
    positivity
  let S : Finset ℕ :=
    Finset.univ.image
      (fun e : Fin (precisionAddressCandidateCount n) =>
        oracleComplexity (∅ : Set ℕ)
          (precisionAddressSelfDelimitedRank e.val))
  have hS : S.Nonempty := by
    refine ⟨oracleComplexity (∅ : Set ℕ)
      (precisionAddressSelfDelimitedRank
        (⟨0, hcount⟩ : Fin (precisionAddressCandidateCount n)).val), ?_⟩
    exact Finset.mem_image.mpr
      ⟨⟨0, hcount⟩, Finset.mem_univ _, rfl⟩
  refine ⟨S.max' hS, ?_⟩
  intro e he
  exact Finset.le_max' S
    (oracleComplexity (∅ : Set ℕ)
      (precisionAddressSelfDelimitedRank e))
    (Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)

/-- The printed closed-ball lower bound for the address complexity.
Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanPrecisionAddressComplexity_le_closedJointPrecision
    (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n))
      (E : EuclideanBinaryAddress n x) (r : ℕ),
      euclideanPrecisionAddressComplexity hn E r ≤
        closedJointPrecisionComplexityNat n x r + c := by
  obtain ⟨machineCost, hmachine⟩ :=
    oracle_tuple_bounds_composition (∅ : Set ℕ) 2
      (precisionAddressRankMachine n hn)
      (precisionAddressRankMachine_partrecIn n hn)
  obtain ⟨rankCost, hrank⟩ :=
    exists_precisionAddressRankComplexityBound_closed n
  refine ⟨machineCost + rankCost, ?_⟩
  intro x E r
  obtain ⟨i, hi, hjoint⟩ :=
    closedJointPrecisionComplexityNat_attained n x r
  have hmember :=
    euclideanAddressDyadicVector_mem_nearbyList_closed E r i hi
  obtain ⟨e, he⟩ := (List.mem_iff_getElem?).mp hmember
  have heLength :
      e < (precisionAddressNearbyDyadicList n r
        (precisionAddressRationalVectorAtIndex n i)).length := by
    by_contra hnot
    have hnone := List.getElem?_eq_none
      (l := precisionAddressNearbyDyadicList n r
        (precisionAddressRationalVectorAtIndex n i))
      (Nat.le_of_not_gt hnot)
    rw [hnone] at he
    cases he
  have heCount : e < precisionAddressCandidateCount n :=
    heLength.trans_le
      (precisionAddressNearbyDyadicList_length_le n r
        (precisionAddressRationalVectorAtIndex n i))
  have hout := precisionAddressRankMachine_correct n hn r i e
    (euclideanAddressDyadicVector E r) he
  have hcost := hmachine
    [pairCode (natBits r) (natBits i),
      precisionAddressSelfDelimitedRank e]
    (precisionAddressDyadicAddressWord n hn r
      (euclideanAddressDyadicVector E r))
    (by simp) hout
  have hcost' :
      oracleComplexity (∅ : Set ℕ)
          (euclideanPrecisionAddressWord hn E r) ≤
        oraclePairComplexity (∅ : Set ℕ) r i +
          oracleComplexity (∅ : Set ℕ)
            (precisionAddressSelfDelimitedRank e) + machineCost := by
    rw [precisionAddressDyadicAddressWord_address hn E r] at hcost
    simpa only [oraclePairComplexity,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.add_assoc] using hcost
  have hrankBound := hrank e heCount
  unfold euclideanPrecisionAddressComplexity
  rw [hjoint]
  omega

/-- The printed closed-ball upper bound for the joint precision cost.
Lutz--Mayordomo, Lemma 4.4. -/
theorem closedJointPrecisionComplexityNat_le_euclideanPrecisionAddress
    (n : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n))
      (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ),
      closedJointPrecisionComplexityNat n x r ≤
        euclideanPrecisionAddressComplexity hn E r + c := by
  obtain ⟨c, hc⟩ :=
    jointPrecisionComplexityNat_le_euclideanPrecisionAddressComplexity n
  refine ⟨c, ?_⟩
  intro x hn E r
  exact (closedJointPrecisionComplexityNat_le_joint n x r).trans
    (hc x hn E r)

/-- Lutz--Mayordomo Lemma 4.4 with the printed closed-ball convention.
The additive constant depends only on the dimension. -/
theorem closedJointPrecisionComplexity_sub_address_le
    (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n))
      (E : EuclideanBinaryAddress n x) (r : ℕ),
      |(closedJointPrecisionComplexityNat n x r : ℤ) -
          (euclideanPrecisionAddressComplexity hn E r : ℤ)| ≤ c := by
  obtain ⟨c₁, h₁⟩ :=
    closedJointPrecisionComplexityNat_le_euclideanPrecisionAddress n
  obtain ⟨c₂, h₂⟩ :=
    euclideanPrecisionAddressComplexity_le_closedJointPrecision n hn
  refine ⟨max c₁ c₂, ?_⟩
  intro x E r
  have hupper := h₁ x hn E r
  have hlower := h₂ x E r
  rw [abs_le]
  have hc₁ : (c₁ : ℤ) ≤ (max c₁ c₂ : ℕ) := by
    exact_mod_cast le_max_left c₁ c₂
  have hc₂ : (c₂ : ℤ) ≤ (max c₁ c₂ : ℕ) := by
    exact_mod_cast le_max_right c₁ c₂
  constructor
  · have h : (euclideanPrecisionAddressComplexity hn E r : ℤ) ≤
        (closedJointPrecisionComplexityNat n x r : ℤ) + c₂ := by
      exact_mod_cast hlower
    linarith
  · have h : (closedJointPrecisionComplexityNat n x r : ℤ) ≤
        (euclideanPrecisionAddressComplexity hn E r : ℤ) + c₁ := by
      exact_mod_cast hupper
    linarith

end

end Kolmogorov.PointToSet
