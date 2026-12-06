/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Finite-precision mutual information for Euclidean points

The discrete information between canonical rational approximants p and q is the signed
difference K(q) minus K(q given p). This file establishes the finite interface for the
signed information and its attainment.
-/

namespace Kolmogorov.PointToSet

/-- Signed information between canonical rational approximants. -/
noncomputable def euclideanRationalMutualInformation
    (m n : ℕ) (A : Set ℕ) (i j : ℕ) : ℤ :=
  (oracleComplexity A (natBits (euclideanCanonicalIndex n j)) : ℤ) -
    (oracleConditionalIndexComplexity A
      (euclideanCanonicalIndex n j) (euclideanCanonicalIndex m i) : ℤ)

/-- For a fixed oracle, the signed information between canonical rational approximants is
bounded below by a constant that is uniform in the dimensions and in the indices. -/
theorem euclideanRationalMutualInformation_boundedBelow (A : Set ℕ) :
    ∃ c : ℕ, ∀ m n i j : ℕ,
      -(c : ℤ) ≤ euclideanRationalMutualInformation m n A i j := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  refine ⟨c, ?_⟩
  intro m n i j
  have h :
      oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex n j) (euclideanCanonicalIndex m i) ≤
        oracleComplexity A (natBits (euclideanCanonicalIndex n j)) + c := by
    exact hc (natBits (euclideanCanonicalIndex n j))
      (natBits (euclideanCanonicalIndex m i))
  unfold euclideanRationalMutualInformation
  omega

private theorem exists_minimum_int_value (P : ℤ → Prop)
    (hne : ∃ z, P z) (hlo : ∃ b, ∀ z, P z → b ≤ z) :
    ∃ z, P z ∧ ∀ v, P v → z ≤ v := by
  classical
  obtain ⟨b, hb⟩ := hlo
  let Q : ℕ → Prop := fun k => P (b + (k : ℤ))
  have represent (z : ℤ) (hz : P z) : b + (Int.toNat (z - b) : ℤ) = z := by
    have hnon : 0 ≤ z - b := sub_nonneg.mpr (hb z hz)
    rw [Int.toNat_of_nonneg hnon]
    omega
  have witness (z : ℤ) (hz : P z) : Q (Int.toNat (z - b)) := by
    change P (b + (Int.toNat (z - b) : ℤ))
    rw [represent z hz]
    exact hz
  have hQ : ∃ k, Q k := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨_, witness z hz⟩
  refine ⟨b + (Nat.find hQ : ℤ), Nat.find_spec hQ, ?_⟩
  intro z hz
  have hle : Nat.find hQ ≤ Int.toNat (z - b) :=
    Nat.find_min' hQ (witness z hz)
  calc
    b + (Nat.find hQ : ℤ) ≤ b + (Int.toNat (z - b) : ℤ) := by omega
    _ = z := represent z hz

/-- Whether an integer is realized by a pair of admissible approximants. -/
def euclideanMutualValue (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (r : ℕ) (z : ℤ) : Prop :=
  ∃ i j : ℕ,
    dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
    dist ((euclideanPresentation n).ι j) y < dyadicRadius r ∧
    euclideanRationalMutualInformation m n A i j = z

/-- For every pair of points and every precision `r`, the set of integers realized as signed
information between approximants within dyadic radius `r` has a least element. -/
theorem exists_euclideanMutualMinimum (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (r : ℕ) :
    ∃ z, euclideanMutualValue m n A x y r z ∧
      ∀ v, euclideanMutualValue m n A x y r v → z ≤ v := by
  apply exists_minimum_int_value
  · let i := euclideanPointIndex x r
    let j := euclideanPointIndex y r
    exact ⟨_, i, j, euclideanPointIndex_spec x r, euclideanPointIndex_spec y r, rfl⟩
  · obtain ⟨c, hc⟩ := euclideanRationalMutualInformation_boundedBelow A
    refine ⟨-(c : ℤ), ?_⟩
    rintro _ ⟨i, j, _, _, rfl⟩
    exact hc m n i j

/-- The minimum signed information at a common dyadic precision. -/
noncomputable def euclideanMutualInformation (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (r : ℕ) : ℤ :=
  Classical.choose (exists_euclideanMutualMinimum m n A x y r)

/-- The minimum signed information at precision `r` is realized by some pair of approximants
within dyadic radius `r` of the two points. -/
theorem euclideanMutualInformation_attained (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (r : ℕ) :
    euclideanMutualValue m n A x y r (euclideanMutualInformation m n A x y r) :=
  (Classical.choose_spec (exists_euclideanMutualMinimum m n A x y r)).1

/-- The minimum signed information at precision `r` is at most the signed information of any
pair of approximants within dyadic radius `r` of the two points. -/
theorem euclideanMutualInformation_le_of_mem (m n : ℕ) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (r i j : ℕ)
    (hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius r)
    (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius r) :
    euclideanMutualInformation m n A x y r ≤
      euclideanRationalMutualInformation m n A i j :=
  (Classical.choose_spec (exists_euclideanMutualMinimum m n A x y r)).2
    _ ⟨i, j, hi, hj, rfl⟩

end Kolmogorov.PointToSet
