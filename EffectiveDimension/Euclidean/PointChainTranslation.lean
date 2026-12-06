/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Euclidean.RationalTranslation
import Mathlib.Algebra.Order.Floor.Ring


/-!
# The point chain rule for arbitrary condition points

Lutz–Lutz (2018), Theorem 3, in the relativized finite-precision form: for every oracle
`A`, all Euclidean points `x` and `y`, there is a constant `c` such that at every
precision `r` the joint precision complexity of `(x, y)` equals the precision complexity
of `y` plus the conditional precision complexity of `x` given `y`, up to
`18 · log₂ (r + 2) + c` (`euclideanPointChain`). The bounded case `y ∈ [-1, 1]ⁿ`, with
one constant for all points, is `euclideanPointChain_bounded_condition`; the general case
follows by an integer translation of the condition point, which changes each of the three
complexities by a constant (`euclideanAppend_rationalTranslation`,
`conditionalPrecisionComplexity_conditionTranslation`).

Reference: J. H. Lutz and N. Lutz, Algorithmic information, plane Kakeya sets, and
conditional dimension, ACM Trans. Comput. Theory 10(2) (2018), Theorem 3.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-- A rational translation acts coordinatewise on Euclidean space.
See Lutz–Lutz (2018), Theorem 3. -/
private theorem rationalTranslationVector_apply
    {d : ℕ} (q : Fin d → ℚ) (j : Fin d) :
    rationalTranslationVector q j = (q j : ℝ) := by
  simp [rationalTranslationVector]

/-- Appending a rational displacement in the condition block is the
corresponding rational translation of the concatenated point.
See Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_rationalTranslation
    {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (q : Fin n → ℚ) :
    euclideanAppend x (y - rationalTranslationVector q) +
      rationalTranslationVector
        (Fin.append (fun _ : Fin m => (0 : ℚ)) q) =
      euclideanAppend x y := by
  apply (EuclideanSpace.equiv (Fin (m + n)) ℝ).injective
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp [euclideanAppend, rationalTranslationVector, Fin.append]
  · intro j
    simp [euclideanAppend, rationalTranslationVector, Fin.append]

/-- The minimum conditional index complexity over output centers in
a fixed precision ball is attained.
See Lutz–Lutz (2018), Section 4, the max-min definition of
conditional precision complexity. -/
private theorem conditionalPrecisionMinimum_attained
    (m n : ℕ)
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (j : ℕ) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i')
            (euclideanCanonicalIndex n j) : ENat)) =
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) : ENat) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) = k
  let i₀ : ℕ := euclideanPointIndex x r
  have hi₀ :
      dist ((euclideanPresentation m).ι i₀) x < dyadicRadius r :=
    euclideanPointIndex_spec x r
  have hP : ∃ k : ℕ, P k := by
    exact ⟨oracleConditionalIndexComplexity A
      (euclideanCanonicalIndex m i₀)
      (euclideanCanonicalIndex n j), i₀, hi₀, rfl⟩
  let k₀ : ℕ := Nat.find hP
  obtain ⟨i, hi, hk⟩ : P k₀ := Nat.find_spec hP
  have hminimum (i' : ℕ)
      (hi' :
        dist ((euclideanPresentation m).ι i') x < dyadicRadius r) :
      k₀ ≤ oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i')
        (euclideanCanonicalIndex n j) := by
    exact Nat.find_min' hP ⟨i', hi', rfl⟩
  refine ⟨i, hi, ?_⟩
  apply le_antisymm
  · exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  · rw [hk]
    apply le_iInf
    intro i'
    apply le_iInf
    intro hi'
    exact_mod_cast hminimum i' hi'

/-- The maximum conditional complexity is attained at a condition
center whose inner output minimum is attained.
See Lutz–Lutz (2018), Section 4, the max-min definition of
conditional precision complexity. -/
private theorem conditionalPrecisionMaximum_attained
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (r s : ℕ) :
    ∃ j : ℕ,
      dist ((euclideanPresentation n).ι j) y < dyadicRadius s ∧
      ∃ i : ℕ,
        dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
        (⨅ i' : ℕ,
          ⨅ (_hi :
            dist ((euclideanPresentation m).ι i') x < dyadicRadius r),
            (oracleConditionalIndexComplexity A
              (euclideanCanonicalIndex m i')
              (euclideanCanonicalIndex n j) : ENat)) =
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat) ∧
        conditionalPrecisionComplexity m n hm hn A x y r s =
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat) := by
  classical
  let I : ℕ → ℕ := fun j =>
    Classical.choose
      (conditionalPrecisionMinimum_attained m n A x r j)
  have hI (j : ℕ) :
      dist ((euclideanPresentation m).ι (I j)) x < dyadicRadius r ∧
      (⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat)) =
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m (I j))
          (euclideanCanonicalIndex n j) : ENat) :=
    Classical.choose_spec
      (conditionalPrecisionMinimum_attained m n A x r j)
  let F : ℕ → ℕ := fun j =>
    oracleConditionalIndexComplexity A
      (euclideanCanonicalIndex m (I j))
      (euclideanCanonicalIndex n j)
  have hinner (j : ℕ) :
      (⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) : ENat)) =
        (F j : ENat) := (hI j).2
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  let i₀ : ℕ := euclideanPointIndex x r
  have hi₀ :
      dist ((euclideanPresentation m).ι i₀) x < dyadicRadius r :=
    euclideanPointIndex_spec x r
  let M : ℕ :=
    oracleComplexity A (natBits (euclideanCanonicalIndex m i₀)) + c
  have hFbound (j : ℕ) : F j ≤ M := by
    have hNat :
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i₀)
          (euclideanCanonicalIndex n j) ≤ M :=
      hc (natBits (euclideanCanonicalIndex m i₀))
        (natBits (euclideanCanonicalIndex n j))
    have hInf :
        (F j : ENat) ≤
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i₀)
            (euclideanCanonicalIndex n j) : ENat) := by
      rw [← hinner j]
      exact iInf_le_of_le i₀ (iInf_le_of_le hi₀ le_rfl)
    have hcast : (F j : ENat) ≤ (M : ENat) :=
      hInf.trans (by exact_mod_cast hNat)
    exact ENat.natCast_le_natCast.mp hcast
  let j₀ : ℕ := euclideanPointIndex y s
  have hj₀ :
      dist ((euclideanPresentation n).ι j₀) y < dyadicRadius s :=
    euclideanPointIndex_spec y s
  let T : Finset ℕ := (Finset.range (M + 1)).filter
    (fun k => ∃ j : ℕ,
      dist ((euclideanPresentation n).ι j) y < dyadicRadius s ∧
      F j = k)
  have hT : T.Nonempty := by
    refine ⟨F j₀, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hFbound j₀)),
      ⟨j₀, hj₀, rfl⟩⟩
  let kstar : ℕ := T.max' hT
  have hkstar : kstar ∈ T := Finset.max'_mem T hT
  obtain ⟨jstar, hjstar, hFstar⟩ :=
    (Finset.mem_filter.mp hkstar).2
  have hmax (j : ℕ)
      (hj :
        dist ((euclideanPresentation n).ι j) y < dyadicRadius s) :
      F j ≤ F jstar := by
    have hmem : F j ∈ T := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hFbound j)),
        ⟨j, hj, rfl⟩⟩
    have hle : F j ≤ kstar := Finset.le_max' T (F j) hmem
    simpa only [hFstar] using hle
  have hsup :
      conditionalPrecisionComplexity m n hm hn A x y r s =
        (F jstar : ENat) := by
    unfold conditionalPrecisionComplexity
    apply le_antisymm
    · refine iSup_le fun j => iSup_le fun hj => ?_
      rw [hinner j]
      exact_mod_cast hmax j hj
    · apply le_iSup_of_le jstar
      apply le_iSup_of_le hjstar
      rw [hinner jstar]
  refine ⟨jstar, hjstar, I jstar, (hI jstar).1, hinner jstar, ?_⟩
  exact hsup

/-- A computable map on condition-center indices induces the
corresponding computable map on canonical condition codes.
See Lutz–Lutz (2018), Theorem 3. -/
private def rationalConditionCodeTranslation
    {n : ℕ} (q : Fin n → ℚ) (s : BitString) : BitString :=
  natBits (rationalTranslateIndex q (decodeBits s))

/-- The condition-code translation is computable for each fixed
rational displacement.
See Lutz–Lutz (2018), Theorem 3. -/
private theorem rationalConditionCodeTranslation_computable
    {n : ℕ} (q : Fin n → ℚ) :
    Computable (rationalConditionCodeTranslation q) := by
  exact natBits_computable.comp
    ((rationalTranslateIndex_computable q).comp decodeBits_computable)

/-- Translating a canonical condition index and then encoding it
agrees with translating its rational-vector code.
See Lutz–Lutz (2018), Theorem 3. -/
private theorem rationalTranslateIndex_canonical
    {n : ℕ} (q : Fin n → ℚ) (j : ℕ) :
    rationalTranslateIndex q (euclideanCanonicalIndex n j) =
      euclideanCanonicalIndex n (rationalTranslateIndex q j) := by
  simp [rationalTranslateIndex, euclideanCanonicalIndex]

/-- Conditional index complexity changes by a constant under a
fixed rational translation of its condition index.
See Lutz–Lutz (2018), Theorem 3. -/
private theorem conditionalIndexComplexity_conditionTranslation
    (m n : ℕ) (A : Set ℕ) (q : Fin n → ℚ) :
    ∃ c : ℕ, ∀ (i j : ℕ),
      oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n (rationalTranslateIndex q j)) + c := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (rationalConditionCodeTranslation q)
      (rationalConditionCodeTranslation_computable q)
  refine ⟨c, ?_⟩
  intro i j
  have hcode :
      rationalConditionCodeTranslation q
          (natBits (euclideanCanonicalIndex n j)) =
        natBits
          (euclideanCanonicalIndex n (rationalTranslateIndex q j)) := by
    simp [rationalConditionCodeTranslation, natBits,
      rationalTranslateIndex_canonical]
  have h :
      oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (natBits (euclideanCanonicalIndex n j)) ≤
        oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (rationalConditionCodeTranslation q
            (natBits (euclideanCanonicalIndex n j))) + c :=
    hc (natBits (euclideanCanonicalIndex m i))
      (natBits (euclideanCanonicalIndex n j))
  rw [hcode] at h
  change
    oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (natBits (euclideanCanonicalIndex n j)) ≤
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (natBits
          (euclideanCanonicalIndex n (rationalTranslateIndex q j))) + c
  exact h

/-- Translating the condition point and its rational centers
changes conditional precision complexity by at most a constant.
The constant is independent of both precision parameters.
See Lutz–Lutz (2018), Theorem 3. -/
theorem conditionalPrecisionComplexity_conditionTranslation
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (q : Fin n → ℚ) :
    ∃ c : ℕ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r s : ℕ),
      conditionalPrecisionComplexity m n hm hn A x y r s ≤
        conditionalPrecisionComplexity m n hm hn A x
          (y + rationalTranslationVector q) r s + (c : ENat) ∧
      conditionalPrecisionComplexity m n hm hn A x
          (y + rationalTranslationVector q) r s ≤
        conditionalPrecisionComplexity m n hm hn A x y r s + (c : ENat) := by
  obtain ⟨cForward, hForward⟩ :=
    conditionalIndexComplexity_conditionTranslation m n A q
  obtain ⟨cReverse, hReverse⟩ :=
    conditionalIndexComplexity_conditionTranslation m n A (-q)
  refine ⟨cForward + cReverse, ?_⟩
  intro x y r s
  let y' := y + rationalTranslationVector q
  have hMapForward (i j : ℕ) :
      oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n (rationalTranslateIndex q j)) +
            cForward := by
    exact hForward i j
  have hMapReverse (i j : ℕ) :
      oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) ≤
        oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n (rationalTranslateIndex (-q) j)) +
            cReverse := by
    exact hReverse i j
  obtain ⟨j, hj, i, hi, hinnerBase, hsupBase⟩ :=
    conditionalPrecisionMaximum_attained m n hm hn A x y r s
  have hj' :
      dist ((euclideanPresentation n).ι (rationalTranslateIndex q j)) y' <
        dyadicRadius s := by
    simpa only [y'] using
      (rationalTranslateIndex_dist q j y).trans_lt hj
  obtain ⟨i', hi', hinnerShift⟩ :=
    conditionalPrecisionMinimum_attained m n A x r
      (rationalTranslateIndex q j)
  have hBaseMinLe :
      (oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) : ENat) ≤
      (oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i')
        (euclideanCanonicalIndex n j) : ENat) := by
    rw [← hinnerBase]
    exact iInf_le_of_le i' (iInf_le_of_le hi' le_rfl)
  have hShiftMinLe :
      (⨅ k : ℕ,
        ⨅ (_hk :
          dist ((euclideanPresentation m).ι k) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m k)
            (euclideanCanonicalIndex n (rationalTranslateIndex q j)) : ENat)) ≤
        conditionalPrecisionComplexity m n hm hn A x y' r s := by
    unfold conditionalPrecisionComplexity
    exact le_iSup_of_le (rationalTranslateIndex q j)
      (le_iSup_of_le hj' le_rfl)
  have hBaseToShiftENat :
      conditionalPrecisionComplexity m n hm hn A x y r s ≤
        conditionalPrecisionComplexity m n hm hn A x y' r s +
          (cForward : ENat) := by
    rw [hsupBase]
    calc
      (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) : ENat) ≤
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i')
          (euclideanCanonicalIndex n j) : ENat) := hBaseMinLe
      _ ≤
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i')
          (euclideanCanonicalIndex n (rationalTranslateIndex q j)) : ENat) +
            (cForward : ENat) := by
          exact_mod_cast hMapForward i' j
      _ =
        (⨅ k : ℕ,
          ⨅ (_hk :
            dist ((euclideanPresentation m).ι k) x < dyadicRadius r),
            (oracleConditionalIndexComplexity A
              (euclideanCanonicalIndex m k)
              (euclideanCanonicalIndex n (rationalTranslateIndex q j)) : ENat)) +
          (cForward : ENat) := by
          rw [← hinnerShift]
      _ ≤
        (conditionalPrecisionComplexity m n hm hn A x y' r s) +
          (cForward : ENat) := by
        simpa [add_comm] using
          (add_le_add_right hShiftMinLe (cForward : ENat))
  obtain ⟨j', hj', i', hi', hinnerShift, hsupShift⟩ :=
    conditionalPrecisionMaximum_attained m n hm hn A x y' r s
  let j := rationalTranslateIndex (-q) j'
  have hcancel :
      y' + rationalTranslationVector (-q) = y := by
    dsimp [y']
    rw [rationalTranslationVector_neg]
    abel
  have hj :
      dist ((euclideanPresentation n).ι j) y < dyadicRadius s := by
    have hdist := rationalTranslateIndex_dist (-q) j' y'
    rw [hcancel] at hdist
    exact hdist.trans_lt hj'
  obtain ⟨i, hi, hinnerBase⟩ :=
    conditionalPrecisionMinimum_attained m n A x r j
  have hShiftMinLe :
      (oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i')
        (euclideanCanonicalIndex n j') : ENat) ≤
      (oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j') : ENat) := by
    rw [← hinnerShift]
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hBaseMinLe :
      (⨅ k : ℕ,
        ⨅ (_hk :
          dist ((euclideanPresentation m).ι k) x < dyadicRadius r),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m k)
            (euclideanCanonicalIndex n j) : ENat)) ≤
        conditionalPrecisionComplexity m n hm hn A x y r s := by
    unfold conditionalPrecisionComplexity
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  have hShiftToBaseENat :
      conditionalPrecisionComplexity m n hm hn A x y' r s ≤
        conditionalPrecisionComplexity m n hm hn A x y r s +
          (cReverse : ENat) := by
    rw [hsupShift]
    calc
      (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i')
          (euclideanCanonicalIndex n j') : ENat) ≤
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j') : ENat) := hShiftMinLe
      _ ≤
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n (rationalTranslateIndex (-q) j')) : ENat) +
            (cReverse : ENat) := by
          exact_mod_cast hMapReverse i j'
      _ =
        (⨅ k : ℕ,
          ⨅ (_hk :
            dist ((euclideanPresentation m).ι k) x < dyadicRadius r),
            (oracleConditionalIndexComplexity A
              (euclideanCanonicalIndex m k)
              (euclideanCanonicalIndex n (rationalTranslateIndex (-q) j')) : ENat)) +
          (cReverse : ENat) := by
          rw [← hinnerBase]
      _ ≤
        (conditionalPrecisionComplexity m n hm hn A x y r s) +
          (cReverse : ENat) := by
        simpa [add_comm] using
          (add_le_add_right hBaseMinLe (cReverse : ENat))
  have hcForwardNat : cForward ≤ cForward + cReverse := by omega
  have hcReverseNat : cReverse ≤ cForward + cReverse := by omega
  have hcForward : (cForward : ENat) ≤ ((cForward + cReverse : ℕ) : ENat) := by
    exact_mod_cast hcForwardNat
  have hcReverse : (cReverse : ENat) ≤ ((cForward + cReverse : ℕ) : ENat) := by
    exact_mod_cast hcReverseNat
  constructor
  · exact hBaseToShiftENat.trans (add_le_add le_rfl hcForward)
  · exact hShiftToBaseENat.trans (add_le_add le_rfl hcReverse)

/-- A uniform additive precision-complexity overhead gives the
corresponding inequality for natural-valued precision complexity.
See Lutz–Lutz (2018), Theorem 3. -/
private theorem conditionalPrecisionComplexityNat_le_add_of_le
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y y' : EuclideanSpace ℝ (Fin n)) (r s c : ℕ)
    (h : conditionalPrecisionComplexity m n hm hn A x y r s ≤
      conditionalPrecisionComplexity m n hm hn A x y' r s + (c : ENat)) :
    conditionalPrecisionComplexityNat m n hm hn A x y r s ≤
      conditionalPrecisionComplexityNat m n hm hn A x y' r s + c := by
  have hfinite := conditionalPrecisionComplexity_finite m n hm hn A x y' r s
  have hfinite' :
      conditionalPrecisionComplexity m n hm hn A x y' r s + (c : ENat) ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨hfinite, ENat.natCast_ne_top c⟩
  have hbound := ENat.toNat_le_toNat h hfinite'
  simpa only [conditionalPrecisionComplexityNat,
    ENat.toNat_add hfinite (ENat.natCast_ne_top c),
    ENat.toNat_natCast] using hbound

/-- A uniform additive precision-complexity overhead gives the
corresponding inequality for natural-valued precision complexity.
See Lutz–Lutz (2018), Theorem 3. -/
private theorem precisionComplexityNat_le_add_of_precisionComplexity_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (A : Set ℕ) (x y : X) (c : ℕ)
    (h : ∀ δ : ℝ,
      precisionComplexity P A y δ ≤
        precisionComplexity P A x δ + (c : ENat))
    (δ : ℝ) (hδ : 0 < δ) :
    precisionComplexityNat P A y δ ≤
      precisionComplexityNat P A x δ + c := by
  obtain ⟨i, hi, hmin⟩ := staticPointDimensions_attained P A x δ hδ
  have hfinite : precisionComplexity P A x δ ≠ ⊤ := by
    rw [hmin]
    exact ENat.natCast_ne_top _
  have hfinite' :
      precisionComplexity P A x δ + (c : ENat) ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨hfinite, ENat.natCast_ne_top c⟩
  have hbound := ENat.toNat_le_toNat (h δ) hfinite'
  simpa only [precisionComplexityNat,
    ENat.toNat_add hfinite (ENat.natCast_ne_top c),
    ENat.toNat_natCast] using hbound

/-- The Lutz–Lutz point chain rule holds for every Euclidean
condition point. An integer translation moves the condition point
into the unit cube; rational translation preserves the two point
precision complexities and changes conditional precision complexity
by a fixed additive constant.
See Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanPointChain
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A y
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
          18 * Real.logb 2 ((r : ℝ) + 2) + c ∧
      (precisionComplexityNat (euclideanPresentation n) A y
          (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) +
        18 * Real.logb 2 ((r : ℝ) + 2) + c := by
  classical
  let q : Fin n → ℚ := fun j => ((⌊y j⌋ : ℤ) : ℚ)
  let v : EuclideanSpace ℝ (Fin n) := rationalTranslationVector q
  let y₀ : EuclideanSpace ℝ (Fin n) := y - v
  let qJoint : Fin (m + n) → ℚ :=
    Fin.append (fun _ : Fin m => (0 : ℚ)) q
  have hy₀coord (j : Fin n) :
      y₀ j = y j - (⌊y j⌋ : ℝ) := by
    simp [y₀, v, q, rationalTranslationVector_apply]
  have hy₀ : ∀ j : Fin n, y₀ j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    rw [Set.mem_Icc, hy₀coord]
    constructor
    · linarith [Int.floor_le (y j)]
    · linarith [Int.lt_floor_add_one (y j)]
  have hy : y₀ + rationalTranslationVector q = y := by
    simp only [y₀, v, sub_add_cancel]
  have hJoint :
      euclideanAppend x y₀ + rationalTranslationVector qJoint =
        euclideanAppend x y := by
    simpa [qJoint, y₀, v] using
      euclideanAppend_rationalTranslation x y q
  obtain ⟨cBound, hBound⟩ :=
    euclideanPointChain_bounded_condition m n hm hn A
  obtain ⟨cJointForward, hJointForward⟩ :=
    precisionComplexity_rationalTranslation (m + n) A qJoint
  obtain ⟨cJointReverse, hJointReverse⟩ :=
    precisionComplexity_rationalTranslation_reverse (m + n) A qJoint
  obtain ⟨cYForward, hYForward⟩ :=
    precisionComplexity_rationalTranslation n A q
  obtain ⟨cYReverse, hYReverse⟩ :=
    precisionComplexity_rationalTranslation_reverse n A q
  obtain ⟨cConditional, hConditional⟩ :=
    conditionalPrecisionComplexity_conditionTranslation
      m n hm hn A q
  have hJointForward' :
      ∀ δ : ℝ,
        precisionComplexity (euclideanPresentation (m + n)) A
            (euclideanAppend x y) δ ≤
          precisionComplexity (euclideanPresentation (m + n)) A
            (euclideanAppend x y₀) δ + (cJointForward : ENat) := by
    intro δ
    simpa only [hJoint] using
      hJointForward (euclideanAppend x y₀) δ
  have hJointReverse' :
      ∀ δ : ℝ,
        precisionComplexity (euclideanPresentation (m + n)) A
            (euclideanAppend x y₀) δ ≤
          precisionComplexity (euclideanPresentation (m + n)) A
            (euclideanAppend x y) δ + (cJointReverse : ENat) := by
    intro δ
    simpa only [hJoint] using
      hJointReverse (euclideanAppend x y₀) δ
  have hYForward' :
      ∀ δ : ℝ,
        precisionComplexity (euclideanPresentation n) A y δ ≤
          precisionComplexity (euclideanPresentation n) A y₀ δ +
            (cYForward : ENat) := by
    intro δ
    simpa only [hy] using hYForward y₀ δ
  have hYReverse' :
      ∀ δ : ℝ,
        precisionComplexity (euclideanPresentation n) A y₀ δ ≤
          precisionComplexity (euclideanPresentation n) A y δ +
            (cYReverse : ENat) := by
    intro δ
    simpa only [hy] using hYReverse y₀ δ
  let c : ℝ :=
    cBound + (cJointForward : ℝ) + (cYReverse : ℝ) +
      (cConditional : ℝ) + (cYForward : ℝ) + (cJointReverse : ℝ)
  refine ⟨c, ?_⟩
  intro r
  have hbase := hBound x y₀ hy₀ r
  have hJointForwardNat :
      precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y₀) (dyadicRadius r) + cJointForward :=
    precisionComplexityNat_le_add_of_precisionComplexity_le
      (euclideanPresentation (m + n)) A
      (euclideanAppend x y₀) (euclideanAppend x y)
      cJointForward hJointForward' (dyadicRadius r) (dyadicRadius_pos r)
  have hJointReverseNat :
      precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y₀) (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) + cJointReverse :=
    precisionComplexityNat_le_add_of_precisionComplexity_le
      (euclideanPresentation (m + n)) A
      (euclideanAppend x y) (euclideanAppend x y₀)
      cJointReverse hJointReverse' (dyadicRadius r) (dyadicRadius_pos r)
  have hYForwardNat :
      precisionComplexityNat (euclideanPresentation n) A y
          (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation n) A y₀
          (dyadicRadius r) + cYForward :=
    precisionComplexityNat_le_add_of_precisionComplexity_le
      (euclideanPresentation n) A y₀ y cYForward hYForward'
      (dyadicRadius r) (dyadicRadius_pos r)
  have hYReverseNat :
      precisionComplexityNat (euclideanPresentation n) A y₀
          (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation n) A y
          (dyadicRadius r) + cYReverse :=
    precisionComplexityNat_le_add_of_precisionComplexity_le
      (euclideanPresentation n) A y y₀ cYReverse hYReverse'
      (dyadicRadius r) (dyadicRadius_pos r)
  have hConditional := hConditional x y₀ r r
  have hConditionalBaseToShift :
      conditionalPrecisionComplexityNat m n hm hn A x y₀ r r ≤
        conditionalPrecisionComplexityNat m n hm hn A x y r r +
          cConditional :=
    conditionalPrecisionComplexityNat_le_add_of_le
      m n hm hn A x y₀ y r r cConditional
      (by simpa only [hy] using hConditional.1)
  have hConditionalShiftToBase :
      conditionalPrecisionComplexityNat m n hm hn A x y r r ≤
        conditionalPrecisionComplexityNat m n hm hn A x y₀ r r +
          cConditional :=
    conditionalPrecisionComplexityNat_le_add_of_le
      m n hm hn A x y y₀ r r cConditional
      (by simpa only [hy] using hConditional.2)
  have hJointForwardReal :
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y₀) (dyadicRadius r) : ℝ) +
        (cJointForward : ℝ) := by
    exact_mod_cast hJointForwardNat
  have hJointReverseReal :
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y₀) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) +
        (cJointReverse : ℝ) := by
    exact_mod_cast hJointReverseNat
  have hYForwardReal :
      (precisionComplexityNat (euclideanPresentation n) A y
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A y₀
        (dyadicRadius r) : ℝ) + (cYForward : ℝ) := by
    exact_mod_cast hYForwardNat
  have hYReverseReal :
      (precisionComplexityNat (euclideanPresentation n) A y₀
        (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A y
        (dyadicRadius r) : ℝ) + (cYReverse : ℝ) := by
    exact_mod_cast hYReverseNat
  have hConditionalBaseToShiftReal :
      (conditionalPrecisionComplexityNat m n hm hn A x y₀ r r : ℝ) ≤
      (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
        (cConditional : ℝ) := by
    exact_mod_cast hConditionalBaseToShift
  have hConditionalShiftToBaseReal :
      (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) ≤
      (conditionalPrecisionComplexityNat m n hm hn A x y₀ r r : ℝ) +
        (cConditional : ℝ) := by
    exact_mod_cast hConditionalShiftToBase
  have hcJointForward : 0 ≤ (cJointForward : ℝ) := Nat.cast_nonneg _
  have hcJointReverse : 0 ≤ (cJointReverse : ℝ) := Nat.cast_nonneg _
  have hcYForward : 0 ≤ (cYForward : ℝ) := Nat.cast_nonneg _
  have hcYReverse : 0 ≤ (cYReverse : ℝ) := Nat.cast_nonneg _
  have hcConditional : 0 ≤ (cConditional : ℝ) := Nat.cast_nonneg _
  constructor
  · dsimp [c]
    linarith [hbase.1, hJointForwardReal, hYReverseReal,
      hConditionalBaseToShiftReal, hcYForward, hcJointReverse]
  · dsimp [c]
    linarith [hbase.2, hYForwardReal, hConditionalShiftToBaseReal,
      hJointReverseReal, hcJointForward, hcYReverse]

end Kolmogorov.PointToSet
