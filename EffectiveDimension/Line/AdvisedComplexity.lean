/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule


/-!
# Precision complexity with finite advice

For a fixed oracle `A` and a finite advice string `σ` given as an extra condition of the one
machine `optimalOraclePrefix A`, `advisedPrecisionComplexity n A z t σ` is the least conditional
complexity, given `σ`, of a rational center within `2^{-t}` of `z`, and
`advisedConditionalPrecisionComplexity` is the conditional precision complexity of `y` given
`p` and `σ`. Both are finite for positive radii and at most their unadvised counterparts plus
a constant independent of `σ`.

Advice replaces the auxiliary oracle of Lutz–Stull (2020), Lemma 3.3 and Observation 3.4: the
optimal oracle machine is chosen separately for each oracle, so complexities relative to
different oracles admit no uniform comparison, whereas one fixed machine with varying advice
does.

Reference: N. Lutz and D. M. Stull, Bounding the dimension of points on a line, Inform. and
Comput. 275 (2020) 104601, Lemma 3.3.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- A rational center's oracle-relative prefix information given one finite
advice string. See Lutz–Stull (2020), Lemma 3.3 and Observation 3.4. -/
noncomputable def advisedPrecisionComplexity
    (n : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin n))
    (t : ℕ) (σ : BitString) : ENat :=
  ⨅ i : ℕ,
    ⨅ (_hi :
      dist ((euclideanPresentation n).ι i) z < dyadicRadius t),
      (oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex n i)) σ : ENat)

/-- The finite value at a positive dyadic precision of a point
conditioned on a finite string. See Lutz–Stull (2020), Lemma 3.3. -/
noncomputable def advisedPrecisionComplexityNat
    (n : ℕ) (A : Set ℕ) (z : EuclideanSpace ℝ (Fin n))
    (t : ℕ) (σ : BitString) : ℕ :=
  (advisedPrecisionComplexity n A z t σ).toNat

/-- Conditional precision information given a rational condition center
and an additional finite advice string. The output precision is t;
the condition precision is r. See Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
noncomputable def advisedConditionalPrecisionComplexity
    (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (t r : ℕ) (σ : BitString) : ENat :=
  ⨆ j : ℕ,
    ⨆ (_hj :
      dist ((euclideanPresentation n).ι j) p < dyadicRadius r),
      ⨅ i : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i) y < dyadicRadius t),
          (oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i))
            (pairCode
              (natBits (euclideanCanonicalIndex n j)) σ) : ENat)

/-- The finite shadow of conditional precision information with
finite additional advice. See Lutz–Stull (2020), Lemma 3.3. -/
noncomputable def advisedConditionalPrecisionComplexityNat
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (t r : ℕ) (σ : BitString) : ℕ :=
  (advisedConditionalPrecisionComplexity m n hm hn A y p t r σ).toNat

/-- Re-encoding a rational Euclidean center index is a computable operation.
See Lutz–Stull (2020), Section 2.2 and Lemma 3.3. -/
private theorem euclideanCanonicalIndex_computable (n : ℕ) :
    Computable (euclideanCanonicalIndex n) := by
  unfold euclideanCanonicalIndex
  exact Computable.encode.comp
    (Computable.option_getD Computable.decode (Computable.const 0))

/-- Canonicalizing a rational center index increases its oracle-relative
natural complexity by at most a constant independent of the index.
See Lutz–Stull (2020), Section 2.2 and Lemma 3.3. -/
private theorem oracleNatComplexity_canonicalIndex_le
    (n : ℕ) (A : Set ℕ) :
    ∃ c : ℕ, ∀ i : ℕ,
      oracleNatComplexity A (euclideanCanonicalIndex n i) ≤
        oracleNatComplexity A i + c := by
  have hbits : Computable (fun w : BitString =>
      natBits (euclideanCanonicalIndex n (decodeBits w))) :=
    natBits_computable.comp
      ((euclideanCanonicalIndex_computable n).comp decodeBits_computable)
  obtain ⟨c, hc⟩ := oracle_output_map_le A
    (fun w : BitString =>
      natBits (euclideanCanonicalIndex n (decodeBits w))) hbits
  refine ⟨c, ?_⟩
  intro i
  have hdecode : decodeBits (natBits i) = i := by
    simp [natBits]
  have h := hc (natBits i) []
  rw [hdecode] at h
  simpa [oracleNatComplexity, oracleComplexity] using h

/-- Advice-conditioned precision complexity is finite at every dyadic
radius. See Lutz–Stull (2020), Lemma 3.3. -/
theorem advisedPrecisionComplexity_finite
    (n : ℕ) (A : Set ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (t : ℕ) (σ : BitString) :
    advisedPrecisionComplexity n A z t σ ≠ ⊤ := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i := euclideanPointIndex z t
  have hi : dist ((euclideanPresentation n).ι i) z < dyadicRadius t :=
    euclideanPointIndex_spec z t
  let M := oracleComplexity A
    (natBits (euclideanCanonicalIndex n i)) + c
  have hterm :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex n i)) σ ≤ M := by
    simpa [M, oracleComplexity] using
      hc (natBits (euclideanCanonicalIndex n i)) σ
  have hbound :
      advisedPrecisionComplexity n A z t σ ≤ (M : ENat) := by
    unfold advisedPrecisionComplexity
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hterm)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M) hbound

/-- Advice-conditioned conditional precision complexity is finite:
one admissible output center gives a bound uniform over all condition
centers. See Lutz–Stull (2020), Lemma 3.3. -/
theorem advisedConditionalPrecisionComplexity_finite
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (t r : ℕ) (σ : BitString) :
    advisedConditionalPrecisionComplexity m n hm hn A y p t r σ ≠ ⊤ := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i := euclideanPointIndex y t
  have hi : dist ((euclideanPresentation m).ι i) y < dyadicRadius t :=
    euclideanPointIndex_spec y t
  let M := oracleComplexity A
    (natBits (euclideanCanonicalIndex m i)) + c
  have hterm (j : ℕ) :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤ M := by
    simpa [M, oracleComplexity] using
      hc (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ)
  have hbound :
      advisedConditionalPrecisionComplexity m n hm hn A y p t r σ
        ≤ (M : ENat) := by
    unfold advisedConditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun _hj => ?_
    calc
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
          (oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i'))
            (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat))
          ≤
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat) :=
        iInf_le_of_le i (iInf_le_of_le hi le_rfl)
      _ ≤ (M : ENat) := by exact_mod_cast hterm j
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M) hbound

/-- Ignoring a finite advice string increases unconditional precision
complexity by at most a constant independent of the advice, point, and
precision. See Lutz–Stull (2020), Lemma 3.3. -/
theorem advisedPrecisionComplexityNat_le_precisionComplexityNat
    (n : ℕ) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (σ : BitString)
      (z : EuclideanSpace ℝ (Fin n)) (t : ℕ),
      advisedPrecisionComplexityNat n A z t σ ≤
        precisionComplexityNat (euclideanPresentation n) A z
          (dyadicRadius t) + c := by
  obtain ⟨cIgnore, hIgnore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  obtain ⟨cCanonical, hCanonical⟩ :=
    oracleNatComplexity_canonicalIndex_le n A
  refine ⟨cIgnore + cCanonical, ?_⟩
  intro σ z t
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained
      (euclideanPresentation n) A z (dyadicRadius t) (dyadicRadius_pos t)
  have hignore :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex n i)) σ ≤
        oracleNatComplexity A (euclideanCanonicalIndex n i) + cIgnore := by
    simpa [oracleComplexity, oracleNatComplexity] using
      hIgnore (natBits (euclideanCanonicalIndex n i)) σ
  have hcode :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex n i)) σ ≤
        oracleNatComplexity A i + cIgnore + cCanonical := by
    have hcan := hCanonical i
    omega
  have hbound :
      advisedPrecisionComplexity n A z t σ ≤
        (oracleNatComplexity A i + cIgnore + cCanonical : ℕ) := by
    unfold advisedPrecisionComplexity
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hcode)
  have hfinite := advisedPrecisionComplexity_finite n A z t σ
  have hNat :
      advisedPrecisionComplexityNat n A z t σ ≤
        oracleNatComplexity A i + cIgnore + cCanonical := by
    unfold advisedPrecisionComplexityNat
    have h := ENat.toNat_le_toNat hbound
      (ENat.natCast_ne_top (oracleNatComplexity A i + cIgnore + cCanonical))
    rwa [ENat.toNat_natCast] at h
  have hminNat :
      precisionComplexityNat (euclideanPresentation n) A z
        (dyadicRadius t) = oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  rw [hminNat]
  simpa [Nat.add_assoc] using hNat

/-- A minimum over rational output centers of conditional precision
complexity is attained, since its values are natural numbers.
See Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
private theorem advisedConditionalBaseMinimumAttained
    (m n : ℕ)
    (A : Set ℕ) (y : EuclideanSpace ℝ (Fin m))
    (t j : ℕ) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) y < dyadicRadius t ∧
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i')
            (euclideanCanonicalIndex n j) : ENat)) =
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) : ENat) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) y < dyadicRadius t ∧
      oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) = k
  let i₀ := euclideanPointIndex y t
  have hi₀ : dist ((euclideanPresentation m).ι i₀) y < dyadicRadius t :=
    euclideanPointIndex_spec y t
  have hP : ∃ k : ℕ, P k := by
    refine ⟨oracleConditionalIndexComplexity A
      (euclideanCanonicalIndex m i₀)
      (euclideanCanonicalIndex n j), i₀, hi₀, rfl⟩
  let k₀ := Nat.find hP
  obtain ⟨i, hi, hk⟩ : P k₀ := Nat.find_spec hP
  have hminimum (i' : ℕ)
      (hi' : dist ((euclideanPresentation m).ι i') y < dyadicRadius t) :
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

/-- Removing a finite advice string from conditional precision
complexity costs a constant independent of the advice and both points.
The output precision is t and the condition precision is r.
See Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
private theorem advisedConditionalCode_le
    (m n : ℕ) (A : Set ℕ) (i j : ℕ)
    (σ : BitString) (c : ℕ)
    (hc : ∀ x y : BitString,
      oraclePrefixComplexityNat A x y ≤
        oraclePrefixComplexityNat A x (decodeFirst y) + c) :
    (oraclePrefixComplexityNat A
      (natBits (euclideanCanonicalIndex m i))
      (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat) ≤
      (oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) : ENat) + (c : ENat) := by
  have hnat :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) ≤
      oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) + c := by
    simpa only [oracleConditionalIndexComplexity, decodeFirst_pairCode] using
      hc (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ)
  exact_mod_cast hnat

/-- At a fixed rational condition center, the advice-conditioned
minimum is bounded by the unadvised minimum plus the advice-removal
constant. See Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
private theorem advisedConditionalInner_le
    (m n : ℕ)
    (A : Set ℕ) (y : EuclideanSpace ℝ (Fin m))
    (t j : ℕ) (σ : BitString) (c : ℕ)
    (hc : ∀ x y : BitString,
      oraclePrefixComplexityNat A x y ≤
        oraclePrefixComplexityNat A x (decodeFirst y) + c) :
    (⨅ i' : ℕ,
      ⨅ (_hi :
        dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i'))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat)) ≤
    (⨅ i' : ℕ,
      ⨅ (_hi :
        dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i')
          (euclideanCanonicalIndex n j) : ENat)) + (c : ENat) := by
  obtain ⟨i, hi, hmin⟩ :=
    advisedConditionalBaseMinimumAttained m n A y t j
  have hcode := advisedConditionalCode_le m n A i j σ c hc
  calc
    (⨅ i' : ℕ,
      ⨅ (_hi :
        dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
        (oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i'))
          (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat))
        ≤
      (oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat) :=
      iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    _ ≤
      (oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) : ENat) + (c : ENat) := hcode
    _ =
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
          (oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i')
            (euclideanCanonicalIndex n j) : ENat)) + (c : ENat) := by
      exact congrArg (fun q : ENat => q + (c : ENat)) hmin.symm

/-- Ignoring a finite advice string increases conditional precision
complexity by at most a constant independent of the advice and both
points. The output precision is t and the condition precision is r.
See Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
theorem advisedConditionalPrecisionComplexityNat_le_conditionalPrecisionComplexityNat
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (σ : BitString)
      (y : EuclideanSpace ℝ (Fin m))
      (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      advisedConditionalPrecisionComplexityNat m n hm hn A y p t r σ ≤
        conditionalPrecisionComplexityNat m n hm hn A y p t r + c := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A decodeFirst decodeFirst_computable
  refine ⟨c, ?_⟩
  intro σ y p t r
  have hbound :
      advisedConditionalPrecisionComplexity m n hm hn A y p t r σ ≤
        conditionalPrecisionComplexity m n hm hn A y p t r + (c : ENat) := by
    unfold advisedConditionalPrecisionComplexity conditionalPrecisionComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    calc
      (⨅ i' : ℕ,
        ⨅ (_hi :
          dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
          (oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i'))
            (pairCode (natBits (euclideanCanonicalIndex n j)) σ) : ENat))
          ≤
        (⨅ i' : ℕ,
          ⨅ (_hi :
            dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
            (oracleConditionalIndexComplexity A
              (euclideanCanonicalIndex m i')
              (euclideanCanonicalIndex n j) : ENat)) + (c : ENat) :=
        advisedConditionalInner_le m n A y t j σ c hc
      _ ≤
        (⨆ j' : ℕ,
          ⨆ (_hj' :
            dist ((euclideanPresentation n).ι j') p < dyadicRadius r),
            ⨅ i' : ℕ,
              ⨅ (_hi :
                dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
                (oracleConditionalIndexComplexity A
                  (euclideanCanonicalIndex m i')
                  (euclideanCanonicalIndex n j') : ENat)) + (c : ENat) := by
        exact add_le_add
          (le_iSup₂
            (f := fun j' (_hj' :
              dist ((euclideanPresentation n).ι j') p < dyadicRadius r) =>
              ⨅ i' : ℕ,
                ⨅ (_hi :
                  dist ((euclideanPresentation m).ι i') y < dyadicRadius t),
                  (oracleConditionalIndexComplexity A
                    (euclideanCanonicalIndex m i')
                    (euclideanCanonicalIndex n j') : ENat)) j hj) le_rfl
  have hfiniteAdvised :=
    advisedConditionalPrecisionComplexity_finite
      m n hm hn A y p t r σ
  have hfiniteBase :=
    conditionalPrecisionComplexity_finite m n hm hn A y p t r
  have hsumFinite :
      conditionalPrecisionComplexity m n hm hn A y p t r + (c : ENat) ≠ ⊤ := by
    simp [hfiniteBase]
  unfold advisedConditionalPrecisionComplexityNat conditionalPrecisionComplexityNat
  calc
    (advisedConditionalPrecisionComplexity m n hm hn A y p t r σ).toNat ≤
        (conditionalPrecisionComplexity m n hm hn A y p t r + (c : ENat)).toNat :=
      ENat.toNat_le_toNat hbound hsumFinite
    _ = (conditionalPrecisionComplexity m n hm hn A y p t r).toNat + c := by
      rw [ENat.toNat_add hfiniteBase (ENat.natCast_ne_top c)]
      simp

end Kolmogorov.PointToSet
