/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.InterleavedGridCodes
import EffectiveDimension.Euclidean.PrecisionPayload
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Precision and address codes at a common dyadic scale

The joint precision complexity records the precision together with a
rational Euclidean center.  It is compared with the ordinary precision
complexity by fixed prefix machines.  Interleaved binary addresses retain
an arbitrary chosen binary expansion of every fractional coordinate, and
their finite words determine rational points with a dimension-dependent
constant refinement of the scale.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Observation 4.3 and Lemma 4.4.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric
open scoped Computability ENNReal Topology BigOperators

noncomputable section

/-- Joint precision complexity at an open Euclidean dyadic ball: the
program describes the ordered pair consisting of the scale and a rational
center index.  This is the project-radius form of Lutz--Mayordomo,
Observation 4.3. -/
noncomputable def jointPrecisionComplexity
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ENat :=
  ⨅ i : ℕ,
    ⨅ (_ : dist ((euclideanPresentation n).ι i) x < dyadicRadius r),
      (oraclePairComplexity (∅ : Set ℕ) r i : ENat)

/-- Natural-valued joint precision complexity at an open Euclidean dyadic
ball.  Lutz--Mayordomo, Observation 4.3. -/
noncomputable def jointPrecisionComplexityNat
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ℕ :=
  (jointPrecisionComplexity n x r).toNat

/-- The printed closed-ball variant of joint precision complexity.  It is
kept separate from the project convention, whose precision balls are
strict.  Lutz--Mayordomo, Observation 4.3. -/
noncomputable def closedJointPrecisionComplexity
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ENat :=
  ⨅ i : ℕ,
    ⨅ (_ : dist ((euclideanPresentation n).ι i) x ≤ dyadicRadius r),
      (oraclePairComplexity (∅ : Set ℕ) r i : ENat)

/-- Natural-valued closed-ball joint precision complexity.
Lutz--Mayordomo, Observation 4.3. -/
noncomputable def closedJointPrecisionComplexityNat
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ℕ :=
  (closedJointPrecisionComplexity n x r).toNat

/-- The joint open-ball minimum is attained by a rational center.
Lutz--Mayordomo, Observation 4.3. -/
theorem jointPrecisionComplexity_attained
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    ∃ i : ℕ,
      dist ((euclideanPresentation n).ι i) x < dyadicRadius r ∧
      jointPrecisionComplexity n x r =
        (oraclePairComplexity (∅ : Set ℕ) r i : ENat) := by
  let P := euclideanPresentation n
  obtain ⟨i₀, hi₀⟩ := (Metric.denseRange_iff.mp P.dense)
    x (dyadicRadius r) (dyadicRadius_pos r)
  let S : Set ℕ :=
    {m | ∃ i,
      dist (P.ι i) x < dyadicRadius r ∧
      oraclePairComplexity (∅ : Set ℕ) r i = m}
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := S)
    ⟨_, i₀, by simpa only [dist_comm] using hi₀, rfl⟩
  refine ⟨i, hi, ?_⟩
  apply le_antisymm
  · exact iInf₂_le_of_le i hi le_rfl
  · apply le_iInf₂
    intro j hj
    rw [hmin]
    exact_mod_cast Nat.sInf_le (s := S) ⟨j, hj, rfl⟩

/-- The natural-valued joint open-ball minimum is attained.
Lutz--Mayordomo, Observation 4.3. -/
theorem jointPrecisionComplexityNat_attained
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    ∃ i : ℕ,
      dist ((euclideanPresentation n).ι i) x < dyadicRadius r ∧
      jointPrecisionComplexityNat n x r =
        oraclePairComplexity (∅ : Set ℕ) r i := by
  obtain ⟨i, hi, hcost⟩ := jointPrecisionComplexity_attained n x r
  refine ⟨i, hi, ?_⟩
  unfold jointPrecisionComplexityNat
  rw [hcost, ENat.toNat_natCast]

private theorem jointPrecisionComplexityNat_le_center
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x < dyadicRadius r) :
    jointPrecisionComplexityNat n x r ≤
      oraclePairComplexity (∅ : Set ℕ) r i := by
  unfold jointPrecisionComplexityNat
  apply ENat.toNat_le_toNat
  · apply iInf₂_le_of_le i hi
    simpa only [oraclePairComplexity, oracleComplexity] using
      (oraclePrefixComplexity_coe (∅ : Set ℕ)
        (pairCode (natBits r) (natBits i)) []).le
  · exact exists_optimalOraclePrefix_finite (∅ : Set ℕ)
      (pairCode (natBits r) (natBits i)) []

private theorem closedJointPrecisionComplexityNat_le_center
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x ≤ dyadicRadius r) :
    closedJointPrecisionComplexityNat n x r ≤
      oraclePairComplexity (∅ : Set ℕ) r i := by
  unfold closedJointPrecisionComplexityNat
  apply ENat.toNat_le_toNat
  · apply iInf₂_le_of_le i hi
    simpa only [oraclePairComplexity, oracleComplexity] using
      (oraclePrefixComplexity_coe (∅ : Set ℕ)
        (pairCode (natBits r) (natBits i)) []).le
  · exact exists_optimalOraclePrefix_finite (∅ : Set ℕ)
      (pairCode (natBits r) (natBits i)) []

private theorem precisionComplexityNat_le_center
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x < dyadicRadius r) :
    precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
        (dyadicRadius r) ≤
      oracleNatComplexity (∅ : Set ℕ) i := by
  unfold precisionComplexityNat
  apply ENat.toNat_le_toNat
  · unfold precisionComplexity
    apply iInf₂_le_of_le i hi
    simpa only [oracleNatComplexity, oracleComplexity] using
      (oraclePrefixComplexity_coe (∅ : Set ℕ) (natBits i) []).le
  · exact exists_optimalOraclePrefix_finite (∅ : Set ℕ) (natBits i) []

private def secondProjectionMachine : List BitString →. BitString :=
  fun ws => Part.some (decodeSecond (ws.headD []))

private theorem listHeadBitString_computable :
    Computable (fun ws : List BitString => ws.headD []) :=
  (Computable.option_getD Primrec.list_head?.to_comp
    (Computable.const [])).of_eq (fun ws => by cases ws <;> rfl)

private theorem secondProjectionMachine_partrecIn (A : Set ℕ) :
    PartrecIn {charOracle A} secondProjectionMachine := by
  have h := decodeSecond_computable.comp listHeadBitString_computable
  exact h.computableIn.partrecIn

private theorem oracleNatComplexity_le_pairSecond (A : Set ℕ) :
    ∃ a : ℕ, ∀ r i : ℕ,
      oracleNatComplexity A i ≤ oraclePairComplexity A r i + a := by
  obtain ⟨a, ha⟩ := oracle_tuple_bounds_composition A 1
    secondProjectionMachine (secondProjectionMachine_partrecIn A)
  refine ⟨a, ?_⟩
  intro r i
  have hmem : natBits i ∈ secondProjectionMachine
      [pairCode (natBits r) (natBits i)] := by
    simp [secondProjectionMachine, decodeSecond_pairCode]
  have h := ha [pairCode (natBits r) (natBits i)] (natBits i)
    (by simp) hmem
  simpa only [oracleNatComplexity, oraclePairComplexity,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] using h

private def pairAssemblyMachine : List BitString →. BitString :=
  fun ws => Part.some (pairCode (ws.getD 0 []) (ws.getD 1 []))

private theorem pairAssemblyMachine_partrecIn (A : Set ℕ) :
    PartrecIn {charOracle A} pairAssemblyMachine := by
  have hzero : Computable (fun ws : List BitString => ws.getD 0 []) :=
    ((Primrec.list_getD ([] : BitString)).comp Primrec.id
      (Primrec.const 0)).to_comp
  have hone : Computable (fun ws : List BitString => ws.getD 1 []) :=
    ((Primrec.list_getD ([] : BitString)).comp Primrec.id
      (Primrec.const 1)).to_comp
  have hpair := pairCode_computable.comp (hzero.pair hone)
  exact hpair.computableIn.partrecIn

private theorem oraclePairComplexity_le_sum (A : Set ℕ) :
    ∃ b : ℕ, ∀ r i : ℕ,
      oraclePairComplexity A r i ≤
        oracleNatComplexity A r + oracleNatComplexity A i + b := by
  obtain ⟨b, hb⟩ := oracle_tuple_bounds_composition A 2
    pairAssemblyMachine (pairAssemblyMachine_partrecIn A)
  refine ⟨b, ?_⟩
  intro r i
  have hmem : pairCode (natBits r) (natBits i) ∈
      pairAssemblyMachine [natBits r, natBits i] := by
    simp [pairAssemblyMachine]
  have h := hb [natBits r, natBits i]
    (pairCode (natBits r) (natBits i)) (by simp) hmem
  simpa only [oraclePairComplexity, oracleNatComplexity,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.add_assoc] using h

/-- Observation 4.3 in the project's strict-ball convention.  The first
inequality is written without truncated subtraction as
`K_r(x) ≤ K_r(r,x) + a`.  Both constants are selected before the point
and the precision. -/
theorem precisionComplexity_joint_observation (n : ℕ) :
    ∃ a b : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
          (dyadicRadius r) ≤
        jointPrecisionComplexityNat n x r + a ∧
      jointPrecisionComplexityNat n x r ≤
        precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
            (dyadicRadius r) +
          oracleNatComplexity (∅ : Set ℕ) r + b := by
  obtain ⟨a, ha⟩ := oracleNatComplexity_le_pairSecond (∅ : Set ℕ)
  obtain ⟨b, hb⟩ := oraclePairComplexity_le_sum (∅ : Set ℕ)
  refine ⟨a, b, ?_⟩
  intro x r
  constructor
  · obtain ⟨i, hi, hjoint⟩ :=
      jointPrecisionComplexityNat_attained n x r
    have hordinary := precisionComplexityNat_le_center n x r i hi
    rw [hjoint]
    exact hordinary.trans (ha r i)
  · obtain ⟨i, hi, hordinary⟩ := staticPointDimensions_attained
      (euclideanPresentation n) (∅ : Set ℕ) x
      (dyadicRadius r) (dyadicRadius_pos r)
    have hordinaryNat :
        precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
            (dyadicRadius r) =
          oracleNatComplexity (∅ : Set ℕ) i := by
      unfold precisionComplexityNat
      rw [hordinary, ENat.toNat_natCast]
    have hjoint := jointPrecisionComplexityNat_le_center n x r i hi
    have hpair := hb r i
    rw [hordinaryNat]
    omega

/-- A closed precision ball can only reduce the joint minimum.  Thus the
printed non-strict convention is bounded above by the project convention.
The reverse comparison requires a uniform boundary perturbation machine.
Lutz--Mayordomo, Observation 4.3. -/
theorem closedJointPrecisionComplexityNat_le_joint
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    closedJointPrecisionComplexityNat n x r ≤
      jointPrecisionComplexityNat n x r := by
  obtain ⟨i, hi, hjoint⟩ :=
    jointPrecisionComplexityNat_attained n x r
  rw [hjoint]
  exact closedJointPrecisionComplexityNat_le_center n x r i hi.le

/-- A chosen binary expansion for every fractional coordinate.  No
canonicality condition is imposed, so dyadic boundary points may use either
of their two expansions.  Lutz--Mayordomo, Lemma 4.4. -/
structure EuclideanBinaryAddress
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) where
  /-- Chosen binary digits of each fractional coordinate. -/
  digits : Fin n → ℕ → Bool
  /-- The chosen stream represents the fractional part after signed floor. -/
  fractional_value : ∀ j : Fin n,
    binaryReal (digits j) = x j - (⌊x j⌋ : ℝ)

/-- The word encoding the signed integer parts of a Euclidean point.
The primitive-recursive rational-vector code is used as the manuscript's
integer-part word.  Lutz--Mayordomo, Lemma 4.4. -/
noncomputable def euclideanIntegerPartWord
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : BitString :=
  rationalEuclideanVectorCode n (fun j => (⌊x j⌋ : ℚ))

/-- The first `r` chosen digits of every coordinate, interleaved in
round-robin order.  Lutz--Mayordomo, Lemma 4.4. -/
def euclideanFractionalPrefix
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) : BitString :=
  interleavedPrefix hn E.digits r

/-- Pair code of the signed integer-part word and the length `n*r`
interleaved fractional prefix.  This is the address whose prefix
complexity occurs in Lutz--Mayordomo, Lemma 4.4. -/
noncomputable def euclideanPrecisionAddressWord
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) : BitString :=
  pairCode (euclideanIntegerPartWord n x)
    (euclideanFractionalPrefix hn E r)

/-- Prefix complexity of the integer/fractional address pair.
Lutz--Mayordomo, Lemma 4.4. -/
noncomputable def euclideanPrecisionAddressComplexity
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) : ℕ :=
  oracleComplexity (∅ : Set ℕ) (euclideanPrecisionAddressWord hn E r)

/-- Recover the coordinate precision from the length of the fractional
component of an address pair.  Lutz--Mayordomo, Lemma 4.4. -/
def euclideanPrecisionAddressScale (n : ℕ) (w : BitString) : ℕ :=
  (decodeSecond w).length / n

/-- Scale recovery from an arbitrary word is computable for each fixed
positive dimension.  Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanPrecisionAddressScale_computable (n : ℕ) :
    Computable (euclideanPrecisionAddressScale n) := by
  have hlen := Primrec.list_length.to_comp.comp decodeSecond_computable
  have h := Computable₂.comp Primrec.nat_div.to_comp hlen
    (Computable.const n)
  exact h

/-- A valid address word recovers its precision exactly from its fractional
word length.  Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanPrecisionAddressScale_word
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    euclideanPrecisionAddressScale n
      (euclideanPrecisionAddressWord hn E r) = r := by
  unfold euclideanPrecisionAddressScale euclideanPrecisionAddressWord
  rw [decodeSecond_pairCode]
  unfold euclideanFractionalPrefix
  rw [interleavedPrefix_length]
  simpa only [Nat.mul_comm n r] using Nat.mul_div_left r hn

private def totalWordMachine (f : BitString → BitString) :
    List BitString →. BitString :=
  fun ws => Part.some (f (ws.headD []))

private theorem totalWordMachine_partrecIn
    (A : Set ℕ) (f : BitString → BitString) (hf : Computable f) :
    PartrecIn {charOracle A} (totalWordMachine f) := by
  have h := hf.comp listHeadBitString_computable
  exact h.computableIn.partrecIn

private theorem oracleComplexity_computable_word_map
    (A : Set ℕ) (f : BitString → BitString) (hf : Computable f) :
    ∃ c : ℕ, ∀ w : BitString,
      oracleComplexity A (f w) ≤ oracleComplexity A w + c := by
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 1
    (totalWordMachine f) (totalWordMachine_partrecIn A f hf)
  refine ⟨c, ?_⟩
  intro w
  have hmem : f w ∈ totalWordMachine f [w] := by
    simp [totalWordMachine]
  have h := hc [w] (f w) (by simp) hmem
  simpa using h

/-- Attach the scale recovered from an address word to that word.
Lutz--Mayordomo, Lemma 4.4, length-based recovery of `r`. -/
def euclideanAddressWithScale (n : ℕ) (w : BitString) : BitString :=
  pairCode (natBits (euclideanPrecisionAddressScale n w)) w

/-- Attaching the recovered scale to an address word is computable.
Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanAddressWithScale_computable (n : ℕ) :
    Computable (euclideanAddressWithScale n) := by
  have hscale := euclideanPrecisionAddressScale_computable n
  have hbits := natBits_computable.comp hscale
  have h := pairCode_computable.comp (hbits.pair Computable.id)
  exact h

/-- A valid address can be augmented by its scale with one additive
prefix-complexity constant, uniform in the point, chosen expansion and
precision.  Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanAddressWithScale_complexity (n : ℕ) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n))
      (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ),
      oracleComplexity (∅ : Set ℕ)
          (pairCode (natBits r) (euclideanPrecisionAddressWord hn E r)) ≤
        euclideanPrecisionAddressComplexity hn E r + c := by
  obtain ⟨c, hc⟩ := oracleComplexity_computable_word_map
    (∅ : Set ℕ) (euclideanAddressWithScale n)
    (euclideanAddressWithScale_computable n)
  refine ⟨c, ?_⟩
  intro x hn E r
  have h := hc (euclideanPrecisionAddressWord hn E r)
  unfold euclideanAddressWithScale at h
  rw [euclideanPrecisionAddressScale_word hn E r] at h
  exact h

/-- Removing the scale from a scale/address pair costs one additive
prefix-complexity constant.  Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanAddressOfScalePair_complexity :
    ∃ c : ℕ, ∀ (r : ℕ) (w : BitString),
      oracleComplexity (∅ : Set ℕ) w ≤
        oracleComplexity (∅ : Set ℕ) (pairCode (natBits r) w) + c := by
  obtain ⟨c, hc⟩ := oracleComplexity_computable_word_map
    (∅ : Set ℕ) decodeSecond decodeSecond_computable
  refine ⟨c, ?_⟩
  intro r w
  simpa only [decodeSecond_pairCode] using
    hc (pairCode (natBits r) w)

/-- Rational vector represented by the signed integer parts and the first
`r` chosen binary digits of every fractional coordinate.
Lutz--Mayordomo, Lemma 4.4. -/
noncomputable def euclideanAddressDyadicVector
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) : Fin n → ℚ :=
  fun j => (⌊x j⌋ : ℚ) +
    Kolmogorov.bitsValue (binaryPrefix (E.digits j) r)

/-- Rational Euclidean point represented by an address prefix.
Lutz--Mayordomo, Lemma 4.4. -/
noncomputable def euclideanAddressDyadicPoint
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  rationalEuclideanPoint (euclideanAddressDyadicVector E r)

/-- The interleaved fractional word decodes to the coordinatewise binary
prefix values used in the address dyadic vector.
Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanFractionalPrefix_gridCode
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    interleavedPrefixToGridCode n
        (euclideanFractionalPrefix hn E r) r =
      rationalEuclideanVectorCode n (fun j =>
        Kolmogorov.bitsValue (binaryPrefix (E.digits j) r)) := by
  unfold interleavedPrefixToGridCode euclideanFractionalPrefix
  congr 1
  funext j
  rw [deinterleaveCoordinate_interleavedPrefix]

private theorem euclideanAddressDyadic_coordinate_error
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) (j : Fin n) :
    0 ≤ x j - (euclideanAddressDyadicVector E r j : ℝ) ∧
      x j - (euclideanAddressDyadicVector E r j : ℝ) ≤
        dyadicRadius r := by
  have hlo :
      ((Kolmogorov.bitsValue (binaryPrefix (E.digits j) r) : ℚ) : ℝ) ≤
        binaryReal (E.digits j) := by
    rw [binaryReal_eq_cantorReal, binaryPrefix_eq_cantorPrefix]
    exact Kolmogorov.bitsValue_cantorPrefix_le (E.digits j) r
  have hhi :
      binaryReal (E.digits j) ≤
        ((Kolmogorov.bitsValue (binaryPrefix (E.digits j) r) : ℚ) : ℝ) +
          (1 : ℝ) / 2 ^ r := by
    rw [binaryReal_eq_cantorReal, binaryPrefix_eq_cantorPrefix]
    exact Kolmogorov.le_bitsValue_cantorPrefix_add (E.digits j) r
  have hfrac := E.fractional_value j
  have hrad : (1 : ℝ) / 2 ^ r = dyadicRadius r := by
    simp only [dyadicRadius, one_div, inv_pow]
  unfold euclideanAddressDyadicVector
  simp only [Rat.cast_add, Rat.cast_intCast]
  rw [← hrad]
  constructor <;> linarith

private theorem euclideanAddress_sqrt_lt (n : ℕ) :
    Real.sqrt n < (2 : ℝ) ^ dyadicGridShift n := by
  let P : ℝ := (2 : ℝ) ^ Nat.clog 2 n
  have hP : (1 : ℝ) ≤ P := by
    dsimp [P]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hn : (n : ℝ) ≤ P := by
    dsimp [P]
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) n
  have hPnonneg : (0 : ℝ) ≤ P := by linarith
  have hPtwo : P ≤ P ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hP hPnonneg
    nlinarith
  have hroot : Real.sqrt n ≤ P :=
    (Real.sqrt_le_iff).2 ⟨hPnonneg, hn.trans hPtwo⟩
  calc
    Real.sqrt n ≤ P := hroot
    _ < P * 4 := by nlinarith
    _ = (2 : ℝ) ^ dyadicGridShift n := by
      dsimp [P, dyadicGridShift]
      rw [pow_add]
      norm_num

/-- Every arbitrary chosen expansion yields a non-strict coordinatewise
prefix estimate and hence a Euclidean estimate with the square-root factor.
Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanAddressDyadicPoint_dist_le
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) :
    dist (euclideanAddressDyadicPoint E r) x ≤
      Real.sqrt n * dyadicRadius r := by
  have hcoord : ∀ j : Fin n,
      dist ((euclideanAddressDyadicVector E r j : ℚ) : ℝ) (x j) ≤
        dyadicRadius r := by
    intro j
    obtain ⟨hlo, hhi⟩ := euclideanAddressDyadic_coordinate_error E r j
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hlo]
    exact hhi
  rw [EuclideanSpace.dist_eq]
  simp only [euclideanAddressDyadicPoint, rationalEuclideanPoint_apply]
  calc
    Real.sqrt
        (∑ j : Fin n,
          dist ((euclideanAddressDyadicVector E r j : ℚ) : ℝ) (x j) ^ 2) ≤
      Real.sqrt (∑ _j : Fin n, dyadicRadius r ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro j _
        have hnonneg :
            0 ≤ dist ((euclideanAddressDyadicVector E r j : ℚ) : ℝ) (x j) :=
          dist_nonneg
        nlinarith [hcoord j]
    _ = Real.sqrt ((n : ℝ) * dyadicRadius r ^ 2) := by simp
    _ = Real.sqrt n * dyadicRadius r := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n),
        Real.sqrt_sq (dyadicRadius_pos r).le]

/-- Refining every coordinate by the dimension-dependent constant places
the address dyadic point in the project's strict precision ball, even for a
noncanonical dyadic expansion.  Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanAddressDyadicPoint_mem_ball
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (E : EuclideanBinaryAddress n x) (r : ℕ) :
    euclideanAddressDyadicPoint E (r + dyadicGridShift n) ∈
      Metric.ball x (dyadicRadius r) := by
  have hdist := euclideanAddressDyadicPoint_dist_le E
    (r + dyadicGridShift n)
  have hshift :
      dyadicRadius (r + dyadicGridShift n) =
        dyadicRadius r / (2 : ℝ) ^ dyadicGridShift n := by
    simp only [dyadicRadius, pow_add, inv_pow, div_eq_mul_inv]
  have hden : (2 : ℝ) ^ dyadicGridShift n ≠ 0 := by positivity
  have hstrict :
      Real.sqrt n * dyadicRadius (r + dyadicGridShift n) <
        dyadicRadius r := by
    rw [hshift]
    calc
      Real.sqrt n *
          (dyadicRadius r / (2 : ℝ) ^ dyadicGridShift n) <
        (2 : ℝ) ^ dyadicGridShift n *
          (dyadicRadius r / (2 : ℝ) ^ dyadicGridShift n) :=
        mul_lt_mul_of_pos_right (euclideanAddress_sqrt_lt n)
          (div_pos (dyadicRadius_pos r)
            (pow_pos (by norm_num : (0 : ℝ) < 2) _))
      _ = dyadicRadius r := by field_simp [hden]
  exact hdist.trans_lt hstrict

/-- The number of extra address bits used by the uniform Euclidean
refinement is independent of the point and scale.
Lutz--Mayordomo, Lemma 4.4. -/
def euclideanAddressRefinementWidth (n : ℕ) : ℕ :=
  n * dyadicGridShift n

/-- The extra interleaved block selected from a chosen expansion.
Lutz--Mayordomo, Lemma 4.4. -/
def euclideanAddressRefinementBlock
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) : BitString :=
  (interleavedPrefix hn E.digits (r + dyadicGridShift n)).drop (n * r)

/-- The refinement block has one fixed width depending only on the
dimension.  Lutz--Mayordomo, Lemma 4.4. -/
theorem euclideanAddressRefinementBlock_length
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (E : EuclideanBinaryAddress n x) (r : ℕ) :
    (euclideanAddressRefinementBlock hn E r).length =
      euclideanAddressRefinementWidth n := by
  unfold euclideanAddressRefinementBlock euclideanAddressRefinementWidth
  rw [List.length_drop, interleavedPrefix_length]
  rw [Nat.mul_add]
  omega

end

end Kolmogorov.PointToSet
