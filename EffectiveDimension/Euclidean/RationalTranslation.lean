/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.Computability.Partrec
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Vector.Basic

/-!
# Rational translation and oracle point dimensions

For a rational vector, translation is a computable operation on rational
centers in the same numbering used by the Euclidean presentation. The
induced map of ideal-point indices has a uniform additive oracle prefix
complexity overhead. The equality of translated ball distances then gives
the precision-complexity comparison; its overhead vanishes after
normalization along dyadic scales.

Reference: Lutz–Lutz (2018), Observation A.4 and Theorem 5.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem computable_rational_add_of_computable
    {α : Type*} [Primcodable α]
    (f g : α → ℚ) (hf : Computable f) (hg : Computable g) :
    Computable (fun x => f x + g x) :=
  computable₂_ratAdd.comp hf hg

private theorem computable_rational_vector_add
    {d : ℕ} (q : Fin d → ℚ) :
    Computable (fun p : Fin d → ℚ => p + q) := by
  have hcoordinate : ∀ j : Fin d,
      Computable (fun p : Fin d → ℚ => p j + q j) := by
    intro j
    have heval : Computable (fun p : Fin d → ℚ => p j) :=
      Computable.fin_app.comp Computable.id (Computable.const j)
    exact computable_rational_add_of_computable
      (fun p : Fin d → ℚ => p j)
      (fun _ : Fin d → ℚ => q j)
      heval (Computable.const (q j))
  have hvector : Computable (fun p : Fin d → ℚ =>
      List.Vector.ofFn (fun j : Fin d => p j + q j)) :=
    Computable.vector_ofFn hcoordinate
  refine ((Primrec.vector_get'.to_comp).comp hvector).of_eq ?_
  intro p
  funext j
  simp only [List.Vector.get_ofFn, Pi.add_apply]

/-- The index of the rational center translated by a given rational
vector, with the zero vector substituted for a malformed index.
The numbering is the primitive-recursive rational-vector numbering
of the Euclidean presentation.
See Lutz–Lutz (2018), Observation A.4. -/
def rationalTranslateIndex {d : ℕ} (q : Fin d → ℚ) (i : ℕ) : ℕ :=
  @Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _)
    (((@Encodable.decode (Fin d → ℚ)
       (@Primcodable.toEncodable _ _) i).getD 0) + q)

/-- Translation of rational center indices is computable uniformly
in the input index for each given rational vector.
See Lutz–Lutz (2018), Observation A.4. -/
theorem rationalTranslateIndex_computable {d : ℕ}
    (q : Fin d → ℚ) :
    Computable (rationalTranslateIndex q) := by
  exact euclideanPresentation_ratVectorIndex_computable
    (fun p : Fin d → ℚ => p + q)
    (computable_rational_vector_add q)

/-- Fixed rational index translation is computable relative to every
oracle. See Lutz–Lutz (2018), Observation A.4. -/
theorem rationalTranslateIndex_computableIn {d : ℕ}
    (A : Set ℕ) (q : Fin d → ℚ) :
    ComputableIn {charOracle A} (rationalTranslateIndex q) :=
  (rationalTranslateIndex_computable q).computableIn

/-- A rational vector interpreted in the Euclidean space with its
actual Euclidean norm. See Lutz–Lutz (2018), Observation A.4. -/
noncomputable def rationalTranslationVector {d : ℕ}
    (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun j : Fin d => (q j : ℝ))

/-- The center indexed by a translated rational code is
the original Euclidean center translated by the corresponding
Euclidean rational vector, including for malformed codes.
See Lutz–Lutz (2018), Observation A.4. -/
theorem rationalTranslateIndex_center {d : ℕ}
    (q : Fin d → ℚ) (i : ℕ) :
    (euclideanPresentation d).ι (rationalTranslateIndex q i) =
      (euclideanPresentation d).ι i + rationalTranslationVector q := by
  unfold rationalTranslateIndex
  rw [euclideanPresentation_ratVectorIndex_center
    (fun p : Fin d → ℚ => p + q) i]
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  funext j
  simp [rationalTranslationVector, euclideanPresentation, Pi.add_apply]

/-- Negating a rational translation vector negates its image in
Euclidean space. See Lutz–Lutz (2018), Observation A.4. -/
theorem rationalTranslationVector_neg {d : ℕ}
    (q : Fin d → ℚ) :
    rationalTranslationVector (-q) = -rationalTranslationVector q := by
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  funext j
  simp [rationalTranslationVector, Pi.neg_apply]

/-- An oracle-relative prefix program can compute a rationally
translated center index from the original index with an additive
cost independent of the index. See Lutz–Lutz (2018),
Observation A.4 and Appendix A. -/
theorem oracleNatComplexity_rationalTranslateIndex {d : ℕ}
    (A : Set ℕ) (q : Fin d → ℚ) :
    ∃ c : ℕ, ∀ i : ℕ,
      oracleNatComplexity A (rationalTranslateIndex q i) ≤
        oracleNatComplexity A i + c := by
  let F : List BitString →. BitString := fun ws =>
    Part.some (natBits
      (rationalTranslateIndex q (decodeBits (ws.headD []))))
  have hhead : Computable (fun ws : List BitString => ws.headD []) :=
    (Computable.option_getD Primrec.list_head?.to_comp
      (Computable.const [])).of_eq
        (fun ws => by cases ws <;> rfl)
  have hinput : Computable (fun ws : List BitString =>
      decodeBits (ws.headD [])) :=
    decodeBits_computable.comp hhead
  have hout : Computable (fun ws : List BitString =>
      natBits (rationalTranslateIndex q (decodeBits (ws.headD [])))) :=
    natBits_computable.comp
      ((rationalTranslateIndex_computable q).comp hinput)
  have hF : PartrecIn {charOracle A} F := hout.computableIn.partrecIn
  obtain ⟨c, hc⟩ :=
    oracle_tuple_bounds_composition A 1 F hF
  refine ⟨c, fun i => ?_⟩
  have hmem :
      natBits (rationalTranslateIndex q i) ∈ F [natBits i] := by
    dsimp [F]
    simp only [natBits]
    simp [decodeBits_natBits]
  have hcost :=
    hc [natBits i] (natBits (rationalTranslateIndex q i))
      (by simp) hmem
  simpa [oracleNatComplexity] using hcost

/-- Translating an approximating ideal Euclidean point by a rational
vector preserves its distance to the translated target point.
See Lutz–Lutz (2018), Observation A.4. -/
theorem rationalTranslateIndex_dist {d : ℕ}
    (q : Fin d → ℚ) (i : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    dist ((euclideanPresentation d).ι (rationalTranslateIndex q i))
      (z + rationalTranslationVector q) =
      dist ((euclideanPresentation d).ι i) z := by
  rw [rationalTranslateIndex_center]
  exact dist_add_right _ _ _

/-- Oracle precision complexity does not increase by more than a
constant under translation by a fixed rational Euclidean vector.
The same open-ball radius is used on both sides.
See Lutz–Lutz (2018), Observation A.4. -/
theorem precisionComplexity_rationalTranslation (d : ℕ)
    (A : Set ℕ) (q : Fin d → ℚ) :
    ∃ c : ℕ, ∀ (z : EuclideanSpace ℝ (Fin d)) (δ : ℝ),
      precisionComplexity (euclideanPresentation d) A
        (z + rationalTranslationVector q) δ ≤
      precisionComplexity (euclideanPresentation d) A z δ +
        (c : ENat) := by
  let P := euclideanPresentation d
  obtain ⟨c, hc⟩ :=
    oracleNatComplexity_rationalTranslateIndex A q
  refine ⟨c, ?_⟩
  intro z δ
  by_cases hδ : 0 < δ
  · obtain ⟨i, hi, hmin⟩ :=
      staticPointDimensions_attained P A z δ hδ
    have hshift :
        dist (P.ι (rationalTranslateIndex q i))
          (z + rationalTranslationVector q) < δ := by
      rw [rationalTranslateIndex_dist]
      exact hi
    have hcenter :
        precisionComplexity P A
          (z + rationalTranslationVector q) δ ≤
          (oracleNatComplexity A
            (rationalTranslateIndex q i) : ENat) := by
      unfold precisionComplexity
      exact iInf_le_of_le (rationalTranslateIndex q i)
        (iInf_le_of_le hshift le_rfl)
    calc
      precisionComplexity P A
          (z + rationalTranslationVector q) δ ≤
          (oracleNatComplexity A (rationalTranslateIndex q i) : ENat) :=
        hcenter
      _ ≤ ((oracleNatComplexity A i + c : ℕ) : ENat) := by
        exact_mod_cast hc i
      _ = precisionComplexity P A z δ + (c : ENat) := by
        simp only [hmin, Nat.cast_add]
  · have htop (x : EuclideanSpace ℝ (Fin d)) :
        precisionComplexity P A x δ = ⊤ := by
      have hnone (i : ℕ) : ¬ dist (P.ι i) x < δ :=
        not_lt.mpr ((not_lt.mp hδ).trans dist_nonneg)
      simp [precisionComplexity, hnone]
    rw [htop z, htop (z + rationalTranslationVector q)]
    exact le_top

/-- The reverse precision-complexity inequality follows by
translation through the opposite rational vector. The constant
is independent of the Euclidean point and of the radius.
See Lutz–Lutz (2018), Observation A.4. -/
theorem precisionComplexity_rationalTranslation_reverse (d : ℕ)
    (A : Set ℕ) (q : Fin d → ℚ) :
    ∃ c : ℕ, ∀ (z : EuclideanSpace ℝ (Fin d)) (δ : ℝ),
      precisionComplexity (euclideanPresentation d) A z δ ≤
      precisionComplexity (euclideanPresentation d) A
        (z + rationalTranslationVector q) δ + (c : ENat) := by
  obtain ⟨c, hc⟩ :=
    precisionComplexity_rationalTranslation d A (-q)
  refine ⟨c, ?_⟩
  intro z δ
  have h := hc (z + rationalTranslationVector q) δ
  rw [rationalTranslationVector_neg] at h
  rw [add_assoc, add_neg_cancel, add_zero] at h
  exact h

private theorem precisionComplexityNat_le_add_of_precisionComplexity_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (A : Set ℕ) (x y : X) (c : ℕ)
    (h : ∀ δ : ℝ,
      precisionComplexity P A y δ ≤
        precisionComplexity P A x δ + (c : ENat))
    (δ : ℝ) (hδ : 0 < δ) :
    precisionComplexityNat P A y δ ≤
      precisionComplexityNat P A x δ + c := by
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained P A x δ hδ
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

private theorem tendsto_rationalTranslation_overhead (c : ℕ) :
    Tendsto (fun r : ℕ =>
      (c : ℝ≥0∞) / (r : ℝ≥0∞)) atTop (𝓝 0) := by
  have hreal :
      Tendsto (fun r : ℕ => (c : ℝ) / (r : ℝ))
        atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
  have hENN :
      Tendsto (fun r : ℕ =>
        ENNReal.ofReal ((c : ℝ) / (r : ℝ))) atTop
        (𝓝 (0 : ℝ≥0∞)) := by
    simpa using ENNReal.tendsto_ofReal hreal
  refine hENN.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast hr
  simp [ENNReal.ofReal_div_of_pos hrpos, ENNReal.ofReal_natCast]

private theorem normalizedPrecisionComplexity_le_add_of_precisionComplexity_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (A : Set ℕ) (x y : X) (c : ℕ)
    (h : ∀ δ : ℝ,
      precisionComplexity P A y δ ≤
        precisionComplexity P A x δ + (c : ENat))
    (r : ℕ) :
    normalizedPrecisionComplexity P A y (dyadicRadius r) ≤
      normalizedPrecisionComplexity P A x (dyadicRadius r) +
        (c : ℝ≥0∞) / (r : ℝ≥0∞) := by
  have hnat :
      precisionComplexityNat P A y (dyadicRadius r) ≤
      precisionComplexityNat P A x (dyadicRadius r) + c :=
    precisionComplexityNat_le_add_of_precisionComplexity_le
      P A x y c h (dyadicRadius r) (dyadicRadius_pos r)
  have hcast :
      (precisionComplexityNat P A y (dyadicRadius r) : ℝ≥0∞) ≤
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ≥0∞) +
        (c : ℝ≥0∞) := by
    exact_mod_cast hnat
  change
    (precisionComplexityNat P A y (dyadicRadius r) : ℝ≥0∞) /
        ENNReal.ofReal (-Real.logb 2 (dyadicRadius r)) ≤
      (precisionComplexityNat P A x (dyadicRadius r) : ℝ≥0∞) /
        ENNReal.ofReal (-Real.logb 2 (dyadicRadius r)) +
        (c : ℝ≥0∞) / (r : ℝ≥0∞)
  rw [neg_logb_dyadicRadius, ENNReal.ofReal_natCast]
  calc
    (precisionComplexityNat P A y (dyadicRadius r) : ℝ≥0∞) /
        (r : ℝ≥0∞) ≤
      ((precisionComplexityNat P A x (dyadicRadius r) : ℝ≥0∞) +
        (c : ℝ≥0∞)) / (r : ℝ≥0∞) :=
      ENNReal.div_le_div_right hcast _
    _ = (precisionComplexityNat P A x (dyadicRadius r) : ℝ≥0∞) /
          (r : ℝ≥0∞) + (c : ℝ≥0∞) / (r : ℝ≥0∞) := by
      rw [ENNReal.add_div]

/-- Uniform additive overhead in oracle precision complexity
cannot increase either component of static point dimension.
The overhead disappears after normalization along dyadic radii.
See Lutz–Lutz (2018), Observation A.4, and the point-dimension
definitions of KolmogorovMathlib. -/
theorem staticPointDimensions_le_of_precisionComplexity_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (A : Set ℕ) (x y : X) (c : ℕ)
    (h : ∀ δ : ℝ,
      precisionComplexity P A y δ ≤
        precisionComplexity P A x δ + (c : ENat)) :
    (staticPointDimensions P A y).1 ≤
      (staticPointDimensions P A x).1 ∧
    (staticPointDimensions P A y).2 ≤
      (staticPointDimensions P A x).2 := by
  have hpos : ∀ r : ℕ, 0 < dyadicRadius r := dyadicRadius_pos
  have hzero : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
  have hratio :=
    tendsto_log_dyadicRadius_succ_div
  have hlowx := dimension_along_scales
    P A x dyadicRadius hpos hzero hratio
  have hlowy := dimension_along_scales
    P A y dyadicRadius hpos hzero hratio
  have huppx := dimension_along_scales_upper
    P A x dyadicRadius hpos hzero hratio
  have huppy := dimension_along_scales_upper
    P A y dyadicRadius hpos hzero hratio
  have herror :=
    tendsto_rationalTranslation_overhead c
  have hbound : ∀ r : ℕ,
      normalizedPrecisionComplexity P A y (dyadicRadius r) ≤
        normalizedPrecisionComplexity P A x (dyadicRadius r) +
          (c : ℝ≥0∞) / (r : ℝ≥0∞) :=
    normalizedPrecisionComplexity_le_add_of_precisionComplexity_le
      P A x y c h
  constructor
  · rw [hlowy, hlowx]
    calc
      liminf (fun r : ℕ =>
          normalizedPrecisionComplexity P A y (dyadicRadius r))
          atTop ≤
        liminf (fun r : ℕ =>
          normalizedPrecisionComplexity P A x (dyadicRadius r) +
            (c : ℝ≥0∞) / (r : ℝ≥0∞)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound)
      _ = liminf (fun r : ℕ =>
          normalizedPrecisionComplexity P A x (dyadicRadius r))
          atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero herror _
  · rw [huppy, huppx]
    calc
      limsup (fun r : ℕ =>
          normalizedPrecisionComplexity P A y (dyadicRadius r))
          atTop ≤
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity P A x (dyadicRadius r) +
            (c : ℝ≥0∞) / (r : ℝ≥0∞)) atTop :=
          limsup_le_limsup (Eventually.of_forall hbound)
      _ = limsup (fun r : ℕ =>
          normalizedPrecisionComplexity P A x (dyadicRadius r))
          atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero herror _

/-- Rational translation preserves both lower and upper oracle
static point dimensions of every Euclidean point, for each fixed
oracle and fixed rational vector. See Lutz–Lutz (2018),
Observation A.4. -/
theorem staticPointDimensions_rationalTranslation (d : ℕ)
    (A : Set ℕ) (q : Fin d → ℚ)
    (z : EuclideanSpace ℝ (Fin d)) :
    staticPointDimensions (euclideanPresentation d) A
      (z + rationalTranslationVector q) =
    staticPointDimensions (euclideanPresentation d) A z := by
  let P := euclideanPresentation d
  obtain ⟨c₁, hc₁⟩ :=
    precisionComplexity_rationalTranslation d A q
  obtain ⟨c₂, hc₂⟩ :=
    precisionComplexity_rationalTranslation_reverse d A q
  obtain ⟨hl₁, hu₁⟩ :=
    staticPointDimensions_le_of_precisionComplexity_le
      P A z (z + rationalTranslationVector q) c₁
      (hc₁ z)
  obtain ⟨hl₂, hu₂⟩ :=
    staticPointDimensions_le_of_precisionComplexity_le
      P A (z + rationalTranslationVector q) z c₂
      (hc₂ z)
  apply Prod.ext
  · exact le_antisymm hl₁ hl₂
  · exact le_antisymm hu₁ hu₂

/-- A rational displacement of the first plane coordinate,
with the second plane coordinate unchanged.
See Lutz–Lutz (2018), Observation A.4 and Theorem 5. -/
def rationalFirstCoordinateShift (q : ℚ) : Fin 2 → ℚ :=
  fun j => if j = 0 then q else 0

/-- Translation of the first coordinate of a Euclidean plane
point by a rational preserves both oracle point dimensions.
See Lutz–Lutz (2018), Theorem 5, using Observation A.4. -/
theorem planeFirstCoordinate_rationalTranslation
    (A : Set ℕ) (q : ℚ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    staticPointDimensions (euclideanPresentation 2) A
      (z + rationalTranslationVector
        (rationalFirstCoordinateShift q)) =
      staticPointDimensions (euclideanPresentation 2) A z :=
  staticPointDimensions_rationalTranslation
    2 A (rationalFirstCoordinateShift q) z

/-- The lower oracle point dimension of a plane point is
unchanged by rational translation in the first coordinate.
See Lutz–Lutz (2018), Theorem 5 and Observation A.4. -/
theorem planeFirstCoordinate_lowerDimension_rationalTranslation
    (A : Set ℕ) (q : ℚ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (staticPointDimensions (euclideanPresentation 2) A
      (z + rationalTranslationVector
        (rationalFirstCoordinateShift q))).1 =
    (staticPointDimensions (euclideanPresentation 2) A z).1 :=
  congrArg Prod.fst (planeFirstCoordinate_rationalTranslation A q z)

/-- The upper oracle point dimension of a plane point is
unchanged by rational translation in the first coordinate.
See Lutz–Lutz (2018), Theorem 5 and Observation A.4. -/
theorem planeFirstCoordinate_upperDimension_rationalTranslation
    (A : Set ℕ) (q : ℚ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (staticPointDimensions (euclideanPresentation 2) A
      (z + rationalTranslationVector
        (rationalFirstCoordinateShift q))).2 =
    (staticPointDimensions (euclideanPresentation 2) A z).2 :=
  congrArg Prod.snd (planeFirstCoordinate_rationalTranslation A q z)

end Kolmogorov.PointToSet

