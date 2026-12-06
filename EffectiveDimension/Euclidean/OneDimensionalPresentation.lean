/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import EffectiveDimension.Euclidean.AlmostEveryRealFullDimension
import EffectiveDimension.Euclidean.PointChainTheorem

/-!
# One-dimensional rational presentations and bounded Euclidean precision

The real rational presentation and the one-coordinate Euclidean
presentation are related by computable translations of their center
indices. Fixed rational rescaling also gives linear precision
description bounds on bounded coordinate shells.

References: Lutz–Lutz (2018), Section 4 and Theorem 5.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Kolmogorov
open scoped Topology ENNReal Computability BigOperators

/-- A real number regarded as a one-coordinate Euclidean point.
Lutz–Lutz (2018), Section 4. -/
noncomputable def euclideanOne (x : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => x)

/-- The plane point with coordinate order (x,y).
Lutz–Lutz (2018), Theorem 5. -/
noncomputable def kakeyaPlanePoint (x y : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  euclideanAppend (euclideanOne x) (euclideanOne y)

/-- The parameter point with coordinate order (b,m), so that
the condition for b is m. Lutz–Lutz (2018), Theorem 5. -/
noncomputable def kakeyaParameterPoint (m b : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  euclideanAppend (euclideanOne b) (euclideanOne m)

/-- The three-coordinate point (x,b,m), with the parameter
block last. Lutz–Lutz (2018), Theorem 5. -/
noncomputable def kakeyaTriplePoint (m b x : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  euclideanAppend (euclideanOne x) (kakeyaParameterPoint m b)

/-- The join of the ambient oracle with an exact point oracle
for the parameter point (b,m). Lutz–Lutz (2018), Theorem 5. -/
noncomputable def kakeyaParameterOracle
    (A : Set ℕ) (m b : ℝ) : Set ℕ :=
  oracleJoin A (pointOracle (kakeyaParameterPoint m b))

/-- The rational plane translation with coordinates (q,k).
Lutz–Lutz (2018), Theorem 5, translation normalization. -/
def planeRationalShift (q : ℚ) (k : ℤ) : Fin 2 → ℚ :=
  fun j => if j = 0 then q else (k : ℚ)

/-- The Euclidean distance between one-coordinate points is
the ordinary real distance. Lutz–Lutz (2018), Section 4. -/
theorem euclideanOne_dist (x y : ℝ) :
    dist (euclideanOne x) (euclideanOne y) = dist x y := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- The concrete rational code agrees with the rational
decoding used by the real presentation.
Lutz–Lutz (2018), Section 4, effective presentations. -/
private theorem realPresentation_rational_decode (i : ℕ) :
    ratOfCode i = (Encodable.decode (α := ℚ) i).getD 0 := by
  by_cases h : IsRatCode i
  · have hi : @Encodable.encode ℚ Rat.instEncodable (ratOfCode i) = i :=
      ratCode_ratOfCode h
    conv_rhs => rw [← hi, Encodable.encodek, Option.getD_some]
  · have h' : ¬ (0 < i.unpair.2 ∧
        (Denumerable.ofNat ℤ i.unpair.1).natAbs.Coprime i.unpair.2) := by
      simpa only [IsRatCode, int_natAbs_ofNat] using h
    have hint (k : ℕ) :
        Equiv.intEquivNat.symm k = Denumerable.ofNat ℤ k := by
      apply Encodable.encode_injective
      change Equiv.intEquivNat (Equiv.intEquivNat.symm k) = _
      rw [Equiv.apply_symm_apply]
      exact (Denumerable.encode_ofNat k).symm
    have hnone : Encodable.decode (α := ℚ) i = none := by
      simp only [Encodable.decode, Encodable.decodeSigma,
        Encodable.decodeSubtype, Option.bind_some, Function.comp_apply]
      simp only [hint, dite_eq_right h', Option.map_none, Option.bind_none]
    simp [ratOfCode, h, hnone]

/-- The real rational center at the concrete code of q is q.
Lutz–Lutz (2018), Section 4. -/
private theorem realPresentation_ratCode (q : ℚ) :
    realPresentation.ι (ratCode q) = (q : ℝ) := by
  have hc : ratCode q = @Encodable.encode ℚ Rat.instEncodable q := rfl
  simp [realPresentation, hc]

/-- Encode the rational center of a real presentation index as
a one-dimensional Primcodable rational-vector index.
Lutz–Lutz (2018), Section 4. -/
private def realToOneIndex (i : ℕ) : ℕ :=
  @Encodable.encode (Fin 1 → ℚ) (@Primcodable.toEncodable _ _)
    (fun _ : Fin 1 => ratOfCode i)

/-- Decode the unique coordinate of a rational-vector center and
encode it in the concrete rational presentation.
Lutz–Lutz (2018), Section 4. -/
private def oneToRealIndex (i : ℕ) : ℕ :=
  ratCode
    (((@Encodable.decode (Fin 1 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0) 0)

/-- The real-to-vector translation of rational center indices
is computable. Lutz–Lutz (2018), Section 4. -/
private theorem realToOneIndex_computable :
    Computable realToOneIndex := by
  have hv : Computable (fun i : ℕ =>
      fun _ : Fin 1 => ratOfCode i) :=
    computable_rational_coordinates
      (fun i : ℕ => fun _ : Fin 1 => ratOfCode i)
      (fun _ => computable_ratOfCode)
  exact Computable.encode.comp hv

/-- The vector-to-real translation of rational center indices
is computable. Lutz–Lutz (2018), Section 4. -/
private theorem oneToRealIndex_computable :
    Computable oneToRealIndex := by
  have hv : Computable (fun i : ℕ =>
      (@Encodable.decode (Fin 1 → ℚ)
        (@Primcodable.toEncodable _ _) i).getD 0) :=
    Computable.option_getD Computable.decode (Computable.const 0)
  have heval : Computable (fun v : Fin 1 → ℚ => v 0) :=
    Computable.fin_app.comp Computable.id (Computable.const 0)
  exact computable_ratCode.comp (heval.comp hv)

/-- Translating a real center preserves its point in the
one-coordinate Euclidean space.
Lutz–Lutz (2018), Section 4. -/
private theorem realToOneIndex_center (i : ℕ) :
    (euclideanPresentation 1).ι (realToOneIndex i) =
      euclideanOne (realPresentation.ι i) := by
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  change
    ((((@Encodable.decode (Fin 1 → ℚ)
      (@Primcodable.toEncodable _ _) (realToOneIndex i)).getD 0) 0 : ℚ) : ℝ) =
      (((Encodable.decode (α := ℚ) i).getD 0 : ℚ) : ℝ)
  simp [realToOneIndex, ← realPresentation_rational_decode i]

/-- Translating a rational-vector center preserves its unique
real coordinate. Lutz–Lutz (2018), Section 4. -/
private theorem oneToRealIndex_center (i : ℕ) :
    (euclideanPresentation 1).ι i =
      euclideanOne (realPresentation.ι (oneToRealIndex i)) := by
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  change
    ((((@Encodable.decode (Fin 1 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0) 0 : ℚ) : ℝ) =
      realPresentation.ι (oneToRealIndex i)
  exact (realPresentation_ratCode _).symm

/-- A computable transformation of natural numbers increases
oracle-relative complexity by at most a fixed constant.
Lutz–Lutz (2018), Section 4, effective coding. -/
private theorem oracleNatComplexity_map_le
    (A : Set ℕ) (f : ℕ → ℕ) (hf : Computable f) :
    ∃ c : ℕ, ∀ i : ℕ,
      oracleNatComplexity A (f i) ≤ oracleNatComplexity A i + c := by
  have hbits :
      Computable (fun w : BitString => natBits (f (decodeBits w))) :=
    natBits_computable.comp (hf.comp decodeBits_computable)
  obtain ⟨c, hc⟩ := oracle_output_map_le A
    (fun w : BitString => natBits (f (decodeBits w))) hbits
  refine ⟨c, fun i => ?_⟩
  simpa [oracleNatComplexity, oracleComplexity, natBits, decodeBits_natBits] using
    hc (natBits i) []

/-- Any admissible ideal center bounds the natural-valued
precision complexity. Lutz–Lutz (2018), Section 4. -/
private theorem precisionComplexityNat_le_index
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (A : Set ℕ) (x : X) (δ : ℝ) (i : ℕ)
    (hi : dist (P.ι i) x < δ) :
    precisionComplexityNat P A x δ ≤ oracleNatComplexity A i := by
  have h :
      precisionComplexity P A x δ ≤
        (oracleNatComplexity A i : ENat) :=
    iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  unfold precisionComplexityNat
  exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq
    (ENat.toNat_natCast _)

/-- At every dyadic precision the real and one-coordinate Euclidean
presentations have precision complexities differing by at most a
constant independent of the real point and the precision.
Lutz–Lutz (2018), Section 4, rational presentation invariance. -/
theorem precisionComplexityNat_real_euclideanOne_equiv
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ (x : ℝ) (r : ℕ),
      precisionComplexityNat realPresentation A x (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne x) (dyadicRadius r) + c ∧
      precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne x) (dyadicRadius r) ≤
        precisionComplexityNat realPresentation A x (dyadicRadius r) + c := by
  obtain ⟨c₁, hc₁⟩ :=
    oracleNatComplexity_map_le A oneToRealIndex
      oneToRealIndex_computable
  obtain ⟨c₂, hc₂⟩ :=
    oracleNatComplexity_map_le A realToOneIndex
      realToOneIndex_computable
  refine ⟨max c₁ c₂, ?_⟩
  intro x r
  constructor
  · obtain ⟨i, hi, hmin⟩ :=
      staticPointDimensions_attained
        (euclideanPresentation 1) A (euclideanOne x)
        (dyadicRadius r) (dyadicRadius_pos r)
    have hj :
        dist (realPresentation.ι (oneToRealIndex i)) x <
          dyadicRadius r := by
      calc
        dist (realPresentation.ι (oneToRealIndex i)) x =
            dist (euclideanOne (realPresentation.ι (oneToRealIndex i)))
              (euclideanOne x) := (euclideanOne_dist _ _).symm
        _ = dist ((euclideanPresentation 1).ι i) (euclideanOne x) := by
              rw [oneToRealIndex_center]
        _ < dyadicRadius r := hi
    have hreal :=
      precisionComplexityNat_le_index realPresentation A x
        (dyadicRadius r) (oneToRealIndex i) hj
    have heuc :
        precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne x) (dyadicRadius r) =
            oracleNatComplexity A i := by
      simp [precisionComplexityNat, hmin]
    have hcode := hc₁ i
    omega
  · obtain ⟨i, hi, hmin⟩ :=
      staticPointDimensions_attained
        realPresentation A x (dyadicRadius r) (dyadicRadius_pos r)
    have hj :
        dist ((euclideanPresentation 1).ι (realToOneIndex i))
          (euclideanOne x) < dyadicRadius r := by
      rw [realToOneIndex_center, euclideanOne_dist]
      exact hi
    have heuc :=
      precisionComplexityNat_le_index (euclideanPresentation 1) A
        (euclideanOne x) (dyadicRadius r) (realToOneIndex i) hj
    have hreal :
        precisionComplexityNat realPresentation A x (dyadicRadius r) =
          oracleNatComplexity A i := by
      simp [precisionComplexityNat, hmin]
    have hcode := hc₂ i
    omega

/-- Pulling the rational-vector presentation back by the unique
coordinate gives another dense presentation of the real line.
Lutz–Lutz (2018), Section 4. -/
private noncomputable def realPresentationOne : Presentation ℝ where
  ι i :=
    (((@Encodable.decode (Fin 1 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0) 0 : ℝ)
  dense := by
    have h :
        Set.range (fun i : ℕ =>
          (((@Encodable.decode (Fin 1 → ℚ)
            (@Primcodable.toEncodable _ _) i).getD 0) 0 : ℝ)) =
          Set.range (fun q : ℚ => (q : ℝ)) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨q, rfl⟩
        refine ⟨@Encodable.encode (Fin 1 → ℚ)
          (@Primcodable.toEncodable _ _) (fun _ : Fin 1 => q), ?_⟩
        simp
    change Dense (Set.range (fun i : ℕ =>
      (((@Encodable.decode (Fin 1 → ℚ)
        (@Primcodable.toEncodable _ _) i).getD 0) 0 : ℝ)))
    rw [h]
    exact Rat.denseRange_cast
  complete := inferInstance

/-- The one-coordinate Euclidean center is the one-coordinate
embedding of the corresponding pulled-back real center.
Lutz–Lutz (2018), Section 4. -/
private theorem realPresentationOne_center (i : ℕ) :
    (euclideanPresentation 1).ι i =
      euclideanOne (realPresentationOne.ι i) := by
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rfl

/-- The real and pulled-back presentations have computable
mixed distances, uniformly in their center indices.
Lutz–Lutz (2018), Section 4, presentation invariance. -/
private theorem realPresentationOne_mixed_distances (A : Set ℕ) :
    IsComputableRealFamilyIn A
      (fun ij : ℕ × ℕ =>
        dist (realPresentation.ι ij.1)
          (realPresentationOne.ι ij.2)) := by
  let qOne : ℕ → ℚ := fun i =>
    ((@Encodable.decode (Fin 1 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0) 0
  have hdecode : Computable (fun i : ℕ =>
      (@Encodable.decode (Fin 1 → ℚ)
        (@Primcodable.toEncodable _ _) i).getD 0) :=
    Computable.option_getD Computable.decode (Computable.const 0)
  have hOne : Computable qOne :=
    Computable.fin_app.comp hdecode (Computable.const 0)
  have hReal : Computable (fun i : ℕ =>
      (Encodable.decode (α := ℚ) i).getD 0) :=
    computable_ratOfCode.of_eq realPresentation_rational_decode
  have hsub : Computable (fun ij : ℕ × ℕ =>
      ratOfCode ij.1 - qOne ij.2) :=
    ComputableReals.computable_ratSub.comp
      (computable_ratOfCode.comp Computable.fst)
      (hOne.comp Computable.snd)
  have hle : Computable₂ (fun (a b : ℚ) => decide (a ≤ b)) :=
    ComputableReals.primrec_ratLe.decide.to_comp
  have habs : Computable (fun q : ℚ => |q|) := by
    refine (Computable.cond
      (hle.comp (Computable.const 0) Computable.id)
      Computable.id ComputableReals.computable_ratNeg).of_eq
      (fun q => ?_)
    dsimp
    by_cases h : 0 ≤ q
    · rw [abs_of_nonneg h]
      simp [h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      simp [h]
  let q : (ℕ × ℕ) × ℕ → ℚ :=
    fun z => |ratOfCode z.1.1 - qOne z.1.2|
  have hq : Computable q :=
    habs.comp (hsub.comp Computable.fst)
  refine ⟨q, hq.computableIn, ?_⟩
  intro ij p
  have hd :
      ((q (ij, p) : ℚ) : ℝ) =
        dist (realPresentation.ι ij.1)
          (realPresentationOne.ι ij.2) := by
    have hreal :
        realPresentation.ι ij.1 = (ratOfCode ij.1 : ℝ) := by
      change (((Encodable.decode (α := ℚ) ij.1).getD 0 : ℚ) : ℝ) = _
      rw [← realPresentation_rational_decode]
    rw [hreal]
    change ((|ratOfCode ij.1 - qOne ij.2| : ℚ) : ℝ) =
      dist (ratOfCode ij.1 : ℝ) (qOne ij.2 : ℝ)
    simp only [Rat.cast_abs, Rat.cast_sub, Real.dist_eq]
  rw [hd, sub_self, abs_zero]
  change (0 : ℝ) < dyadicRadius p
  exact dyadicRadius_pos p

/-- The precision infimum of a one-coordinate Euclidean point
equals that of its pulled-back real rational presentation.
Lutz–Lutz (2018), Section 4. -/
private theorem realPresentationOne_precision
    (A : Set ℕ) (x : ℝ) (δ : ℝ) :
    precisionComplexity (euclideanPresentation 1) A
      (euclideanOne x) δ =
        precisionComplexity realPresentationOne A x δ := by
  unfold precisionComplexity
  apply iInf_congr
  intro i
  have hd :
      dist ((euclideanPresentation 1).ι i) (euclideanOne x) =
        dist (realPresentationOne.ι i) x := by
    calc
      dist ((euclideanPresentation 1).ι i) (euclideanOne x) =
          dist (euclideanOne (realPresentationOne.ι i))
            (euclideanOne x) := by rw [realPresentationOne_center]
      _ = dist (realPresentationOne.ι i) x :=
        euclideanOne_dist _ _
  rw [hd]

/-- Real-line and one-coordinate Euclidean point dimensions agree
for the pulled-back rational presentation.
Lutz–Lutz (2018), Section 4. -/
private theorem realPresentationOne_dimensions
    (A : Set ℕ) (x : ℝ) :
    staticPointDimensions (euclideanPresentation 1) A
        (euclideanOne x) =
      staticPointDimensions realPresentationOne A x := by
  have h :
      normalizedPrecisionComplexity (euclideanPresentation 1) A
        (euclideanOne x) =
          normalizedPrecisionComplexity realPresentationOne A x := by
    funext δ
    unfold normalizedPrecisionComplexity precisionComplexityNat
    rw [realPresentationOne_precision]
  unfold staticPointDimensions
  rw [h]

/-- The lower and upper effective point dimensions of a real
number agree with those of its one-coordinate Euclidean image.
Lutz–Lutz (2018), Section 4, presentation invariance. -/
theorem staticPointDimensions_real_euclideanOne
    (A : Set ℕ) (x : ℝ) :
    staticPointDimensions (euclideanPresentation 1) A (euclideanOne x) =
      staticPointDimensions realPresentation A x := by
  have hmixed := realPresentationOne_mixed_distances A
  have hlo :=
    presentation_change realPresentation realPresentationOne A hmixed x
  have hhi :=
    presentation_change_packing realPresentation realPresentationOne A hmixed x
  calc
    staticPointDimensions (euclideanPresentation 1) A (euclideanOne x) =
        staticPointDimensions realPresentationOne A x :=
      realPresentationOne_dimensions A x
    _ = staticPointDimensions realPresentation A x :=
      Prod.ext hlo.symm hhi.symm

/-- Relative to any oracle, almost every real number in [0,1]
has lower and upper point dimensions one when embedded as a
one-coordinate Euclidean point.
Lutz–Lutz (2018), Theorem 5, generic real parameters. -/
theorem euclideanOne_point_dimensions_ae (B : Set ℕ) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
      staticPointDimensions (euclideanPresentation 1) B (euclideanOne x) =
        ((1 : ℝ≥0∞), (1 : ℝ≥0∞)) := by
  filter_upwards [real_point_dimensions_ae B] with x hx
  rw [staticPointDimensions_real_euclideanOne]
  exact hx

/-- A computable natural-number bound by a binary exponential
is available at every precision. Lutz–Lutz (2018), Section 4. -/
private theorem nat_le_two_pow (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have hp : 0 < 2 ^ s := by positivity
    calc
      s + 1 ≤ 2 ^ s + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ (s + 1) := by
        rw [pow_succ]
        omega

/-- Multiplying all coordinates of a coded rational vector by
a fixed rational scalar is computable in the Primcodable
vector representation. Lutz–Lutz (2018), Section 4. -/
private def rationalVectorScaleCode
    (d : ℕ) (t : ℚ) (s : BitString) : BitString :=
  rationalEuclideanVectorCode d
    (fun j => t * rationalEuclideanVectorDecode d s j)

/-- Fixed rational scaling of a rational-vector code is
computable. Lutz–Lutz (2018), Section 4. -/
private theorem rationalVectorScaleCode_computable
    (d : ℕ) (t : ℚ) :
    Computable (rationalVectorScaleCode d t) := by
  have hdecode := rationalEuclideanVectorDecode_computable d
  have hcoord (j : Fin d) :
      Computable (fun s : BitString =>
        t * rationalEuclideanVectorDecode d s j) :=
    computable₂_ratMul.comp (Computable.const t)
      (Computable.fin_app.comp hdecode (Computable.const j))
  have hvec := computable_rational_coordinates
    (fun s : BitString => fun j : Fin d =>
      t * rationalEuclideanVectorDecode d s j) hcoord
  exact (rationalEuclideanVectorCode_computable d).comp hvec

/-- Rational scaling transfers a bounded-coordinate grid
description to a bounded-shell precision description with one
constant independent of the point and precision.
Lutz–Lutz (2018), Theorem 5, bounded rational approximations. -/
theorem euclideanPrecisionComplexity_linear_shell
    (A : Set ℕ) (d R : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (z : EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin d, |z j| ≤ (R : ℝ)) →
        ∀ r : ℕ,
          (precisionComplexityNat (euclideanPresentation d) A z
            (dyadicRadius r) : ℝ) + 1 ≤
              M * ((r : ℝ) + 2) := by
  obtain ⟨M₀, hM₀, hcube⟩ :=
    oracle_coarseGrid_complexity_linear_bounded A d
  let S : ℕ := R + 1
  let k : ℕ := S + 1
  have hS : (0 : ℝ) < (S : ℝ) := by
    dsimp [S]
    positivity
  have hS₀ : (S : ℝ) ≠ 0 := ne_of_gt hS
  obtain ⟨cscale, hscale⟩ :=
    oracle_output_map_le A
      (rationalVectorScaleCode d (S : ℚ))
      (rationalVectorScaleCode_computable d (S : ℚ))
  let M : ℝ :=
    M₀ * (((k + dyadicGridShift d + 1 : ℕ) : ℝ)) +
      (cscale : ℝ) + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, ?_⟩
  intro z hz r
  let w : EuclideanSpace ℝ (Fin d) := ((S : ℝ)⁻¹) • z
  have hwcoord (j : Fin d) : w j = z j / (S : ℝ) := by
    simp [w, div_eq_mul_inv, smul_eq_mul, mul_comm]
  have hw : ∀ j : Fin d, w j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    have hRle : (R : ℝ) ≤ (S : ℝ) := by
      dsimp [S]
      push_cast
      linarith
    have habs : |w j| ≤ 1 := by
      rw [hwcoord, abs_div, abs_of_pos hS]
      exact (div_le_iff₀ hS).mpr (by linarith [hz j, hRle])
    exact abs_le.mp habs
  let t : ℕ := r + k + dyadicGridShift d
  let p : Fin d → ℚ := realDyadicGrid w t
  let pScaled : Fin d → ℚ := fun j => (S : ℚ) * p j
  have hp : dist (rationalEuclideanPoint p) w <
      dyadicRadius (r + k) := by
    simpa only [p, t, Nat.add_assoc] using
      (Metric.mem_ball.mp (realDyadicGrid_mem_ball w (r + k)))
  have hscalePoint :
      rationalEuclideanPoint pScaled =
        (S : ℝ) • rationalEuclideanPoint p := by
    apply PiLp.ext
    intro j
    simp [pScaled, smul_eq_mul]
  have hzsmul : (S : ℝ) • w = z := by
    simp [w, smul_smul, hS₀]
  have hpownat : S ≤ 2 ^ S := nat_le_two_pow S
  have hpowreal : (S : ℝ) ≤ (2 : ℝ) ^ S := by
    exact_mod_cast hpownat
  have hpowstrict : (S : ℝ) < (2 : ℝ) ^ k := by
    dsimp [k]
    rw [pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    nlinarith
  have hunit : (S : ℝ) * dyadicRadius k < 1 := by
    change (S : ℝ) * ((2 : ℝ)⁻¹ ^ k) < 1
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity : 0 < (2 : ℝ) ^ k)).mpr hpowstrict
  have hradius :
      (S : ℝ) * dyadicRadius (r + k) < dyadicRadius r := by
    calc
      (S : ℝ) * dyadicRadius (r + k) =
          dyadicRadius r * ((S : ℝ) * dyadicRadius k) := by
            simp only [dyadicRadius, pow_add]
            ring
      _ < dyadicRadius r * 1 :=
        mul_lt_mul_of_pos_left hunit (dyadicRadius_pos r)
      _ = dyadicRadius r := mul_one _
  have hnear :
      dist (rationalEuclideanPoint pScaled) z < dyadicRadius r := by
    calc
      dist (rationalEuclideanPoint pScaled) z =
          dist ((S : ℝ) • rationalEuclideanPoint p)
            ((S : ℝ) • w) := by rw [hscalePoint, hzsmul]
      _ = (S : ℝ) * dist (rationalEuclideanPoint p) w := by
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hS]
      _ < (S : ℝ) * dyadicRadius (r + k) :=
        mul_lt_mul_of_pos_left hp hS
      _ < dyadicRadius r := hradius
  have hprecision :
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A
          (rationalEuclideanVectorCode d pScaled) : ℝ) := by
    exact_mod_cast
      (euclideanPrecisionComplexity_le_rationalVectorCode
        A d z r pScaled hnear)
  have hscaleNat :
      oracleComplexity A (rationalEuclideanVectorCode d pScaled) ≤
        oracleComplexity A (rationalEuclideanVectorCode d p) + cscale := by
    simpa [oracleComplexity, rationalVectorScaleCode,
      rationalEuclideanVectorDecode_code, pScaled] using
      hscale (rationalEuclideanVectorCode d p) []
  have hscaleReal :
      (oracleComplexity A (rationalEuclideanVectorCode d pScaled) : ℝ) ≤
        (oracleComplexity A (rationalEuclideanVectorCode d p) : ℝ) +
          (cscale : ℝ) := by
    exact_mod_cast hscaleNat
  have hgrid :
      (oracleComplexity A (rationalEuclideanVectorCode d p) : ℝ) + 1 ≤
        M₀ * ((t : ℝ) + 2) := hcube w hw t
  have hindex :
      (t : ℝ) + 2 ≤
        (((k + dyadicGridShift d + 1 : ℕ) : ℝ)) *
          ((r : ℝ) + 2) := by
    dsimp [t]
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hk : 0 ≤ ((k + dyadicGridShift d : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg hk hr]
  have hmul := mul_le_mul_of_nonneg_left hindex hM₀.le
  have hrone : 1 ≤ (r : ℝ) + 2 := by
    have hr := Nat.cast_nonneg (α := ℝ) r
    linarith
  have hconst :=
    mul_le_mul_of_nonneg_left hrone
      (show (0 : ℝ) ≤ (cscale : ℝ) + 1 by positivity)
  simp only [mul_one] at hconst
  dsimp [M]
  nlinarith [hprecision, hscaleReal, hgrid, hmul, hconst]

end Kolmogorov.PointToSet
