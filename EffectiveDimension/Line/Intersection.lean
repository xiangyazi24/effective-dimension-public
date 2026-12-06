/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable

/-!
# Intersections of lines

The exact geometry and stability of line intersections in slope/intercept
coordinates, together with computability of a rational intersection decoder.

Reference: N. Lutz and D. M. Stull, Bounding the dimension of points on a line,
Information and Computation 275 (2020), Section 3 and Appendix A, Observation A.5.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- The Euclidean distance between one-coordinate points is ordinary real
distance. See Lutz–Stull (2020), Appendix A, Observation A.5. -/
private theorem lineEuclideanOne_dist (x y : ℝ) :
    dist (euclideanOne x) (euclideanOne y) = dist x y := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

/-- Squared Euclidean distance between slope/intercept parameter points is
the sum of squared coordinate differences. See Lutz–Stull (2020),
Appendix A, Observation A.5. -/
theorem lineParameters_dist_sq (a b u v : ℝ) :
    dist (lineParameters a b) (lineParameters u v) ^ 2 =
      (a - u) ^ 2 + (b - v) ^ 2 := by
  calc
    dist (lineParameters a b) (lineParameters u v) ^ 2 =
        dist (euclideanOne a) (euclideanOne u) ^ 2 +
          dist (euclideanOne b) (euclideanOne v) ^ 2 := by
      simpa [lineParameters] using
        (euclideanAppend_dist_sq
          (euclideanOne a) (euclideanOne u)
          (euclideanOne b) (euclideanOne v))
    _ = (a - u) ^ 2 + (b - v) ^ 2 := by
      simp [lineEuclideanOne_dist, Real.dist_eq, sq_abs]

/-- Two distinct lines through a common point have different slopes,
intersection abscissa (v-b)/(a-u), and slope difference equal to the
parameter distance divided by sqrt(1+x²).
See Lutz–Stull (2020), Section 3.2, Lemma 7, and Appendix A, Observation A.5. -/
theorem line_intersection_geometry
    (a b u v x : ℝ)
    (hinc : u * x + v = a * x + b)
    (hneq : (u, v) ≠ (a, b)) :
    a ≠ u ∧
      x = (v - b) / (a - u) ∧
      |a - u| =
        dist (lineParameters a b) (lineParameters u v) /
          Real.sqrt (1 + x ^ 2) := by
  have hau : a ≠ u := by
    intro h
    subst u
    have hvb : v = b := by nlinarith [hinc]
    exact hneq (Prod.ext rfl hvb)
  have hmul : (a - u) * x = v - b := by
    nlinarith [hinc]
  have hx : x = (v - b) / (a - u) := by
    calc
      x = ((a - u) * x) / (a - u) := by
        field_simp [sub_ne_zero.mpr hau]
      _ = (v - b) / (a - u) := by rw [hmul]
  have hrel : b - v = -(a - u) * x := by
    nlinarith [hinc]
  have habsq : |a - u| ^ 2 = (a - u) ^ 2 :=
    sq_abs (a - u)
  have hsqrt2 : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hprod :
      (a - u) ^ 2 + (b - v) ^ 2 =
        (|a - u| * Real.sqrt (1 + x ^ 2)) ^ 2 := by
    calc
      (a - u) ^ 2 + (b - v) ^ 2 =
          (a - u) ^ 2 * (1 + x ^ 2) := by
        rw [hrel]
        ring
      _ = (|a - u| * Real.sqrt (1 + x ^ 2)) ^ 2 := by
        rw [mul_pow, habsq, hsqrt2]
  have hdistSq :
      dist (lineParameters a b) (lineParameters u v) ^ 2 =
        (|a - u| * Real.sqrt (1 + x ^ 2)) ^ 2 := by
    rw [lineParameters_dist_sq]
    exact hprod
  have hnonneg :
      0 ≤ |a - u| * Real.sqrt (1 + x ^ 2) :=
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hdist :
      dist (lineParameters a b) (lineParameters u v) =
        |a - u| * Real.sqrt (1 + x ^ 2) := by
    apply le_antisymm
    · exact (sq_le_sq₀ dist_nonneg hnonneg).mp (le_of_eq hdistSq)
    · exact (sq_le_sq₀ hnonneg dist_nonneg).mp
        (le_of_eq hdistSq.symm)
  have hsqrtpos : 0 < Real.sqrt (1 + x ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  have habs :
      |a - u| =
        dist (lineParameters a b) (lineParameters u v) /
          Real.sqrt (1 + x ^ 2) := by
    rw [hdist]
    field_simp [ne_of_gt hsqrtpos]
  exact ⟨hau, hx, habs⟩

/-- Perturbing all four line parameters by at most ε changes the
intersection abscissa by at most 2ε(1+|x|)/|a'-u'|, provided the
perturbed slopes are different. See Lutz–Stull (2020), Section 3.2,
the line-intersection perturbation estimate following Lemma 7. -/
theorem lineIntersection_perturbation_bound
    (a b u v x a' b' u' v' ε : ℝ)
    (hinc : u * x + v = a * x + b)
    (ha : |a' - a| ≤ ε)
    (hb : |b' - b| ≤ ε)
    (hu : |u' - u| ≤ ε)
    (hv : |v' - v| ≤ ε)
    (hden : a' ≠ u') :
    |(v' - b') / (a' - u') - x| ≤
      (2 * ε * (1 + |x|)) / |a' - u'| := by
  have hmul : (a - u) * x = v - b := by
    nlinarith [hinc]
  have herr :
      (v' - b') - (a' - u') * x =
        ((v' - v) - (b' - b)) + ((u' - u) - (a' - a)) * x := by
    nlinarith [hmul]
  have hfirst :
      |(v' - v) - (b' - b)| ≤ |v' - v| + |b' - b| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (v' - v) (-(b' - b)))
  have hsecond :
      |(u' - u) - (a' - a)| ≤ |u' - u| + |a' - a| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (u' - u) (-(a' - a)))
  have hfirstBound : |v' - v| + |b' - b| ≤ 2 * ε := by
    linarith
  have hsecondBound : |u' - u| + |a' - a| ≤ 2 * ε := by
    linarith
  have hnum :
      |(v' - b') - (a' - u') * x| ≤ 2 * ε * (1 + |x|) := by
    calc
      |(v' - b') - (a' - u') * x| =
          |((v' - v) - (b' - b)) +
            ((u' - u) - (a' - a)) * x| := by rw [herr]
      _ ≤ |(v' - v) - (b' - b)| +
            |((u' - u) - (a' - a)) * x| :=
          abs_add_le _ _
      _ = |(v' - v) - (b' - b)| +
            |(u' - u) - (a' - a)| * |x| := by rw [abs_mul]
      _ ≤ (|v' - v| + |b' - b|) +
            (|u' - u| + |a' - a|) * |x| := by
          exact add_le_add hfirst
            (mul_le_mul_of_nonneg_right hsecond (abs_nonneg x))
      _ ≤ 2 * ε + (2 * ε) * |x| :=
          add_le_add hfirstBound
            (mul_le_mul_of_nonneg_right hsecondBound (abs_nonneg x))
      _ = 2 * ε * (1 + |x|) := by ring
  have hquot :
      (v' - b') / (a' - u') - x =
        ((v' - b') - (a' - u') * x) / (a' - u') := by
    field_simp [sub_ne_zero.mpr hden]
  rw [hquot, abs_div]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg _)

/-- If the original slopes are separated by more than 2ε, perturbations
of size ε preserve distinct slopes and the denominator in the error
bound may be replaced by |a-u|-2ε.
See Lutz–Stull (2020), Section 3.2, line-intersection stability. -/
theorem lineIntersection_perturbation_separated
    (a b u v x a' b' u' v' ε : ℝ)
    (hinc : u * x + v = a * x + b)
    (ha : |a' - a| ≤ ε)
    (hb : |b' - b| ≤ ε)
    (hu : |u' - u| ≤ ε)
    (hv : |v' - v| ≤ ε)
    (hgap : 2 * ε < |a - u|) :
    |(v' - b') / (a' - u') - x| ≤
      (2 * ε * (1 + |x|)) / (|a - u| - 2 * ε) := by
  have hslope : a - u = (a - a') + (a' - u') + (u' - u) := by
    ring
  have htriangle :
      |a - u| ≤ |a - a'| + |a' - u'| + |u' - u| := by
    calc
      |a - u| = |(a - a') + (a' - u') + (u' - u)| := by
        rw [hslope]
      _ ≤ |(a - a') + (a' - u')| + |u' - u| :=
        abs_add_le _ _
      _ ≤ |a - a'| + |a' - u'| + |u' - u| := by
        linarith [abs_add_le (a - a') (a' - u')]
  have ha' : |a - a'| ≤ ε := by
    rw [abs_sub_comm a a']
    exact ha
  have hdenlower : |a - u| - 2 * ε ≤ |a' - u'| := by
    linarith [htriangle, ha', hu]
  have hminpos : 0 < |a - u| - 2 * ε := sub_pos.mpr hgap
  have hden : a' ≠ u' := by
    intro heq
    have hzero : |a' - u'| = 0 := by
      rw [heq]
      simp
    linarith
  have heps : 0 ≤ ε := (abs_nonneg _).trans ha
  have hnum : 0 ≤ 2 * ε * (1 + |x|) := by
    positivity
  calc
    |(v' - b') / (a' - u') - x| ≤
        (2 * ε * (1 + |x|)) / |a' - u'| :=
      lineIntersection_perturbation_bound
        a b u v x a' b' u' v' ε hinc ha hb hu hv hden
    _ ≤ (2 * ε * (1 + |x|)) / (|a - u| - 2 * ε) :=
      div_le_div_of_nonneg_left hnum hminpos hdenlower

/-- The rational intersection decoder, returning zero when its two
rational slopes agree. See Lutz–Stull (2020), Section 3.2, Lemma 7. -/
def lineIntersectionRational
    (a' b' u' v' : ℚ) : ℚ :=
  if a' = u' then 0 else (v' - b') / (a' - u')

/-- The numerator in the rational formula for the inverse of a rational
number, written using its numerator and denominator. See Lutz–Stull
(2020), Section 3.2, rational intersection decoding. -/
private def rationalInverseNumerator (q : ℚ) : ℤ :=
  (q.den : ℤ) * q.num

/-- A positive denominator for the rational formula for the inverse.
See Lutz–Stull (2020), Section 3.2, rational intersection decoding. -/
private def rationalInverseDenominator (q : ℚ) : ℕ :=
  max 1 (q.num.natAbs * q.num.natAbs)

/-- The inverse of a rational number is a quotient of a computable
integer numerator and a computable positive natural denominator.
See Lutz–Stull (2020), Section 3.2, rational intersection decoding. -/
private theorem rationalInverse_num_den (q : ℚ) :
    q⁻¹ =
      ((((q.den : ℤ) * q.num : ℤ) : ℚ) /
        ((max 1 (q.num.natAbs * q.num.natAbs) : ℕ) : ℚ)) := by
  by_cases hzero : q.num = 0
  · have hq : q = 0 := by
      calc
        q = (q.num : ℚ) / (q.den : ℚ) :=
          (Rat.num_div_den q).symm
        _ = 0 := by simp [hzero]
    simp [hq]
  · have habspos : 0 < q.num.natAbs :=
      Int.natAbs_pos.mpr hzero
    have hsqpos : 0 < q.num.natAbs * q.num.natAbs :=
      Nat.mul_pos habspos habspos
    have hmax :
        max 1 (q.num.natAbs * q.num.natAbs) =
          q.num.natAbs * q.num.natAbs :=
      max_eq_right (by omega)
    have hsquareInt :
        (((q.num.natAbs * q.num.natAbs : ℕ) : ℤ)) = q.num ^ 2 := by
      simpa only [pow_two, Int.natCast_mul] using (Int.natAbs_sq q.num)
    have hsquare :
        ((q.num.natAbs * q.num.natAbs : ℕ) : ℚ) =
          (q.num : ℚ) ^ 2 := by
      calc
        ((q.num.natAbs * q.num.natAbs : ℕ) : ℚ) =
            (((q.num.natAbs * q.num.natAbs : ℕ) : ℤ) : ℚ) := by
          norm_cast
        _ = ((q.num ^ 2 : ℤ) : ℚ) :=
          congrArg (fun z : ℤ => (z : ℚ)) hsquareInt
        _ = (q.num : ℚ) ^ 2 := by norm_cast
    have hnum : (q.num : ℚ) ≠ 0 := by
      exact_mod_cast hzero
    calc
      q⁻¹ = ((q.num : ℚ) / (q.den : ℚ))⁻¹ :=
        congrArg (fun z : ℚ => z⁻¹) (Rat.num_div_den q).symm
      _ = (q.den : ℚ) / (q.num : ℚ) := by
        exact inv_div _ _
      _ = (((q.den : ℤ) * q.num : ℤ) : ℚ) /
          ((max 1 (q.num.natAbs * q.num.natAbs) : ℕ) : ℚ) := by
            rw [hmax, hsquare]
            push_cast
            field_simp [hnum]

/-- The inverse of a rational number is computable by its numerator and
denominator. See Lutz–Stull (2020), Section 3.2, rational intersection decoding. -/
private theorem rationalInverse_computable :
    Computable (fun q : ℚ => q⁻¹) := by
  have hNum : Computable (fun q : ℚ => q.num) :=
    Kolmogorov.computable_ratNum
  have hDen : Computable (fun q : ℚ => q.den) :=
    Kolmogorov.computable_ratDen
  have hDenInt : Computable (fun q : ℚ => (q.den : ℤ)) :=
    Kolmogorov.ComputableReals.primrec_natCastInt.to_comp.comp hDen
  have hNumerator : Computable rationalInverseNumerator := by
    unfold rationalInverseNumerator
    exact Computable₂.comp Kolmogorov.primrec_intMul.to_comp hDenInt hNum
  have hAbs : Computable (fun q : ℚ => q.num.natAbs) :=
    Kolmogorov.ComputableReals.primrec_intNatAbs.to_comp.comp hNum
  have hSquare : Computable (fun q : ℚ => q.num.natAbs * q.num.natAbs) :=
    Computable₂.comp Primrec.nat_mul.to_comp hAbs hAbs
  have hMax : Computable (fun n : ℕ => max 1 n) :=
    (Primrec.nat_max.comp (Primrec.const 1) Primrec.id).to_comp
  have hDenominator : Computable rationalInverseDenominator := by
    unfold rationalInverseDenominator
    exact hMax.comp hSquare
  exact Kolmogorov.computable_of_num_den
    (f := fun q : ℚ => q⁻¹)
    (N := rationalInverseNumerator)
    (D := rationalInverseDenominator)
    hNumerator hDenominator
    (fun q => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    rationalInverse_num_den


/-- The rational intersection formula written with a Boolean equality test
and rational inversion. See Lutz–Stull (2020), Section 3.2, Lemma 7. -/
private def lineIntersectionRationalBranch
    (z : (ℚ × ℚ) × (ℚ × ℚ)) : ℚ :=
  bif decide (z.1.1 = z.2.1) then 0 else
    (z.2.2 - z.1.2) * (z.1.1 - z.2.1)⁻¹

/-- The Boolean branch formula agrees with the rational intersection
decoder, including the coincident-slope case.
See Lutz–Stull (2020), Section 3.2, Lemma 7. -/
private theorem lineIntersectionRationalBranch_spec
    (z : (ℚ × ℚ) × (ℚ × ℚ)) :
    lineIntersectionRationalBranch z =
      lineIntersectionRational z.1.1 z.1.2 z.2.1 z.2.2 := by
  unfold lineIntersectionRationalBranch lineIntersectionRational
  by_cases heq : z.1.1 = z.2.1
  · rw [decide_eq_true heq, ite_eq_left heq]
    rfl
  · rw [decide_eq_false heq, ite_eq_right heq, div_eq_mul_inv]
    rfl

private theorem slopeDifference_computable :
    Computable (fun z : (ℚ × ℚ) × (ℚ × ℚ) => z.1.1 - z.2.1) :=
  Computable₂.comp Kolmogorov.computable₂_ratSub
    (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)

private theorem ordinateDifference_computable :
    Computable (fun z : (ℚ × ℚ) × (ℚ × ℚ) => z.2.2 - z.1.2) :=
  Computable₂.comp Kolmogorov.computable₂_ratSub
    (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst)

private theorem slopeInverse_computable :
    Computable (fun z : (ℚ × ℚ) × (ℚ × ℚ) => (z.1.1 - z.2.1)⁻¹) :=
  Computable.comp rationalInverse_computable slopeDifference_computable

private theorem intersectionQuotient_computable :
    Computable (fun z : (ℚ × ℚ) × (ℚ × ℚ) =>
      (z.2.2 - z.1.2) * (z.1.1 - z.2.1)⁻¹) :=
  Computable₂.comp Kolmogorov.computable₂_ratMul
    ordinateDifference_computable slopeInverse_computable

private theorem slopeEquality_computable :
    Computable (fun z : (ℚ × ℚ) × (ℚ × ℚ) => decide (z.1.1 = z.2.1)) := by
  have hpair : Computable (fun z : (ℚ × ℚ) × (ℚ × ℚ) => (z.1.1, z.2.1)) :=
    (Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)
  have heq : Computable (fun q : ℚ × ℚ => decide (q.1 = q.2)) :=
    (PrimrecRel.decide (Primrec.eq (α := ℚ))).to_comp
  have h := heq.comp hpair
  exact h

private theorem lineIntersectionRationalBranch_computable :
    Computable lineIntersectionRationalBranch := by
  have h := Computable.cond slopeEquality_computable
    (Computable.const (0 : ℚ)) intersectionQuotient_computable
  exact h

/-- The rational intersection decoder is computable on the ordered pair
of line-parameter pairs ((a',b'),(u',v')), including coincident slopes.
See Lutz–Stull (2020), Section 3.2, Lemma 7. -/
theorem lineIntersectionRational_computable :
    Computable
      (fun z : (ℚ × ℚ) × (ℚ × ℚ) =>
        lineIntersectionRational z.1.1 z.1.2 z.2.1 z.2.2) :=
  lineIntersectionRationalBranch_computable.of_eq
    lineIntersectionRationalBranch_spec

end Kolmogorov.PointToSet
