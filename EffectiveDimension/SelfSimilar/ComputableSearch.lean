/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ComputableSets
import KolmogorovMathlib.Interface.ComputableReals
import Mathlib.Computability.Primrec.List
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Effective searches in nonempty closed Euclidean domains
A computable distance function supplies rational upper certificates for
membership in arbitrarily small neighborhoods. The rational ideal sequence,
a metric-name computation, and totalized searches determine a fast Cauchy
sequence approaching the domain. The distance-to-domain invariant is proved
outside the structural recursion, so it is not an input to the recursion.
Lutz--Mayordomo, Observation 2.1 and Section 5.
-/
namespace Kolmogorov.PointToSet
open Filter Metric Set
open scoped Topology Computability BigOperators
noncomputable section
/-- Empty-oracle computability reduces to ordinary computability.
Lutz--Mayordomo, Section 2, absolute representations. -/
theorem computable_of_computableIn_empty
    {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : ComputableIn {charOracle (∅ : Set ℕ)} f) :
    Computable f := by
  have hzero : Partrec (charOracle (∅ : Set ℕ)) := by
    have h : Computable (fun _ : ℕ => (0 : ℕ)) := Computable.const 0
    have heq : charOracle (∅ : Set ℕ) =
        ((fun _ : ℕ => Part.some 0) : ℕ →. ℕ) := by
      funext m
      simp [charOracle]
    rw [heq]
    exact h.partrec
  apply hf.partrec_of_oracle
  intro g hg
  have heq : g = charOracle (∅ : Set ℕ) := Set.mem_singleton_iff.mp hg
  rw [heq]
  exact hzero
/-- Rational dyadic radii used in the distance certificates.
Lutz--Mayordomo, Section 2. -/
def halfPowQ (p : ℕ) : ℚ := (2 : ℚ)⁻¹ ^ p
/-- Rational dyadic radii can be computed uniformly in their exponent.
Lutz--Mayordomo, Section 2. -/
theorem halfPowQ_computable : Computable halfPowQ := by
  have hc := ComputableReals.computable_invSucc.comp
    ((Primrec.nat_sub.comp primrec_two_pow_aux (Primrec.const 1)).to_comp)
  refine hc.of_eq fun p => ?_
  have hpos : 0 < (2 : ℕ) ^ p := by positivity
  have heq : ((2 ^ p - 1 : ℕ) : ℚ) + 1 = (2 : ℚ) ^ p := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  change 1 / (((2 ^ p - 1 : ℕ) : ℚ) + 1) = halfPowQ p
  rw [heq, one_div]
  simp only [halfPowQ, inv_pow]
/-- Rational and real dyadic scales coincide under coercion.
Lutz--Mayordomo, Section 2. -/
theorem halfPowQ_cast (p : ℕ) :
    ((halfPowQ p : ℚ) : ℝ) = dyadicRadius p := by
  simp [halfPowQ, dyadicRadius]
/-- The rational vector decoded at the corresponding Euclidean ideal index.
Lutz--Mayordomo, Observation 2.1. -/
def euclideanIdealVector (n i : ℕ) : Fin n → ℚ :=
  (@Encodable.decode (Fin n → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
/-- Decoding Euclidean ideal vectors is computable.
Lutz--Mayordomo, Observation 2.1. -/
theorem euclideanIdealVector_computable (n : ℕ) :
    Computable (euclideanIdealVector n) := by
  exact Computable.option_getD Computable.decode (Computable.const 0)
/-- A decoded rational vector has the expected Euclidean center.
Lutz--Mayordomo, Observation 2.1. -/
theorem euclideanIdealVector_center (n i : ℕ) :
    (euclideanPresentation n).ι i =
      rationalEuclideanPoint (euclideanIdealVector n i) := by
  rfl
private def finTail {n : ℕ} (q : Fin (n + 1) → ℚ) : Fin n → ℚ :=
  fun i => q i.succ
private theorem finTail_computable (n : ℕ) :
    Computable (@finTail n) := by
  apply Primrec.to_comp
  rw [Primrec.fin_curry]
  exact Primrec.fin_app.comp Primrec.fst
    ((Primrec.dom_finite (fun i : Fin n => i.succ)).comp Primrec.snd)
private def rationalSquaredDistance :
    {n : ℕ} → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, q, r =>
      (q 0 - r 0) * (q 0 - r 0) +
        rationalSquaredDistance (finTail q) (finTail r)

private theorem rationalSquaredDistance_computable (n : ℕ) :
    Computable (fun qr : (Fin n → ℚ) × (Fin n → ℚ) =>
      rationalSquaredDistance qr.1 qr.2) := by
  induction n with
  | zero =>
      exact (Computable.const (0 : ℚ)).of_eq fun qr => by
        simp [rationalSquaredDistance]
  | succ n ih =>
      have hf : Computable
          (fun qr : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            qr.1) := Computable.fst
      have hg : Computable
          (fun qr : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            qr.2) := Computable.snd
      have hz : Computable
          (fun _ : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            (0 : Fin (n + 1))) := Computable.const 0
      have hq := Primrec.fin_app.to_comp.comp hf hz
      have hr := Primrec.fin_app.to_comp.comp hg hz
      have htq := (finTail_computable n).comp hf
      have htr := (finTail_computable n).comp hg
      have hdiff := computable₂_ratSub.comp hq hr
      have hsq := computable₂_ratMul.comp hdiff hdiff
      have htail := ih.comp (htq.pair htr)
      have h := computable₂_ratAdd.comp hsq htail
      exact h.of_eq fun qr => by
        simp only [rationalSquaredDistance]
        rfl
private theorem rationalSquaredDistance_cast {n : ℕ}
    (q r : Fin n → ℚ) :
    ((rationalSquaredDistance q r : ℚ) : ℝ) =
      ∑ i : Fin n, ((q i : ℝ) - (r i : ℝ)) ^ 2 := by
  induction n with
  | zero => simp [rationalSquaredDistance]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [rationalSquaredDistance, Rat.cast_add, Rat.cast_mul,
        Rat.cast_sub]
      rw [ih (finTail q) (finTail r)]
      simp only [finTail]
      ring
private theorem rationalSquaredDistance_nonneg {n : ℕ}
    (q r : Fin n → ℚ) : 0 ≤ rationalSquaredDistance q r := by
  have h : (0 : ℝ) ≤ ((rationalSquaredDistance q r : ℚ) : ℝ) := by
    rw [rationalSquaredDistance_cast]
    positivity
  exact_mod_cast h
private def rationalSqrtGridTest (qp : ℚ × ℕ) (k : ℕ) : Bool :=
  decide (max qp.1 0 ≤
    (((k : ℕ) : ℚ) * halfPowQ qp.2) *
      (((k : ℕ) : ℚ) * halfPowQ qp.2))

private theorem rationalSqrtGridTest_computable :
    Computable₂ rationalSqrtGridTest := by
  have hpair : Computable (fun z : (ℚ × ℕ) × ℕ => z.1) :=
    Computable.fst
  have hcode : Computable (fun z : (ℚ × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hq : Computable (fun qp : ℚ × ℕ => qp.1) :=
    Computable.fst
  have hp : Computable (fun qp : ℚ × ℕ => qp.2) :=
    Computable.snd
  have hleft := ComputableReals.primrec_ratMax.to_comp.comp
    (hq.comp hpair) (Computable.const (0 : ℚ))
  have hk := computable_nat_to_rat.comp hcode
  have hdelta := halfPowQ_computable.comp (hp.comp hpair)
  have hprod := computable₂_ratMul.comp hk hdelta
  have hsq := computable₂_ratMul.comp hprod hprod
  have h := ComputableReals.primrec_ratLe.decide.to_comp.comp hleft hsq
  exact h.to₂
private theorem rationalSqrtGridTest_exists (q : ℚ) (p : ℕ) :
    ∃ k, rationalSqrtGridTest (q, p) k = true := by
  have hδ : 0 < dyadicRadius p := dyadicRadius_pos p
  obtain ⟨k, hk⟩ :=
    exists_nat_gt (Real.sqrt (max (q : ℝ) 0) / dyadicRadius p)
  have hk' : Real.sqrt (max (q : ℝ) 0) <
      (k : ℝ) * dyadicRadius p := (div_lt_iff₀ hδ).mp hk
  have hsqrt : 0 ≤ Real.sqrt (max (q : ℝ) 0) := Real.sqrt_nonneg _
  have hsq : max (q : ℝ) 0 ≤ ((k : ℝ) * dyadicRadius p) ^ 2 := by
    rw [← Real.sq_sqrt (le_max_right _ _)]
    nlinarith
  have hrat : max q 0 ≤
      (((k : ℕ) : ℚ) * halfPowQ p) *
        (((k : ℕ) : ℚ) * halfPowQ p) := by
    have hcast :
        (((max q 0 : ℚ) : ℝ) ≤
          (((((k : ℕ) : ℚ) * halfPowQ p) *
            (((k : ℕ) : ℚ) * halfPowQ p) : ℚ) : ℝ)) := by
      simpa only [Rat.cast_max, Rat.cast_zero, Rat.cast_mul,
        Rat.cast_natCast, halfPowQ_cast, pow_two] using hsq
    exact_mod_cast hcast
  exact ⟨k, by simp [rationalSqrtGridTest, hrat]⟩
private noncomputable def rationalSqrtIndex (qp : ℚ × ℕ) : ℕ :=
  Nat.find (rationalSqrtGridTest_exists qp.1 qp.2)
private theorem rationalSqrtIndex_computable :
    Computable rationalSqrtIndex := by
  have hg : Computable₂ (fun (_ : ℚ × ℕ) (k : ℕ) => k) :=
    (Computable.snd :
      Computable (fun z : (ℚ × ℕ) × ℕ => z.2)).to₂
  apply ComputableReals.computable_rfind rationalSqrtGridTest_computable hg
  intro qp
  refine ⟨rationalSqrtIndex qp, ?_, ?_, rfl⟩
  · exact Nat.find_spec (rationalSqrtGridTest_exists qp.1 qp.2)
  · intro m hm
    have hmin := Nat.find_min
      (rationalSqrtGridTest_exists qp.1 qp.2) hm
    cases hval : rationalSqrtGridTest qp m with
    | false => rfl
    | true => exact False.elim (hmin hval)
private def rationalSqrtApprox (qp : ℚ × ℕ) : ℚ :=
  ((rationalSqrtIndex qp : ℕ) : ℚ) * halfPowQ qp.2
private theorem rationalSqrtApprox_computable :
    Computable rationalSqrtApprox := by
  have hk := computable_nat_to_rat.comp rationalSqrtIndex_computable
  have hsecond : Computable (fun z : ℚ × ℕ => z.2) :=
    Computable.snd
  have hp := halfPowQ_computable.comp hsecond
  have h := computable₂_ratMul.comp hk hp
  exact h.of_eq fun _ => rfl
private theorem rationalSqrtApprox_error (q : ℚ) (hq : 0 ≤ q) (p : ℕ) :
    |(rationalSqrtApprox (q, p) : ℝ) - Real.sqrt (q : ℝ)| <
      dyadicRadius p := by
  let k := rationalSqrtIndex (q, p)
  have htest : rationalSqrtGridTest (q, p) k = true := by
    dsimp only [k, rationalSqrtIndex]
    exact Nat.find_spec (rationalSqrtGridTest_exists q p)
  have hupperQ : q ≤
      (((k : ℕ) : ℚ) * halfPowQ p) *
        (((k : ℕ) : ℚ) * halfPowQ p) := by
    simpa only [rationalSqrtGridTest, decide_eq_true_eq,
      max_eq_left hq] using htest
  have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hupperSq : (q : ℝ) ≤ ((k : ℝ) * dyadicRadius p) ^ 2 := by
    have h : (q : ℝ) ≤
        ((k : ℝ) * dyadicRadius p) *
          ((k : ℝ) * dyadicRadius p) := by
      have hcast : (q : ℝ) ≤
          (((((k : ℕ) : ℚ) * halfPowQ p) *
            (((k : ℕ) : ℚ) * halfPowQ p) : ℚ) : ℝ) := by
        exact_mod_cast hupperQ
      simpa only [Rat.cast_mul, Rat.cast_natCast, halfPowQ_cast] using hcast
    nlinarith
  have hupper : Real.sqrt (q : ℝ) ≤
      (k : ℝ) * dyadicRadius p := by
    have hnonneg : (0 : ℝ) ≤ (k : ℝ) * dyadicRadius p :=
      mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))
        (le_of_lt (dyadicRadius_pos p))
    nlinarith [Real.sq_sqrt hqr, Real.sqrt_nonneg (q : ℝ)]
  by_cases hk : k = 0
  · have hqzero : q = 0 := by
      have hz : q ≤ 0 := by simpa only [hk, Nat.cast_zero, zero_mul] using hupperQ
      exact le_antisymm hz hq
    change |((((k : ℕ) : ℚ) * halfPowQ p : ℚ) : ℝ) -
      Real.sqrt (q : ℝ)| < dyadicRadius p
    simp [hk, hqzero, dyadicRadius_pos]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hfail : rationalSqrtGridTest (q, p) j = false := by
      have hjlt : j < rationalSqrtIndex (q, p) := by
        simp [k, hj]
      have hmin := Nat.find_min (rationalSqrtGridTest_exists q p) hjlt
      cases hval : rationalSqrtGridTest (q, p) j with
      | false => rfl
      | true => exact False.elim (hmin hval)
    have hlowerQ :
        (((j : ℕ) : ℚ) * halfPowQ p) *
          (((j : ℕ) : ℚ) * halfPowQ p) < q := by
      have hh : ¬ max q 0 ≤
          (((j : ℕ) : ℚ) * halfPowQ p) *
            (((j : ℕ) : ℚ) * halfPowQ p) := by
        intro hv
        have ht : rationalSqrtGridTest (q, p) j = true := by
          simp [rationalSqrtGridTest, hv]
        simp [ht] at hfail
      simpa only [max_eq_left hq, not_le] using hh
    have hlowerSq : ((j : ℝ) * dyadicRadius p) ^ 2 < (q : ℝ) := by
      have h : ((j : ℝ) * dyadicRadius p) *
          ((j : ℝ) * dyadicRadius p) < (q : ℝ) := by
        have hcast :
            (((((j : ℕ) : ℚ) * halfPowQ p) *
              (((j : ℕ) : ℚ) * halfPowQ p) : ℚ) : ℝ) < (q : ℝ) := by
          exact_mod_cast hlowerQ
        simpa only [Rat.cast_mul, Rat.cast_natCast, halfPowQ_cast] using hcast
      nlinarith
    have hlower : (j : ℝ) * dyadicRadius p <
        Real.sqrt (q : ℝ) := by
      have hjnonneg : (0 : ℝ) ≤ (j : ℝ) * dyadicRadius p :=
        mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))
          (le_of_lt (dyadicRadius_pos p))
      nlinarith [Real.sq_sqrt hqr, Real.sqrt_nonneg (q : ℝ)]
    change |((((k : ℕ) : ℚ) * halfPowQ p : ℚ) : ℝ) -
      Real.sqrt (q : ℝ)| < dyadicRadius p
    have hcast :
        (((((k : ℕ) : ℚ) * halfPowQ p : ℚ) : ℝ)) =
          (k : ℝ) * dyadicRadius p := by
      simp only [Rat.cast_mul, Rat.cast_natCast, halfPowQ_cast]
    rw [hcast, abs_of_nonneg (sub_nonneg.mpr hupper)]
    have heq : (k : ℝ) * dyadicRadius p =
        (j : ℝ) * dyadicRadius p + dyadicRadius p := by
      rw [hj]
      push_cast
      ring
    rw [heq]
    linarith
/-- Uniform rational metric approximations for the rational Euclidean presentation.
Lutz--Mayordomo, Section 2, Euclidean metric. -/
structure EuclideanMetricName (n : ℕ) where
  approx : (ℕ × ℕ) × ℕ → ℚ
  approx_computable : Computable approx
  approx_spec : ∀ ij p,
    |(approx (ij, p) : ℝ) -
      dist ((euclideanPresentation n).ι ij.1)
        ((euclideanPresentation n).ι ij.2)| < dyadicRadius p
/-- A computable metric name obtained by approximating the Euclidean norm.
Lutz--Mayordomo, Section 2, Euclidean metric. -/
noncomputable def euclideanMetricName (n : ℕ) : EuclideanMetricName n where
  approx z := rationalSqrtApprox
    (rationalSquaredDistance
      (euclideanIdealVector n z.1.1)
      (euclideanIdealVector n z.1.2), z.2)
  approx_computable := by
    have hpair : Computable (fun z : (ℕ × ℕ) × ℕ => z.1) :=
      Computable.fst
    have hfirst : Computable (fun ij : ℕ × ℕ => ij.1) :=
      Computable.fst
    have hsecond : Computable (fun ij : ℕ × ℕ => ij.2) :=
      Computable.snd
    have hprecision : Computable (fun z : (ℕ × ℕ) × ℕ => z.2) :=
      Computable.snd
    have hl := (euclideanIdealVector_computable n).comp (hfirst.comp hpair)
    have hr := (euclideanIdealVector_computable n).comp (hsecond.comp hpair)
    have hs := (rationalSquaredDistance_computable n).comp (hl.pair hr)
    have h := rationalSqrtApprox_computable.comp (hs.pair hprecision)
    exact h.of_eq fun _ => rfl
  approx_spec := by
    intro ij p
    have hnonneg := rationalSquaredDistance_nonneg
      (euclideanIdealVector n ij.1) (euclideanIdealVector n ij.2)
    have hsqrt := rationalSqrtApprox_error
      (rationalSquaredDistance
        (euclideanIdealVector n ij.1)
        (euclideanIdealVector n ij.2)) hnonneg p
    have heq :
        Real.sqrt
            ((rationalSquaredDistance
              (euclideanIdealVector n ij.1)
              (euclideanIdealVector n ij.2) : ℚ) : ℝ) =
          dist ((euclideanPresentation n).ι ij.1)
            ((euclideanPresentation n).ι ij.2) := by
      rw [euclideanIdealVector_center, euclideanIdealVector_center,
        EuclideanSpace.dist_eq, rationalSquaredDistance_cast]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp only [rationalEuclideanPoint_apply, Real.dist_eq]
      rw [sq_abs]
    rwa [heq] at hsqrt
/-- Uniform rational approximations to distance from a nonempty closed set.
Lutz--Mayordomo, Observation 2.1. -/
structure ClosedDistanceName (n : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin n))) where
  approx : ℕ × ℕ → ℚ
  approx_computable : Computable approx
  approx_spec : ∀ i p,
    |(approx (i, p) : ℝ) -
      Metric.infDist ((euclideanPresentation n).ι i) D| < dyadicRadius p
/-- A computable Euclidean closed set supplies a closed-distance name.
Lutz--Mayordomo, Observation 2.1. -/
theorem closedDistanceName_exists {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ComputableEuclideanClosedSet n D) :
    Nonempty (ClosedDistanceName n D) := by
  obtain ⟨q, hq, hqerr⟩ := hD.2
  exact ⟨⟨q, computable_of_computableIn_empty hq, hqerr⟩⟩
private theorem exists_upper_certificate (x r : ℝ) (q : ℕ → ℚ)
    (hq : ∀ p, |(q p : ℝ) - x| < dyadicRadius p)
    (hxr : x < r) :
    ∃ p, (q p : ℝ) + dyadicRadius p < r := by
  obtain ⟨p, hp⟩ :=
    exists_dyadicRadius_lt (show 0 < (r - x) / 2 by linarith)
  refine ⟨p, ?_⟩
  have herr := (abs_lt.mp (hq p)).2
  linarith
private theorem exists_lower_certificate (x r : ℝ) (q : ℕ → ℚ)
    (hq : ∀ p, |(q p : ℝ) - x| < dyadicRadius p)
    (hrx : r < x) :
    ∃ p, r < (q p : ℝ) - dyadicRadius p := by
  obtain ⟨p, hp⟩ :=
    exists_dyadicRadius_lt (show 0 < (x - r) / 2 by linarith)
  refine ⟨p, ?_⟩
  have herr := (abs_lt.mp (hq p)).1
  linarith
/-- The coded candidate ideal point. Lutz--Mayordomo, Section 5. -/
def searchCandidate (code : ℕ) : ℕ := (Nat.unpair code).1
/-- The distance certificate precision of a search code. Lutz--Mayordomo, Section 5. -/
def searchDistancePrecision (code : ℕ) : ℕ :=
  (Nat.unpair (Nat.unpair code).2).1
/-- The metric certificate precision of a search code. Lutz--Mayordomo, Section 5. -/
def searchMetricPrecision (code : ℕ) : ℕ :=
  (Nat.unpair (Nat.unpair code).2).2
/-- The dyadic proximity radius. Lutz--Mayordomo, Section 5. -/
def nearRadiusQ (p s : ℕ) : ℚ := halfPowQ (p + s + 10)
/-- The dyadic successor radius. Lutz--Mayordomo, Section 5. -/
def stepRadiusQ (p s : ℕ) : ℚ := halfPowQ (p + s + 3)
/-- A certified rational upper bound on distance to the domain. Lutz--Mayordomo, Section 5. -/
def initialUpperQ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (a p : ℕ) : ℚ :=
  max 0 (H.approx (a, p + 6)) + halfPowQ (p + 6)
/-- The radius for the first rational search. Lutz--Mayordomo, Section 5. -/
def initialRadiusQ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (a p : ℕ) : ℚ :=
  initialUpperQ H a p + halfPowQ (p + 3)
/-- The first-step rational distance certificate. Lutz--Mayordomo, Section 5. -/
def initialSearchTest {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (ap : ℕ × ℕ) (code : ℕ) : Bool :=
  decide
      (H.approx (searchCandidate code, searchDistancePrecision code) +
          halfPowQ (searchDistancePrecision code) < nearRadiusQ ap.2 0) &&
    decide
      (M.approx ((ap.1, searchCandidate code), searchMetricPrecision code) +
          halfPowQ (searchMetricPrecision code) < initialRadiusQ H ap.1 ap.2)
/-- The successor rational distance certificate. Lutz--Mayordomo, Section 5. -/
def stepSearchTest {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (psr : ℕ × ℕ × ℕ) (code : ℕ) : Bool :=
  decide
      (H.approx (searchCandidate code, searchDistancePrecision code) +
          halfPowQ (searchDistancePrecision code) <
            nearRadiusQ psr.1 (psr.2.1 + 1)) &&
    decide
      (M.approx ((psr.2.2, searchCandidate code), searchMetricPrecision code) +
          halfPowQ (searchMetricPrecision code) <
            stepRadiusQ psr.1 psr.2.1)

private theorem initialSearchTest_computable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n) :
    Computable₂ (initialSearchTest H M) := by
  have hpair : Computable (fun z : (ℕ × ℕ) × ℕ => z.1) :=
    Computable.fst
  have hcode : Computable (fun z : (ℕ × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hfst : Computable (fun x : ℕ × ℕ => x.1) :=
    Computable.fst
  have hsnd : Computable (fun x : ℕ × ℕ => x.2) :=
    Computable.snd
  have ha := hfst.comp hpair
  have hp := hsnd.comp hpair
  have hencoded := (Computable.unpair : Computable Nat.unpair).comp hcode
  have hi := hfst.comp hencoded
  have htail := hsnd.comp hencoded
  have hprecisions := (Computable.unpair : Computable Nat.unpair).comp htail
  have hdp := hfst.comp hprecisions
  have hmp := hsnd.comp hprecisions
  have hd := H.approx_computable.comp (hi.pair hdp)
  have hm := M.approx_computable.comp ((ha.pair hi).pair hmp)
  have hde := halfPowQ_computable.comp hdp
  have hme := halfPowQ_computable.comp hmp
  have hp6 := Computable₂.comp Primrec.nat_add.to_comp hp
    (Computable.const 6)
  have hp3 := Computable₂.comp Primrec.nat_add.to_comp hp
    (Computable.const 3)
  have hp10 := Computable₂.comp Primrec.nat_add.to_comp hp
    (Computable.const 10)
  have hnear := halfPowQ_computable.comp hp10
  have hq := H.approx_computable.comp (ha.pair hp6)
  have hmax := ComputableReals.primrec_ratMax.to_comp.comp
    (Computable.const (0 : ℚ)) hq
  have hu := computable₂_ratAdd.comp hmax
    (halfPowQ_computable.comp hp6)
  have hr := computable₂_ratAdd.comp hu
    (halfPowQ_computable.comp hp3)
  have hlt := ComputableReals.primrec_ratLt.decide.to_comp
  have hl := hlt.comp (computable₂_ratAdd.comp hd hde) hnear
  have hh := hlt.comp (computable₂_ratAdd.comp hm hme) hr
  have hand := (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp
  have h := hand.comp hl hh
  exact h.to₂

private theorem stepSearchTest_computable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n) :
    Computable₂ (stepSearchTest H M) := by
  have hpair : Computable (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1) :=
    Computable.fst
  have hcode : Computable (fun z : (ℕ × ℕ × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hfst : Computable (fun x : ℕ × ℕ => x.1) :=
    Computable.fst
  have hsnd : Computable (fun x : ℕ × ℕ => x.2) :=
    Computable.snd
  have hparamFirst : Computable (fun x : ℕ × ℕ × ℕ => x.1) :=
    Computable.fst
  have hparamRest : Computable (fun x : ℕ × ℕ × ℕ => x.2) :=
    Computable.snd
  have hp := hparamFirst.comp hpair
  have hrest := hparamRest.comp hpair
  have hs := hfst.comp hrest
  have hprevious := hsnd.comp hrest
  have hencoded := (Computable.unpair : Computable Nat.unpair).comp hcode
  have hi := hfst.comp hencoded
  have htail := hsnd.comp hencoded
  have hprecisions := (Computable.unpair : Computable Nat.unpair).comp htail
  have hdp := hfst.comp hprecisions
  have hmp := hsnd.comp hprecisions
  have hd := H.approx_computable.comp (hi.pair hdp)
  have hm := M.approx_computable.comp ((hprevious.pair hi).pair hmp)
  have hde := halfPowQ_computable.comp hdp
  have hme := halfPowQ_computable.comp hmp
  have hps := Computable₂.comp Primrec.nat_add.to_comp hp
    (Computable.succ.comp hs)
  have hps' := Computable₂.comp Primrec.nat_add.to_comp hp hs
  have hnearIndex := Computable₂.comp Primrec.nat_add.to_comp hps
    (Computable.const 10)
  have hstepIndex := Computable₂.comp Primrec.nat_add.to_comp hps'
    (Computable.const 3)
  have hnear := halfPowQ_computable.comp hnearIndex
  have hstep := halfPowQ_computable.comp hstepIndex
  have hlt := ComputableReals.primrec_ratLt.decide.to_comp
  have hl := hlt.comp (computable₂_ratAdd.comp hd hde) hnear
  have hr := hlt.comp (computable₂_ratAdd.comp hm hme) hstep
  have hand := (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp
  have h := hand.comp hl hr
  exact h.to₂
/-- Existence of a first rational search witness. Lutz--Mayordomo, Section 5. -/
theorem initialSearchTest_exists {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) :
    ∃ code, initialSearchTest H M ap code = true := by
  have herr := H.approx_spec ap.1 (ap.2 + 6)
  have hupper : Metric.infDist ((euclideanPresentation n).ι ap.1) D <
      ((initialUpperQ H ap.1 ap.2 : ℚ) : ℝ) := by
    have hlow := (abs_lt.mp herr).1
    have hmax : (H.approx (ap.1, ap.2 + 6) : ℝ) ≤
        max (0 : ℝ) (H.approx (ap.1, ap.2 + 6) : ℝ) :=
      le_max_right _ _
    have h : Metric.infDist ((euclideanPresentation n).ι ap.1) D <
        max (0 : ℝ) (H.approx (ap.1, ap.2 + 6) : ℝ) +
          dyadicRadius (ap.2 + 6) := by linarith
    simpa [initialUpperQ, Rat.cast_add, Rat.cast_max, halfPowQ_cast]
      using h
  obtain ⟨y, hyD, hcy⟩ := (Metric.infDist_lt_iff hne).mp hupper
  have hnear : 0 < dyadicRadius (ap.2 + 10) := dyadicRadius_pos _
  have hroom : 0 < ((initialRadiusQ H ap.1 ap.2 : ℚ) : ℝ) -
      dist ((euclideanPresentation n).ι ap.1) y := by
    simp only [initialRadiusQ, Rat.cast_add, halfPowQ_cast]
    linarith [dyadicRadius_pos (ap.2 + 3)]
  obtain ⟨s, hs⟩ := exists_dyadicRadius_lt (lt_min hnear hroom)
  obtain ⟨b, hb⟩ :=
    (Metric.denseRange_iff.mp (euclideanPresentation n).dense)
      y (dyadicRadius s) (dyadicRadius_pos s)
  have hbD : Metric.infDist ((euclideanPresentation n).ι b) D <
      dyadicRadius (ap.2 + 10) := by
    calc
      Metric.infDist ((euclideanPresentation n).ι b) D ≤
          dist ((euclideanPresentation n).ι b) y :=
        Metric.infDist_le_dist_of_mem hyD
      _ = dist y ((euclideanPresentation n).ι b) := dist_comm _ _
      _ < dyadicRadius s := hb
      _ < dyadicRadius (ap.2 + 10) := hs.trans_le (min_le_left _ _)
  have hbc : dist ((euclideanPresentation n).ι ap.1)
      ((euclideanPresentation n).ι b) <
        ((initialRadiusQ H ap.1 ap.2 : ℚ) : ℝ) := by
    calc
      dist ((euclideanPresentation n).ι ap.1)
          ((euclideanPresentation n).ι b) ≤
        dist ((euclideanPresentation n).ι ap.1) y +
          dist y ((euclideanPresentation n).ι b) := dist_triangle _ _ _
      _ < dist ((euclideanPresentation n).ι ap.1) y +
          dyadicRadius s := by linarith [hb]
      _ < ((initialRadiusQ H ap.1 ap.2 : ℚ) : ℝ) := by
        linarith [hs.trans_le (min_le_right _ _)]
  obtain ⟨u, hu⟩ := exists_upper_certificate
    (Metric.infDist ((euclideanPresentation n).ι b) D)
    (dyadicRadius (ap.2 + 10))
    (fun p => H.approx (b, p)) (H.approx_spec b) hbD
  obtain ⟨v, hv⟩ := exists_upper_certificate
    (dist ((euclideanPresentation n).ι ap.1) ((euclideanPresentation n).ι b))
    ((initialRadiusQ H ap.1 ap.2 : ℚ) : ℝ)
    (fun p => M.approx ((ap.1, b), p)) (M.approx_spec (ap.1, b)) hbc
  refine ⟨Nat.pair b (Nat.pair u v), ?_⟩
  have huQ : H.approx (b, u) + halfPowQ u < nearRadiusQ ap.2 0 := by
    have hx : ((H.approx (b, u) + halfPowQ u : ℚ) : ℝ) <
        ((nearRadiusQ ap.2 0 : ℚ) : ℝ) := by
      simpa only [Rat.cast_add, halfPowQ_cast, nearRadiusQ,
        Nat.add_zero, halfPowQ_cast] using hu
    exact_mod_cast hx
  have hvQ : M.approx ((ap.1, b), v) + halfPowQ v <
      initialRadiusQ H ap.1 ap.2 := by
    have hx : ((M.approx ((ap.1, b), v) + halfPowQ v : ℚ) : ℝ) <
        ((initialRadiusQ H ap.1 ap.2 : ℚ) : ℝ) := by
      simpa only [Rat.cast_add, halfPowQ_cast] using hv
    exact_mod_cast hx
  simp [initialSearchTest, searchCandidate, searchDistancePrecision,
    searchMetricPrecision, Nat.unpair_pair, huQ, hvQ]
private theorem stepSearchTest_exists {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (p s previous : ℕ)
    (hprevious : Metric.infDist ((euclideanPresentation n).ι previous) D <
      2 * dyadicRadius (p + s + 10)) :
    ∃ code, stepSearchTest H M (p, s, previous) code = true := by
  obtain ⟨y, hyD, hpy⟩ := (Metric.infDist_lt_iff hne).mp hprevious
  have hgap : 2 * dyadicRadius (p + s + 10) <
      dyadicRadius (p + s + 3) := by
    have hp := dyadicRadius_pos (p + s + 3)
    have heq : dyadicRadius (p + s + 10) =
        dyadicRadius (p + s + 3) / 128 := by
      rw [show p + s + 10 = (p + s + 3) + 7 by omega]
      simp only [dyadicRadius, pow_add]
      norm_num
      ring
    rw [heq]
    linarith
  have hroom : 0 < dyadicRadius (p + s + 3) -
      dist ((euclideanPresentation n).ι previous) y := by linarith
  have hnear : 0 < dyadicRadius (p + (s + 1) + 10) := dyadicRadius_pos _
  obtain ⟨r, hr⟩ := exists_dyadicRadius_lt (lt_min hnear hroom)
  obtain ⟨b, hb⟩ :=
    (Metric.denseRange_iff.mp (euclideanPresentation n).dense)
      y (dyadicRadius r) (dyadicRadius_pos r)
  have hbD : Metric.infDist ((euclideanPresentation n).ι b) D <
      dyadicRadius (p + (s + 1) + 10) := by
    calc
      Metric.infDist ((euclideanPresentation n).ι b) D ≤
          dist ((euclideanPresentation n).ι b) y :=
        Metric.infDist_le_dist_of_mem hyD
      _ = dist y ((euclideanPresentation n).ι b) := dist_comm _ _
      _ < dyadicRadius r := hb
      _ < dyadicRadius (p + (s + 1) + 10) := hr.trans_le (min_le_left _ _)
  have hstep : dist ((euclideanPresentation n).ι previous)
      ((euclideanPresentation n).ι b) < dyadicRadius (p + s + 3) := by
    calc
      dist ((euclideanPresentation n).ι previous)
          ((euclideanPresentation n).ι b) ≤
        dist ((euclideanPresentation n).ι previous) y +
          dist y ((euclideanPresentation n).ι b) := dist_triangle _ _ _
      _ < dist ((euclideanPresentation n).ι previous) y +
          dyadicRadius r := by linarith [hb]
      _ < dyadicRadius (p + s + 3) := by
        linarith [hr.trans_le (min_le_right _ _)]
  obtain ⟨u, hu⟩ := exists_upper_certificate
    (Metric.infDist ((euclideanPresentation n).ι b) D)
    (dyadicRadius (p + (s + 1) + 10))
    (fun l => H.approx (b, l)) (H.approx_spec b) hbD
  obtain ⟨v, hv⟩ := exists_upper_certificate
    (dist ((euclideanPresentation n).ι previous) ((euclideanPresentation n).ι b))
    (dyadicRadius (p + s + 3))
    (fun l => M.approx ((previous, b), l))
    (M.approx_spec (previous, b)) hstep
  refine ⟨Nat.pair b (Nat.pair u v), ?_⟩
  have huQ : H.approx (b, u) + halfPowQ u <
      nearRadiusQ p (s + 1) := by
    have hx : ((H.approx (b, u) + halfPowQ u : ℚ) : ℝ) <
        ((nearRadiusQ p (s + 1) : ℚ) : ℝ) := by
      calc
        _ = (H.approx (b, u) : ℝ) + dyadicRadius u := by
          simp only [Rat.cast_add, halfPowQ_cast]
        _ < dyadicRadius (p + (s + 1) + 10) := hu
        _ = ((nearRadiusQ p (s + 1) : ℚ) : ℝ) := by
          simp only [nearRadiusQ, halfPowQ_cast]
    exact_mod_cast hx
  have hvQ : M.approx ((previous, b), v) + halfPowQ v <
      stepRadiusQ p s := by
    have hx : ((M.approx ((previous, b), v) + halfPowQ v : ℚ) : ℝ) <
        ((stepRadiusQ p s : ℚ) : ℝ) := by
      calc
        _ = (M.approx ((previous, b), v) : ℝ) + dyadicRadius v := by
          simp only [Rat.cast_add, halfPowQ_cast]
        _ < dyadicRadius (p + s + 3) := hv
        _ = ((stepRadiusQ p s : ℚ) : ℝ) := by
          simp only [stepRadiusQ, halfPowQ_cast]
    exact_mod_cast hx
  simp [stepSearchTest, searchCandidate, searchDistancePrecision,
    searchMetricPrecision, Nat.unpair_pair, huQ, hvQ]
/-- The rational certificate that the predecessor is outside its search neighborhood. Lutz--Mayordomo, Section 5. -/
def farSearchTest {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D)
    (psr : ℕ × ℕ × ℕ) (code : ℕ) : Bool :=
  decide (nearRadiusQ psr.1 psr.2.1 <
    H.approx (psr.2.2, searchDistancePrecision code) -
      halfPowQ (searchDistancePrecision code))
/-- The totalized rational successor test. Lutz--Mayordomo, Section 5. -/
def totalStepSearchTest {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (psr : ℕ × ℕ × ℕ) (code : ℕ) : Bool :=
  stepSearchTest H M psr code || farSearchTest H psr code

private theorem totalStepSearchTest_computable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n) :
    Computable₂ (totalStepSearchTest H M) := by
  have hpair : Computable (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1) :=
    Computable.fst
  have hcode : Computable (fun z : (ℕ × ℕ × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hfst : Computable (fun x : ℕ × ℕ => x.1) :=
    Computable.fst
  have hsnd : Computable (fun x : ℕ × ℕ => x.2) :=
    Computable.snd
  have hparamFirst : Computable (fun x : ℕ × ℕ × ℕ => x.1) :=
    Computable.fst
  have hparamRest : Computable (fun x : ℕ × ℕ × ℕ => x.2) :=
    Computable.snd
  have hp := hparamFirst.comp hpair
  have hrest := hparamRest.comp hpair
  have hs := hfst.comp hrest
  have hprevious := hsnd.comp hrest
  have hencoded := (Computable.unpair : Computable Nat.unpair).comp hcode
  have htail := hsnd.comp hencoded
  have hprec := hfst.comp
    ((Computable.unpair : Computable Nat.unpair).comp htail)
  have hquery := hprevious.pair hprec
  have hq := H.approx_computable.comp hquery
  have hδ := halfPowQ_computable.comp hprec
  have hdiff := computable₂_ratSub.comp hq hδ
  have hps := Computable₂.comp Primrec.nat_add.to_comp hp hs
  have hix := Computable₂.comp Primrec.nat_add.to_comp hps
    (Computable.const 10)
  have hnear := halfPowQ_computable.comp hix
  have hfar := ComputableReals.primrec_ratLt.decide.to_comp.comp hnear hdiff
  have hstep : Computable (fun z : (ℕ × ℕ × ℕ) × ℕ =>
      stepSearchTest H M z.1 z.2) := stepSearchTest_computable H M
  have hor := (Primrec.dom_bool₂ (fun a b : Bool => a || b)).to_comp
  have h := hor.comp hstep hfar
  exact h.to₂
/-- Existence of a totalized successor witness. Lutz--Mayordomo, Section 5. -/
theorem totalStepSearchTest_exists {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (psr : ℕ × ℕ × ℕ) :
    ∃ code, totalStepSearchTest H M psr code = true := by
  let ρ := dyadicRadius (psr.1 + psr.2.1 + 10)
  by_cases hnear :
      Metric.infDist ((euclideanPresentation n).ι psr.2.2) D < 2 * ρ
  · obtain ⟨code, hc⟩ :=
      stepSearchTest_exists H M hne psr.1 psr.2.1 psr.2.2 hnear
    exact ⟨code, by simp [totalStepSearchTest, hc]⟩
  · have hρ : 0 < ρ := dyadicRadius_pos _
    have hfar : ρ < Metric.infDist
        ((euclideanPresentation n).ι psr.2.2) D := by
      dsimp only [ρ] at hnear ⊢
      linarith
    obtain ⟨u, hu⟩ := exists_lower_certificate
      (Metric.infDist ((euclideanPresentation n).ι psr.2.2) D)
      ρ (fun l => H.approx (psr.2.2, l))
      (H.approx_spec psr.2.2) hfar
    let code := Nat.pair 0 (Nat.pair u 0)
    have hc : farSearchTest H psr code = true := by
      have hcert : nearRadiusQ psr.1 psr.2.1 <
          H.approx (psr.2.2, u) - halfPowQ u := by
        have hx : ((nearRadiusQ psr.1 psr.2.1 : ℚ) : ℝ) <
            ((H.approx (psr.2.2, u) - halfPowQ u : ℚ) : ℝ) := by
          simpa only [nearRadiusQ, Rat.cast_sub, halfPowQ_cast, ρ] using hu
        exact_mod_cast hx
      simp [farSearchTest, code, searchDistancePrecision,
        Nat.unpair_pair, hcert]
    exact ⟨code, by simp [totalStepSearchTest, hc]⟩
/-- The initial ideal-point index meeting both domain and center bounds.
Lutz--Mayordomo, Observation 2.1. -/
noncomputable def initialSearchIndex {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) : ℕ :=
  searchCandidate (Nat.find (initialSearchTest_exists H M hne ap))
/-- The total successor index uses a second rational certificate when
the previous point is far from the domain. Lutz--Mayordomo, Section 5. -/
noncomputable def totalStepSearchIndex {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (psr : ℕ × ℕ × ℕ) : ℕ :=
  searchCandidate (Nat.find (totalStepSearchTest_exists H M hne psr))
private theorem findSearch_computable {α : Type*} [Primcodable α]
    (test : α → ℕ → Bool) (htest : Computable₂ test)
    (hex : ∀ a, ∃ code, test a code = true) :
    Computable (fun a => Nat.find (hex a)) := by
  have hg : Computable₂ (fun (_ : α) (k : ℕ) => k) :=
    (Computable.snd : Computable (fun z : α × ℕ => z.2)).to₂
  apply ComputableReals.computable_rfind htest hg
  intro a
  refine ⟨Nat.find (hex a), Nat.find_spec (hex a), ?_, rfl⟩
  intro m hm
  have hmin := Nat.find_min (hex a) hm
  cases hv : test a m with
  | false => rfl
  | true => exact False.elim (hmin hv)
/-- The initial rational search has a computable least witness.
Lutz--Mayordomo, Section 5. -/
theorem initialSearchIndex_computable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) :
    Computable (initialSearchIndex H M hne) := by
  have hf := findSearch_computable (initialSearchTest H M)
    (initialSearchTest_computable H M)
    (initialSearchTest_exists H M hne)
  have h := Computable.fst.comp (Computable.unpair.comp hf)
  exact h.of_eq fun _ => rfl
/-- The total successor search is computable on arbitrary numeric inputs.
Lutz--Mayordomo, Section 5. -/
theorem totalStepSearchIndex_computable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) :
    Computable (totalStepSearchIndex H M hne) := by
  have hf := findSearch_computable (totalStepSearchTest H M)
    (totalStepSearchTest_computable H M)
    (totalStepSearchTest_exists H M hne)
  have h := Computable.fst.comp (Computable.unpair.comp hf)
  exact h.of_eq fun _ => rfl
/-- Structural recursion for the selected rational approximation indices.
Lutz--Mayordomo, Section 5, computable domain points. -/
noncomputable def domainApproxIndex {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) (s : ℕ) : ℕ :=
  Nat.rec (initialSearchIndex H M hne ap)
    (fun t previous => totalStepSearchIndex H M hne (ap.2, t, previous)) s
/-- The selected rational approximations are uniformly computable.
Lutz--Mayordomo, Section 5. -/
theorem domainApproxIndex_computable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) :
    Computable
      (fun z : (ℕ × ℕ) × ℕ => domainApproxIndex H M hne z.1 z.2) := by
  have hbase := initialSearchIndex_computable H M hne
  have harg : Computable
      (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        (z.1.1.2, z.2.1, z.2.2)) := by
    have hp := Computable.snd.comp
      (Computable.fst.comp (Computable.fst : Computable
        (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => z.1)))
    have hrest : Computable
        (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => z.2) :=
      Computable.snd
    have hfst : Computable (fun x : ℕ × ℕ => x.1) :=
      Computable.fst
    have hsnd : Computable (fun x : ℕ × ℕ => x.2) :=
      Computable.snd
    have hsp := hfst.comp hrest
    have hprev := hsnd.comp hrest
    have h := hp.pair (hsp.pair hprev)
    exact h
  have hstep := (totalStepSearchIndex_computable H M hne).comp harg
  have h := Computable.nat_rec
    (Computable.snd : Computable (fun z : (ℕ × ℕ) × ℕ => z.2))
    (hbase.comp Computable.fst) hstep.to₂
  exact h.of_eq fun z => by
    induction z.2 with
    | zero => rfl
    | succ s ih =>
        simp only [domainApproxIndex]
end
end Kolmogorov.PointToSet
