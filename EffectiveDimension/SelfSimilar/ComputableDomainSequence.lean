/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ComputableSearch

/-!
# Computable dense sequences in nonempty closed Euclidean sets

A located closed Euclidean domain has a dense family of exact domain points,
each given by a uniformly computable Cauchy name. Coordinate names and a
computable intrinsic metric table define a presentation of the subspace.
Lutz--Mayordomo, Observation 2.1 and Section 5.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped Topology Computability BigOperators

noncomputable section

/-- The ambient point selected at a rational search stage.
Lutz--Mayordomo, Section 5. -/
def domainApproxPoint {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) (s : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (euclideanPresentation n).ι (domainApproxIndex H M hne ap s)

private theorem initialSearchIndex_near {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) :
    Metric.infDist ((euclideanPresentation n).ι
      (initialSearchIndex H M hne ap)) D <
      dyadicRadius (ap.2 + 10) := by
  have ht := Nat.find_spec (initialSearchTest_exists H M hne ap)
  simp only [initialSearchTest, Bool.and_eq_true] at ht
  have hc := of_decide_eq_true ht.1
  have he := H.approx_spec (initialSearchIndex H M hne ap)
    (searchDistancePrecision
      (Nat.find (initialSearchTest_exists H M hne ap)))
  have hcert :
      ((H.approx (initialSearchIndex H M hne ap,
        searchDistancePrecision
          (Nat.find (initialSearchTest_exists H M hne ap))) +
       halfPowQ (searchDistancePrecision
          (Nat.find (initialSearchTest_exists H M hne ap))) : ℚ) : ℝ) <
          dyadicRadius (ap.2 + 10) := by
    have hq : H.approx (initialSearchIndex H M hne ap,
        searchDistancePrecision
          (Nat.find (initialSearchTest_exists H M hne ap))) +
       halfPowQ (searchDistancePrecision
          (Nat.find (initialSearchTest_exists H M hne ap))) <
       nearRadiusQ ap.2 0 := by
      simpa [initialSearchIndex, searchCandidate, initialSearchTest] using hc
    have hreal : (((H.approx (initialSearchIndex H M hne ap,
        searchDistancePrecision (Nat.find (initialSearchTest_exists H M hne ap))) +
        halfPowQ (searchDistancePrecision
          (Nat.find (initialSearchTest_exists H M hne ap)))) : ℚ) : ℝ) <
          ((nearRadiusQ ap.2 0 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [nearRadiusQ, halfPowQ_cast] using hreal
  have hd := (abs_lt.mp he).1
  simp only [Rat.cast_add, halfPowQ_cast] at hcert
  linarith

private theorem totalStepIndex_near {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (p s previous : ℕ)
    (hprevious : Metric.infDist ((euclideanPresentation n).ι previous) D <
       dyadicRadius (p + s + 10)) :
    Metric.infDist ((euclideanPresentation n).ι
      (totalStepSearchIndex H M hne (p, s, previous))) D <
        dyadicRadius (p + (s + 1) + 10) := by
  let code := Nat.find (totalStepSearchTest_exists H M hne (p, s, previous))
  have ht := Nat.find_spec (totalStepSearchTest_exists H M hne (p, s, previous))
  have hsplit : stepSearchTest H M (p, s, previous) code = true ∨
      farSearchTest H (p, s, previous) code = true := by
    simpa only [code, totalStepSearchTest, Bool.or_eq_true] using ht
  have hstep : stepSearchTest H M (p, s, previous) code = true := by
    rcases hsplit with hv | hv
    · exact hv
    · exfalso
      have hfar : nearRadiusQ p s <
          H.approx (previous, searchDistancePrecision code) -
            halfPowQ (searchDistancePrecision code) := by
        simpa only [farSearchTest, decide_eq_true_eq] using
          (of_decide_eq_true hv)
      have hh := H.approx_spec previous (searchDistancePrecision code)
      have hcast : dyadicRadius (p + s + 10) <
          (H.approx (previous, searchDistancePrecision code) : ℝ) -
            dyadicRadius (searchDistancePrecision code) := by
        have hreal : ((nearRadiusQ p s : ℚ) : ℝ) <
            (((H.approx (previous, searchDistancePrecision code) -
                halfPowQ (searchDistancePrecision code)) : ℚ) : ℝ) := by
          exact_mod_cast hfar
        simpa only [nearRadiusQ, halfPowQ_cast, Rat.cast_sub] using hreal
      linarith [(abs_lt.mp hh).2]
  have hparts : (decide
      (H.approx (searchCandidate code, searchDistancePrecision code) +
        halfPowQ (searchDistancePrecision code) <
          nearRadiusQ p (s + 1))) = true ∧
      (decide
      (M.approx ((previous,searchCandidate code),searchMetricPrecision code) +
        halfPowQ (searchMetricPrecision code) < stepRadiusQ p s)) = true := by
    simpa only [stepSearchTest, Bool.and_eq_true] using hstep
  have hpair := hparts.1
  have hc := of_decide_eq_true hpair
  have herr := H.approx_spec (totalStepSearchIndex H M hne (p,s,previous))
    (searchDistancePrecision code)
  have hq : H.approx (totalStepSearchIndex H M hne (p,s,previous),
      searchDistancePrecision code) + halfPowQ (searchDistancePrecision code) <
        nearRadiusQ p (s + 1) := by
    simpa [totalStepSearchIndex, code] using hc
  have hreal : (((H.approx (totalStepSearchIndex H M hne
      (p,s,previous), searchDistancePrecision code) +
      halfPowQ (searchDistancePrecision code)) : ℚ) : ℝ) <
      dyadicRadius (p + (s + 1) + 10) := by
    have hh : (((H.approx (totalStepSearchIndex H M hne
      (p,s,previous), searchDistancePrecision code) +
      halfPowQ (searchDistancePrecision code)) : ℚ) : ℝ) <
      ((nearRadiusQ p (s+1) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [nearRadiusQ, halfPowQ_cast] using hh
  simp only [Rat.cast_add, halfPowQ_cast] at hreal
  linarith [(abs_lt.mp herr).1]

/-- Every selected point remains near the closed domain.
Lutz--Mayordomo, Observation 2.1. -/
theorem domainApprox_infDist_lt {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) (s : ℕ) :
    Metric.infDist (domainApproxPoint H M hne ap s) D <
      dyadicRadius (ap.2 + s + 10) := by
  induction s with
  | zero =>
      simpa [domainApproxPoint, domainApproxIndex] using
        initialSearchIndex_near H M hne ap
  | succ s ih =>
      simpa [domainApproxPoint, domainApproxIndex] using
        totalStepIndex_near H M hne ap.2 s
          (domainApproxIndex H M hne ap s) ih

private theorem totalStepIndex_close {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (p s previous : ℕ)
    (hprevious : Metric.infDist ((euclideanPresentation n).ι previous) D <
        dyadicRadius (p + s + 10)) :
    dist ((euclideanPresentation n).ι previous)
      ((euclideanPresentation n).ι
        (totalStepSearchIndex H M hne (p, s, previous))) <
          dyadicRadius (p + s + 3) := by
  let code := Nat.find (totalStepSearchTest_exists H M hne (p,s,previous))
  have ht := Nat.find_spec (totalStepSearchTest_exists H M hne (p,s,previous))
  have hpair : stepSearchTest H M (p,s,previous) code = true := by
    have hsplit : stepSearchTest H M (p,s,previous) code = true ∨
       farSearchTest H (p,s,previous) code = true := by
      simpa only [code, totalStepSearchTest, Bool.or_eq_true] using ht
    rcases hsplit with hv | hv
    · exact hv
    · exfalso
      have hfar : nearRadiusQ p s <
          H.approx (previous, searchDistancePrecision code) -
            halfPowQ (searchDistancePrecision code) := by
        simpa [farSearchTest] using (of_decide_eq_true hv)
      have hh := H.approx_spec previous (searchDistancePrecision code)
      have hreal : dyadicRadius (p+s+10) <
          (H.approx (previous,searchDistancePrecision code) : ℝ) -
          dyadicRadius (searchDistancePrecision code) := by
        have hc : ((nearRadiusQ p s : ℚ) : ℝ) <
          (((H.approx (previous, searchDistancePrecision code) -
          halfPowQ (searchDistancePrecision code)) : ℚ) : ℝ) := by
          exact_mod_cast hfar
        simpa [nearRadiusQ, halfPowQ_cast] using hc
      linarith [(abs_lt.mp hh).2]
  have hright : (decide
      (M.approx ((previous,searchCandidate code), searchMetricPrecision code) +
        halfPowQ (searchMetricPrecision code) < stepRadiusQ p s)) = true := by
    have hp := hpair
    simp only [stepSearchTest, Bool.and_eq_true] at hp
    exact hp.2
  have hc := of_decide_eq_true hright
  have he := M.approx_spec
    (previous, totalStepSearchIndex H M hne (p,s,previous))
    (searchMetricPrecision code)
  have hcert : ((M.approx
       ((previous, totalStepSearchIndex H M hne (p,s,previous)),
        searchMetricPrecision code) +
      halfPowQ (searchMetricPrecision code) : ℚ) : ℝ) <
       dyadicRadius (p+s+3) := by
    have hq : M.approx
       ((previous,totalStepSearchIndex H M hne (p,s,previous)),
        searchMetricPrecision code) +
      halfPowQ (searchMetricPrecision code) < stepRadiusQ p s := by
      simpa [totalStepSearchIndex, code] using hc
    have hh : (((M.approx
       ((previous,totalStepSearchIndex H M hne (p,s,previous)),
        searchMetricPrecision code) +
      halfPowQ (searchMetricPrecision code)) : ℚ) : ℝ) <
       ((stepRadiusQ p s : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [stepRadiusQ, halfPowQ_cast] using hh
  simp only [Rat.cast_add, halfPowQ_cast] at hcert
  linarith [(abs_lt.mp he).1]

/-- Consecutive rational approximants have a geometric distance bound.
Lutz--Mayordomo, Section 5. -/
theorem domainApprox_step_dist_lt {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) (s : ℕ) :
    dist (domainApproxPoint H M hne ap s)
      (domainApproxPoint H M hne ap (s + 1)) <
        dyadicRadius (ap.2 + s + 3) := by
  simpa [domainApproxPoint, domainApproxIndex] using
    totalStepIndex_close H M hne ap.2 s
      (domainApproxIndex H M hne ap s)
      (domainApprox_infDist_lt H M hne ap s)

/-- The geometric sum bounds the distance between two selected stages.
Lutz--Mayordomo, Section 5. -/
theorem domainApprox_distance_add_le {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) (s t : ℕ) :
    dist (domainApproxPoint H M hne ap s)
      (domainApproxPoint H M hne ap (s + t)) ≤
        2 * dyadicRadius (ap.2 + s + 3) -
          2 * dyadicRadius (ap.2 + s + t + 3) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have ht := dist_triangle
        (domainApproxPoint H M hne ap s)
        (domainApproxPoint H M hne ap (s + t))
        (domainApproxPoint H M hne ap (s + (t + 1)))
      have hs := domainApprox_step_dist_lt H M hne ap (s+t)
      have hhalf : dyadicRadius (ap.2+s+(t+1)+3) =
          dyadicRadius (ap.2+s+t+3)/2 := by
        rw [show ap.2+s+(t+1)+3 = (ap.2+s+t+3)+1 by omega]
        simp only [dyadicRadius, pow_succ, div_eq_mul_inv]
      have hs' : dist (domainApproxPoint H M hne ap (s+t))
        (domainApproxPoint H M hne ap (s+(t+1))) <
          dyadicRadius (ap.2+s+t+3) := by
        simpa only [Nat.add_assoc] using hs
      rw [hhalf]
      linarith

/-- The selected rational points form a Cauchy sequence.
Lutz--Mayordomo, Section 5. -/
theorem domainApprox_cauchy {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) :
    CauchySeq (domainApproxPoint H M hne ap) := by
  have hpow : Tendsto (fun s : ℕ => (2 : ℝ)⁻¹ ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto
      (fun s : ℕ => 2 * dyadicRadius (ap.2+s+3)) atTop (𝓝 0) := by
    have h := hpow.const_mul (2 * (2 : ℝ)⁻¹ ^ (ap.2+3))
    convert h using 1
    · funext s
      simp only [dyadicRadius, show ap.2+s+3 = (ap.2+3)+s by omega,
        pow_add]
      ring
    · simp
  exact cauchySeq_of_le_tendsto_0'
    (fun s => 2 * dyadicRadius (ap.2+s+3))
    (fun s u hsu => by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hsu
      exact (domainApprox_distance_add_le H M hne ap s t).trans
        (sub_le_self _ (mul_nonneg (by norm_num) (dyadicRadius_pos _).le))) ht

/-- Limit of the geometrically Cauchy rational approximants.
Lutz--Mayordomo, Observation 2.1 and Section 5. -/
noncomputable def domainLimit {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (domainApprox_cauchy H M hne ap))

/-- Rational approximants tend to their selected limit.
Lutz--Mayordomo, Section 5. -/
theorem tendsto_domainLimit {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) :
    Tendsto (domainApproxPoint H M hne ap) atTop
      (𝓝 (domainLimit H M hne ap)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete
    (domainApprox_cauchy H M hne ap))

/-- The selected limit belongs to the closed domain.
Lutz--Mayordomo, Observation 2.1. -/
theorem domainLimit_mem {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed D) (H : ClosedDistanceName n D)
    (M : EuclideanMetricName n) (hne : D.Nonempty) (ap : ℕ × ℕ) :
    domainLimit H M hne ap ∈ D := by
  have hpow : Tendsto (fun s : ℕ => (2 : ℝ)⁻¹ ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnear : Tendsto
      (fun s : ℕ => dyadicRadius (ap.2+s+10)) atTop (𝓝 0) := by
    have h := hpow.const_mul ((2 : ℝ)⁻¹ ^ (ap.2+10))
    convert h using 1
    · funext s
      simp only [dyadicRadius, show ap.2+s+10=(ap.2+10)+s by omega,
        pow_add]
    · simp
  have hinf : Tendsto
      (fun s => Metric.infDist (domainApproxPoint H M hne ap s) D)
      atTop (𝓝 0) :=
    squeeze_zero (fun s => Metric.infDist_nonneg)
      (fun s => (domainApprox_infDist_lt H M hne ap s).le) hnear
  have hcont : Tendsto
      (fun s => Metric.infDist (domainApproxPoint H M hne ap s) D)
      atTop (𝓝 (Metric.infDist (domainLimit H M hne ap) D)) :=
    ((Metric.continuous_infDist_pt D).tendsto _).comp
      (tendsto_domainLimit H M hne ap)
  have hzero : Metric.infDist (domainLimit H M hne ap) D = 0 :=
    tendsto_nhds_unique hcont hinf
  exact (hclosed.mem_iff_infDist_zero hne).2 hzero

/-- Tail distance to the constructed domain limit.
Lutz--Mayordomo, Section 5. -/
theorem domainApprox_limit_dist_le {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) (s : ℕ) :
    dist (domainApproxPoint H M hne ap s)
      (domainLimit H M hne ap) ≤
      2 * dyadicRadius (ap.2+s+3) := by
  have ht : Tendsto
      (fun u => dist (domainApproxPoint H M hne ap s)
        (domainApproxPoint H M hne ap u)) atTop
      (𝓝 (dist (domainApproxPoint H M hne ap s)
        (domainLimit H M hne ap))) :=
    tendsto_const_nhds.dist (tendsto_domainLimit H M hne ap)
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop s] with u hu
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
  exact (domainApprox_distance_add_le H M hne ap s t).trans
    (sub_le_self _ (mul_nonneg (by norm_num) (dyadicRadius_pos _).le))

/-- Uniform names for the constructed domain points.
Lutz--Mayordomo, Observation 2.1 and Section 5. -/
theorem domainLimit_name_spec {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) :
    IsCauchyName (euclideanPresentation n) (domainLimit H M hne ap)
      (domainApproxIndex H M hne ap) := by
  intro s
  refine (domainApprox_limit_dist_le H M hne ap s).trans_lt ?_
  have hs : 0 < dyadicRadius s := dyadicRadius_pos s
  have hfactor : 2 * dyadicRadius (ap.2+s+3) ≤
      dyadicRadius s / 2 := by
    have hle := dyadicRadius_antitone
      (show s+2 ≤ ap.2+s+3 by omega)
    have hh : dyadicRadius (ap.2+s+3) ≤ dyadicRadius (s+2) :=
      hle
    have heq : dyadicRadius (s+2) = dyadicRadius s / 4 := by
      simp [dyadicRadius, pow_add]
      ring
    rw [heq] at hh
    linarith
  linarith

/-- The selected limit is within the requested error of the
distance-to-domain minimizer from an ideal center.
Lutz--Mayordomo, Observation 2.1. -/
theorem domainLimit_center_dist_lt {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ClosedDistanceName n D) (M : EuclideanMetricName n)
    (hne : D.Nonempty) (ap : ℕ × ℕ) :
    dist ((euclideanPresentation n).ι ap.1) (domainLimit H M hne ap) <
      Metric.infDist ((euclideanPresentation n).ι ap.1) D +
        dyadicRadius ap.2 := by
  let k : ℕ := Nat.find (initialSearchTest_exists H M hne ap)
  have hk : initialSearchTest H M ap k = true :=
    Nat.find_spec (initialSearchTest_exists H M hne ap)
  have hindex : initialSearchIndex H M hne ap = searchCandidate k := by
    rfl
  have hmetricCertificate :
      M.approx ((ap.1, searchCandidate k), searchMetricPrecision k) +
        halfPowQ (searchMetricPrecision k) < initialRadiusQ H ap.1 ap.2 := by
    have hboth :
        (decide
          (H.approx (searchCandidate k, searchDistancePrecision k) +
            halfPowQ (searchDistancePrecision k) < nearRadiusQ ap.2 0) &&
        decide
          (M.approx ((ap.1, searchCandidate k), searchMetricPrecision k) +
            halfPowQ (searchMetricPrecision k) < initialRadiusQ H ap.1 ap.2)) =
          true := by
      exact hk
    rw [Bool.and_eq_true] at hboth
    exact of_decide_eq_true hboth.2
  have hc :
      M.approx ((ap.1, initialSearchIndex H M hne ap),
        searchMetricPrecision
          (Nat.find (initialSearchTest_exists H M hne ap))) +
        halfPowQ (searchMetricPrecision
          (Nat.find (initialSearchTest_exists H M hne ap))) <
        initialRadiusQ H ap.1 ap.2 := by
    rw [hindex]
    simpa only [k] using hmetricCertificate
  have he := M.approx_spec
    (ap.1, initialSearchIndex H M hne ap)
    (searchMetricPrecision
      (Nat.find (initialSearchTest_exists H M hne ap)))
  have hstart : dist ((euclideanPresentation n).ι ap.1)
      (domainApproxPoint H M hne ap 0) <
      ((initialRadiusQ H ap.1 ap.2 : ℚ) : ℝ) := by
    have hq : M.approx
        ((ap.1,initialSearchIndex H M hne ap),
          searchMetricPrecision
            (Nat.find (initialSearchTest_exists H M hne ap))) +
        halfPowQ (searchMetricPrecision
          (Nat.find (initialSearchTest_exists H M hne ap))) <
        initialRadiusQ H ap.1 ap.2 := hc
    have hr : (((M.approx ((ap.1,initialSearchIndex H M hne ap),
      searchMetricPrecision
        (Nat.find (initialSearchTest_exists H M hne ap))) +
      halfPowQ (searchMetricPrecision
        (Nat.find (initialSearchTest_exists H M hne ap)))) : ℚ) : ℝ) <
      ((initialRadiusQ H ap.1 ap.2 : ℚ) : ℝ) := by exact_mod_cast hq
    change dist ((euclideanPresentation n).ι ap.1)
        ((euclideanPresentation n).ι (initialSearchIndex H M hne ap)) <
      ((initialRadiusQ H ap.1 ap.2 : ℚ) : ℝ)
    simp only [Rat.cast_add, halfPowQ_cast] at hr
    linarith [(abs_lt.mp he).1]
  have htail := domainApprox_limit_dist_le H M hne ap 0
  have herr := H.approx_spec ap.1 (ap.2+6)
  have hu : ((initialUpperQ H ap.1 ap.2 : ℚ) : ℝ) <
      Metric.infDist ((euclideanPresentation n).ι ap.1) D +
        2 * dyadicRadius (ap.2+6) := by
    have hp := dyadicRadius_pos (ap.2+6)
    have hinf : 0 ≤ Metric.infDist
       ((euclideanPresentation n).ι ap.1) D :=
      Metric.infDist_nonneg
    have hhi := (abs_lt.mp herr).2
    have hmax : max (0 : ℝ) (H.approx (ap.1,ap.2+6) : ℝ) <
        Metric.infDist ((euclideanPresentation n).ι ap.1) D +
          dyadicRadius (ap.2+6) := by
      apply max_lt
      · linarith
      · linarith
    calc
      ((initialUpperQ H ap.1 ap.2 : ℚ) : ℝ) =
          max (0 : ℝ) (H.approx (ap.1, ap.2 + 6) : ℝ) +
            dyadicRadius (ap.2 + 6) := by
        simp only [initialUpperQ, Rat.cast_add, Rat.cast_max,
          Rat.cast_zero, halfPowQ_cast]
      _ < Metric.infDist ((euclideanPresentation n).ι ap.1) D +
          2 * dyadicRadius (ap.2 + 6) := by
        linarith only [hmax]
  have htri := dist_triangle ((euclideanPresentation n).ι ap.1)
    (domainApproxPoint H M hne ap 0) (domainLimit H M hne ap)
  have hscale :
      2 * dyadicRadius (ap.2+6) + 3 * dyadicRadius (ap.2+3) <
        dyadicRadius ap.2 := by
    have hp := dyadicRadius_pos ap.2
    have h6 : dyadicRadius (ap.2+6) = dyadicRadius ap.2 / 64 := by
      simp [dyadicRadius, pow_add]
      ring
    have h3 : dyadicRadius (ap.2+3) = dyadicRadius ap.2 / 8 := by
      simp [dyadicRadius, pow_add]
      ring
    rw [h6,h3]
    linarith
  simp only [initialRadiusQ, Rat.cast_add, halfPowQ_cast] at hstart
  simp only [Nat.add_zero] at htail
  linarith

/-- A dense sequence of exact domain points together with uniformly
computable names, coordinates and distances.
Lutz--Mayordomo, Observation 2.1 and Section 5. -/
structure ComputableClosedDomainSequence (n : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The domain is closed in ambient Euclidean space. -/
  closed : IsClosed D
  /-- Ideal points in the closed domain. -/
  point : ℕ → D
  /-- Uniform ambient names of the ideal points. -/
  name : ℕ → ℕ → ℕ
  /-- The names are computable in both indices. -/
  name_computable : Computable (fun z : ℕ × ℕ => name z.1 z.2)
  /-- Each name converges with strict dyadic accuracy. -/
  name_spec : ∀ i,
    IsCauchyName (euclideanPresentation n) (point i).1 (name i)
  /-- The sequence is dense in the domain subtype. -/
  dense : DenseRange point
  /-- Coordinate values are uniformly computable real numbers. -/
  coordinate_computable : IsComputableRealFamilyIn ∅
    (fun ji : ℕ × Fin n => (point ji.1).1 ji.2)
  /-- Intrinsic distances are uniformly computable real numbers. -/
  metric_computable : IsComputableRealFamilyIn ∅
    (fun ij : ℕ × ℕ => dist (point ij.1) (point ij.2))

private theorem coordinate_apply_le_dist {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm]
    using PiLp.norm_apply_le (x - y) i

/-- Every nonempty distance-computable closed Euclidean set has a
computable dense sequence of exact domain points.
Lutz--Mayordomo, Observation 2.1 and Section 5. -/
theorem computableEuclideanClosedSet_denseSequence
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ComputableEuclideanClosedSet n D) (hne : D.Nonempty) :
    Nonempty (ComputableClosedDomainSequence n D) := by
  obtain ⟨H⟩ := closedDistanceName_exists hD
  let M := euclideanMetricName n
  let rawPoint : ℕ → EuclideanSpace ℝ (Fin n) := fun j =>
    domainLimit H M hne (Nat.unpair j)
  have hrawMem (j : ℕ) : rawPoint j ∈ D :=
    domainLimit_mem hD.1 H M hne (Nat.unpair j)
  let point : ℕ → D := fun j => ⟨rawPoint j, hrawMem j⟩
  let name : ℕ → ℕ → ℕ := fun j p =>
    domainApproxIndex H M hne (Nat.unpair j) p
  have hnameComp : Computable
      (fun z : ℕ × ℕ => name z.1 z.2) := by
    have harg := (Computable.unpair.comp Computable.fst).pair
      (Computable.snd : Computable (fun z : ℕ × ℕ => z.2))
    have h := (domainApproxIndex_computable H M hne).comp harg
    exact h.of_eq fun _ => rfl
  have hnameSpec (j : ℕ) :
      IsCauchyName (euclideanPresentation n) (point j).1 (name j) :=
    domainLimit_name_spec H M hne (Nat.unpair j)
  have hdense : DenseRange point := by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨p,hp⟩ :=
      exists_dyadicRadius_lt (show 0 < ε / 4 by positivity)
    obtain ⟨a,ha⟩ :=
      (Metric.denseRange_iff.mp (euclideanPresentation n).dense)
        x.1 (ε / 4) (by positivity)
    refine ⟨Nat.pair a p, ?_⟩
    have hcenter := domainLimit_center_dist_lt H M hne (a, p)
    have hinf : Metric.infDist ((euclideanPresentation n).ι a) D ≤
        dist ((euclideanPresentation n).ι a) x.1 :=
      Metric.infDist_le_dist_of_mem x.2
    have htri := dist_triangle (point (Nat.pair a p)).1
      ((euclideanPresentation n).ι a) x.1
    have ha' : dist ((euclideanPresentation n).ι a) x.1 <
        ε / 4 := by simpa only [dist_comm] using ha
    have hpair : Nat.unpair (Nat.pair a p) = (a,p) :=
      Nat.unpair_pair _ _
    change dist x.1 (rawPoint (Nat.pair a p)) < ε
    rw [dist_comm]
    have htriangle :
        dist (rawPoint (Nat.pair a p)) x.1 ≤
          dist (rawPoint (Nat.pair a p))
            ((euclideanPresentation n).ι a) +
          dist ((euclideanPresentation n).ι a) x.1 := by
      exact htri
    have hcenter' :
        dist (rawPoint (Nat.pair a p)) ((euclideanPresentation n).ι a) <
          Metric.infDist ((euclideanPresentation n).ι a) D +
            dyadicRadius p := by
      rw [dist_comm]
      simpa only [rawPoint, hpair] using hcenter
    linarith only [htriangle, hcenter', hinf, ha', hp, hε]
  have hcoord : IsComputableRealFamilyIn ∅
      (fun ji : ℕ × Fin n => (point ji.1).1 ji.2) := by
    let q : (ℕ × Fin n) × ℕ → ℚ := fun z =>
      euclideanIdealVector n (name z.1.1 (z.2 + 1)) z.1.2
    have hq : Computable q := by
      have hfirst := (Computable.fst :
          Computable (fun z : ℕ × Fin n => z.1)).comp
        (Computable.fst :
          Computable (fun z : (ℕ × Fin n) × ℕ => z.1))
      have hprec := Computable.succ.comp
        (Computable.snd :
          Computable (fun z : (ℕ × Fin n) × ℕ => z.2))
      have harg := hfirst.pair hprec
      have hindex := hnameComp.comp harg
      have hv := (euclideanIdealVector_computable n).comp hindex
      have hcoord := (Computable.snd :
          Computable (fun z : ℕ × Fin n => z.2)).comp
        (Computable.fst :
          Computable (fun z : (ℕ × Fin n) × ℕ => z.1))
      have happ := Primrec.fin_app.to_comp.comp hv hcoord
      exact happ.of_eq fun _ => rfl
    refine ⟨q, hq.computableIn, ?_⟩
    intro ji p
    have hname := hnameSpec ji.1 (p+1)
    have hcoordle := coordinate_apply_le_dist
      ((euclideanPresentation n).ι (name ji.1 (p+1)))
      (point ji.1).1 ji.2
    have hhalf : dyadicRadius (p+1) < dyadicRadius p := by
      have hp := dyadicRadius_pos p
      have heq : dyadicRadius (p+1) = dyadicRadius p / 2 := by
        simp [dyadicRadius, pow_succ]
        ring
      rw [heq]
      linarith
    change |(q (ji,p) : ℝ) - (point ji.1).1 ji.2| <
      dyadicRadius p
    rw [show (q (ji,p) : ℝ) =
      ((euclideanPresentation n).ι (name ji.1 (p+1))) ji.2 by rfl]
    exact hcoordle.trans_lt (hname.trans hhalf)
  have hmetric : IsComputableRealFamilyIn ∅
      (fun ij : ℕ × ℕ => dist (point ij.1) (point ij.2)) := by
    let q : (ℕ × ℕ) × ℕ → ℚ := fun z =>
      M.approx ((name z.1.1 (z.2+2),
        name z.1.2 (z.2+2)), z.2+2)
    have hq : Computable q := by
      have hprec := Computable₂.comp Primrec.nat_add.to_comp
        (Computable.snd :
          Computable (fun z : (ℕ × ℕ) × ℕ => z.2))
        (Computable.const 2)
      have hfirst := (Computable.fst :
          Computable (fun z : ℕ × ℕ => z.1)).comp
        (Computable.fst :
          Computable (fun z : (ℕ × ℕ) × ℕ => z.1))
      have hsecond := (Computable.snd :
          Computable (fun z : ℕ × ℕ => z.2)).comp
        (Computable.fst :
          Computable (fun z : (ℕ × ℕ) × ℕ => z.1))
      have hargL := hfirst.pair hprec
      have hargR := hsecond.pair hprec
      have hl := hnameComp.comp hargL
      have hr := hnameComp.comp hargR
      have h := M.approx_computable.comp ((hl.pair hr).pair hprec)
      exact h.of_eq fun _ => rfl
    refine ⟨q, hq.computableIn, ?_⟩
    intro ij p
    have hm := M.approx_spec
      (name ij.1 (p+2), name ij.2 (p+2)) (p+2)
    have hleft := hnameSpec ij.1 (p+2)
    have hright := hnameSpec ij.2 (p+2)
    have hdist :
        |dist ((euclideanPresentation n).ι (name ij.1 (p+2)))
          ((euclideanPresentation n).ι (name ij.2 (p+2))) -
          dist (point ij.1) (point ij.2)| ≤
        dist ((euclideanPresentation n).ι (name ij.1 (p+2)))
          (point ij.1) +
        dist ((euclideanPresentation n).ι (name ij.2 (p+2)))
          (point ij.2) :=
      dist_dist_dist_le _ _ _ _
    have htotal : |(q (ij,p) : ℝ) -
        dist (point ij.1) (point ij.2)| <
        3 * dyadicRadius (p+2) := by
      have habs := abs_sub_le (q (ij,p) : ℝ)
        (dist ((euclideanPresentation n).ι (name ij.1 (p+2)))
          ((euclideanPresentation n).ι (name ij.2 (p+2))))
        (dist (point ij.1) (point ij.2))
      linarith
    have hscale : 3 * dyadicRadius (p+2) <
        dyadicRadius p := by
      have hp := dyadicRadius_pos p
      have heq : dyadicRadius (p+2) = dyadicRadius p / 4 := by
        simp [dyadicRadius,pow_add]
        ring
      rw [heq]
      linarith
    exact htotal.trans hscale
  exact ⟨⟨hD.1,point,name,hnameComp,hnameSpec,
    hdense,hcoord,hmetric⟩⟩

/-- Presentation of the closed-domain subtype by its exact ideal points.
Lutz--Mayordomo, Observation 2.1 and Section 5. -/
noncomputable def ComputableClosedDomainSequence.presentation
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D) : Presentation D where
  ι := H.point
  dense := H.dense
  complete := H.closed.completeSpace_coe

/-- The intrinsic metric table of a dense domain sequence is computable.
Lutz--Mayordomo, Observation 2.1 and Section 5. -/
theorem ComputableClosedDomainSequence.presentation_computable
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D) :
    ComputablePresentationIn H.presentation ∅ :=
  H.metric_computable

/-- The point with first ideal index is the distinguished domain point.
Lutz--Mayordomo, Section 5. -/
def ComputableClosedDomainSequence.basePoint
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D) : D :=
  H.point 0

/-- Its constant-zero name denotes the first ideal point exactly.
Lutz--Mayordomo, Section 5. -/
def ComputableClosedDomainSequence.baseName
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D) : ℕ → ℕ :=
  let _ := H
  fun _ => 0

/-- The constant-zero name is computable.
Lutz--Mayordomo, Section 5. -/
theorem ComputableClosedDomainSequence.baseName_computable
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D) :
    Computable H.baseName :=
  Computable.const 0

/-- The constant-zero name is a name of the distinguished point.
Lutz--Mayordomo, Section 5. -/
theorem ComputableClosedDomainSequence.baseName_spec
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D) :
    IsCauchyName H.presentation H.basePoint H.baseName := by
  intro p
  simp [ComputableClosedDomainSequence.presentation,
    ComputableClosedDomainSequence.basePoint,
    ComputableClosedDomainSequence.baseName, dyadicRadius_pos]

end
end Kolmogorov.PointToSet
