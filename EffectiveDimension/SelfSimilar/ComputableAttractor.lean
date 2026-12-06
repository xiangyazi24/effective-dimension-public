/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ClosedDomainComputable
import EffectiveDimension.SelfSimilar.ComputableCompactSets
import EffectiveDimension.SelfSimilar.ComputableDomain
import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
# Computable attractors of closed-domain similarity systems

Finite compositions of a computable domain point give finite approximations
to the attractor. The invariant radius and the contraction rate bound their
geometric error. Represented inclusion supplies rational ambient centers.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Theorem 6.1 and Corollary 6.2.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Metric Set
open scoped Computability Topology BigOperators

noncomputable section

/-- An invariant radius about any domain point, using the sum of generator
displacements. Lutz--Mayordomo, Theorem 6.1, geometric tail estimate. -/
def ClosedDomainIFS.invariantRadiusAt {n k : ℕ}
    (S : ClosedDomainIFS n k) (q : S.domain) : ℝ :=
  (∑ i : Fin k, dist (S.step i q) q) / (1 - S.ratios.maxRatio)

/-- The radius at the original base point agrees with the existing invariant
radius. Lutz--Mayordomo, Theorem 6.1, base-point independence. -/
theorem ClosedDomainIFS.invariantRadiusAt_basePoint {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    S.invariantRadiusAt S.basePoint = S.invariantRadius := rfl

/-- Every displacement radius is nonnegative.
Lutz--Mayordomo, Theorem 6.1. -/
theorem ClosedDomainIFS.invariantRadiusAt_nonneg {n k : ℕ}
    (S : ClosedDomainIFS n k) (q : S.domain) :
    0 ≤ S.invariantRadiusAt q := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)
    (sub_pos.mpr S.ratios.maxRatio_lt_one).le

private theorem invariantRadiusAt_step {n k : ℕ}
    (S : ClosedDomainIFS n k) (q x : S.domain) (i : Fin k)
    (hx : dist x q ≤ S.invariantRadiusAt q) :
    dist (S.step i x) q ≤ S.invariantRadiusAt q := by
  have hden : 1 - S.ratios.maxRatio ≠ 0 :=
    (sub_pos.mpr S.ratios.maxRatio_lt_one).ne'
  have hrad :
      (1 - S.ratios.maxRatio) * S.invariantRadiusAt q =
        ∑ j : Fin k, dist (S.step j q) q := by
    unfold ClosedDomainIFS.invariantRadiusAt
    field_simp [hden]
  have hsingle : dist (S.step i q) q ≤
      ∑ j : Fin k, dist (S.step j q) q :=
    Finset.single_le_sum (f := fun j => dist (S.step j q) q)
      (fun j _ => dist_nonneg) (Finset.mem_univ i)
  have hmul :
      S.ratios.ratio i * dist x q ≤
        S.ratios.maxRatio * S.invariantRadiusAt q :=
    mul_le_mul (S.ratios.ratio_le_maxRatio i) hx
      dist_nonneg S.ratios.maxRatio_pos.le
  have htriangle := dist_triangle (S.step i x) (S.step i q) q
  rw [S.step_dist] at htriangle
  linarith only [htriangle, hmul, hsingle, hrad]

/-- Every word image of a domain point remains in its displacement ball.
Lutz--Mayordomo, Theorem 6.1. -/
theorem ClosedDomainIFS.wordMap_invariantRadiusAt {n k : ℕ}
    (S : ClosedDomainIFS n k) (q : S.domain) (w : List (Fin k)) :
    dist (S.wordMap w q) q ≤ S.invariantRadiusAt q := by
  induction w with
  | nil =>
      simpa only [ClosedDomainIFS.wordMap_nil, dist_self] using
        S.invariantRadiusAt_nonneg q
  | cons i w ih =>
      exact invariantRadiusAt_step S q (S.wordMap w q) i ih

private theorem finitePrefix_extension {k : ℕ}
    (T : ClosedDomainAddress k) {m p : ℕ} (hmp : m ≤ p) :
    ∃ v : List (Fin k), kAryPrefix T p = kAryPrefix T m ++ v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmp
  refine ⟨(List.range j).map (fun l => T (m + l)), ?_⟩
  simp [kAryPrefix, List.range_add, List.map_append,
    List.map_map, Function.comp_def]

private theorem finitePrefix_distance {n k : ℕ}
    (S : ClosedDomainIFS n k) (q : S.domain)
    (T : ClosedDomainAddress k) {m p : ℕ} (hmp : m ≤ p) :
    dist (S.wordMap (kAryPrefix T m) q)
      (S.wordMap (kAryPrefix T p) q) ≤
        S.invariantRadiusAt q * S.ratios.maxRatio ^ m := by
  obtain ⟨v, hv⟩ := finitePrefix_extension T hmp
  have htail := S.wordMap_invariantRadiusAt q v
  have hratio :
      variableWordRatio S.ratios (kAryPrefix T m) ≤
        S.ratios.maxRatio ^ m := by
    simpa only [kAryPrefix_length] using
      (variableWordRatio_bounds S.ratios (kAryPrefix T m)).2
  calc
    _ = variableWordRatio S.ratios (kAryPrefix T m) *
        dist q (S.wordMap v q) := by
      rw [hv, S.wordMap_append, S.wordMap_dist]
    _ ≤ S.ratios.maxRatio ^ m * S.invariantRadiusAt q :=
      mul_le_mul hratio (by simpa only [dist_comm] using htail)
        dist_nonneg (pow_nonneg S.ratios.maxRatio_pos.le m)
    _ = _ := by ring

/-- Finite-prefix images of any domain point approximate the coding point
with their explicit geometric tail. Lutz--Mayordomo, Theorem 6.1. -/
theorem ClosedDomainIFS.prefix_approximation_distance_at {n k : ℕ}
    (S : ClosedDomainIFS n k) (q : S.domain)
    (T : ClosedDomainAddress k) (m : ℕ) :
    dist (S.wordMap (kAryPrefix T m) q) (S.codingMap T) ≤
      S.invariantRadiusAt q * S.ratios.maxRatio ^ m := by
  have hdist :
      Tendsto (fun p =>
        dist (S.wordMap (kAryPrefix T m) q)
          (S.wordMap (kAryPrefix T p) q)) atTop
        (𝓝 (dist (S.wordMap (kAryPrefix T m) q) (S.codingMap T))) :=
    tendsto_const_nhds.dist (S.tendsto_codingMap_of_base T q)
  exact le_of_tendsto hdist
    (eventually_atTop.2 ⟨m, fun p hp => finitePrefix_distance S q T hp⟩)

/-- The attractor lies in the displacement ball about every domain point.
Lutz--Mayordomo, Theorem 6.1, boundedness of the attractor. -/
theorem ClosedDomainIFS.attractor_subset_displacement_ball {n k : ℕ}
    (S : ClosedDomainIFS n k) (q : S.domain) :
    closedDomainAttractorAmbient S ⊆
      Metric.closedBall (q : VariableRatioSpace n) (S.invariantRadiusAt q) := by
  rintro x ⟨T, rfl⟩
  have h := S.prefix_approximation_distance_at q T 0
  simpa only [kAryPrefix, List.range_zero, List.map_nil,
    ClosedDomainIFS.wordMap_nil, pow_zero, mul_one,
    ClosedDomainIFS.ambientCodingMap, Metric.mem_closedBall,
    Subtype.dist_eq, dist_comm] using h

private def finiteWordAddress {k : ℕ}
    (i : Fin k) (w : List (Fin k)) : ClosedDomainAddress k :=
  fun j => w.getD j i

private theorem finiteWordAddress_prefix {k : ℕ}
    (i : Fin k) (w : List (Fin k)) :
    kAryPrefix (finiteWordAddress i w) w.length = w := by
  apply List.ext_getElem
  · simp only [kAryPrefix_length]
  · intro j hj hj'
    simp only [kAryPrefix, List.getElem_map, List.getElem_range,
      finiteWordAddress]
    exact List.getD_eq_getElem w i hj'

private theorem geometric_precision_schedule
    (ρ C : ℝ) (hρ : 0 < ρ) (hρone : ρ < 1) (hC : 0 < C) :
    ∃ a : ℕ, ∀ r : ℕ, C * ρ ^ (a * (r + 1)) < dyadicRadius r := by
  have ht : Tendsto (fun a : ℕ => ρ ^ a) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρone
  have hmin : 0 < min ((2 : ℝ)⁻¹) (C⁻¹) :=
    lt_min (by norm_num) (inv_pos.mpr hC)
  obtain ⟨a, ha⟩ := (ht.eventually (Iio_mem_nhds hmin)).exists
  have hhalf : ρ ^ a ≤ (2 : ℝ)⁻¹ := (ha.trans_le (min_le_left _ _)).le
  have hhead : C * ρ ^ a < 1 := by
    have hh := mul_lt_mul_of_pos_left
      (ha.trans_le (min_le_right _ _)) hC
    simpa only [mul_inv_cancel₀ hC.ne'] using hh
  refine ⟨a, fun r => ?_⟩
  have hpower : (ρ ^ a) ^ r ≤ ((2 : ℝ)⁻¹) ^ r :=
    pow_le_pow_left₀ (pow_pos hρ a).le hhalf r
  calc
    C * ρ ^ (a * (r + 1)) = (C * ρ ^ a) * (ρ ^ a) ^ r := by
      rw [pow_mul, pow_succ]
      ring
    _ ≤ (C * ρ ^ a) * ((2 : ℝ)⁻¹) ^ r :=
      mul_le_mul_of_nonneg_left hpower (mul_pos hC (pow_pos hρ a)).le
    _ < 1 * ((2 : ℝ)⁻¹) ^ r :=
      mul_lt_mul_of_pos_right hhead (by positivity)
    _ = dyadicRadius r := by simp only [one_mul, dyadicRadius]

private def attractorFiniteIndices {n k : ℕ}
    (hub : List (Fin k) → Fin n → ℚ) (a : ℕ) (r : ℕ) : List ℕ :=
  (equalRatioFiniteWordsList k (a * (r + 1))).map
    (fun w => equalRatioRationalIndex (hub w))

private theorem attractorFiniteIndices_computable {n k : ℕ}
    (hub : List (Fin k) → Fin n → ℚ) (a : ℕ)
    (hhub : Computable hub) :
    Computable (attractorFiniteIndices hub a) := by
  have hdepth := (Primrec.nat_mul.comp (Primrec.const a) Primrec.succ).to_comp
  have hwords := (equalRatioFiniteWordsList_computable k).comp hdepth
  have hindex := (equalRatioRationalIndex_computable n).comp hhub
  have hvalue := hindex.comp (Computable.snd (α := ℕ) (β := List (Fin k)))
  have hmap := computable_finiteList_map
    (fun r : ℕ => equalRatioFiniteWordsList k (a * (r + 1))) hwords
    (fun z : ℕ × List (Fin k) => equalRatioRationalIndex (hub z.2)) hvalue
  exact hmap.of_eq fun _ => rfl

/-- Represented domain generators and inclusion yield computable rational
finite approximations to the attractor at every dyadic precision. All
finite-level data are derived. Lutz--Mayordomo, Theorem 6.1. -/
theorem EuclideanComputableClosedDomainIFS.finite_approximations
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    ∃ Q : ℕ → List ℕ, Computable Q ∧
      (∀ r j, j ∈ Q r → ∃ y ∈ closedDomainAttractorAmbient S,
        dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r) ∧
      (∀ r y, y ∈ closedDomainAttractorAmbient S →
        ∃ j ∈ Q r,
          dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r) := by
  obtain ⟨A, hA⟩ := exists_variableRatioApproximation_of_computable_ratios
    (∅ : Set ℕ) S.ratios hS.ratios_computable
  obtain ⟨hub, hhub, herror⟩ :=
    hS.closedDomainRepresentation.exists_computable_hub A 0 0
  have hhubComp : Computable hub := computable_of_computableIn_empty hhub
  obtain ⟨B, hB, hdisplacement⟩ := hS.rational_displacement_bound
  have hBReal : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hR :
      S.invariantRadiusAt (hS.domainPresentation.presentation.ι 0) ≤ (B : ℝ) := by
    unfold ClosedDomainIFS.invariantRadiusAt
    apply (div_le_iff₀ (sub_pos.mpr S.ratios.maxRatio_lt_one)).mpr
    simpa only [mul_comm] using hdisplacement
  obtain ⟨a, ha⟩ := geometric_precision_schedule S.ratios.maxRatio
    ((B : ℝ) + 1) S.ratios.maxRatio_pos S.ratios.maxRatio_lt_one
    (by linarith only [hBReal])
  have hpoint (T : ClosedDomainAddress k) (m : ℕ) :
      dist (rationalEuclideanPoint (hub (kAryPrefix T m)))
        (S.ambientCodingMap T) <
      ((B : ℝ) + 1) * S.ratios.maxRatio ^ m := by
    have hh := herror (kAryPrefix T m)
    have hratio :
        variableWordRatio S.ratios (kAryPrefix T m) ≤
          S.ratios.maxRatio ^ m := by
      simpa only [kAryPrefix_length] using
        (variableWordRatio_bounds S.ratios (kAryPrefix T m)).2
    have hscaled := mul_le_mul_of_nonneg_left hratio
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have htail := S.prefix_approximation_distance_at
      (hS.domainPresentation.presentation.ι 0) T m
    have htriangle := dist_triangle
      (rationalEuclideanPoint (hub (kAryPrefix T m)))
      (S.wordMap (kAryPrefix T m)
        (hS.domainPresentation.presentation.ι 0) : VariableRatioSpace n)
      (S.ambientCodingMap T)
    have hpow := pow_pos S.ratios.maxRatio_pos m
    change dist (rationalEuclideanPoint (hub (kAryPrefix T m)))
      (S.wordMap (kAryPrefix T m)
        (hS.domainPresentation.presentation.ι 0) : VariableRatioSpace n) <
      (dyadicRadius 0 / 2) *
        variableWordRatio S.ratios (kAryPrefix T m) at hh
    simp only [dyadicRadius, pow_zero] at hh
    have ht :
        dist (S.wordMap (kAryPrefix T m)
          (hS.domainPresentation.presentation.ι 0) : VariableRatioSpace n)
          (S.ambientCodingMap T) ≤
        S.invariantRadiusAt (hS.domainPresentation.presentation.ι 0) *
          S.ratios.maxRatio ^ m := by
      simpa only [Subtype.dist_eq, ClosedDomainIFS.ambientCodingMap] using htail
    have hRscaled := mul_le_mul_of_nonneg_right hR hpow.le
    nlinarith only [htriangle, hh, hscaled, ht, hpow, hRscaled]
  refine ⟨attractorFiniteIndices hub a,
    attractorFiniteIndices_computable hub a hhubComp, ?_, ?_⟩
  · intro r j hj
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hj
    have hlen : w.length = a * (r + 1) :=
      (equalRatioFiniteWordsList_mem k (a * (r + 1)) w).mp hw
    have hk : 0 < k := lt_of_lt_of_le (by decide) S.ratios.card_ge_two
    refine ⟨S.ambientCodingMap (finiteWordAddress ⟨0, hk⟩ w),
      ⟨finiteWordAddress ⟨0, hk⟩ w, rfl⟩, ?_⟩
    rw [equalRatioRationalIndex_center]
    have h := hpoint (finiteWordAddress ⟨0, hk⟩ w) w.length
    rw [finiteWordAddress_prefix, hlen] at h
    exact (h.trans (ha r)).le
  · rintro r y ⟨T, rfl⟩
    refine ⟨equalRatioRationalIndex (hub (kAryPrefix T (a * (r + 1)))),
      List.mem_map.mpr ⟨kAryPrefix T (a * (r + 1)),
        (equalRatioFiniteWordsList_mem k (a * (r + 1)) _).mpr
          (kAryPrefix_length T _), rfl⟩, ?_⟩
    rw [equalRatioRationalIndex_center]
    exact ((hpoint T (a * (r + 1))).trans (ha r)).le

/-- The distance to the attractor of a Euclidean computable closed-domain
system is computable on the ambient rational ideal sequence.
Lutz--Mayordomo, Theorem 6.1, attributed to Kamo and Kawamura. -/
theorem EuclideanComputableClosedDomainIFS.attractor_distance_computable
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    ComputableEuclideanFunction n
      (fun x => Metric.infDist x (closedDomainAttractorAmbient S)) := by
  obtain ⟨Q, hQ, hnear, hdense⟩ := hS.finite_approximations
  exact computableEuclideanFunction_infDist_of_finiteApproximations
    n (closedDomainAttractorAmbient S)
    (closedDomainAttractorAmbient_nonempty S) Q hQ hnear hdense

/-- The attractor is a computable Euclidean closed set.
Lutz--Mayordomo, Theorem 6.1. -/
theorem EuclideanComputableClosedDomainIFS.attractor_computable
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    ComputableEuclideanClosedSet n (closedDomainAttractorAmbient S) :=
  ⟨closedDomainAttractorAmbient_closed S, hS.attractor_distance_computable⟩

/-- The attractor has an explicitly constructed positive rational
containing ball. Lutz--Mayordomo, Theorem 6.1. -/
theorem EuclideanComputableClosedDomainIFS.attractor_rational_bounding_ball
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    ∃ R : ℚ, 0 < R ∧ closedDomainAttractorAmbient S ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ) := by
  obtain ⟨Q, hQ, hnear, hdense⟩ := hS.finite_approximations
  exact finiteNets_rational_bounding_ball Q hdense

/-- The attractor admits complete effective finite-cover search.
The distance algorithm and a derived rational ball supply the data.
Lutz--Mayordomo, Theorem 6.1 and Corollary 6.2. -/
theorem EuclideanComputableClosedDomainIFS.attractor_coverData
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    Nonempty (ComputableCompactCoverData n (closedDomainAttractorAmbient S)) := by
  obtain ⟨R, hR, hball⟩ := hS.attractor_rational_bounding_ball
  have hzero : rationalEuclideanPoint (0 : Fin n → ℚ) =
      (0 : EuclideanSpace ℝ (Fin n)) := by
    ext i
    simp [rationalEuclideanPoint]
  apply exists_computableCompactCoverData_of_computableDistance
    (closedDomainAttractorAmbient_compact S) hS.attractor_distance_computable
    (0 : Fin n → ℚ) R
  simpa only [hzero] using hball

/-- The attractor is effectively compact in the empty oracle.
Lutz--Mayordomo, Corollary 6.2. -/
theorem EuclideanComputableClosedDomainIFS.attractor_effectivelyCompact
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    EffectivelyCompactIn n (∅ : Set ℕ) (closedDomainAttractorAmbient S) := by
  obtain ⟨D⟩ := hS.attractor_coverData
  exact effectivelyCompactIn_of_coverData (closedDomainAttractorAmbient_compact S) D

/-- Hausdorff dimension of the computable attractor is its supremal
unrelativized lower point dimension. This is the native point-to-set
form of constructive dimension equality.
Lutz--Mayordomo, Corollary 6.2. -/
theorem EuclideanComputableClosedDomainIFS.attractor_dimH_eq
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    _root_.dimH (closedDomainAttractorAmbient S) =
      ⨆ x ∈ closedDomainAttractorAmbient S,
        (staticPointDimensions (euclideanPresentation n) (∅ : Set ℕ) x).1 :=
  hS.attractor_effectivelyCompact.pointToSet

private abbrev intervalBallPair := (ℕ × ℚ) × (ℕ × ℚ)

private def nonexpansiveBallRelation
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : Presentation X) (Q : Presentation Y) (f : X → Y)
    (bc : intervalBallPair) : Prop :=
  0 < bc.1.2 ∧ 0 < bc.2.2 ∧
    dist (f (P.ι bc.1.1)) (Q.ι bc.2.1) <
      ((bc.2.2 - bc.1.2 : ℚ) : ℝ)

private theorem nonexpansiveBallRelation_re
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : Presentation X) (Q : Presentation Y) (f : X → Y)
    (hf : IsComputableRealFamilyIn (∅ : Set ℕ)
      (fun ij : ℕ × ℕ => dist (f (P.ι ij.1)) (Q.ι ij.2))) :
    IsREIn (∅ : Set ℕ) (nonexpansiveBallRelation P Q f) := by
  have hs : Computable (fun bc : intervalBallPair => bc.1) :=
    Computable.fst
  have ht : Computable (fun bc : intervalBallPair => bc.2) :=
    Computable.snd
  have hsi := Computable.fst.comp hs
  have hsr := Computable.snd.comp hs
  have hti := Computable.fst.comp ht
  have htr := Computable.snd.comp ht
  have hsub := computable₂_ratSub.comp htr hsr
  have hargs := (hsi.pair hti).pair hsub
  have hbound := (birkhoff_computableIn_lt (∅ : Set ℕ)
    (fun ij : ℕ × ℕ => dist (f (P.ι ij.1)) (Q.ι ij.2)) hf).comp
      hargs.computableIn
  have hlt := ComputableReals.primrec_ratLt.decide.to_comp
  have hsp := hlt.comp (Computable.const (0 : ℚ)) hsr
  have htp := hlt.comp (Computable.const (0 : ℚ)) htr
  have hsource : IsREIn (∅ : Set ℕ)
      (fun bc : intervalBallPair => 0 < bc.1.2) :=
    isREIn_of_computable_decide hsp
  have htarget : IsREIn (∅ : Set ℕ)
      (fun bc : intervalBallPair => 0 < bc.2.2) :=
    isREIn_of_computable_decide htp
  exact hsource.and (htarget.and hbound)

private theorem represented_of_nonexpansive_imageDistances
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : Presentation X) (Q : Presentation Y) (f : X → Y)
    (hL : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hf : IsComputableRealFamilyIn (∅ : Set ℕ)
      (fun ij : ℕ × ℕ => dist (f (P.ι ij.1)) (Q.ι ij.2))) :
    IsRepresentedMapIn P Q (∅ : Set ℕ) f := by
  refine ⟨nonexpansiveBallRelation P Q f,
    nonexpansiveBallRelation_re P Q f hf, ?_, ?_⟩
  · intro b c hbc
    rcases hbc with ⟨hb, hc, hcenter⟩
    simp only [Rat.cast_sub] at hcenter
    refine ⟨hb, hc, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hnear : dist x (P.ι b.1) < (b.2 : ℝ) :=
      Metric.mem_ball.mp hx
    have himage := hL x (P.ι b.1)
    have htriangle := dist_triangle (f x) (f (P.ι b.1)) (Q.ι c.1)
    exact Metric.mem_ball.mpr (by linarith only [hnear, himage,
      hcenter, htriangle])
  · intro x c hx
    have hnear : dist (f x) (Q.ι c.1) < (c.2 : ℝ) :=
      Metric.mem_ball.mp hx
    have hcpos : (0 : ℚ) < c.2 := by
      exact_mod_cast (lt_of_le_of_lt dist_nonneg hnear)
    obtain ⟨p, hp⟩ := exists_dyadicRadius_lt
      (show 0 < ((c.2 : ℝ) - dist (f x) (Q.ι c.1)) / 4 by
        linarith only [hnear])
    obtain ⟨j, hj⟩ := (Metric.denseRange_iff.mp P.dense)
      x (dyadicRadius p / 2)
      (div_pos (dyadicRadius_pos p) (by norm_num))
    have himage : dist (f (P.ι j)) (f x) < dyadicRadius p / 2 :=
      (hL (P.ι j) x).trans_lt
        (by simpa only [dist_comm] using hj)
    have htriangle := dist_triangle (f (P.ι j)) (f x) (Q.ι c.1)
    refine ⟨(j, halfPowQ p), ?_, ?_⟩
    · refine ⟨?_, hcpos, ?_⟩
      · have hpos : (0 : ℝ) < ((halfPowQ p : ℚ) : ℝ) := by
          rw [halfPowQ_cast]
          exact dyadicRadius_pos p
        exact_mod_cast hpos
      · simp only [Rat.cast_sub, halfPowQ_cast]
        linarith only [himage, htriangle, hp, dyadicRadius_pos p]
    · change dist x (P.ι j) < ((halfPowQ p : ℚ) : ℝ)
      rw [halfPowQ_cast]
      linarith only [hj, dyadicRadius_pos p]

private theorem intervalEuclidean_dist
    (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

private def middleThirdsStep (i : Fin 2) (x : closedUnitInterval) :
    closedUnitInterval :=
  ⟨WithLp.toLp 2
      (fun _ : Fin 1 => (x.1 0 + 2 * (i.val : ℝ)) / 3), by
    change 0 ≤ (x.1 0 + 2 * (i.val : ℝ)) / 3 ∧
      (x.1 0 + 2 * (i.val : ℝ)) / 3 ≤ 1
    have hiNat : i.val ≤ 1 := by omega
    have hi : (i.val : ℝ) ≤ 1 := by exact_mod_cast hiNat
    constructor <;>
      nlinarith [x.2.1, x.2.2, Nat.cast_nonneg (α := ℝ) i.val]⟩

/-- The middle-thirds system has two contraction ratios, both equal to
one third. Lutz--Mayordomo, Section 5 and Theorem 6.1. -/
def middleThirdsRatios : VariableRatioSystem 2 where
  card_ge_two := le_rfl
  ratio := fun _ => (1 / 3 : ℝ)
  ratio_pos := by intro i; norm_num
  ratio_lt_one := by intro i; norm_num

/-- The similarities on the closed unit interval have translations zero
and two thirds and ratio one third.
Lutz--Mayordomo, Theorem 6.1, a nonempty computable system. -/
def middleThirdsIFS : ClosedDomainIFS 1 2 where
  dimension_pos := by decide
  ratios := middleThirdsRatios
  domain := closedUnitInterval
  domain_closed := closedUnitInterval_computable.1
  domain_nonempty := ⟨0, by simp [closedUnitInterval]⟩
  step := middleThirdsStep
  step_dist := by
    intro i x y
    simp only [Subtype.dist_eq, intervalEuclidean_dist]
    change |(x.1 0 + 2 * (i.val : ℝ)) / 3 -
        (y.1 0 + 2 * (i.val : ℝ)) / 3| =
      (1 / 3 : ℝ) * |x.1 0 - y.1 0|
    have hsub : (x.1 0 + 2 * (i.val : ℝ)) / 3 -
        (y.1 0 + 2 * (i.val : ℝ)) / 3 =
        (x.1 0 - y.1 0) / 3 := by ring
    rw [hsub, abs_div]
    norm_num; ring

/-- The coordinate formula identifies both middle-thirds generators.
Lutz--Mayordomo, Theorem 6.1. -/
theorem middleThirdsIFS_step_coordinate
    (i : Fin 2) (x : middleThirdsIFS.domain) :
    (middleThirdsIFS.step i x).1 0 =
      (x.1 0 + 2 * (i.val : ℝ)) / 3 := rfl

private theorem interval_ratAbs_computable :
    Computable (fun q : ℚ => |q|) := by
  have hle := ComputableReals.primrec_ratLe.decide.to_comp
  have htest := hle.comp (Computable.const (0 : ℚ)) Computable.id
  have h := Computable.cond htest Computable.id
    ComputableReals.computable_ratNeg
  exact h.of_eq fun q => by
    by_cases hq : (0 : ℚ) ≤ q
    · simp [hq, abs_of_nonneg hq]
    · simp [hq, abs_of_neg (lt_of_not_ge hq)]

private def middleThirdsImageDistanceApprox
    (q : (ℕ × Fin 1) × ℕ → ℚ) (i : Fin 2)
    (z : (ℕ × ℕ) × ℕ) : ℚ :=
  |(q ((z.1.1, 0), z.2 + 2) + 2 * (i.val : ℚ)) / 3 -
    q ((z.1.2, 0), z.2 + 2)|

private theorem middleThirdsImageDistanceApprox_computable
    (q : (ℕ × Fin 1) × ℕ → ℚ) (i : Fin 2)
    (hq : ComputableIn {charOracle (∅ : Set ℕ)} q) :
    ComputableIn {charOracle (∅ : Set ℕ)}
      (middleThirdsImageDistanceApprox q i) := by
  have hij : Computable (fun z : (ℕ × ℕ) × ℕ => z.1) :=
    Computable.fst
  have hj := Computable.fst.comp hij
  have hk := Computable.snd.comp hij
  have hp : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2 + 2) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 2)
  have hja := (hj.pair (Computable.const (0 : Fin 1))).pair hp.to_comp
  have hka := (hk.pair (Computable.const (0 : Fin 1))).pair hp.to_comp
  have hleft := hq.comp hja.computableIn
  have hright := hq.comp hka.computableIn
  have hsum := computable₂_ratAdd.computableIn₂.comp hleft
    (Computable.const (2 * (i.val : ℚ))).computableIn
  have hdiv := computable₂_ratMul.computableIn₂.comp hsum
    (Computable.const (1 / 3 : ℚ)).computableIn
  have hsub := computable₂_ratSub.computableIn₂.comp hdiv hright
  have h := interval_ratAbs_computable.computableIn.comp hsub
  exact h.of_eq fun z => by
    simp only [middleThirdsImageDistanceApprox, div_eq_mul_inv, one_mul]

private theorem middleThirds_imageDistances
    (H : ComputableClosedDomainSequence 1 closedUnitInterval) (i : Fin 2) :
    IsComputableRealFamilyIn (∅ : Set ℕ)
      (fun jk : ℕ × ℕ =>
        dist (middleThirdsStep i (H.point jk.1)) (H.point jk.2)) := by
  obtain ⟨q, hq, hqErr⟩ := H.coordinate_computable
  refine ⟨middleThirdsImageDistanceApprox q i,
    middleThirdsImageDistanceApprox_computable q i hq, ?_⟩
  intro jk p
  have hj := hqErr (jk.1, 0) (p + 2)
  have hk := hqErr (jk.2, 0) (p + 2)
  have hcast : (middleThirdsImageDistanceApprox q i (jk, p) : ℝ) =
      |((q ((jk.1, 0), p + 2) : ℝ) + 2 * (i.val : ℝ)) / 3 -
        (q ((jk.2, 0), p + 2) : ℝ)| := by
    norm_num [middleThirdsImageDistanceApprox]
  have hdist :
      dist (middleThirdsStep i (H.point jk.1)) (H.point jk.2) =
        |((H.point jk.1).1 0 + 2 * (i.val : ℝ)) / 3 -
          (H.point jk.2).1 0| := by
    rw [Subtype.dist_eq, intervalEuclidean_dist]
    rfl
  have habs := abs_abs_sub_abs_le
    (((q ((jk.1, 0), p + 2) : ℝ) + 2 * (i.val : ℝ)) / 3 -
      (q ((jk.2, 0), p + 2) : ℝ))
    (((H.point jk.1).1 0 + 2 * (i.val : ℝ)) / 3 -
      (H.point jk.2).1 0)
  have halgebra :
      (((q ((jk.1, 0), p + 2) : ℝ) + 2 * (i.val : ℝ)) / 3 -
        (q ((jk.2, 0), p + 2) : ℝ)) -
      (((H.point jk.1).1 0 + 2 * (i.val : ℝ)) / 3 -
        (H.point jk.2).1 0) =
      ((q ((jk.1, 0), p + 2) : ℝ) - (H.point jk.1).1 0) / 3 -
        ((q ((jk.2, 0), p + 2) : ℝ) - (H.point jk.2).1 0) := by ring
  rw [halgebra] at habs
  have htriangle := abs_add_le
    (((q ((jk.1, 0), p + 2) : ℝ) - (H.point jk.1).1 0) / 3)
    (-((q ((jk.2, 0), p + 2) : ℝ) - (H.point jk.2).1 0))
  rw [← sub_eq_add_neg, abs_div, abs_neg] at htriangle
  norm_num at htriangle
  have hscale : (2 : ℝ)⁻¹ ^ (p + 2) = dyadicRadius p / 4 := by
    norm_num [dyadicRadius, pow_add]; ring
  change |(middleThirdsImageDistanceApprox q i (jk, p) : ℝ) -
    dist (middleThirdsStep i (H.point jk.1)) (H.point jk.2)| <
      dyadicRadius p
  rw [hcast, hdist]
  rw [hscale] at hj hk
  linarith only [habs, htriangle, hj, hk, dyadicRadius_pos p]

private theorem middleThirds_ratios_computable :
    IsComputableRealFamilyIn (∅ : Set ℕ) middleThirdsRatios.ratio := by
  refine ⟨fun _ : Fin 2 × ℕ => (1 / 3 : ℚ),
    (Computable.const (1 / 3 : ℚ)).computableIn, ?_⟩
  intro i p
  have hcast : ((1 / 3 : ℚ) : ℝ) = 1 / 3 := by norm_num
  change |((1 / 3 : ℚ) : ℝ) - 1 / 3| < dyadicRadius p
  rw [hcast, sub_self, abs_zero]
  exact dyadicRadius_pos p

/-- The middle-thirds IFS has a computable Euclidean domain, represented
ambient inclusion, represented generators, and computable ratios.
Lutz--Mayordomo, Theorem 6.1. -/
theorem middleThirdsIFS_computable :
    Nonempty (EuclideanComputableClosedDomainIFS middleThirdsIFS) := by
  obtain ⟨H⟩ := computableEuclideanClosedSet_denseSequence
    closedUnitInterval_computable
    (show closedUnitInterval.Nonempty from
      ⟨0, by simp [closedUnitInterval]⟩)
  refine ⟨{
    domain_computable := closedUnitInterval_computable
    domainPresentation := {
      presentation := H.presentation
      presentation_computable := H.presentation_computable
      point := H.basePoint
      pointName := H.baseName
      pointName_computable := H.baseName_computable
      pointName_spec := H.baseName_spec
      inclusion_represented := H.inclusion_represented
    }
    generators_represented := ?_
    ratios_computable := middleThirds_ratios_computable
  }⟩
  intro i
  apply represented_of_nonexpansive_imageDistances
    H.presentation H.presentation (middleThirdsStep i)
  · intro x y
    have hd := middleThirdsIFS.step_dist i x y
    change dist (middleThirdsStep i x) (middleThirdsStep i y) =
      (1 / 3 : ℝ) * dist x y at hd
    rw [hd]
    have hnonneg : 0 ≤ dist x y := dist_nonneg
    nlinarith only [hnonneg]
  · exact middleThirds_imageDistances H i

/-- The middle-thirds Cantor attractor has computable distance.
Lutz--Mayordomo, Theorem 6.1. -/
theorem middleThirdsAttractor_distance_computable :
    ComputableEuclideanFunction 1
      (fun x => Metric.infDist x (closedDomainAttractorAmbient middleThirdsIFS)) := by
  obtain ⟨hS⟩ := middleThirdsIFS_computable
  exact hS.attractor_distance_computable

/-- The middle-thirds Cantor attractor is effectively compact without
an oracle. Lutz--Mayordomo, Corollary 6.2. -/
theorem middleThirdsAttractor_effectivelyCompact :
    EffectivelyCompactIn 1 (∅ : Set ℕ)
      (closedDomainAttractorAmbient middleThirdsIFS) := by
  obtain ⟨hS⟩ := middleThirdsIFS_computable
  exact hS.attractor_effectivelyCompact

/-- Hausdorff dimension of the middle-thirds Cantor attractor equals
its supremal unrelativized lower point dimension.
Lutz--Mayordomo, Corollary 6.2. -/
theorem middleThirdsAttractor_dimH_eq :
    _root_.dimH (closedDomainAttractorAmbient middleThirdsIFS) =
      ⨆ x ∈ closedDomainAttractorAmbient middleThirdsIFS,
        (staticPointDimensions (euclideanPresentation 1) (∅ : Set ℕ) x).1 := by
  obtain ⟨hS⟩ := middleThirdsIFS_computable
  exact hS.attractor_dimH_eq

end

end Kolmogorov.PointToSet
