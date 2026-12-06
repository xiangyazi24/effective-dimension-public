/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CompactPointToSet
import KolmogorovMathlib.Oracle.Universal.Enumeration
import Mathlib.Topology.Instances.Rat

/-!
# Finite ideal covers and relative cover-code tests

Stull, "Pinned distance sets using effective dimension", Theorem 5.

The geometric Hausdorff-cover argument yields finite ideal dyadic
covers for compact sets. Each finite ideal cover has a rational-ball
code. Positive oracle enumeration remains valid after intersection
with an arbitrary computable cover-code test. The Kraft-request
construction requires additional effective selection and mass bounds.
-/

namespace Kolmogorov.PointToSet

open Filter TopologicalSpace
open scoped Topology ENNReal Computability

noncomputable section

/-- The rational ball centered at a presentation index with dyadic
radius, using the Primcodable center numbering.
Stull, Theorem 5, rational ideal-ball representation. -/
def compactRationalBallOfIdeal (n : ℕ) (a : ℕ × ℕ) :
    CompactRationalBall n :=
  (((@Encodable.decode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) a.1).getD 0),
    ((2 : ℚ)⁻¹) ^ a.2)

/-- A rational ball obtained from an ideal index and a dyadic
precision represents exactly the corresponding ideal metric ball.
Stull, Theorem 5, finite-cover coding. -/
theorem compactRationalBallOfIdeal_ball (n : ℕ) (a : ℕ × ℕ) :
    compactRationalOpenBall n (compactRationalBallOfIdeal n a) =
      Metric.ball ((euclideanPresentation n).ι a.1)
        (dyadicRadius a.2) := by
  simp [compactRationalOpenBall, compactRationalBallOfIdeal,
    euclideanPresentation, dyadicRadius]

/-- Every finite ideal dyadic cover provides a finite positive-radius
rational-ball cover code. Stull, Theorem 5, cover representation. -/
theorem compactRationalCoverCodes_of_finiteIdeal
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (M : ℕ) (C : Finset (ℕ × ℕ))
    (hC : IsIdealDyadicCover (euclideanPresentation n) F M
      (↑C : Set (ℕ × ℕ))) :
    Encodable.encode
        (C.toList.map (compactRationalBallOfIdeal n)) ∈
      compactRationalCoverCodes n F := by
  classical
  have hpositive :
      ∀ b ∈ C.toList.map (compactRationalBallOfIdeal n),
        (0 : ℚ) < b.2 := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
    change (0 : ℚ) < ((2 : ℚ)⁻¹) ^ a.2
    positivity
  have hcover :
      F ⊆ compactRationalBallUnion n
        (C.toList.map (compactRationalBallOfIdeal n)) := by
    intro x hx
    obtain ⟨a, ha, hball⟩ := Set.mem_iUnion₂.mp (hC.2 hx)
    change x ∈ ⋃ b ∈ C.toList.map (compactRationalBallOfIdeal n),
      compactRationalOpenBall n b
    apply Set.mem_iUnion₂.mpr
    refine ⟨compactRationalBallOfIdeal n a, ?_, ?_⟩
    · exact List.mem_map.mpr
        ⟨a, Finset.mem_toList.mpr ha, rfl⟩
    · rw [compactRationalBallOfIdeal_ball]
      exact hball
  change ∃ balls : List (CompactRationalBall n),
    Encodable.encode balls =
      Encodable.encode
        (C.toList.map (compactRationalBallOfIdeal n)) ∧
      (∀ b ∈ balls, 0 < b.2) ∧
        F ⊆ compactRationalBallUnion n balls
  exact ⟨_, rfl, hpositive, hcover⟩

/-- A compact Euclidean set of Hausdorff dimension below t admits,
at every minimum dyadic precision, a finite ideal cover of
arbitrarily small t-cost. Compactness upgrades the countable
Hausdorff cover to a finite one without increasing cost.
Stull, Theorem 5, finite-cover existence. -/
theorem finiteIdealDyadicCover_of_dimH_lt
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (hcompact : IsCompact F) (t : ℝ)
    (hlt : _root_.dimH F < ENNReal.ofReal t)
    (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Finset (ℕ × ℕ),
      IsIdealDyadicCover (euclideanPresentation n) F M
        (↑C : Set (ℕ × ℕ)) ∧
      idealDyadicCoverCost t (↑C : Set (ℕ × ℕ)) <
        ENNReal.ofReal ε := by
  classical
  obtain ⟨E, hE, hcost⟩ :=
    hausdorffDyadicIdealCover
      (euclideanPresentation n) F t hlt M ε hε
  have hsub :
      F ⊆ ⋃ a : E,
        Metric.ball ((euclideanPresentation n).ι a.val.1)
          (dyadicRadius a.val.2) := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp (hE.2 hx)
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hax⟩
  obtain ⟨T, hT⟩ :=
    hcompact.elim_finite_subcover
      (fun a : E =>
        Metric.ball ((euclideanPresentation n).ι a.val.1)
          (dyadicRadius a.val.2))
      (fun _ => Metric.isOpen_ball) hsub
  let C : Finset (ℕ × ℕ) := T.image Subtype.val
  have hCE : (↑C : Set (ℕ × ℕ)) ⊆ E := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact b.property
  have hinj : Function.Injective
      (fun a : (↑C : Set (ℕ × ℕ)) =>
        (⟨a.val, hCE a.property⟩ : E)) := by
    intro a b hab
    have hval : (a : ℕ × ℕ) = (b : ℕ × ℕ) := by
      exact congrArg (fun z : E => (z : ℕ × ℕ)) hab
    exact Subtype.ext hval
  refine ⟨C, ?_, ?_⟩
  · constructor
    · intro a ha
      exact hE.1 a (hCE ha)
    · intro x hx
      obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp (hT hx)
      exact Set.mem_iUnion₂.mpr
        ⟨a.val, Finset.mem_image.mpr ⟨a, ha, rfl⟩, hax⟩
  · calc
      idealDyadicCoverCost t (↑C : Set (ℕ × ℕ)) ≤
          idealDyadicCoverCost t E := by
        unfold idealDyadicCoverCost
        exact ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun a : E =>
            (2 : ℝ≥0∞) ^ (-t * (a.val.2 : ℝ)))
      _ < ENNReal.ofReal ε := hcost

/-- Compactness and the Hausdorff dimension gap yield finite
positive-radius rational cover codes with arbitrarily fine
dyadic precision and arbitrarily small ideal-cover cost.
Stull, Theorem 5, finite-cover existence and coding. -/
theorem exists_rationalCode_of_dimH_lt
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (hcompact : IsCompact F) (t : ℝ)
    (hlt : _root_.dimH F < ENNReal.ofReal t)
    (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Finset (ℕ × ℕ),
      IsIdealDyadicCover (euclideanPresentation n) F M
        (↑C : Set (ℕ × ℕ)) ∧
      idealDyadicCoverCost t (↑C : Set (ℕ × ℕ)) <
        ENNReal.ofReal ε ∧
      Encodable.encode
          (C.toList.map (compactRationalBallOfIdeal n)) ∈
        compactRationalCoverCodes n F := by
  obtain ⟨C, hcover, hcost⟩ :=
    finiteIdealDyadicCover_of_dimH_lt
      n F hcompact t hlt M ε hε
  exact ⟨C, hcover, hcost,
    compactRationalCoverCodes_of_finiteIdeal n F M C hcover⟩

/-- The positive cover-code predicate remains enumerable
relative to the prescribed oracle after a computable test
depending uniformly on a precision parameter.
Stull, Theorem 5, semidecision of acceptable finite covers. -/
theorem EffectivelyCompactIn.coverCodesAndTest
    {n : ℕ} {A : Set ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : EffectivelyCompactIn n A F)
    (test : ℕ × ℕ → Bool) (htest : Computable test) :
    IsREIn A (fun p : ℕ × ℕ =>
      p.2 ∈ compactRationalCoverCodes n F ∧
        test p = true) := by
  have hsecond : Computable (fun p : ℕ × ℕ => p.2) :=
    Computable.snd
  have hcodes :
      IsREIn A (fun p : ℕ × ℕ =>
        p.2 ∈ compactRationalCoverCodes n F) :=
    hF.2.comp hsecond.computableIn
  have htestDecide :
      Computable (fun p : ℕ × ℕ =>
        decide (test p = true)) := by
    exact htest.of_eq (fun p => by
      cases h : test p <;> simp)
  exact hcodes.and (isREIn_of_computable_decide htestDecide)

/-- Every computably filtered rational-cover predicate has a
single A-relative optional enumeration, uniform in the
precision parameter. Stull, Theorem 5, cover search. -/
theorem EffectivelyCompactIn.coverCodesAndTestEnumeration
    {n : ℕ} {A : Set ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : EffectivelyCompactIn n A F)
    (test : ℕ × ℕ → Bool) (htest : Computable test) :
    ∃ e : ℕ → Option (ℕ × ℕ),
      IsEnumerationIn A
        (fun p : ℕ × ℕ =>
          p.2 ∈ compactRationalCoverCodes n F ∧
            test p = true) e := by
  exact (relative_enumeration A _).mp
    (hF.coverCodesAndTest test htest)

/-- A summable request certificate at exponent t is also a
certificate at every larger exponent s, because all dyadic
precision levels are nonnegative. Stull, Theorem 5,
monotonicity of the coding exponent. -/
noncomputable def CompactOracleCoverRequests.monoExponent
    {n : ℕ} {A : Set ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    {t s : ℝ} (h : CompactOracleCoverRequests n A F t)
    (hts : t ≤ s) : CompactOracleCoverRequests n A F s := by
  refine ⟨h.covers, h.covers_cover, h.requests,
    h.requests_computable, h.requests_mass,
    h.overhead, ?_⟩
  intro M a ha
  obtain ⟨j, length, hreq, hlen⟩ := h.requests_cover M a ha
  refine ⟨j, length, hreq, ?_⟩
  calc
    (length : ℝ) ≤ t * (a.2 : ℝ) + h.overhead := hlen
    _ ≤ s * (a.2 : ℝ) + h.overhead :=
      add_le_add
        (mul_le_mul_of_nonneg_right hts (Nat.cast_nonneg _))
        le_rfl

/-- A request certificate for a larger set also covers each
subset, without modifying its oracle request stream.
Stull, Theorem 5, monotonicity in the compact set. -/
noncomputable def CompactOracleCoverRequests.monoSet
    {n : ℕ} {A : Set ℕ}
    {F G : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ} (h : CompactOracleCoverRequests n A G s)
    (hFG : F ⊆ G) : CompactOracleCoverRequests n A F s := by
  refine ⟨h.covers, ?_, h.requests, h.requests_computable,
    h.requests_mass, h.overhead, h.requests_cover⟩
  intro M
  exact ⟨(h.covers_cover M).1,
    hFG.trans (h.covers_cover M).2⟩

/-- To establish prescribed-oracle point-to-set equality,
it is enough to construct Kraft-request certificates for
rational exponents strictly above Hausdorff dimension.
Stull, Theorem 5, rational-exponent reduction. -/
theorem EffectivelyCompactIn.pointToSet_of_rationalCoverRequests
    {n : ℕ} {A : Set ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : EffectivelyCompactIn n A F)
    (hrequests : ∀ t : ℚ, 0 ≤ t →
      _root_.dimH F < ENNReal.ofReal (t : ℝ) →
        CompactOracleCoverRequests n A F (t : ℝ)) :
    _root_.dimH F =
      ⨆ x ∈ F,
        (staticPointDimensions (euclideanPresentation n) A x).1 := by
  apply hF.pointToSet_of_coverRequests
  intro s _ hlt
  have hfinite : _root_.dimH F ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt.le
  have hreal : (_root_.dimH F).toReal < s :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mp hlt
  have hbetween :
      ∃ t : ℚ, (_root_.dimH F).toReal < (t : ℝ) ∧ (t : ℝ) < s :=
    exists_rat_btwn hreal
  let t : ℚ := Classical.choose hbetween
  have htleft : (_root_.dimH F).toReal < (t : ℝ) :=
    (Classical.choose_spec hbetween).1
  have htright : (t : ℝ) < s :=
    (Classical.choose_spec hbetween).2
  have htnonneg : (0 : ℚ) ≤ t := by
    exact_mod_cast
      (le_trans ENNReal.toReal_nonneg htleft.le)
  have htgap : _root_.dimH F < ENNReal.ofReal (t : ℝ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr htleft
  exact (hrequests t htnonneg htgap).monoExponent htright.le

/-- The empty set has an oracle-computable empty stream
of zero Kraft mass and empty ideal covers at every
precision. Stull, Theorem 5, empty-set case. -/
noncomputable def compactOracleCoverRequests_empty
    (n : ℕ) (A : Set ℕ) (s : ℝ) :
    CompactOracleCoverRequests n A
      (∅ : Set (EuclideanSpace ℝ (Fin n))) s := by
  refine ⟨(fun _ => ∅), ?_, (fun _ => none), ?_, ?_, 0, ?_⟩
  · intro M
    simp [IsIdealDyadicCover]
  · exact (Computable.const
      (none : Option (BitString × ℕ))).computableIn
  · simp [oracleRequestMass]
  · intro M a ha
    exact False.elim ha

/-- Prescribed-oracle point-to-set equality for an empty
effectively compact Euclidean set. Stull, Theorem 5,
empty-set case. -/
theorem EffectivelyCompactIn.pointToSet_empty
    {n : ℕ} {A : Set ℕ}
    (hF : EffectivelyCompactIn n A
      (∅ : Set (EuclideanSpace ℝ (Fin n)))) :
    _root_.dimH
        (∅ : Set (EuclideanSpace ℝ (Fin n))) =
      ⨆ x ∈ (∅ : Set (EuclideanSpace ℝ (Fin n))),
        (staticPointDimensions (euclideanPresentation n) A x).1 := by
  apply hF.pointToSet_of_coverRequests
  intro s _ _
  exact compactOracleCoverRequests_empty n A s

end

end Kolmogorov.PointToSet
