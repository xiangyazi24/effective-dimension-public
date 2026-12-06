/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import KolmogorovMathlib.Oracle.Basic
import KolmogorovMathlib.Oracle.KraftChaitin
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.Linarith

/-!
# Effective compactness and prescribed-oracle point dimensions

Finite rational open-ball covers provide a positive relative notion of
effective compactness. Dyadic cover requests give a uniform bound on
lower point dimensions for one prescribed oracle.

Reference: D. M. Stull, "Pinned distance sets using effective dimension,"
Theorem 5; Hausdorff point-to-set principle.
-/

namespace Kolmogorov.PointToSet

open Filter TopologicalSpace
open scoped Topology ENNReal Computability

/-- A rational Euclidean ball is described by a rational vector and
a rational radius. Stull, Theorem 5. -/
abbrev CompactRationalBall (n : ℕ) := (Fin n → ℚ) × ℚ

/-- The open Euclidean ball with a specified rational center and
radius. Stull, Theorem 5. -/
noncomputable def compactRationalOpenBall (n : ℕ)
    (b : CompactRationalBall n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball
    ((EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun i : Fin n => (b.1 i : ℝ)))
    (b.2 : ℝ)

/-- The open set represented by a finite list of rational balls.
Stull, Theorem 5. -/
noncomputable def compactRationalBallUnion (n : ℕ)
    (balls : List (CompactRationalBall n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ b ∈ balls, compactRationalOpenBall n b

/-- Natural-number codes of finite positive-radius rational open-ball
covers of a Euclidean set. Stull, Theorem 5. -/
noncomputable def compactRationalCoverCodes (n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) : Set ℕ :=
  {code | ∃ balls : List (CompactRationalBall n),
    Encodable.encode balls = code ∧
      (∀ b ∈ balls, 0 < b.2) ∧
      F ⊆ compactRationalBallUnion n balls}

/-- A compact Euclidean set is effectively compact relative to A
when the positive predicate of its finite rational open-ball
cover codes is A-enumerable. This is the cover-oracle hypothesis
of Stull, Theorem 5. -/
def EffectivelyCompactIn (n : ℕ) (A : Set ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact F ∧
    IsREIn A (fun code : ℕ => code ∈ compactRationalCoverCodes n F)

/-- Relative effective compactness includes ordinary compactness.
Stull, Theorem 5. -/
theorem EffectivelyCompactIn.isCompact {n : ℕ} {A : Set ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : EffectivelyCompactIn n A F) : IsCompact F :=
  hF.1

/-- The finite rational-cover predicate has a total optional
enumeration relative to its prescribed oracle.
Stull, Theorem 5. -/
theorem EffectivelyCompactIn.coverEnumeration {n : ℕ}
    {A : Set ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : EffectivelyCompactIn n A F) :
    ∃ e : ℕ → Option ℕ,
      IsEnumerationIn A
        (fun code : ℕ => code ∈ compactRationalCoverCodes n F) e := by
  exact (relative_enumeration A
    (fun code : ℕ => code ∈ compactRationalCoverCodes n F)).mp hF.2

/-- Effective compactness persists upon enlarging the cover oracle
in the Turing degrees. Stull, Theorem 5. -/
theorem EffectivelyCompactIn.monoOracle {n : ℕ}
    {A B : Set ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : charOracle A ≤ᵀ charOracle B)
    (hF : EffectivelyCompactIn n A F) :
    EffectivelyCompactIn n B F :=
  ⟨hF.1, hF.2.mono_oracle hAB⟩

/-- The Hausdorff dimension of every Euclidean set is bounded by
its supremal lower point dimension for each chosen oracle.
This is the arbitrary-oracle inequality of the point-to-set
principle, used in Stull, Theorem 5. -/
theorem compactOracle_hausdorff_le_pointSup (n : ℕ)
    (A : Set ℕ) (F : Set (EuclideanSpace ℝ (Fin n))) :
    _root_.dimH F ≤
      ⨆ x ∈ F, (staticPointDimensions (euclideanPresentation n) A x).1 :=
  hausdorffLeSupPointDimension (euclideanPresentation n) F A

/-- An ideal dyadic cover that has one uniform oracle-complexity
bound at every precision bounds the supremum of lower point
dimensions. Stull, Theorem 5, coding implication. -/
theorem compactOracle_pointSup_le_of_dyadicCovers (n : ℕ)
    (A : Set ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (s c : ℝ) (covers : ℕ → Set (ℕ × ℕ))
    (hcover : ∀ M : ℕ,
      IsIdealDyadicCover (euclideanPresentation n) F M (covers M))
    (hcost : ∀ (M : ℕ) (a : ℕ × ℕ), a ∈ covers M →
      (oracleNatComplexity A a.1 : ℝ) ≤
        s * (a.2 : ℝ) + c) :
    (⨆ x ∈ F, (staticPointDimensions (euclideanPresentation n) A x).1) ≤
      ENNReal.ofReal s := by
  classical
  let P := euclideanPresentation n
  apply iSup₂_le
  intro x hx
  have hex : ∀ M : ℕ, ∃ a ∈ covers M,
      dist (P.ι a.1) x < dyadicRadius a.2 := by
    intro M
    obtain ⟨a, ha, hax⟩ :=
      Set.mem_iUnion₂.mp ((hcover M).2 hx)
    exact ⟨a, ha, by simpa only [Metric.mem_ball, dist_comm] using hax⟩
  choose a ha hax using hex
  have hr : Tendsto (fun M => (a M).2) atTop atTop :=
    tendsto_atTop_mono
      (fun M => (hcover M).1 _ (ha M)) tendsto_id
  have hdpos : ∀ M : ℕ, 0 < dyadicRadius (a M).2 := by
    intro M
    unfold dyadicRadius
    positivity
  have hdyadic : Tendsto dyadicRadius atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m)
      atTop (𝓝 (0 : ℝ))
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hscale :
      Tendsto (fun M => dyadicRadius (a M).2)
        atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hdyadic.comp hr,
      Eventually.of_forall (fun M => Set.mem_Ioi.mpr (hdpos M))⟩
  have hrealr :
      Tendsto (fun M => ((a M).2 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hlim :
      Tendsto (fun M =>
          ENNReal.ofReal (s + c / ((a M).2 : ℝ)))
        atTop (𝓝 (ENNReal.ofReal s)) := by
    apply ENNReal.tendsto_ofReal
    simpa only [add_zero] using
      tendsto_const_nhds.add
        (Tendsto.const_div_atTop hrealr c)
  have hnorm : ∀ᶠ M in atTop,
      normalizedPrecisionComplexity P A x
          (dyadicRadius (a M).2) ≤
        ENNReal.ofReal (s + c / ((a M).2 : ℝ)) := by
    filter_upwards [hr.eventually (eventually_ge_atTop 1)]
      with M hM
    have hpos : (0 : ℝ) < (a M).2 := by
      exact_mod_cast hM
    have hprec :
        precisionComplexityNat P A x
            (dyadicRadius (a M).2) ≤
          oracleNatComplexity A (a M).1 := by
      have hb : precisionComplexity P A x
            (dyadicRadius (a M).2) ≤
          (oracleNatComplexity A (a M).1 : ℕ∞) :=
        iInf_le_of_le _ (iInf_le_of_le (hax M) le_rfl)
      exact (ENat.toNat_le_toNat hb
        (ENat.natCast_ne_top _)).trans_eq
        (ENat.toNat_natCast _)
    have hlinear :
        (precisionComplexityNat P A x
          (dyadicRadius (a M).2) : ℝ) ≤
          s * (a M).2 + c := by
      have hcast :
          (precisionComplexityNat P A x
            (dyadicRadius (a M).2) : ℝ) ≤
            (oracleNatComplexity A (a M).1 : ℝ) := by
        exact_mod_cast hprec
      exact hcast.trans (hcost M _ (ha M))
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      P A x _ hM]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (s * ((a M).2 : ℝ) + c) /
             ((a M).2 : ℝ) :=
        div_le_div_of_nonneg_right hlinear hpos.le
      _ = s + c / ((a M).2 : ℝ) := by field_simp
  change liminf (normalizedPrecisionComplexity P A x)
      (𝓝[>] (0 : ℝ)) ≤ _
  calc
    _ ≤ liminf (fun M =>
        normalizedPrecisionComplexity P A x
          (dyadicRadius (a M).2)) atTop :=
      hscale.liminf_le_liminf_comp
    _ ≤ liminf (fun M =>
        ENNReal.ofReal (s + c / ((a M).2 : ℝ))) atTop :=
      liminf_le_liminf hnorm
    _ = ENNReal.ofReal s := hlim.liminf_eq

/-- Oracle-relative dyadic cover requests name an ideal index with
a code length bounded by a linear function of its precision,
using one request stream for all covers and all points.
This is the Kraft–Chaitin premise of Stull, Theorem 5. -/
structure CompactOracleCoverRequests (n : ℕ) (A : Set ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ) where
  covers : ℕ → Set (ℕ × ℕ)
  covers_cover : ∀ M : ℕ,
    IsIdealDyadicCover (euclideanPresentation n) F M (covers M)
  requests : ℕ → Option (BitString × ℕ)
  requests_computable : ComputableIn {charOracle A} requests
  requests_mass : oracleRequestMass requests ≤ 1
  overhead : ℝ
  requests_cover : ∀ (M : ℕ) (a : ℕ × ℕ),
    a ∈ covers M →
      ∃ (j length : ℕ),
        requests j = some (natBits a.1, length) ∧
          (length : ℝ) ≤ s * (a.2 : ℝ) + overhead

/-- A single relatively computable request stream with finite Kraft
mass bounds point dimensions for the same oracle.
Stull, Theorem 5, prefix-free center coding. -/
theorem CompactOracleCoverRequests.pointSup_le {n : ℕ}
    {A : Set ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ} (h : CompactOracleCoverRequests n A F s) :
    (⨆ x ∈ F,
      (staticPointDimensions (euclideanPresentation n) A x).1) ≤
        ENNReal.ofReal s := by
  obtain ⟨c, hc⟩ := oracle_kraftChaitin_bound
    A h.requests h.requests_computable h.requests_mass
  apply compactOracle_pointSup_le_of_dyadicCovers
    n A F s (h.overhead + (c : ℝ)) h.covers h.covers_cover
  intro M a ha
  obtain ⟨j, length, hreq, hlength⟩ := h.requests_cover M a ha
  have hnat : oracleNatComplexity A a.1 ≤ length + c := by
    simpa only [oracleNatComplexity] using
      (hc j (natBits a.1) length hreq)
  have hreal :
      (oracleNatComplexity A a.1 : ℝ) ≤
        (length : ℝ) + (c : ℝ) := by
    exact_mod_cast hnat
  linarith only [hreal, hlength]

/-- If one prescribed oracle can enumerate summably coded dyadic
covers above every exponent exceeding the Hausdorff dimension,
its lower point dimensions have the correct global upper bound.
Stull, Theorem 5, limiting step. -/
theorem compactOracle_pointSup_le_of_coverRequests (n : ℕ)
    (A : Set ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (hrequests : ∀ s : ℝ,
      0 ≤ s → _root_.dimH F < ENNReal.ofReal s →
      CompactOracleCoverRequests n A F s) :
    (⨆ x ∈ F,
      (staticPointDimensions (euclideanPresentation n) A x).1) ≤
        _root_.dimH F := by
  classical
  by_cases htop : (_root_.dimH F : ℝ≥0∞) = ⊤
  · rw [htop]
    exact (le_top :
      (⨆ x ∈ F, (staticPointDimensions (euclideanPresentation n) A x).1) ≤
        (⊤ : ℝ≥0∞))
  let s : ℕ → ℝ :=
    fun m => (_root_.dimH F).toReal + 1 / (m + 1 : ℝ)
  have hs : ∀ m : ℕ, 0 ≤ s m := by
    intro m
    dsimp [s]
    positivity
  have hgt : ∀ m : ℕ,
      _root_.dimH F < ENNReal.ofReal (s m) := by
    intro m
    rw [← ENNReal.ofReal_toReal htop]
    apply (ENNReal.ofReal_lt_ofReal_iff
      (by dsimp [s]; positivity)).mpr
    dsimp [s]
    linarith [show 0 < 1 / (m + 1 : ℝ) by positivity]
  have hlim :
      Tendsto (fun m : ℕ => ENNReal.ofReal (s m))
        atTop (𝓝 (_root_.dimH F)) := by
    rw [← ENNReal.ofReal_toReal htop]
    apply ENNReal.tendsto_ofReal
    dsimp [s]
    simpa only [add_zero] using
      (tendsto_const_nhds
        (x := (_root_.dimH F).toReal)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun m : ℕ => 1 / (m + 1 : ℝ))
            atTop (𝓝 0))
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro m
  exact (hrequests (s m) (hs m) (hgt m)).pointSup_le

/-- The prescribed-oracle Hausdorff equality follows from finite
rational cover semidecidability together with the uniform
Kraft-request property for the same oracle. The compactness hypothesis is part of
the printed statement but is not needed by the proof.
Stull, Theorem 5. -/
theorem EffectivelyCompactIn.pointToSet_of_coverRequests {n : ℕ}
    {A : Set ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (_hF : EffectivelyCompactIn n A F)
    (hrequests : ∀ s : ℝ,
      0 ≤ s → _root_.dimH F < ENNReal.ofReal s →
      CompactOracleCoverRequests n A F s) :
    _root_.dimH F =
      ⨆ x ∈ F,
        (staticPointDimensions (euclideanPresentation n) A x).1 := by
  apply le_antisymm
  · exact compactOracle_hausdorff_le_pointSup n A F
  · exact compactOracle_pointSup_le_of_coverRequests n A F hrequests

end Kolmogorov.PointToSet
