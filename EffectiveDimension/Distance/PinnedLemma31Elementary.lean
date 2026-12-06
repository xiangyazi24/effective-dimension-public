/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma31
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Projections.NormalRecovery
import EffectiveDimension.Projections.UniformLocalEstimates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic overhead and quarter-turn coding for pinned directions

Stull, *Pinned Distance Sets Using Effective Dimension*,
Lemma 31, uses an eventual logarithmic-error bound and the
invariance of precision complexity under a rational quarter-turn.
The sharp unit-circle precision estimate also requires a
one-parameter rational-circle coding theorem.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology ENNReal Computability RealInnerProductSpace

noncomputable section

/-- Every nonnegative logarithmic overhead is eventually bounded
by an arbitrary positive linear allowance.
Stull, Lemma 31, final epsilon absorption. -/
theorem pinnedLemma31LogAbsorption :
    PinnedLemma31LogAbsorption := by
  intro a b ε ha hb hε
  let C : ℝ := max a b
  have _hC : 0 ≤ C :=
    ha.trans (le_max_left a b)
  have hθ : 0 < 2 * ε := by linarith only [hε]
  obtain ⟨R, _hR, hBound⟩ :=
    fibreFirstHit_annular_error_threshold
      C (2 * ε) hθ
  refine ⟨R, ?_⟩
  intro r hr
  have harg : (1 : ℝ) ≤ (r : ℝ) + 2 := by
    have hnon : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hnon]
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) harg
  have haC : a ≤ C := le_max_left a b
  have hbC : b ≤ C := le_max_right a b
  have hmul := mul_le_mul_of_nonneg_right haC hlog
  have hsmall := hBound r hr
  dsimp only [C] at hsmall hmul haC hbC
  linarith only [hsmall, hmul, hbC]

/-- Rational quarter-turn in the standard two-coordinate numbering.
Lutz–Stull (2018), Lemma 9, rational normal coordinates. -/
private def pinnedQuarterTurnRational
    (q : Fin 2 → ℚ) : Fin 2 → ℚ :=
  !₂[-(q 1), q 0]

/-- Rational quarter-turn is computable as a map of rational
Euclidean vectors. Lutz–Lutz (2018), Theorem 3. -/
private theorem pinnedQuarterTurnRational_computable :
    Computable pinnedQuarterTurnRational := by
  apply computable_rational_coordinates
  intro j
  fin_cases j
  · have hcoord := Computable.fin_app.comp
      (Computable.id :
        Computable (id : (Fin 2 → ℚ) → (Fin 2 → ℚ)))
      (Computable.const (1 : Fin 2))
    have hneg :=
      Kolmogorov.ComputableReals.computable_ratNeg.comp hcoord
    exact hneg.of_eq (fun q => by
      simp [pinnedQuarterTurnRational])
  · have hcoord := Computable.fin_app.comp
      (Computable.id :
        Computable (id : (Fin 2 → ℚ) → (Fin 2 → ℚ)))
      (Computable.const (0 : Fin 2))
    exact hcoord.of_eq (fun q => by
      simp [pinnedQuarterTurnRational])

/-- Quarter-turn on Primcodable rational-centre indices.
Lutz–Lutz (2018), Section 4, Euclidean presentations. -/
private def pinnedQuarterTurnIndex (i : ℕ) : ℕ :=
  @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _)
    (pinnedQuarterTurnRational
      ((@Encodable.decode (Fin 2 → ℚ)
        (@Primcodable.toEncodable _ _) i).getD 0))

/-- The rational-centre index map is computable without the
represented real vector as an oracle. Lutz–Lutz (2018), Section 4. -/
private theorem pinnedQuarterTurnIndex_computable :
    Computable pinnedQuarterTurnIndex := by
  have h := euclideanPresentation_ratVectorIndex_computable
    pinnedQuarterTurnRational pinnedQuarterTurnRational_computable
  exact h.of_eq (fun _ => rfl)

/-- Rotating a rational-centre index rotates its Euclidean point.
Lutz–Stull (2018), Lemma 9, quarter-turn geometry. -/
private theorem pinnedQuarterTurnIndex_center (i : ℕ) :
    (euclideanPresentation 2).ι (pinnedQuarterTurnIndex i) =
      planarRotation ((euclideanPresentation 2).ι i) := by
  have hcenter :=
    euclideanPresentation_ratVectorIndex_center
      pinnedQuarterTurnRational i
  unfold pinnedQuarterTurnIndex
  rw [hcenter]
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [pinnedQuarterTurnRational, planarRotation,
      euclideanPresentation]

/-- A rational quarter-turn preserves approximation distances.
Lutz–Stull (2018), Lemma 9, isometry of the plane. -/
private theorem pinnedQuarterTurnIndex_dist (i : ℕ)
    (z : PlanePoint) :
    dist ((euclideanPresentation 2).ι (pinnedQuarterTurnIndex i))
      (planarRotation z) =
        dist ((euclideanPresentation 2).ι i) z := by
  rw [pinnedQuarterTurnIndex_center]
  simp only [dist_eq_norm, ← planarRotation_sub, planarRotation_norm]

/-- A computable rational-centre index transformation has one
fixed additive oracle-prefix complexity constant.
Lutz–Lutz (2018), Theorem 3, mapping inequality. -/
private theorem pinnedQuarterTurnIndex_cost (A : Set ℕ) :
    ∃ c : ℕ, ∀ i : ℕ,
      oracleNatComplexity A (pinnedQuarterTurnIndex i) ≤
        oracleNatComplexity A i + c := by
  have hraw := natBits_computable.comp
    (pinnedQuarterTurnIndex_computable.comp decodeBits_computable)
  have hmap : Computable (fun w : BitString =>
      natBits (pinnedQuarterTurnIndex (decodeBits w))) :=
    hraw.of_eq (fun _ => rfl)
  obtain ⟨c, hc⟩ :=
    oracle_output_map_le A
      (fun w : BitString =>
        natBits (pinnedQuarterTurnIndex (decodeBits w))) hmap
  refine ⟨c, ?_⟩
  intro i
  have h := hc (natBits i) ([] : BitString)
  have hround : decodeBits (natBits i) = i := decodeBits_natBits i
  rw [hround] at h
  simpa [oracleNatComplexity, oracleComplexity] using h

/-- Quarter-turn increases Euclidean precision complexity by at
most a constant independent of the point and precision.
Lutz–Lutz (2018), Section 4; Lutz–Stull (2018), Lemma 9. -/
theorem pinnedQuarterTurn_precision_forward (A : Set ℕ) :
    ∃ c : ℕ,
      ∀ (z : PlanePoint) (r : ℕ),
        precisionComplexityNat (euclideanPresentation 2) A
          (planarRotation z) (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation 2) A
          z (dyadicRadius r) + c := by
  obtain ⟨c, hc⟩ := pinnedQuarterTurnIndex_cost A
  refine ⟨c, ?_⟩
  intro z r
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained
      (euclideanPresentation 2) A z
      (dyadicRadius r) (dyadicRadius_pos r)
  have hrotnear :
      dist ((euclideanPresentation 2).ι (pinnedQuarterTurnIndex i))
        (planarRotation z) < dyadicRadius r := by
    rwa [pinnedQuarterTurnIndex_dist i z]
  have htop :
      precisionComplexity (euclideanPresentation 2) A
        (planarRotation z) (dyadicRadius r) ≤
        (oracleNatComplexity A (pinnedQuarterTurnIndex i) : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le (pinnedQuarterTurnIndex i)
      (iInf_le_of_le hrotnear le_rfl)
  have htarget :
      precisionComplexityNat (euclideanPresentation 2) A
        (planarRotation z) (dyadicRadius r) ≤
          oracleNatComplexity A (pinnedQuarterTurnIndex i) := by
    unfold precisionComplexityNat
    exact (ENat.toNat_le_toNat htop (ENat.natCast_ne_top _)).trans_eq
      (ENat.toNat_natCast _)
  have hsource :
      precisionComplexityNat (euclideanPresentation 2) A z
        (dyadicRadius r) = oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  calc
    precisionComplexityNat (euclideanPresentation 2) A
        (planarRotation z) (dyadicRadius r) ≤
      oracleNatComplexity A (pinnedQuarterTurnIndex i) := htarget
    _ ≤ oracleNatComplexity A i + c := hc i
    _ = precisionComplexityNat (euclideanPresentation 2) A
        z (dyadicRadius r) + c := by rw [hsource]

/-- Four quarter-turns return the original planar vector.
Lutz–Stull (2018), Lemma 9, planar rotations. -/
private theorem pinnedQuarterTurn_four (z : PlanePoint) :
    planarRotation (planarRotation
      (planarRotation (planarRotation z))) = z := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [planarRotation]

/-- The precision complexities of a vector and its quarter-turn
differ by a fixed constant in both directions, uniformly in
precision. Lutz–Stull (2018), Lemma 9. -/
theorem pinnedQuarterTurn_precision_compare (A : Set ℕ) :
    ∃ c : ℕ, ∀ (z : PlanePoint) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation 2) A
          (planarRotation z) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          z (dyadicRadius r) : ℝ) + (c : ℝ)) ∧
      ((precisionComplexityNat (euclideanPresentation 2) A
          z (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A
          (planarRotation z) (dyadicRadius r) : ℝ) +
            3 * (c : ℝ)) := by
  obtain ⟨c, hc⟩ := pinnedQuarterTurn_precision_forward A
  refine ⟨c, ?_⟩
  intro z r
  constructor
  · exact_mod_cast hc z r
  · have h₁ := hc (planarRotation z) r
    have h₂ := hc (planarRotation (planarRotation z)) r
    have h₃ :=
      hc (planarRotation (planarRotation (planarRotation z))) r
    have h₃' :
        precisionComplexityNat (euclideanPresentation 2) A
          z (dyadicRadius r) ≤
          precisionComplexityNat (euclideanPresentation 2) A
            (planarRotation (planarRotation (planarRotation z)))
            (dyadicRadius r) + c := by
      simpa only [pinnedQuarterTurn_four] using h₃
    have hnat :
        precisionComplexityNat (euclideanPresentation 2) A
          z (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation 2) A
          (planarRotation z) (dyadicRadius r) + 3 * c := by
      omega
    exact_mod_cast hnat

/-- The C2 lower complexity estimate transfers to the radial
quarter-turn, with a natural coefficient preceding all scales.
Stull, Lemma 31; Lutz–Stull (2018), Lemma 9. -/
theorem pinnedRadialQuarterTurnRandomness
    (A : Set ℕ) (x y : PlanePoint) :
    PinnedRadialQuarterTurnRandomness A x y := by
  intro hC2
  obtain ⟨D, hD, hC2bound⟩ := hC2
  let J : Set ℕ := oracleJoin A (pointOracle x)
  obtain ⟨c, hCompare⟩ := pinnedQuarterTurn_precision_compare J
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D + 3 * (c : ℝ) + 2)
  let C : ℕ := max 2 N
  have hClower : 2 * D + 3 * (c : ℝ) ≤ (C : ℝ) := by
    have hNC : (N : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast (Nat.le_max_right 2 N)
    linarith only [hN, hNC]
  refine ⟨C, Nat.le_max_left 2 N, ?_⟩
  intro u
  let L : ℝ := Real.logb 2 ((u : ℝ) + 2)
  have harg : (2 : ℝ) ≤ (u : ℝ) + 2 := by
    have hu : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    linarith only [hu]
  have hLone : (1 : ℝ) ≤ L := by
    dsimp only [L]
    have hlog := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) harg
    simpa only [Real.logb_self_eq_one
      (by norm_num : (1 : ℝ) < 2)] using hlog
  have hLow :
      (u : ℝ) - D * L - D ≤
        (precisionComplexityNat (euclideanPresentation 2) J
          (pinnedRadialDirection x y) (dyadicRadius u) : ℝ) := by
    have h := (abs_le.mp (hC2bound u)).1
    dsimp only [J, L]
    linarith only [h]
  have hQuarter :
      (precisionComplexityNat (euclideanPresentation 2) J
          (pinnedRadialDirection x y) (dyadicRadius u) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) J
          (planarRotation (pinnedRadialDirection x y))
          (dyadicRadius u) : ℝ) + 3 * (c : ℝ) :=
    (hCompare (pinnedRadialDirection x y) u).2
  have hNonneg : 0 ≤ D + 3 * (c : ℝ) := by
    have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    linarith only [hD, hc]
  have hExtra : 0 ≤
      (D + 3 * (c : ℝ)) * (L - 1) :=
    mul_nonneg hNonneg (by linarith only [hLone])
  have hFirst :
      D * L + D + 3 * (c : ℝ) ≤
        (2 * D + 3 * (c : ℝ)) * L := by
    nlinarith only [hExtra]
  have hSecond := mul_le_mul_of_nonneg_right
    hClower (by linarith only [hLone] : 0 ≤ L)
  have hAbsorb :
      D * L + D + 3 * (c : ℝ) ≤ (C : ℝ) * L :=
    hFirst.trans hSecond
  change (u : ℝ) - (C : ℝ) * L ≤
    (precisionComplexityNat (euclideanPresentation 2) J
      (planarRotation (pinnedRadialDirection x y))
      (dyadicRadius u) : ℝ)
  linarith only [hLow, hQuarter, hAbsorb]

/-- The required one-parameter unit-circle coding property:
rational approximation codes of all unit directions can be
described with r bits plus logarithmic overhead.
Stull, Lemma 31, upper C5 estimate. -/
def PinnedUnitCircleRationalCoding (A : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (e : PlanePoint), ‖e‖ = 1 →
      ∀ r : ℕ, ∃ q : Fin 2 → ℚ,
        dist (rationalEuclideanPoint q) e < dyadicRadius r ∧
          (oracleComplexity A
            (rationalEuclideanVectorCode 2 q) : ℝ) ≤
            (r : ℝ) +
              C * Real.logb 2 ((r : ℝ) + 2) + C

/-- The one-parameter rational-circle coding property implies
the unit-circle precision bound with the required coefficient.
Stull, Lemma 31; Lutz–Lutz (2018), Section 4. -/
theorem pinnedUnitCirclePrecisionBound_of_rationalCoding
    (A : Set ℕ)
    (hCode : PinnedUnitCircleRationalCoding A)
    (e : PlanePoint) :
    PinnedUnitCirclePrecisionBound A e := by
  intro he
  obtain ⟨C, hC, hCodes⟩ := hCode
  refine ⟨C, hC, ?_⟩
  intro r
  obtain ⟨q, hq, hBound⟩ := hCodes e he r
  have hPrecision :=
    euclideanPrecisionComplexity_le_rationalVectorCode
      A 2 e r q hq
  have hPrecisionReal :
      (precisionComplexityNat (euclideanPresentation 2) A e
        (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A (rationalEuclideanVectorCode 2 q) : ℝ) := by
    exact_mod_cast hPrecision
  exact hPrecisionReal.trans hBound

end

end Kolmogorov.PointToSet
