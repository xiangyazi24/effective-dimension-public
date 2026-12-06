/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformFibreCapRemoval
import EffectiveDimension.Projections.UniformFirstHitRank
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Line.AdvisedChain
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-hit grid coding and finite-cap conditional information

Stull, *Pinned Distance Sets Using Effective Dimension*,
Theorem 13, Section 3.3, equations (3.4)--(3.5).

The finite cap word is a condition string rather than an oracle.
The conditional cost of dropping a finite word and the rational
nearby-grid reconstruction are treated independently of any
selected projection direction.

The cap-word removal estimate is imported from
`UniformFibreCapRemoval`. This module proves the annular rank
calculation and the nearby-grid and first-hit output coding
bounds used in local reconstruction.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability RealInnerProductSpace

noncomputable section

/-- The signed nearby-grid decoder for a rational first-hit centre.
Lutz–Lutz (2018), Theorem 3, G2; Stull, Theorem 13, (3.5). -/
def fibreFirstHitNearbyGridCode (s : BitString)
    (r offset : ℕ) : BitString :=
  rationalConditionalNearbyCode 2 s r offset

/-- The nearby-grid decoder is computable uniformly in the
rational centre, precision and signed-offset code.
Lutz–Lutz (2018), Theorem 3, G2; Stull, Theorem 13, (3.5). -/
theorem fibreFirstHitNearbyGridCode_computable :
    Computable (fun u : (BitString × ℕ) × ℕ =>
      fibreFirstHitNearbyGridCode u.1.1 u.1.2 u.2) := by
  have h := rationalConditionalNearbyCode_computable 2
  exact h.of_eq (fun _ => rfl)

/-- The nearby-grid decoder recovers the signed grid of a point
from any rational centre in its open dyadic ball, with a
dimension-only finite offset index.
Lutz–Lutz (2018), Theorem 3, G2; Stull, Theorem 13, (3.5). -/
theorem fibreFirstHitNearbyGridCode_exists
    (z : PlanePoint) (p : Fin 2 → ℚ) (r : ℕ)
    (hp : dist (rationalEuclideanPoint p) z < dyadicRadius r) :
    ∃ offset : ℕ, offset < nearbyAdviceBound 2 ∧
      fibreFirstHitNearbyGridCode
        (rationalEuclideanVectorCode 2 p) r offset =
          rationalEuclideanVectorCode 2 (realDyadicGrid z r) := by
  have hball :
      rationalEuclideanPoint p ∈ Metric.ball z (dyadicRadius r) := by
    apply Metric.mem_ball.mpr
    simpa only [dist_comm] using hp
  exact rationalConditionalNearbyCode_exists z p r hball

/-- Refine the signed nearby grid to a rational centre in the
open ball at the original precision. The two finite offsets
are supplied explicitly rather than treated as oracle data.
Lutz–Lutz (2018), Theorem 3, G1--G2; Stull, Theorem 13, (3.5). -/
def fibreFirstHitNearbyRefinementCode
    (s : BitString) (r offset refinement : ℕ) : BitString :=
  rationalConditionalRefinementCode 2
    (fibreFirstHitNearbyGridCode s r offset) r refinement

/-- Both stages of nearby rational-grid reconstruction are total
computable operations, with named intermediate compositions.
Lutz–Lutz (2018), Theorem 3, G1--G2. -/
theorem fibreFirstHitNearbyRefinementCode_computable :
    Computable (fun u : ((BitString × ℕ) × ℕ) × ℕ =>
      fibreFirstHitNearbyRefinementCode
        u.1.1.1 u.1.1.2 u.1.2 u.2) := by
  have hfirst : Computable (fun u :
      ((BitString × ℕ) × ℕ) × ℕ => u.1) := Computable.fst
  have hnearRaw :=
    fibreFirstHitNearbyGridCode_computable.comp hfirst
  have hnear : Computable (fun u :
      ((BitString × ℕ) × ℕ) × ℕ =>
      fibreFirstHitNearbyGridCode u.1.1.1 u.1.1.2 u.1.2) :=
    hnearRaw.of_eq (fun _ => rfl)
  have hprecisionRaw :=
    (Computable.snd :
      Computable (fun u : BitString × ℕ => u.2)).comp
        (Computable.fst :
          Computable (fun u : (BitString × ℕ) × ℕ => u.1))
  have hprecision : Computable (fun u :
      ((BitString × ℕ) × ℕ) × ℕ => u.1.1.2) := by
    have h := hprecisionRaw.comp hfirst
    exact h.of_eq (fun _ => rfl)
  have hlast : Computable (fun u :
      ((BitString × ℕ) × ℕ) × ℕ => u.2) := Computable.snd
  have hargs := (hnear.pair hprecision).pair hlast
  have h := (rationalConditionalRefinementCode_computable 2).comp hargs
  exact h.of_eq (fun _ => rfl)

/-- Two finite signed-offset codes reconstruct an acceptable
rational output centre from any rational input centre in the
open r-ball. The offset bounds depend only on the dimension.
Stull, Theorem 13, equation (3.5); Lutz–Lutz (2018), G1--G2. -/
theorem fibreFirstHitNearbyRefinementCode_exists
    (z : PlanePoint) (p : Fin 2 → ℚ) (r : ℕ)
    (hp : dist (rationalEuclideanPoint p) z < dyadicRadius r) :
    ∃ offset : ℕ, offset < nearbyAdviceBound 2 ∧
      ∃ refinement : ℕ, refinement < refinementAdviceBound 2 ∧
        fibreFirstHitNearbyRefinementCode
          (rationalEuclideanVectorCode 2 p)
          r offset refinement =
          rationalEuclideanVectorCode 2
            (realDyadicGrid z (r + dyadicGridShift 2)) := by
  obtain ⟨offset, hoffset, hgrid⟩ :=
    fibreFirstHitNearbyGridCode_exists z p r hp
  obtain ⟨refinement, hrefinement, hfine⟩ :=
    rationalConditionalRefinementCode_exists z r
  refine ⟨offset, hoffset, refinement, hrefinement, ?_⟩
  dsimp [fibreFirstHitNearbyRefinementCode]
  rw [hgrid]
  exact hfine

/-- The refined rational grid obtained from the finite codes
lies strictly within the required Euclidean precision ball.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHitNearbyRefinementCode_accuracy
    (z : PlanePoint) (p : Fin 2 → ℚ) (r : ℕ)
    (hp : dist (rationalEuclideanPoint p) z < dyadicRadius r) :
    ∃ offset : ℕ, offset < nearbyAdviceBound 2 ∧
      ∃ refinement : ℕ, refinement < refinementAdviceBound 2 ∧
        dist
          (rationalEuclideanPoint
            (rationalEuclideanVectorDecode 2
              (fibreFirstHitNearbyRefinementCode
                (rationalEuclideanVectorCode 2 p)
                r offset refinement))) z < dyadicRadius r := by
  obtain ⟨offset, hoffset, refinement, hrefinement, heq⟩ :=
    fibreFirstHitNearbyRefinementCode_exists z p r hp
  refine ⟨offset, hoffset, refinement, hrefinement, ?_⟩
  rw [heq, rationalEuclideanVectorDecode_code]
  exact Metric.mem_ball.mp (realDyadicGrid_mem_ball z r)

/-- The Section 3.4 competitor lower bound and an upper description
of one exact-fibre witness force its annular separation to be
at most (3/2)θr+E, uniformly in the unit direction.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHit_annular_separation
    (A : Set ℕ) (z e w : PlanePoint) (η θ : ℚ)
    (r a s : ℕ)
    (has : a ≤ s) (hsr : s ≤ r)
    (hnear : dist z w < dyadicRadius a)
    (hlow : dyadicRadius s ≤ dist z w)
    (hhigh : dist z w < dyadicRadius (s - 1))
    (hproj : projectionScalar e w = projectionScalar e z)
    (hCompetitor : AdvisedFibreCompetitorCondition A z e η θ r a)
    (E : ℝ)
    (hEsmall : E < ((θ : ℝ) / 2) * (r : ℝ))
    (hUpper :
      (advisedPrecisionComplexityNat 2 A w r
        (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
        (η : ℝ) * (r : ℝ) +
          ((θ : ℝ) / 2) * (r : ℝ) + E) :
    ((r - s : ℕ) : ℝ) ≤
      (3 / 2 : ℝ) * (θ : ℝ) * (r : ℝ) + E := by
  have hLower :=
    hCompetitor s has hsr w hnear hlow hhigh hproj
  have hmin :
      min ((θ : ℝ) * (r : ℝ))
        (((r - s : ℕ) : ℝ) - (θ : ℝ) * (r : ℝ)) ≤
      ((θ : ℝ) / 2) * (r : ℝ) + E := by
    linarith only [hLower, hUpper]
  exact advisedFibre_separation_from_competitor
    (θ : ℝ) r s E hEsmall hmin

/-- Twice the distance-annulus rank costs at most 3θr+2E,
the numerical accounting for a two-coordinate signed offset.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHit_twoDimensional_rank_bound
    (θ : ℝ) (r s : ℕ) (E : ℝ)
    (h : ((r - s : ℕ) : ℝ) ≤
      (3 / 2 : ℝ) * θ * (r : ℝ) + E) :
    2 * ((r - s : ℕ) : ℝ) ≤
      3 * θ * (r : ℝ) + 2 * E := by
  linarith only [h]

/-- The fixed logarithmic error of a first-hit description is
eventually smaller than θr/2, with one threshold chosen before
any projection direction or competitor point.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHit_annular_error_threshold
    (C θ : ℝ) (hθ : 0 < θ) :
    ∃ N : ℕ, 4 ≤ N ∧
      ∀ r : ℕ, N ≤ r →
        C * Real.logb 2 ((r : ℝ) + 2) + C <
          (θ / 2) * (r : ℝ) := by
  have hquarter : 0 < θ / 4 := by linarith only [hθ]
  obtain ⟨N₀, hN₀⟩ :=
    eventually_logarithmic_precision_bound C (θ / 4) hquarter
  refine ⟨max 4 N₀, Nat.le_max_left _ _, ?_⟩
  intro r hr
  have hN : N₀ ≤ r :=
    (Nat.le_max_right 4 N₀).trans hr
  have hfour : 4 ≤ r :=
    (Nat.le_max_left 4 N₀).trans hr
  have hrr : (0 : ℝ) < (r : ℝ) := by
    have hp : 0 < r := lt_of_lt_of_le (by decide : 0 < 4) hfour
    exact_mod_cast hp
  have hBound := hN₀ r hN
  have hStrict : (θ / 4) * (r : ℝ) <
      (θ / 2) * (r : ℝ) := by
    have hh : 0 < θ * (r : ℝ) :=
      mul_pos hθ hrr
    linarith only [hh]
  exact hBound.trans_lt hStrict

/-- Annular first-hit information can spend no more than
3θr+2C log₂(r+2)+2C bits on the two-dimensional offset,
provided the accepted witness obeys the explicit cap budget
and the Section 3.4 competitor hypothesis.
The threshold and logarithmic coefficient precede the direction.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHit_twoDimensional_rank_uniform
    (A : Set ℕ) (z : PlanePoint)
    (θ : ℚ) (hθ : 0 < θ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, 4 ≤ N ∧
      ∀ (η : ℚ) (e w : PlanePoint) (r a s : ℕ),
        N ≤ r → a ≤ s → s ≤ r →
        dist z w < dyadicRadius a →
        dyadicRadius s ≤ dist z w →
        dist z w < dyadicRadius (s - 1) →
        projectionScalar e w = projectionScalar e z →
        AdvisedFibreCompetitorCondition A z e η θ r a →
        (advisedPrecisionComplexityNat 2 A w r
          (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
          (η : ℝ) * (r : ℝ) + ((θ : ℝ) / 2) * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C →
        2 * ((r - s : ℕ) : ℝ) ≤
          3 * (θ : ℝ) * (r : ℝ) +
            2 * C * Real.logb 2 ((r : ℝ) + 2) + 2 * C := by
  have hθreal : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  obtain ⟨N, hN, hThreshold⟩ :=
    fibreFirstHit_annular_error_threshold C (θ : ℝ) hθreal
  refine ⟨N, hN, ?_⟩
  intro η e w r a s hr has hsr hnear hlow hhigh
    hproj hCompetitor hUpper
  let E : ℝ := C * Real.logb 2 ((r : ℝ) + 2) + C
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hnn]
  have _hE : 0 ≤ E := by
    dsimp [E]
    positivity
  have hEsmall : E < ((θ : ℝ) / 2) * (r : ℝ) :=
    hThreshold r hr
  have hRank :=
    fibreFirstHit_annular_separation A z e w η θ
      r a s has hsr hnear hlow hhigh hproj hCompetitor
      E hEsmall (by dsimp only [E]; rw [← add_assoc]; exact hUpper)
  have hTwo := fibreFirstHit_twoDimensional_rank_bound
    (θ : ℝ) r s E hRank
  dsimp only [E] at hTwo
  linarith only [hTwo]



/-- A total rational first-hit decoder reads a rational centre
and the two signed-offset indices in a finite paired code.
Stull, Theorem 13, equation (3.5); Lutz–Lutz (2018), G1--G2. -/
def fibreFirstHitGridDecoder
    (r : ℕ) (centre offsets : BitString) : BitString :=
  fibreFirstHitNearbyRefinementCode centre r
    (decodeBits (decodeFirst offsets))
    (decodeBits (decodeSecond offsets))

/-- The decoder is total computable in precision, rational centre
and finite offset word, with explicit intermediate operations.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHitGridDecoder_computable :
    Computable (fun u : (ℕ × BitString) × BitString =>
      fibreFirstHitGridDecoder u.1.1 u.1.2 u.2) := by
  let T := (ℕ × BitString) × BitString
  have hfirst : Computable (fun u : T => u.1) := Computable.fst
  have hr : Computable (fun u : T => u.1.1) :=
    (Computable.fst :
      Computable (fun v : ℕ × BitString => v.1)).comp hfirst
  have hcentre : Computable (fun u : T => u.1.2) :=
    (Computable.snd :
      Computable (fun v : ℕ × BitString => v.2)).comp hfirst
  have hoffsets : Computable (fun u : T => u.2) := Computable.snd
  have hoffRaw :=
    decodeBits_computable.comp
      (decodeFirst_computable.comp hoffsets)
  have hoff : Computable (fun u : T =>
      decodeBits (decodeFirst u.2)) :=
    hoffRaw.of_eq (fun _ => rfl)
  have hrefRaw :=
    decodeBits_computable.comp
      (decodeSecond_computable.comp hoffsets)
  have href : Computable (fun u : T =>
      decodeBits (decodeSecond u.2)) :=
    hrefRaw.of_eq (fun _ => rfl)
  have hargs := ((hcentre.pair hr).pair hoff).pair href
  have h := fibreFirstHitNearbyRefinementCode_computable.comp hargs
  exact h.of_eq (fun _ => rfl)

/-- If the rational first-hit centre is itself within the open
r-ball of z, a finite offset word makes the decoder output the
canonical fine rational grid for z.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHitGridDecoder_exists
    (z : PlanePoint) (p : Fin 2 → ℚ) (r : ℕ)
    (hp : dist (rationalEuclideanPoint p) z < dyadicRadius r) :
    ∃ offsets : BitString,
      fibreFirstHitGridDecoder r
        (rationalEuclideanVectorCode 2 p) offsets =
          rationalEuclideanVectorCode 2
            (realDyadicGrid z (r + dyadicGridShift 2)) := by
  obtain ⟨a, ha, b, hb, hcode⟩ :=
    fibreFirstHitNearbyRefinementCode_exists z p r hp
  refine ⟨pairCode (natBits a) (natBits b), ?_⟩
  have ha' : decodeBits (natBits a) = a := decodeBits_natBits a
  have hb' : decodeBits (natBits b) = b := decodeBits_natBits b
  simpa only [fibreFirstHitGridDecoder,
    decodeFirst_pairCode, decodeSecond_pairCode, ha', hb'] using hcode

/-- The computable point-output map takes a paired rational centre
and offset code, with the original external condition left intact.
Stull, Theorem 13, equation (3.5), output mapping step. -/
def fibreFirstHitOutputMap
    (r : ℕ) (input _condition : BitString) : BitString :=
  fibreFirstHitGridDecoder r
    (decodeFirst input) (decodeSecond input)

/-- The finite first-hit point-output map is uniformly computable.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHitOutputMap_computable :
    Computable (fun u : (ℕ × BitString) × BitString =>
      fibreFirstHitOutputMap u.1.1 u.1.2 u.2) := by
  let T := (ℕ × BitString) × BitString
  have houter : Computable (fun u : T => u.1) := Computable.fst
  have hr : Computable (fun u : T => u.1.1) :=
    (Computable.fst :
      Computable (fun v : ℕ × BitString => v.1)).comp houter
  have hinput : Computable (fun u : T => u.1.2) :=
    (Computable.snd :
      Computable (fun v : ℕ × BitString => v.2)).comp houter
  have hcentreRaw := decodeFirst_computable.comp hinput
  have hcentre : Computable (fun u : T =>
      decodeFirst u.1.2) := hcentreRaw.of_eq (fun _ => rfl)
  have hoffsetsRaw := decodeSecond_computable.comp hinput
  have hoffsets : Computable (fun u : T =>
      decodeSecond u.1.2) := hoffsetsRaw.of_eq (fun _ => rfl)
  have hargs := (hr.pair hcentre).pair hoffsets
  have h := fibreFirstHitGridDecoder_computable.comp hargs
  exact h.of_eq (fun _ => rfl)

/-- Once the finite offset word is included in the input program,
the parameterized output map charges only a uniform logarithmic
precision overhead. The offset word has not been assumed free.
Stull, Theorem 13, equation (3.5); Lutz–Lutz (2018),
output mapping inequality. -/
theorem fibreFirstHitOutputMap_string_cost (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) (centre offsets condition : BitString),
        (oraclePrefixComplexityNat A
          (fibreFirstHitGridDecoder r centre offsets)
          condition : ℝ) ≤
          (oraclePrefixComplexityNat A
            (pairCode centre offsets) condition : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hMap⟩ :=
    oracle_output_parameter_condition_map_le A
      fibreFirstHitOutputMap fibreFirstHitOutputMap_computable
  refine ⟨C, hC, ?_⟩
  intro r centre offsets condition
  have h := hMap r (pairCode centre offsets) condition
  simpa only [fibreFirstHitOutputMap,
    decodeFirst_pairCode, decodeSecond_pairCode] using h

/-- Conditional precision output mapping from the rational
first-hit decoder has a constant selected before the precision,
advice and points. The all-centres accuracy premise must still
be established from a geometric reconstruction argument.
Stull, Theorem 13, equation (3.5). -/
theorem fibreFirstHitOutputMap_precision_cost (A : Set ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (σ : BitString) (r b a : ℕ)
        (x w z : PlanePoint),
        (∀ i j : ℕ,
          dist ((euclideanPresentation 2).ι i) w < dyadicRadius r →
          dist ((euclideanPresentation 2).ι j) z < dyadicRadius a →
          dist ((euclideanPresentation 2).ι
            (decodeBits
              (fibreFirstHitOutputMap r
                (natBits (euclideanCanonicalIndex 2 i))
                (natBits (euclideanCanonicalIndex 2 j))))) x <
            dyadicRadius b) →
        (advisedConditionalPrecisionComplexityNat
          2 2 (by norm_num) (by norm_num) A x z b a σ : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat
            2 2 (by norm_num) (by norm_num) A w z r a σ : ℝ) +
          D * Real.logb 2 ((r : ℝ) + 2) + D := by
  exact advisedConditionalPrecisionComplexityNat_le_of_output_map
    2 2 2 (by norm_num) (by norm_num) (by norm_num)
    A fibreFirstHitOutputMap fibreFirstHitOutputMap_computable


end

end Kolmogorov.PointToSet
