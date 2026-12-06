/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedGeometry
import EffectiveDimension.Projections.NormalRow
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Euclidean.PointChainRule
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equal-radius chords and mixed-precision information

Stull, Pinned Distance Sets Using Effective Dimension, Lemma 29,
equations (38)--(43). The midpoint and dyadic separation are geometric.
The conditional output map retains its rational-centre premise.

This module proves the chord geometry, the two-program conditional bound
and the reduction from the bounded form of the lemma
(`PinnedLemma29BoundedCircleEstimate`) to the pointwise-uniform form that
Theorem 28 consumes (`pinnedLemma29_circle_at_points_of_bounded`). The bounded
form itself is stated here as a proposition and is not proved in this module.
The all-points form with one constant for every x, y, z is false; the escaping
family of `pinnedChordEscaping_squaredRadius` is the obstruction.
-/

namespace Kolmogorov.PointToSet

open scoped Topology Computability RealInnerProductSpace

noncomputable section

/-- The midpoint w=(y+z)/2 in Stull, Lemma 29, (38). -/
def pinnedChordMidpoint (y z : PlanePoint) : PlanePoint :=
  (1 / 2 : ℝ) • (y + z)

/-- The midpoint obeys the half-sum Lipschitz bound.
Stull, Lemma 29, equation (39), midpoint computation. -/
theorem pinnedChordMidpoint_stability
    (y z y' z' : PlanePoint) :
    dist (pinnedChordMidpoint y z) (pinnedChordMidpoint y' z') ≤
      (dist y y' + dist z z') / 2 := by
  have hsub :
      (y + z) - (y' + z') = (y - y') + (z - z') := by
    abel
  calc
    dist (pinnedChordMidpoint y z) (pinnedChordMidpoint y' z') =
        (1 / 2 : ℝ) * ‖(y - y') + (z - z')‖ := by
      rw [dist_eq_norm]
      change ‖(1 / 2 : ℝ) • (y + z) -
        (1 / 2 : ℝ) • (y' + z')‖ = _
      rw [← smul_sub, hsub, norm_smul]
      norm_num
    _ ≤ (1 / 2 : ℝ) * (‖y - y'‖ + ‖z - z'‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = (dist y y' + dist z z') / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      ring

/-- The chord direction e'=(y-z)/‖y-z‖ in Stull, Lemma 29, (40). -/
def pinnedChordDirection (y z : PlanePoint) : PlanePoint :=
  pinnedRadialDirection z y

/-- A nonzero chord has a unit direction e'; Stull, Lemma 29, (40). -/
theorem pinnedChordDirection_unit
    (y z : PlanePoint) (hyz : y ≠ z) :
    ‖pinnedChordDirection y z‖ = 1 := by
  exact pinnedRadialDirection_unit z y hyz.symm

/-- The oriented quarter-turn e₂=(e')⊥; Stull, Lemma 29, (40). -/
def pinnedChordPerpendicular (y z : PlanePoint) : PlanePoint :=
  planarRotation (pinnedChordDirection y z)

/-- The chord normal has norm one; Stull, Lemma 29, (40). -/
theorem pinnedChordPerpendicular_unit
    (y z : PlanePoint) (hyz : y ≠ z) :
    ‖pinnedChordPerpendicular y z‖ = 1 := by
  rw [pinnedChordPerpendicular, planarRotation_norm]
  exact pinnedChordDirection_unit y z hyz

/-- Equal radii give p_{e'}x=p_{e'}w for w=(y+z)/2;
Stull, Lemma 29, identity preceding (38). -/
theorem pinnedChordMidpoint_projection
    (x y z : PlanePoint)
    (heq : dist x y = dist x z) :
    projectionScalar (pinnedChordDirection y z) x =
      projectionScalar (pinnedChordDirection y z)
        (pinnedChordMidpoint y z) := by
  have horth := equidistant_chord_midpoint x y z heq
  change inner ℝ ((‖y - z‖)⁻¹ • (y - z)) x =
    inner ℝ ((‖y - z‖)⁻¹ • (y - z))
      ((1 / 2 : ℝ) • (y + z))
  rw [← sub_eq_zero, ← inner_sub_right, real_inner_smul_left]
  rw [horth, mul_zero]

/-- The normal annihilates the chord displacement;
Stull, Lemma 29, (40). -/
theorem pinnedChordPerpendicular_orthogonal
    (y z : PlanePoint) :
    inner ℝ (pinnedChordPerpendicular y z) (y - z) = 0 := by
  have hrot :
      inner ℝ (planarRotation (y - z)) (y - z) = 0 := by
    calc
      inner ℝ (planarRotation (y - z)) (y - z) =
          inner ℝ (y - z) (planarRotation (y - z)) :=
        real_inner_comm _ _
      _ = 0 := planarRotation_inner_self (y - z)
  change inner ℝ
    (planarRotation ((‖y - z‖)⁻¹ • (y - z))) (y - z) = 0
  rw [planarRotation_smul, real_inner_smul_left, hrot, mul_zero]

/-- Endpoints have identical projection onto the chord normal;
Stull, Lemma 29, (40): p_{e₂}y=p_{e₂}z. -/
theorem pinnedChordPerpendicular_projection
    (y z : PlanePoint) :
    projectionScalar (pinnedChordPerpendicular y z) y =
      projectionScalar (pinnedChordPerpendicular y z) z := by
  change inner ℝ (pinnedChordPerpendicular y z) y =
    inner ℝ (pinnedChordPerpendicular y z) z
  rw [← sub_eq_zero, ← inner_sub_right]
  exact pinnedChordPerpendicular_orthogonal y z

/-- Dyadic integer separation index for 0<‖y-z‖<1,
with t≤r; Stull, Lemma 29, precision convention. -/
def pinnedChordDyadicPrecision
    (y z : PlanePoint) (hyz : y ≠ z)
    (r : ℕ) (hsmall : dist y z < 1)
    (hr : dyadicRadius r ≤ dist y z) : ℕ :=
  Classical.choose
    (exists_dyadicRadius_bracket (dist y z) r
      (dist_pos.mpr hyz) hsmall hr)

/-- The annular index obeys t≤r and
2^(-(t+1))<‖y-z‖≤2^(-t); Stull, Lemma 29. -/
theorem pinnedChordDyadicPrecision_spec
    (y z : PlanePoint) (hyz : y ≠ z)
    (r : ℕ) (hsmall : dist y z < 1)
    (hr : dyadicRadius r ≤ dist y z) :
    pinnedChordDyadicPrecision y z hyz r hsmall hr ≤ r ∧
      dyadicRadius
        (pinnedChordDyadicPrecision y z hyz r hsmall hr + 1) <
        dist y z ∧
      dist y z ≤
        dyadicRadius
          (pinnedChordDyadicPrecision y z hyz r hsmall hr) := by
  exact Classical.choose_spec
    (exists_dyadicRadius_bracket (dist y z) r
      (dist_pos.mpr hyz) hsmall hr)

/-- The scale satisfies t≤-log₂‖y-z‖<t+1;
Stull, Lemma 29, natural precision interpretation. -/
theorem pinnedChordDyadicPrecision_log
    (y z : PlanePoint) (hyz : y ≠ z)
    (r : ℕ) (hsmall : dist y z < 1)
    (hr : dyadicRadius r ≤ dist y z) :
    let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
    (t : ℝ) ≤ -Real.logb 2 (dist y z) ∧
      -Real.logb 2 (dist y z) < (t : ℝ) + 1 := by
  dsimp only
  let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
  obtain ⟨_, hbelow, habove⟩ :=
    pinnedChordDyadicPrecision_spec y z hyz r hsmall hr
  have hp : 0 < dist y z := dist_pos.mpr hyz
  have hlo : Real.logb 2 (dist y z) ≤ -(t : ℝ) := by
    have hm := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) hp habove
    have hs := neg_logb_dyadicRadius t
    linarith only [hm, hs]
  have hhi : -((t : ℝ) + 1) <
      Real.logb 2 (dist y z) := by
    have hm := Real.logb_lt_logb
      (by norm_num : (1 : ℝ) < 2)
      (dyadicRadius_pos (t + 1)) hbelow
    have hs := neg_logb_dyadicRadius (t + 1)
    have hc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by
      push_cast
      ring
    linarith only [hm, hs, hc]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Rational centres determine a signed approximation to the
perpendicular direction with error ≤32·2^(k-1)/2^r.
Stull, Lemma 29, (40); Lutz–Stull (2018), Lemma 9. -/
theorem pinnedChordPerpendicular_from_centers
    (y z : PlanePoint) (hyz : y ≠ z)
    (q₁ q₂ : Fin 2 → ℚ) (r k : ℕ)
    (hk : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hlow : dyadicRadius k ≤ dist y z)
    (hhigh : dist y z < dyadicRadius (k - 1))
    (hq₁ : dist (rationalEuclideanPoint q₁) y ≤ dyadicRadius r)
    (hq₂ : dist (rationalEuclideanPoint q₂) z ≤ dyadicRadius r) :
    ∃ sign : Bool,
      ‖rationalEuclideanPoint
        (rationalNormalFromCenters q₁ q₂ r sign) -
          pinnedChordPerpendicular y z‖ ≤
        32 * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ r := by
  exact planarNormalFromCenters_annular
    z y (pinnedChordPerpendicular y z)
    (pinnedChordPerpendicular_unit y z hyz)
    q₁ q₂ r k hk hkr
    (pinnedChordPerpendicular_projection y z)
    (by rwa [dist_comm]) (by rwa [dist_comm]) hq₁ hq₂

/-- Two conditional descriptions concatenate and are transformed by a
computable parameterized decoder:
K(g(r,⟨v,u⟩,σ)|σ) ≤ K(v|σ)+K(u|context(σ,v))
+2log₂(r+2)+C.
Stull, Lemma 29, equation (38); Lutz–Lutz (2018), conditional
chain rule. The coefficient precedes r,σ,v,u. -/
theorem pinnedChord_twoStageConditionalCode
    (A : Set ℕ)
    (context : BitString → BitString) (hcontext : Computable context)
    (decoder : ℕ → BitString → BitString → BitString)
    (hdecoder : Computable (fun w : (ℕ × BitString) × BitString =>
      decoder w.1.1 w.1.2 w.2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) (σ v u : BitString),
        (oraclePrefixComplexityNat A
          (decoder r (pairCode v u) σ) σ : ℝ) ≤
        (oraclePrefixComplexityNat A v σ : ℝ) +
        (oraclePrefixComplexityNat A u
          (context (pairCode σ v)) : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨cContext, hContext⟩ :=
    oracle_condition_map_le A context hcontext
  obtain ⟨cDecoder, _, hDecoder⟩ :=
    oracle_output_parameter_condition_map_le A decoder hdecoder
  refine ⟨|cChain| + (cContext : ℝ) + |cDecoder|, ?_, ?_⟩
  · positivity
  intro r σ v u
  have hPair := (hChain σ v u).1
  have hContextNat := hContext u (pairCode σ v)
  have hContextReal :
      (oraclePrefixComplexityNat A u (pairCode σ v) : ℝ) ≤
        (oraclePrefixComplexityNat A u
          (context (pairCode σ v)) : ℝ) + (cContext : ℝ) := by
    exact_mod_cast hContextNat
  have hOutput := hDecoder r (pairCode v u) σ
  have hChainAbs : cChain ≤ |cChain| := le_abs_self _
  have hDecoderAbs : cDecoder ≤ |cDecoder| := le_abs_self _
  linarith only [hPair, hContextReal, hOutput,
    hChainAbs, hDecoderAbs]

/-- Conditional output-map inequality, the one-decoder ingredient
of Stull, Lemma 29, (38): K^{A,σ}_{b,a}(x|y) is bounded by
K^{A,σ}_{r,a}(z|y)+D·log₂(r+2)+D provided the rational-centre
decoder is computable and correct at all admissible centres. -/
theorem pinnedChord_advisedConditional_output_map
    (A : Set ℕ)
    (g : ℕ → BitString → BitString → BitString)
    (hg : Computable (fun u : (ℕ × BitString) × BitString =>
      g u.1.1 u.1.2 u.2)) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (σ : BitString) (r b a : ℕ)
        (x z y : PlanePoint),
        (∀ i j : ℕ,
          dist ((euclideanPresentation 2).ι i) z < dyadicRadius r →
          dist ((euclideanPresentation 2).ι j) y < dyadicRadius a →
          dist ((euclideanPresentation 2).ι
            (decodeBits
              (g r
                (natBits (euclideanCanonicalIndex 2 i))
                (natBits (euclideanCanonicalIndex 2 j))))) x <
            dyadicRadius b) →
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A x y b a σ : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat
            2 2 (by decide) (by decide) A z y r a σ : ℝ) +
            D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨D, hD, hMap⟩ :=
    advisedConditionalPrecisionComplexityNat_le_of_output_map
      2 2 2 (by decide) (by decide) (by decide) A g hg
  refine ⟨D, hD, ?_⟩
  intro σ r b a x z y hcentres
  exact hMap σ r b a x z y hcentres

/-- The all-points finite-condition estimate corresponding to
Stull, Lemma 29, (43), with c chosen before x,y,z,r,σ:
K^{A,σ}_{r-t,r}(x|y) ≤ K^{A,σ}_{r,r}(z|y)
+ K^{∅}_{r-t,r-t}(x|p_{e'}x,e') + c log₂(r+2)+c. -/
def PinnedLemma29AllPointsEstimate (A : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ∀ (x y z : PlanePoint) (σ : BitString) (r : ℕ)
      (hyz : y ≠ z)
      (heq : dist x y = dist x z)
      (hsmall : dist y z < 1)
      (hr : dyadicRadius r ≤ dist y z),
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x y
        (r - pinnedChordDyadicPrecision y z hyz r hsmall hr)
        r σ : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A z y r r σ : ℝ) +
      (conditionalPrecisionComplexityNat
        2 3 (by decide) (by decide) (∅ : Set ℕ)
        x
        (euclideanAppend
          (euclideanOne
            (projectionScalar (pinnedChordDirection y z) x))
          (pinnedChordDirection y z))
        (r - pinnedChordDyadicPrecision y z hyz r hsmall hr)
        (r - pinnedChordDyadicPrecision y z hyz r hsmall hr) : ℝ) +
      c * Real.logb 2 ((r : ℝ) + 2) + c

/-- The bounded-region same-advice form of Stull, Lemma 29,
equation (43): K^{A,σ}_{r-t,r}(x|y) ≤ K^{A,σ}_{r,r}(z|y)
+ K^{A,σ}_{r-t,r-t}(x|p_{e'}x,e') + c_R log₂(r+2)+c_R.
The coefficient c_R precedes x,y,z,σ,r. -/
def PinnedLemma29BoundedEstimate (A : Set ℕ) : Prop :=
  ∀ R : ℕ, ∃ c : ℝ, 0 ≤ c ∧
    ∀ (x y z : PlanePoint) (σ : BitString) (r : ℕ)
      (hyz : y ≠ z)
      (heq : dist x y = dist x z)
      (hsmall : dist y z < 1)
      (hr : dyadicRadius r ≤ dist y z)
      (hx : ‖x‖ ≤ (R : ℝ))
      (hy : ‖y‖ ≤ (R : ℝ))
      (hz : ‖z‖ ≤ (R : ℝ)),
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A x y
        (r - pinnedChordDyadicPrecision y z hyz r hsmall hr)
        r σ : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide) A z y r r σ : ℝ) +
      (advisedConditionalPrecisionComplexityNat
        2 3 (by decide) (by decide) A x
        (euclideanAppend
          (euclideanOne
            (projectionScalar (pinnedChordDirection y z) x))
          (pinnedChordDirection y z))
        (r - pinnedChordDyadicPrecision y z hyz r hsmall hr)
        (r - pinnedChordDyadicPrecision y z hyz r hsmall hr) σ : ℝ) +
      c * Real.logb 2 ((r : ℝ) + 2) + c

/-- The bounded-region circle-information form of the
Stull, Lemma 29, Remark (L29'), used in Stull, Theorem 28,
equation (51):
K^{A,σ}_t(y)+K^{A,σ}_{r-t,r}(x|y)
≤ K^{A,σ}_r(z)+K^{A,σ}_{r-t,r-t}(x|p_{e'}x,e')
+c_R log₂(r+2)+c_R. -/
def PinnedLemma29BoundedCircleEstimate (A : Set ℕ) : Prop :=
  ∀ R : ℕ, ∃ c : ℝ, 0 ≤ c ∧
    ∀ (x y z : PlanePoint) (σ : BitString) (r : ℕ)
      (hyz : y ≠ z)
      (heq : dist x y = dist x z)
      (hsmall : dist y z < 1)
      (hr : dyadicRadius r ≤ dist y z)
      (hx : ‖x‖ ≤ (R : ℝ))
      (hy : ‖y‖ ≤ (R : ℝ))
      (hz : ‖z‖ ≤ (R : ℝ)),
      let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
      (advisedPrecisionComplexityNat 2 A y t σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A x y (r - t) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            2 3 (by decide) (by decide) A x
            (euclideanAppend
              (euclideanOne
                (projectionScalar (pinnedChordDirection y z) x))
              (pinnedChordDirection y z))
            (r - t) (r - t) σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c

/-- Fixed x,y uniformity over z,σ,r is what Stull,
Theorem 28 consumes from Stull, Lemma 29, Remark (L29').
The coefficient precedes every competing point and precision. -/
def PinnedLemma29CircleEstimateAtPoints
    (A : Set ℕ) (x y : PlanePoint) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ∀ (z : PlanePoint) (σ : BitString) (r : ℕ)
      (hyz : y ≠ z)
      (heq : dist x y = dist x z)
      (hsmall : dist y z < 1)
      (hr : dyadicRadius r ≤ dist y z),
      let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
      (advisedPrecisionComplexityNat 2 A y t σ : ℝ) +
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A x y (r - t) r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
          (advisedConditionalPrecisionComplexityNat
            2 3 (by decide) (by decide) A x
            (euclideanAppend
              (euclideanOne
                (projectionScalar (pinnedChordDirection y z) x))
              (pinnedChordDirection y z))
            (r - t) (r - t) σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c

/-- A bounded-region circle estimate implies the fixed-pin,
fixed-point estimate used in Stull, Theorem 28.
Even a competitor outside the compact set containing y is
bounded when its distance from y is below one. -/
theorem pinnedLemma29_circle_at_points_of_bounded
    (A : Set ℕ)
    (h : PinnedLemma29BoundedCircleEstimate A)
    (x y : PlanePoint) :
    PinnedLemma29CircleEstimateAtPoints A x y := by
  obtain ⟨R, hR⟩ :=
    exists_nat_gt (max ‖x‖ (‖y‖ + 1))
  obtain ⟨c, hc, hBound⟩ := h R
  refine ⟨c, hc, ?_⟩
  intro z σ r hyz heq hsmall hr
  have hx : ‖x‖ ≤ (R : ℝ) := by
    have hm : ‖x‖ ≤ max ‖x‖ (‖y‖ + 1) := le_max_left _ _
    exact hm.trans hR.le
  have hy : ‖y‖ ≤ (R : ℝ) := by
    have hm : ‖y‖ + 1 ≤ max ‖x‖ (‖y‖ + 1) :=
      le_max_right _ _
    linarith only [hm, hR]
  have hdist : ‖z‖ ≤ ‖y‖ + dist y z := by
    have hsum : (z - y) + y = z := by abel
    calc
      ‖z‖ = ‖(z - y) + y‖ := by rw [hsum]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ = ‖y‖ + dist y z := by
        rw [dist_eq_norm, norm_sub_rev]
        ring
  have hz : ‖z‖ ≤ (R : ℝ) := by
    have hm : ‖y‖ + 1 ≤ max ‖x‖ (‖y‖ + 1) :=
      le_max_right _ _
    linarith only [hdist, hsmall, hm, hR]
  exact hBound x y z σ r hyz heq hsmall hr hx hy hz

/-- The escaping-coordinate circle algebra: for
a=1/4−2Hu+u², the points x=(a,2H), y=(0,H)
and z=(1/2,H+u) are equidistant from x.
Stull, Lemma 29, equal-radius hypothesis. -/
theorem pinnedChordEscaping_squaredRadius
    (H u : ℝ) :
    ((1 / 4 : ℝ) - 2 * H * u + u ^ 2) ^ 2 +
        (2 * H - H) ^ 2 =
      (((1 / 4 : ℝ) - 2 * H * u + u ^ 2) -
        (1 / 2 : ℝ)) ^ 2 +
      (2 * H - (H + u)) ^ 2 := by
  ring


end

end Kolmogorov.PointToSet
