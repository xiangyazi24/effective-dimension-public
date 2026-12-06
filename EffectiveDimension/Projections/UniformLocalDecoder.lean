/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformLocalEstimates
import EffectiveDimension.Oracle.BudgetedSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local finite-condition information for planar projection fibres

The finite query keeps the supplied rational condition centre,
direction centre, scalar centre, precision, and annulus index.
The budgeted search is relative only to the original oracle.

The first-hit test must be localized to the supplied condition
centre, and its geometric acceptance must be related to an exact
fibre witness before the rank inequality of Stull, Theorem 13,
Section 3.3 can be applied. This file records the budgeted
first-hit consequences, the two-coordinate offset capacity,
the strict-slack rank consequence, and the conditional-centre
accounting for equations (3.4)--(3.5).

`advisedFibreLocalEstimatesUniform_of_local_codes` reduces the local
estimates interface to the per-centre contract `FibreLocalCodeBound`;
that contract (the decoder with its variable signed offset, assembled
from the pieces here) is not proved in this module.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability RealInnerProductSpace

noncomputable section

/-- The finite query records the actual rational condition centre,
finite direction and scalar centres, and both precision and annulus
indices. Stull, Theorem 13, Section 3.3, localized first-hit search. -/
def fibreLocalSearchQuery
    (q direction scalar : BitString) (r a s : ℕ) : BitString :=
  pairCode (pairCode q (pairCode direction scalar))
    (pairCode (natBits r) (pairCode (natBits a) (natBits s)))

/-- The first program of bounded length passing a computable
annular test is selected relative to the base oracle; the
annulus index is retained with the rational output.
The rational test is supplied explicitly, so its localization
and incidence properties are not presumed.
Stull, Theorem 13, Section 3.3; Lutz–Stull (2020), Lemma 3.1. -/
noncomputable def fibreLocalFirstHit
    (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun u : BitString × BitString => T u.1 u.2))
    (σ q direction scalar : BitString)
    (r a s budget : ℕ) : Part (BitString × ℕ) :=
  (budgetedSearchOutput A T hT σ
    (fibreLocalSearchQuery q direction scalar r a s) budget).map
      (fun y => (y, s))

/-- Every finite-query first hit satisfies its rational test and
is described by a base-oracle program of the stipulated length.
Stull, Theorem 13, Section 3.3; Lutz–Stull (2020), Lemma 3.1. -/
theorem fibreLocalFirstHit_sound
    (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun u : BitString × BitString => T u.1 u.2))
    (σ q direction scalar : BitString)
    (r a s budget : ℕ) (y : BitString)
    (hy : (y, s) ∈
      fibreLocalFirstHit A T hT σ q direction scalar r a s budget) :
    T (fibreLocalSearchQuery q direction scalar r a s) y = true ∧
      oraclePrefixComplexityNat A y σ ≤ budget := by
  change (y, s) ∈
    (budgetedSearchOutput A T hT σ
      (fibreLocalSearchQuery q direction scalar r a s) budget).map
        (fun output => (output, s)) at hy
  obtain ⟨output, houtput, heq⟩ := (Part.mem_map_iff _).mp hy
  have heqOutput : output = y := congrArg Prod.fst heq
  subst output
  exact budgetedSearchOutput_sound A T hT σ
    (fibreLocalSearchQuery q direction scalar r a s) budget y houtput

/-- If a bounded-length base-oracle program produces a rational
centre accepted by the specified annular test, the partial
first-hit search terminates. This is the precise budgeted
completeness condition; an arbitrary geometric fibre witness
alone supplies no program within the budget.
Stull, Theorem 13, Section 3.3; Lutz–Stull (2020), Lemma 3.1. -/
theorem fibreLocalFirstHit_complete_of_program
    (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun u : BitString × BitString => T u.1 u.2))
    (σ q direction scalar : BitString)
    (r a s budget : ℕ)
    (hex : ∃ p y : BitString,
      p.length ≤ budget ∧
        produces (optimalOraclePrefix A) p σ y ∧
        T (fibreLocalSearchQuery q direction scalar r a s) y = true) :
    (fibreLocalFirstHit A T hT
      σ q direction scalar r a s budget).Dom := by
  have hExists := budgetedSearchOutput_exists A T hT σ
    (fibreLocalSearchQuery q direction scalar r a s) budget hex
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hExists
  apply Part.dom_iff_mem.mpr
  refine ⟨(y, s), ?_⟩
  exact Part.mem_map (fun output => (output, s)) hy

/-- The same base-oracle machine recovers a first-hit output
relative to the finite query and budget, independently of
the rational condition, direction and scalar centres.
Stull, Theorem 13, Section 3.3; Lutz–Stull (2020), Lemma 3.1. -/
theorem fibreLocalFirstHit_description
    (A : Set ℕ)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun u : BitString × BitString => T u.1 u.2)) :
    ∃ c : ℕ, ∀
      (σ q direction scalar : BitString)
      (r a s budget : ℕ) (y : BitString),
      (y, s) ∈ fibreLocalFirstHit A T hT
        σ q direction scalar r a s budget →
      oraclePrefixComplexityNat A y σ ≤
        oraclePrefixComplexityNat A
          (pairCode (fibreLocalSearchQuery q direction scalar r a s)
            (natBits budget)) σ + c := by
  obtain ⟨c, hc⟩ := budgetedSearchOutput_recoverable A T hT
  refine ⟨c, ?_⟩
  intro σ q direction scalar r a s budget y hy
  change (y, s) ∈
    (budgetedSearchOutput A T hT σ
      (fibreLocalSearchQuery q direction scalar r a s) budget).map
        (fun output => (output, s)) at hy
  obtain ⟨output, houtput, heq⟩ := (Part.mem_map_iff _).mp hy
  have heqOutput : output = y := congrArg Prod.fst heq
  subst output
  exact hc σ (fibreLocalSearchQuery q direction scalar r a s)
    budget y houtput

/-- A first hit of the existing bounded-shell rational incidence
test has an exact-fibre witness with uniform dyadic displacement.
This fact does not assert that the witness lies in the
2^(-a)-ball about the distinguished point.
Lutz–Stull (2018), MFCS Lemma 8; Stull, Theorem 13,
Section 3.3. -/
theorem fibreFirstHit_exact_fibre_of_incidence
    (A : Set ℕ) (z e : PlanePoint)
    (q₀ e₀ : Fin 2 → ℚ) (M t : ℚ)
    (σ : BitString) (r budget : ℕ)
    (he : ‖e‖ = 1)
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ))
    (hdir : dist (rationalEuclideanPoint e₀) e < dyadicRadius r)
    (hscalar :
      |(t : ℝ) - projectionScalar e z| < dyadicRadius r)
    (y : BitString)
    (hy : y ∈ projectionIncidenceBaseFirstHit A q₀ M σ
      (projectionIncidenceSearchWord q₀ e₀ t 0 0 r) budget) :
    ∃ w : PlanePoint,
      projectionScalar e w = projectionScalar e z ∧
        ‖w - rationalEuclideanPoint
          (rationalEuclideanVectorDecode 2 y)‖ ≤
            (3 * (M : ℝ)) * dyadicRadius r ∧
        oraclePrefixComplexityNat A y σ ≤ budget := by
  have hSound :=
    projectionIncidenceBaseFirstHit_sound A q₀ M σ
      (projectionIncidenceSearchWord q₀ e₀ t 0 0 r)
      budget y hy
  obtain ⟨w, hprojection, herror⟩ :=
    projectionIncidence_exact_fibre q₀ e₀ M t e z r
      he hM hdir hscalar y
      (by
        have htest := hSound.1
        change projectionIncidenceCoreTest q₀ M
          (decodeFirst
            (projectionIncidenceSearchWord q₀ e₀ t 0 0 r))
          y = true at htest
        simpa only [projectionIncidenceSearchWord,
          decodeFirst_pairCode] using htest)
  exact ⟨w, hprojection, herror, hSound.2⟩

/-- Two independent signed integer offsets of coordinate magnitude
at most 2^(n-s) require at most nine times 2^(2(n-s))
candidate indices, independent of their signs.
Stull, Theorem 13, Section 3.3, two-dimensional offset count. -/
theorem fibreSignedOffset_count (d : ℕ) :
    (2 * (2 : ℕ) ^ d + 1) ^ 2 ≤
      9 * (2 : ℕ) ^ (2 * d) := by
  have hpos : 0 < (2 : ℕ) ^ d := pow_pos (by norm_num) _
  have hsmall :
      2 * (2 : ℕ) ^ d + 1 ≤ 3 * (2 : ℕ) ^ d := by omega
  have hPow : ((2 : ℕ) ^ d) ^ 2 = (2 : ℕ) ^ (2 * d) := by
    rw [← pow_mul]
    congr 1
    omega
  calc
    (2 * (2 : ℕ) ^ d + 1) ^ 2 ≤
        (3 * (2 : ℕ) ^ d) ^ 2 :=
      Nat.pow_le_pow_left hsmall 2
    _ = 9 * (2 : ℕ) ^ (2 * d) := by
      rw [mul_pow, hPow]
      norm_num

/-- The two-coordinate offset index fits in a binary word
of length 2(n-s)+4 when the signed coordinate bound is
2^(n-s). Any larger fixed radius changes only the
additive constant.
Stull, Theorem 13, Section 3.3, offset cost (O). -/
theorem fibreSignedOffset_binary_capacity (d : ℕ) :
    (2 * (2 : ℕ) ^ d + 1) ^ 2 ≤
      (2 : ℕ) ^ (2 * d + 4) := by
  calc
    _ ≤ 9 * (2 : ℕ) ^ (2 * d) :=
      fibreSignedOffset_count d
    _ ≤ 16 * (2 : ℕ) ^ (2 * d) :=
      Nat.mul_le_mul_right ((2 : ℕ) ^ (2 * d))
        (by norm_num : 9 ≤ 16)
    _ = (2 : ℕ) ^ (2 * d + 4) := by
      rw [pow_add]
      norm_num [Nat.mul_comm]

/-- The strict error threshold in the annular competitor argument
gives n-s ≤ (3/2)θn plus a uniform logarithmic error.
Its threshold precedes the direction, witness, and all scales.
Stull, Theorem 13, Section 3.3, (S). -/
theorem fibreFirstHit_separation_uniform
    (A : Set ℕ) (z : PlanePoint)
    (θ : ℚ) (hθ : 0 < θ)
    (C : ℝ) (hC : 0 ≤ C) :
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
          (η : ℝ) * (r : ℝ) +
            ((θ : ℝ) / 2) * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C →
        ((r - s : ℕ) : ℝ) ≤
          (3 / 2 : ℝ) * (θ : ℝ) * (r : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨N, hN, hRank⟩ :=
    fibreFirstHit_twoDimensional_rank_uniform A z θ hθ C hC
  refine ⟨N, hN, ?_⟩
  intro η e w r a s hr has hsr hnear hlow hhigh
    hprojection hCompetitor hUpper
  have hTwo :=
    hRank η e w r a s hr has hsr hnear hlow hhigh
      hprojection hCompetitor hUpper
  linarith only [hTwo]

/-- The min-over-outputs/max-over-conditions convention follows
from an output bound valid at every pair of rational condition
centres. The cap word remains in the ordinary finite condition.
Stull, Theorem 13, Section 3.3, (3.5'). -/
theorem fibreAdvisedConditionalComplexityNat_le_of_centres
    (A : Set ℕ) (z e : PlanePoint)
    (r a B : ℕ) (σ : BitString)
    (h : ∀ j : ℕ,
      dist ((euclideanPresentation 3).ι j)
        (euclideanAppend
          (euclideanOne (projectionScalar e z)) e) <
          dyadicRadius r →
        ∀ k : ℕ,
          dist ((euclideanPresentation 2).ι k) z < dyadicRadius a →
          ∃ i : ℕ,
            dist ((euclideanPresentation 2).ι i) z <
              dyadicRadius r ∧
            oraclePrefixComplexityNat A
              (natBits (euclideanCanonicalIndex 2 i))
              (pairCode
                (pairCode
                  (natBits (euclideanCanonicalIndex 3 j))
                  (natBits (euclideanCanonicalIndex 2 k))) σ) ≤ B) :
    advisedFibreConditionalComplexityNat A z e r a σ ≤ B := by
  have hBound :
      advisedFibreConditionalComplexity A z e r a σ ≤
        (B : ENat) := by
    unfold advisedFibreConditionalComplexity
    refine iSup_le fun j => iSup_le fun hj =>
      iSup_le fun k => iSup_le fun hk => ?_
    obtain ⟨i, hi, hcost⟩ := h j hj k hk
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hcost)
  change (advisedFibreConditionalComplexity A z e r a σ).toNat ≤ B
  have hFinite :
      advisedFibreConditionalComplexity A z e r a σ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top B) hBound
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat hFinite]
  exact hBound

/-- A common real-valued bound for all rational condition centres
passes to the advised four-precision quantity with at most one
unit of integer-rounding overhead.
Stull, Theorem 13, Section 3.3, (3.5'). -/
theorem fibreAdvisedConditionalComplexityNat_le_of_real_centres
    (A : Set ℕ) (z e : PlanePoint)
    (r a : ℕ) (σ : BitString)
    (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ j : ℕ,
      dist ((euclideanPresentation 3).ι j)
        (euclideanAppend
          (euclideanOne (projectionScalar e z)) e) <
          dyadicRadius r →
        ∀ k : ℕ,
          dist ((euclideanPresentation 2).ι k) z < dyadicRadius a →
          ∃ i : ℕ,
            dist ((euclideanPresentation 2).ι i) z <
              dyadicRadius r ∧
            (oraclePrefixComplexityNat A
              (natBits (euclideanCanonicalIndex 2 i))
              (pairCode
                (pairCode
                  (natBits (euclideanCanonicalIndex 3 j))
                  (natBits (euclideanCanonicalIndex 2 k))) σ) : ℝ) ≤ E) :
    (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) ≤
      E + 1 := by
  let B : ℕ := ⌈E⌉₊
  have hLower : E ≤ (B : ℝ) := by
    dsimp only [B]
    exact Nat.le_ceil E
  have hUpper : (B : ℝ) < E + 1 := by
    dsimp only [B]
    exact Nat.ceil_lt_add_one hE
  have hNat :
      advisedFibreConditionalComplexityNat A z e r a σ ≤ B := by
    apply fibreAdvisedConditionalComplexityNat_le_of_centres
      A z e r a B σ
    intro j hj k hk
    obtain ⟨i, hi, hcost⟩ := h j hj k hk
    refine ⟨i, hi, ?_⟩
    exact_mod_cast (hcost.trans hLower)
  have hReal :
      (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) ≤
        (B : ℝ) := by
    exact_mod_cast hNat
  linarith only [hReal, hUpper]

/-- A condition-centre-uniform local decoding contract with one
coefficient and threshold chosen before the cap level, precisions,
direction, and both rational condition centres.
It is the per-centre form of Stull, Theorem 13, Section 3.3,
equation (3.5), required before taking the maximum of minima. -/
def FibreLocalCodeBound
    (A : Set ℕ) (z : PlanePoint) (θ : ℚ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧
    ∃ N : ℕ, 4 ≤ N ∧
      ∀ η : ℚ, 0 ≤ η →
        ∀ (a r : ℕ), 1 ≤ a → a ≤ r → N ≤ r →
          ∀ e : PlanePoint, ‖e‖ = 1 →
            (advisedPrecisionComplexityNat 2 A z r
              (advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r) : ℝ) ≤
              ((η : ℝ) + (θ : ℝ) / 2) * (r : ℝ) →
            AdvisedFibreCompetitorCondition A z e η θ r a →
            ∀ j : ℕ,
              dist ((euclideanPresentation 3).ι j)
                (euclideanAppend
                  (euclideanOne (projectionScalar e z)) e) <
                dyadicRadius r →
              ∀ k : ℕ,
                dist ((euclideanPresentation 2).ι k) z <
                  dyadicRadius a →
                ∃ i : ℕ,
                  dist ((euclideanPresentation 2).ι i) z <
                    dyadicRadius r ∧
                  (oraclePrefixComplexityNat A
                    (natBits (euclideanCanonicalIndex 2 i))
                    (pairCode
                      (pairCode
                        (natBits (euclideanCanonicalIndex 3 j))
                        (natBits (euclideanCanonicalIndex 2 k)))
                      (advisedCapAdvice 2 (by norm_num)
                        A z (η : ℝ) r)) : ℝ) ≤
                    3 * (θ : ℝ) * (r : ℝ) +
                      fibreParameterComplexity A θ η +
                      D * Real.logb 2 ((r : ℝ) + 2) + D

/-- The four-precision local row follows once the uniform
per-condition-centre decoding contract is proved: the
compiled cap-word-removal estimate supplies equation (3.4),
and the maximum/minimum argument supplies equation (3.5').
Stull, Theorem 13, Section 3.3. -/
theorem advisedFibreLocalEstimatesUniform_of_local_codes
    (A : Set ℕ) (z : PlanePoint)
    (hCodes :
      ∀ θ : ℚ, 0 < θ → FibreLocalCodeBound A z θ) :
    AdvisedFibreLocalEstimatesUniform A z := by
  obtain ⟨Cremoval, hCremoval, hRemoval⟩ :=
    fibreCapWordRemoval_fourPrecision_uniform A z
  intro θ hθ
  obtain ⟨Ccode, hCcode, N, hN, hDecoder⟩ := hCodes θ hθ
  let C : ℝ := Ccode + Cremoval + 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [hCcode, hCremoval]
  refine ⟨C, hC, N, hN, ?_⟩
  intro η hη a r ha har hNr e he hCap hCompetitor
  have hηReal : (0 : ℝ) ≤ (η : ℝ) := by
    exact_mod_cast hη
  have hRemoveAt :=
    hRemoval (η : ℝ) hηReal e r a
  have hCodesAt :=
    hDecoder η hη a r ha har hNr
      e he hCap hCompetitor
  let σ := advisedCapAdvice 2 (by norm_num) A z (η : ℝ) r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  let E : ℝ :=
    3 * (θ : ℝ) * (r : ℝ) +
      fibreParameterComplexity A θ η + Ccode * L + Ccode
  have hE : 0 ≤ E := by
    have hθReal : (0 : ℝ) ≤ (θ : ℝ) := by
      exact_mod_cast (le_of_lt hθ)
    have hParam : 0 ≤ fibreParameterComplexity A θ η := by
      dsimp [fibreParameterComplexity]
      positivity
    dsimp only [E]
    positivity
  have hAdvised :
      (advisedFibreConditionalComplexityNat
        A z e r a σ : ℝ) ≤ E + 1 := by
    apply fibreAdvisedConditionalComplexityNat_le_of_real_centres
      A z e r a σ E hE
    intro j hj k hk
    obtain ⟨i, hi, hcost⟩ := hCodesAt j hj k hk
    refine ⟨i, hi, ?_⟩
    simpa only [E, L, σ] using hcost
  have hCoeff : Ccode ≤ C := by
    dsimp only [C]
    linarith only [hCremoval]
  have hConst : Ccode + 1 ≤ C := by
    dsimp only [C]
    linarith only [hCremoval]
  have hRemoveCoeff : Cremoval ≤ C := by
    dsimp only [C]
    linarith only [hCcode]
  have hRemoveConst : Cremoval ≤ C := hRemoveCoeff
  have hScaleCode := mul_le_mul_of_nonneg_right hCoeff hL
  have hScaleRemoval :=
    mul_le_mul_of_nonneg_right hRemoveCoeff hL
  have hAdvisedBound :
      (advisedFibreConditionalComplexityNat
        A z e r a σ : ℝ) ≤
        3 * (θ : ℝ) * (r : ℝ) +
          fibreParameterComplexity A θ η + C * L + C := by
    dsimp only [E] at hAdvised
    linarith only [hAdvised, hScaleCode, hConst]
  refine ⟨?_, ?_⟩
  · change
        (fibreConditionalComplexityNat A z e r a : ℝ) ≤
        (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) +
          max 0
            ((precisionComplexityNat (euclideanPresentation 2) A z
              (dyadicRadius r) : ℝ) - (η : ℝ) * (r : ℝ)) +
          C * L + C
    simpa only [σ, L] using
      (show
        (fibreConditionalComplexityNat A z e r a : ℝ) ≤
          (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) +
            max 0
              ((precisionComplexityNat (euclideanPresentation 2) A z
                (dyadicRadius r) : ℝ) - (η : ℝ) * (r : ℝ)) +
            C * L + C from by
              have hRaw :
                  (fibreConditionalComplexityNat A z e r a : ℝ) ≤
                    (advisedFibreConditionalComplexityNat
                      A z e r a σ : ℝ) +
                    max 0
                      ((precisionComplexityNat (euclideanPresentation 2)
                        A z (dyadicRadius r) : ℝ) -
                        (η : ℝ) * (r : ℝ)) +
                    Cremoval * L + Cremoval := by
                      simpa only [σ, L] using hRemoveAt
              linarith only
                [hRaw, hScaleRemoval, hRemoveConst])
  · simpa only [L, σ] using hAdvisedBound

end

end Kolmogorov.PointToSet
