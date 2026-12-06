/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma9Enumeration
import EffectiveDimension.Distance.PinnedRecoveryComposition
import EffectiveDimension.Projections.ConditionalOracleSimulation
import EffectiveDimension.Euclidean.PointChainTheorem

/-!
# Finite rational conditions for projection recovery

Stull, Pinned Distance Sets Using Effective Dimension, Lemma 9.
Two independent condition balls have a minimum at every choice
of their rational centres. The scalar and direction centres
determine a legal joint centre by bounded dyadic corrections.
The ordinary search description is then simulated in a chosen oracle.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- Two independent finite condition balls and one output ball.
Stull, Section 2.1 and Lemma 9. -/
def pinnedTwoConditionCost {m n d : ℕ} (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d)) (r s t : ℕ) : ENat :=
  ⨆ j : ℕ, ⨆ (_hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s),
  ⨆ k : ℕ, ⨆ (_hk : dist ((euclideanPresentation d).ι k) z < dyadicRadius t),
  ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
    (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
      (pairCode (natBits (euclideanCanonicalIndex n j))
        (natBits (euclideanCanonicalIndex d k))) : ENat)

/-- A uniform bound for every admissible pair of conditions bounds
their maximum of output minima. Stull, Section 2.1. -/
theorem pinnedTwoConditionCost_le_of_centres {m n d : ℕ} (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d)) (r s t B : ℕ)
    (h : ∀ j : ℕ, dist ((euclideanPresentation n).ι j) y < dyadicRadius s →
      ∀ k : ℕ, dist ((euclideanPresentation d).ι k) z < dyadicRadius t →
      ∃ i : ℕ, dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
        oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j))
            (natBits (euclideanCanonicalIndex d k))) ≤ B) :
    (pinnedTwoConditionCost A x y z r s t).toNat ≤ B := by
  have hBound : pinnedTwoConditionCost A x y z r s t ≤ (B : ENat) := by
    unfold pinnedTwoConditionCost
    refine iSup_le fun j => iSup_le fun hj => iSup_le fun k => iSup_le fun hk => ?_
    obtain ⟨i,hi,hcost⟩ := h j hj k hk
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans (by exact_mod_cast hcost)
  have hf := ne_top_of_le_ne_top (ENat.natCast_ne_top B) hBound
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat hf]
  exact hBound

private theorem pinnedTwoConditionCost_finite {m n d : ℕ} (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d)) (r s t : ℕ) :
    pinnedTwoConditionCost A x y z r s t ≠ ⊤ := by
  obtain ⟨c,hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i := euclideanPointIndex x r
  have hi := euclideanPointIndex_spec x r
  let B := oracleNatComplexity A (euclideanCanonicalIndex m i)+c
  have hBound : pinnedTwoConditionCost A x y z r s t ≤ (B : ENat) := by
    unfold pinnedTwoConditionCost
    refine iSup_le fun j => iSup_le fun _ => iSup_le fun k => iSup_le fun _ => ?_
    have hcost :
        oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j))
            (natBits (euclideanCanonicalIndex d k))) ≤ B :=
      hc _ _
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans (by exact_mod_cast hcost)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top B) hBound

/-- At any supplied legal pair of condition centres, an output
attains a cost no greater than the maximum of minima.
Stull, Section 2.1 and Lemma 9. -/
theorem pinnedTwoConditionCost_output {m n d : ℕ} (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d)) (r s t j k : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s)
    (hk : dist ((euclideanPresentation d).ι k) z < dyadicRadius t) :
    ∃ i : ℕ, dist ((euclideanPresentation m).ι i) x < dyadicRadius r ∧
      oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j))
          (natBits (euclideanCanonicalIndex d k))) ≤
            (pinnedTwoConditionCost A x y z r s t).toNat := by
  classical
  let B := (pinnedTwoConditionCost A x y z r s t).toNat
  have hf := pinnedTwoConditionCost_finite A x y z r s t
  by_contra hNone
  have hLower (i : ℕ) (hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius r) :
      B+1 ≤ oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j))
          (natBits (euclideanCanonicalIndex d k))) := by
    have hn : ¬ oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
        (pairCode (natBits (euclideanCanonicalIndex n j))
          (natBits (euclideanCanonicalIndex d k))) ≤ B :=
      fun h => hNone ⟨i,hi,h⟩
    omega
  have hInner : (B+1 : ENat) ≤
      ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius r),
        (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
          (pairCode (natBits (euclideanCanonicalIndex n j))
            (natBits (euclideanCanonicalIndex d k))) : ENat) := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact_mod_cast hLower i hi
  have hTotal : (B+1 : ENat) ≤ pinnedTwoConditionCost A x y z r s t := by
    unfold pinnedTwoConditionCost
    exact le_iSup_of_le j (le_iSup_of_le hj
      (le_iSup_of_le k (le_iSup_of_le hk hInner)))
  have hEq : pinnedTwoConditionCost A x y z r s t = (B : ENat) := by
    exact (ENat.natCast_toNat hf).symm
  rw [hEq] at hTotal
  have hImpossible : B+1 ≤ B := ENat.natCast_le_natCast.mp hTotal
  omega

private theorem pinnedCanonical_rational (d : ℕ) (q : Fin d → ℚ) :
    natBits (euclideanCanonicalIndex d (decodeBits (rationalEuclideanVectorCode d q))) =
      rationalEuclideanVectorCode d q := by
  rw [euclideanCanonicalIndex_rationalVectorCode]
  unfold rationalEuclideanVectorCode
  have h : decodeBits (natBits (@Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q)) =
      @Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q := decodeBits_natBits _
  rw [h]

private abbrev PinnedConditionOffsets :=
  Fin (nearbyAdviceBound 1+1) ×
    Fin (nearbyAdviceBound 2+1) × Fin (refinementAdviceBound 3+1)

private def pinnedJoinCondition (i : PinnedConditionOffsets) (u : BitString × ℕ) :
    BitString :=
  let p := rationalConditionalNearbyCode 1 (decodeFirst (decodeFirst u.1)) u.2 i.1.val
  let e := rationalConditionalNearbyCode 2 (decodeSecond (decodeFirst u.1)) u.2 i.2.1.val
  let j := rationalEuclideanJoinCode 1 2 (pairCode p e)
  pairCode (rationalConditionalRefinementCode 3 j u.2 i.2.2.val) (decodeSecond u.1)

private theorem pinnedJoinCondition_computable (i : PinnedConditionOffsets) :
    Computable (pinnedJoinCondition i) := by
  have hw : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hr : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hpair := decodeFirst_computable.comp hw
  have hk := decodeSecond_computable.comp hw
  have hs := decodeFirst_computable.comp hpair
  have hd := decodeSecond_computable.comp hpair
  have hp := (rationalConditionalNearbyCode_computable 1).comp
    ((hs.pair hr).pair (Computable.const i.1.val))
  have he := (rationalConditionalNearbyCode_computable 2).comp
    ((hd.pair hr).pair (Computable.const i.2.1.val))
  have hj := (rationalEuclideanJoinCode_computable 1 2).comp
    (pairCode_computable.comp (hp.pair he))
  have hf := (rationalConditionalRefinementCode_computable 3).comp
    ((hj.pair hr).pair (Computable.const i.2.2.val))
  have h := pairCode_computable.comp (hf.pair hk)
  exact h.of_eq (fun _ => rfl)

private theorem pinnedJoinCondition_exists (z e : PlanePoint) (r : ℕ)
    (p : Fin 1 → ℚ) (v : Fin 2 → ℚ) (q : BitString)
    (hp : dist (rationalEuclideanPoint p)
      (euclideanOne (projectionScalar e z)) < dyadicRadius r)
    (hv : dist (rationalEuclideanPoint v) e < dyadicRadius r) :
    ∃ i : PinnedConditionOffsets,
      pinnedJoinCondition i
        (pairCode (pairCode (rationalEuclideanVectorCode 1 p)
          (rationalEuclideanVectorCode 2 v)) q,r) =
      pairCode (rationalEuclideanVectorCode 3 (realDyadicGrid
        (euclideanAppend (euclideanOne (projectionScalar e z)) e)
        (r+dyadicGridShift 3))) q := by
  obtain ⟨ip,hip,hpCode⟩ := rationalConditionalNearbyCode_exists
    (euclideanOne (projectionScalar e z)) p r (Metric.mem_ball.mpr hp)
  obtain ⟨iv,hiv,hvCode⟩ := rationalConditionalNearbyCode_exists
    e v r (Metric.mem_ball.mpr hv)
  let y := euclideanAppend (euclideanOne (projectionScalar e z)) e
  obtain ⟨ij,hij,hjCode⟩ := rationalConditionalRefinementCode_exists y r
  let i : PinnedConditionOffsets :=
    (⟨ip,Nat.lt_add_right 1 hip⟩,⟨iv,Nat.lt_add_right 1 hiv⟩,⟨ij,Nat.lt_add_right 1 hij⟩)
  refine ⟨i,?_⟩
  dsimp only [pinnedJoinCondition,i]
  simp only [decodeFirst_pairCode,decodeSecond_pairCode,hpCode,hvCode]
  have hjoin : rationalEuclideanJoinCode 1 2
      (pairCode (rationalEuclideanVectorCode 1
        (realDyadicGrid (euclideanOne (projectionScalar e z)) r))
        (rationalEuclideanVectorCode 2 (realDyadicGrid e r))) =
      rationalEuclideanVectorCode 3 (realDyadicGrid y r) := by
    simp only [rationalEuclideanJoinCode,decodeFirst_pairCode,decodeSecond_pairCode,
      rationalEuclideanVectorDecode_code,y,realDyadicGrid_append]
  rw [hjoin,hjCode]

private theorem pinnedOrdinaryOracle_reducible (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  change PartrecIn {charOracle A} (charOracle (∅ : Set ℕ))
  exact (ComputableIn.const (0 : ℕ)).partrecIn.of_eq (fun _ => by simp [charOracle])

/-- An ordinary fibre description gives a description in a chosen
oracle under the actual independent scalar, direction and point
conditions. No extra precision is required of the supplied centres.
Stull, Lemma 9. -/
theorem pinnedProjection_separate_output (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z e : PlanePoint) (r t l j k : ℕ),
        dist ((euclideanPresentation 1).ι l)
          (euclideanOne (projectionScalar e z)) < dyadicRadius r →
        dist ((euclideanPresentation 2).ι j) e < dyadicRadius r →
        dist ((euclideanPresentation 2).ι k) z < dyadicRadius t →
        ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
          (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i))
            (pairCode (pairCode (natBits (euclideanCanonicalIndex 1 l))
              (natBits (euclideanCanonicalIndex 2 j)))
              (natBits (euclideanCanonicalIndex 2 k))) : ℝ) ≤
          (fibreConditionalComplexityNat (∅ : Set ℕ) z e r t : ℝ)+
            C*finiteConditionedLog r+C := by
  obtain ⟨c,hc⟩ := oracle_condition_precision_finite_cost A
    pinnedJoinCondition pinnedJoinCondition_computable
  obtain ⟨d,hd⟩ := oraclePrefixComplexityNat_mono_oracle_conditional
    (∅ : Set ℕ) A (pinnedOrdinaryOracle_reducible A)
  let C : ℝ := 2+|c|+(d : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro z e r t l j k hl hj hk
  let p := stullRationalCenter 1 l
  let v := stullRationalCenter 2 j
  let q := natBits (euclideanCanonicalIndex 2 k)
  have hp : dist (rationalEuclideanPoint p)
      (euclideanOne (projectionScalar e z)) < dyadicRadius r := by
    rw [stullRationalCenter_ι 1 l] at hl
    exact hl
  have hv : dist (rationalEuclideanPoint v) e < dyadicRadius r := by
    rw [stullRationalCenter_ι 2 j] at hj
    exact hj
  have hpCode : natBits (euclideanCanonicalIndex 1 l) =
      rationalEuclideanVectorCode 1 p := stullRationalCenter_code 1 l
  have hvCode : natBits (euclideanCanonicalIndex 2 j) =
      rationalEuclideanVectorCode 2 v := stullRationalCenter_code 2 j
  obtain ⟨offset,hoffset⟩ := pinnedJoinCondition_exists z e r p v q hp hv
  let y := euclideanAppend (euclideanOne (projectionScalar e z)) e
  let grid := realDyadicGrid y (r+dyadicGridShift 3)
  let b := decodeBits (rationalEuclideanVectorCode 3 grid)
  have hb : dist ((euclideanPresentation 3).ι b) y < dyadicRadius r := by
    change dist ((euclideanPresentation 3).ι
      (decodeBits (rationalEuclideanVectorCode 3 grid))) y < dyadicRadius r
    rw [euclideanPresentation_rationalVectorCode_center]
    exact Metric.mem_ball.mp (realDyadicGrid_mem_ball y r)
  obtain ⟨i,hi,hcost⟩ := pinnedTwoConditionCost_output
    (∅ : Set ℕ) z y z r r t b k hb hk
  have hcost' : oraclePrefixComplexityNat (∅ : Set ℕ)
      (natBits (euclideanCanonicalIndex 2 i))
      (pairCode (natBits (euclideanCanonicalIndex 3 b)) q) ≤
        fibreConditionalComplexityNat (∅ : Set ℕ) z e r t := hcost
  have hbCode : natBits (euclideanCanonicalIndex 3 b) =
      rationalEuclideanVectorCode 3 grid := pinnedCanonical_rational 3 grid
  rw [hbCode] at hcost'
  let u := natBits (euclideanCanonicalIndex 2 i)
  let w := pairCode (pairCode (rationalEuclideanVectorCode 1 p)
    (rationalEuclideanVectorCode 2 v)) q
  have hSim : (oraclePrefixComplexityNat A u
        (pairCode (rationalEuclideanVectorCode 3 grid) q) : ℝ) ≤
      (fibreConditionalComplexityNat (∅ : Set ℕ) z e r t : ℝ)+(d : ℝ) := by
    exact_mod_cast ((hd u (pairCode (rationalEuclideanVectorCode 3 grid) q)).trans
      (Nat.add_le_add_right hcost' d))
  have hmap := hc offset u w r
  change _ ≤ (oraclePrefixComplexityNat A u
    (pinnedJoinCondition offset (w,r)) : ℝ)+2*Real.logb 2 ((r : ℝ)+1)+c at hmap
  change pinnedJoinCondition offset (w,r) =
    pairCode (rationalEuclideanVectorCode 3 grid) q at hoffset
  rw [hoffset] at hmap
  have hL : 0 ≤ finiteConditionedLog r :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (finiteConditionedLog_one_le r)
  have hLog : Real.logb 2 ((r : ℝ)+1) ≤ finiteConditionedLog r := by
    unfold finiteConditionedLog
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hExtra := mul_nonneg (show 0 ≤ |c|+(d : ℝ) by positivity) hL
  refine ⟨i,hi,?_⟩
  rw [hpCode,hvCode]
  change (oraclePrefixComplexityNat A u w : ℝ) ≤ _
  dsimp only [C]
  nlinarith only [hmap,hSim,hLog,hExtra,le_abs_self c]

end

end Kolmogorov.PointToSet
