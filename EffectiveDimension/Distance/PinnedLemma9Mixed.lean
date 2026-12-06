/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma9Conditions
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Line.AdvisedChain

/-!
# Mixed-precision projection complexity

Stull, Pinned Distance Sets Using Effective Dimension, Lemma 9.
The two hypotheses refer to ordinary complexity. The conclusion
uses a chosen oracle and independent finite direction and spatial
condition centres. The scalar description is paid in that oracle;
the ordinary fibre enumeration uses no cap advice.

The error coefficient is uniform in the direction, cap level and
precisions, after choosing the point, positive tolerance and oracle.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

private def pinnedProjectionChainCondition (w : BitString) : BitString :=
  pairCode (pairCode (decodeSecond w) (decodeFirst (decodeFirst w)))
    (decodeSecond (decodeFirst w))

private theorem pinnedProjectionChainCondition_computable :
    Computable pinnedProjectionChainCondition := by
  have hd := decodeFirst_computable.comp decodeFirst_computable
  have hz := decodeSecond_computable.comp decodeFirst_computable
  have hs := pairCode_computable.comp (decodeSecond_computable.pair hd)
  have h := pairCode_computable.comp (hs.pair hz)
  exact h.of_eq (fun _ => rfl)

/-- The scalar output can be paid for before recovering the point,
using the very same two finite conditions. Stull, Lemma 9. -/
theorem pinnedProjection_mixed_chain (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v d q : BitString),
      (oraclePrefixComplexityNat A u (pairCode d q) : ℝ) ≤
        (oraclePrefixComplexityNat A v (pairCode d q) : ℝ)+
        (oraclePrefixComplexityNat A u (pairCode (pairCode v d) q) : ℝ)+C := by
  obtain ⟨a,ha⟩ := oracle_condition_map_le A pinnedProjectionChainCondition
    pinnedProjectionChainCondition_computable
  obtain ⟨b,hb⟩ := oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨c,hc⟩ := oracle_string_chain_in_context A
  refine ⟨(a : ℝ)+(b : ℝ)+|c|,by positivity,?_⟩
  intro u v d q
  let w := pairCode d q
  have hm := ha u (pairCode w v)
  have heq : pinnedProjectionChainCondition (pairCode w v) =
      pairCode (pairCode v d) q := by
    simp only [pinnedProjectionChainCondition,w,decodeFirst_pairCode,decodeSecond_pairCode]
  rw [heq] at hm
  have hmR :
      (oraclePrefixComplexityNat A u (pairCode w v) : ℝ) ≤
        (oraclePrefixComplexityNat A u (pairCode (pairCode v d) q) : ℝ)+(a : ℝ) := by
    exact_mod_cast hm
  have hp := hb (pairCode v u) w
  rw [decodeSecond_pairCode] at hp
  have hpR : (oraclePrefixComplexityNat A u w : ℝ) ≤
      (oraclePrefixComplexityNat A (pairCode v u) w : ℝ)+(b : ℝ) := by
    exact_mod_cast hp
  have hh := (hc w v u).1
  change (oraclePrefixComplexityNat A u w : ℝ) ≤ _
  linarith only [hmR,hpR,hh,le_abs_self c]

private theorem pinnedProjection_condition_read (A : Set ℕ) :
    ∃ C : ℕ, ∀ d q : BitString,
      oraclePrefixComplexityNat A q (pairCode d q) ≤ C := by
  have hf : Computable (fun p : BitString × BitString => decodeSecond p.2) :=
    decodeSecond_computable.comp Computable.snd
  obtain ⟨a,ha⟩ := oracle_output_condition_map_le A
    (fun _ v => decodeSecond v) hf.to₂
  obtain ⟨b,hb⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨oracleComplexity A []+a+b,?_⟩
  intro d q
  have h := ha [] (pairCode d q)
  rw [decodeSecond_pairCode] at h
  have h' := hb [] (pairCode d q)
  change oraclePrefixComplexityNat A [] (pairCode d q) ≤ oracleComplexity A []+b at h'
  omega

private def pinnedProjectionReplaceSpatial (q w : BitString) : BitString :=
  pairCode (decodeFirst w) q

private theorem pinnedProjectionReplaceSpatial_computable (q : BitString) :
    Computable (pinnedProjectionReplaceSpatial q) := by
  have h := pairCode_computable.comp
    (decodeFirst_computable.pair (Computable.const q))
  exact h.of_eq (fun _ => rfl)

/-- The mixed-precision conclusion of Stull, Lemma 9, for the
individually chosen oracle machine. Both hypotheses use ordinary
complexity, and no cap advice or additional competitor hypothesis
is required. The bound holds also at zero and reversed precisions. -/
theorem pinnedProjectionLemma_mixed
    (A : Set ℕ) (z : PlanePoint) (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (e : PlanePoint) (η : ℚ) (r t : ℕ),
        ‖e‖ = 1 → 0 ≤ η →
        (precisionComplexityNat (euclideanPresentation 2)
          (∅ : Set ℕ) z (dyadicRadius r) : ℝ) ≤
          ((η : ℝ) + (ε : ℝ)/2)*(r : ℝ) →
        PinnedProjectionFibreSeparation z e η ε r t →
        (pinnedProjectionPointTriplePrecision A z e r t : ℝ) ≤
          (pinnedProjectionScalarTriplePrecision A z e r t : ℝ)+
            3*(ε : ℝ)*(r : ℝ)+fibreParameterComplexity (∅ : Set ℕ) ε η+
            C*finiteConditionedLog r+C := by
  obtain ⟨P,hP,hFibre⟩ := pinnedProjection_ordinary_fibre z ε hε
  obtain ⟨Q,hQ,hSeparate⟩ := pinnedProjection_separate_output A
  obtain ⟨S,hS,hChain⟩ := pinnedProjection_mixed_chain A
  obtain ⟨a,ha⟩ := pinnedProjection_condition_read A
  let k₀ := euclideanPointIndex z 1
  let q₀ := natBits (euclideanCanonicalIndex 2 k₀)
  obtain ⟨b,hb⟩ := oracle_condition_map_le A
    (pinnedProjectionReplaceSpatial q₀) (pinnedProjectionReplaceSpatial_computable q₀)
  let C : ℝ := P+Q+S+(a : ℝ)+(b : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  refine ⟨C,hC,?_⟩
  intro e η r t he _hη hseed hsep
  let L := finiteConditionedLog r
  let T := pinnedProjectionScalarTriplePrecision A z e r t
  let E : ℝ := (T : ℝ)+3*(ε : ℝ)*(r : ℝ)+C*L+C
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans
    (finiteConditionedLog_one_le r)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let B : ℕ := ⌊E⌋₊
  have hPoint : pinnedProjectionPointTriplePrecision A z e r t ≤ B := by
    change (pinnedTwoConditionCost A z e z r r t).toNat ≤ B
    apply pinnedTwoConditionCost_le_of_centres
    intro j hj k hk
    let d := natBits (euclideanCanonicalIndex 2 j)
    let q := natBits (euclideanCanonicalIndex 2 k)
    by_cases hrt : r ≤ t
    · refine ⟨k,hk.trans_le (dyadicRadius_antitone hrt),?_⟩
      have hcost : (oraclePrefixComplexityNat A q (pairCode d q) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast ha d q
      have haC : (a : ℝ) ≤ C := by
        dsimp only [C]
        linarith only [hP,hQ,hS,Nat.cast_nonneg (α := ℝ) b]
      have hmul := mul_nonneg hC hL
      have hεr := mul_nonneg hεR.le (Nat.cast_nonneg (α := ℝ) r)
      have hcostE : (oraclePrefixComplexityNat A q (pairCode d q) : ℝ) ≤ E := by
        dsimp only [E]
        linarith only [hcost,haC,hmul,hεr,Nat.cast_nonneg (α := ℝ) T]
      exact Nat.le_floor hcostE
    · have htr : t < r := lt_of_not_ge hrt
      obtain ⟨l,hl,hlCost⟩ := pinnedTwoConditionCost_output
        A (euclideanOne (projectionScalar e z)) e z r r t j k hj hk
      let v := natBits (euclideanCanonicalIndex 1 l)
      have hscalar : (oraclePrefixComplexityNat A v (pairCode d q) : ℝ) ≤ (T : ℝ) := by
        have h : oraclePrefixComplexityNat A v (pairCode d q) ≤ T := hlCost
        exact_mod_cast h
      have hRecover :
          ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
            (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i))
              (pairCode (pairCode v d) q) : ℝ) ≤
              3*(ε : ℝ)*(r : ℝ)+(P+Q)*L+(P+Q)+(b : ℝ) := by
        by_cases ht : 1 ≤ t
        · have hF := hFibre e η r t he ht htr.le hseed hsep
          obtain ⟨i,hi,hcost⟩ := hSeparate z e r t l j k hl hj hk
          refine ⟨i,hi,?_⟩
          change (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i))
            (pairCode (pairCode v d) q) : ℝ) ≤ _ at hcost
          change _ ≤ 3*(ε : ℝ)*(r : ℝ)+P*L+P at hF
          change _ ≤ (fibreConditionalComplexityNat (∅ : Set ℕ) z e r t : ℝ)+Q*L+Q at hcost
          nlinarith only [hF,hcost,Nat.cast_nonneg (α := ℝ) b]
        · have htr' : 1 ≤ r := by omega
          have hsep' : PinnedProjectionFibreSeparation z e η ε r 1 := by
            intro w hne hn hp hs
            have hn' := hn.trans_le (dyadicRadius_antitone (show t ≤ 1 by omega))
            exact hsep w hne hn' hp hs
          have hF := hFibre e η r 1 he le_rfl htr' hseed hsep'
          have hk₀ : dist ((euclideanPresentation 2).ι k₀) z < dyadicRadius 1 :=
            euclideanPointIndex_spec z 1
          obtain ⟨i,hi,hcost⟩ := hSeparate z e r 1 l j k₀ hl hj hk₀
          refine ⟨i,hi,?_⟩
          let u := natBits (euclideanCanonicalIndex 2 i)
          have hmap := hb u (pairCode (pairCode v d) q)
          have hmapEq : pinnedProjectionReplaceSpatial q₀ (pairCode (pairCode v d) q) =
              pairCode (pairCode v d) q₀ := by
            simp only [pinnedProjectionReplaceSpatial,decodeFirst_pairCode]
          rw [hmapEq] at hmap
          have hmapR : (oraclePrefixComplexityNat A u (pairCode (pairCode v d) q) : ℝ) ≤
              (oraclePrefixComplexityNat A u (pairCode (pairCode v d) q₀) : ℝ)+(b : ℝ) := by
            exact_mod_cast hmap
          change _ ≤ 3*(ε : ℝ)*(r : ℝ)+P*L+P at hF
          change (oraclePrefixComplexityNat A u (pairCode (pairCode v d) q₀) : ℝ) ≤
            (fibreConditionalComplexityNat (∅ : Set ℕ) z e r 1 : ℝ)+Q*L+Q at hcost
          nlinarith only [hF,hcost,hmapR]
      obtain ⟨i,hi,hcost⟩ := hRecover
      let u := natBits (euclideanCanonicalIndex 2 i)
      have hChainAt := hChain u v d q
      have hExtra := mul_nonneg
        (show 0 ≤ S+(a : ℝ)+(b : ℝ) by positivity) hL
      have hcostE : (oraclePrefixComplexityNat A u (pairCode d q) : ℝ) ≤ E := by
        change (oraclePrefixComplexityNat A u (pairCode (pairCode v d) q) : ℝ) ≤ _ at hcost
        dsimp only [E,C]
        nlinarith only [hscalar,hChainAt,hcost,hExtra,Nat.cast_nonneg (α := ℝ) a]
      exact ⟨i,hi,Nat.le_floor hcostE⟩
  have hPointR : (pinnedProjectionPointTriplePrecision A z e r t : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hPoint
  have hfloor : (B : ℝ) ≤ E := Nat.floor_le hE
  have hPar : 0 ≤ fibreParameterComplexity (∅ : Set ℕ) ε η := by
    unfold fibreParameterComplexity
    positivity
  change _ ≤ (T : ℝ)+3*(ε : ℝ)*(r : ℝ)+
    fibreParameterComplexity (∅ : Set ℕ) ε η+C*L+C
  dsimp only [E] at hfloor
  linarith only [hPointR,hfloor,hPar]

end

end Kolmogorov.PointToSet
