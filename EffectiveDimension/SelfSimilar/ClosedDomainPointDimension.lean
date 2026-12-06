/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import EffectiveDimension.SelfSimilar.ClosedDomainComputable
import EffectiveDimension.SelfSimilar.VariableRatioRankDecoderIn
import EffectiveDimension.SelfSimilar.VariableRatioInformationComparison
import EffectiveDimension.SelfSimilar.VariableRatioRelativeIdentities
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Relative point dimensions of closed-domain coding points

Ambient interior balls give disjoint stopping-cylinder balls. Their
packing bound controls the finite rank advice in a relative decoder.
Domain-ideal evaluation supplies rational hubs and computes the ratios
in the original representing oracle. The two finite comparisons yield
the lower and strong point-dimension identities.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar
Fractals, Theorem 6.6, equations (6.10) and (6.11).
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Metric Set
open scoped Computability ENNReal Topology

noncomputable section


/-- An accurate rational hub belongs to its closed-domain cylinder.
Lutz--Mayordomo, Lemma 6.4. -/
theorem ClosedDomainOSC.hub_mem_cylinder {n k : ℕ}
    {S : ClosedDomainIFS n k} {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w)
    (w : List (Fin k)) :
    rationalEuclideanPoint (hub w) ∈ closedDomainCylinder S G w := by
  apply hOSC.hub_ball_subset_cylinder q l hball hub hhub w
  apply Metric.mem_ball.mpr
  rw [dist_self]
  have hratio := variableWordRatio_pos S.ratios w
  positivity

private def closedDomainHubSeparation (l : ℕ) (d α : ℝ) : ℝ :=
  (((2 : ℝ)⁻¹ ^ l) / 2) *
    (((2 : ℝ)⁻¹ ^ l) * (2 : ℝ) ^ (-(α / d)))

private theorem closedDomainStopping_hub_radius_lower
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    (l r : ℕ) (w : List (Fin k))
    (hw : VariableStoppingCrossing S.ratios A m₀ (r + l) w) :
    closedDomainHubSeparation l d α * dyadicRadius r <
      (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w := by
  have hband := (variableStoppingCrossing_ratio_band
    S.ratios A d α m₀ hm₀ (r + l) w hw).1
  have hscalePos : 0 < ((2 : ℝ)⁻¹ ^ l) / 2 := by positivity
  have hmul := mul_lt_mul_of_pos_left hband hscalePos
  have heq :
      closedDomainHubSeparation l d α * dyadicRadius r =
        (((2 : ℝ)⁻¹ ^ l) / 2) *
          ((2 : ℝ)⁻¹ ^ (r + l) * (2 : ℝ) ^ (-(α / d))) := by
    simp only [closedDomainHubSeparation, dyadicRadius, pow_add]
    ring
  exact heq.trans_lt hmul

/-- Nearby stopping cylinders have uniformly bounded cardinality.
The bound is chosen before precision, center and finite family.
Lutz--Mayordomo, Lemma 6.3 and Theorem 6.6. -/
theorem ClosedDomainOSC.stoppingCylinder_packing
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hGdiam : Metric.diam G ≤ (2 : ℝ) ^ l)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ (r : ℕ) (z : VariableRatioSpace n)
        (F : Finset (List (Fin k))),
        (∀ w ∈ F, VariableStoppingCrossing
          S.ratios A m₀ (r + l) w) →
        (∀ w ∈ F, ∃ x : VariableRatioSpace n,
          x ∈ closure (closedDomainCylinder S G w) ∧
          dist x z ≤ 2 * dyadicRadius r) →
        F.card < Γ := by
  classical
  have ha : 0 < closedDomainHubSeparation l d α := by
    dsimp only [closedDomainHubSeparation]
    positivity
  obtain ⟨Γ, hΓ, hpacking⟩ :=
    variableRatio_finite_euclidean_packing_bound
      n (closedDomainHubSeparation l d α) 3 ha
  refine ⟨Γ, hΓ, ?_⟩
  intro r z F hcross hmeet
  have hanchor (w : List (Fin k)) :
      rationalEuclideanPoint (hub w) ∈ closedDomainCylinder S G w :=
    hOSC.hub_mem_cylinder q l hball hub hhub w
  have hdiam (w : List (Fin k)) (hw : w ∈ F) :
      variableWordRatio S.ratios w * Metric.diam G ≤ dyadicRadius r := by
    have hu := variableStoppingCrossing_ratio_lt S.ratios A
      m₀ (r + l) w (hcross w hw)
    have hhalf : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + l) :=
      pow_nonneg (by norm_num) _
    have hcancel : ((2 : ℝ)⁻¹ ^ l) * (2 : ℝ) ^ l = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      variableWordRatio S.ratios w * Metric.diam G ≤
          ((2 : ℝ)⁻¹ ^ (r + l)) * Metric.diam G :=
        mul_le_mul_of_nonneg_right hu.le Metric.diam_nonneg
      _ ≤ ((2 : ℝ)⁻¹ ^ (r + l)) * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_left hGdiam hhalf
      _ = dyadicRadius r := by
        rw [pow_add]
        simp only [dyadicRadius]
        calc
          (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ l * (2 : ℝ) ^ l =
              (2 : ℝ)⁻¹ ^ r * ((2 : ℝ)⁻¹ ^ l * (2 : ℝ) ^ l) := by ring
          _ = (2 : ℝ)⁻¹ ^ r := by rw [hcancel]; ring
  have hlocal (w : List (Fin k)) (hw : w ∈ F) :
      dist (rationalEuclideanPoint (hub w)) z ≤
        3 * dyadicRadius r := by
    obtain ⟨x, hx, hxz⟩ := hmeet w hw
    have hxball := Metric.mem_closedBall.mp
      (hOSC.closure_cylinder_subset_closedBall w
        (rationalEuclideanPoint (hub w)) (hanchor w) hx)
    have hdist : dist (rationalEuclideanPoint (hub w)) x ≤
        dyadicRadius r := by
      have hdist' : dist (rationalEuclideanPoint (hub w)) x ≤
          variableWordRatio S.ratios w * Metric.diam G := by
        simpa only [dist_comm] using hxball
      exact hdist'.trans (hdiam w hw)
    have htri := dist_triangle (rationalEuclideanPoint (hub w)) x z
    linarith only [htri, hdist, hxz]
  have hsep (u : List (Fin k)) (hu : u ∈ F)
      (v : List (Fin k)) (hv : v ∈ F) (huv : u ≠ v) :
      closedDomainHubSeparation l d α * dyadicRadius r ≤
        dist (rationalEuclideanPoint (hub u))
          (rationalEuclideanPoint (hub v)) := by
    by_contra hlt
    have hnear :
        dist (rationalEuclideanPoint (hub u))
          (rationalEuclideanPoint (hub v)) <
            closedDomainHubSeparation l d α * dyadicRadius r :=
      lt_of_not_ge hlt
    have hrad := closedDomainStopping_hub_radius_lower
      S A d α m₀ hm₀ l r u (hcross u hu)
    have hinside :
        rationalEuclideanPoint (hub v) ∈ closedDomainCylinder S G u :=
      hOSC.hub_ball_subset_cylinder q l hball hub hhub u
        (Metric.mem_ball.mpr (by rw [dist_comm]; exact hnear.trans hrad))
    have hnotuv : ¬ u <+: v := by
      intro hpre
      exact huv (variableStoppingCrossing_eq_of_prefix
        S.ratios A m₀ (r + l) u v (hcross u hu) (hcross v hv) hpre)
    have hnotvu : ¬ v <+: u := by
      intro hpre
      exact huv (variableStoppingCrossing_eq_of_prefix
        S.ratios A m₀ (r + l) v u (hcross v hv) (hcross u hu) hpre).symm
    exact (Set.disjoint_left.mp
      (hOSC.cylinder_disjoint_of_incomparable u v hnotuv hnotvu))
      hinside (hanchor v)
  exact hpacking F (fun w => rationalEuclideanPoint (hub w)) r z
    (fun w hw => hlocal w hw)
    (fun u hu v hv huv => hsep u hu v hv huv)

private def ratioHomothetySystem (n : ℕ) {k : ℕ}
    (R : VariableRatioSystem k) : VariableRatioIFS n k where
  ratios := R
  step i x := R.ratio i • x
  step_dist := by
    intro i x y
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (R.ratio_pos i), ← dist_eq_norm]
  step_surjective := by
    intro i x
    refine ⟨(R.ratio i)⁻¹ • x, ?_⟩
    change R.ratio i • ((R.ratio i)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ (R.ratio_pos i).ne', one_smul]

private def closedDomainRationalDecode (n i : ℕ) : Fin n → ℚ :=
  (@Encodable.decode (Fin n → ℚ)
    (@Primcodable.toEncodable _ _) i).getD 0

private theorem closedDomainCanonicalHub_strict_near
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hdiam : Metric.diam G ≤ (2 : ℝ) ^ l)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w)
    (T : KarySequence k) (r : ℕ) :
    dist (rationalEuclideanPoint
      (hub (canonicalApproxPrefix S.ratios A m₀ hm₀ (r + l) T)))
      (S.ambientCodingMap T) < dyadicRadius r := by
  let w := canonicalApproxPrefix S.ratios A m₀ hm₀ (r + l) T
  have hcanon := canonicalApproxPrefix_isCanonical
    S.ratios A m₀ hm₀ (r + l) T
  have hwpre : w = kAryPrefix T w.length := hcanon.2
  have hclose :
      S.ambientCodingMap T ∈ closure (closedDomainCylinder S G w) := by
    simpa only [← hwpre] using
      hOSC.codingMap_mem_closure_cylinder T w.length
  have hanchor := hOSC.hub_mem_cylinder q l hball hub hhub w
  have hdist :
      dist (rationalEuclideanPoint (hub w)) (S.ambientCodingMap T) ≤
        variableWordRatio S.ratios w * Metric.diam G := by
    simpa only [dist_comm] using Metric.mem_closedBall.mp
      (hOSC.closure_cylinder_subset_closedBall w
        (rationalEuclideanPoint (hub w)) hanchor hclose)
  have hratio := variableStoppingCrossing_ratio_lt
    S.ratios A m₀ (r + l) w hcanon.1
  have hcancel : ((2 : ℝ)⁻¹ ^ l) * (2 : ℝ) ^ l = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    dist (rationalEuclideanPoint (hub w)) (S.ambientCodingMap T) ≤
        variableWordRatio S.ratios w * Metric.diam G := hdist
    _ ≤ variableWordRatio S.ratios w * (2 : ℝ) ^ l :=
      mul_le_mul_of_nonneg_left hdiam
        (variableWordRatio_pos S.ratios w).le
    _ < (2 : ℝ)⁻¹ ^ (r + l) * (2 : ℝ) ^ l :=
      mul_lt_mul_of_pos_right hratio (by positivity)
    _ = dyadicRadius r := by
      rw [pow_add]
      simp only [dyadicRadius]
      calc
        (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ l * (2 : ℝ) ^ l =
            (2 : ℝ)⁻¹ ^ r * ((2 : ℝ)⁻¹ ^ l * (2 : ℝ) ^ l) := by ring
        _ = (2 : ℝ)⁻¹ ^ r := by rw [hcancel]; ring

private theorem closedDomainPoint_complexity_le_word
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (O : Set ℕ)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hdiam : Metric.diam G ≤ (2 : ℝ) ^ l)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w)
    (hcomp : ComputableIn {charOracle O} hub) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : KarySequence k) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation n) O
        (S.ambientCodingMap T) (dyadicRadius r) : ℝ) ≤
      (kAryWordComplexity k O
        (canonicalApproxPrefix S.ratios A m₀ hm₀ (r + l) T) : ℝ) + C := by
  obtain ⟨c, hc⟩ := variableRatioHub_index_complexity_le_word
    (lt_of_lt_of_le (by decide : 0 < 2) S.ratios.card_ge_two) O hub hcomp
  refine ⟨(c : ℝ), Nat.cast_nonneg c, ?_⟩
  intro T r
  let w := canonicalApproxPrefix S.ratios A m₀ hm₀ (r + l) T
  let j := equalRatioRationalIndex (hub w)
  have hnear :
      dist ((euclideanPresentation n).ι j) (S.ambientCodingMap T) <
        dyadicRadius r := by
    change dist ((euclideanPresentation n).ι
      (equalRatioRationalIndex (hub w))) (S.ambientCodingMap T) < dyadicRadius r
    rw [equalRatioRationalIndex_center (hub w)]
    exact closedDomainCanonicalHub_strict_near
      hOSC A m₀ hm₀ q l hball hdiam hub hhub T r
  have hK :
      precisionComplexityNat (euclideanPresentation n) O
        (S.ambientCodingMap T) (dyadicRadius r) ≤ oracleNatComplexity O j := by
    unfold precisionComplexityNat
    have h :
        precisionComplexity (euclideanPresentation n) O
          (S.ambientCodingMap T) (dyadicRadius r) ≤
          (oracleNatComplexity O j : ENat) :=
      iInf₂_le j hnear
    have ht := ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
    simpa only [ENat.toNat_natCast] using ht
  have hKreal :
      (precisionComplexityNat (euclideanPresentation n) O
        (S.ambientCodingMap T) (dyadicRadius r) : ℝ) ≤
          (oracleNatComplexity O j : ℝ) := by exact_mod_cast hK
  have hWord : (oracleNatComplexity O j : ℝ) ≤
      (oracleComplexity O (wordBits (Fin k) w) : ℝ) + (c : ℝ) := by
    exact_mod_cast (hc w)
  simpa only [kAryWordComplexity] using hKreal.trans hWord

private theorem closedDomainNearby_length_uniform
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hdiam : Metric.diam G ≤ (2 : ℝ) ^ l)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w) :
    ∃ Γ : ℕ, 0 < Γ ∧ ∀ (r : ℕ) (z : Fin n → ℚ),
      (variableRatioNearbyStoppingList (ratioHomothetySystem n S.ratios)
        A m₀ hm₀.1 l r hub z).length < Γ := by
  classical
  obtain ⟨Γ, hΓ, hpack⟩ := hOSC.stoppingCylinder_packing
    A d α m₀ hm₀ q l hball hdiam hub hhub
  refine ⟨Γ, hΓ, ?_⟩
  intro r z
  let L := variableRatioNearbyStoppingList (ratioHomothetySystem n S.ratios)
    A m₀ hm₀.1 l r hub z
  have hnodup : L.Nodup := variableRatioNearbyStoppingList_nodup
    (ratioHomothetySystem n S.ratios) A m₀ hm₀.1 l r hub z
  have hlen : L.length = L.toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  change L.length < Γ
  rw [hlen]
  apply hpack r (rationalEuclideanPoint z) L.toFinset
  · intro w hw
    have hmem : w ∈ L := List.mem_toFinset.mp hw
    exact ((variableRatioNearbyStoppingList_mem
      (ratioHomothetySystem n S.ratios) A m₀ hm₀.1 l r hub z w).mp hmem).2.1
  · intro w hw
    have hmem : w ∈ L := List.mem_toFinset.mp hw
    refine ⟨rationalEuclideanPoint (hub w), ?_, ?_⟩
    · exact subset_closure (hOSC.hub_mem_cylinder q l hball hub hhub w)
    · simpa only [dist_comm] using variableRatioNearbyStoppingList_dist_le
        (ratioHomothetySystem n S.ratios) A m₀ hm₀.1 l r hub z w hmem

private theorem closedDomainCanonicalPrefix_mem_nearby
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hdiam : Metric.diam G ≤ (2 : ℝ) ^ l)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w)
    (T : KarySequence k) (r : ℕ) (z : Fin n → ℚ)
    (hz : dist (rationalEuclideanPoint z)
      (S.ambientCodingMap T) < dyadicRadius r) :
    canonicalApproxPrefix S.ratios A m₀ hm₀ (r + l) T ∈
      variableRatioNearbyStoppingList (ratioHomothetySystem n S.ratios)
        A m₀ hm₀ l r hub z := by
  let w := canonicalApproxPrefix S.ratios A m₀ hm₀ (r + l) T
  have hcanon := canonicalApproxPrefix_isCanonical
    S.ratios A m₀ hm₀ (r + l) T
  have hbound := variableRatioStoppingCrossing_length_le
    S.ratios A m₀ hm₀ (r + l) w hcanon.1
  have hhubNear := closedDomainCanonicalHub_strict_near
    hOSC A m₀ hm₀ q l hball hdiam hub hhub T r
  have hdist : dist (rationalEuclideanPoint z)
      (rationalEuclideanPoint (hub w)) ≤ 2 * dyadicRadius r := by
    have hsecond : dist (S.ambientCodingMap T)
        (rationalEuclideanPoint (hub w)) < dyadicRadius r := by
      simpa only [dist_comm] using hhubNear
    have htri := dist_triangle (rationalEuclideanPoint z)
      (S.ambientCodingMap T) (rationalEuclideanPoint (hub w))
    linarith only [htri, hsecond, hz]
  have hsq : dist (rationalEuclideanPoint z)
      (rationalEuclideanPoint (hub w)) ^ 2 ≤ (2 * dyadicRadius r) ^ 2 := by
    have hrad : 0 ≤ 2 * dyadicRadius r := by
      unfold dyadicRadius
      positivity
    have hd : 0 ≤ dist (rationalEuclideanPoint z)
      (rationalEuclideanPoint (hub w)) := dist_nonneg
    nlinarith only [hdist, hrad, hd]
  have hrat : equalRatioSquaredDistance z (hub w) ≤
      (2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 := by
    have hcast : (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) =
        (2 * dyadicRadius r) ^ 2 := by simp [dyadicRadius]
    have hreal : (equalRatioSquaredDistance z (hub w) : ℝ) ≤
        (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) := by
      rw [equalRatioSquaredDistance_eq]
      simpa only [hcast] using hsq
    exact_mod_cast hreal
  exact (variableRatioNearbyStoppingList_mem
    (ratioHomothetySystem n S.ratios) A m₀ hm₀ l r hub z w).mpr
      ⟨hbound, hcanon.1, hrat⟩

private theorem closedDomainWord_complexity_le_point
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (O : Set ℕ)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hdiam : Metric.diam G ≤ (2 : ℝ) ^ l)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w)
    (hcomp : ComputableIn {charOracle O} hub) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : KarySequence k) (r : ℕ),
      (kAryWordComplexity k O
        (canonicalApproxPrefix S.ratios A m₀ hm₀.1 (r + l) T) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) O
        (S.ambientCodingMap T) (dyadicRadius r) : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 1) + C := by
  obtain ⟨Γ, hΓ, hlen⟩ := closedDomainNearby_length_uniform
    hOSC A d α m₀ hm₀ q l hball hdiam hub hhub
  obtain ⟨F, hF, hFspec⟩ :=
    variableRatioRankDecoderIn_of_computable_hub_relative
      O (ratioHomothetySystem n S.ratios) A hA m₀ hm₀.1 l hub hcomp
  obtain ⟨cTuple, hTuple⟩ := oracle_tuple_bounds_composition O 3 F hF
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound O
  let cRank : ℕ := (Finset.range Γ).sup (oracleNatComplexity O)
  have hRankCost (e : ℕ) (he : e < Γ) :
      oracleNatComplexity O e ≤ cRank :=
    Finset.le_sup (Finset.mem_range.mpr he)
  refine ⟨|cLog| + (cTuple : ℝ) + (cRank : ℝ), by positivity, ?_⟩
  intro T r
  let w := canonicalApproxPrefix S.ratios A m₀ hm₀.1 (r + l) T
  obtain ⟨i, hi, hPrec⟩ := staticPointDimensions_attained
    (euclideanPresentation n) O (S.ambientCodingMap T)
    (dyadicRadius r) (dyadicRadius_pos r)
  have hz : dist (rationalEuclideanPoint (closedDomainRationalDecode n i))
      (S.ambientCodingMap T) < dyadicRadius r := by
    simpa only [closedDomainRationalDecode,
      euclideanPresentation_center_rationalVector] using hi
  have hmem := closedDomainCanonicalPrefix_mem_nearby
    hOSC A m₀ hm₀.1 q l hball hdiam hub hhub T r
    (closedDomainRationalDecode n i) hz
  obtain ⟨e, heLen, hDec⟩ := variableRatioNearbyStoppingDecoder_complete
    (ratioHomothetySystem n S.ratios) A m₀ hm₀.1 l r hub
    (closedDomainRationalDecode n i) w hmem
  have he : e < Γ := heLen.trans (hlen r (closedDomainRationalDecode n i))
  have hDecMem : wordBits (Fin k) w ∈
      F [natBits i, natBits r, natBits e] := by
    apply hFspec i r e w
    exact hDec
  have hCost := hTuple [natBits i, natBits r, natBits e]
    (wordBits (Fin k) w) (by simp) hDecMem
  have hCostNat : kAryWordComplexity k O w ≤
      oracleNatComplexity O i + oracleNatComplexity O r +
        oracleNatComplexity O e + cTuple := by
    simpa only [kAryWordComplexity, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, oracleNatComplexity,
      Nat.add_assoc] using hCost
  have hPrecNat :
      precisionComplexityNat (euclideanPresentation n) O
        (S.ambientCodingMap T) (dyadicRadius r) = oracleNatComplexity O i := by
    unfold precisionComplexityNat
    rw [hPrec]
    exact ENat.toNat_natCast _
  have hCostReal : (kAryWordComplexity k O w : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) O
        (S.ambientCodingMap T) (dyadicRadius r) : ℝ) +
        (oracleNatComplexity O r : ℝ) +
        (oracleNatComplexity O e : ℝ) + (cTuple : ℝ) := by
    rw [hPrecNat]
    exact_mod_cast hCostNat
  have hRankReal : (oracleNatComplexity O e : ℝ) ≤ (cRank : ℝ) := by
    exact_mod_cast (hRankCost e he)
  have hLogReal := hLog r
  change (kAryWordComplexity k O w : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation n) O
      (S.ambientCodingMap T) (dyadicRadius r) : ℝ) +
      2 * Real.logb 2 ((r : ℝ) + 1) +
        (|cLog| + (cTuple : ℝ) + (cRank : ℝ))
  linarith only [hCostReal, hRankReal, hLogReal, le_abs_self cLog]

/-- An oracle-computable interior hub and ratio approximation give both
finite complexity comparisons, with constants before all codes and scales.
Lutz--Mayordomo, Theorem 6.6, equations (6.14) and (6.17). -/
theorem closedDomainCoding_information_comparisons_relative
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (O : Set ℕ)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputableIn O S.ratios A)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    (q : S.domain) (l : ℕ)
    (hball : Metric.ball (q : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G)
    (hdiam : Metric.diam G ≤ (2 : ℝ) ^ l)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w q : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w)
    (hcomp : ComputableIn {charOracle O} hub) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (T : KarySequence k) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation n) O
          (S.ambientCodingMap T) (dyadicRadius r) : ℝ) ≤
        (kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 (r + l) T) : ℝ) + C₁ ∧
        (kAryWordComplexity k O
          (canonicalApproxPrefix S.ratios A m₀ hm₀.1 (r + l) T) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) O
          (S.ambientCodingMap T) (dyadicRadius r) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + C₂ := by
  obtain ⟨C₁, hC₁, hupper⟩ := closedDomainPoint_complexity_le_word
    hOSC O A m₀ hm₀.1 q l hball hdiam hub hhub hcomp
  obtain ⟨C₂, hC₂, hlower⟩ := closedDomainWord_complexity_le_point
    hOSC O A hA d α m₀ hm₀ q l hball hdiam hub hhub hcomp
  exact ⟨C₁, hC₁, C₂, hC₂, fun T r => ⟨hupper T r, hlower T r⟩⟩
private def wholeSpacePresentation (n : ℕ) :
    Presentation (Set.univ : Set (VariableRatioSpace n)) where
  ι j := ⟨(euclideanPresentation n).ι j, Set.mem_univ _⟩
  dense := by
    apply Metric.denseRange_iff.mpr
    intro x ε hε
    obtain ⟨j, hj⟩ :=
      Metric.denseRange_iff.mp (euclideanPresentation n).dense
        (x : VariableRatioSpace n) ε hε
    exact ⟨j, by simpa only [Subtype.dist_eq] using hj⟩
  complete := isClosed_univ.completeSpace_coe


private theorem wholeSpacePresentation_dist
    (n : ℕ) (x : (Set.univ : Set (VariableRatioSpace n))) (i : ℕ) :
    dist (x : (Set.univ : Set (VariableRatioSpace n)))
        ((wholeSpacePresentation n).ι i) =
      dist (x : VariableRatioSpace n) ((euclideanPresentation n).ι i) := by
  exact Subtype.dist_eq _ _

private theorem wholeSpaceBall_mem_iff
    (n : ℕ) (x : (Set.univ : Set (VariableRatioSpace n)))
    (b : ℕ × ℚ) :
    x ∈ basicBall (wholeSpacePresentation n) b ↔
      (x : VariableRatioSpace n) ∈
        basicBall (euclideanPresentation n) b := by
  have hdist := wholeSpacePresentation_dist n x b.1
  constructor
  · intro hx
    have h : dist x ((wholeSpacePresentation n).ι b.1) < (b.2 : ℝ) :=
      Metric.mem_ball.mp hx
    apply Metric.mem_ball.mpr
    rw [hdist] at h
    exact h
  · intro hx
    have h : dist (x : VariableRatioSpace n)
        ((euclideanPresentation n).ι b.1) < (b.2 : ℝ) :=
      Metric.mem_ball.mp hx
    apply Metric.mem_ball.mpr
    rw [hdist]
    exact h

private def diagonalBallRelation
    (z : (ℕ × ℚ) × (ℕ × ℚ)) : Prop :=
  z.1 = z.2 ∧ 0 < z.1.2

private theorem diagonalBallRelation_re (O : Set ℕ) :
    IsREIn O diagonalBallRelation := by
  have heq := Primrec.eq.comp
    (Primrec.fst : Primrec
      (fun z : (ℕ × ℚ) × (ℕ × ℚ) => z.1))
    (Primrec.snd : Primrec
      (fun z : (ℕ × ℚ) × (ℕ × ℚ) => z.2))
  have hpos := PrimrecRel.comp ComputableReals.primrec_ratLt
    (Primrec.const (0 : ℚ) : Primrec
      (fun _ : (ℕ × ℚ) × (ℕ × ℚ) => (0 : ℚ)))
    (Primrec.snd.comp (Primrec.fst : Primrec
      (fun z : (ℕ × ℚ) × (ℕ × ℚ) => z.1)))
  have h := (heq.and hpos).decide.to_comp
  change IsREIn O
    (fun z : (ℕ × ℚ) × (ℕ × ℚ) =>
      z.1 = z.2 ∧ 0 < z.1.2)
  exact isREIn_of_computable_decide h

private theorem wholeSpace_inclusion_represented (n : ℕ) (O : Set ℕ) :
    IsRepresentedMapIn (wholeSpacePresentation n) (euclideanPresentation n)
      O (fun x : (Set.univ : Set (VariableRatioSpace n)) =>
        (x : VariableRatioSpace n)) := by
  refine ⟨diagonalBallRelation, diagonalBallRelation_re O, ?_, ?_⟩
  · intro b c hbc
    rcases hbc with ⟨hbc, hb⟩
    change b = c at hbc
    subst c
    refine ⟨hb, hb, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact (wholeSpaceBall_mem_iff n x b).mp hx
  · intro x c hx
    have hc : (0 : ℝ) < (c.2 : ℝ) :=
      lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx)
    have hcRat : (0 : ℚ) < c.2 := by exact_mod_cast hc
    refine ⟨c, ⟨rfl, hcRat⟩, ?_⟩
    exact (wholeSpaceBall_mem_iff n x c).mpr hx

/-- A represented global similarity family has the induced represented
closed-domain family on the whole Euclidean space, with the same ideal
indices and the same representing oracle.
Lutz--Mayordomo, Section 5 and Theorem 6.6. -/
noncomputable def VariableRatioIFS.closedDomainRepresentation
    {n k : ℕ} (S : VariableRatioIFS n k) (hn : 0 < n)
    (O : Set ℕ) (hS : VariableRatioRepresentedIFSIn O S) :
    ClosedDomainRepresentedIFSIn O (S.toClosedDomainIFS hn) where
  presentation := wholeSpacePresentation n
  presentation_computable := by
    have htable :
        (fun ij : ℕ × ℕ =>
          dist ((wholeSpacePresentation n).ι ij.1)
            ((wholeSpacePresentation n).ι ij.2)) =
        (fun ij : ℕ × ℕ =>
          dist ((euclideanPresentation n).ι ij.1)
            ((euclideanPresentation n).ι ij.2)) := by
      funext ij
      exact wholeSpacePresentation_dist n
        ((wholeSpacePresentation n).ι ij.1) ij.2
    change IsComputableRealFamilyIn O
      (fun ij : ℕ × ℕ =>
        dist ((wholeSpacePresentation n).ι ij.1)
          ((wholeSpacePresentation n).ι ij.2))
    rw [htable]
    exact hS.1
  inclusion_represented := wholeSpace_inclusion_represented n O
  generator_represented := by
    intro i
    obtain ⟨R, hR, hsound, hcomplete⟩ := hS.2 i
    refine ⟨R, hR, ?_, ?_⟩
    · intro b c hbc
      obtain ⟨hb, hc, himage⟩ := hsound b c hbc
      refine ⟨hb, hc, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      have hxAmbient : (x : VariableRatioSpace n) ∈
          basicBall (euclideanPresentation n) b :=
        (wholeSpaceBall_mem_iff n x b).mp hx
      have hy : S.step i x.1 ∈
          basicBall (euclideanPresentation n) c :=
        himage ⟨x.1, hxAmbient, rfl⟩
      apply (wholeSpaceBall_mem_iff n
        ((S.toClosedDomainIFS hn).step i x) c).mpr
      change S.step i x.1 ∈ basicBall (euclideanPresentation n) c
      exact hy
    · intro x c hx
      have hxAmbient : S.step i x.1 ∈
          basicBall (euclideanPresentation n) c := by
        have h := (wholeSpaceBall_mem_iff n
          ((S.toClosedDomainIFS hn).step i x) c).mp hx
        change S.step i x.1 ∈ basicBall (euclideanPresentation n) c at h
        exact h
      obtain ⟨b, hbc, hb⟩ := hcomplete x.1 c hxAmbient
      refine ⟨b, hbc, ?_⟩
      exact (wholeSpaceBall_mem_iff n x b).mpr hb

/-- Both point-dimension identities for a represented closed-domain
similarity system in its representing oracle. Interior hubs, stopping
tables, similarity probabilities, and complexity constants are derived
from the representation and the open set condition.
Lutz--Mayordomo, Theorem 6.6, equations (6.10) and (6.11). -/
theorem closedDomainCoding_pointDimensions_eq_representedIFS_relative
    {n k : ℕ} (O : Set ℕ) (S : ClosedDomainIFS n k)
    (hS : ClosedDomainRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)} (hOSC : ClosedDomainOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
      (S.ambientCodingMap T)).1 =
        ENNReal.ofReal d * billingsleyDimension
          (similarityBillingsleyProbability S.ratios d hd) O T ∧
    (staticPointDimensions (euclideanPresentation n) O
      (S.ambientCodingMap T)).2 =
        ENNReal.ofReal d * billingsleyStrongDimension
          (similarityBillingsleyProbability S.ratios d hd) O T := by
  obtain ⟨a, b, hab⟩ :=
    hOSC.exists_separated_presentation_points hS.presentation
  have hRatios := hS.ratios_computableIn_of_separated a b hab
  obtain ⟨A, hA⟩ :=
    exists_variableRatioApproximation_of_computable_ratios O S.ratios hRatios
  have hdComp := similarityDimension_computableIn O S.ratios hRatios d hd
  have hπc := similarityProbability_computableIn
    O S.ratios d hRatios hdComp hd.1
  obtain ⟨j, l, hball, hdiam⟩ :=
    hOSC.exists_presentation_inner_scale hS.presentation
  obtain ⟨hub, hcomp, hAcc⟩ := hS.exists_computable_hub A j l
  have hhub : ∀ w, dist (rationalEuclideanPoint (hub w))
      (S.wordMap w (hS.presentation.ι j) : VariableRatioSpace n) <
        (((2 : ℝ)⁻¹ ^ l) / 2) * variableWordRatio S.ratios w := by
    simpa only [dyadicRadius] using hAcc
  let α : ℝ := d * Real.logb 2 (S.ratios.minRatio⁻¹) + 1
  have hα : d * Real.logb 2 (S.ratios.minRatio⁻¹) < α := by
    dsimp only [α]
    linarith
  obtain ⟨m₀, hm₀⟩ :=
    exists_stoppingSafetyMargin S.ratios d α hd hα
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
    closedDomainCoding_information_comparisons_relative
      hOSC O A hA d α m₀ hm₀ (hS.presentation.ι j) l
      hball hdiam hub hhub hcomp
  apply closedDomainCoding_pointDimensions_eq_of_stopping_comparisons
    S O A d α hd m₀ hm₀ l (C₁ + C₂) T hπc
  · intro r
    have hu := (hbounds T r).1
    have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num)
        (le_add_of_nonneg_left (Nat.cast_nonneg r))
    linarith only [hu, hC₂, hlog]
  · intro r
    have hl := (hbounds T r).2
    linarith only [hl, hC₁]

/-- The lower point dimension of a closed-domain coding point equals
the similarity dimension times its relative Billingsley dimension.
Lutz--Mayordomo, Theorem 6.6, equation (6.10). -/
theorem closedDomainCoding_pointDimension_eq_representedIFS_relative
    {n k : ℕ} (O : Set ℕ) (S : ClosedDomainIFS n k)
    (hS : ClosedDomainRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)} (hOSC : ClosedDomainOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
      (S.ambientCodingMap T)).1 =
        ENNReal.ofReal d * billingsleyDimension
          (similarityBillingsleyProbability S.ratios d hd) O T :=
  (closedDomainCoding_pointDimensions_eq_representedIFS_relative
    O S hS hOSC d hd T).1

/-- The strong point dimension of a closed-domain coding point equals
the similarity dimension times its relative strong Billingsley dimension.
Lutz--Mayordomo, Theorem 6.6, equation (6.11). -/
theorem closedDomainCoding_strongPointDimension_eq_representedIFS_relative
    {n k : ℕ} (O : Set ℕ) (S : ClosedDomainIFS n k)
    (hS : ClosedDomainRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)} (hOSC : ClosedDomainOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
      (S.ambientCodingMap T)).2 =
        ENNReal.ofReal d * billingsleyStrongDimension
          (similarityBillingsleyProbability S.ratios d hd) O T :=
  (closedDomainCoding_pointDimensions_eq_representedIFS_relative
    O S hS hOSC d hd T).2

/-- The global lower point-dimension identity follows from the
closed-domain identity on the whole Euclidean space.
Lutz--Mayordomo, Theorem 6.6, equation (6.10). -/
theorem variableRatioCoding_pointDimension_eq_closedDomain
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)} (hOSC : VariableRatioOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
      (variableCodingMap S T)).1 =
        ENNReal.ofReal d * billingsleyDimension
          (similarityBillingsleyProbability S.ratios d hd) O T := by
  have h := closedDomainCoding_pointDimension_eq_representedIFS_relative
    O (S.toClosedDomainIFS hn) (S.closedDomainRepresentation hn O hS)
    ((S.closedDomainOSC_iff hn G).mpr hOSC) d hd T
  have hratio : (S.toClosedDomainIFS hn).ratios = S.ratios := rfl
  simpa only [hratio, ClosedDomainIFS.ambientCodingMap,
    ← S.variableCodingMap_eq_closedDomainCodingMap hn T] using h

/-- The global strong point-dimension identity follows from the
closed-domain identity on the whole Euclidean space.
Lutz--Mayordomo, Theorem 6.6, equation (6.11). -/
theorem variableRatioCoding_strongPointDimension_eq_closedDomain
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn O S)
    {G : Set (VariableRatioSpace n)} (hOSC : VariableRatioOSC S G)
    (d : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
      (variableCodingMap S T)).2 =
        ENNReal.ofReal d * billingsleyStrongDimension
          (similarityBillingsleyProbability S.ratios d hd) O T := by
  have h := closedDomainCoding_strongPointDimension_eq_representedIFS_relative
    O (S.toClosedDomainIFS hn) (S.closedDomainRepresentation hn O hS)
    ((S.closedDomainOSC_iff hn G).mpr hOSC) d hd T
  have hratio : (S.toClosedDomainIFS hn).ratios = S.ratios := rfl
  simpa only [hratio, ClosedDomainIFS.ambientCodingMap,
    ← S.variableCodingMap_eq_closedDomainCodingMap hn T] using h

end

end Kolmogorov.PointToSet
