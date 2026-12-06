/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullLemma17Finite
import EffectiveDimension.Projections.FiedlerStullLemma14
import EffectiveDimension.Projections.OracleConditionalRankLength
import EffectiveDimension.Products.ComplementaryKraftCounting
import EffectiveDimension.Optimal.EpochMaskCount
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Diagonal direction conditioning in Fiedler–Stull, Lemma 17 -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal Topology

noncomputable section

private theorem decode_nat (i : ℕ) : decodeBits (natBits i) = i := decodeBits_natBits i

/-- The literal statement of Fiedler–Stull, Lemma 17: the large-scale threshold
is chosen after the direction and point, and the direction condition is diagonal. -/
def FiedlerStullLemma17Printed : Prop :=
  ∀ (A : Set ℕ) (x e : PlanePoint), ‖e‖ = 1 →
    ∀ σ : ℚ, 0 < σ → σ ≤ 1 →
      ∃ B : ℕ, ∀ a b c : ℕ, a < b → B ≤ b →
        (∀ s : ℕ, s ≤ b-a →
          (σ : ℝ) * (s : ℝ) - c * Real.logb 2 (b : ℝ) ≤
            finiteFibreConditionCost A e x s s) →
        (∀ s : ℕ, a ≤ s → s ≤ b →
          finiteFibreConditionCost A x x b s ≤
            (σ : ℝ) * ((b-s : ℕ) : ℝ) + c * Real.logb 2 (b : ℝ)) →
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
          4 * (c : ℝ) / (σ : ℝ) * Real.logb 2 (b : ℝ) +
            3 * (Real.logb 2 (b : ℝ))^2

/-- A rational anchor common to all coarse condition scales bounds the
diagonal information loss in Fiedler–Stull, Lemma 17. -/
theorem fiedlerStull_lemma17_anchor_direction (A : Set ℕ) :
    ∃ C : ℕ, ∀ (e x : PlanePoint) (q : Fin 2 → ℚ) (s : ℕ),
      dist (rationalEuclideanPoint q) x < dyadicRadius s →
      finiteFibrePointCost A e s ≤ finiteFibreConditionCost A e x s s +
        oracleComplexity A (rationalEuclideanVectorCode 2 q) + C := by
  obtain ⟨c, hc⟩ := oracle_conditional_remove_short_info A
  obtain ⟨d, hd⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨c+d, ?_⟩
  intro e x q s hq
  let j := decodeBits (rationalEuclideanVectorCode 2 q)
  have hj : dist ((euclideanPresentation 2).ι j) x < dyadicRadius s := by
    simpa only [j, euclideanPresentation_rationalVectorCode_center] using hq
  let K := conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num) A e x s s
  have hOut : ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) e < dyadicRadius s ∧
      oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 i)
        (euclideanCanonicalIndex 2 j) ≤ K := by
    by_contra hn
    have hge := conditionalPrecisionComplexityNat_ge_of_condition 2 2
      (by norm_num) (by norm_num) A e x s s (K+1) j hj
      (fun i hi => by
        have hnot : ¬ oracleConditionalIndexComplexity A (euclideanCanonicalIndex 2 i)
          (euclideanCanonicalIndex 2 j) ≤ K := fun h => hn ⟨i,hi,h⟩
        omega)
    change K+1 ≤ K at hge
    omega
  obtain ⟨i, hi, hci⟩ := hOut
  let w := natBits (euclideanCanonicalIndex 2 i)
  let v := rationalEuclideanVectorCode 2 q
  have hjcode : natBits (euclideanCanonicalIndex 2 j) = v := by
    rw [show j = decodeBits v by rfl, euclideanCanonicalIndex_rationalVectorCode]
    unfold v rationalEuclideanVectorCode
    rw [decode_nat]
  have hci' : oraclePrefixComplexityNat A w v ≤ K := by
    simpa only [w, oracleConditionalIndexComplexity, hjcode] using hci
  have h1 : oracleComplexity A w ≤ oraclePrefixComplexityNat A w v +
      oracleComplexity A v + (c+d) := by
    have h := hc w [] v
    have h' := hd w (pairCode [] v)
    rw [decodeSecond_pairCode] at h'
    change oracleComplexity A w ≤ _ at h
    omega
  have h2 : precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius s) ≤
      oracleComplexity A w := by
    let p := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
    have hp : rationalEuclideanPoint p = (euclideanPresentation 2).ι i := by
      exact (euclideanPresentation_center_rationalVector 2 i).symm
    have hcode : rationalEuclideanVectorCode 2 p = w := by
      rfl
    rw [← hcode]
    exact euclideanPrecisionComplexity_le_rationalVectorCode A 2 e s p (hp.symm ▸ hi)
  change (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius s) : ℝ)
      ≤ (K : ℝ) + (oracleComplexity A v : ℝ) + (↑(c+d) : ℝ)
  exact_mod_cast (show precisionComplexityNat (euclideanPresentation 2) A e
    (dyadicRadius s) ≤ K + oracleComplexity A v + (c+d) by omega)

/-- With a common projection, direction and coarse-point condition, sufficiently many
separated candidates force one entire small ball to have high fibre information
(Fiedler–Stull, Lemma 17). -/
theorem fiedlerStull_lemma17_common_condition
    (A : Set ℕ) (e : PlanePoint) (a b h : ℕ)
    (Z : Fin (2^(h+1)) → PlanePoint) (δ : ℝ) (_hδ : 0 < δ)
    (p : Fin 1 → ℚ) (v q : Fin 2 → ℚ)
    (hsep : ∀ i j, i ≠ j → 2 * (dyadicRadius b + δ) < dist (Z i) (Z j))
    (hv : dist (rationalEuclideanPoint v) e < dyadicRadius b)
    (hlegal : ∀ i x, dist x (Z i) < δ →
      dist (rationalEuclideanPoint p) (euclideanOne (projectionScalar e x)) < dyadicRadius b ∧
      dist (rationalEuclideanPoint q) x < dyadicRadius a) :
    ∃ i, ∀ x, dist x (Z i) < δ → h < finiteFibreSeparateComplexityNat A x e b a := by
  classical
  by_contra hn
  push Not at hn
  choose x hx hcost using hn
  have ho (i : Fin (2^(h+1))) := finiteFibreSeparateComplexity_attained A (x i) e b a
    p (hlegal i (x i) (hx i)).1 v hv q (hlegal i (x i) (hx i)).2
  choose k hk hK using ho
  let w := pairCode (pairCode (rationalEuclideanVectorCode 1 p)
    (rationalEuclideanVectorCode 2 v)) (rationalEuclideanVectorCode 2 q)
  let f := fun i => natBits (euclideanCanonicalIndex 2 (k i))
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hij
    have heqi : euclideanCanonicalIndex 2 (k i) = euclideanCanonicalIndex 2 (k j) := by
      simpa only [f, decode_nat] using congrArg decodeBits heq
    have heqz : (euclideanPresentation 2).ι (k i) =
        (euclideanPresentation 2).ι (k j) := by
      rw [← euclideanCanonicalIndex_center 2 (k i), ← euclideanCanonicalIndex_center 2 (k j), heqi]
    have hi := dist_triangle (Z i) (x i) ((euclideanPresentation 2).ι (k i))
    have hj := dist_triangle (Z j) (x j) ((euclideanPresentation 2).ι (k j))
    rw [dist_comm (Z i) (x i), dist_comm (x i) ((euclideanPresentation 2).ι (k i)), heqz] at hi
    rw [dist_comm (Z j) (x j), dist_comm (x j) ((euclideanPresentation 2).ι (k j))] at hj
    have hki := hk i
    rw [heqz] at hki
    have ht := dist_triangle (Z i) ((euclideanPresentation 2).ι (k j)) (Z j)
    rw [dist_comm ((euclideanPresentation 2).ι (k j)) (Z j)] at ht
    linarith only [hi, hj, ht, hki, hk j, hx i, hx j, hsep i j hij]
  let F := Finset.univ.image f
  have hcard : F.card = 2^(h+1) := by
    simp [F, Finset.card_image_of_injective _ hinj]
  have hbound := oracleConditionalSublevel_card_le A w F h (by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact (hK i).trans (hcost i))
  rw [hcard, pow_succ] at hbound
  have : 0 < (2 : ℕ)^h := by positivity
  omega

/-- A dense open family of local diagonal violations suffices to refute the fixed-point,
fixed-direction quantifier order in Fiedler–Stull, Lemma 17. -/
theorem fiedlerStull_lemma17_false_of_dense
    (A : Set ℕ) (e : PlanePoint) (he : ‖e‖ = 1)
    (c : ℕ) (U : ℕ → Set PlanePoint)
    (ho : ∀ n, IsOpen (U n)) (hd : ∀ n, Dense (U n))
    (h : ∀ n x, x ∈ U n → ∃ a b : ℕ, a < b ∧ n ≤ b ∧
      (∀ s : ℕ, s ≤ b-a → (s : ℝ) - c * Real.logb 2 (b : ℝ) ≤
        finiteFibreConditionCost A e x s s) ∧
      (∀ s : ℕ, a ≤ s → s ≤ b → finiteFibreConditionCost A x x b s ≤
        ((b-s : ℕ) : ℝ) + c * Real.logb 2 (b : ℝ)) ∧
      4 * (c : ℝ) * Real.logb 2 (b : ℝ) + 3 * (Real.logb 2 (b : ℝ))^2 <
        (finiteFibreSeparateComplexityNat A x e b a : ℝ)) :
    ¬ FiedlerStullLemma17Printed := by
  intro H
  let S : Set (Set PlanePoint) := Set.range U
  have hS : Dense (Set.sInter S) :=
    dense_sInter_of_isOpen (by rintro _ ⟨n,rfl⟩; exact ho n)
      (Set.countable_range U) (by rintro _ ⟨n,rfl⟩; exact hd n)
  obtain ⟨x,hx⟩ := (show (Set.sInter S).Nonempty from by
    simpa using (dense_iff_inter_open.mp hS) Set.univ isOpen_univ
      ⟨(0 : PlanePoint), Set.mem_univ _⟩)
  obtain ⟨B,hB⟩ := H A x e he 1 (by norm_num) (by norm_num)
  obtain ⟨a,b,hab,hBb,hdir,hteal,hbad⟩ := h B x (Set.mem_sInter.mp hx _ ⟨B,rfl⟩)
  have h' := hB a b c hab hBb (by simpa using hdir) (by simpa using hteal)
  norm_num at h'
  linarith

end

end Kolmogorov.PointToSet
