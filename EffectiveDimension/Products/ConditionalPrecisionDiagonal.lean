/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Intersections.MixedChain
import EffectiveDimension.Line.LocalizedEnumerationInformation
import Mathlib.NumberTheory.Real.Irrational

/-!
# N. Lutz, arXiv:1612.01659v6, Lemma 6

A rational condition approximating the output point can be returned verbatim.
At an irrational point, the unconditional cost diverges even with its exact
point oracle, since any bounded complexity sublevel contains finitely many
ideal points. The finite estimate therefore needs precision-dependent error.
-/

namespace Kolmogorov.PointToSet
open Filter
open scoped Topology

/-- Outside the numbered ideal points the precision cost goes to infinity
relative to every fixed oracle. -/
theorem precisionComplexityNat_tendsto_of_not_in_range {X : Type*} [MetricSpace X]
    (P : Presentation X) (A : Set ℕ) {x : X} (hx : x ∉ Set.range P.ι) :
    Tendsto (fun r => precisionComplexityNat P A x (dyadicRadius r)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let S := {i : ℕ | oracleNatComplexity A i ≤ b}
  have hfin : (P.ι '' S).Finite := (oracle_kraft_finite_sublevels A b).image _
  have hx' : x ∈ (P.ι '' S)ᶜ := fun ⟨i, _, hi⟩ => hx ⟨i, hi⟩
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hfin.isClosed.isOpen_compl x hx'
  have ht : Tendsto dyadicRadius atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with r hr
  obtain ⟨i, hi, he⟩ := staticPointDimensions_attained P A x _ (dyadicRadius_pos r)
  have he' : precisionComplexityNat P A x (dyadicRadius r) = oracleNatComplexity A i := by
    rw [precisionComplexityNat, he, ENat.toNat_natCast]
  rw [he']
  by_contra! h
  exact hball (Metric.mem_ball.mpr (hi.trans hr)) ⟨i, h.le, rfl⟩

/-- At equal input and output precision a single identity program works for
all rational conditions on the diagonal. -/
theorem conditionalPrecisionComplexityNat_diagonal_bounded (d : ℕ) (hd : 0 < d) (A : Set ℕ) :
    ∃ B : ℕ, ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      conditionalPrecisionComplexityNat d d hd hd A x x r r ≤ B := by
  obtain ⟨C, _, hC⟩ := oraclePrefixComplexityNat_self_bound A
  refine ⟨⌈C⌉₊, fun x r => ?_⟩
  apply conditionalPrecisionComplexityNat_le_of_approximants
  intro j hj
  refine ⟨j, hj, ?_⟩
  unfold oracleConditionalIndexComplexity
  exact Nat.cast_le.mp ((hC _).trans (Nat.le_ceil C))

/-- The single fixed real √2 defeats every additive constant, even after
joining its point oracle to an arbitrary base oracle. -/
theorem nLutz_lemma6_finite_counterexample (A : Set ℕ) :
    ∃ x : EuclideanSpace ℝ (Fin 1), x 0 = Real.sqrt 2 ∧ ∀ c : ℕ,
      ∀ᶠ r in atTop, conditionalPrecisionComplexityNat 1 1 one_pos one_pos A x x r r + c <
        precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (euclideanPointOracle 1 x))
          x (dyadicRadius r) := by
  let x := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => Real.sqrt 2)
  have hx : x ∉ Set.range (euclideanPresentation 1).ι := by
    rintro ⟨i, hi⟩
    apply irrational_sqrt_two
    exact ⟨_, congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) hi⟩
  obtain ⟨B, hB⟩ := conditionalPrecisionComplexityNat_diagonal_bounded 1 one_pos A
  refine ⟨x, rfl, fun c => ?_⟩
  have ht := precisionComplexityNat_tendsto_of_not_in_range (euclideanPresentation 1)
    (oracleJoin A (euclideanPointOracle 1 x)) hx
  filter_upwards [tendsto_atTop.mp ht (B+c+1)] with r hr
  have := hB x r
  omega

/-- Both dimension consequences of Lemma 6 for any fixed base oracle. -/
theorem nLutz_lemma6_dimensions (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    (staticPointDimensions (euclideanPresentation m) (oracleJoin A (euclideanPointOracle n y)) x).1 ≤
      euclideanConditionalLowerDimension n m hn hm A x y ∧
    (staticPointDimensions (euclideanPresentation m) (oracleJoin A (euclideanPointOracle n y)) x).2 ≤
      euclideanConditionalUpperDimension n m hn hm A x y :=
  ⟨euclideanPointOracle_le_conditionalDimension n m hn hm A y x,
   euclideanPointOracle_le_conditionalUpperDimension n m hn hm A y x⟩

end Kolmogorov.PointToSet
