/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CutlerAtomicProbability
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# A probability measure from weighted finite nets

Each level contributes its weight uniformly across its finite set of
centers. The resulting measure has a quantitative mass lower bound in
every ball met by a center of that level.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory Metric
open scoped ENNReal NNReal

/-- Countably many finite nonempty collections of centers in a set yield a
closure-supported probability and each level gives a separate ball mass bound. -/
theorem exists_cutlerProbability_of_finite_nets {X I : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) (n : I → ℕ)
    (hn : ∀ i, 0 < n i) (x : (i : I) → Fin (n i) → X)
    (hx : ∀ i j, x i j ∈ E) (v : I → ℝ≥0∞)
    (h₀ : (∑' i, v i) ≠ 0) (h₁ : (∑' i, v i) ≤ 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ (closure E) = 1 ∧
      ∀ i j y r, y ∈ ball (x i j) r →
        v i / (n i : ℝ≥0∞) ≤ μ (ball y r) := by
  classical
  let z (p : Σ i, Fin (n i)) : X := x p.1 p.2
  let w (p : Σ i, Fin (n i)) : ℝ≥0∞ := v p.1 / (n p.1 : ℝ≥0∞)
  have hW : (∑' p, w p) = ∑' i, v i := by
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro i
    have hn₀ : (n i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hn i).ne'
    have hnT : (n i : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp only [w, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hn₀ hnT, mul_one]
  have hw₀ : (∑' p, w p) ≠ 0 := hW.trans_ne h₀
  have hw₁ : (∑' p, w p) ≤ 1 := hW.trans_le h₁
  have hwT : (∑' p, w p) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hw₁
  refine ⟨weightedDiracProbability z w, weightedDiracProbability_isProbability z w hw₀ hwT,
    weightedDiracProbability_apply_eq_one_of_mem z w hw₀ hwT isClosed_closure.measurableSet
      (fun p => subset_closure (hx p.1 p.2)), ?_⟩
  intro i j y r hball
  have hInv : 1 ≤ (∑' p, w p)⁻¹ := by simpa using ENNReal.inv_le_inv.mpr hw₁
  calc
    v i / (n i : ℝ≥0∞) = 1 * w ⟨i,j⟩ := by simp [w]
    _ ≤ (∑' p, w p)⁻¹ * w ⟨i,j⟩ := mul_le_mul' hInv le_rfl
    _ ≤ weightedDiracProbability z w (ball y r) :=
      weightedDiracProbability_ball_le z w ⟨i,j⟩ hball

/-- A finite external covering number supplies an internal list of centers
whose open balls of any radius greater than twice the original radius cover
the set. The size bound is the original external one. -/
theorem exists_cutlerFiniteNet_of_externalCoveringNumber {X : Type*} [MetricSpace X]
    {E : Set X} (hE : E.Nonempty) (ε : ℝ≥0)
    (hfin : externalCoveringNumber ε E ≠ ⊤) {r : ℝ} (hr : (2 * (ε : ℝ)) < r) :
    ∃ n : ℕ, 0 < n ∧ (n : ℕ∞) ≤ externalCoveringNumber ε E ∧
      ∃ x : Fin n → X, (∀ j, x j ∈ E) ∧
        ∀ y ∈ E, ∃ j, y ∈ ball (x j) r := by
  classical
  have hle := coveringNumber_two_mul_le_externalCoveringNumber ε E
  have hnTop := ne_top_of_le_ne_top hfin hle
  obtain ⟨C, hCsub, hCfin, hcov, hcard⟩ := exists_set_encard_eq_coveringNumber hnTop
  let : Fintype C := hCfin.fintype
  let : Nonempty C := (hcov.nonempty hE).to_subtype
  let n := Fintype.card C
  let e : Fin n ≃ C := (Fintype.equivFin C).symm
  refine ⟨n, Fintype.card_pos, ?_, fun i => e i, (fun j => hCsub (e j).2), ?_⟩
  · change (Fintype.card C : ℕ∞) ≤ _
    rw [Set.coe_fintypeCard, hcard]
    exact hle
  · intro y hy
    obtain ⟨z, hz, hdist⟩ := hcov hy
    refine ⟨e.symm ⟨z,hz⟩, ?_⟩
    change y ∈ ball (↑(e (e.symm ⟨z,hz⟩)) : X) r
    rw [e.apply_symm_apply]
    apply mem_ball.mpr
    apply lt_of_le_of_lt _ hr
    have hd : edist y z ≤ ENNReal.ofReal (2 * (ε : ℝ)) := by
      change edist y z ≤ ((2 * ε : ℝ≥0) : ℝ≥0∞) at hdist
      simpa only [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat] using hdist
    exact (edist_le_ofReal (by positivity)).mp hd

end Kolmogorov.PointToSet
