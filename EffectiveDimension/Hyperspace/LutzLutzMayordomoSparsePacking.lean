/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem54Hyperspace

/-!
# Packing lower bounds on sparse ultrametric trees

Lutz–Lutz–Mayordomo, journal Theorem 5.6: divergent packing costs along
disjoint balls in every open set imply a packing dimension lower bound
by Baire's category theorem. The balls can have very different diameters.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X]

private theorem sparse_recenter
    (hu : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    {x y : X} {r : ℝ} (hy : y ∈ ball x r) : ball y r = ball x r := by
  rw [mem_ball] at hy
  ext z
  simp only [mem_ball]
  constructor
  · intro hz
    exact (hu z y x).trans_lt (max_lt hz hy)
  · intro hz
    exact (hu z x y).trans_lt (max_lt hz (by rwa [dist_comm]))

private theorem sparse_dense_premeasure_top (g : Gauge) {U : Set X}
    (hu : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    (z : ℕ → X) (ρ : ℕ → ℝ) (A B : ℕ) (hA : 0 < A)
    (hpos : ∀ k, 0 < ρ k)
    (hdiam : ∀ k, ENNReal.ofReal ((1/2 : ℝ) ^ (A*k+B)) ≤ ediam (ball (z k) (ρ k)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (ball (z i) (ρ i)) (ball (z j) (ρ j)))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hcent : ∀ k, ∃ y ∈ U, y ∈ ball (z k) (ρ k))
    (hsum : ∀ a b : ℕ, 0 < a →
      (∑' k : ℕ, g.weight (ENNReal.ofReal ((1/2 : ℝ) ^ (a*k+b)))) = ⊤) :
    actualGaugePackingPremeasure g U = ⊤ := by
  classical
  choose y hyU hy using hcent
  have heq : ∀ k, ball (y k) (ρ k) = ball (z k) (ρ k) :=
    fun k => sparse_recenter hu (hy k)
  refine top_unique (le_iInf₂ fun δ hδ => ?_)
  have ht : Tendsto (fun k => ENNReal.ofReal (2 * ρ k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hρ.const_mul 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  let f : ℕ → X × ℝ := fun k => (y (k+N), ρ (k+N))
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hneq : i+N ≠ j+N := by omega
    have hd := hdisj (i+N) (j+N) hneq
    have hmi : (f i).1 ∈ ball (z (i+N)) (ρ (i+N)) := hy _
    have hmj : (f i).1 ∈ ball (z (j+N)) (ρ (j+N)) := by
      rw [hij]
      exact hy _
    exact Set.disjoint_left.mp hd hmi hmj
  have hf : ActualGaugePackingFamily U δ (range f) := by
    refine ⟨Set.countable_range _, ?_, ?_⟩
    · rintro p ⟨k, rfl⟩
      refine ⟨hyU _, hpos _, ?_⟩
      change ediam (ball (y (k+N)) (ρ (k+N))) ≤ δ
      exact (LutzLutzMayordomoTheorem54.ediam_ball_le_two_mul (y (k+N)) (σ := ρ (k+N))).trans (hN _ (by omega)).le
    · rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ hij
      change Disjoint (ball (y (i+N)) (ρ (i+N))) (ball (y (j+N)) (ρ (j+N)))
      rw [heq, heq]
      exact hdisj _ _ (by intro e; exact hij (congrArg f (by omega)))
  have hsum' : (∑' k : ℕ, g.weight (ENNReal.ofReal ((1/2 : ℝ) ^ (A*(k+N)+B)))) = ⊤ := by
    simpa only [Nat.mul_add, add_assoc] using hsum A (A*N+B) hA
  calc
    ⊤ = ∑' k : ℕ, g.weight (ENNReal.ofReal ((1/2 : ℝ) ^ (A*(k+N)+B))) := hsum'.symm
    _ ≤ ∑' k : ℕ, g.weight (ediam (ball (f k).1 (f k).2)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      change _ ≤ g.weight (ediam (ball (y (k+N)) (ρ (k+N))))
      rw [heq]
      exact g.mono (hdiam _)
    _ = ∑' p : range f, g.weight (ediam (ball p.1.1 p.1.2)) := by
      rw [tsum_range (fun p : X × ℝ => g.weight (ediam (ball p.1 p.2))) hfinj]
    _ ≤ actualGaugePackingContent g U δ := le_iSup₂ (f := fun F (_ : ActualGaugePackingFamily U δ F) =>
      ∑' p : F, g.weight (ediam (ball p.1.1 p.1.2))) (range f) hf

/-- Lutz–Lutz–Mayordomo, journal Theorem 5.6: if arbitrarily small
disjoint balls with divergent gauge cost are available locally in a
nonempty compact ultrametric space, its packing outer measure is infinite. -/
theorem sparseTree_packingOuterMeasure_eq_top [CompactSpace X] [Nonempty X]
    (g : Gauge)
    (hu : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    (hpack : ∀ (x : X) ε, 0 < ε →
      ∃ A B : ℕ, 0 < A ∧ ∃ (z : ℕ → X) (ρ : ℕ → ℝ),
        (∀ k, 0 < ρ k ∧ ball (z k) (ρ k) ⊆ ball x ε ∧
          ENNReal.ofReal ((1/2 : ℝ) ^ (A*k+B)) ≤ ediam (ball (z k) (ρ k))) ∧
        (∀ i j, i ≠ j → Disjoint (ball (z i) (ρ i)) (ball (z j) (ρ j))) ∧
        Tendsto ρ atTop (𝓝 0))
    (hsum : ∀ a b : ℕ, 0 < a →
      (∑' k : ℕ, g.weight (ENNReal.ofReal ((1/2 : ℝ) ^ (a*k+b)))) = ⊤) :
    actualGaugePackingOuterMeasure g (univ : Set X) = ⊤ := by
  refine top_unique (le_iInf₂ fun U hU => ?_)
  have hcover : ⋃ n, closure (U n) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hU (mem_univ x))
    exact mem_iUnion.mpr ⟨n, subset_closure hn⟩
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed (fun n => isClosed_closure) hcover
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨A, B, hA, z, ρ, hp, hd, hρ⟩ := hpack x ε hε
  have hcent : ∀ k, ∃ y ∈ U n, y ∈ ball (z k) (ρ k) := by
    intro k
    have hm : z k ∈ ball x ε := (hp k).2.1 (mem_ball_self (hp k).1)
    have hcl : z k ∈ closure (U n) := interior_subset (hball hm)
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl (ρ k) (hp k).1
    exact ⟨y, hy, mem_ball.mpr (by simpa only [dist_comm] using hdist)⟩
  have htop := sparse_dense_premeasure_top g hu z ρ A B hA
    (fun k => (hp k).1) (fun k => (hp k).2.2) hd hρ hcent hsum
  rw [← htop]
  exact ENNReal.le_tsum (f := fun i => actualGaugePackingPremeasure g (U i)) n

/-- Lutz–Lutz–Mayordomo, journal Theorem 5.6: divergence at index one
gives a packing dimension lower bound of one. -/
theorem sparseTree_packingDimension_ge_one [CompactSpace X] [Nonempty X]
    (φ : GaugeFamily)
    (hu : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    (hpack : ∀ (x : X) ε, 0 < ε →
      ∃ A B : ℕ, 0 < A ∧ ∃ (z : ℕ → X) (ρ : ℕ → ℝ),
        (∀ k, 0 < ρ k ∧ ball (z k) (ρ k) ⊆ ball x ε ∧
          ENNReal.ofReal ((1/2 : ℝ) ^ (A*k+B)) ≤ ediam (ball (z k) (ρ k))) ∧
        (∀ i j, i ≠ j → Disjoint (ball (z i) (ρ i)) (ball (z j) (ρ j))) ∧
        Tendsto ρ atTop (𝓝 0))
    (hsum : ∀ a b : ℕ, 0 < a →
      (∑' k : ℕ, (φ.gaugeAt ⟨1, by norm_num⟩).weight
        (ENNReal.ofReal ((1/2 : ℝ) ^ (a*k+b)))) = ⊤) :
    1 ≤ actualGaugePackingDimension φ (univ : Set X) := by
  refine le_iInf₂ fun s hs => ?_
  by_contra hn
  have hlt : s.1 < 1 := by
    by_contra hge
    exact hn (by simpa using ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ s.1 by linarith))
  let t : PositiveGaugeIndex := ⟨1, by norm_num⟩
  have hst : s.1 < t.1 := hlt
  have hsumS : ∀ a b : ℕ, 0 < a →
      (∑' k : ℕ, (φ.gaugeAt s).weight (ENNReal.ofReal ((1/2 : ℝ) ^ (a*k+b)))) = ⊤ := by
    intro a b ha
    have hpow : Tendsto (fun k : ℕ => (1/2 : ℝ) ^ (a*k+b)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop_mono (fun k => show k ≤ a*k+b by
          have hk : k ≤ a*k := by simpa using Nat.mul_le_mul_right k ha
          omega) tendsto_id)
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal ((1/2 : ℝ) ^ (a*k+b))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hpow
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (φ.little_o s t hst 1 one_pos))
    have htop : (∑' k : ℕ, (φ.gaugeAt t).weight
        (ENNReal.ofReal ((1/2 : ℝ) ^ (a*(k+N)+b)))) = ⊤ := by
      simpa only [Nat.mul_add, add_assoc, t] using hsum a (a*N+b) ha
    refine top_unique ?_
    rw [← htop]
    refine (ENNReal.tsum_le_tsum (fun k => ?_)).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective N) _)
    simpa [Nat.add_comm N k] using hN (k+N) (by omega)
  have htop := sparseTree_packingOuterMeasure_eq_top (φ.gaugeAt s) hu hpack hsumS
  rw [hs] at htop
  exact ENNReal.zero_ne_top htop

end

end Kolmogorov.PointToSet
