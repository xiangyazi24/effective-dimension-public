/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanCDFMeasure
import EffectiveDimension.Distance.FrostmanAddressLift

/-!
# Planar Frostman bounds from quadtree cylinder masses

For the entropy selection argument for Fiedler–Stull, arXiv:2309.11701,
Lemma 39, a ball is covered by at most nine quadtree cells at the nearest
coarser scale. Cylinder growth and the zero caps therefore give a Frostman
measure carried by the prescribed compact set.
-/

namespace Kolmogorov.PointToSet

open Quadtree FrostmanDyadic MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

/-- Cylinder bounds for the quadtree give a ball bound on its translated
planar pushforward. -/
theorem frostmanBallBound_map_translatedPoint (z : Fin 2 → ℤ)
    (ν : Measure Address) [IsProbabilityMeasure ν] {u : ℝ≥0} (hu : 0 < u) {C : ℝ} (hC : 0 < C)
    (hcyl : ∀ w : Word, ν (wordCell w) ≤ ENNReal.ofReal (C * side w.1 ^ (u : ℝ))) :
    FrostmanBallBound (ν.map (frostmanTranslatedPoint z)) u (max 1 (9 * C * (2 : ℝ) ^ (u : ℝ))) := by
  let f := frostmanTranslatedPoint z
  have hf : Measurable f := (continuous_frostmanTranslatedPoint z).measurable
  have _ : IsProbabilityMeasure (ν.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  refine ⟨hu, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x r hr
  change (ν.map f) (Metric.ball x r) ≤ _
  by_cases hr₁ : r ≤ 1
  · obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr hr₁
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hn : side n ≤ 2 * r := by
      change side (n + 1) < r at hlo
      rw [side_succ] at hlo
      linarith
    let shift : PlanePoint := WithLp.toLp 2 (fun i => (z i : ℝ))
    let p := x - shift
    obtain ⟨q, hcard, hdepth, hcov⟩ := preimage_ball_covered_by_nine p (n := n) hhi
    have hsub : f ⁻¹' Metric.ball x r ⊆ ⋃ v ∈ q, wordCell v := by
      intro a ha
      apply hcov
      change dist (coded a) p < r
      change dist (shift + coded a) x < r at ha
      have hx : x = shift + p := by dsimp only [p]; abel
      rwa [hx, dist_add_left] at ha
    rw [Measure.map_apply hf measurableSet_ball]
    calc
      _ ≤ ν (⋃ v ∈ q, wordCell v) := measure_mono hsub
      _ ≤ ∑ v ∈ q, ν (wordCell v) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ q, ENNReal.ofReal (C * side n ^ (u : ℝ)) :=
        Finset.sum_le_sum (fun v hv => by simpa only [hdepth v hv] using hcyl v)
      _ = (q.card : ℝ≥0∞) * ENNReal.ofReal (C * side n ^ (u : ℝ)) := by simp
      _ ≤ 9 * ENNReal.ofReal (C * side n ^ (u : ℝ)) :=
        mul_le_mul' (by exact_mod_cast hcard) le_rfl
      _ = ENNReal.ofReal (9 * (C * side n ^ (u : ℝ))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hpow := Real.rpow_le_rpow (side_pos n).le hn u.prop
        calc
          9 * (C * side n ^ (u : ℝ)) ≤ 9 * (C * (2 * r) ^ (u : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC.le) (by norm_num)
          _ = (9 * C * (2 : ℝ) ^ (u : ℝ)) * r ^ (u : ℝ) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)
  · refine (prob_le_one (μ := ν.map f)).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow (le_of_not_ge hr₁) u.prop))

/-- A feasible cumulative array gives full probability to paths of the tree
when the cap of every excluded rank is zero. -/
theorem frostmanCDFMeasure_ae_mem_tree {A : FrostmanCDFArray}
    {cap : ∀ n : ℕ, Fin (4 ^ n) → ℚ} (hA : ∀ N, A ∈ frostmanCDFStage cap N)
    (T : ℕ × ℕ → Bool) (hzero : ∀ n (i : Fin (4 ^ n)), T (n, i.val) = false → cap n i = 0) :
    ∀ᵐ a : Address ∂frostmanCDFMeasure A, ∀ n, T (n, frostmanAddressRank a n) = true := by
  have hCons := frostmanCDFConsistent_of_mem_stages hA
  have hz (n : ℕ) (i : Fin (4 ^ n)) (hi : T (n, i.val) = false) :
      frostmanCDFMeasure A {a | frostmanAddressRank a n = i.val} = 0 := by
    have hm := (hA n).2 n le_rfl i
    rw [hzero n i hi, Rat.cast_zero] at hm
    rw [frostmanCDFMeasure_rankCell hCons, le_antisymm hm (frostmanCDFMass_nonneg (A n) i),
      ENNReal.ofReal_zero]
  have hgood (n : ℕ) (i : Fin (4 ^ n)) :
      ∀ᵐ a : Address ∂frostmanCDFMeasure A, frostmanAddressRank a n = i.val → T (n, i.val) = true := by
    cases ht : T (n, i.val) with
    | true => exact Eventually.of_forall fun _ _ => rfl
    | false =>
      have hne : ∀ᵐ a : Address ∂frostmanCDFMeasure A, frostmanAddressRank a n ≠ i.val :=
        ae_iff.mpr (by simpa only [not_ne_iff] using hz n i ht)
      exact hne.mono fun _ ha he => (ha he).elim
  have hall : ∀ᵐ a : Address ∂frostmanCDFMeasure A,
      ∀ n (i : Fin (4 ^ n)), frostmanAddressRank a n = i.val → T (n, i.val) = true :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => hgood n i
  filter_upwards [hall] with a ha
  intro n
  exact ha n ⟨frostmanAddressRank a n, frostmanAddressRank_lt a n⟩ rfl

/-- The selected feasible array pushes forward to a Frostman witness of
the prescribed set, with the measure explicitly identified for later use. -/
theorem exists_frostmanMeasureWitness_of_CDF {K : Set PlanePoint} (hK : IsClosed K)
    (z : Fin 2 → ℤ) {u : ℝ≥0} (hu : 0 < u) {C : ℝ} (hC : 0 < C)
    {A : FrostmanCDFArray} {cap : ∀ n : ℕ, Fin (4 ^ n) → ℚ}
    (hA : ∀ N, A ∈ frostmanCDFStage cap N) (T : ℕ × ℕ → Bool)
    (hzero : ∀ n (i : Fin (4 ^ n)), T (n, i.val) = false → cap n i = 0)
    (hcap : ∀ n (i : Fin (4 ^ n)), (cap n i : ℝ) ≤ C * side n ^ (u : ℝ))
    (hpath : ∀ a : Address, (∀ n, T (n, frostmanAddressRank a n) = true) ↔
      frostmanTranslatedPoint z a ∈ K) :
    ∃ m : FrostmanMeasureWitness K u, m.measure = (frostmanCDFMeasure A).map (frostmanTranslatedPoint z) := by
  let ν := frostmanCDFMeasure A
  let f := frostmanTranslatedPoint z
  let μ := ν.map f
  have hf : Measurable f := (continuous_frostmanTranslatedPoint z).measurable
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hν : ∀ᵐ a ∂ν, f a ∈ K :=
    (frostmanCDFMeasure_ae_mem_tree hA T hzero).mono fun a ha => (hpath a).mp ha
  have hsupp : μ Kᶜ = 0 := by
    change (ν.map f) Kᶜ = 0
    rw [Measure.map_apply hf hK.measurableSet.compl]
    exact mem_ae_iff.mp hν
  have hmass (w : Word) : ν (wordCell w) ≤ ENNReal.ofReal (C * side w.1 ^ (u : ℝ)) := by
    rw [show ν = frostmanCDFMeasure A from rfl, frostmanCDFMeasure_wordCell (frostmanCDFConsistent_of_mem_stages hA)]
    apply ENNReal.ofReal_le_ofReal
    let i : Fin (4 ^ w.1) := ⟨frostmanAddressRank (extend w) w.1, frostmanAddressRank_lt _ _⟩
    exact ((hA w.1).2 w.1 le_rfl i).trans (hcap w.1 i)
  have hμ : μ ≠ 0 := by
    intro hz
    have he : μ univ = (1 : ℝ≥0∞) := measure_univ
    rw [hz] at he
    simp at he
  exact ⟨⟨μ, inferInstance, hμ, hsupp, _, frostmanBallBound_map_translatedPoint z ν hu hC hmass⟩, rfl⟩

end Kolmogorov.PointToSet
