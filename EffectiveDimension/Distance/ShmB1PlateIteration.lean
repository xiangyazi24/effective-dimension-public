/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmB1SingleScale
import EffectiveDimension.Distance.ShmB1Compact

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem shm_plate_union_cover {d : ℕ} (P : ℕ → Set V[d]) (B : Set V[d]) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    P n ∩ B ⊆ (⋃ m ∈ Finset.range N, P m ∩ B) ∪ ⋃ m : ℕ, ((P (m + N) ∩ B) \ P m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hy
    by_cases hn : n < N
    · exact Or.inl (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, hy⟩)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      by_cases hym : y ∈ P m
      · exact ih m (by omega) ⟨hym, hy.2⟩
      · exact Or.inr (mem_iUnion.2 ⟨m, hy, hym⟩)


/-- The mass of `⋃ₙ Pₙ` from the first `N` sets and the differences `P_{m+N} \ Pₘ`. -/
private theorem shm_plate_union_le {d : ℕ} {ν : Measure V[d]}
    (hνB : ν (closedBall (0 : V[d]) 1)ᶜ = 0) {N : ℕ} (hN : 0 < N) (P : ℕ → Set V[d])
    {a : ℝ≥0∞} (hfirst : ∀ m < N, ν (P m ∩ closedBall 0 1) ≤ a) (b : ℕ → ℝ≥0∞)
    (hb : ∀ m, ν ((P (m + N) ∩ closedBall 0 1) \ P m) ≤ b m) :
    ν (⋃ n, P n) ≤ N * a + ∑' m, b m := by
  set B := closedBall (0 : V[d]) 1
  set U := (⋃ m ∈ Finset.range N, P m ∩ B) ∪ ⋃ m : ℕ, ((P (m + N) ∩ B) \ P m)
  have h1 : (⋃ n, P n) ⊆ U ∪ Bᶜ := by
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    by_cases hyB : y ∈ B
    · exact Or.inl (shm_plate_union_cover P B hN n ⟨hn, hyB⟩)
    · exact Or.inr hyB
  calc ν (⋃ n, P n) ≤ ν (U ∪ Bᶜ) := measure_mono h1
    _ ≤ ν U + ν Bᶜ := measure_union_le _ _
    _ = ν U := by rw [hνB, add_zero]
    _ ≤ ν (⋃ m ∈ Finset.range N, P m ∩ B) + ν (⋃ m : ℕ, ((P (m + N) ∩ B) \ P m)) :=
        measure_union_le _ _
    _ ≤ (∑ m ∈ Finset.range N, ν (P m ∩ B)) + ∑' m, ν ((P (m + N) ∩ B) \ P m) :=
        add_le_add (measure_biUnion_finset_le _ _) (measure_iUnion_le _)
    _ ≤ (∑ _m ∈ Finset.range N, a) + ∑' m, b m :=
        add_le_add (Finset.sum_le_sum fun m hm => hfirst m (Finset.mem_range.1 hm))
          (ENNReal.tsum_le_tsum hb)
    _ = N * a + ∑' m, b m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- From `1 ≤ ν A + ν Aᶜ` and `ν Aᶜ ≤ s`: `ν A ≥ 1 - s`. -/
private theorem shm_plate_one_sub_le {d : ℕ} {ν : Measure V[d]} [IsProbabilityMeasure ν] (A : Set V[d])
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : ν Aᶜ ≤ ENNReal.ofReal s) :
    ENNReal.ofReal (1 - s) ≤ ν A := by
  have h1 : (1 : ℝ≥0∞) ≤ ν A + ν Aᶜ := by
    rw [← measure_univ (μ := ν), ← union_compl_self A]; exact measure_union_le _ _
  have h2 : ENNReal.ofReal (1 - s) + ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hs]; simp
  refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := s))).1 ?_
  rw [h2]
  exact h1.trans (add_le_add le_rfl h)


/-- Shmerkin, Theorem B.1: iteration of the single-scale plate estimate,
with separate pin and fibre masses and a radius chosen before the measures. -/
theorem shm_B1_plate_iteration {d k : ℕ}
    {α κ β Cμ Cν ε δt δ₁ : ℝ} {N : ℕ}
    (hκ : 0 < κ) (hNpos : 0 < N) (hβ : β = ((1 : ℝ) / 2) ^ N)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδt : 0 < δt) (hδ₁ : 0 < δ₁)
    (hB2 :
      ∀ (μ ν : Measure V[d]) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ShmPlateBound μ (k - 1) κ Cμ → ShmPlateBound ν (k - 1) α Cν →
      μ (closedBall 0 1)ᶜ = 0 → ν (closedBall 0 1)ᶜ = 0 →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
        ∃ (E : Set V[d]) (P : V[d] → Set V[d]),
          MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧
          μ Eᶜ ≤ ENNReal.ofReal (δ ^ (κ / 12)) ∧
          MeasurableSet {z : V[d] × V[d] | z.1 ∈ E ∧ z.2 ∉ P z.1} ∧
          (∀ x ∈ E, ∃ U : Submodule ℝ V[d], Module.finrank ℝ U = k ∧
            P x ∩ closedBall 0 1 ⊆ shmPlaneTube x U (δ ^ (2 * β / 2))) ∧
          ∀ x ∈ E, ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
            ν (shmPlaneTube x U δ) ≤ ENNReal.ofReal (δ ^ (2 * β)) ∨
              ν (shmPlaneTube x U δ \ P x) = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (μ ν : Measure V[d]) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ShmPlateBound μ (k - 1) κ Cμ → ShmPlateBound ν (k - 1) α Cν →
      μ (closedBall 0 1)ᶜ = 0 → ν (closedBall 0 1)ᶜ = 0 →
      (∀ x : V[d], ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
        ν (shmPlaneTube x U δt) ≤ ENNReal.ofReal (1 / (4 * N) * ε)) →
      ∃ (E : Set V[d]) (G : Set (V[d] × V[d])),
        MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧ MeasurableSet G ∧
        ENNReal.ofReal (1 - ε / 2) ≤ μ E ∧
        (∀ x ∈ E, ENNReal.ofReal (1 - ε / 2) ≤ ν (Prod.mk x ⁻¹' G)) ∧
        ∀ x ∈ E, ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
        ∀ r : ℝ, 0 < r → r ≤ δ₀ →
          ν (shmPlaneTube x U r ∩ Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (r ^ β) := by
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hη : 0 < 2 * β := by positivity

  set p : ℝ := κ / 12 with hp_def
  have hp : 0 < p := by positivity
  obtain ⟨d1, hd1, hd1'⟩ := exists_rpow_le_of_pos hβ0 hδt
  obtain ⟨d2, hd2, hd2'⟩ := exists_rpow_le_of_pos hη (by positivity : (0 : ℝ) < ε / 8)
  obtain ⟨d3, hd3, hd3'⟩ := exists_rpow_le_of_pos hp (by positivity : (0 : ℝ) < ε / 4)
  set δ₀ : ℝ := min (min δ₁ (1 / 2)) (min d1 (min d2 d3)) with hδ₀_def
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ (by norm_num)) (lt_min hd1 (lt_min hd2 hd3))
  have hδ₀1 : δ₀ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀h : δ₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀d1 : δ₀ ≤ d1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀d2 : δ₀ ≤ d2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₀d3 : δ₀ ≤ d3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ₀lt : δ₀ < 1 := by linarith
  have hβt : δ₀ ^ β ≤ δt := hd1' δ₀ hδ₀ hδ₀d1
  have hηε : δ₀ ^ (2 * β) ≤ ε / 8 := hd2' δ₀ hδ₀ hδ₀d2
  have hpε : δ₀ ^ p ≤ ε / 4 := hd3' δ₀ hδ₀ hδ₀d3
  refine ⟨δ₀, hδ₀, ?_⟩
  intro μ ν _ _ hμ hν hμB hνB hthin
  have hex : ∀ n : ℕ, ∃ (E : Set V[d]) (P : V[d] → Set V[d]),
      MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧
        μ Eᶜ ≤ ENNReal.ofReal (shmScale δ₀ n ^ (κ / 12)) ∧
        MeasurableSet {z : V[d] × V[d] | z.1 ∈ E ∧ z.2 ∉ P z.1} ∧
        (∀ x ∈ E, ∃ e : Submodule ℝ V[d], Module.finrank ℝ e = k ∧
          P x ∩ closedBall 0 1 ⊆ shmPlaneTube x e (shmScale δ₀ n ^ (2 * β / 2))) ∧
        ∀ x ∈ E, ∀ e : Submodule ℝ V[d], Module.finrank ℝ e = k →
          ν (shmPlaneTube x e (shmScale δ₀ n)) ≤ ENNReal.ofReal (shmScale δ₀ n ^ (2 * β)) ∨
            ν (shmPlaneTube x e (shmScale δ₀ n) \ P x) = 0 := fun n =>
    hB2 μ ν hμ hν hμB hνB _ (shmScale_pos hδ₀ n) ((shmScale_le hδ₀ hδ₀lt.le n).trans hδ₀1)
  choose E P hEm hEB hEc hSm hPtube hdich using hex
  have h2β : 2 * β / 2 = β := by ring
  simp only [h2β] at hPtube
  set G : Set (V[d] × V[d]) :=
    ⋂ n, {z : V[d] × V[d] | z.1 ∈ E n ∧ z.2 ∉ P n z.1} with hG_def
  have hG : MeasurableSet G := MeasurableSet.iInter hSm
  set Einf : Set V[d] := ⋂ n, E n with hEinf_def
  have hEinf : MeasurableSet Einf := MeasurableSet.iInter hEm
  have hmemG : ∀ x y, (x, y) ∈ G ↔ ∀ n, x ∈ E n ∧ y ∉ P n x := by
    intro x y; simp [hG_def]
  -- the fibre over a good point
  have hfib : ∀ x ∈ Einf, (Prod.mk x ⁻¹' G)ᶜ = ⋃ n, P n x := by
    intro x hx
    ext y
    have hx' := mem_iInter.1 hx
    simp only [mem_compl_iff, mem_preimage, hmemG, mem_iUnion]
    constructor
    · intro h; by_contra h'; push Not at h'; exact h fun n => ⟨hx' n, h' n⟩
    · rintro ⟨n, hn⟩ h; exact (h n).2 hn
  -- mass of the bad part of a fibre
  have hunion : ∀ x ∈ Einf, ν (⋃ n, P n x) ≤ ENNReal.ofReal (ε / 2) := by
    intro x hx
    have hx' := mem_iInter.1 hx
    have hfirst : ∀ m < N, ν (P m x ∩ closedBall 0 1) ≤ ENNReal.ofReal (1 / (4 * N) * ε) := by
      intro m _
      obtain ⟨e, he, hsub⟩ := hPtube m x (hx' m)
      have hr : shmScale δ₀ m ^ β ≤ δt :=
        (Real.rpow_le_rpow (shmScale_pos hδ₀ m).le (shmScale_le hδ₀ hδ₀lt.le m) hβ0.le).trans hβt
      exact (measure_mono (hsub.trans (shmPlaneTube_mono x e hr))).trans (hthin x e he)
    have hb : ∀ m, ν ((P (m + N) x ∩ closedBall 0 1) \ P m x) ≤
        ENNReal.ofReal (shmScale δ₀ m ^ (2 * β)) := by
      intro m
      obtain ⟨e, he, hsub⟩ := hPtube (m + N) x (hx' (m + N))
      rw [hβ, shmScale_add_rpow hδ₀.le] at hsub
      have hsub' : (P (m + N) x ∩ closedBall 0 1) \ P m x ⊆
          shmPlaneTube x e (shmScale δ₀ m) \ P m x := sdiff_subset_sdiff_left hsub
      rcases hdich m x (hx' m) e he with h | h
      · exact (measure_mono (hsub'.trans sdiff_subset)).trans h
      · exact (measure_mono_null hsub' h).le.trans bot_le
    refine (shm_plate_union_le hνB hNpos (fun n => P n x) hfirst _ hb).trans ?_
    have hsum := tsum_shmScale_rpow_le hδ₀.le (p := 2 * β) (by linarith)
    have hN' : (N : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * N) * ε) = ENNReal.ofReal (ε / 4) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
      field_simp
    rw [hN']
    calc ENNReal.ofReal (ε / 4) + ∑' m, ENNReal.ofReal (shmScale δ₀ m ^ (2 * β))
        ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (2 * δ₀ ^ (2 * β)) := add_le_add le_rfl hsum
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hfibmass : ∀ x ∈ Einf, ENNReal.ofReal (1 - ε / 2) ≤ ν (Prod.mk x ⁻¹' G) := by
    intro x hx
    refine shm_plate_one_sub_le _ (by positivity) (by linarith) ?_
    rw [hfib x hx]; exact hunion x hx
  -- mass of the good base points
  have hEinfc : μ Einfᶜ ≤ ENNReal.ofReal (ε / 2) := by
    rw [hEinf_def, compl_iInter]
    refine (measure_iUnion_le _).trans ?_
    refine (ENNReal.tsum_le_tsum hEc).trans ?_
    refine (tsum_shmScale_rpow_le hδ₀.le (p := p) (by linarith)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hEinfmass : ENNReal.ofReal (1 - ε / 2) ≤ μ Einf :=
    shm_plate_one_sub_le (ν := μ) _ (by positivity) (by linarith) hEinfc
  refine ⟨Einf, G, hEinf, ?_, hG, hEinfmass, hfibmass, ?_⟩
  · intro x hx
    exact hEB 0 (mem_iInter.1 hx 0)
  · intro x hx e he r hr hr0
    have hx' := mem_iInter.1 hx
    obtain ⟨n, hn1, hn2⟩ := exists_shmScale_bracket hδ₀ hδ₀lt hr hr0
    have hsub : shmPlaneTube x e r ∩ Prod.mk x ⁻¹' G ⊆ shmPlaneTube x e (shmScale δ₀ n) \ P n x := by
      rintro y ⟨hy1, hy2⟩
      exact ⟨shmPlaneTube_mono x e hn2 hy1, (((hmemG x y).1 hy2) n).2⟩
    rcases hdich n x (hx' n) e he with h | h
    · refine (measure_mono (inter_subset_left.trans (shmPlaneTube_mono x e hn2))).trans
        (h.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [shmScale_rpow_two_mul hδ₀.le]
      exact Real.rpow_le_rpow (shmScale_pos hδ₀ _).le hn1.le hβ0.le
    · exact (measure_mono_null hsub h).le.trans bot_le

end Kolmogorov.PointToSet
