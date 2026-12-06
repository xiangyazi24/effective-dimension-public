/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp36SeedNumeric
import EffectiveDimension.Distance.OSWThinSeed

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Proposition 3.6 of Orponen–Shmerkin: the B.1 iteration with a prescribed
initial scale, rather than an unspecified smallness threshold. -/
theorem os36_seed_at {s : ℝ≥0} {μ ν : Measure PlanePoint}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνB : ν (closedBall (0 : PlanePoint) 1)ᶜ = 0)
    {N : ℕ} (hNpos : 0 < N) {β : ℝ} (hβ : β = ((1 : ℝ) / 2) ^ N)
    {ε δt δ₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ₀ : 0 < δ₀) (hδ₀h : δ₀ ≤ 1 / 2)
    (hβt : δ₀ ^ β ≤ δt) (hηε : δ₀ ^ (2 * β) ≤ ε / 8)
    (hpε : δ₀ ^ ((s : ℝ) * s / 2) ≤ ε / 4)
    (hthin : ∀ x e : PlanePoint, ‖e‖ = 1 →
      ν (pinLineTube x e δt) ≤ ENNReal.ofReal (1 / (4 * N) * ε))
    (hB2 : ∀ d : ℝ, 0 < d → d ≤ δ₀ →
      ∃ (E : Set PlanePoint) (P : PlanePoint → Set PlanePoint),
        MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧
        μ Eᶜ ≤ ENNReal.ofReal (d ^ ((s : ℝ) * s / 2)) ∧
        MeasurableSet {z : PlanePoint × PlanePoint | z.1 ∈ E ∧ z.2 ∉ P z.1} ∧
        (∀ x ∈ E, ∃ e : PlanePoint, ‖e‖ = 1 ∧
          P x ∩ closedBall 0 1 ⊆ pinLineTube x e (d ^ (2 * β / 2))) ∧
        ∀ x ∈ E, ∀ e : PlanePoint, ‖e‖ = 1 →
          ν (pinLineTube x e d) ≤ ENNReal.ofReal (d ^ (2 * β)) ∨
            ν (pinLineTube x e d \ P x) = 0) :
    OSWThin μ ν β (δ₀ ^ β)⁻¹ (1 - ε) := by
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hδ₀lt : δ₀ < 1 := by linarith
  let p : ℝ := (s : ℝ) * s / 2
  have hpε' : δ₀ ^ p ≤ ε / 4 := hpε
  have hex : ∀ n : ℕ, ∃ (E : Set PlanePoint) (P : PlanePoint → Set PlanePoint),
      MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧
        μ Eᶜ ≤ ENNReal.ofReal (shmScale δ₀ n ^ ((s : ℝ) * s / 2)) ∧
        MeasurableSet {z : PlanePoint × PlanePoint | z.1 ∈ E ∧ z.2 ∉ P z.1} ∧
        (∀ x ∈ E, ∃ e : PlanePoint, ‖e‖ = 1 ∧
          P x ∩ closedBall 0 1 ⊆ pinLineTube x e (shmScale δ₀ n ^ (2 * β / 2))) ∧
        ∀ x ∈ E, ∀ e : PlanePoint, ‖e‖ = 1 →
          ν (pinLineTube x e (shmScale δ₀ n)) ≤ ENNReal.ofReal (shmScale δ₀ n ^ (2 * β)) ∨
            ν (pinLineTube x e (shmScale δ₀ n) \ P x) = 0 := fun n =>
    hB2 _ (shmScale_pos hδ₀ n) (shmScale_le hδ₀ hδ₀lt.le n)
  choose E P hEm _hEB hEc hSm hPtube hdich using hex
  have h2β : 2 * β / 2 = β := by ring
  simp only [h2β] at hPtube
  set G : Set (PlanePoint × PlanePoint) :=
    ⋂ n, {z : PlanePoint × PlanePoint | z.1 ∈ E n ∧ z.2 ∉ P n z.1} with hG_def
  have hG : MeasurableSet G := MeasurableSet.iInter hSm
  set Einf : Set PlanePoint := ⋂ n, E n with hEinf_def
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
      exact (measure_mono (hsub.trans (pinLineTube_mono x e hr))).trans (hthin x e he)
    have hb : ∀ m, ν ((P (m + N) x ∩ closedBall 0 1) \ P m x) ≤
        ENNReal.ofReal (shmScale δ₀ m ^ (2 * β)) := by
      intro m
      obtain ⟨e, he, hsub⟩ := hPtube (m + N) x (hx' (m + N))
      rw [hβ, shmScale_add_rpow hδ₀.le] at hsub
      have hsub' : (P (m + N) x ∩ closedBall 0 1) \ P m x ⊆
          pinLineTube x e (shmScale δ₀ m) \ P m x := sdiff_subset_sdiff_left hsub
      rcases hdich m x (hx' m) e he with h | h
      · exact (measure_mono (hsub'.trans sdiff_subset)).trans h
      · exact (measure_mono_null hsub' h).le.trans bot_le
    refine (shm_measure_iUnion_le hνB hNpos (fun n => P n x) hfirst _ hb).trans ?_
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
    refine one_sub_le_measure _ (by positivity) (by linarith) ?_
    rw [hfib x hx]; exact hunion x hx
  -- mass of the good base points
  have hEinfc : μ Einfᶜ ≤ ENNReal.ofReal (ε / 2) := by
    rw [hEinf_def, compl_iInter]
    refine (measure_iUnion_le _).trans ?_
    refine (ENNReal.tsum_le_tsum hEc).trans ?_
    refine (tsum_shmScale_rpow_le hδ₀.le (p := p) (by linarith)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith [hpε'])
  have hEinfmass : ENNReal.ofReal (1 - ε / 2) ≤ μ Einf :=
    one_sub_le_measure (ν := μ) _ (by positivity) (by linarith) hEinfc
  refine ⟨G, hG, ?_, ?_⟩
  · rw [Measure.prod_apply hG]
    calc ENNReal.ofReal (1 - ε)
        ≤ ENNReal.ofReal (1 - ε / 2) * ENNReal.ofReal (1 - ε / 2) := by
          rw [← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ ≤ ENNReal.ofReal (1 - ε / 2) * μ Einf := mul_le_mul_right hEinfmass _
      _ = ∫⁻ x, Einf.indicator (fun _ => ENNReal.ofReal (1 - ε / 2)) x ∂μ :=
          (lintegral_indicator_const hEinf _).symm
      _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' G) ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Einf
          · rw [indicator_of_mem hx]; exact hfibmass x hx
          · rw [indicator_of_notMem hx]; exact bot_le
  · intro x e he r hr
    have hK1 : 1 ≤ (δ₀ ^ β)⁻¹ :=
      one_le_inv_iff₀.2 ⟨Real.rpow_pos_of_pos hδ₀ _, Real.rpow_le_one hδ₀.le hδ₀lt.le hβ0.le⟩
    have hrβ : 0 ≤ r ^ β := Real.rpow_nonneg hr.le _
    by_cases hx : x ∈ Einf
    · have hx' := mem_iInter.1 hx
      by_cases hr0 : r ≤ δ₀
      · obtain ⟨n, hn1, hn2⟩ := exists_shmScale_bracket hδ₀ hδ₀lt hr hr0
        have hsub : pinLineTube x e r ∩ Prod.mk x ⁻¹' G ⊆ pinLineTube x e (shmScale δ₀ n) \ P n x := by
          rintro y ⟨hy1, hy2⟩
          exact ⟨pinLineTube_mono x e hn2 hy1, (((hmemG x y).1 hy2) n).2⟩
        rcases hdich n x (hx' n) e he with h | h
        · refine (measure_mono (inter_subset_left.trans (pinLineTube_mono x e hn2))).trans
            (h.trans (ENNReal.ofReal_le_ofReal ?_))
          rw [shmScale_rpow_two_mul hδ₀.le]
          calc shmScale δ₀ (n + 1) ^ β ≤ r ^ β :=
                Real.rpow_le_rpow (shmScale_pos hδ₀ _).le hn1.le hβ0.le
            _ ≤ (δ₀ ^ β)⁻¹ * r ^ β := le_mul_of_one_le_left hrβ hK1
        · exact (measure_mono_null hsub h).le.trans bot_le
      · push Not at hr0
        refine (measure_mono inter_subset_left).trans ((prob_le_one).trans ?_)
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hδ₀ _), one_mul]
        exact Real.rpow_le_rpow hδ₀.le hr0.le hβ0.le
    · have hnull : pinLineTube x e r ∩ Prod.mk x ⁻¹' G = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => hx ?_
        exact mem_iInter.2 fun n => (((hmemG x y).1 hy.2) n).1
      rw [hnull, measure_empty]; exact bot_le

end Kolmogorov.PointToSet
