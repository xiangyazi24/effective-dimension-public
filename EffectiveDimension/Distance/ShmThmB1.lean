/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmerkinTheoremB1ScaleSums

/-! # Shmerkin's Theorem B.1 in the plane

Shmerkin, arXiv:2003.01636v2, Theorem B.1, in the thin-tube form used by Orponen–Shmerkin–Wang (OSW,
Proposition 2.4): for Frostman probability measures `μ, ν` on the unit disc with exponents `α, κ ∈ (0, 1]`
there are `c, β > 0` such that, if `ν` gives mass at most `cε` to every `δ̃`-tube, then a set `G` of
`μ × ν`-mass at least `1 - ε` has `(K, β)`-thin tubes: `ν (T ∩ G|ₓ) ≤ K r^β` for every `r`-tube `T`
through `x`.

The proof iterates Proposition B.2 (`shm_prop_B2`) at the scales `δₙ = δ₀^{2ⁿ}` with `η = 2β`,
`β = 2^{-N} ≤ κα/40` and `c = 1/(4N)`. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

theorem exists_rpow_le_of_pos {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → t ^ p ≤ s := by
  obtain ⟨δ, hδ, h⟩ := exists_mul_rpow_le_one (1 / s) hp
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have := h t ht htδ
  rwa [div_mul_eq_mul_div, one_mul, div_le_one hs] at this

/-- The mass of `⋃ₙ Pₙ` from the first `N` sets and the differences `P_{m+N} \ Pₘ`. -/
theorem shm_measure_iUnion_le {ν : Measure PlanePoint}
    (hνB : ν (closedBall (0 : PlanePoint) 1)ᶜ = 0) {N : ℕ} (hN : 0 < N) (P : ℕ → Set PlanePoint)
    {a : ℝ≥0∞} (hfirst : ∀ m < N, ν (P m ∩ closedBall 0 1) ≤ a) (b : ℕ → ℝ≥0∞)
    (hb : ∀ m, ν ((P (m + N) ∩ closedBall 0 1) \ P m) ≤ b m) :
    ν (⋃ n, P n) ≤ N * a + ∑' m, b m := by
  set B := closedBall (0 : PlanePoint) 1
  set U := (⋃ m ∈ Finset.range N, P m ∩ B) ∪ ⋃ m : ℕ, ((P (m + N) ∩ B) \ P m)
  have h1 : (⋃ n, P n) ⊆ U ∪ Bᶜ := by
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    by_cases hyB : y ∈ B
    · exact Or.inl (shm_union_cover P B hN n ⟨hn, hyB⟩)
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
theorem one_sub_le_measure {ν : Measure PlanePoint} [IsProbabilityMeasure ν] (A : Set PlanePoint)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : ν Aᶜ ≤ ENNReal.ofReal s) :
    ENNReal.ofReal (1 - s) ≤ ν A := by
  have h1 : (1 : ℝ≥0∞) ≤ ν A + ν Aᶜ := by
    rw [← measure_univ (μ := ν), ← union_compl_self A]; exact measure_union_le _ _
  have h2 : ENNReal.ofReal (1 - s) + ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hs]; simp
  refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := s))).1 ?_
  rw [h2]
  exact h1.trans (add_le_add le_rfl h)

/-- **Shmerkin, Theorem B.1** (plane, thin-tube form). -/
theorem shm_thm_B1 {α κ : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hκ0 : 0 < (κ : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (hκ1 : (κ : ℝ) ≤ 1) :
    ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β ≤ (κ : ℝ) * α / 40 ∧
      ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Cμ Cν : ℝ},
        FrostmanBallBound μ α Cμ → FrostmanBallBound ν κ Cν →
        μ (closedBall (0 : PlanePoint) 1)ᶜ = 0 → ν (closedBall (0 : PlanePoint) 1)ᶜ = 0 →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ δt : ℝ, 0 < δt →
        (∀ x e : PlanePoint, ‖e‖ = 1 → ν (pinLineTube x e δt) ≤ ENNReal.ofReal (c * ε)) →
        ∃ G : Set (PlanePoint × PlanePoint), MeasurableSet G ∧
          ENNReal.ofReal (1 - ε) ≤ μ.prod ν G ∧ ∃ K : ℝ, 0 < K ∧
          ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
            ν (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (K * r ^ β) := by
  set q : ℝ := (κ : ℝ) * α / 40 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 40 := by
    have : (κ : ℝ) * α ≤ 1 := by nlinarith
    rw [hq]; linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hq0 (by norm_num : (1 : ℝ) / 2 < 1)
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN; linarith
    · exact h
  set β : ℝ := ((1 : ℝ) / 2) ^ N with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨1 / (4 * N), β, by positivity, hβ0, hN.le, ?_⟩
  intro μ ν _ _ Cμ Cν hμ hν hμB hνB ε hε hε1 δt hδt hthin
  have hη : 0 < 2 * β := by positivity
  have hηs : 2 * β ≤ (κ : ℝ) * α / 20 := by linarith
  obtain ⟨δ₁, hδ₁, hB2⟩ := shm_prop_B2 hμ hν hα1 hκ1 hμB hνB hη hηs
  set p : ℝ := (κ : ℝ) * α / 2 with hp_def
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
  have hex : ∀ n : ℕ, ∃ (E : Set PlanePoint) (P : PlanePoint → Set PlanePoint),
      MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧
        μ Eᶜ ≤ ENNReal.ofReal (shmScale δ₀ n ^ ((κ : ℝ) * α / 2)) ∧
        MeasurableSet {z : PlanePoint × PlanePoint | z.1 ∈ E ∧ z.2 ∉ P z.1} ∧
        (∀ x ∈ E, ∃ e : PlanePoint, ‖e‖ = 1 ∧
          P x ∩ closedBall 0 1 ⊆ pinLineTube x e (shmScale δ₀ n ^ (2 * β / 2))) ∧
        ∀ x ∈ E, ∀ e : PlanePoint, ‖e‖ = 1 →
          ν (pinLineTube x e (shmScale δ₀ n)) ≤ ENNReal.ofReal (shmScale δ₀ n ^ (2 * β)) ∨
            ν (pinLineTube x e (shmScale δ₀ n) \ P x) = 0 := fun n =>
    hB2 _ (shmScale_pos hδ₀ n) ((shmScale_le hδ₀ hδ₀lt.le n).trans hδ₀1)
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
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hEinfmass : ENNReal.ofReal (1 - ε / 2) ≤ μ Einf :=
    one_sub_le_measure (ν := μ) _ (by positivity) (by linarith) hEinfc
  refine ⟨G, hG, ?_, (δ₀ ^ β)⁻¹, ?_, ?_⟩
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
  · exact inv_pos.2 (Real.rpow_pos_of_pos hδ₀ _)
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
