/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjection

/-!
# O'Regan–Shmerkin–Wang, Theorem 1.3 (robust projections, cell form)

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, Theorem 1.3, deduced from Proposition 5.2.

Let `0 < κ ≤ 1`, `0 < β ≤ 2`, `0 < a ≤ 2`. There are `ε, η > 0` such that for small `δ`: if `E` is a
`(δ, β, δ^{-ε})`-set of `δ`-cells in `[-1,1]²` with `|E| ≤ δ^{a-2}` and `ν` is a `(κ, δ^{-ε})`-Frostman
probability measure on `[-1,1]`, then

  `ν {t : some G ⊆ E with |G| > δ^ε |E| has |p_t(G)| ≤ δ^{-η} (δ² |E|)^{1/2}} ≤ δ^ε`

(`robust_projection`). Proposition 5.2 is applied repeatedly to what is left of `E`
(`exists_disjoint_cover`), until at most `δ^{ε_P/2}|E|` cells remain. Markov's inequality for the
weight `t ↦ Σ_j |F_j| 1_{bad_j}(t)` (`measure_weight_ge_le`) and a counting argument
(`card_le_of_projVol_le`) finish the proof.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- **The exhaustion.** If every large part of `E` contains a nonempty good piece, then disjoint good
pieces cover all of `E` except at most `c` cells. -/
theorem exists_disjoint_cover {E : Finset (ℤ × ℤ)} {c : ℝ} (good : Finset (ℤ × ℤ) → Prop)
    (hstep : ∀ E' ⊆ E, c < E'.card → ∃ F ⊆ E', F.Nonempty ∧ good F) :
    ∃ 𝓕 : Finset (Finset (ℤ × ℤ)), (∀ F ∈ 𝓕, F ⊆ E ∧ good F) ∧
      (𝓕 : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ((E \ 𝓕.biUnion id).card : ℝ) ≤ c := by
  classical
  suffices h : ∀ E', E' ⊆ E → ∃ 𝓕 : Finset (Finset (ℤ × ℤ)), (∀ F ∈ 𝓕, F ⊆ E' ∧ good F) ∧
      (𝓕 : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ((E' \ 𝓕.biUnion id).card : ℝ) ≤ c from
    h E subset_rfl
  intro E'
  induction E' using Finset.strongInduction with
  | H E' ih =>
    intro hE'
    by_cases hc : (E'.card : ℝ) ≤ c
    · exact ⟨∅, by simp, by simp, by simpa using hc⟩
    · push Not at hc
      obtain ⟨F, hF, hFne, hgood⟩ := hstep E' hE' hc
      obtain ⟨𝓕, h1, h2, h3⟩ :=
        ih (E' \ F) (Finset.sdiff_ssubset hF hFne) (Finset.sdiff_subset.trans hE')
      refine ⟨insert F 𝓕, ?_, ?_, ?_⟩
      · intro G hG
        rcases Finset.mem_insert.1 hG with rfl | hG
        · exact ⟨hF, hgood⟩
        · exact ⟨(h1 G hG).1.trans Finset.sdiff_subset, (h1 G hG).2⟩
      · rw [Finset.coe_insert]
        refine h2.insert fun G hG _ => ?_
        exact Finset.disjoint_of_subset_right (h1 G hG).1 Finset.disjoint_sdiff
      · have : E' \ (insert F 𝓕).biUnion id = (E' \ F) \ 𝓕.biUnion id := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, id, exists_eq_or_imp,
            not_or, and_assoc]
        rw [this]; exact h3

/-- **Markov's inequality for the bad weight** `t ↦ Σ_{F, t ∈ B F} |F|`. -/
theorem measure_weight_ge_le {ν : Measure ℝ} (𝓕 : Finset (Finset (ℤ × ℤ)))
    (B : Finset (ℤ × ℤ) → Set ℝ) (hB : ∀ F ∈ 𝓕, MeasurableSet (B F)) {b : ℝ≥0∞}
    (hνB : ∀ F ∈ 𝓕, ν (B F) ≤ b) {N : ℕ} (hN : ∑ F ∈ 𝓕, F.card ≤ N) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) :
    ν {t | c ≤ ∑ F ∈ 𝓕, (B F).indicator (fun _ => (F.card : ℝ≥0∞)) t} ≤ b * N / c := by
  have hWm : Measurable fun t => ∑ F ∈ 𝓕, (B F).indicator (fun _ => (F.card : ℝ≥0∞)) t :=
    Finset.measurable_sum _ fun F hF => measurable_const.indicator (hB F hF)
  have hint : ∫⁻ t, ∑ F ∈ 𝓕, (B F).indicator (fun _ => (F.card : ℝ≥0∞)) t ∂ν ≤ b * N := by
    rw [lintegral_finsetSum _ fun F hF => measurable_const.indicator (hB F hF)]
    calc ∑ F ∈ 𝓕, ∫⁻ t, (B F).indicator (fun _ => (F.card : ℝ≥0∞)) t ∂ν
        = ∑ F ∈ 𝓕, (F.card : ℝ≥0∞) * ν (B F) :=
          Finset.sum_congr rfl fun F hF => lintegral_indicator_const (hB F hF) _
      _ ≤ ∑ F ∈ 𝓕, (F.card : ℝ≥0∞) * b := Finset.sum_le_sum fun F hF => by gcongr; exact hνB F hF
      _ = b * ((∑ F ∈ 𝓕, F.card : ℕ) : ℝ≥0∞) := by rw [← Finset.sum_mul, mul_comm]; push_cast; rfl
      _ ≤ b * N := by gcongr
  have hM := mul_meas_ge_le_lintegral₀ (μ := ν) hWm.aemeasurable c
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc), mul_comm]
  exact hM.trans hint

theorem ofReal_weight {B : Finset (ℤ × ℤ) → Set ℝ} (𝓕 : Finset (Finset (ℤ × ℤ))) (t : ℝ) :
    ENNReal.ofReal (∑ F ∈ 𝓕, (B F).indicator (fun _ => (F.card : ℝ)) t) =
      ∑ F ∈ 𝓕, (B F).indicator (fun _ => (F.card : ℝ≥0∞)) t := by
  rw [ENNReal.ofReal_sum_of_nonneg fun F _ => Set.indicator_nonneg (fun _ _ => by positivity) _]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : t ∈ B F
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- **The counting step**: a part `G ⊆ E` with small projection lies in the uncovered part, the bad pieces
and a `θ`-fraction of the good pieces. -/
theorem card_le_of_projVol_le {δ θ T t : ℝ} (hθ : 0 ≤ θ) {E G : Finset (ℤ × ℤ)}
    (𝓕 : Finset (Finset (ℤ × ℤ))) (hsub : ∀ F ∈ 𝓕, F ⊆ E)
    (hdisj : (𝓕 : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id) (hG : G ⊆ E) (hT : projVol δ G t ≤ T) :
    (G.card : ℝ) ≤ (E \ 𝓕.biUnion id).card +
      ∑ F ∈ 𝓕, (robustBad δ F θ T).indicator (fun _ => (F.card : ℝ)) t + θ * E.card := by
  classical
  set U := 𝓕.biUnion id
  have h1 : (G.card : ℝ) = (G \ U).card + (G ∩ U).card := by
    rw [← Finset.card_sdiff_add_card_inter G U]; push_cast; ring
  have h2 : ((G \ U).card : ℝ) ≤ (E \ U).card := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff hG le_rfl)
  have h3 : ((G ∩ U).card : ℝ) ≤ ∑ F ∈ 𝓕, ((G ∩ F).card : ℝ) := by
    have hsub' : G ∩ U ⊆ 𝓕.biUnion (fun F => G ∩ F) := by
      intro x hx
      obtain ⟨hxG, hxU⟩ := Finset.mem_inter.1 hx
      obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.1 hxU
      exact Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_inter.2 ⟨hxG, hxF⟩⟩
    have := (Finset.card_le_card hsub').trans Finset.card_biUnion_le
    exact_mod_cast this
  have h4 : ∀ F ∈ 𝓕, ((G ∩ F).card : ℝ) ≤
      (robustBad δ F θ T).indicator (fun _ => (F.card : ℝ)) t + θ * F.card := by
    intro F _
    have hF0 : (0 : ℝ) ≤ θ * F.card := by positivity
    by_cases hb : t ∈ robustBad δ F θ T
    · rw [Set.indicator_of_mem hb]
      have : ((G ∩ F).card : ℝ) ≤ F.card := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      linarith
    · rw [Set.indicator_of_notMem hb, zero_add]
      by_contra hlt
      push Not at hlt
      exact hb ⟨G ∩ F, Finset.inter_subset_right, hlt,
        (projVol_mono Finset.inter_subset_left t).trans hT⟩
  have h6 : ∑ F ∈ 𝓕, (F.card : ℝ) ≤ E.card := by
    have : ∑ F ∈ 𝓕, F.card ≤ E.card :=
      (Finset.card_biUnion hdisj).symm.le.trans
        (Finset.card_le_card (Finset.biUnion_subset.2 fun F hF => hsub F hF))
    exact_mod_cast this
  have h7 := Finset.sum_le_sum h4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h7
  nlinarith

/-- Frostman bounds pass to large subsets. -/
theorem frostman_sub {δ ε ε' β K : ℝ} (hδ : 0 < δ) {E E' : Finset (ℤ × ℤ)} (hE'E : E' ⊆ E)
    (hK0 : 0 ≤ K) (hcard : (E.card : ℝ) ≤ K * E'.card) (hK : K * δ ^ (-ε) ≤ δ ^ (-ε'))
    (hE : ∀ x ∈ cellUnion2 δ E, ∀ r : ℝ, δ ≤ r → volume (cellUnion2 δ E ∩ ball x r) ≤
      ENNReal.ofReal (δ ^ (-ε) * r ^ β) * volume (cellUnion2 δ E)) :
    ∀ x ∈ cellUnion2 δ E', ∀ r : ℝ, δ ≤ r → volume (cellUnion2 δ E' ∩ ball x r) ≤
      ENNReal.ofReal (δ ^ (-ε') * r ^ β) * volume (cellUnion2 δ E') := by
  intro x hx r hr
  have hr0 : 0 ≤ r ^ β := Real.rpow_nonneg (hδ.le.trans hr) _
  have hd : 0 ≤ δ ^ (-ε) := Real.rpow_nonneg hδ.le _
  calc volume (cellUnion2 δ E' ∩ ball x r) ≤ volume (cellUnion2 δ E ∩ ball x r) :=
        measure_mono (inter_subset_inter_left _ (cellUnion2_mono hE'E))
    _ ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ β) * volume (cellUnion2 δ E) :=
        hE x (cellUnion2_mono hE'E hx) r hr
    _ ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ β) * ENNReal.ofReal (K * (δ ^ 2 * E'.card)) := by
        rw [volume_cellUnion2 hδ]
        refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hcard (sq_nonneg δ)]
    _ = ENNReal.ofReal (K * δ ^ (-ε) * r ^ β) * volume (cellUnion2 δ E') := by
        rw [volume_cellUnion2 hδ, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (δ ^ (-ε') * r ^ β) * volume (cellUnion2 δ E') := by gcongr

theorem robustBad_mono_T {δ θ T T' : ℝ} (F : Finset (ℤ × ℤ)) (h : T ≤ T') :
    robustBad δ F θ T ⊆ robustBad δ F θ T' := fun _ ⟨G, hG, hc, hv⟩ => ⟨G, hG, hc, hv.trans h⟩

theorem robustBad_empty (δ θ T : ℝ) : robustBad δ ∅ θ T = ∅ := by
  ext t
  simp only [robustBad, Finset.subset_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨G, rfl, hc, -⟩
  simp at hc

/-- **O'Regan–Shmerkin–Wang, Theorem 1.3** (cell form, linear parametrisation of directions). -/
theorem robust_projection {κ β a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (ha : 0 < a) (ha2 : a ≤ 2) :
    ∃ ε η δ₀ : ℝ, 0 < ε ∧ ε ≤ η ∧ η ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (E : Finset (ℤ × ℤ)) (ν : Measure ℝ) [IsProbabilityMeasure ν],
        (∀ z ∈ cellUnion2 δ E, |z.1| ≤ 1 ∧ |z.2| ≤ 1) → δ ^ 2 * E.card ≤ δ ^ a →
        (∀ x ∈ cellUnion2 δ E, ∀ r : ℝ, δ ≤ r → volume (cellUnion2 δ E ∩ ball x r) ≤
          ENNReal.ofReal (δ ^ (-ε) * r ^ β) * volume (cellUnion2 δ E)) →
        ν (Icc (-1) 1)ᶜ = 0 →
        (∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ κ)) →
        ν (robustBad δ E (δ ^ ε) (δ ^ (-η) * Real.sqrt (δ ^ 2 * E.card))) ≤
          ENNReal.ofReal (δ ^ ε) := by
  classical
  obtain ⟨εP, η, δP, hεP, hεη, hη1, hδP, hδP1, hP⟩ := robust_projection_step hκ hκ1 hβ hβ2 ha ha2
  obtain ⟨δ₁, hδ₁, -, h3⟩ := eventually_le_rpow_neg 3 (show 0 < εP / 4 by positivity)
  refine ⟨εP / 4, η - εP / 4, min δP δ₁, by positivity, by linarith, by linarith,
    lt_min hδP hδ₁, (min_le_left _ _).trans hδP1, ?_⟩
  intro δ hδ hδ₀ E ν _ hbd hEa hE hνI hν
  have hδP' : δ < δP := hδ₀.trans_le (min_le_left _ _)
  have hδ₁' : δ < δ₁ := hδ₀.trans_le (min_le_right _ _)
  have hδ1 : δ ≤ 1 := (hδP'.trans_le hδP1).le
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · rw [robustBad_empty, measure_empty]; exact bot_le
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hEne.card_pos
  set T₀ := δ ^ (-(η - εP / 4)) * Real.sqrt (δ ^ 2 * E.card) with hT₀
  set c := δ ^ (εP / 2) * E.card with hc
  have hc0 : 0 < c := by rw [hc]; exact mul_pos (Real.rpow_pos_of_pos hδ _) hEpos
  -- the exhaustion by Proposition 5.2
  obtain ⟨𝓕, h𝓕, hdisj, hunc⟩ := exists_disjoint_cover (E := E) (c := c)
    (fun F => ν (robustBad δ F (δ ^ εP) T₀) ≤ ENNReal.ofReal (δ ^ εP)) (by
      intro E' hE' hcE'
      have hE'pos : (0 : ℝ) < E'.card := hc0.trans hcE'
      have hE'ne : E'.Nonempty := Finset.card_pos.1 (by exact_mod_cast hE'pos)
      have hcard : (E.card : ℝ) ≤ δ ^ (-(εP / 2)) * E'.card := by
        have e : δ ^ (-(εP / 2)) * c = E.card := by
          rw [hc, ← mul_assoc, ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, one_mul]
        rw [← e]; exact mul_le_mul_of_nonneg_left hcE'.le (Real.rpow_nonneg hδ.le _)
      have hK : δ ^ (-(εP / 2)) * δ ^ (-(εP / 4)) ≤ δ ^ (-εP) := by
        rw [← Real.rpow_add hδ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      have hE'a : δ ^ 2 * E'.card ≤ δ ^ a := by
        refine le_trans ?_ hEa
        gcongr
      have hν' : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (δ ^ (-εP) * r ^ κ) := by
        intro x r hr
        refine (hν x r hr).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)))
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      obtain ⟨F, hFE', hFc, hFbad⟩ := hP δ hδ hδP' E' ν hE'ne
        (fun z hz => hbd z (cellUnion2_mono hE' hz)) hE'a (frostman_sub hδ hE' (Real.rpow_nonneg hδ.le _) hcard hK hE) hνI hν'
      have hFpos : (0 : ℝ) < F.card :=
        lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hδ _) hE'pos) hFc
      refine ⟨F, hFE', Finset.card_pos.1 (by exact_mod_cast hFpos),
        (measure_mono (robustBad_mono_T F ?_)).trans hFbad⟩
      -- `T₀ ≤ δ^{-η} (δ² |E'|)^{1/2}`
      rw [hT₀, show -(η - εP / 4) = -η + εP / 4 by ring, Real.rpow_add hδ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hδ.le _)
      have e : δ ^ (εP / 4) = Real.sqrt (δ ^ (εP / 2)) := by
        rw [sqrt_rpow hδ]; congr 1; ring
      rw [e, ← Real.sqrt_mul (Real.rpow_nonneg hδ.le _)]
      refine Real.sqrt_le_sqrt ?_
      have : δ ^ (εP / 2) * E.card ≤ E'.card := hcE'.le
      nlinarith [sq_nonneg δ, Real.rpow_nonneg hδ.le (εP / 2)])
  -- Markov for the bad weight
  have hsum : ∑ F ∈ 𝓕, F.card ≤ E.card :=
    (Finset.card_biUnion hdisj).symm.le.trans
      (Finset.card_le_card (Finset.biUnion_subset.2 fun F hF => (h𝓕 F hF).1))
  have hM := measure_weight_ge_le 𝓕 (fun F => robustBad δ F (δ ^ εP) T₀)
    (fun F _ => (isClosed_robustBad hδ.le F _ _).measurableSet) (fun F hF => (h𝓕 F hF).2) hsum
    (c := ENNReal.ofReal c) (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hc0)
    ENNReal.ofReal_ne_top
  have h3' : 3 * δ ^ (εP / 2) ≤ δ ^ (εP / 4) := by
    calc 3 * δ ^ (εP / 2) ≤ δ ^ (-(εP / 4)) * δ ^ (εP / 2) := by gcongr; exact h3 δ hδ hδ₁'
      _ = δ ^ (εP / 4) := by rw [← Real.rpow_add hδ]; congr 1; ring
  have hεP2 : δ ^ εP ≤ δ ^ (εP / 2) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  refine (measure_mono ?_).trans (hM.trans ?_)
  · rintro t ⟨G, hGE, hGc, hGv⟩
    have hcount := card_le_of_projVol_le (Real.rpow_nonneg hδ.le εP) 𝓕 (fun F hF => (h𝓕 F hF).1)
      hdisj hGE hGv
    simp only [Set.mem_ofPred_eq]
    rw [← ofReal_weight]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    push Not at hlt
    have : δ ^ εP * E.card ≤ c := by rw [hc]; exact mul_le_mul_of_nonneg_right hεP2 hEpos.le
    have : 3 * c ≤ δ ^ (εP / 4) * E.card := by
      rw [hc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h3' hEpos.le
    linarith
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
      ← ENNReal.ofReal_div_of_pos hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hc0, hc]
    calc δ ^ εP * E.card = δ ^ (εP / 2) * (δ ^ (εP / 2) * E.card) := by
          rw [← mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
      _ ≤ δ ^ (εP / 4) * (δ ^ (εP / 2) * E.card) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

end Kolmogorov.PointToSet
