/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Heavy

/-! # OSW Lemma 2.8, step 4: the tube families `T_x` and the sets `Y_x`

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, proof of Lemma 2.8 (text l. 500–540). At the heavy level `n`
(`Distance/OSWL28Heavy`), write `GH = G ∩ H̄ₙ` and `S_x = GH|ₓ`. For a threshold `b`:

* `oswHeavyIdx`: the heavy tubes at `x`; `oswTx`: those with `ν(U(τ) ∩ S_x) ≥ b`; `oswYx = S_x ∩ ⋃_{T_x} U(τ)`;
* `measure_section_ge`: `(μ × ν)(E) ≥ 2a` gives `μ{x : ν(E|ₓ) ≥ a} ≥ a` (OSW's set `X₀`);
* `measure_sec_le_Yx`: `ν(S_x) ≤ ν(Y_x) + |heavy at x|·b`, so with `card_heavy_le` the set `Y_x` keeps most of `S_x`;
* `measure_Yx_le_card`: `ν(Y_x) ≤ |T_x|·K(8·2⁻ⁿ)^σ` (from (2.9) and (F2));
* `oswTx_chartNonconc`: `T_x` is a two-chart `(2⁻ⁿ, σ, C')`-family as soon as `M K 12^σ ≤ C' b |T_x|`
  (from (2.9), (F5) and the overlap bound `M = oswOverlap C`);
* `measurableSet_oswYset`: `{(x, y) : y ∈ Y_x}` is measurable. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- Markov split: `(μ × ν)(E) ≥ 2a` gives `μ{x : ν(E|ₓ) ≥ a} ≥ a`. -/
theorem measure_section_ge {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (PlanePoint × PlanePoint)} (hE : MeasurableSet E) {a : ℝ≥0∞}
    (h : 2 * a ≤ μ.prod ν E) : a ≤ μ {x | a ≤ ν (Prod.mk x ⁻¹' E)} := by
  set A := {x | a ≤ ν (Prod.mk x ⁻¹' E)}
  have hf : Measurable fun x => ν (Prod.mk x ⁻¹' E) := measurable_measure_prodMk_left hE
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  have hpt : ∀ x, ν (Prod.mk x ⁻¹' E) ≤ A.indicator 1 x + a := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]; exact prob_le_one.trans le_self_add
    · simp only [hx, not_false_eq_true, indicator_of_notMem, zero_add]
      exact (not_le.1 hx).le
  have h1 : μ.prod ν E ≤ μ A + a := by
    rw [Measure.prod_apply hE]
    calc ∫⁻ x, ν (Prod.mk x ⁻¹' E) ∂μ ≤ ∫⁻ x, (A.indicator 1 x + a) ∂μ := lintegral_mono hpt
      _ = μ A + a := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hA, lintegral_const,
          measure_univ, mul_one]
  have hat : a ≠ ⊤ := by
    rintro rfl
    have : (⊤ : ℝ≥0∞) ≤ 1 := by
      calc (⊤ : ℝ≥0∞) = 2 * ⊤ := (ENNReal.mul_top (by norm_num)).symm
        _ ≤ _ := h.trans prob_le_one
    exact absurd this (by simp)
  rw [two_mul] at h
  exact (ENNReal.add_le_add_iff_right hat).1 (h.trans h1)

/-- `G ∩ H̄ₙ`. -/
def oswGH (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h : ℝ) :
    Set (PlanePoint × PlanePoint) :=
  G ∩ oswHeavySet ν G n h

theorem measurableSet_oswGH (ν : Measure PlanePoint) [SFinite ν] {G : Set (PlanePoint × PlanePoint)}
    (hG : MeasurableSet G) (n : ℕ) (h : ℝ) : MeasurableSet (oswGH ν G n h) :=
  hG.inter (measurableSet_oswHeavySet ν hG n h)

open Classical in
/-- The heavy tubes at `x`. -/
noncomputable def oswHeavyIdx (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h : ℝ)
    (x : PlanePoint) : Finset (Bool × (ℤ × ℤ)) :=
  (oswTubeIdx n).filter fun τ => oswHeavy ν G n h x τ

open Classical in
/-- OSW's `T_x`: heavy tubes carrying `ν(U(τ) ∩ S_x) ≥ b`. -/
noncomputable def oswTx (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h b : ℝ)
    (x : PlanePoint) : Finset (Bool × (ℤ × ℤ)) :=
  (oswHeavyIdx ν G n h x).filter fun τ =>
    ENNReal.ofReal b ≤ ν (oswTube n τ ∩ Prod.mk x ⁻¹' oswGH ν G n h)

/-- OSW's `Y_x = S_x ∩ ⋃_{τ ∈ T_x} U(τ)`. -/
def oswYx (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h b : ℝ) (x : PlanePoint) :
    Set PlanePoint :=
  Prod.mk x ⁻¹' oswGH ν G n h ∩ ⋃ τ ∈ oswTx ν G n h b x, oswTube n τ

/-- The pairs `(x, y)` with `y ∈ Y_x`. -/
def oswYset (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h b : ℝ) :
    Set (PlanePoint × PlanePoint) :=
  {p | p.2 ∈ oswYx ν G n h b p.1}

theorem measurableSet_oswYx (ν : Measure PlanePoint) [SFinite ν] {G : Set (PlanePoint × PlanePoint)}
    (hG : MeasurableSet G) (n : ℕ) (h b : ℝ) (x : PlanePoint) : MeasurableSet (oswYx ν G n h b x) :=
  (measurable_prodMk_left (measurableSet_oswGH ν hG n h)).inter
    (Finset.measurableSet_biUnion _ fun τ _ => measurableSet_oswTube n τ)

theorem measurableSet_oswYset (ν : Measure PlanePoint) [SFinite ν] {G : Set (PlanePoint × PlanePoint)}
    (hG : MeasurableSet G) (n : ℕ) (h b : ℝ) : MeasurableSet (oswYset ν G n h b) := by
  classical
  have e : oswYset ν G n h b = oswGH ν G n h ∩ ⋃ τ ∈ oswTubeIdx n,
      {x | oswHeavy ν G n h x τ ∧ ENNReal.ofReal b ≤ ν (oswTube n τ ∩ Prod.mk x ⁻¹' oswGH ν G n h)} ×ˢ
        oswTube n τ := by
    ext ⟨x, y⟩
    simp only [oswYset, oswYx, oswTx, oswHeavyIdx, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion,
      Finset.mem_filter, mem_prod, exists_prop]
    constructor
    · rintro ⟨h1, τ, ⟨⟨hτ, hh⟩, hb⟩, hy⟩; exact ⟨h1, τ, hτ, ⟨hh, hb⟩, hy⟩
    · rintro ⟨h1, τ, hτ, ⟨hh, hb⟩, hy⟩; exact ⟨h1, τ, ⟨⟨hτ, hh⟩, hb⟩, hy⟩
  rw [e]
  have hGH := measurableSet_oswGH ν hG n h
  refine hGH.inter (Finset.measurableSet_biUnion _ fun τ _ => MeasurableSet.prod ?_ (measurableSet_oswTube n τ))
  exact (measurableSet_oswHeavy ν hG n h τ).inter
    (measurableSet_le measurable_const (measurable_measure_inter_section ν hGH (measurableSet_oswTube n τ)))

/-- `ν(S_x) ≤ ν(Y_x) + |heavy at x|·b`: the heavy tubes outside `T_x` carry less than `b` each. -/
theorem measure_sec_le_Yx (ν : Measure PlanePoint) {G : Set (PlanePoint × PlanePoint)} (n : ℕ) (h b : ℝ)
    (x : PlanePoint) :
    ν (Prod.mk x ⁻¹' oswGH ν G n h) ≤
      ν (oswYx ν G n h b x) + (oswHeavyIdx ν G n h x).card * ENNReal.ofReal b := by
  classical
  set S := Prod.mk x ⁻¹' oswGH ν G n h
  set R := oswHeavyIdx ν G n h x \ oswTx ν G n h b x
  have hsub : S ⊆ oswYx ν G n h b x ∪ ⋃ τ ∈ R, oswTube n τ ∩ S := by
    intro y hy
    obtain ⟨τ, hτ, hh, hyτ⟩ := mem_oswHeavySet.1 hy.2
    have hτH : τ ∈ oswHeavyIdx ν G n h x := Finset.mem_filter.2 ⟨hτ, hh⟩
    by_cases hT : τ ∈ oswTx ν G n h b x
    · exact Or.inl ⟨hy, mem_iUnion₂.2 ⟨τ, hT, hyτ⟩⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨τ, Finset.mem_sdiff.2 ⟨hτH, hT⟩, hyτ, hy⟩)
  calc ν S ≤ ν (oswYx ν G n h b x) + ν (⋃ τ ∈ R, oswTube n τ ∩ S) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ν (oswYx ν G n h b x) + ∑ τ ∈ R, ν (oswTube n τ ∩ S) := by
        gcongr; exact measure_biUnion_finset_le _ _
    _ ≤ ν (oswYx ν G n h b x) + ∑ _τ ∈ R, ENNReal.ofReal b := by
        gcongr with τ hτ
        obtain ⟨hτH, hT⟩ := Finset.mem_sdiff.1 hτ
        by_contra hc
        push Not at hc
        exact hT (Finset.mem_filter.2 ⟨hτH, hc.le⟩)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.sdiff_subset

/-- A tube of `T_x` meets `S_x` inside the thin tube of width `8·2⁻ⁿ` through `x`. -/
theorem measure_tube_inter_sec_le {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {σ K : ℝ}
    {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G) {n : ℕ} {h : ℝ} {x : PlanePoint}
    {τ : Bool × (ℤ × ℤ)} (hxτ : x ∈ oswTube n τ) {T : Set PlanePoint} (hT : T ⊆ Prod.mk x ⁻¹' oswGH ν G n h) :
    ν (oswTube n τ ∩ T) ≤ ENNReal.ofReal (K * (8 * FrostmanDyadic.side n) ^ σ) := by
  refine (measure_mono ?_).trans (hG.fwd x (chartDir τ.1 (τ.2.1 * FrostmanDyadic.side n)) (norm_chartDir _ _)
    (8 * FrostmanDyadic.side n) (by have := FrostmanDyadic.side_pos n; positivity))
  rintro y ⟨hyτ, hyT⟩
  exact ⟨oswTube_subset_pinLineTube hxτ hyτ, (hT hyT).1⟩

/-- `ν(Y_x) ≤ |T_x|·K(8·2⁻ⁿ)^σ`. -/
theorem measure_Yx_le_card {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {σ K : ℝ}
    {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G) (n : ℕ) (h b : ℝ) (x : PlanePoint) :
    ν (oswYx ν G n h b x) ≤
      (oswTx ν G n h b x).card * ENNReal.ofReal (K * (8 * FrostmanDyadic.side n) ^ σ) := by
  classical
  have hsub : oswYx ν G n h b x ⊆ ⋃ τ ∈ oswTx ν G n h b x, oswTube n τ ∩ oswYx ν G n h b x := by
    intro y hy
    obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.1 hy.2
    exact mem_iUnion₂.2 ⟨τ, hτ, hyτ, hy⟩
  calc ν (oswYx ν G n h b x) ≤ ∑ τ ∈ oswTx ν G n h b x, ν (oswTube n τ ∩ oswYx ν G n h b x) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _τ ∈ oswTx ν G n h b x, ENNReal.ofReal (K * (8 * FrostmanDyadic.side n) ^ σ) := by
        gcongr with τ hτ
        have hτH := (Finset.mem_filter.1 hτ).1
        exact measure_tube_inter_sec_le hG (Finset.mem_filter.1 hτH).2.1 inter_subset_left
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- The tubes of `T_x` with a given chart and level-`m` ancestor. -/
theorem card_descendants_le_filter (Tx : Finset (Bool × (ℤ × ℤ))) (c : Bool) (m n : ℕ) (Q : ℤ × ℤ) :
    (dyadicDescendants m n (osChart c Tx) Q).card ≤
      (Tx.filter fun τ => τ.1 = c ∧ dyadicAncestor m n τ.2 = Q).card := by
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (s := Tx.filter fun τ => τ.1 = c ∧ dyadicAncestor m n τ.2 = Q) (f := Prod.snd))
  intro T hT
  simp only [dyadicDescendants, osChart, Finset.mem_filter, Finset.mem_image] at hT
  obtain ⟨⟨τ, ⟨hτ, hc⟩, rfl⟩, hQ⟩ := hT
  exact Finset.mem_image.2 ⟨τ, Finset.mem_filter.2 ⟨hτ, hc, hQ⟩, rfl⟩

/-- **`T_x` is a two-chart `(2⁻ⁿ, σ, C')`-family** once `M K 12^σ ≤ C' b |T_x|`. -/
theorem oswTx_chartNonconc {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {s C σ K : ℝ}
    (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G)
    {n : ℕ} (hn : 32 * FrostmanDyadic.side n ≤ 1 / C) {h b C' : ℝ} (hb : 0 < b) {x : PlanePoint} (hx : x ∈ X)
    (hne : (oswTx ν G n h b x).Nonempty) (hσ : 0 ≤ σ) (hC' : 0 ≤ C')
    (hbig : (oswOverlap C : ℝ) * K * 12 ^ σ ≤ C' * b * (oswTx ν G n h b x).card) :
    OSChartNonconc n σ C' (oswTx ν G n h b x) := by
  classical
  refine ⟨hne, hσ, hC', fun c m hm Q => ?_⟩
  set Tx := oswTx ν G n h b x
  set D := Tx.filter fun τ => τ.1 = c ∧ dyadicAncestor m n τ.2 = Q
  refine (Nat.cast_le.2 (card_descendants_le_filter Tx c m n Q)).trans ?_
  change ((D.card : ℕ) : ℝ) ≤ C' * FrostmanDyadic.side m ^ σ * Tx.card
  have hsm := FrostmanDyadic.side_pos m
  have hRHS : 0 ≤ C' * FrostmanDyadic.side m ^ σ * Tx.card := by
    have := Real.rpow_nonneg hsm.le σ; positivity
  rcases D.eq_empty_or_nonempty with hD | ⟨τ₀, hτ₀⟩
  · rw [hD, Finset.card_empty, Nat.cast_zero]; exact hRHS
  have hmem : ∀ τ ∈ D, τ ∈ oswTubeIdx n ∧ x ∈ oswTube n τ ∧
      ENNReal.ofReal b ≤ ν (oswTube n τ ∩ Prod.mk x ⁻¹' oswGH ν G n h) := by
    intro τ hτ
    obtain ⟨hτT, -⟩ := Finset.mem_filter.1 hτ
    obtain ⟨hτH, hbτ⟩ := Finset.mem_filter.1 hτT
    obtain ⟨hτI, hh⟩ := Finset.mem_filter.1 hτH
    exact ⟨hτI, hh.1, hbτ⟩
  obtain ⟨-, hx₀, -⟩ := hmem τ₀ hτ₀
  obtain ⟨hc₀, hQ₀⟩ := (Finset.mem_filter.1 hτ₀).2
  set e₀ := chartDir τ₀.1 (τ₀.2.1 * FrostmanDyadic.side n)
  set P := pinLineTube x e₀ (12 * FrostmanDyadic.side m) ∩ Prod.mk x ⁻¹' G
  have hPm : MeasurableSet P :=
    (measurableSet_pinLineTube _ _ _).inter (measurable_prodMk_left hG.meas)
  have hover := sum_measure_inter_le_of_overlap ν D (oswTube n) (fun τ _ => measurableSet_oswTube n τ) hPm
    (oswOverlap C) (fun y hy => by
      refine le_trans (Finset.card_le_card fun τ hτ => ?_) (card_tubes_pair_le_overlap hS hn hx (hG.sub hy.2).2)
      obtain ⟨hτD, hyτ⟩ := Finset.mem_filter.1 hτ
      obtain ⟨hτI, hxτ, -⟩ := hmem τ hτD
      exact Finset.mem_filter.2 ⟨hτI, hxτ, hyτ⟩)
  have hlow : (D.card : ℝ≥0∞) * ENNReal.ofReal b ≤ ∑ τ ∈ D, ν (oswTube n τ ∩ P) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun τ hτ => (hmem τ hτ).2.2.trans (measure_mono ?_)
    rintro y ⟨hyτ, hyG⟩
    have hτD := (Finset.mem_filter.1 hτ).2
    have hyU : y ∈ oswUnitSq := hS.subY (hG.sub hyG.1).2
    refine ⟨hyτ, oswTube_ancestor_subset hm (hτD.1.trans hc₀.symm) (hτD.2.trans hQ₀.symm) hx₀ ⟨hyτ, hyU⟩, hyG.1⟩
  have hP : ν P ≤ ENNReal.ofReal (K * (12 * FrostmanDyadic.side m) ^ σ) :=
    hG.fwd x e₀ (norm_chartDir _ _) _ (by positivity)
  have h1 : (D.card : ℝ≥0∞) * ENNReal.ofReal b ≤
      (oswOverlap C : ℝ≥0∞) * ENNReal.ofReal (K * (12 * FrostmanDyadic.side m) ^ σ) :=
    hlow.trans (hover.trans (by gcongr))
  have hK0 : 0 ≤ K * (12 * FrostmanDyadic.side m) ^ σ := by
    by_contra hneg; push Not at hneg
    have : ν P ≤ 0 := hP.trans (by rw [ENNReal.ofReal_of_nonpos hneg.le])
    -- then `D` is empty, contradicting `τ₀ ∈ D`
    have h0 : (D.card : ℝ≥0∞) * ENNReal.ofReal b ≤ 0 :=
      hlow.trans (hover.trans (by rw [nonpos_iff_eq_zero.1 this, mul_zero]))
    have hDc : (D.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨τ₀, hτ₀⟩).ne'
    exact (mul_ne_zero hDc (ENNReal.ofReal_pos.2 hb).ne') (nonpos_iff_eq_zero.1 h0)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  -- `|D| b ≤ M K 12^σ 2^{-mσ} ≤ C' b |T_x| 2^{-mσ}`
  have e12 : (12 * FrostmanDyadic.side m) ^ σ = 12 ^ σ * FrostmanDyadic.side m ^ σ :=
    Real.mul_rpow (by norm_num) hsm.le
  rw [e12] at h1
  have hsσ := Real.rpow_nonneg hsm.le σ
  have h2 : (D.card : ℝ) * b ≤ C' * FrostmanDyadic.side m ^ σ * Tx.card * b := by
    calc (D.card : ℝ) * b ≤ (oswOverlap C : ℝ) * (K * (12 ^ σ * FrostmanDyadic.side m ^ σ)) := h1
      _ = (oswOverlap C : ℝ) * K * 12 ^ σ * FrostmanDyadic.side m ^ σ := by ring
      _ ≤ C' * b * Tx.card * FrostmanDyadic.side m ^ σ := mul_le_mul_of_nonneg_right hbig hsσ
      _ = _ := by ring
  exact le_of_mul_le_mul_right h2 hb

end Kolmogorov.PointToSet
