/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWLemma28MeasureSelection

/-! # OSW Lemma 2.8, steps 1–3: the good set, heavy tubes, a heavy level

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, proof of Lemma 2.8 (text l. 430–500), with the chart tubes of
`Distance/OSWChartTubes` as the finite tube family `T^r`.

* `OSWPairSetting`: `μ, ν` live on measurable `X, Y ⊆ [0,1)²` with `‖y − x‖ ≥ 1/C` on `X × Y` and the ball bound
  `C rˢ`;
* `OSWGood`: a measurable `G ⊆ X × Y` with the thin-tube bounds (2.9) and (2.10); `exists_good` builds it, of mass
  `≥ 1 − 2ε`, from thin tubes for `(μ,ν)` and `(ν,μ)`;
* `oswHeavy`, `oswHeavySet`: heavy pairs `(x, τ)` at level `n` (`ν(U(τ) ∩ G|ₓ) ≥ h`) and the union of the rectangles
  `{x heavy} × U(τ)` (OSW's `H̄_r`, without the minimal subfamily `T'_{x,r}`);
* `thin_of_heavy_small`: if the heavy sets carry less than `3ε` then `G \ H̄` gives thin tubes with exponent
  `σ + η` and constant `4K₁` (OSW's claim `(μ × ν)(H̄) ≥ 3ε`);
* `exists_heavy_level`: a level `n ≥ n₀` with `(μ × ν)(G ∩ H̄ₙ) ≥ 2·2^{-nη}`;
* `card_heavy_le`: at most `M/h` heavy tubes at a point of `X`, `M = ⌊18(64C+1)⌋` the overlap from (F3). -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- The standing assumptions of OSW Lemma 2.8, with supports in `[0,1)²`. -/
structure OSWPairSetting (μ ν : Measure PlanePoint) (X Y : Set PlanePoint) (s C : ℝ) : Prop where
  measX : MeasurableSet X
  measY : MeasurableSet Y
  subX : X ⊆ oswUnitSq
  subY : Y ⊆ oswUnitSq
  nullX : μ Xᶜ = 0
  nullY : ν Yᶜ = 0
  sep : ∀ x ∈ X, ∀ y ∈ Y, 1 / C ≤ ‖y - x‖
  frostμ : ∀ z r, 0 < r → μ (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ s)
  frostν : ∀ z r, 0 < r → ν (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ s)
  one_le_C : 1 ≤ C
  s_pos : 0 < s

/-- The pair setting is symmetric in the two measures. -/
theorem OSWPairSetting.symm {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {s C : ℝ}
    (h : OSWPairSetting μ ν X Y s C) : OSWPairSetting ν μ Y X s C :=
  ⟨h.measY, h.measX, h.subY, h.subX, h.nullY, h.nullX,
    fun y hy x hx => by rw [← norm_neg, neg_sub]; exact h.sep x hx y hy, h.frostν, h.frostμ, h.one_le_C, h.s_pos⟩

/-- A good set: (2.9) and (2.10) of OSW on a measurable `G ⊆ X × Y`. -/
structure OSWGood (μ ν : Measure PlanePoint) (X Y : Set PlanePoint) (σ K : ℝ) (G : Set (PlanePoint × PlanePoint)) :
    Prop where
  meas : MeasurableSet G
  sub : G ⊆ X ×ˢ Y
  fwd : ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
    ν (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (K * r ^ σ)
  bwd : ∀ y e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
    μ (pinLineTube y e r ∩ (fun x => (x, y)) ⁻¹' G) ≤ ENNReal.ofReal (K * r ^ σ)

theorem prob_compl_le_of_ge {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ]
    {A : Set α} (hA : MeasurableSet A) {c : ℝ} (hc : ENNReal.ofReal (1 - c) ≤ ρ A) :
    ρ Aᶜ ≤ ENNReal.ofReal c := by
  rw [prob_compl_eq_one_sub hA]
  refine tsub_le_iff_right.2 ?_
  rcases le_or_gt 0 c with h0 | h0
  · rcases le_or_gt c 1 with h | h
    · calc (1 : ℝ≥0∞) = ENNReal.ofReal c + ENNReal.ofReal (1 - c) := by
            rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
        _ ≤ _ := add_le_add_right hc _
    · calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal c := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h.le
        _ ≤ _ := le_self_add
  · exfalso
    have : (1 : ℝ≥0∞) < ENNReal.ofReal (1 - c) := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    exact absurd (this.trans_le (hc.trans prob_le_one)) (lt_irrefl _)

/-- **Step 1.** Thin tubes for `(μ,ν)` and `(ν,μ)` give a good set of mass `≥ 1 − 2ε`. -/
theorem exists_good {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : Set PlanePoint} {s C σ K ε : ℝ} (hS : OSWPairSetting μ ν X Y s C) (hε : 0 ≤ ε)
    (h₁ : OSWThin μ ν σ K (1 - ε)) (h₂ : OSWThin ν μ σ K (1 - ε)) :
    ∃ G, OSWGood μ ν X Y σ K G ∧ ENNReal.ofReal (1 - 2 * ε) ≤ μ.prod ν G := by
  obtain ⟨G₁, hG₁, hm₁, hb₁⟩ := h₁
  obtain ⟨G₂, hG₂, hm₂, hb₂⟩ := h₂
  have hsw : MeasurableSet (Prod.swap ⁻¹' G₂ : Set (PlanePoint × PlanePoint)) := measurable_swap hG₂
  have hXY : MeasurableSet (X ×ˢ Y) := hS.measX.prod hS.measY
  refine ⟨G₁ ∩ Prod.swap ⁻¹' G₂ ∩ X ×ˢ Y, ⟨(hG₁.inter hsw).inter hXY, inter_subset_right, ?_, ?_⟩, ?_⟩
  · intro x e he r hr
    refine (measure_mono ?_).trans (hb₁ x e he r hr)
    exact inter_subset_inter_right _ (preimage_mono (inter_subset_left.trans inter_subset_left))
  · intro y e he r hr
    refine (measure_mono ?_).trans (hb₂ y e he r hr)
    refine inter_subset_inter_right _ fun x hx => ?_
    exact hx.1.2
  · -- complements
    have c₁ : μ.prod ν G₁ᶜ ≤ ENNReal.ofReal ε := prob_compl_le_of_ge hG₁ hm₁
    have c₂ : μ.prod ν (Prod.swap ⁻¹' G₂)ᶜ ≤ ENNReal.ofReal ε := by
      have e : (Prod.swap ⁻¹' G₂ : Set (PlanePoint × PlanePoint))ᶜ = Prod.swap ⁻¹' G₂ᶜ := preimage_compl.symm
      rw [e, ← Measure.map_apply measurable_swap hG₂.compl, Measure.prod_swap]
      exact prob_compl_le_of_ge hG₂ hm₂
    have c₃ : μ.prod ν (X ×ˢ Y)ᶜ = 0 := by
      rw [compl_prod_eq_union]
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hS.nullX, zero_mul]
      · rw [Measure.prod_prod, hS.nullY, mul_zero]
    have hm : MeasurableSet (G₁ ∩ Prod.swap ⁻¹' G₂ ∩ X ×ˢ Y) := (hG₁.inter hsw).inter hXY
    have hc : μ.prod ν (G₁ ∩ Prod.swap ⁻¹' G₂ ∩ X ×ˢ Y)ᶜ ≤ ENNReal.ofReal (2 * ε) := by
      rw [compl_inter, compl_inter]
      calc μ.prod ν ((G₁ᶜ ∪ (Prod.swap ⁻¹' G₂)ᶜ) ∪ (X ×ˢ Y)ᶜ)
          ≤ μ.prod ν (G₁ᶜ ∪ (Prod.swap ⁻¹' G₂)ᶜ) + μ.prod ν (X ×ˢ Y)ᶜ := measure_union_le _ _
        _ ≤ (μ.prod ν G₁ᶜ + μ.prod ν (Prod.swap ⁻¹' G₂)ᶜ) + 0 := by
            rw [c₃, add_zero, add_zero]; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by rw [add_zero]; exact add_le_add c₁ c₂
        _ = ENNReal.ofReal (2 * ε) := by
            rcases le_or_gt 0 ε with h | h
            · rw [← ENNReal.ofReal_add h h, two_mul]
            · rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.ofReal_of_nonpos (by linarith), add_zero]
    rw [prob_compl_eq_one_sub hm] at hc
    rcases le_or_gt (2 * ε) 1 with h | h
    · rw [ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 2 * ε), ENNReal.ofReal_one]
      exact tsub_le_iff_right.2 (by rw [add_comm]; exact tsub_le_iff_right.1 hc)
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le

/-! ### Heavy tubes -/

/-- `τ` is heavy at `x` (level `n`, threshold `h`): `x ∈ U(τ)` and `ν(U(τ) ∩ G|ₓ) ≥ h`. -/
def oswHeavy (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h : ℝ) (x : PlanePoint)
    (τ : Bool × (ℤ × ℤ)) : Prop :=
  x ∈ oswTube n τ ∧ ENNReal.ofReal h ≤ ν (oswTube n τ ∩ Prod.mk x ⁻¹' G)

/-- OSW's `H̄_r`: the union of the rectangles `{x : τ heavy at x} × U(τ)`. -/
def oswHeavySet (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h : ℝ) :
    Set (PlanePoint × PlanePoint) :=
  ⋃ τ ∈ oswTubeIdx n, {x | oswHeavy ν G n h x τ} ×ˢ oswTube n τ

theorem measurable_measure_inter_section (ν : Measure PlanePoint) [SFinite ν] {G : Set (PlanePoint × PlanePoint)}
    (hG : MeasurableSet G) {U : Set PlanePoint} (hU : MeasurableSet U) :
    Measurable fun x => ν (U ∩ Prod.mk x ⁻¹' G) := by
  have := measurable_measure_prodMk_left (ν := ν) (hG.inter (MeasurableSet.univ.prod hU))
  convert this using 1
  funext x
  congr 1; ext y; simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and]; tauto

theorem measurableSet_oswHeavy (ν : Measure PlanePoint) [SFinite ν] {G : Set (PlanePoint × PlanePoint)}
    (hG : MeasurableSet G) (n : ℕ) (h : ℝ) (τ : Bool × (ℤ × ℤ)) :
    MeasurableSet {x | oswHeavy ν G n h x τ} :=
  (measurableSet_oswTube n τ).inter
    (measurableSet_le measurable_const (measurable_measure_inter_section ν hG (measurableSet_oswTube n τ)))

theorem measurableSet_oswHeavySet (ν : Measure PlanePoint) [SFinite ν] {G : Set (PlanePoint × PlanePoint)}
    (hG : MeasurableSet G) (n : ℕ) (h : ℝ) : MeasurableSet (oswHeavySet ν G n h) :=
  Finset.measurableSet_biUnion _ fun τ _ =>
    (measurableSet_oswHeavy ν hG n h τ).prod (measurableSet_oswTube n τ)

/-- The section of the heavy set at `x` is the union of the heavy tubes at `x`. -/
theorem mem_oswHeavySet {ν : Measure PlanePoint} {G : Set (PlanePoint × PlanePoint)} {n : ℕ} {h : ℝ}
    {x y : PlanePoint} : (x, y) ∈ oswHeavySet ν G n h ↔
      ∃ τ ∈ oswTubeIdx n, oswHeavy ν G n h x τ ∧ y ∈ oswTube n τ := by
  simp only [oswHeavySet, mem_iUnion, mem_prod, mem_ofPred_eq, exists_prop]

/-- A dyadic level with `r ≤ 2⁻ⁿ < 2r`, for `0 < r < 1`. -/
theorem exists_side_window {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ n : ℕ, r ≤ FrostmanDyadic.side n ∧ FrostmanDyadic.side n ≤ 2 * r := by
  obtain ⟨j, hj1, hj2⟩ := exists_two_pow_window (u := 1 / r) (by rw [lt_div_iff₀ hr0]; linarith)
  have hj0 : j ≠ 0 := by
    rintro rfl; rw [pow_zero, div_le_iff₀ hr0] at hj1; linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine ⟨n, ?_, ?_⟩
  · have := osSide_mul_two_pow n
    rw [pow_succ] at hj2
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have : (2 : ℝ) ^ n < 1 / r := by linarith
    rw [lt_div_iff₀ hr0] at this
    have e : FrostmanDyadic.side n = 1 / 2 ^ n := by rw [eq_div_iff h2n.ne']; exact osSide_mul_two_pow n
    rw [e, le_div_iff₀ h2n]; linarith
  · have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have e : FrostmanDyadic.side n = 1 / 2 ^ n := by rw [eq_div_iff h2n.ne']; exact osSide_mul_two_pow n
    rw [div_le_iff₀ hr0, pow_succ] at hj1
    rw [e, div_le_iff₀ h2n]; linarith

/-- **Step 2.** If the heavy sets (threshold `K₁ 2^{-n(σ+η)}`) carry less than `3ε`, then `G \ H̄` gives
`(σ + η, 4K₁, 1 − 5ε)`-thin tubes. -/
theorem thin_of_heavy_small {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : Set PlanePoint} {s C σ K ε η K₁ : ℝ} (hS : OSWPairSetting μ ν X Y s C)
    {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G)
    (hGm : ENNReal.ofReal (1 - 2 * ε) ≤ μ.prod ν G) (hε0 : 0 ≤ ε) (hε5 : ε ≤ 1 / 5) (hK₁ : 1 ≤ K₁) (hση : 0 ≤ σ + η) (hση2 : σ + η ≤ 2)
    (hsmall : μ.prod ν (⋃ n, oswHeavySet ν G n (K₁ * FrostmanDyadic.side n ^ (σ + η))) <
      ENNReal.ofReal (3 * ε)) :
    OSWThin μ ν (σ + η) (4 * K₁) (1 - 5 * ε) := by
  set H := ⋃ n, oswHeavySet ν G n (K₁ * FrostmanDyadic.side n ^ (σ + η)) with hHdef
  have hHm : MeasurableSet H := MeasurableSet.iUnion fun n => measurableSet_oswHeavySet ν hG.meas n _
  refine ⟨G \ H, hG.meas.diff hHm, ?_, fun x e he r hr => ?_⟩
  · -- mass
    have h1 : μ.prod ν G ≤ μ.prod ν (G \ H) + μ.prod ν H := by
      calc μ.prod ν G ≤ μ.prod ν ((G \ H) ∪ H) := measure_mono (by intro p hp; by_cases h : p ∈ H <;> simp [hp, h])
        _ ≤ _ := measure_union_le _ _
    by_contra hcon
    push Not at hcon
    have h2 : μ.prod ν G < ENNReal.ofReal (1 - 5 * ε) + ENNReal.ofReal (3 * ε) :=
      h1.trans_lt (ENNReal.add_lt_add hcon hsmall)
    have h3 : ENNReal.ofReal (1 - 5 * ε) + ENNReal.ofReal (3 * ε) ≤ ENNReal.ofReal (1 - 2 * ε) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; exact ENNReal.ofReal_le_ofReal (by linarith)
    exact absurd (hGm.trans_lt (h2.trans_le h3)) (lt_irrefl _)
  · -- the fibre bound
    have hK0 : 0 ≤ 4 * K₁ * r ^ (σ + η) := by have := Real.rpow_nonneg hr.le (σ + η); positivity
    by_cases hx : x ∈ X
    swap
    · have : pinLineTube x e r ∩ Prod.mk x ⁻¹' (G \ H) = ∅ := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_sdiff, mem_empty_iff_false, iff_false, not_and]
        intro _ hy _; exact hx (hG.sub hy).1
      rw [this, measure_empty]; exact zero_le
    rcases le_or_gt 1 r with hr1 | hr1
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
      have : 1 ≤ r ^ (σ + η) := Real.one_le_rpow hr1 hση
      nlinarith
    obtain ⟨n, hn1, hn2⟩ := exists_side_window hr hr1
    obtain ⟨τ, hτ, hxτ, hcov⟩ := exists_oswTube_cover (hS.subX hx) he hn1
    have hsub : pinLineTube x e r ∩ Prod.mk x ⁻¹' (G \ H) ⊆ (oswTube n τ ∩ Prod.mk x ⁻¹' G) \ Prod.mk x ⁻¹' H := by
      rintro y ⟨hy, hyG, hyH⟩
      exact ⟨⟨hcov ⟨hy, hS.subY (hG.sub hyG).2⟩, hyG⟩, hyH⟩
    by_cases hheavy : oswHeavy ν G n (K₁ * FrostmanDyadic.side n ^ (σ + η)) x τ
    · have : (oswTube n τ ∩ Prod.mk x ⁻¹' G) \ Prod.mk x ⁻¹' H = ∅ :=
        subset_empty_iff.1 fun y hy => hy.2 (mem_iUnion.2 ⟨n, mem_oswHeavySet.2 ⟨τ, hτ, hheavy, hy.1.1⟩⟩)
      rw [this] at hsub; rw [subset_empty_iff.1 hsub, measure_empty]; exact zero_le
    · have hlt : ν (oswTube n τ ∩ Prod.mk x ⁻¹' G) < ENNReal.ofReal (K₁ * FrostmanDyadic.side n ^ (σ + η)) := by
        by_contra h; push Not at h; exact hheavy ⟨hxτ, h⟩
      refine (measure_mono (hsub.trans sdiff_subset)).trans (hlt.le.trans (ENNReal.ofReal_le_ofReal ?_))
      have h1 : FrostmanDyadic.side n ^ (σ + η) ≤ (2 * r) ^ (σ + η) :=
        Real.rpow_le_rpow (FrostmanDyadic.side_pos n).le hn2 hση
      have h2 : (2 * r) ^ (σ + η) ≤ 4 * r ^ (σ + η) := by
        rw [Real.mul_rpow (by norm_num) hr.le]
        have : (2 : ℝ) ^ (σ + η) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hση2
        have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        have := Real.rpow_nonneg hr.le (σ + η)
        nlinarith
      calc K₁ * FrostmanDyadic.side n ^ (σ + η) ≤ K₁ * (4 * r ^ (σ + η)) := by gcongr; linarith
        _ = 4 * K₁ * r ^ (σ + η) := by ring

/-- `2^{-nη} = q^n` with `q = 2^{-η}`. -/
theorem side_rpow_eq_pow (n : ℕ) (η : ℝ) :
    FrostmanDyadic.side n ^ η = ((1 / 2 : ℝ) ^ η) ^ n := by
  rw [FrostmanDyadic.side, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- The tail `Σ_{n ≥ n₀} 2·2^{-nη} = 2 q^{n₀}/(1 − q)`, `q = 2^{-η}`. -/
theorem tsum_tail_le {η : ℝ} (hη : 0 < η) (n₀ : ℕ) :
    ∑' n, (if n₀ ≤ n then ENNReal.ofReal (2 * FrostmanDyadic.side n ^ η) else 0) =
      ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ η) ^ n₀ / (1 - (1 / 2 : ℝ) ^ η)) := by
  set q : ℝ := (1 / 2 : ℝ) ^ η with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη
  have hinj : Function.Injective (fun k : ℕ => k + n₀) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq]
  · have e : ∀ k : ℕ, (if n₀ ≤ k + n₀ then ENNReal.ofReal (2 * FrostmanDyadic.side (k + n₀) ^ η) else 0) =
        ENNReal.ofReal (2 * q ^ n₀) * ENNReal.ofReal q ^ k := by
      intro k
      rw [ite_eq_left (Nat.le_add_left _ _), side_rpow_eq_pow, ← ENNReal.ofReal_pow hq0,
        ← ENNReal.ofReal_mul (by positivity), pow_add]
      ring_nf
      rfl
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ hq0, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
  · intro n hn
    by_cases h : n₀ ≤ n
    · exact ⟨n - n₀, by simp only; omega⟩
    · exact absurd (by simp [h]) hn

/-- **Step 3.** If the heavy sets carry at least `3ε`, there are no heavy tubes at levels `n < n₀` and the tail
`Σ_{n≥n₀} 2·2^{-nη}` is below `ε`, then some level `n ≥ n₀` has `(μ × ν)(G ∩ H̄ₙ) ≥ 2·2^{-nη}`. -/
theorem exists_heavy_level {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (PlanePoint × PlanePoint)} (hGmeas : MeasurableSet G) {ε η : ℝ} (hε0 : 0 ≤ ε)
    (hGm : ENNReal.ofReal (1 - 2 * ε) ≤ μ.prod ν G) (h : ℕ → ℝ)
    (hbig : ENNReal.ofReal (3 * ε) ≤ μ.prod ν (⋃ n, oswHeavySet ν G n (h n))) {n₀ : ℕ}
    (hlow : ∀ n < n₀, 1 < h n)
    (htail : ∑' n, (if n₀ ≤ n then ENNReal.ofReal (2 * FrostmanDyadic.side n ^ η) else 0) < ENNReal.ofReal ε) :
    ∃ n, n₀ ≤ n ∧ ENNReal.ofReal (2 * FrostmanDyadic.side n ^ η) ≤ μ.prod ν (G ∩ oswHeavySet ν G n (h n)) := by
  set H := ⋃ n, oswHeavySet ν G n (h n)
  have hGc : μ.prod ν Gᶜ ≤ ENNReal.ofReal (2 * ε) := prob_compl_le_of_ge hGmeas hGm
  have hA : ENNReal.ofReal ε ≤ μ.prod ν (G ∩ H) := by
    have h1 : μ.prod ν H ≤ μ.prod ν (G ∩ H) + μ.prod ν Gᶜ := by
      calc μ.prod ν H ≤ μ.prod ν ((G ∩ H) ∪ Gᶜ) :=
            measure_mono fun p hp => by by_cases hg : p ∈ G <;> simp [hg, hp]
        _ ≤ _ := measure_union_le _ _
    have h2 : ENNReal.ofReal ε + ENNReal.ofReal (2 * ε) ≤ μ.prod ν (G ∩ H) + ENNReal.ofReal (2 * ε) := by
      rw [← ENNReal.ofReal_add hε0 (by linarith), show ε + 2 * ε = 3 * ε by ring]
      exact hbig.trans (h1.trans (by gcongr))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
  have hsub : G ∩ H ⊆ ⋃ n, ⋃ (_ : n₀ ≤ n), G ∩ oswHeavySet ν G n (h n) := by
    rintro ⟨x, y⟩ ⟨hg, hH⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hH
    refine mem_iUnion₂.2 ⟨n, ?_, hg, hn⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨τ, -, ⟨-, hh⟩, -⟩ := mem_oswHeavySet.1 hn
    have : ENNReal.ofReal (h n) ≤ 1 := hh.trans prob_le_one
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
    linarith [hlow n hlt]
  exact exists_level_ge (μ.prod ν) _ hA hsub _ htail

/-! ### Overlap and the number of heavy tubes -/

/-- The overlap bound `⌊18(64C+1)⌋` of (F3) at distance `1/C`. -/
noncomputable def oswOverlap (C : ℝ) : ℕ := ⌊18 * (64 * C + 1)⌋₊

open Classical in
theorem card_tubes_pair_le_overlap {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {s C : ℝ}
    (hS : OSWPairSetting μ ν X Y s C) {n : ℕ} (hn : 32 * FrostmanDyadic.side n ≤ 1 / C)
    {x y : PlanePoint} (hx : x ∈ X) (hy : y ∈ Y) :
    ((oswTubeIdx n).filter fun τ => x ∈ oswTube n τ ∧ y ∈ oswTube n τ).card ≤ oswOverlap C := by
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hS.one_le_C
  have h := card_oswTube_pair_le hn (hS.sep x hx y hy)
  rw [div_div_eq_mul_div, div_one] at h
  exact Nat.le_floor h

open Classical in
/-- At a point of `X` at most `M/h` tubes are heavy with threshold `h > 0` (`M = oswOverlap C`). -/
theorem card_heavy_le {μ ν : Measure PlanePoint} [IsProbabilityMeasure ν] {X Y : Set PlanePoint} {s C σ K : ℝ}
    (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G)
    {n : ℕ} (hn : 32 * FrostmanDyadic.side n ≤ 1 / C) {h : ℝ} {x : PlanePoint} (hx : x ∈ X) :
    (((oswTubeIdx n).filter fun τ => oswHeavy ν G n h x τ).card : ℝ) * h ≤ oswOverlap C := by
  set I := (oswTubeIdx n).filter fun τ => oswHeavy ν G n h x τ
  have hSm : MeasurableSet (Prod.mk x ⁻¹' G) := measurable_prodMk_left hG.meas
  have hover := sum_measure_inter_le_of_overlap ν I (oswTube n) (fun τ _ => measurableSet_oswTube n τ) hSm
    (oswOverlap C) (fun y hy => by
      refine le_trans (Finset.card_le_card fun τ hτ => ?_) (card_tubes_pair_le_overlap hS hn hx (hG.sub hy).2)
      obtain ⟨hτI, hyτ⟩ := Finset.mem_filter.1 hτ
      obtain ⟨hτ0, hxτ, -⟩ := Finset.mem_filter.1 hτI
      exact Finset.mem_filter.2 ⟨hτ0, hxτ, hyτ⟩)
  have hlow : (I.card : ℝ≥0∞) * ENNReal.ofReal h ≤ ∑ τ ∈ I, ν (oswTube n τ ∩ Prod.mk x ⁻¹' G) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun τ hτ => (Finset.mem_filter.1 hτ).2.2
  have h1 := hlow.trans (hover.trans (mul_le_of_le_one_right zero_le prob_le_one))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h1
  exact h1

end Kolmogorov.PointToSet
