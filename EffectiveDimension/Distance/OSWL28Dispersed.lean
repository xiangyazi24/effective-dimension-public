/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Tx
import EffectiveDimension.Geometry.OSWThm27Unif
import EffectiveDimension.Geometry.OSInductionFine

/-! # OSW Lemma 2.8, the dispersed case: few tubes carry well-separated mass

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, proof of Lemma 2.8 (text l. 540–575). A tube `τ ∈ T_x` is
*concentrated* at scale `w` if a quarter of `ν(U(τ) ∩ Y_x)` lies in one ball `B(w q, 4w)`, `q ∈ ℤ²`.

* `oswGridPt`, `oswConcAt`: the grid points `w q` and concentration;
* `slab_subset_ball`: a slab `{k w ≤ ch₀ < (k+1) w}` of a tube inside `[0,1)²` lies in one grid ball `B(w q, 4w)`
  once `8·2⁻ⁿ ≤ w`;
* `exists_split_of_not_conc`: a non-concentrated tube splits `U(τ) ∩ Y_x` into two parts, each with a quarter of the
  mass, at distance `≥ w` (slab pigeonhole `exists_slab_split`);
* `card_le_of_split`: tubes carrying two `w`-separated parts of mass `≥ β` number at most `18(64/w+1)/β²`
  (overlap (F3) in `ν × ν`);
* `card_not_conc_le`: the bound for non-concentrated tubes chosen at arbitrary points. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- The grid point `w q`. -/
noncomputable def oswGridPt (w : ℝ) (q : ℤ × ℤ) : PlanePoint := !₂[w * q.1, w * q.2]

/-- `τ` is concentrated at `x` (scale `w`): a quarter of `ν(U(τ) ∩ Y_x)` lies in one ball `B(w q, 4w)`. -/
def oswConcAt (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h b w : ℝ) (x : PlanePoint)
    (τ : Bool × (ℤ × ℤ)) : Prop :=
  ∃ q : ℤ × ℤ, ν (oswTube n τ ∩ oswYx ν G n h b x) ≤
    4 * ν (oswTube n τ ∩ oswYx ν G n h b x ∩ Metric.ball (oswGridPt w q) (4 * w))

theorem abs_oswCh0_le (c : Bool) (u : PlanePoint) : |oswCh0 c u| ≤ ‖u‖ := by
  have h := oswCh_norm_sq c u
  have h2 : |oswCh0 c u| ^ 2 ≤ ‖u‖ ^ 2 := by rw [sq_abs, h]; nlinarith [sq_nonneg (oswCh1 c u)]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) (by norm_num)).1 h2

theorem norm_lt_of_sq_lt {u : PlanePoint} {r : ℝ} (hr : 0 ≤ r) (h : ‖u‖ ^ 2 < r ^ 2) : ‖u‖ < r :=
  (pow_lt_pow_iff_left₀ (norm_nonneg _) hr (by norm_num)).1 h

/-- A slab of a tube inside `[0,1)²` lies in one grid ball. -/
theorem slab_subset_ball {n : ℕ} {τ : Bool × (ℤ × ℤ)} (hτ : τ ∈ oswTubeIdx n) {w : ℝ} (hw : 0 < w)
    (hw8 : 8 * FrostmanDyadic.side n ≤ w) (k : ℕ) :
    ∃ q : ℤ × ℤ, oswTube n τ ∩ oswUnitSq ∩ oswCh0 τ.1 ⁻¹' Ico (k * w) ((k + 1) * w) ⊆
      Metric.ball (oswGridPt w q) (4 * w) := by
  set T := oswTube n τ ∩ oswUnitSq ∩ oswCh0 τ.1 ⁻¹' Ico (k * w) ((k + 1) * w)
  rcases T.eq_empty_or_nonempty with hT | ⟨y₀, hy₀⟩
  · exact ⟨0, hT ▸ empty_subset _⟩
  obtain ⟨c, a, b⟩ := τ
  simp only [oswTubeIdx, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and] at hτ
  obtain ⟨⟨ha1, ha2⟩, _⟩ := hτ
  set δ := FrostmanDyadic.side n with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hδN : δ * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have hα : |(a : ℝ) * δ| ≤ 1 := by
    have h1 : ((-(2 : ℤ) ^ n : ℤ) : ℝ) ≤ a := by exact_mod_cast ha1
    have h2 : (a : ℝ) < ((2 ^ n : ℤ) : ℝ) := by exact_mod_cast ha2
    push_cast at h1 h2
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨(⌊y₀.ofLp 0 / w⌋, ⌊y₀.ofLp 1 / w⌋), fun y hy => ?_⟩
  -- the grid point is within `√2 w < 1.5 w` of `y₀`
  have hg : ‖y₀ - oswGridPt w (⌊y₀.ofLp 0 / w⌋, ⌊y₀.ofLp 1 / w⌋)‖ < 3 / 2 * w := by
    refine norm_lt_of_sq_lt (by positivity) ?_
    rw [plane_norm_sq]
    have hc : ∀ t : ℝ, 0 ≤ t - w * ⌊t / w⌋ ∧ t - w * ⌊t / w⌋ < w := by
      intro t
      have h1 := Int.floor_le (t / w)
      have h2 := Int.lt_floor_add_one (t / w)
      rw [le_div_iff₀ hw] at h1
      rw [div_lt_iff₀ hw] at h2
      constructor <;> nlinarith
    obtain ⟨h00, h01⟩ := hc (y₀.ofLp 0)
    obtain ⟨h10, h11⟩ := hc (y₀.ofLp 1)
    simp only [oswGridPt, PiLp.sub_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  -- `y` is within `√5 w < 2.25 w` of `y₀`
  have hyy : ‖y - y₀‖ < 9 / 4 * w := by
    refine norm_lt_of_sq_lt (by positivity) ?_
    rw [oswCh_norm_sq c, oswCh0_sub, oswCh1_sub]
    obtain ⟨⟨hyτ, -⟩, hy0⟩ := hy
    obtain ⟨⟨hy₀τ, -⟩, hy₀0⟩ := hy₀
    have s1 : |oswCh1 c y - a * δ * oswCh0 c y - b * δ| < 4 * δ := hyτ
    have s2 : |oswCh1 c y₀ - a * δ * oswCh0 c y₀ - b * δ| < 4 * δ := hy₀τ
    have d0 : |oswCh0 c y - oswCh0 c y₀| < w := by
      simp only [mem_preimage, mem_Ico] at hy0 hy₀0
      rw [abs_lt]; constructor <;> nlinarith
    have d1 : |oswCh1 c y - oswCh1 c y₀| < 2 * w := by
      have e : oswCh1 c y - oswCh1 c y₀ = (oswCh1 c y - a * δ * oswCh0 c y - b * δ) -
          (oswCh1 c y₀ - a * δ * oswCh0 c y₀ - b * δ) + a * δ * (oswCh0 c y - oswCh0 c y₀) := by ring
      rw [e]
      have t3 : |(a : ℝ) * δ * (oswCh0 c y - oswCh0 c y₀)| ≤ w := by
        rw [abs_mul]
        calc |(a : ℝ) * δ| * |oswCh0 c y - oswCh0 c y₀| ≤ 1 * w :=
              mul_le_mul hα d0.le (abs_nonneg _) zero_le_one
          _ = w := one_mul w
      calc |_ - _ + _| ≤ |(oswCh1 c y - a * δ * oswCh0 c y - b * δ) -
            (oswCh1 c y₀ - a * δ * oswCh0 c y₀ - b * δ)| + |(a : ℝ) * δ * (oswCh0 c y - oswCh0 c y₀)| :=
            abs_add_le _ _
        _ ≤ (|oswCh1 c y - a * δ * oswCh0 c y - b * δ| + |oswCh1 c y₀ - a * δ * oswCh0 c y₀ - b * δ|) + w :=
            add_le_add (abs_sub _ _) t3
        _ < 2 * w := by linarith
    have q0 := sq_lt_sq' (abs_lt.1 d0).1 (abs_lt.1 d0).2
    have q1 := sq_lt_sq' (abs_lt.1 d1).1 (abs_lt.1 d1).2
    nlinarith
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖y - oswGridPt w _‖ = ‖(y - y₀) + (y₀ - oswGridPt w (⌊y₀.ofLp 0 / w⌋, ⌊y₀.ofLp 1 / w⌋))‖ := by
        congr 1; abel
    _ ≤ ‖y - y₀‖ + ‖y₀ - oswGridPt w _‖ := norm_add_le _ _
    _ < 4 * w := by linarith

/-- `U(τ) ∩ S_x ⊆ U(τ) ∩ Y_x` for `τ ∈ T_x`. -/
theorem tube_inter_sec_subset_Yx {ν : Measure PlanePoint} {G : Set (PlanePoint × PlanePoint)} {n : ℕ}
    {h b : ℝ} {x : PlanePoint} {τ : Bool × (ℤ × ℤ)} (hτ : τ ∈ oswTx ν G n h b x) :
    oswTube n τ ∩ Prod.mk x ⁻¹' oswGH ν G n h ⊆ oswTube n τ ∩ oswYx ν G n h b x :=
  fun _ hy => ⟨hy.1, hy.2, mem_iUnion₂.2 ⟨τ, hτ, hy.1⟩⟩

/-- **The split.** A non-concentrated tube of `T_x` carries two parts of `U(τ) ∩ Y_x`, each of mass at least
`b/4`, at distance at least `w`. -/
theorem exists_split_of_not_conc {μ ν : Measure PlanePoint} [IsFiniteMeasure ν] {X Y : Set PlanePoint}
    {s C σ K : ℝ} (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)}
    (hG : OSWGood μ ν X Y σ K G) {n : ℕ} {h b w : ℝ} (hw : 0 < w)
    (hw8 : 8 * FrostmanDyadic.side n ≤ w) {x : PlanePoint} {τ : Bool × (ℤ × ℤ)} (hτ : τ ∈ oswTx ν G n h b x)
    (hnc : ¬ oswConcAt ν G n h b w x τ) :
    ∃ Y₁ Y₂ : Set PlanePoint, MeasurableSet Y₁ ∧ MeasurableSet Y₂ ∧ Y₁ ⊆ oswTube n τ ∧ Y₂ ⊆ oswTube n τ ∧
      ENNReal.ofReal (b / 4) ≤ ν Y₁ ∧ ENNReal.ofReal (b / 4) ≤ ν Y₂ ∧
      ∀ y₁ ∈ Y₁, ∀ y₂ ∈ Y₂, w ≤ ‖y₂ - y₁‖ := by
  classical
  have hτI : τ ∈ oswTubeIdx n := (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).1
  set S := oswTube n τ ∩ oswYx ν G n h b x
  have hSm : MeasurableSet S := (measurableSet_oswTube n τ).inter (measurableSet_oswYx ν hG.meas n h b x)
  have hSU : S ⊆ oswUnitSq := fun y hy => hS.subY (hG.sub hy.2.1.1).2
  have hslab : ∀ k : ℕ, 4 * ν.real (S ∩ oswCh0 τ.1 ⁻¹' Ico (k * w) ((k + 1) * w)) < ν.real S := by
    intro k
    obtain ⟨q, hq⟩ := slab_subset_ball hτI hw hw8 k
    have hlt : 4 * ν (S ∩ Metric.ball (oswGridPt w q) (4 * w)) < ν S := by
      by_contra hc; push Not at hc; exact hnc ⟨q, hc⟩
    have hsub : S ∩ oswCh0 τ.1 ⁻¹' Ico (k * w) ((k + 1) * w) ⊆ S ∩ Metric.ball (oswGridPt w q) (4 * w) :=
      fun y hy => ⟨hy.1, hq ⟨⟨hy.1.1, hSU hy.1⟩, hy.2⟩⟩
    have h1 : 4 * ν (S ∩ oswCh0 τ.1 ⁻¹' Ico (k * w) ((k + 1) * w)) < ν S :=
      lt_of_le_of_lt (by gcongr) hlt
    rw [measureReal_def, measureReal_def]
    have := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
      (measure_ne_top _ _)).2 h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  obtain ⟨Y₁, Y₂, hY₁m, hY₂m, hY₁S, hY₂S, hm₁, hm₂, hsep⟩ := exists_slab_split ν hSm (measurable_oswCh0 τ.1) hw
    (fun y hy => (mem_oswUnitSq_ch (hSU hy) τ.1).1) (fun y hy => (mem_oswUnitSq_ch (hSU hy) τ.1).2.1) hslab
  have hSb : b ≤ ν.real S := by
    have h1 := (Finset.mem_filter.1 hτ).2
    have h2 : ENNReal.ofReal b ≤ ν S := h1.trans (measure_mono (tube_inter_sec_subset_Yx hτ))
    rw [measureReal_def]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  have hq : ∀ Z, ν.real S ≤ 4 * ν.real Z → ENNReal.ofReal (b / 4) ≤ ν Z := by
    intro Z hZ
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Z)]
    exact ENNReal.ofReal_le_ofReal (by rw [← measureReal_def]; linarith)
  refine ⟨Y₁, Y₂, hY₁m, hY₂m, hY₁S.trans inter_subset_left, hY₂S.trans inter_subset_left, hq _ hm₁, hq _ hm₂,
    fun y₁ hy₁ y₂ hy₂ => ?_⟩
  have := hsep y₁ hy₁ y₂ hy₂
  calc w ≤ oswCh0 τ.1 y₂ - oswCh0 τ.1 y₁ := this
    _ ≤ |oswCh0 τ.1 (y₂ - y₁)| := by rw [oswCh0_sub]; exact le_abs_self _
    _ ≤ ‖y₂ - y₁‖ := abs_oswCh0_le _ _

open Classical in
/-- **Counting split tubes.** Tubes carrying two `w`-separated parts of `ν`-mass `≥ β` number at most
`18(64/w+1)/β²`. -/
theorem card_le_of_split (ν : Measure PlanePoint) [IsProbabilityMeasure ν] {n : ℕ} {w β : ℝ}
    (hw : 32 * FrostmanDyadic.side n ≤ w) (hβ : 0 ≤ β) (T : Finset (Bool × (ℤ × ℤ))) (hT : T ⊆ oswTubeIdx n)
    (Y₁ Y₂ : Bool × (ℤ × ℤ) → Set PlanePoint) (hm₁ : ∀ τ ∈ T, MeasurableSet (Y₁ τ))
    (hm₂ : ∀ τ ∈ T, MeasurableSet (Y₂ τ)) (hs₁ : ∀ τ ∈ T, Y₁ τ ⊆ oswTube n τ)
    (hs₂ : ∀ τ ∈ T, Y₂ τ ⊆ oswTube n τ) (hβ₁ : ∀ τ ∈ T, ENNReal.ofReal β ≤ ν (Y₁ τ))
    (hβ₂ : ∀ τ ∈ T, ENNReal.ofReal β ≤ ν (Y₂ τ))
    (hsep : ∀ τ ∈ T, ∀ y₁ ∈ Y₁ τ, ∀ y₂ ∈ Y₂ τ, w ≤ ‖y₂ - y₁‖) :
    (T.card : ℝ) * β ^ 2 ≤ 18 * (64 / w + 1) := by
  have hw0 : 0 < w := lt_of_lt_of_le (by have := FrostmanDyadic.side_pos n; positivity) hw
  set M : ℕ := ⌊18 * (64 / w + 1)⌋₊
  have haux : ∀ p : PlanePoint × PlanePoint, ∀ S : Finset (Bool × (ℤ × ℤ)),
      (∀ τ ∈ S, τ ∈ T ∧ p ∈ Y₁ τ ×ˢ Y₂ τ) → S.card ≤ M := by
    intro p S hS
    rcases S.eq_empty_or_nonempty with hS0 | ⟨τ₀, hτ₀⟩
    · rw [hS0, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨hτ₀T, hp₀⟩ := hS τ₀ hτ₀
    refine Nat.le_floor ((Nat.cast_le.2 (Finset.card_le_card ?_)).trans
      (card_oswTube_pair_le (y₁ := p.1) (y₂ := p.2) hw (hsep τ₀ hτ₀T _ hp₀.1 _ hp₀.2)))
    intro τ hτ
    obtain ⟨hτT, hp⟩ := hS τ hτ
    exact Finset.mem_filter.2 ⟨hT hτT, hs₁ τ hτT hp.1, hs₂ τ hτT hp.2⟩
  have hover := sum_measure_inter_le_of_overlap (ν.prod ν) T (fun τ => Y₁ τ ×ˢ Y₂ τ)
    (fun τ hτ => (hm₁ τ hτ).prod (hm₂ τ hτ)) MeasurableSet.univ M
    (fun p _ => haux p _ fun τ hτ => by simp only [Finset.mem_filter] at hτ; exact hτ)
  have hlow : (T.card : ℝ≥0∞) * ENNReal.ofReal (β ^ 2) ≤ ∑ τ ∈ T, ν.prod ν (Y₁ τ ×ˢ Y₂ τ ∩ univ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun τ hτ => ?_
    rw [inter_univ, Measure.prod_prod, sq, ENNReal.ofReal_mul hβ]
    exact mul_le_mul' (hβ₁ τ hτ) (hβ₂ τ hτ)
  have h1 := hlow.trans hover
  rw [measure_univ, mul_one] at h1
  have h2 : (M : ℝ) ≤ 18 * (64 / w + 1) := Nat.floor_le (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h1
  linarith

/-- **The dispersed bound.** Tubes `τ ∈ T'`, each in `T_{x_τ}` and not concentrated at `x_τ`, number at most
`18(64/w+1)/(b/4)²`. -/
theorem card_not_conc_le {μ ν : Measure PlanePoint} [IsProbabilityMeasure ν] {X Y : Set PlanePoint}
    {s C σ K : ℝ} (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)}
    (hG : OSWGood μ ν X Y σ K G) {n : ℕ} {h b w : ℝ} (hb : 0 ≤ b) (hw : 32 * FrostmanDyadic.side n ≤ w)
    (T : Finset (Bool × (ℤ × ℤ))) (xs : Bool × (ℤ × ℤ) → PlanePoint)
    (hT : ∀ τ ∈ T, τ ∈ oswTx ν G n h b (xs τ) ∧ ¬ oswConcAt ν G n h b w (xs τ) τ) :
    (T.card : ℝ) * (b / 4) ^ 2 ≤ 18 * (64 / w + 1) := by
  classical
  have hδ := FrostmanDyadic.side_pos n
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hw8 : 8 * FrostmanDyadic.side n ≤ w := by linarith
  have hsplit : ∀ τ, ∃ Y₁ Y₂ : Set PlanePoint, τ ∈ T → (MeasurableSet Y₁ ∧ MeasurableSet Y₂ ∧
      Y₁ ⊆ oswTube n τ ∧ Y₂ ⊆ oswTube n τ ∧ ENNReal.ofReal (b / 4) ≤ ν Y₁ ∧ ENNReal.ofReal (b / 4) ≤ ν Y₂ ∧
      ∀ y₁ ∈ Y₁, ∀ y₂ ∈ Y₂, w ≤ ‖y₂ - y₁‖) := by
    intro τ
    by_cases hτ : τ ∈ T
    · obtain ⟨Y₁, Y₂, H⟩ := exists_split_of_not_conc hS hG hw0 hw8 (hT τ hτ).1 (hT τ hτ).2
      exact ⟨Y₁, Y₂, fun _ => H⟩
    · exact ⟨∅, ∅, fun h => absurd h hτ⟩
  choose Y₁ Y₂ hY using hsplit
  refine card_le_of_split ν hw (by positivity) T (fun τ hτ => ?_) Y₁ Y₂ (fun τ hτ => (hY τ hτ).1)
    (fun τ hτ => (hY τ hτ).2.1) (fun τ hτ => (hY τ hτ).2.2.1) (fun τ hτ => (hY τ hτ).2.2.2.1)
    (fun τ hτ => (hY τ hτ).2.2.2.2.1) (fun τ hτ => (hY τ hτ).2.2.2.2.2.1) (fun τ hτ => (hY τ hτ).2.2.2.2.2.2)
  exact (Finset.mem_filter.1 (Finset.mem_filter.1 (hT τ hτ).1).1).1

/-- A subfamily with at least half the tubes keeps the chart non-concentration with twice the constant. -/
theorem OSChartNonconc.of_half {n : ℕ} {σ D : ℝ} {T₀ T : Finset (Bool × (ℤ × ℤ))} (h₀ : OSChartNonconc n σ D T₀)
    (hsub : T ⊆ T₀) (hne : T.Nonempty) (hhalf : T₀.card ≤ 2 * T.card) : OSChartNonconc n σ (2 * D) T := by
  classical
  obtain ⟨-, hσ, hD, hd⟩ := h₀
  refine ⟨hne, hσ, by positivity, fun c m hm Q => ?_⟩
  have hmono : dyadicDescendants m n (osChart c T) Q ⊆ dyadicDescendants m n (osChart c T₀) Q :=
    Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.filter_subset_filter _ hsub))
  have hs := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le σ
  have h2 : (T₀.card : ℝ) ≤ 2 * T.card := by exact_mod_cast hhalf
  calc ((dyadicDescendants m n (osChart c T) Q).card : ℝ)
      ≤ (dyadicDescendants m n (osChart c T₀) Q).card := by exact_mod_cast Finset.card_le_card hmono
    _ ≤ D * FrostmanDyadic.side m ^ σ * T₀.card := hd c m hm Q
    _ ≤ D * FrostmanDyadic.side m ^ σ * (2 * T.card) := by gcongr
    _ = 2 * D * FrostmanDyadic.side m ^ σ * T.card := by ring

/-- **The dispersed case.** Suppose the points of `Z ⊆ X` (of `μ`-outer measure `≥ a`) carry tube families
`Tf x ⊆ T_x` of non-concentrated tubes forming `(2⁻ⁿ, σ, E)`-families, and OSW Theorem 2.7 holds at level `n`
with constant `E`. Then `2^{n(2σ+ε)} (b/4)² ≤ 18(64/w+1)`. -/
theorem dispersed_bound {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : Set PlanePoint} {s C σ K : ℝ} (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)}
    (hG : OSWGood μ ν X Y σ K G) {n J : ℕ} {h b w a E ε : ℝ} (hb : 0 ≤ b)
    (hw : 32 * FrostmanDyadic.side n ≤ w) (ha : 0 < a) (hJ : 2 * 4 ^ n ≤ a * 2 ^ J)
    (hE : 4 * (3 ^ s * C) * J / a ≤ E)
    (hthm : ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (Bool × (ℤ × ℤ))),
      (∀ p ∈ P, OSUnitCell n p) → IsDyadicNonconcentrated n s E P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T.2 ∧ osNear n 6 (osChartPt T.1 p) T.2) →
      (∀ p ∈ P, OSChartNonconc n σ E (Tf p)) →
      FrostmanDyadic.side n ^ (-(2 * σ + ε)) ≤ ((P.biUnion Tf).card : ℝ))
    {Z : Set PlanePoint} (hZX : Z ⊆ X) (hZa : ENNReal.ofReal a ≤ μ Z) (Tf : PlanePoint → Finset (Bool × (ℤ × ℤ)))
    (hTf : ∀ x ∈ Z, Tf x ⊆ oswTx ν G n h b x ∧ OSChartNonconc n σ E (Tf x) ∧
      ∀ τ ∈ Tf x, ¬ oswConcAt ν G n h b w x τ) :
    FrostmanDyadic.side n ^ (-(2 * σ + ε)) * (b / 4) ^ 2 ≤ 18 * (64 / w + 1) := by
  classical
  have hC0 : 0 ≤ C := zero_le_one.trans hS.one_le_C
  obtain ⟨P, hP, hPnc⟩ := exists_cells_of_outer μ hS.s_pos.le (by positivity) ha hJ
    (fun m _ Q => measure_cell_le hS.frostμ m Q) (hZX.trans hS.subX) hZa
  have hpt : ∀ p, ∃ x, p ∈ P → x ∈ FrostmanDyadic.cell n p ∩ Z := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨x, hx⟩ := (hP p hp).2; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose xs hxs using hpt
  have hmemT : ∀ p ∈ P, ∀ τ ∈ Tf (xs p), τ ∈ oswTx ν G n h b (xs p) ∧ ¬ oswConcAt ν G n h b w (xs p) τ :=
    fun p hp τ hτ => ⟨(hTf _ (hxs p hp).2).1 hτ, (hTf _ (hxs p hp).2).2.2 τ hτ⟩
  have hlow := hthm P (fun p => Tf (xs p)) (fun p hp => (hP p hp).1) (hPnc.mono_const hE)
    (fun p hp τ hτ => by
      obtain ⟨hτT, -⟩ := hmemT p hp τ hτ
      obtain ⟨hτH, -⟩ := Finset.mem_filter.1 hτT
      obtain ⟨hτI, hheavy⟩ := Finset.mem_filter.1 hτH
      have hlab : FrostmanDyadic.label n (xs p) = p := (hxs p hp).1
      refine ⟨?_, hlab ▸ osNear_of_mem_oswTube hτI hheavy.1⟩
      simp only [oswTubeIdx, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and] at hτI
      exact ⟨hτI.1.1, hτI.1.2⟩)
    (fun p hp => (hTf _ (hxs p hp).2).2.1)
  have hpick : ∀ τ, ∃ x, τ ∈ P.biUnion (fun p => Tf (xs p)) →
      τ ∈ oswTx ν G n h b x ∧ ¬ oswConcAt ν G n h b w x τ := by
    intro τ
    by_cases hτ : τ ∈ P.biUnion (fun p => Tf (xs p))
    · obtain ⟨p, hp, hτp⟩ := Finset.mem_biUnion.1 hτ
      exact ⟨xs p, fun _ => hmemT p hp τ hτp⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose ys hys using hpick
  have hup := card_not_conc_le hS hG hb hw _ ys fun τ hτ => hys τ hτ
  have hb4 : 0 ≤ (b / 4) ^ 2 := sq_nonneg _
  calc FrostmanDyadic.side n ^ (-(2 * σ + ε)) * (b / 4) ^ 2
      ≤ ((P.biUnion fun p => Tf (xs p)).card : ℝ) * (b / 4) ^ 2 := mul_le_mul_of_nonneg_right hlow hb4
    _ ≤ _ := hup

end Kolmogorov.PointToSet
