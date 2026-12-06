/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWCor218
import EffectiveDimension.Distance.OSWLemma222
import EffectiveDimension.Distance.OSProp37Rescale

/-! # OSW Corollary 2.21: thin tubes for every `σ < s`

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, Corollary 2.21: compactly supported `s`-Frostman probability
measures `μ, ν` on the plane with `μ(ℓ) ν(ℓ) < 1` for every line `ℓ` have `σ`-thin tubes for every
`0 ≤ σ < s`. This proves `OSWThinTubesEstimate`.

The proof is the paper's case analysis:

* `ν` charges a line `ℓ` and `μ` charges `ℓᶜ`: `s`-thin tubes by a direct estimate (`thin_of_line_mass`);
* `μ` charges a line `ℓ` and `ν` charges `ℓᶜ`: Lemma 2.22 (`osw_lemma_222`);
* otherwise neither measure charges a line. Restrict `μ, ν` to two separated balls and renormalise, move them
  into the unit square by homotheties, and apply Corollary 2.18 (`osw_cor_218`) with `ε = 1/2`; the tube
  smallness it needs is `exists_tube_mass_le`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-! ## Small tools -/

/-- A tube bound with a larger exponent gives one with a smaller nonnegative exponent. -/
theorem tube_bound_exponent_mono {ν : Measure PlanePoint} [IsProbabilityMeasure ν]
    {E : Set (PlanePoint × PlanePoint)} {σ σ' C : ℝ} (hσ : 0 ≤ σ) (hσσ' : σ ≤ σ')
    (h : ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ')) :
    ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (max C 1 * r ^ σ) := by
  intro x e he r hr
  rcases le_or_gt r 1 with hr1 | hr1
  · refine (h x e he r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hr hr1 hσσ')
      (by positivity) (zero_le_one.trans (le_max_right _ _))
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_rpow hr1.le hσ))

/-- Two separated balls charged by `μ` and `ν`, for atomless `ν`. -/
theorem exists_separated_balls {μ ν : Measure PlanePoint} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hatom : ∀ x, ν {x} = 0) (hμ : μ univ ≠ 0) (hν : ν univ ≠ 0) :
    ∃ q₁ q₂ : PlanePoint, ∃ ρ : ℝ, 0 < ρ ∧ 0 < μ (ball q₁ ρ) ∧ 0 < ν (ball q₂ ρ) ∧
      ∀ x ∈ ball q₁ ρ, ∀ y ∈ ball q₂ ρ, 2 * ρ ≤ ‖y - x‖ := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense PlanePoint
  have : Countable S := hSc.to_subtype
  -- the diagonal is null
  have hdiag : μ.prod ν {p : PlanePoint × PlanePoint | p.1 = p.2} = 0 := by
    show μ.prod ν (diagonal PlanePoint) = 0
    rw [Measure.prod_apply measurableSet_diagonal]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
    have : Prod.mk x ⁻¹' diagonal PlanePoint = {x} := by
      ext y; simp [eq_comm]
    simp only [this, hatom, Pi.zero_apply]
  set A : S → S → ℕ → Set (PlanePoint × PlanePoint) := fun q₁ q₂ n =>
    if 4 / ((n : ℝ) + 1) ≤ dist (q₁ : PlanePoint) q₂ then
      ball (q₁ : PlanePoint) (1 / ((n : ℝ) + 1)) ×ˢ ball (q₂ : PlanePoint) (1 / ((n : ℝ) + 1))
    else ∅ with hAdef
  have hcov : (univ : Set (PlanePoint × PlanePoint)) ⊆
      {p | p.1 = p.2} ∪ ⋃ (q₁ : S) (q₂ : S) (n : ℕ), A q₁ q₂ n := by
    rintro ⟨x, y⟩ -
    by_cases hxy : x = y
    · exact Or.inl hxy
    right
    have hd : 0 < dist x y := dist_pos.2 hxy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < dist x y / 6)
    set ρ := 1 / ((n : ℝ) + 1)
    have hρ : 0 < ρ := by positivity
    obtain ⟨q₁, hq₁S, hq₁⟩ := hSd.exists_dist_lt x hρ
    obtain ⟨q₂, hq₂S, hq₂⟩ := hSd.exists_dist_lt y hρ
    have hsep : 4 / ((n : ℝ) + 1) ≤ dist q₁ q₂ := by
      have h4 : 4 / ((n : ℝ) + 1) = 4 * ρ := by simp only [ρ]; ring
      have h3 := dist_triangle4 x q₁ q₂ y
      rw [dist_comm q₂ y] at h3
      have hnρ : ρ < dist x y / 6 := hn
      linarith
    refine mem_iUnion.2 ⟨⟨q₁, hq₁S⟩, mem_iUnion.2 ⟨⟨q₂, hq₂S⟩, mem_iUnion.2 ⟨n, ?_⟩⟩⟩
    simp only [hAdef, hsep, ↓reduceIte]
    exact ⟨mem_ball.2 hq₁, mem_ball.2 hq₂⟩
  have htot : 0 < μ.prod ν univ := by
    rw [← univ_prod_univ, Measure.prod_prod]; exact ENNReal.mul_pos hμ hν
  obtain ⟨q₁, q₂, n, hpos⟩ : ∃ q₁ q₂ : S, ∃ n : ℕ, 0 < μ.prod ν (A q₁ q₂ n) := by
    by_contra hcon
    push Not at hcon
    have h0 : μ.prod ν (⋃ (q₁ : S) (q₂ : S) (n : ℕ), A q₁ q₂ n) = 0 :=
      measure_iUnion_null fun q₁ => measure_iUnion_null fun q₂ => measure_iUnion_null fun n =>
        le_antisymm (hcon q₁ q₂ n) zero_le
    exact htot.ne' (measure_mono_null hcov (measure_union_null hdiag h0))
  by_cases hsep : 4 / ((n : ℝ) + 1) ≤ dist (q₁ : PlanePoint) q₂
  swap
  · simp only [hAdef, hsep, ↓reduceIte, measure_empty] at hpos; exact absurd hpos (lt_irrefl _)
  simp only [hAdef, hsep, ↓reduceIte, Measure.prod_prod] at hpos
  set ρ := 1 / ((n : ℝ) + 1)
  refine ⟨q₁, q₂, ρ, by positivity, pos_of_ne_zero (left_ne_zero_of_mul hpos.ne'),
    pos_of_ne_zero (right_ne_zero_of_mul hpos.ne'), fun x hx y hy => ?_⟩
  rw [mem_ball] at hx hy
  have h4 : 4 / ((n : ℝ) + 1) = 4 * ρ := by simp only [ρ]; ring
  have := dist_triangle4 (q₁ : PlanePoint) x y q₂
  rw [← dist_eq_norm, dist_comm y x]
  rw [dist_comm (q₁ : PlanePoint) x] at this
  linarith

/-- Thin tubes come back along a homothety. -/
theorem OSWThin.of_map_oswHom {μ ν : Measure PlanePoint} [SFinite μ] [SFinite ν] {w : PlanePoint}
    {R σ K c : ℝ} (hR : 0 < R) (h : OSWThin (μ.map (oswHom w R)) (ν.map (oswHom w R)) σ K c) :
    OSWThin μ ν σ (K / R ^ σ) c := by
  obtain ⟨G', hG', hm, hb⟩ := h
  set h := oswHom w R
  have hh : Measurable h := measurable_oswHom w R
  refine ⟨Prod.map h h ⁻¹' G', (hh.prodMap hh) hG', ?_, fun x e he r hr => ?_⟩
  · rw [Measure.map_prod_map μ ν hh hh, Measure.map_apply (hh.prodMap hh) hG'] at hm
    exact hm
  · have hT : pinLineTube x e r = h ⁻¹' pinLineTube (h x) e (r / R) := by
      rw [preimage_oswHom_pinLineTube hR he, oswHom_inv hR, mul_div_cancel₀ _ hR.ne']
    have := hb (h x) e he (r / R) (by positivity)
    rw [Measure.map_apply hh ((measurableSet_pinLineTube _ _ _).inter
      (measurable_prodMk_left hG'))] at this
    rw [hT]
    refine le_trans (le_of_eq rfl) (this.trans (le_of_eq ?_))
    congr 1
    rw [Real.div_rpow hr.le hR.le]; ring

/-! ## Normalised restrictions -/

/-- The normalised restriction `μ(A)⁻¹ μ|_A`. -/
noncomputable def oswNRestrict (μ : Measure PlanePoint) (A : Set PlanePoint) : Measure PlanePoint :=
  (μ A)⁻¹ • μ.restrict A

theorem oswNRestrict_apply (μ : Measure PlanePoint) {A : Set PlanePoint} (hA : MeasurableSet A)
    (B : Set PlanePoint) : oswNRestrict μ A B = (μ A)⁻¹ * μ (B ∩ A) := by
  rw [oswNRestrict, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hA]

theorem oswNRestrict_back (μ : Measure PlanePoint) [IsFiniteMeasure μ] {A : Set PlanePoint}
    (hA : MeasurableSet A) (h0 : μ A ≠ 0) (B : Set PlanePoint) :
    μ (B ∩ A) = μ A * oswNRestrict μ A B := by
  rw [oswNRestrict_apply μ hA, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

theorem isProbabilityMeasure_oswNRestrict (μ : Measure PlanePoint) [IsFiniteMeasure μ]
    {A : Set PlanePoint} (hA : MeasurableSet A) (h0 : μ A ≠ 0) :
    IsProbabilityMeasure (oswNRestrict μ A) :=
  ⟨by rw [oswNRestrict_apply μ hA, univ_inter]; exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)⟩

theorem oswNRestrict_null (μ : Measure PlanePoint) {A : Set PlanePoint} (hA : MeasurableSet A)
    {B : Set PlanePoint} (hB : μ B = 0) : oswNRestrict μ A B = 0 := by
  rw [oswNRestrict_apply μ hA, measure_mono_null inter_subset_left hB, mul_zero]

theorem oswNRestrict_compl (μ : Measure PlanePoint) {A : Set PlanePoint} (hA : MeasurableSet A) :
    oswNRestrict μ A Aᶜ = 0 := by
  rw [oswNRestrict_apply μ hA, compl_inter_self, measure_empty, mul_zero]

theorem FrostmanBallBound.oswNRestrict {μ : Measure PlanePoint} [IsFiniteMeasure μ] {s : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ s C) {A : Set PlanePoint} (hA : MeasurableSet A) (h0 : μ A ≠ 0) :
    FrostmanBallBound (oswNRestrict μ A) s (C / (μ A).toReal) := by
  have hpos : 0 < (μ A).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  refine ⟨h.exponent_pos, div_pos h.constant_pos hpos, fun z r hr => ?_⟩
  rw [oswNRestrict_apply μ hA]
  calc (μ A)⁻¹ * μ (ball z r ∩ A) ≤ (μ A)⁻¹ * ENNReal.ofReal (C * r ^ (s : ℝ)) := by
        gcongr; exact (measure_mono inter_subset_left).trans (h.bound z r hr)
    _ = ENNReal.ofReal (C / (μ A).toReal * r ^ (s : ℝ)) := by
        rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal (measure_ne_top _ _),
          div_eq_mul_inv, mul_comm]

/-- Thin tubes of normalised restrictions give a tube bound for the measures themselves. -/
theorem thin_of_oswNRestrict {μ ν : Measure PlanePoint} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {A B : Set PlanePoint} (hA : MeasurableSet A) (hB : MeasurableSet B) (hνB : ν B ≠ 0)
    {σ K c : ℝ} (hc : 0 < c) (h : OSWThin (oswNRestrict μ A) (oswNRestrict ν B) σ K c) :
    ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧ 0 < μ.prod ν E ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ) := by
  obtain ⟨G, hG, hm, hb⟩ := h
  refine ⟨G ∩ A ×ˢ B, hG.inter (hA.prod hB), ?_, max K 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x e he r hr => ?_⟩
  · have heq : (oswNRestrict μ A).prod (oswNRestrict ν B) G = (μ A)⁻¹ * ((ν B)⁻¹ * μ.prod ν (G ∩ A ×ˢ B)) := by
      rw [oswNRestrict, oswNRestrict, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
        Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hG, smul_eq_mul, smul_eq_mul]
    by_contra hz
    rw [not_lt, nonpos_iff_eq_zero] at hz
    rw [heq, hz, mul_zero, mul_zero] at hm
    exact absurd hm (not_le.2 (ENNReal.ofReal_pos.2 hc))
  · have hsub : Prod.mk x ⁻¹' (G ∩ A ×ˢ B) ∩ pinLineTube x e r ⊆ (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ∩ B :=
      by rintro y ⟨⟨hyG, -, hyB⟩, hyT⟩; exact ⟨⟨hyT, hyG⟩, hyB⟩
    refine (measure_mono hsub).trans ?_
    rw [oswNRestrict_back ν hB hνB]
    calc ν B * oswNRestrict ν B (pinLineTube x e r ∩ Prod.mk x ⁻¹' G) ≤ 1 * ENNReal.ofReal (K * r ^ σ) :=
          mul_le_mul' prob_le_one (hb x e he r hr)
      _ ≤ ENNReal.ofReal (max K 1 * r ^ σ) := by
          rw [one_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-! ## The case without line mass -/

theorem measurableSet_box3' : MeasurableSet box3 :=
  ((isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)).measurableSet

/-- **Corollary 2.18 for separated supports in a ball.** Probability measures on `closedBall 0 R`, `s`-Frostman,
with no mass on lines and supports at distance `≥ d`, have `(σ, K, 1/2)`-thin tubes. -/
theorem osw_thin_separated {s : ℝ≥0} (hs1 : (s : ℝ) ≤ 1) {σ : ℝ} (hσ : 0 < σ) (hσs : σ < s)
    {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Cμ Cν : ℝ}
    (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν) {R : ℝ} (hR : 0 < R)
    (hμR : μ (closedBall (0 : PlanePoint) R)ᶜ = 0) (hνR : ν (closedBall (0 : PlanePoint) R)ᶜ = 0)
    (hμL : ∀ L, IsPlaneAffineLine L → μ L = 0) (hνL : ∀ L, IsPlaneAffineLine L → ν L = 0)
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y) (hμX : μ Xᶜ = 0)
    (hνY : ν Yᶜ = 0) {d : ℝ} (hd : 0 < d) (hsep : ∀ x ∈ X, ∀ y ∈ Y, d ≤ ‖y - x‖) :
    ∃ K : ℝ, OSWThin μ ν σ K (1 / 2) := by
  set R3 := R / 3 with hR3def
  have hR3 : 0 < R3 := by positivity
  set h := oswHom 0 R3 with hhdef
  have hh : Measurable h := measurable_oswHom 0 R3
  have hinv : ∀ y, R3 • h y = y := fun y => by
    have := oswHom_inv hR3 (w := 0) y; rwa [zero_add] at this
  have hbox : ∀ y ∈ closedBall (0 : PlanePoint) R, h y ∈ box3 := by
    intro y hy
    have hn : ‖h y‖ ≤ 3 := by
      rw [hhdef, oswHom, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR3,
        inv_mul_le_iff₀ hR3]
      rw [mem_closedBall, dist_zero_right] at hy; rw [hR3def]; linarith
    have hsq := plane_norm_sq (h y)
    have h9 : ‖h y‖ ^ 2 ≤ 3 ^ 2 := by nlinarith [norm_nonneg (h y)]
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((h y).ofLp 1)]) (by norm_num),
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((h y).ofLp 0)]) (by norm_num)⟩
  have hsm : Measurable fun z : PlanePoint => R3 • z := measurable_id.const_smul R3
  have hnull : ∀ (ρ : Measure PlanePoint) (Z : Set PlanePoint), MeasurableSet Z →
      ρ (closedBall (0 : PlanePoint) R)ᶜ = 0 → ρ Zᶜ = 0 →
      (ρ.map h) (box3 ∩ (fun z => R3 • z) ⁻¹' Z)ᶜ = 0 := by
    intro ρ Z hZ hρR hρZ
    rw [Measure.map_apply hh (measurableSet_box3'.inter (hsm hZ)).compl]
    refine measure_mono_null (fun y hy => ?_) (measure_union_null hρR hρZ)
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
    exact hy ⟨hbox y hcon.1, by simp only [mem_preimage]; rw [hinv]; exact hcon.2⟩
  have hsep' : ∀ x ∈ box3 ∩ (fun z => R3 • z) ⁻¹' X, ∀ y ∈ box3 ∩ (fun z => R3 • z) ⁻¹' Y,
      d / R3 ≤ ‖y - x‖ := by
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩
    have := hsep _ hx _ hy
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR3] at this
    rw [div_le_iff₀ hR3]; linarith [mul_comm R3 ‖y - x‖]
  set M := max Cμ Cν * R3 ^ (s : ℝ) with hMdef
  have hμ2 : ∀ z r, 0 < r → (μ.map h) (ball z r) ≤ ENNReal.ofReal (M * r ^ (s : ℝ)) := fun z r hr =>
    ((hμ.map_oswHom 0 hR3).bound z r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity)))
  have hν2 : ∀ z r, 0 < r → (ν.map h) (ball z r) ≤ ENNReal.ofReal (M * r ^ (s : ℝ)) := fun z r hr =>
    ((hν.map_oswHom 0 hR3).bound z r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity)))
  have hS := oswPairSetting_box3 (measurableSet_box3'.inter (hsm hX)) (measurableSet_box3'.inter (hsm hY))
    inter_subset_left inter_subset_left (hnull μ X hX hμR hμX) (hnull ν Y hY hνR hνY)
    (by positivity : 0 < d / R3) hsep' (by exact_mod_cast hμ.exponent_pos) hμ2 hν2
  obtain ⟨τ, hτ, hcor⟩ := osw_cor_218 hσ hσs hs1 (1 / 2) (by norm_num)
  -- tube smallness, through `μ + ν`
  have hsum : ∀ L, IsPlaneAffineLine L → (μ + ν) L = 0 := fun L hL => by
    rw [Measure.add_apply, hμL L hL, hνL L hL, add_zero]
  obtain ⟨δ₁, hδ₁, htube⟩ := exists_tube_mass_le (isCompact_closedBall (0 : PlanePoint) R)
    (by rw [Measure.add_apply, hμR, hνR, add_zero]) hsum (ε := ENNReal.ofReal τ) (ENNReal.ofReal_pos.2 hτ)
  set δt := δ₁ / (7 * R3) with hδtdef
  have hpre : ∀ x e : PlanePoint, ‖e‖ = 1 →
      h ⁻¹' (box3Hom ⁻¹' pinLineTube x e δt) = pinLineTube (0 + R3 • (box3Corner + (7 : ℝ) • x)) e δ₁ := by
    intro x e he
    rw [box3Hom, preimage_oswHom_pinLineTube (by norm_num) he, hhdef, preimage_oswHom_pinLineTube hR3 he]
    congr 1
    rw [hδtdef]; field_simp
  have hmass : ∀ x e : PlanePoint, ‖e‖ = 1 →
      ((μ.map h).map box3Hom) (pinLineTube x e δt) ≤ ENNReal.ofReal τ ∧
        ((ν.map h).map box3Hom) (pinLineTube x e δt) ≤ ENNReal.ofReal τ := by
    intro x e he
    have hT := htube (0 + R3 • (box3Corner + (7 : ℝ) • x)) e he
    rw [Measure.add_apply] at hT
    rw [Measure.map_apply measurable_box3Hom (measurableSet_pinLineTube' _ _ _),
      Measure.map_apply measurable_box3Hom (measurableSet_pinLineTube' _ _ _),
      Measure.map_apply hh (measurable_box3Hom (measurableSet_pinLineTube' _ _ _)),
      Measure.map_apply hh (measurable_box3Hom (measurableSet_pinLineTube' _ _ _)), hpre x e he]
    exact ⟨le_self_add.trans hT, le_add_self.trans hT⟩
  obtain ⟨K, hK, hth, -⟩ := hcor _ _ _ _ _ hS δt (by positivity) hmass
  refine ⟨K / R3 ^ σ, ?_⟩
  exact ((hth.of_map_box3Hom hσ.le (by linarith)).of_map_oswHom hR3).mono_c (by norm_num)

/-! ## Corollary 2.21 -/

/-- **Orponen–Shmerkin–Wang, Corollary 2.21.** -/
theorem osw_thin_tubes_estimate : OSWThinTubesEstimate := by
  intro s μ ν Cμ Cν hs1 _ _ ⟨Kμ, hKμ, hμK⟩ ⟨Kν, hKν, hνK⟩ hμ hν hline σ hσ0 hσs
  have hs0 : (0 : ℝ) < s := hμ.exponent_pos
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  set σ' := max σ ((s : ℝ) / 2) with hσ'def
  have hσ' : 0 < σ' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hσ's : σ' < s := max_lt hσs (by linarith)
  have hσσ' : σ ≤ σ' := le_max_left _ _
  suffices H : ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧ 0 < μ.prod ν E ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ') by
    obtain ⟨E, hE, hpos, C, -, hb⟩ := H
    exact ⟨E, hE, hpos, max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      tube_bound_exponent_mono hσ0 hσσ' hb⟩
  -- a common ball
  obtain ⟨R₀, hR₀⟩ := (hKμ.union hKν).isBounded.subset_closedBall (0 : PlanePoint)
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hball : Kμ ∪ Kν ⊆ closedBall (0 : PlanePoint) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hμR : μ (closedBall (0 : PlanePoint) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (subset_union_left.trans hball)) hμK
  have hνR : ν (closedBall (0 : PlanePoint) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (subset_union_right.trans hball)) hνK
  -- a charged target line with pins off it
  by_cases hA : ∃ L, IsPlaneAffineLine L ∧ 0 < ν L ∧ 0 < μ Lᶜ
  · obtain ⟨L, hL, hνL, hμL⟩ := hA
    obtain ⟨E, hE, hpos, C', -, hb⟩ := thin_of_line_mass hν hR hμR hνR hL hνL hμL
    exact ⟨E, hE, hpos, max C' 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      tube_bound_exponent_mono hσ'.le hσ's.le hb⟩
  -- a charged pin line with targets off it: Lemma 2.22
  by_cases hB : ∃ L, IsPlaneAffineLine L ∧ 0 < μ L ∧ 0 < ν Lᶜ
  · obtain ⟨L, hL, hμL, hνL⟩ := hB
    exact osw_lemma_222 hμ hν hσ' hσ's hμR hνR hL hμL hνL
  push Not at hA hB
  -- no line mass at all
  have hμline : ∀ L, IsPlaneAffineLine L → μ L = 0 := by
    intro L hL
    by_contra hne
    have hμL : 0 < μ L := pos_iff_ne_zero.2 hne
    have hνLc : ν Lᶜ = 0 := le_antisymm (hB L hL hμL) zero_le
    have hνL : ν L = 1 := (prob_compl_eq_zero_iff hL.measurableSet).1 hνLc
    have hμLc : μ Lᶜ = 0 := le_antisymm (hA L hL (by rw [hνL]; exact one_pos)) zero_le
    have hμL1 : μ L = 1 := (prob_compl_eq_zero_iff hL.measurableSet).1 hμLc
    have := hline L hL
    rw [hμL1, hνL, one_mul] at this
    exact lt_irrefl _ this
  have hνline : ∀ L, IsPlaneAffineLine L → ν L = 0 := by
    intro L hL
    by_contra hne
    have hμLc : μ Lᶜ = 0 := le_antisymm (hA L hL (pos_iff_ne_zero.2 hne)) zero_le
    have hμL1 : μ L = 1 := (prob_compl_eq_zero_iff hL.measurableSet).1 hμLc
    rw [hμline L hL] at hμL1
    exact zero_ne_one hμL1
  -- two separated balls, Corollary 2.18
  obtain ⟨q₁, q₂, ρ, hρ, hμB, hνB, hsep⟩ :=
    exists_separated_balls (μ := μ) (ν := ν) hν.measure_singleton_eq_zero (by simp) (by simp)
  have := isProbabilityMeasure_oswNRestrict μ (measurableSet_ball (x := q₁) (ε := ρ)) hμB.ne'
  have := isProbabilityMeasure_oswNRestrict ν (measurableSet_ball (x := q₂) (ε := ρ)) hνB.ne'
  obtain ⟨K, hK⟩ := osw_thin_separated hs1' hσ' hσ's
    (hμ.oswNRestrict measurableSet_ball hμB.ne') (hν.oswNRestrict measurableSet_ball hνB.ne') hR
    (oswNRestrict_null μ measurableSet_ball hμR) (oswNRestrict_null ν measurableSet_ball hνR)
    (fun L hL => oswNRestrict_null μ measurableSet_ball (hμline L hL))
    (fun L hL => oswNRestrict_null ν measurableSet_ball (hνline L hL))
    measurableSet_ball measurableSet_ball (oswNRestrict_compl μ measurableSet_ball)
    (oswNRestrict_compl ν measurableSet_ball) (by positivity : (0 : ℝ) < 2 * ρ) hsep
  exact thin_of_oswNRestrict measurableSet_ball measurableSet_ball hνB.ne' (by norm_num) hK

end Kolmogorov.PointToSet
