/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37Slope
import EffectiveDimension.Distance.OSProp37Poly

/-!
# Orponen–Shmerkin, Proposition 3.7: the continuous core

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Proposition 3.7 and its proof (text l. 770–930).

`os_prop_37_measures` is the proof of Proposition 3.7 for measures: let `μᵢ` be `(s, M)`-Frostman and `νᵢ`
`(t, M)`-Frostman probability measures on `[−3, 3]`, `P` a cell set with `(s + t, M)`-nonconcentration, and `E`
a set of pairs `(x, z)`, `x = (a₂, b₂)`, `z = (a₁, b₁)`, of measure at least `1/M` for
`Ω = (μ₂ × ν₂) × (μ₁ × ν₁)`. Then some `(x, z) ∈ E` has

  `N_δ({(a₁ − a₂) u + (b₁ − b₂) v : (u, v) ∈ ⋃ Q}) ≥ a² δ^{-κ} / Φ(M)`

for every `Q ⊆ P` with `|Q| ≥ a|P|`, where `κ < σ₀ < min(s + t, 1)` and `Φ` is polynomially bounded. The steps
are those of the paper: separate the supports (`os37_separate`), get thin tubes from Proposition 3.6
(`os_prop_36_poly`, after moving into the unit square), pick `x` by Fubini, and pick `z` by Proposition 3.9
(`os37_slope_step`). The discretised statement follows by choosing `M = δ^{-ε}`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

/-! ### The constants -/

/-- `1/ℓ = 2 (2M²)^{1/s}`. -/
noncomputable def os37il (s M : ℝ) : ℝ := 2 * (2 * M ^ 2) ^ s⁻¹

/-- The separation `ℓ`, chosen with `M (2ℓ)^s = 1/(2M)`. -/
noncomputable def os37ℓ (s M : ℝ) : ℝ := 1 / os37il s M

/-- The mass `m' = ℓ/(16M)` left after separation. -/
noncomputable def os37m (s M : ℝ) : ℝ := 1 / M * os37ℓ s M / 16

/-- The constant of the setting of Proposition 3.6. -/
noncomputable def os37C (s t M : ℝ) : ℝ :=
  max (max 1 (M / os37m s M * M * 7 ^ min (s + t) 1)) (7 / os37ℓ s M)

/-- The seed constant of Proposition 3.6. -/
noncomputable def os37Kseed (s t M : ℝ) : ℝ := 2 * (M / os37m s M) * 7 ^ min s t

/-- The loss `ε` with `5^k ε = m'/2`. -/
noncomputable def os37ε (s : ℝ) (k : ℕ) (M : ℝ) : ℝ := os37m s M / (2 * 5 ^ k)

/-- The thin-tubes constant from Proposition 3.6. -/
noncomputable def os37K (s t : ℝ) (k : ℕ) (B L M : ℝ) : ℝ :=
  B * (os37C s t M * os37Kseed s t M / os37ε s k M) ^ L

/-- The constant `Φ(M)` of Proposition 3.7. -/
noncomputable def os37Phi (s t σ₀ κ : ℝ) (k : ℕ) (B L M : ℝ) : ℝ :=
  5 * os39Const κ σ₀ (s + t) M (os37K s t k B L M * 6 ^ σ₀ / (os37m s M / 2)) (6 / os37ℓ s M) / os37ℓ s M

variable {s : ℝ}

theorem os37il_ge (hs : 0 < s) {M : ℝ} (hM : 1 ≤ M) : 2 ≤ os37il s M := by
  have : 1 ≤ (2 * M ^ 2) ^ s⁻¹ := Real.one_le_rpow (by nlinarith) (inv_nonneg.2 hs.le)
  unfold os37il; linarith

theorem os37ℓ_pos (hs : 0 < s) {M : ℝ} (hM : 1 ≤ M) : 0 < os37ℓ s M := by
  have := os37il_ge hs hM; unfold os37ℓ; positivity

theorem os37ℓ_le_half (hs : 0 < s) {M : ℝ} (hM : 1 ≤ M) : os37ℓ s M ≤ 1 / 2 := by
  have := os37il_ge hs hM
  unfold os37ℓ; exact one_div_le_one_div_of_le (by norm_num) this

theorem os37_small (hs : 0 < s) {M : ℝ} (hM : 1 ≤ M) : M * (2 * os37ℓ s M) ^ s = 1 / M / 2 := by
  have hM0 : 0 < M := by linarith
  have hx : 0 < 2 * M ^ 2 := by positivity
  have h2 : 2 * os37ℓ s M = ((2 * M ^ 2) ^ s⁻¹)⁻¹ := by
    have : 0 < (2 * M ^ 2) ^ s⁻¹ := Real.rpow_pos_of_pos hx _
    unfold os37ℓ os37il; field_simp
  rw [h2, Real.inv_rpow (Real.rpow_nonneg hx.le _), Real.rpow_inv_rpow hx.le hs.ne']
  field_simp

theorem os37m_pos (hs : 0 < s) {M : ℝ} (hM : 1 ≤ M) : 0 < os37m s M := by
  have := os37ℓ_pos hs hM
  have hM0 : 0 < M := by linarith
  unfold os37m; positivity

theorem os37m_le (hs : 0 < s) {M : ℝ} (hM : 1 ≤ M) : os37m s M ≤ 1 / 32 := by
  have h1 := os37ℓ_le_half hs hM
  have h0 := os37ℓ_pos hs hM
  have : 1 / M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM
  unfold os37m
  have : 1 / M * os37ℓ s M ≤ 1 * (1 / 2) := mul_le_mul this h1 h0.le zero_le_one
  linarith

/-! ### Polynomial bounds -/

theorem PolyBd.congr {f g : ℝ → ℝ} (hf : PolyBd f) (h : ∀ M : ℝ, 1 ≤ M → g M = f M) : PolyBd g :=
  hf.mono fun M hM => ⟨(h M hM) ▸ hf.nonneg hM, (h M hM).le⟩

theorem polyBd_os37il (hs : 0 < s) : PolyBd (os37il s) :=
  (((PolyBd.const zero_le_two).mul (PolyBd.id'.pow 2)).rpow (inv_nonneg.2 hs.le)).const_mul zero_le_two

theorem polyBd_inv_os37ℓ (hs : 0 < s) : PolyBd fun M => 1 / os37ℓ s M :=
  (polyBd_os37il hs).congr fun M _ => by rw [os37ℓ, one_div_one_div]

theorem polyBd_inv_os37m (hs : 0 < s) : PolyBd fun M => 1 / os37m s M := by
  refine (((PolyBd.const (by norm_num : (0 : ℝ) ≤ 16)).mul PolyBd.id').mul (polyBd_os37il hs)).congr
    fun M hM => ?_
  have := os37il_ge hs hM
  have hM0 : M ≠ 0 := by positivity
  have hi : os37il s M ≠ 0 := by positivity
  simp only [os37m, os37ℓ]
  field_simp

theorem polyBd_M_div_os37m (hs : 0 < s) : PolyBd fun M => M / os37m s M :=
  (PolyBd.id'.mul (polyBd_inv_os37m hs)).congr fun M _ => by rw [div_eq_mul_one_div]

theorem polyBd_os37C (hs : 0 < s) (t : ℝ) : PolyBd (os37C s t) := by
  refine ((PolyBd.const zero_le_one).max
    (((polyBd_M_div_os37m hs).mul PolyBd.id').mul (PolyBd.const (c := 7 ^ min (s + t) 1) (by positivity)))).max
    (((PolyBd.const (by norm_num : (0 : ℝ) ≤ 7)).mul (polyBd_inv_os37ℓ hs))) |>.congr fun M _ => ?_
  rw [os37C, div_eq_mul_one_div 7]

theorem polyBd_os37Kseed (hs : 0 < s) (t : ℝ) : PolyBd (os37Kseed s t) :=
  ((PolyBd.const zero_le_two).mul (polyBd_M_div_os37m hs)).mul (PolyBd.const (c := 7 ^ min s t) (by positivity))

theorem polyBd_os37K (hs : 0 < s) (t : ℝ) (k : ℕ) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    PolyBd (os37K s t k B L) := by
  have hiε : PolyBd fun M => 1 / os37ε s k M :=
    ((PolyBd.const (by positivity : (0 : ℝ) ≤ 2 * 5 ^ k)).mul (polyBd_inv_os37m hs)).congr fun M _ => by
      rw [os37ε]; field_simp
  refine ((((polyBd_os37C hs t).mul (polyBd_os37Kseed hs t)).mul hiε).rpow hL).const_mul hB |>.congr
    fun M _ => ?_
  rw [os37K, div_eq_mul_one_div (os37C s t M * os37Kseed s t M)]

theorem polyBd_os37Phi {s t σ₀ κ : ℝ} (hs : 0 < s) (hσ₀ : 0 ≤ σ₀) (k : ℕ) {B L : ℝ} (hB : 0 ≤ B)
    (hL : 0 ≤ L) : PolyBd (os37Phi s t σ₀ κ k B L) := by
  have hC₂ : PolyBd fun M => os37K s t k B L M * 6 ^ σ₀ / (os37m s M / 2) :=
    (((polyBd_os37K hs t k hB hL).mul (PolyBd.const (c := 6 ^ σ₀) (by positivity))).mul
      ((polyBd_inv_os37m hs).const_mul zero_le_two)).congr fun M _ => by
        rw [div_div_eq_mul_div, mul_div_assoc, div_eq_mul_one_div 2 (os37m s M), mul_comm (2 : ℝ)]
  have hΛ : PolyBd fun M => (6 / os37ℓ s M) ^ σ₀ :=
    (((polyBd_inv_os37ℓ hs).const_mul (by norm_num : (0 : ℝ) ≤ 6)).congr fun M _ => by
      rw [div_eq_mul_one_div 6]).rpow hσ₀
  have hT : PolyBd fun M =>
      os39Const κ σ₀ (s + t) M (os37K s t k B L M * 6 ^ σ₀ / (os37m s M / 2)) (6 / os37ℓ s M) := by
    refine ((((PolyBd.const zero_le_one).add ((hC₂.mul hΛ).mul (PolyBd.const (c := (energyConst κ σ₀).toReal) ENNReal.toReal_nonneg))).const_mul
      (by positivity : (0 : ℝ) ≤ 4 ^ κ)).mul ((PolyBd.const zero_le_one).add
      ((PolyBd.id'.const_mul (by norm_num : (0 : ℝ) ≤ 4)).mul
      (PolyBd.const (c := (energyConst κ (s + t)).toReal) ENNReal.toReal_nonneg)))).const_mul zero_le_two |>.congr fun M _ => ?_
    rw [os39Const]
  refine ((hT.const_mul (by norm_num : (0 : ℝ) ≤ 5)).mul (polyBd_inv_os37ℓ hs)).congr fun M _ => ?_
  rw [os37Phi, div_eq_mul_one_div _ (os37ℓ s M)]

/-! ### Helpers -/

theorem prodPlane_rect_compl_null (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hμ : μ Aᶜ = 0) (hν : ν Bᶜ = 0) :
    prodPlane μ ν {z | z.ofLp 0 ∈ A ∧ z.ofLp 1 ∈ B}ᶜ = 0 := by
  have hm : MeasurableSet {z : PlanePoint | z.ofLp 0 ∈ A ∧ z.ofLp 1 ∈ B} :=
    (measurable_ofLp_zero hA).inter (measurable_ofLp_one hB)
  rw [prodPlane_apply μ ν hm.compl]
  refine measure_mono_null (t := Aᶜ ×ˢ univ ∪ univ ×ˢ Bᶜ) ?_ (measure_union_null ?_ ?_)
  · intro p hp
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, pt2_ofLp_zero, pt2_ofLp_one, not_and_or] at hp
    rcases hp with h | h
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  · rw [Measure.prod_prod, hμ, zero_mul]
  · rw [Measure.prod_prod, hν, mul_zero]

theorem ball_le_min_one {ρ : Measure PlanePoint} [IsProbabilityMeasure ρ] {u C : ℝ} (hC : 1 ≤ C)
    (h : ∀ z r, 0 < r → ρ (ball z r) ≤ ENNReal.ofReal (C * r ^ u)) (hu : 0 ≤ u) (z : PlanePoint) (r : ℝ)
    (hr : 0 < r) : ρ (ball z r) ≤ ENNReal.ofReal (C * r ^ min u 1) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · refine (h z r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (min_le_left _ _)) (by linarith)
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 ≤ r ^ min u 1 := Real.one_le_rpow hr1.le (le_min hu zero_le_one)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C * r ^ min u 1 := mul_le_mul hC this zero_le_one (by linarith)

/-! ### Proposition 3.7 for measures -/

/-- **Orponen–Shmerkin, Proposition 3.7, continuous core.** -/
theorem os_prop_37_measures {s t σ₀ κ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hσ₀ : 0 < σ₀) (hσ₀st : σ₀ < min (s + t) 1) (hκ : 0 < κ) (hκσ : κ < σ₀) :
    ∃ Φ : ℝ → ℝ, PolyBd Φ ∧ ∀ M : ℝ, 1 ≤ M → 0 < Φ M ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
        [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      μ₁ (Icc (-3) 3)ᶜ = 0 → μ₂ (Icc (-3) 3)ᶜ = 0 → ν₁ (Icc (-3) 3)ᶜ = 0 → ν₂ (Icc (-3) 3)ᶜ = 0 →
      (∀ x r : ℝ, 0 < r → μ₁ (ball x r) ≤ ENNReal.ofReal (M * r ^ s)) →
      (∀ x r : ℝ, 0 < r → μ₂ (ball x r) ≤ ENNReal.ofReal (M * r ^ s)) →
      (∀ x r : ℝ, 0 < r → ν₁ (ball x r) ≤ ENNReal.ofReal (M * r ^ t)) →
      (∀ x r : ℝ, 0 < r → ν₂ (ball x r) ≤ ENNReal.ofReal (M * r ^ t)) →
      ∀ {P : Finset (ℤ × ℤ)}, P.Nonempty →
      (∀ x ∈ cellUnion2 δ P, ∀ r : ℝ, δ ≤ r →
        volume (cellUnion2 δ P ∩ ball x r) ≤ ENNReal.ofReal (M * r ^ (s + t)) * volume (cellUnion2 δ P)) →
      ∀ {E : Set (PlanePoint × PlanePoint)}, MeasurableSet E →
      ENNReal.ofReal (1 / M) ≤ ((prodPlane μ₂ ν₂).prod (prodPlane μ₁ ν₁)) E →
      ∃ p ∈ E, ∀ Q : Finset (ℤ × ℤ), Q ⊆ P → Q.Nonempty → ∀ a : ℝ, 0 < a → a * P.card ≤ Q.card →
        a ^ 2 * δ ^ (-κ) / Φ M ≤ deltaCount δ (configForm p '' cellUnion2 δ Q) := by
  obtain ⟨k, B₃, L₃, hB₃, hL₃, h36⟩ := os_prop_36_poly (t := min s t) (s := min (s + t) 1) (σ := σ₀)
    (lt_min hs ht) hσ₀ hσ₀st (min_le_right _ _)
  refine ⟨os37Phi s t σ₀ κ k B₃ L₃, polyBd_os37Phi hs hσ₀.le k (by linarith) hL₃, fun M hM => ?_⟩
  have hM0 : 0 < M := by linarith
  have hℓ := os37ℓ_pos hs hM
  have hℓ1 : os37ℓ s M ≤ 1 := (os37ℓ_le_half hs hM).trans (by norm_num)
  have hm' := os37m_pos hs hM
  have hm'1 := os37m_le hs hM
  have hsmall : M * (2 * os37ℓ s M) ^ s ≤ 1 / M / 2 := (os37_small hs hM).le
  set ℓ := os37ℓ s M with hℓdef
  set m' := os37m s M with hm'def
  have hMm : M ≤ M / m' := le_div_self hM0.le hm' (hm'1.trans (by norm_num))
  have hC : 1 ≤ os37C s t M := (le_max_left _ _).trans (le_max_left _ _)
  have hKseed : 1 ≤ os37Kseed s t M := by
    have h7 : 1 ≤ (7 : ℝ) ^ min s t := Real.one_le_rpow (by norm_num) (le_min hs.le ht.le)
    have : 1 ≤ M / m' := hM.trans hMm
    unfold os37Kseed
    calc (1 : ℝ) = 2 * 1 * 1 / 2 := by ring
      _ ≤ 2 * (M / m') * 7 ^ min s t := by
          have := mul_le_mul this h7 zero_le_one (by linarith); nlinarith
  have hε : 0 < os37ε s k M := by unfold os37ε; positivity
  set K'' := os37K s t k B₃ L₃ M with hK''def
  have hK'' : 0 ≤ K'' := by
    unfold K'' os37K
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg (by nlinarith) hε.le) _)
  have hC₂ : 0 ≤ K'' * 6 ^ σ₀ / (m' / 2) := by positivity
  have hT := os39Const_pos (κ := κ) (α := σ₀) (β := s + t) hM0.le hC₂ (by positivity : (0 : ℝ) ≤ 6 / ℓ)
  refine ⟨div_pos (mul_pos (by norm_num) hT) hℓ, ?_⟩
  intro δ hδ μ₁ μ₂ ν₁ ν₂ _ _ _ _ hμ₁I hμ₂I hν₁I hν₂I hμ₁ hμ₂ hν₁ hν₂ P hP hPE E hE hEm
  -- separating the supports
  obtain ⟨I, K, hI, hK, hIsub, hKsub, hsep, hμ₁Im, hμ₂Km, hEm'⟩ :=
    os37_separate hℓ hℓ1 (by positivity : (0 : ℝ) < 1 / M) hμ₁I hμ₂I hμ₁ hsmall hE hEm
  have hμ₁I0 : μ₁ I ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hm') hμ₁Im).ne'
  have hμ₂K0 : μ₂ K ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hm') hμ₂Km).ne'
  have := isProbabilityMeasure_normRestrict μ₁ hμ₁I0
  have := isProbabilityMeasure_normRestrict μ₂ hμ₂K0
  have hμb₁ := normRestrict_ball_le hm' hμ₁Im hμ₁
  have hμb₂ := normRestrict_ball_le hm' hμ₂Km hμ₂
  have hν₁' : ∀ x r : ℝ, 0 < r → ν₁ (ball x r) ≤ ENNReal.ofReal (M / m' * r ^ t) := fun x r hr =>
    (hν₁ x r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMm (by positivity)))
  have hν₂' : ∀ x r : ℝ, 0 < r → ν₂ (ball x r) ≤ ENNReal.ofReal (M / m' * r ^ t) := fun x r hr =>
    (hν₂ x r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMm (by positivity)))
  set ρ₁ := prodPlane (normRestrict μ₁ I) ν₁
  set ρ₂ := prodPlane (normRestrict μ₂ K) ν₂
  have hM₁ : 1 ≤ M / m' * M := one_le_mul_of_one_le_of_one_le (hM.trans hMm) hM
  have hρ₁F := ball_le_min_one (ρ := ρ₁) hM₁
    (fun z r hr => prodPlane_ball_le (by positivity) hμb₁ hν₁ z hr) (by positivity)
  have hρ₂F := ball_le_min_one (ρ := ρ₂) hM₁
    (fun z r hr => prodPlane_ball_le (by positivity) hμb₂ hν₂ z hr) (by positivity)
  have hst1 : min s t ≤ 1 := (min_le_left _ _).trans hs1
  have hρ₁T := prodPlane_tube_le hs ht hst1 (hM.trans hMm) hμb₁ hν₁'
  have hρ₂T := prodPlane_tube_le hs ht hst1 (hM.trans hMm) hμb₂ hν₂'
  -- the supports
  set Z₁ : Set PlanePoint := {z | z.ofLp 0 ∈ I ∧ z.ofLp 1 ∈ Icc (-3) 3} with hZ₁def
  set Z₂ : Set PlanePoint := {z | z.ofLp 0 ∈ K ∧ z.ofLp 1 ∈ Icc (-3) 3} with hZ₂def
  have hZ₁ : MeasurableSet Z₁ := (measurable_ofLp_zero hI).inter (measurable_ofLp_one measurableSet_Icc)
  have hZ₂ : MeasurableSet Z₂ := (measurable_ofLp_zero hK).inter (measurable_ofLp_one measurableSet_Icc)
  have hρ₁Z : ρ₁ Z₁ᶜ = 0 :=
    prodPlane_rect_compl_null _ _ hI measurableSet_Icc (normRestrict_compl_null μ₁ subset_rfl hI) hν₁I
  have hρ₂Z : ρ₂ Z₂ᶜ = 0 :=
    prodPlane_rect_compl_null _ _ hK measurableSet_Icc (normRestrict_compl_null μ₂ subset_rfl hK) hν₂I
  have hZb : ∀ {A : Set ℝ}, A ⊆ Icc (-3) 3 →
      {z : PlanePoint | z.ofLp 0 ∈ A ∧ z.ofLp 1 ∈ Icc (-3) 3} ⊆ box3 := by
    intro A hA z hz
    exact ⟨abs_le.2 (hA hz.1), abs_le.2 hz.2⟩
  have hsepZ : ∀ x ∈ Z₂, ∀ y ∈ Z₁, ℓ ≤ ‖y - x‖ := by
    intro x hx y hy
    refine (hsep _ hy.1 _ hx.1).trans ?_
    have := abs_ofLp_zero_le_norm (y - x)
    simpa using this
  -- thin tubes from Proposition 3.6
  have hS := oswPairSetting_box3 (μ := ρ₂) (ν := ρ₁) hZ₂ hZ₁ (hZb hKsub) (hZb hIsub) hρ₂Z hρ₁Z hℓ hsepZ
    (lt_min (by linarith) zero_lt_one) hρ₂F hρ₁F
  have h5 : 5 ^ k * os37ε s k M = m' / 2 := by
    unfold os37ε; rw [← hm'def]; field_simp
  have h510 : 5 ^ k * os37ε s k M ≤ 1 / 10 := by rw [h5]; linarith
  have hε1 : 1 - os37ε s k M ≤ 1 := by linarith
  have seed21 : OSWThin (ρ₂.map box3Hom) (ρ₁.map box3Hom) (min s t) (os37Kseed s t M) (1 - os37ε s k M) :=
    (oswThin_one_of_tube_bound fun x e he r hr => map_box3Hom_tube_le hρ₁T x e he hr).mono_c hε1
  have seed12 : OSWThin (ρ₁.map box3Hom) (ρ₂.map box3Hom) (min s t) (os37Kseed s t M) (1 - os37ε s k M) :=
    (oswThin_one_of_tube_bound fun x e he r hr => map_box3Hom_tube_le hρ₂T x e he hr).mono_c hε1
  obtain ⟨h21, -⟩ := h36 _ _ _ _ _ _ _ hS hKseed hε h510 seed21 seed12
  obtain ⟨G, hG, hGm, hGb⟩ := h21.of_map_box3Hom hσ₀.le hK''
  rw [h5] at hGm
  -- the good pairs
  set Ω := ρ₂.prod ρ₁
  set A := G ∩ E ∩ (Z₂ ×ˢ Z₁) with hAdef
  have hA : MeasurableSet A := (hG.inter hE).inter (hZ₂.prod hZ₁)
  have hΩA : ENNReal.ofReal (m' / 2) ≤ Ω A := by
    have hGc : Ω Gᶜ ≤ ENNReal.ofReal (m' / 2) := by
      rw [prob_compl_eq_one_sub hG]
      calc 1 - Ω G ≤ 1 - ENNReal.ofReal (1 - m' / 2) := tsub_le_tsub_left hGm 1
        _ = ENNReal.ofReal (m' / 2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]; congr 1; ring
    have hWc : Ω (Z₂ ×ˢ Z₁)ᶜ = 0 := by
      rw [compl_prod_eq_union]
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hρ₂Z, zero_mul]
      · rw [Measure.prod_prod, hρ₁Z, mul_zero]
    have hcov : E ⊆ A ∪ Gᶜ ∪ (Z₂ ×ˢ Z₁)ᶜ := by
      intro p hp
      by_cases hpG : p ∈ G
      · by_cases hpW : p ∈ Z₂ ×ˢ Z₁
        · exact Or.inl (Or.inl ⟨⟨hpG, hp⟩, hpW⟩)
        · exact Or.inr hpW
      · exact Or.inl (Or.inr hpG)
    have h1 : ENNReal.ofReal m' ≤ Ω A + ENNReal.ofReal (m' / 2) := by
      calc ENNReal.ofReal m' ≤ Ω E := hEm'
        _ ≤ Ω (A ∪ Gᶜ ∪ (Z₂ ×ˢ Z₁)ᶜ) := measure_mono hcov
        _ ≤ Ω A + Ω Gᶜ + Ω (Z₂ ×ˢ Z₁)ᶜ :=
            (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
        _ ≤ Ω A + ENNReal.ofReal (m' / 2) := by rw [hWc, add_zero]; gcongr
    have h2 : ENNReal.ofReal m' = ENNReal.ofReal (m' / 2) + ENNReal.ofReal (m' / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [h2] at h1
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h1
  -- choosing `x` by Fubini
  have hint : ∫⁻ x, ρ₁ (Prod.mk x ⁻¹' A) ∂ρ₂ ≠ ⊤ := by
    rw [← Measure.prod_apply hA]; exact measure_ne_top _ _
  obtain ⟨x, hx⟩ := exists_lintegral_le hint
  rw [← Measure.prod_apply hA] at hx
  set F := Prod.mk x ⁻¹' A with hFdef
  have hρF : ENNReal.ofReal (m' / 2) ≤ ρ₁ F := hΩA.trans hx
  obtain ⟨z₀, hz₀⟩ := nonempty_of_measure_ne_zero
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) hρF).ne'
  have hxZ : x ∈ Z₂ := hz₀.2.1
  have hFx : ∀ z ∈ F, ℓ ≤ |z.ofLp 0 - x.ofLp 0| ∧ |z.ofLp 0 - x.ofLp 0| ≤ 6 ∧
      |z.ofLp 1 - x.ofLp 1| ≤ 6 := by
    intro z hz
    have hzZ : z ∈ Z₁ := hz.2.2
    have hz0 := hIsub hzZ.1
    have hx0 := hKsub hxZ.1
    have hz1 := hzZ.2
    have hx1 := hxZ.2
    rw [mem_Icc] at hz0 hx0 hz1 hx1
    exact ⟨hsep _ hzZ.1 _ hxZ.1, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have htube : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ρ₁ (pinLineTube x e r ∩ F) ≤ ENNReal.ofReal (K'' * r ^ σ₀) := fun e he r hr =>
    (measure_mono (inter_subset_inter_right _ fun z hz => hz.1.1)).trans (hGb x e he r hr)
  -- choosing `z` by Proposition 3.9
  have hκβ : κ < s + t := by linarith [min_le_left (s + t) 1]
  obtain ⟨z, hzF, hcount⟩ := os37_slope_step hδ hκ (α := σ₀) (β := s + t) (C₁ := M) (K := K'')
    (m := m' / 2) hκσ hκβ (by linarith) hM0.le hK'' (by positivity) hℓ hℓ1 hP hPE hρF hFx htube
  refine ⟨(x, z), hzF.1.2, fun Q hQP hQ a ha hcard => ?_⟩
  have h := hcount Q hQP hQ a ha hcard
  calc a ^ 2 * δ ^ (-κ) / os37Phi s t σ₀ κ k B₃ L₃ M
      = ℓ * (a ^ 2 * δ ^ (-κ)) / (5 * os39Const κ σ₀ (s + t) M (K'' * 6 ^ σ₀ / (m' / 2)) (6 / ℓ)) := by
        rw [show os37Phi s t σ₀ κ k B₃ L₃ M =
          5 * os39Const κ σ₀ (s + t) M (K'' * 6 ^ σ₀ / (m' / 2)) (6 / ℓ) / ℓ from rfl]
        field_simp
    _ ≤ _ := h

end Kolmogorov.PointToSet
