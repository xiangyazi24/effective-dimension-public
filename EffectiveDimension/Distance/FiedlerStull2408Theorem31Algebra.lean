/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408TealChords

/-!
# Fiedler–Stull (2408.00889), Lemmas 26–28 and Theorem 31: the algebra

With `α = min{D, 1 + σ}` and `κ = σ(α - σ)/α`:

* `fs2408C σ D = κ/(D - σ + 2κ) = (α - σ)σ/(αD + ασ - 2σ²)`: the ratio of Lemma 27.
* `fs2408Growth σ D c = ((σ - κ) - (σ - 2κ)c)/(1 - c)`: the teal growth rate when the left
  endpoint is at least `c b` (Lemma 28); at `c = fs2408C` it is
  `σ²(D + α - 2σ)/(αD - σ²)`.
* `fs2408Beta σ ρ = σ - (σ - ρ)/(1 + σ - ρ)`: the minimum over the yellow length `L` of
  `max{σL + ρ(r - L), σr - L}/r` (the end of the proof of Theorem 31).
* `fs2408Cmin σ D`: the least ratio for which Theorem 11 applies on long chords; it is
  strictly below `fs2408C σ D`, which is what Lemma 30 needs.

Printed version: in the proof of Lemma 27 the fourth line has `(α - σ)σ/D` where the
computation gives `(α - σ)σ/α`; the result (20) is the one stated.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- The ratio `c = κ/(D - σ + 2κ)` of Lemma 27. -/
def fs2408C (σ D : ℝ) : ℝ := fs2408Kappa σ D / (D - σ + 2 * fs2408Kappa σ D)

/-- The teal growth rate of Lemma 28 for left endpoints at least `c b`. -/
def fs2408Growth (σ D c : ℝ) : ℝ :=
  ((σ - fs2408Kappa σ D) - (σ - 2 * fs2408Kappa σ D) * c) / (1 - c)

/-- `β(ρ) = σ - (σ - ρ)/(1 + σ - ρ)`. -/
def fs2408Beta (σ ρ : ℝ) : ℝ := σ - (σ - ρ) / (1 + σ - ρ)

/-- The slope `σ(1 + σ - α)` on the left of the hypothesis of Theorem 11. -/
def fs2408Slope (σ D : ℝ) : ℝ := σ * (1 + σ - fs2408Alpha σ D)

/-- The least ratio at which Theorem 11 applies. -/
def fs2408Cmin (σ D : ℝ) : ℝ :=
  fs2408Slope σ D / (fs2408Weight σ D + fs2408Slope σ D)

/-- The bound of Theorem 31. -/
def fs2408Bound (σ D : ℝ) : ℝ :=
  fs2408Beta σ (σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) /
    (fs2408Alpha σ D * D - σ ^ 2))

section

variable {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D)
include hσ hσ1 hσD

private theorem den_pos : 0 < D - σ + 2 * fs2408Kappa σ D := by
  have := (fs2408_kappa_bounds hσ hσ1 hσD).1; linarith

theorem fs2408C_bounds : 0 < fs2408C σ D ∧ fs2408C σ D ≤ 1 / 2 := by
  have hk := (fs2408_kappa_bounds hσ hσ1 hσD).1
  have hd := den_pos hσ hσ1 hσD
  unfold fs2408C
  refine ⟨div_pos hk hd, ?_⟩
  rw [div_le_iff₀ hd]; linarith

omit hσ1 hσD in
theorem fs2408_slope_nonneg : 0 ≤ fs2408Slope σ D := by
  unfold fs2408Slope
  have : fs2408Alpha σ D ≤ 1 + σ := min_le_right _ _
  exact mul_nonneg hσ.le (by linarith)

theorem fs2408Cmin_lt_C : 0 ≤ fs2408Cmin σ D ∧ fs2408Cmin σ D < fs2408C σ D := by
  have hs := fs2408_slope_nonneg (D := D) hσ
  obtain ⟨hW, -⟩ := fs2408_weight_pos hσ hσ1 hσD
  have hd := den_pos hσ hσ1 hσD
  refine ⟨div_nonneg hs (by linarith), ?_⟩
  unfold fs2408Cmin fs2408C
  rw [div_lt_div_iff₀ (by linarith) hd]
  unfold fs2408Slope fs2408Weight fs2408Kappa
  unfold fs2408Alpha
  rcases le_total D (1 + σ) with h | h
  · rw [min_eq_left h]
    have hD : 0 < D := by linarith
    rw [div_eq_mul_inv]
    have hDi : D * D⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
    have hpos : 0 < σ * (D - σ) * D⁻¹ := by
      have : 0 < D⁻¹ := inv_pos.mpr hD
      positivity
    nlinarith [mul_pos hpos (show 0 < D - σ by linarith), mul_pos hpos hσ,
      mul_pos (mul_pos hpos hσ) (show 0 < D - σ by linarith)]
  · rw [min_eq_right h]
    have h1 : 0 < 1 + σ := by linarith
    have hk : 0 < σ * (1 + σ - σ) / (1 + σ) := by
      apply div_pos <;> nlinarith
    have hW' : 0 < 1 + σ + σ + σ ^ 2 - σ * (1 + σ) := by nlinarith
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    have : 0 < σ * (1 + σ - σ) / (1 + σ) * (1 + σ + σ + σ ^ 2 - σ * (1 + σ)) :=
      mul_pos hk hW'
    linarith

omit hσ hσ1 hσD in
/-- `g(c)(1 - c) = (σ - κ) - (σ - 2κ) c` and `g(c) + 2κ - σ = κ/(1 - c)`. -/
theorem fs2408Growth_identities {c : ℝ} (hc : c < 1) :
    fs2408Growth σ D c * (1 - c) = (σ - fs2408Kappa σ D) - (σ - 2 * fs2408Kappa σ D) * c ∧
    fs2408Growth σ D c + 2 * fs2408Kappa σ D - σ = fs2408Kappa σ D / (1 - c) := by
  have h1 : (1 - c) ≠ 0 := by linarith
  unfold fs2408Growth
  constructor
  · field_simp
  · field_simp; ring

theorem fs2408Growth_bounds {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) :
    0 < fs2408Growth σ D c ∧ fs2408Growth σ D c ≤ σ := by
  obtain ⟨hk, hkσ, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  obtain ⟨-, h2⟩ := fs2408Growth_identities (σ := σ) (D := D) (c := c) (by linarith)
  have hq : fs2408Kappa σ D ≤ fs2408Kappa σ D / (1 - c) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hq2 : fs2408Kappa σ D / (1 - c) ≤ 2 * fs2408Kappa σ D := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  constructor <;> linarith

/-- Lemma 28, the algebra: for `a ≥ c b`, `σ(b - a) - κ(b - 2a) ≥ g(c)(b - a)`. -/
theorem fs2408_lemma28_algebra {c a b : ℝ} (_hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    (ha : c * b ≤ a) :
    fs2408Growth σ D c * (b - a) ≤ σ * (b - a) - fs2408Kappa σ D * (b - 2 * a) := by
  obtain ⟨hk, -, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  obtain ⟨h1, h2⟩ := fs2408Growth_identities (σ := σ) (D := D) (c := c) (by linarith)
  have hq : 0 ≤ fs2408Kappa σ D / (1 - c) := div_nonneg hk.le (by linarith)
  have key : σ * (b - a) - fs2408Kappa σ D * (b - 2 * a) - fs2408Growth σ D c * (b - a) =
      (fs2408Growth σ D c + 2 * fs2408Kappa σ D - σ) * (a - c * b) := by
    linear_combination (-b) * h1
  rw [h2] at key
  nlinarith [mul_nonneg hq (show 0 ≤ a - c * b by linarith)]

/-- Lemma 28 at `c = fs2408C`: the printed rate `σ²(D + α - 2σ)/(αD - σ²)`. -/
theorem fs2408Growth_C :
    fs2408Growth σ D (fs2408C σ D) =
      σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) / (fs2408Alpha σ D * D - σ ^ 2) := by
  obtain ⟨hα, hα2⟩ := fs2408_alpha_bounds hσ1 hσD
  have hd := den_pos hσ hσ1 hσD
  have hc := fs2408C_bounds hσ hσ1 hσD
  set α := fs2408Alpha σ D with hαdef
  have hαD : 0 < α * D - σ ^ 2 := by nlinarith
  have hα0 : α ≠ 0 := by linarith
  set κ := fs2408Kappa σ D with hκdef
  have hκ : κ = σ * (α - σ) / α := rfl
  set E := D - σ + 2 * κ with hEdef
  set c := fs2408C σ D with hcdef
  have hcE : c * E = κ := by
    rw [hcdef]; unfold fs2408C; rw [← hκdef, ← hEdef]; field_simp
  obtain ⟨h1, -⟩ := fs2408Growth_identities (σ := σ) (D := D) (c := c) (by linarith [hc.2])
  rw [← hκdef] at h1
  set g := fs2408Growth σ D c
  have hαE : α * (E - κ) = α * D - σ ^ 2 := by
    rw [hEdef, hκ]; field_simp; ring
  have hfin : α * ((σ - κ) * E - (σ - 2 * κ) * κ) = σ ^ 2 * (D + α - 2 * σ) := by
    rw [hEdef, hκ]; field_simp; ring
  rw [eq_div_iff hαD.ne', ← hαE, ← hfin, ← hcE]
  have : E - c * E = E * (1 - c) := by ring
  rw [this]
  calc g * (α * (E * (1 - c))) = α * E * (g * (1 - c)) := by ring
    _ = α * E * ((σ - κ) - (σ - 2 * κ) * c) := by rw [h1]
    _ = α * ((σ - κ) * E - (σ - 2 * κ) * (c * E)) := by ring
    _ = α * ((σ - c * E) * E - (σ - 2 * (c * E)) * (c * E)) := by rw [hcE]

/-- Lemma 27, the algebra: the condition of (17) at the left endpoint `a` with the
two-sided strips for the profile gives `a ≥ (c - ξ) b` for large `b`. -/
theorem fs2408_lemma27_algebra {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ c₀ : ℝ, 0 ≤ c₀ → ∃ B₀ : ℝ, ∀ a b Fa Fb γ : ℝ,
      0 ≤ γ → γ ≤ γ₀ → B₀ ≤ b → 0 ≤ a →
      Fa ≤ (D + γ) * a + c₀ → (σ - γ) * b - c₀ ≤ Fb →
      Fb - σ * (b - a) + fs2408Kappa σ D * (b - 2 * a) ≤ Fa →
      (fs2408C σ D - ξ) * b ≤ a := by
  have hd := den_pos hσ hσ1 hσD
  set E := D - σ + 2 * fs2408Kappa σ D with hE
  have hc := fs2408C_bounds hσ hσ1 hσD
  have hcE : fs2408C σ D * E = fs2408Kappa σ D := by
    unfold fs2408C; rw [← hE]; field_simp
  refine ⟨E * ξ / 4, by positivity, fun c₀ hc₀ => ⟨4 * c₀ / (E * ξ) + 1, ?_⟩⟩
  intro a b Fa Fb γ hγ hγ₀ hb ha hFa hFb hcond
  have hEξ : 0 < E * ξ := by positivity
  have hb0 : 0 < b := by
    have : 0 ≤ 4 * c₀ / (E * ξ) := by positivity
    linarith
  have hcb : 4 * c₀ ≤ E * ξ * b := by
    have h := (div_le_iff₀ hEξ).mp (show 4 * c₀ / (E * ξ) ≤ b by linarith)
    linarith
  -- `(E + γ) a ≥ (κ - γ) b - 2 c₀`
  have hmain : (E + γ) * a ≥ (fs2408Kappa σ D - γ) * b - 2 * c₀ := by
    rw [hE]; nlinarith
  have hcξ : fs2408C σ D - ξ ≤ 1 := by linarith [hc.2]
  have hlhs : (E + γ) * ((fs2408C σ D - ξ) * b) ≤
      (fs2408Kappa σ D - E * ξ + γ) * b := by
    have : (E + γ) * (fs2408C σ D - ξ) ≤ fs2408Kappa σ D - E * ξ + γ := by
      nlinarith
    nlinarith
  have hγb : 2 * γ * b ≤ E * ξ * b / 2 := by
    have : 2 * γ ≤ E * ξ / 2 := by linarith
    nlinarith
  have hfin : (E + γ) * ((fs2408C σ D - ξ) * b) ≤ (E + γ) * a := by nlinarith
  exact le_of_mul_le_mul_left hfin (by linarith)

/-- The margin of Theorem 11 on teal intervals with ratio at least `cmin + ξ`. -/
theorem fs2408_margin {ξ c a b : ℝ} (hc : fs2408Cmin σ D + ξ ≤ c) (hb : 0 ≤ b)
    (ha : c * b ≤ a) :
    fs2408Slope σ D * (b - a) + (fs2408Weight σ D + fs2408Slope σ D) * ξ * b ≤
      fs2408Weight σ D * a := by
  have hs := fs2408_slope_nonneg (D := D) hσ
  obtain ⟨hW, -⟩ := fs2408_weight_pos hσ hσ1 hσD
  have hsum : 0 < fs2408Weight σ D + fs2408Slope σ D := by linarith
  have hcm : (fs2408Weight σ D + fs2408Slope σ D) * fs2408Cmin σ D = fs2408Slope σ D := by
    unfold fs2408Cmin; field_simp
  have h1 : (fs2408Weight σ D + fs2408Slope σ D) * ((fs2408Cmin σ D + ξ) * b) ≤
      (fs2408Weight σ D + fs2408Slope σ D) * a :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc hb).trans ha) hsum.le
  nlinarith

end

/-- The optimisation over the yellow length: `β(ρ) r ≤ max{σL + ρ(r - L), σr - L}`. -/
theorem fs2408Beta_le_max {σ ρ L r : ℝ} (_hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) :
    fs2408Beta σ ρ * r ≤ max (σ * L + ρ * (r - L)) (σ * r - L) := by
  have hden : 0 < 1 + σ - ρ := by linarith
  set l := 1 / (1 + σ - ρ) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hden]; linarith
  have hconv : fs2408Beta σ ρ * r =
      l * (σ * L + ρ * (r - L)) + (1 - l) * (σ * r - L) := by
    rw [hl]; unfold fs2408Beta; field_simp; ring
  rw [hconv]
  have h1 := le_max_left (σ * L + ρ * (r - L)) (σ * r - L)
  have h2 := le_max_right (σ * L + ρ * (r - L)) (σ * r - L)
  nlinarith

/-- Continuity of the bound in the slack of Lemma 27. -/
theorem fs2408_bound_continuousAt {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D) :
    ContinuousAt (fun ξ : ℝ => fs2408Beta σ (fs2408Growth σ D (fs2408C σ D - ξ))) 0 := by
  have hc := fs2408C_bounds hσ hσ1 hσD
  have hg := fs2408Growth_bounds hσ hσ1 hσD (c := fs2408C σ D) hc.1.le hc.2
  have h1 : ContinuousAt (fun ξ : ℝ => fs2408Growth σ D (fs2408C σ D - ξ)) 0 := by
    unfold fs2408Growth
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [sub_zero]; linarith [hc.2]
  unfold fs2408Beta
  apply ContinuousAt.sub continuousAt_const
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  simp only [sub_zero]; linarith [hg.2]

/-- The bound of Theorem 31 in the printed form. -/
theorem fs2408Bound_closed {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D) :
    fs2408Bound σ D = σ * (1 - (fs2408Alpha σ D * D - σ * (D + fs2408Alpha σ D - σ)) /
      ((σ + 1) * (fs2408Alpha σ D * D - σ ^ 2) -
        σ ^ 2 * (fs2408Alpha σ D + D - 2 * σ))) := by
  obtain ⟨hα, hα2⟩ := fs2408_alpha_bounds hσ1 hσD
  have hαD : 0 < fs2408Alpha σ D * D - σ ^ 2 := by nlinarith
  set α := fs2408Alpha σ D with hαdef
  have hN : 0 ≤ (α - σ) * (D - σ) := mul_nonneg (by linarith) (by linarith)
  have hden1 : 0 < 1 + σ - σ ^ 2 * (D + α - 2 * σ) / (α * D - σ ^ 2) := by
    have : σ ^ 2 * (D + α - 2 * σ) / (α * D - σ ^ 2) ≤ σ := by
      rw [div_le_iff₀ hαD]; nlinarith
    linarith
  have hden2 : (σ + 1) * (α * D - σ ^ 2) - σ ^ 2 * (α + D - 2 * σ) ≠ 0 := by
    have : 0 < (σ + 1) * (α * D - σ ^ 2) - σ ^ 2 * (α + D - 2 * σ) := by
      have h3 : σ ^ 2 * (D + α - 2 * σ) ≤ σ * (α * D - σ ^ 2) := by nlinarith
      nlinarith
    exact this.ne'
  set P := α * D - σ ^ 2 with hP
  set N := α * D - σ * (D + α - σ) with hN'
  set Den := (σ + 1) * (α * D - σ ^ 2) - σ ^ 2 * (α + D - 2 * σ) with hDen
  have e1 : σ - σ ^ 2 * (D + α - 2 * σ) / P = σ * N / P := by
    field_simp; rw [hP, hN']; ring
  have e2 : 1 + σ - σ ^ 2 * (D + α - 2 * σ) / P = Den / P := by
    field_simp; rw [hP, hDen]; ring
  unfold fs2408Bound fs2408Beta
  rw [← hαdef, ← hP, e1, e2, div_div_div_cancel_right₀ hαD.ne']
  field_simp

end

end Kolmogorov.PointToSet
