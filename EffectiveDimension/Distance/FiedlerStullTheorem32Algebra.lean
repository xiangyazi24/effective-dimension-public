/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Fiedler–Stull (2309.11701), §4.3–4.4: the algebra

The real-number inequalities behind Lemmas 25, 26 and 28 and the optimisation
over the yellow length at the end of Theorem 32. Throughout `1 < d ≤ D ≤ 2`.

* `fiedlerStullC`: the constant `c = d(D - 1)/(D² + D - d - 1)` of Lemma 26.
* `fiedlerStullC2`: `c₂ = d(2 - D)/(2 + d(2 - D))`, the left endpoint needed for
  (P2) of Theorem 16; Lemma 26 shows `c₂ < c`.
* `fiedlerStullGrowth t = (d - (d + 1 - D) t)/(D(1 - t))`: the growth rate of
  `K_s(y)` on a teal interval `[a, b]` with `a = t b` whose left end is cut by
  the line of (10). At `t = c` it is the constant `d(2D - d - 1)/(D² + D - Dd - 1)`
  of Lemma 28.
* `fiedlerStullBeta ρ = (d(1 - ρ) + ρ)/(2 - ρ)`: the minimum over the yellow
  length `L` of `max{d r - L, L + ρ(r - L)}`, divided by `r`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- Lemma 26's constant `d(D - 1)/(D² + D - d - 1)`. -/
def fiedlerStullC (d D : ℝ) : ℝ := d * (D - 1) / (D ^ 2 + D - d - 1)

/-- `d(2 - D)/(2 + d(2 - D))`: the smallest ratio `a/b` with `d(2 - D)(b - a) ≤ 2a`. -/
def fiedlerStullC2 (d D : ℝ) : ℝ := d * (2 - D) / (2 + d * (2 - D))

/-- The growth rate on a teal interval of ratio `t`. -/
def fiedlerStullGrowth (d D t : ℝ) : ℝ := (d - (d + 1 - D) * t) / (D * (1 - t))

/-- `(d(1 - ρ) + ρ)/(2 - ρ)`. -/
def fiedlerStullBeta (d ρ : ℝ) : ℝ := (d * (1 - ρ) + ρ) / (2 - ρ)

section

variable {d D : ℝ}

theorem fiedlerStull_Q_pos (hd : 1 < d) (hdD : d ≤ D) : 0 < D ^ 2 + D - d - 1 := by
  nlinarith

theorem fiedlerStullC_pos (hd : 1 < d) (hdD : d ≤ D) : 0 < fiedlerStullC d D := by
  unfold fiedlerStullC
  have := fiedlerStull_Q_pos hd hdD
  apply div_pos _ this
  nlinarith

theorem fiedlerStullC_lt_one (hd : 1 < d) (hdD : d ≤ D) : fiedlerStullC d D < 1 := by
  unfold fiedlerStullC
  have hQ := fiedlerStull_Q_pos hd hdD
  rw [div_lt_one hQ]
  nlinarith

theorem fiedlerStullC2_nonneg (hd : 1 < d) (hD2 : D ≤ 2) : 0 ≤ fiedlerStullC2 d D := by
  unfold fiedlerStullC2
  have : 0 ≤ d * (2 - D) := mul_nonneg (by linarith) (by linarith)
  positivity

/-- Lemma 26, second part: `c₂ < c`. -/
theorem fiedlerStullC2_lt_C (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2) :
    fiedlerStullC2 d D < fiedlerStullC d D := by
  unfold fiedlerStullC2 fiedlerStullC
  have hQ := fiedlerStull_Q_pos hd hdD
  have h2 : 0 ≤ d * (2 - D) := mul_nonneg (by linarith) (by linarith)
  rw [div_lt_div_iff₀ (by positivity) hQ]
  -- `d(2 - D) > 1 + D - D²`, after cancelling `d D`
  have key : 1 + D - D ^ 2 < d * (2 - D) := by nlinarith
  have hD : 0 < D := by linarith
  have inner : 0 < D * (d * (2 - D) - (1 + D - D ^ 2)) := mul_pos hD (by linarith)
  have e : d * (D - 1) * (2 + d * (2 - D)) - d * (2 - D) * (D ^ 2 + D - d - 1) =
      d * (D * (d * (2 - D) - (1 + D - D ^ 2))) := by ring
  have := mul_pos (show (0 : ℝ) < d by linarith) inner
  linarith

/-- Lemma 26, first part, as an inequality between reals: if `F_b ≤ F_a + G(b, a)`
and the strips `F_a ≤ (D + γ) a + c₀`, `(d - γ) b - c₀ ≤ F_b` hold, then
`a ≥ (c - κ) b` once `b` is large and `γ` is small. -/
theorem fiedlerStull_lemma26_algebra (hd : 1 < d) (hdD : d ≤ D) {κ : ℝ} (hκ : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ c₀ : ℝ, 0 ≤ c₀ → ∃ B₀ : ℝ, ∀ a b Fa Fb : ℝ, 0 ≤ a → B₀ ≤ b →
      Fa ≤ (D + γ) * a + c₀ → (d - γ) * b - c₀ ≤ Fb →
      Fb ≤ Fa + (d * b - (d + 1 - D) * a) / D →
      (fiedlerStullC d D - κ) * b ≤ a := by
  set Q := D ^ 2 + D - d - 1 with hQdef
  have hQ : 0 < Q := fiedlerStull_Q_pos hd hdD
  have hD : 0 < D := by linarith
  set c := fiedlerStullC d D with hcdef
  have hc : 0 < c := fiedlerStullC_pos hd hdD
  have hcQ : c * Q = d * (D - 1) := by
    rw [hcdef, fiedlerStullC]; exact div_mul_cancel₀ _ hQ.ne'
  refine ⟨κ * Q / (2 * D * (1 + c)), by positivity, ?_⟩
  set γ := κ * Q / (2 * D * (1 + c)) with hγdef
  have hγ : 0 < γ := by positivity
  have hγD : γ * D * (1 + c) = κ * Q / 2 := by
    rw [hγdef]; field_simp
  intro c₀ hc₀
  refine ⟨4 * c₀ * D / (κ * Q), ?_⟩
  intro a b Fa Fb ha hb hFa hFb hcond
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  -- multiply the condition by `D`
  have hcond' : D * Fb ≤ D * Fa + (d * b - (d + 1 - D) * a) := by
    have := mul_le_mul_of_nonneg_left hcond hD.le
    rw [mul_add, mul_div_cancel₀ _ hD.ne'] at this
    exact this
  -- `a (Q + γ D) ≥ b (d (D - 1) - γ D) - 2 c₀ D`
  have hmain : b * (d * (D - 1) - γ * D) - 2 * c₀ * D ≤ a * (Q + γ * D) := by
    have h1 := mul_le_mul_of_nonneg_left hFa hD.le
    have h2 := mul_le_mul_of_nonneg_left hFb hD.le
    have key := h2.trans (hcond'.trans (add_le_add_left h1 _))
    rw [hQdef]
    ring_nf at key ⊢
    linarith
  have hbB : κ * Q * b ≥ 4 * c₀ * D := by
    have := mul_le_mul_of_nonneg_left hb (show 0 ≤ κ * Q by positivity)
    rw [mul_div_cancel₀ _ (by positivity : κ * Q ≠ 0)] at this
    linarith
  have hlow : (c - κ) * b * (Q + γ * D) ≤ b * (d * (D - 1) - γ * D) - 2 * c₀ * D := by
    have e1 : (c - κ) * b * (Q + γ * D) =
        b * (c * Q) - κ * Q * b + (c - κ) * (γ * D) * b := by ring
    rw [e1, hcQ]
    have hκγ : (c - κ) * (γ * D) ≤ γ * D * c := by
      have : 0 ≤ κ * (γ * D) := by positivity
      linarith
    have hκγb := mul_le_mul_of_nonneg_right hκγ hb0
    have h3 : γ * D * (1 + c) * b = κ * Q / 2 * b := by rw [hγD]
    linarith
  have hpos : 0 < Q + γ * D := by positivity
  have := hlow.trans hmain
  exact le_of_mul_le_mul_right this hpos

/-- Lemma 28's algebra: on `[a, b]` with `a ≥ t b`, the line of (10) grows at
rate at least `fiedlerStullGrowth t`. -/
theorem fiedlerStull_lemma28_algebra (hd : 1 < d) (hdD : d ≤ D) {t a b : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hta : t * b ≤ a) (hab : a ≤ b) :
    fiedlerStullGrowth d D t * (b - a) ≤ (d * b - (d + 1 - D) * a) / D := by
  have hD : 0 < D := by linarith
  have h1t : 0 < 1 - t := by linarith
  set g := fiedlerStullGrowth d D t with hg
  have hgD : g * D * (1 - t) = d - (d + 1 - D) * t := by
    rw [hg, fiedlerStullGrowth]; field_simp
  have hgd : d ≤ g * D := by
    have : d * (1 - t) ≤ g * D * (1 - t) := by rw [hgD]; nlinarith
    exact le_of_mul_le_mul_right this h1t
  rw [le_div_iff₀ hD]
  -- write `a = t b + u`, `u ≥ 0`
  have hu : 0 ≤ a - t * b := by linarith
  have e : d * b - (d + 1 - D) * a - g * (b - a) * D =
      b * (d - (d + 1 - D) * t - g * D * (1 - t)) + (a - t * b) * (g * D - (d + 1 - D)) := by
    ring
  have hzero : d - (d + 1 - D) * t - g * D * (1 - t) = 0 := by rw [hgD]; ring
  have hslope : 0 ≤ g * D - (d + 1 - D) := by linarith
  nlinarith

theorem fiedlerStullGrowth_nonneg (hd : 1 < d) (hdD : d ≤ D) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) : 0 ≤ fiedlerStullGrowth d D t := by
  unfold fiedlerStullGrowth
  have hD : 0 < D := by linarith
  apply div_nonneg _ (mul_nonneg hD.le (by linarith))
  nlinarith

/-- Lemma 25's algebra: on the upper half `b ≤ 2 s`, the line of (10) lies
above the teal bound. -/
theorem fiedlerStull_lemma25_algebra (hd : 1 < d) (hdD : d ≤ D) {s b : ℝ}
    (hs : b ≤ 2 * s) (hsb : s ≤ b) : b - s ≤ (d * b - (d + 1 - D) * s) / D := by
  have hD : 0 < D := by linarith
  rw [le_div_iff₀ hD]
  nlinarith

/-- The Theorem 16 gain decreases in `s`. -/
theorem fiedlerStull_gain_antitone (hd : 1 < d) (hdD : d ≤ D) (hD2 : D ≤ 2) {s s' b : ℝ} (h : s ≤ s') :
    (d * b - (d + 1 - D) * s') / D ≤ (d * b - (d + 1 - D) * s) / D := by
  have hD : 0 < D := by linarith
  apply div_le_div_of_nonneg_right _ hD.le
  nlinarith

/-- The optimisation over the yellow length. -/
theorem fiedlerStull_beta_le_max {ρ L r : ℝ} (hρ1 : ρ ≤ 1) :
    fiedlerStullBeta d ρ * r ≤ max (d * r - L) (L + ρ * (r - L)) := by
  unfold fiedlerStullBeta
  have h2 : 0 < 2 - ρ := by linarith
  -- a convex combination of the two terms
  have hcomb : (d * (1 - ρ) + ρ) / (2 - ρ) * r =
      (1 - ρ) / (2 - ρ) * (d * r - L) + 1 / (2 - ρ) * (L + ρ * (r - L)) := by
    field_simp; ring
  rw [hcomb]
  set m := max (d * r - L) (L + ρ * (r - L))
  have hm1 : d * r - L ≤ m := le_max_left _ _
  have hm2 : L + ρ * (r - L) ≤ m := le_max_right _ _
  have hw1 : 0 ≤ (1 - ρ) / (2 - ρ) := div_nonneg (by linarith) h2.le
  have hw2 : 0 ≤ 1 / (2 - ρ) := by positivity
  have hsum : (1 - ρ) / (2 - ρ) + 1 / (2 - ρ) = 1 := by field_simp; ring
  have hm : (1 - ρ) / (2 - ρ) * m + 1 / (2 - ρ) * m = m := by
    rw [← add_mul, hsum, one_mul]
  linarith [mul_le_mul_of_nonneg_left hm1 hw1, mul_le_mul_of_nonneg_left hm2 hw2]

theorem fiedlerStullBeta_one (d : ℝ) : fiedlerStullBeta d 1 = 1 := by
  unfold fiedlerStullBeta; norm_num

/-- The bound is continuous in the ratio parameter: it is what lets the
`κ`-slack of Lemma 26 go to zero. -/
theorem fiedlerStull_bound_continuousAt (hd : 1 < d) (hdD : d ≤ D) :
    ContinuousAt (fun κ : ℝ =>
      fiedlerStullBeta d (min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)))) 0 := by
  have hD : 0 < D := by linarith
  have hc1 := fiedlerStullC_lt_one hd hdD
  have hden : D * (1 - (fiedlerStullC d D - 0)) ≠ 0 := by
    apply mul_ne_zero hD.ne'; linarith
  have hG : ContinuousAt (fun κ : ℝ => fiedlerStullGrowth d D (fiedlerStullC d D - κ)) 0 := by
    unfold fiedlerStullGrowth
    exact ContinuousAt.div (f := fun κ : ℝ => d - (d + 1 - D) * (fiedlerStullC d D - κ))
      (g := fun κ : ℝ => D * (1 - (fiedlerStullC d D - κ))) (by fun_prop) (by fun_prop) hden
  have hm : ContinuousAt (fun κ : ℝ =>
      min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))) 0 :=
    continuousAt_const.min hG
  unfold fiedlerStullBeta
  have hne : (2 : ℝ) - min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - 0)) ≠ 0 := by
    have := min_le_left (1 : ℝ) (fiedlerStullGrowth d D (fiedlerStullC d D - 0))
    intro h; linarith
  exact ContinuousAt.div
    (f := fun κ : ℝ => d * (1 - min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ))) +
      min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)))
    (g := fun κ : ℝ => 2 - min 1 (fiedlerStullGrowth d D (fiedlerStullC d D - κ)))
    ((continuousAt_const.mul (continuousAt_const.sub hm)).add hm)
    (continuousAt_const.sub hm) hne

/-- At `t = c`, the growth rate is Lemma 28's constant. -/
theorem fiedlerStullGrowth_C (hd : 1 < d) (hdD : d ≤ D) :
    fiedlerStullGrowth d D (fiedlerStullC d D) =
      d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) := by
  have hQ := fiedlerStull_Q_pos hd hdD
  have hD : 0 < D := by linarith
  have hQ' : 0 < D ^ 2 + D - D * d - 1 := by nlinarith
  have hc1 := fiedlerStullC_lt_one hd hdD
  have hcQ : fiedlerStullC d D * (D ^ 2 + D - d - 1) = d * (D - 1) := by
    unfold fiedlerStullC; exact div_mul_cancel₀ _ hQ.ne'
  set c := fiedlerStullC d D with hcdef
  clear_value c
  unfold fiedlerStullGrowth
  rw [div_eq_div_iff (mul_ne_zero hD.ne' (by linarith)) hQ'.ne']
  linear_combination (D - 1) * hcQ

/-- The closed form (29) of the bound, when the growth rate is below one. -/
theorem fiedlerStullBeta_closed (hd : 1 < d) (hdD : d ≤ D)
    (hρ : d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) < 1) :
    fiedlerStullBeta d (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)) =
      d * (1 - (D - 1) * (D - d) / (2 * D ^ 2 + (2 - 4 * d) * D + d ^ 2 + d - 2)) := by
  have hQ' : 0 < D ^ 2 + D - D * d - 1 := by nlinarith
  have hρmul : d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) * (D ^ 2 + D - D * d - 1) =
      d * (2 * D - d - 1) := div_mul_cancel₀ _ hQ'.ne'
  set ρ := d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) with hρdef
  clear_value ρ
  have hden : 2 * D ^ 2 + (2 - 4 * d) * D + d ^ 2 + d - 2 =
      (D ^ 2 + D - D * d - 1) * (2 - ρ) := by
    linear_combination hρmul
  have h2 : 0 < 2 - ρ := by linarith
  have hkey : (ρ - d) * (D ^ 2 + D - D * d - 1) = -(d * ((D - 1) * (D - d))) := by
    linear_combination hρmul
  unfold fiedlerStullBeta
  rw [hden, div_eq_iff h2.ne']
  have hQne : D ^ 2 + D - D * d - 1 ≠ 0 := hQ'.ne'
  have h2ne : 2 - ρ ≠ 0 := h2.ne'
  have e : d * (1 - (D - 1) * (D - d) / ((D ^ 2 + D - D * d - 1) * (2 - ρ))) * (2 - ρ) =
      d * (2 - ρ) - d * ((D - 1) * (D - d)) / (D ^ 2 + D - D * d - 1) := by
    field_simp
  have hfrac : d * ((D - 1) * (D - d)) / (D ^ 2 + D - D * d - 1) = d - ρ := by
    rw [div_eq_iff hQne]; linear_combination hkey
  rw [e, hfrac]; ring

/-- Observation 29: below the threshold `D ≤ ((3 + √5)d - 1 - √5)/2`, the
growth rate on teal intervals is at least one. -/
theorem fiedlerStull_observation29 (hd : 1 < d) (hdD : d ≤ D)
    (hD : D ≤ ((3 + Real.sqrt 5) * d - 1 - Real.sqrt 5) / 2) :
    1 ≤ d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1) := by
  have hQ' : 0 < D ^ 2 + D - D * d - 1 := by nlinarith
  rw [le_div_iff₀ hQ', one_mul]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  -- `D` lies between the two roots `((3 ∓ √5)d - 1 ± √5)/2`
  have hlow : ((3 - Real.sqrt 5) * d - 1 + Real.sqrt 5) / 2 ≤ D := by
    have : ((3 - Real.sqrt 5) * d - 1 + Real.sqrt 5) / 2 ≤ d := by nlinarith
    linarith
  have hfac : D ^ 2 - (3 * d - 1) * D + (d ^ 2 + d - 1) =
      (D - ((3 - Real.sqrt 5) * d - 1 + Real.sqrt 5) / 2) *
        (D - ((3 + Real.sqrt 5) * d - 1 - Real.sqrt 5) / 2) := by
    ring_nf; rw [h5]; ring
  have hprod : (D - ((3 - Real.sqrt 5) * d - 1 + Real.sqrt 5) / 2) *
      (D - ((3 + Real.sqrt 5) * d - 1 - Real.sqrt 5) / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

end

end

end Kolmogorov.PointToSet
