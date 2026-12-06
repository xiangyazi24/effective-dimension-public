/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rescaling of precision profiles under a monotone index change

A real sequence `g` that equals a sequence `f` evaluated along an index map
`m`, up to a logarithmic error, with `m r` within a logarithmic error of
`ρ r` and every value of `m` attained, has linear rates `ρ` times those of
`f`. The four transfer lemmas below move eventual and frequent lower and upper
linear bounds along such an index change.

Reference: D. M. Stull (2022), Theorem 9, rate assembly.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology

/-- A logarithmic error is eventually below any positive linear rate. -/
theorem dilution_logError_eventually (D ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      D * Real.logb 2 ((r : ℝ) + 2) + D ≤ ε * (r : ℝ) := by
  have h := (stullCopiedBlock_logarithm_tendsto_zero.const_mul D).add
    (tendsto_const_div_atTop_nhds_zero_nat D)
  rw [show D * 0 + 0 = 0 by ring] at h
  have h2 := (tendsto_order.1 h).2 ε hε
  filter_upwards [h2, eventually_gt_atTop 0] with r hr hr0
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have heq : D * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) + D / (r : ℝ) =
      (D * Real.logb 2 ((r : ℝ) + 2) + D) / (r : ℝ) := by
    field_simp
  have hr' : (D * Real.logb 2 ((r : ℝ) + 2) + D) / (r : ℝ) < ε := by
    rw [← heq]
    exact hr
  have := (div_lt_iff₀ hrpos).1 hr'
  linarith

/-- An index map within a logarithmic error of a positive multiple of the
precision tends to infinity. -/
theorem dilutionScale_tendsto {ρ C : ℝ} {m : ℕ → ℕ} (hρ : 0 < ρ)
    (hlower : ∀ r : ℕ,
      ρ * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤ (m r : ℝ)) :
    Tendsto m atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have h1 := dilution_logError_eventually C (ρ / 2) (by positivity)
  have h2 : ∀ᶠ r : ℕ in atTop, 2 * (b : ℝ) / ρ ≤ (r : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈2 * (b : ℝ) / ρ⌉₊] with r hr
    exact (Nat.le_ceil _).trans (by exact_mod_cast hr)
  filter_upwards [h1, h2] with r hr1 hr2
  have h3 : 2 * (b : ℝ) ≤ (r : ℝ) * ρ := (div_le_iff₀ hρ).1 hr2
  have h4 := hlower r
  have : (b : ℝ) ≤ (m r : ℝ) := by nlinarith only [hr1, h3, h4]
  exact_mod_cast this

/-- The index change `m` carries the profile `f` to the profile `g` with
linear rate `ρ`. -/
structure DilutionScale (f g : ℕ → ℝ) (ρ C : ℝ) (m : ℕ → ℕ) : Prop where
  nonneg : ∀ n, 0 ≤ f n
  rho_pos : 0 < ρ
  ext : ∀ r : ℕ,
    f (m r) ≤ g r + C * Real.logb 2 ((r : ℝ) + 2) + C
  ins : ∀ r : ℕ,
    g r ≤ f (m r) + C * Real.logb 2 ((r : ℝ) + 2) + C
  lower : ∀ r : ℕ,
    ρ * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤ (m r : ℝ)
  upper : ∀ r : ℕ, (m r : ℝ) ≤ ρ * (r : ℝ)
  hit : ∀ n : ℕ, ∃ r : ℕ, n ≤ r ∧ m r = n

namespace DilutionScale

variable {f g : ℕ → ℝ} {ρ C : ℝ} {m : ℕ → ℕ}

theorem tendsto (hS : DilutionScale f g ρ C m) : Tendsto m atTop atTop :=
  dilutionScale_tendsto hS.rho_pos hS.lower

theorem frequently_transfer (hS : DilutionScale f g ρ C m)
    {P : ℕ → Prop} (h : ∃ᶠ n : ℕ in atTop, P n) :
    ∃ᶠ r : ℕ in atTop, P (m r) := by
  choose idx hidx using hS.hit
  have hT : Tendsto idx atTop atTop :=
    tendsto_atTop_mono (fun n => (hidx n).1) tendsto_id
  refine hT.frequently ?_
  exact h.mono (fun n hn => by rw [(hidx n).2]; exact hn)

theorem eventually_ge (hS : DilutionScale f g ρ C m) {e : ℝ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      e * (m r : ℝ) ≤ f (m r) → 0 ≤ e → (e * ρ - ε) * (r : ℝ) ≤ g r := by
  filter_upwards [dilution_logError_eventually ((e + 1) * C) ε hε]
    with r hr hfm he
  have h1 := hS.ext r
  have h2 := hS.lower r
  have h3 := mul_le_mul_of_nonneg_left h2 he
  nlinarith only [h1, h3, hfm, hr]

theorem eventually_le (hS : DilutionScale f g ρ C m) {e : ℝ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      f (m r) ≤ e * (m r : ℝ) → 0 ≤ e → g r ≤ (e * ρ + ε) * (r : ℝ) := by
  filter_upwards [dilution_logError_eventually C ε hε]
    with r hr hfm he
  have h1 := hS.ins r
  have h2 := hS.upper r
  have h3 := mul_le_mul_of_nonneg_left h2 he
  nlinarith only [h1, h3, hfm, hr]

theorem lower_ge (hS : DilutionScale f g ρ C m) {d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (d - ε) * (n : ℝ) ≤ f n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, (ρ * d - ε) * (r : ℝ) ≤ g r := by
  intro ε hε
  have hρ := hS.rho_pos
  obtain ⟨ε', hε', hρε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ρ * ε' = ε / 2 :=
    ⟨ε / (2 * ρ), by positivity, by field_simp⟩
  obtain ⟨e, he, hed, hfe⟩ : ∃ e : ℝ, 0 ≤ e ∧ d - ε' ≤ e ∧
      ∀ᶠ n : ℕ in atTop, e * (n : ℝ) ≤ f n := by
    rcases le_total (d - ε') 0 with hle | hle
    · exact ⟨0, le_rfl, hle, Eventually.of_forall fun n => by
        simpa using hS.nonneg n⟩
    · exact ⟨d - ε', hle, le_rfl, h ε' hε'⟩
  have hm := hS.tendsto.eventually hfe
  filter_upwards [hm, hS.eventually_ge (e := e) (half_pos hε)] with r h1 h2
  have h3 := h2 h1 he
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h4 := mul_nonneg (mul_nonneg (sub_nonneg.2 hed) hρ.le) hr0
  have h5 : ρ * ε' * (r : ℝ) = ε / 2 * (r : ℝ) := by rw [hρε']
  nlinarith only [h3, h4, h5]

theorem upper_ge (hS : DilutionScale f g ρ C m) {d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, (d - ε) * (n : ℝ) ≤ f n) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ r : ℕ in atTop, (ρ * d - ε) * (r : ℝ) ≤ g r := by
  intro ε hε
  have hρ := hS.rho_pos
  obtain ⟨ε', hε', hρε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ρ * ε' = ε / 2 :=
    ⟨ε / (2 * ρ), by positivity, by field_simp⟩
  obtain ⟨e, he, hed, hfe⟩ : ∃ e : ℝ, 0 ≤ e ∧ d - ε' ≤ e ∧
      ∃ᶠ n : ℕ in atTop, e * (n : ℝ) ≤ f n := by
    rcases le_total (d - ε') 0 with hle | hle
    · exact ⟨0, le_rfl, hle, Eventually.frequently
        (Eventually.of_forall fun n => by simpa using hS.nonneg n)⟩
    · exact ⟨d - ε', hle, le_rfl, h ε' hε'⟩
  have hfreq := hS.frequently_transfer hfe
  refine (hfreq.and_eventually
    (hS.eventually_ge (e := e) (half_pos hε))).mono ?_
  rintro r ⟨h1, h2⟩
  have h3 := h2 h1 he
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h4 := mul_nonneg (mul_nonneg (sub_nonneg.2 hed) hρ.le) hr0
  have h5 : ρ * ε' * (r : ℝ) = ε / 2 * (r : ℝ) := by rw [hρε']
  nlinarith only [h3, h4, h5]

theorem lower_le (hS : DilutionScale f g ρ C m) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, f n ≤ (d + ε) * (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ r : ℕ in atTop, g r ≤ (ρ * d + ε) * (r : ℝ) := by
  intro ε hε
  have hρ := hS.rho_pos
  obtain ⟨ε', hε', hρε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ρ * ε' = ε / 2 :=
    ⟨ε / (2 * ρ), by positivity, by field_simp⟩
  have hfreq := hS.frequently_transfer (h ε' hε')
  refine (hfreq.and_eventually
    (hS.eventually_le (e := d + ε') (half_pos hε))).mono ?_
  rintro r ⟨h1, h2⟩
  have h3 := h2 h1 (by linarith only [hd, hε'])
  have h5 : ρ * ε' * (r : ℝ) = ε / 2 * (r : ℝ) := by rw [hρε']
  nlinarith only [h3, h5]

theorem upper_le (hS : DilutionScale f g ρ C m) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ (d + ε) * (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, g r ≤ (ρ * d + ε) * (r : ℝ) := by
  intro ε hε
  have hρ := hS.rho_pos
  obtain ⟨ε', hε', hρε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ρ * ε' = ε / 2 :=
    ⟨ε / (2 * ρ), by positivity, by field_simp⟩
  have hm := hS.tendsto.eventually (h ε' hε')
  filter_upwards [hm, hS.eventually_le (e := d + ε') (half_pos hε)]
    with r h1 h2
  have h3 := h2 h1 (by linarith only [hd, hε'])
  have h5 : ρ * ε' * (r : ℝ) = ε / 2 * (r : ℝ) := by rw [hρε']
  nlinarith only [h3, h5]

end DilutionScale

end Kolmogorov.PointToSet
