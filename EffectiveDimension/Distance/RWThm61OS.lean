/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm52

/-!
# Ren–Wang, Theorem 6.1, from Orponen–Shmerkin, Theorem 5.2

Sources: K. Ren, H. Wang, arXiv:2308.08819v3, Theorem 6.1; T. Orponen, P. Shmerkin,
arXiv:2301.10199, Theorem 5.2.

Ren–Wang's Theorem 6.1 is Theorem 5.2 of Orponen–Shmerkin with `u = (s + t)/2 - ε`, with `η` and
the threshold uniform in `t ∈ [s, 2 - s]`. `os_thm_52` gives `η(t)` and `m₀(t)` for each `t`;
a `(δ, t, δ^{-η})`-regular set is `(δ, t', δ^{-η-|t-t'|})`-regular (`OSRegular.shift`), so each
`t'` serves the `t` with `|t - t'| < min(η(t')/2, ε)`, and finitely many `t'` cover the compact
interval `[s, 2 - s]`.

`rw_thm_61`: for `0 < s ≤ 1` and `ε > 0` there are `η > 0` and `m₀` with `RWThm61 s ε η m₀`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- A `(δ, t, C)`-regular set is `(δ, t', C δ^{-r})`-regular when `|t - t'| ≤ r`. -/
theorem OSRegular.shift {m : ℕ} {t t' C r : ℝ} {P : Finset (ℤ × ℤ)} (h : OSRegular m t C P)
    (ht' : 0 ≤ t') (hr : |t - t'| ≤ r) : OSRegular m t' (C * (2 : ℝ) ^ (r * m)) P := by
  obtain ⟨⟨hne, -, hC, hcount⟩, hup⟩ := h
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hr
  obtain ⟨h1, h2⟩ := abs_le.mp hr
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨⟨hne, ht', by positivity, fun l hl Q => (hcount l hl Q).trans ?_⟩,
    fun l l' hll' hl' Q => (hup l l' hll' hl' Q).trans ?_⟩
  · rw [side_rpow_eq_two_rpow, side_rpow_eq_two_rpow]
    have hle : (2 : ℝ) ^ (-(t * l)) ≤ (2 : ℝ) ^ (r * m) * (2 : ℝ) ^ (-(t' * l)) := by
      rw [← Real.rpow_add two_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hlm : (l : ℝ) ≤ m := by exact_mod_cast hl
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right (show t' - t ≤ r by linarith) hl0,
        mul_le_mul_of_nonneg_left hlm hr0]
    calc C * (2 : ℝ) ^ (-(t * l)) * P.card
        ≤ C * ((2 : ℝ) ^ (r * m) * (2 : ℝ) ^ (-(t' * l))) * P.card := by gcongr
      _ = C * (2 : ℝ) ^ (r * m) * (2 : ℝ) ^ (-(t' * l)) * P.card := by ring
  · have hle : (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (r * m) * (2 : ℝ) ^ (t' * ((l' - l : ℕ) : ℝ)) := by
      rw [← Real.rpow_add two_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hdm : ((l' - l : ℕ) : ℝ) ≤ m := by exact_mod_cast (show l' - l ≤ m by omega)
      have hd0 : (0 : ℝ) ≤ ((l' - l : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right (show t - t' ≤ r by linarith) hd0,
        mul_le_mul_of_nonneg_left hdm hr0]
    calc C * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ))
        ≤ C * ((2 : ℝ) ^ (r * m) * (2 : ℝ) ^ (t' * ((l' - l : ℕ) : ℝ))) := by gcongr
      _ = C * (2 : ℝ) ^ (r * m) * (2 : ℝ) ^ (t' * ((l' - l : ℕ) : ℝ)) := by ring

/-- **Ren–Wang, Theorem 6.1**: for `0 < s ≤ 1` and `ε > 0` there are `η > 0` and `m₀` such that
`|⋃_p T(p)| ≥ M δ^{-(s+t)/2 + ε}` for every `t ∈ [s, 2 - s]`, every `(δ, t, δ^{-η})`-regular set
`P` of `δ = 2^{-m}`-squares (`m ≥ m₀`) and every assignment of `(δ, s, δ^{-η})`-sets `T(p)` of
`M` tubes through `p`. -/
theorem rw_thm_61 {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, RWThm61 s ε η m₀ := by
  classical
  have hI := fun τ : Set.Icc s (2 - s) =>
    os_thm_52 hs0 hs1 τ.2.1 τ.2.2 (u := (s + τ) / 2 - ε / 2) (by linarith)
  choose ηf hηf mf hmf using hI
  set U : Set.Icc s (2 - s) → Set ℝ := fun τ => Metric.ball (τ : ℝ) (min (ηf τ / 2) ε) with hU
  have hcover : Set.Icc s (2 - s) ⊆ ⋃ τ, U τ := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (lt_min (by linarith [hηf ⟨x, hx⟩]) hε)⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U (fun τ => Metric.isOpen_ball) hcover
  have hsI : s ∈ Set.Icc s (2 - s) := ⟨le_rfl, by linarith⟩
  have hFne : F.Nonempty := by
    obtain ⟨τ, hτ, -⟩ := Set.mem_iUnion₂.mp (hF hsI)
    exact ⟨τ, hτ⟩
  refine ⟨F.inf' hFne (fun τ => ηf τ / 2),
    (lt_inf'_iff hFne).mpr fun τ _ => by linarith [hηf τ], F.sup mf, ?_⟩
  intro t hst ht2 m hm P Tf M hPu hreg hTf hM
  obtain ⟨τ, hτF, hτ⟩ := Set.mem_iUnion₂.mp (hF ⟨hst, ht2⟩)
  have hd : |t - τ| < min (ηf τ / 2) ε := by
    have := Metric.mem_ball.mp hτ
    rwa [Real.dist_eq] at this
  obtain ⟨hd1, hd2⟩ := lt_min_iff.mp hd
  set η := F.inf' hFne (fun τ => ηf τ / 2) with hηdef
  have hητ : η ≤ ηf τ / 2 := inf'_le _ hτF
  have hmτ : mf τ ≤ m := (le_sup hτF).trans hm
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hτ0 : (0 : ℝ) ≤ τ := by linarith [τ.2.1]
  have hC : (2 : ℝ) ^ (η * m) * (2 : ℝ) ^ (ηf τ / 2 * m) ≤ (2 : ℝ) ^ (ηf τ * m) := by
    rw [← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hreg' : OSRegular m τ ((2 : ℝ) ^ (ηf τ * m)) P :=
    (hreg.shift hτ0 hd1.le).mono_const hC
  have hηm : (2 : ℝ) ^ (η * m) ≤ (2 : ℝ) ^ (ηf τ * m) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hηf τ])
  have hTf' : ∀ p ∈ P, IsDyadicNonconcentrated m s ((2 : ℝ) ^ (ηf τ * m)) (Tf p) ∧
      (Tf p).card = M ∧ ∀ T ∈ Tf p, OSSlopeOK m T ∧ osMeets m p T := fun p hp =>
    ⟨(hTf p hp).1.mono_const hηm, (hTf p hp).2⟩
  refine le_trans ?_ (hmf τ m hmτ P Tf M hPu hreg' hTf' hM)
  have hex : ((s + t) / 2 - ε) * m ≤ ((s + τ) / 2 - ε / 2) * m := by
    have := (abs_lt.mp hd2).1
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hd2).2]) hmR
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex)
    (Nat.cast_nonneg _)

end

end Kolmogorov.PointToSet
