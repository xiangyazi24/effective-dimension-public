/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullRadialProjection
import EffectiveDimension.Distance.RenWangTheorem41DyadicScales

/-!
# The Ren–Wang incidence estimate from Ren–Wang's Theorem 6.1

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Theorem 4.1; Csörnyei–Stull, arXiv:2508.18228v4,
Theorem 2.1.

`renWangIncidence_of_thm61`: `RenWangIncidenceEstimate` holds as soon as Theorem 6.1 of Ren–Wang
(`RWThm61`) holds at every tube exponent `0 < s ≤ 1`. The configurations of Csörnyei–Stull are
those of Orponen–Shmerkin with the same cell addresses: a dual cell `L` is the slope cell
`[L.1 δ, (L.1 + 1) δ)` times the intercept cell `[L.2 δ, (L.2 + 1) δ)`, and an incidence is a line
of the cell through a point of the square (`osMeets_of_tubeMeets`). The fibres, of size between
`cmin M` and `cmax M`, are trimmed to the common size `⌈cmin M⌉`, which costs the factor
`cmax / cmin` in their nonconcentration constant; then `rw_thm_41_os` applies.

`csornyeiStull_radial_noncollinear_of_thm61`, `csornyeiStull_radial_collinear_of_thm61`:
Csörnyei–Stull, Theorem 1.3, with the Ren–Wang hypothesis replaced by Theorem 6.1.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

/-- A Csörnyei–Stull incidence is an Orponen–Shmerkin incidence. -/
theorem osMeets_of_tubeMeets {k : ℕ} {Q L : DyadicCellAddress}
    (h : DyadicTubeMeetsPointCell k Q L) : osMeets k Q L := by
  obtain ⟨a, b, hab, p, hp, hline⟩ := h
  have hL : FrostmanDyadic.label k (lineParameters a b) = L := hab
  have hQ : FrostmanDyadic.label k p = Q := hp
  subst hL hQ
  have hδ := FrostmanDyadic.side_pos k
  set δ := FrostmanDyadic.side k with hδdef
  have ha := FrostmanDyadic.coord_interval k (lineParameters a b) 0
  have hb := FrostmanDyadic.coord_interval k (lineParameters a b) 1
  have hx := FrostmanDyadic.coord_interval k p 0
  have hy := FrostmanDyadic.coord_interval k p 1
  simp only [lineParameters_zero, lineParameters_one] at ha hb
  simp only [FrostmanDyadic.label]
  refine ⟨p 0 / δ, a, b / δ, ?_, ?_, ha.1, ha.2, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hδ]; exact hx.1
  · rw [div_lt_iff₀ hδ]; exact hx.2
  · rw [le_div_iff₀ hδ]; exact hb.1
  · rw [div_lt_iff₀ hδ]; exact hb.2
  · have e : a * (p 0 / δ) + b / δ = p 1 / δ := by rw [hline]; field_simp
    rw [e, le_div_iff₀ hδ]; exact hy.1
  · have e : a * (p 0 / δ) + b / δ = p 1 / δ := by rw [hline]; field_simp
    rw [e, div_lt_iff₀ hδ]; exact hy.2

/-- **Ren–Wang, Theorem 4.1, in the form used by Csörnyei–Stull**, assuming Ren–Wang's
Theorem 6.1. -/
theorem renWangIncidence_of_thm61
    (H61 : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ ε₁ : ℝ, 0 < ε₁ →
      ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ m₁ : ℕ, RWThm61 s ε₁ η₁ m₁) :
    RenWangIncidenceEstimate := by
  classical
  intro ε s t hε hs0 hs1 ht0 _ht2 cmin cmax hcmin hcc
  obtain ⟨η, hη, N₀, h41⟩ := rw_thm_41_os hs0.le hs1 ht0.le (H61 s hs0 hs1) (ε := ε / 2)
    (by positivity)
  set B : ℕ := ⌈cmax / cmin⌉₊ with hBdef
  obtain ⟨N₁, hN₁⟩ := os_poly_le_exp 0 B (κ := η / 2) (by positivity)
  refine ⟨η / 2, by positivity, max N₀ N₁, cmin, hcmin, fun k hk M P T hconf hunit => ?_⟩
  obtain ⟨-, -, -, -, hPnc, hTQ⟩ := hconf
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0; simp
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpoly := hN₁ k (le_of_max_le_right hk)
  rw [pow_zero, one_mul] at hpoly
  have hr0 : 1 ≤ cmax / cmin := by rw [le_div_iff₀ hcmin]; linarith
  have hr : cmax / cmin ≤ (2 : ℝ) ^ (η / 2 * k) := by
    have h1 : cmax / cmin ≤ B := Nat.le_ceil _
    have h2 : (B : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hC : (cmax / cmin) * (2 : ℝ) ^ (η / 2 * k) ≤ (2 : ℝ) ^ (η * k) := by
    have e : (2 : ℝ) ^ (η * k) = (2 : ℝ) ^ (η / 2 * k) * (2 : ℝ) ^ (η / 2 * k) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [e]; exact mul_le_mul_of_nonneg_right hr (by positivity)
  have hC1 : (2 : ℝ) ^ (η / 2 * k) ≤ (2 : ℝ) ^ (η * k) :=
    le_trans (le_mul_of_one_le_left (by positivity) hr0) hC
  rw [side_neg_rpow_eq] at hPnc
  -- trim the fibres to the common size `⌈cmin M⌉`
  set M' : ℕ := ⌈cmin * M⌉₊ with hM'def
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hM'pos : 0 < M' := Nat.ceil_pos.mpr (by positivity)
  have hM'card : ∀ Q ∈ P, M' ≤ (T Q).card := fun Q hQ => Nat.ceil_le.mpr (hTQ Q hQ).2.2.1
  have hsub : ∀ Q ∈ P, ∃ F ⊆ T Q, F.card = M' := fun Q hQ => exists_subset_card_eq (hM'card Q hQ)
  choose! Tp hTpsub hTpcard using hsub
  have hmain := h41 k (le_of_max_le_left hk) P Tp M' (fun Q hQ => hunit.1 Q hQ)
    (hPnc.mono_const hC1) (fun Q hQ => by
      obtain ⟨-, hnc, -, hhi, hmeet⟩ := hTQ Q hQ
      rw [side_neg_rpow_eq] at hnc
      refine ⟨?_, hTpcard Q hQ, fun L hL => ⟨hunit.2 Q hQ L (hTpsub Q hQ hL),
        osMeets_of_tubeMeets (hmeet L (hTpsub Q hQ hL))⟩⟩
      have hFne : (Tp Q).Nonempty := by rw [← card_pos, hTpcard Q hQ]; exact hM'pos
      have hrr : ((T Q).card : ℝ) ≤ (cmax / cmin) * (Tp Q).card := by
        rw [hTpcard Q hQ]
        have h1 : cmin * (M : ℝ) ≤ M' := Nat.le_ceil _
        have h2 : (cmax / cmin) * (cmin * (M : ℝ)) = cmax * M := by field_simp
        calc ((T Q).card : ℝ) ≤ cmax * M := hhi
          _ = (cmax / cmin) * (cmin * (M : ℝ)) := h2.symm
          _ ≤ (cmax / cmin) * M' := mul_le_mul_of_nonneg_left h1 (by positivity)
      exact (hnc.of_subset (hTpsub Q hQ) hFne hrr).mono_const hC)
  have hcard : ((P.biUnion Tp).card : ℝ) ≤ (activeDyadicTubes P T).card := by
    exact_mod_cast card_le_card (biUnion_mono fun Q hQ => hTpsub Q hQ)
  refine le_trans ?_ (hmain.trans hcard)
  unfold renWangExponent
  rw [show -min t (min ((s + t) / 2) 1) + ε = -(min t (min ((s + t) / 2) 1) - ε) by ring,
    side_neg_rpow_eq]
  have h1 : cmin * (M : ℝ) ≤ M' := Nat.le_ceil _
  have h2 : (2 : ℝ) ^ ((min t (min ((s + t) / 2) 1) - ε) * k) ≤
      (2 : ℝ) ^ ((min t (min ((s + t) / 2) 1) - ε / 2) * k) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  calc cmin * (2 : ℝ) ^ ((min t (min ((s + t) / 2) 1) - ε) * k) * M
      = (cmin * M) * (2 : ℝ) ^ ((min t (min ((s + t) / 2) 1) - ε) * k) := by ring
    _ ≤ M' * (2 : ℝ) ^ ((min t (min ((s + t) / 2) 1) - ε / 2) * k) :=
        mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)

/-- **Csörnyei–Stull, Theorem 1.3, (1)**, conditional on Ren–Wang's Theorem 6.1. -/
theorem csornyeiStull_radial_noncollinear_of_thm61
    (H61 : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ ε₁ : ℝ, 0 < ε₁ →
      ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ m₁ : ℕ, RWThm61 s ε₁ η₁ m₁)
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXpos : 0 < dimH X) (hXL : ∀ L, IsPlaneAffineLine L → ¬ X ⊆ L) :
    min (min ((dimH Y + dimH X) / 2) (dimH Y)) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) :=
  csornyeiStull_radial_noncollinear (renWangIncidence_of_thm61 H61) hX hY hXpos hXL

/-- **Csörnyei–Stull, Theorem 1.3, (2)**, conditional on Ren–Wang's Theorem 6.1. -/
theorem csornyeiStull_radial_collinear_of_thm61
    (H61 : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ ε₁ : ℝ, 0 < ε₁ →
      ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ m₁ : ℕ, RWThm61 s ε₁ η₁ m₁)
    {X Y L₀ : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXpos : 0 < dimH X) (hL₀ : IsPlaneAffineLine L₀) (hXL₀ : X ⊆ L₀) :
    min (min ((dimH (Y \ L₀) + dimH X) / 2) (dimH (Y \ L₀))) 1 ≤
      ⨆ x ∈ X, dimH (pinnedRadialDirection x '' (Y \ {x})) :=
  csornyeiStull_radial_collinear (renWangIncidence_of_thm61 H61) hX hY hXpos hL₀ hXL₀

end

end Kolmogorov.PointToSet
