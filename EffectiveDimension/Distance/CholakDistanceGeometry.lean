/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceRelations
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Planar geometry of the distance argument

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3, repaired form.

* `annulus_coord_bound`: two points on the same side of the line through two
  centres, with nearly equal squared distances to both centres, are close.
  The error is `3Mε/τ`, where `τ` bounds `|det(d − u, v − u)|` from below.
  No coordinate system adapted to the centres is used.
* `window_slope_bound`: if `d − v` has a long leading coordinate and the
  parallelogram spanned by `d − v` and a far `u − v` is thin, the slope of
  `u − v` is within `O(2^{-q})` of the slope of `d − v`.
* `int_window_card_le`, `heavy_card_mul_le`: counting integer labels in a
  window, and double counting of heavy labels.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov

noncomputable section

/-! ## The two-annulus inverse -/

theorem annulus_coord_bound (g0 g1 d0 d1 u0 u1 v0 v1 ε τ M : ℝ)
    (hEu : |((g0 - u0) ^ 2 + (g1 - u1) ^ 2) - ((d0 - u0) ^ 2 + (d1 - u1) ^ 2)| ≤ ε)
    (hEv : |((g0 - v0) ^ 2 + (g1 - v1) ^ 2) - ((d0 - v0) ^ 2 + (d1 - v1) ^ 2)| ≤ ε)
    (hτ : 0 < τ) (hdet : τ ≤ |(d0 - u0) * (v1 - u1) - (d1 - u1) * (v0 - u0)|)
    (hside : (0 < (g0 - u0) * (v1 - u1) - (g1 - u1) * (v0 - u0)) ↔
      (0 < (d0 - u0) * (v1 - u1) - (d1 - u1) * (v0 - u0)))
    (hb0 : |v0 - u0| ≤ M) (hb1 : |v1 - u1| ≤ M)
    (hm0 : |(g0 + d0) / 2 - u0| ≤ M) (hm1 : |(g1 + d1) / 2 - u1| ≤ M) :
    |g0 - d0| ≤ 3 * M * ε / τ ∧ |g1 - d1| ≤ 3 * M * ε / τ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hb0
  have hε : 0 ≤ ε := (abs_nonneg _).trans hEu
  obtain ⟨w0, hw0⟩ : ∃ t, t = g0 - d0 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ t, t = g1 - d1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0'⟩ : ∃ t, t = (g0 + d0) / 2 - u0 := ⟨_, rfl⟩
  obtain ⟨m1, hm1'⟩ : ∃ t, t = (g1 + d1) / 2 - u1 := ⟨_, rfl⟩
  obtain ⟨b0, hb0'⟩ : ∃ t, t = v0 - u0 := ⟨_, rfl⟩
  obtain ⟨b1, hb1'⟩ : ∃ t, t = v1 - u1 := ⟨_, rfl⟩
  obtain ⟨Dg, hDg⟩ : ∃ t, t = (g0 - u0) * (v1 - u1) - (g1 - u1) * (v0 - u0) := ⟨_, rfl⟩
  obtain ⟨Dd, hDd⟩ : ∃ t, t = (d0 - u0) * (v1 - u1) - (d1 - u1) * (v0 - u0) := ⟨_, rfl⟩
  rw [← hDd] at hdet hside
  rw [← hDg] at hside
  rw [← hb0'] at hb0
  rw [← hb1'] at hb1
  rw [← hm0'] at hm0
  rw [← hm1'] at hm1
  -- inner products
  have eu : ((g0 - u0) ^ 2 + (g1 - u1) ^ 2) - ((d0 - u0) ^ 2 + (d1 - u1) ^ 2) =
      2 * (w0 * m0 + w1 * m1) := by
    rw [hw0, hw1, hm0', hm1']; ring
  have ev : ((g0 - u0) ^ 2 + (g1 - u1) ^ 2) - ((d0 - u0) ^ 2 + (d1 - u1) ^ 2) -
      (((g0 - v0) ^ 2 + (g1 - v1) ^ 2) - ((d0 - v0) ^ 2 + (d1 - v1) ^ 2)) =
      2 * (w0 * b0 + w1 * b1) := by
    rw [hw0, hw1, hb0', hb1']; ring
  have hwm : |w0 * m0 + w1 * m1| ≤ ε / 2 := by
    rw [eu, abs_mul, abs_two] at hEu; linarith
  have hwb : |w0 * b0 + w1 * b1| ≤ ε := by
    have h := abs_sub _ _ |>.trans (add_le_add hEu hEv)
    rw [ev, abs_mul, abs_two] at h; linarith
  -- the determinant of m and b
  have hdm : m0 * b1 - m1 * b0 = (Dg + Dd) / 2 := by
    rw [hm0', hm1', hb0', hb1', hDg, hDd]; ring
  have hsum : τ ≤ |Dg + Dd| := by
    rcases le_or_gt 0 Dd with h | h
    · have hpos : 0 < Dd := by
        rcases h.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', abs_zero] at hdet; linarith
      have := hside.mpr hpos
      rw [abs_of_nonneg h] at hdet
      rw [abs_of_pos (by linarith)]; linarith
    · have hng : ¬ 0 < Dg := fun hg => absurd (hside.mp hg) (by linarith)
      rw [abs_of_neg h] at hdet
      rw [abs_of_neg (by linarith)]; linarith [not_lt.mp hng]
  have hdet2 : τ / 2 ≤ |m0 * b1 - m1 * b0| := by
    rw [hdm, abs_div, abs_two]; linarith
  have id0 : (m0 * b1 - m1 * b0) * w0 = (w0 * m0 + w1 * m1) * b1 - (w0 * b0 + w1 * b1) * m1 := by
    ring
  have id1 : (m0 * b1 - m1 * b0) * w1 = (w0 * b0 + w1 * b1) * m0 - (w0 * m0 + w1 * m1) * b0 := by
    ring
  have key (w : ℝ) (P Q x y : ℝ) (hid : (m0 * b1 - m1 * b0) * w = P * x - Q * y)
      (hP : |P| ≤ ε / 2 ∨ |P| ≤ ε) (hQ : |Q| ≤ ε / 2 ∨ |Q| ≤ ε) (hPQ : |P| + |Q| ≤ 3 * ε / 2)
      (hx : |x| ≤ M) (hy : |y| ≤ M) : |w| ≤ 3 * M * ε / τ := by
    have h1 : |m0 * b1 - m1 * b0| * |w| ≤ 3 * ε / 2 * M := by
      rw [← abs_mul, hid]
      calc |P * x - Q * y| ≤ |P| * |x| + |Q| * |y| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ |P| * M + |Q| * M := by gcongr
        _ = (|P| + |Q|) * M := by ring
        _ ≤ 3 * ε / 2 * M := by gcongr
    rw [le_div_iff₀ hτ]
    have h2 : τ / 2 * |w| ≤ |m0 * b1 - m1 * b0| * |w| :=
      mul_le_mul_of_nonneg_right hdet2 (abs_nonneg _)
    nlinarith [abs_nonneg w]
  constructor
  · rw [← hw0]
    exact key w0 _ _ _ _ id0 (Or.inl hwm) (Or.inr hwb) (by linarith) hb1 hm1
  · rw [← hw1]
    exact key w1 _ _ _ _ id1 (Or.inr hwb) (Or.inl hwm) (by linarith) hm0 hb0

/-! ## Slopes of thin parallelograms -/

theorem window_slope_bound (Dl Do Wl Wo lam R h : ℝ) (hh : 0 < h) (hlam : 2 * h ≤ lam)
    (hDl : lam ≤ |Dl|) (hDo : |Do| ≤ R) (hW : h ≤ |Wl| ∨ h ≤ |Wo|)
    (hdet : |Dl * Wo - Do * Wl| < h ^ 2) :
    |Wo / Wl - Do / Dl| ≤ 2 * (1 + R / lam) * h / lam := by
  have hlam0 : 0 < lam := by linarith
  have hDl0 : 0 < |Dl| := lt_of_lt_of_le hlam0 hDl
  have hDl' : Dl ≠ 0 := abs_pos.mp hDl0
  have hR : 0 ≤ R := (abs_nonneg _).trans hDo
  obtain ⟨σ, hσ⟩ : ∃ t, t = Do / Dl := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ t, t = R / lam := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hσS : |σ| ≤ S := by
    rw [hσ, hS, abs_div, div_le_div_iff₀ hDl0 hlam0]
    nlinarith [abs_nonneg Do]
  have hres : |Wo - σ * Wl| < h / 2 := by
    have e : Wo - σ * Wl = (Dl * Wo - Do * Wl) / Dl := by
      rw [hσ]; field_simp
    rw [e, abs_div, div_lt_iff₀ hDl0]
    have : h ^ 2 ≤ h / 2 * |Dl| := by nlinarith
    linarith
  have hres' : |Wo - σ * Wl| * |Dl| < h ^ 2 := by
    have e : (Wo - σ * Wl) * Dl = Dl * Wo - Do * Wl := by
      rw [hσ]; field_simp
    rw [← abs_mul, e]; exact hdet
  have hWl : h / (2 * (1 + S)) ≤ |Wl| := by
    rw [div_le_iff₀ (by positivity)]
    rcases hW with hW | hW
    · nlinarith [abs_nonneg Wl]
    · have h1 : |Wo| ≤ |Wo - σ * Wl| + |σ| * |Wl| := by
        rw [← abs_mul]
        calc |Wo| = |(Wo - σ * Wl) + σ * Wl| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h2 : |σ| * |Wl| ≤ S * |Wl| := mul_le_mul_of_nonneg_right hσS (abs_nonneg _)
      nlinarith [abs_nonneg Wl]
  have hWl0 : 0 < |Wl| := lt_of_lt_of_le (by positivity) hWl
  have hWl' : Wl ≠ 0 := abs_pos.mp hWl0
  have e : Wo / Wl - σ = (Wo - σ * Wl) / Wl := by field_simp
  rw [← hσ, e, abs_div, div_le_iff₀ hWl0, ← hS]
  -- |Wo - σ Wl| · |Dl| < h², |Dl| ≥ lam, |Wl| ≥ h/(2(1+S))
  have h3 : |Wo - σ * Wl| * lam ≤ h ^ 2 := by
    have := mul_le_mul_of_nonneg_left hDl (abs_nonneg (Wo - σ * Wl))
    linarith
  have h4 : 2 * (1 + S) * h / lam * |Wl| ≥ 2 * (1 + S) * h / lam * (h / (2 * (1 + S))) :=
    mul_le_mul_of_nonneg_left hWl (by positivity)
  have h5 : 2 * (1 + S) * h / lam * (h / (2 * (1 + S))) = h ^ 2 / lam := by
    field_simp
  have h6 : |Wo - σ * Wl| ≤ h ^ 2 / lam := by
    rw [le_div_iff₀ hlam0]; exact h3
  linarith

/-! ## Counting labels -/

theorem int_window_card_le (L : Finset ℤ) (x : ℝ) (cw : ℕ) :
    (L.filter (fun j : ℤ => |x - (j : ℝ)| ≤ cw)).card ≤ 2 * cw + 1 := by
  classical
  have hsub : L.filter (fun j : ℤ => |x - (j : ℝ)| ≤ cw) ⊆ Finset.Icc (⌈x⌉ - cw) (⌈x⌉ + cw) := by
    intro j hj
    have h := abs_le.mp (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_Icc]
    constructor
    · have : x - cw ≤ (j : ℝ) := by linarith
      have h1 : ⌈x - (cw : ℝ)⌉ ≤ j := Int.ceil_le.mpr this
      rw [show x - (cw : ℝ) = x + ((-(cw : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.ceil_add_intCast]
        at h1
      linarith
    · have : (j : ℝ) ≤ x + cw := by linarith
      have h1 : (j : ℝ) ≤ ⌈x⌉ + cw := this.trans (by linarith [Int.le_ceil x])
      exact_mod_cast h1
  calc _ ≤ (Finset.Icc (⌈x⌉ - cw) (⌈x⌉ + cw)).card := Finset.card_le_card hsub
    _ = 2 * cw + 1 := by simp; omega

/-- Double counting: if each `u` lies in at most `c` windows, the labels whose
window holds at least `2^M` elements number at most `|V| c / 2^M`. -/
theorem heavy_card_mul_le {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset α)
    (V : Finset β) (P : β → α → Prop) [∀ u j, Decidable (P u j)] (c M : ℕ)
    (hc : ∀ u ∈ V, (L.filter (P u)).card ≤ c) :
    (L.filter (fun j => 2 ^ M ≤ (V.filter (fun u => P u j)).card)).card * 2 ^ M ≤
      V.card * c := by
  classical
  set H := L.filter (fun j => 2 ^ M ≤ (V.filter (fun u => P u j)).card)
  have := Finset.card_mul_le_card_mul (s := H) (t := V) (fun j u => P u j)
    (m := 2 ^ M) (n := c) (fun j hj => by
      rw [Finset.bipartiteAbove]
      exact (Finset.mem_filter.mp hj).2)
    (fun u hu => by
      rw [Finset.bipartiteBelow]
      refine le_trans (Finset.card_le_card ?_) (hc u hu)
      intro j hj
      obtain ⟨hjH, hP⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjH).1, hP⟩)
  exact this

end

end Kolmogorov.PointToSet.Cholak
