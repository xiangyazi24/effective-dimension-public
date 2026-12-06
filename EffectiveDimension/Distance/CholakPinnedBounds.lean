/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakLemmaTen
import EffectiveDimension.Distance.CholakTheoremEleven
import EffectiveDimension.Distance.CholakAnalyticPins

/-!
# Pinned distance bounds at low dimension

Cholak, Csörnyei, N. Lutz, P. Lutz, Mayordomo and Stull,
arXiv:2509.05211v2, §6, Theorems 11 and 12.
-/

namespace Kolmogorov.PointToSet.Cholak

open MeasureTheory
open scoped ENNReal

/-- Cholak et al., Theorem 11. -/
theorem cholak_theorem11 (A : Set ℕ) (x y : PlanePoint) (σ : ℝ) : Theorem11 A x y σ := by
  intro h
  apply cholak_theorem11_of_lemma10 _ h
  intro C hC ε hε D hD
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨N, hN⟩ := cholak_lemma10_uniform A x (a := (C : ℝ)⁻¹) h.2.1 h.2.2.1.le
    (inv_pos.mpr hc) hD hε h.2.2.2.1
  refine ⟨N, fun r t v hr ht hrt he hp => hN r t hr ?_ ht v he hp⟩
  have hrt' : (r : ℝ) ≤ (C : ℝ) * t := by exact_mod_cast hrt
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hc).mpr (by linarith)

/-- Cholak et al., Theorem 12, for all analytic sets including the empty set. -/
theorem cholak_theorem12 (E : Set PlanePoint) (hE : AnalyticSet E) (h1 : dimH E ≤ (1 : ℝ≥0∞)) :
    (3 : ℝ≥0∞) * dimH E / 4 ≤ ⨆ x ∈ E, dimH (pinnedDistanceSet x E) :=
  cholak_theorem12_of_theorem11 cholak_theorem11 E hE h1

/-- Theorem 12 in the library's nonempty-set formulation. -/
theorem cholak_theorem12_nonempty (E : Set PlanePoint) : Theorem12 E :=
  fun _ hE h1 => cholak_theorem12 E hE h1

end Kolmogorov.PointToSet.Cholak
