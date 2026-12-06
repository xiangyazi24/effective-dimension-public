/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DaviesTheorem25

/-!
# Stull's Theorem 29: the endpoint case `s = 0`

Assuming the continuum hypothesis, there is a plane set `E` with `dimH E = 1`
whose projection in every direction `θ ∈ (π/4, 3π/4)` has Hausdorff
dimension `0`.

The construction is the one of Theorem 25 (`DaviesData`) run over the block
schedule `a_n = (n+1)!`, `b_n = (n+1)·(n+1)!`, so the selected block
`[a_n, b_n)` covers all but a `1/(n+1)` fraction of the prefix of length `b_n`.

* **Lemma 30** (repaired: the printed proof ends with `= 1/n` instead of the
  limit `0`): `DaviesData.dimH_proj_upper` with block ratio `1/(n+1) → 0`.
  The selector bound of Observation 26 is uniform in the slopes, so the
  diagonal use with a varying exponent is justified.
* **Lemma 31**: every point has dimension at least `1` relative to its own
  index, because its first coordinate is random; `dimH E ≤ 1` follows from the
  fibre inequality of Lemma 28.
-/

open Filter Set
open scoped Real ENNReal NNReal Topology

namespace Kolmogorov.PointToSet

/-- The endpoint block schedule `a_n = (n+1)!`, `b_n = (n+1)·(n+1)!`. -/
def factorialDaviesSchedule : DaviesSchedule where
  lower n := (n + 1).factorial
  upper n := (n + 1) * (n + 1).factorial
  lower_le_upper n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  upper_le_lower_succ n := by
    rw [Nat.factorial_succ (n + 1)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  lt_upper n := by
    calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) * 1 := (mul_one _).symm
      _ ≤ (n + 1) * (n + 1).factorial :=
          Nat.mul_le_mul_left _ (Nat.factorial_pos _)

theorem factorialDaviesSchedule_ratio_tendsto :
    Tendsto (fun n => (factorialDaviesSchedule.lower n : ℝ) /
      (factorialDaviesSchedule.upper n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine h.congr fun n => ?_
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [factorialDaviesSchedule, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

namespace DaviesData

variable (D : DaviesData)

/-- Lemma 31, lower half: the endpoint set has dimension at least one. -/
theorem dimH_set_factorial : ENNReal.ofReal (1 + 0) ≤ dimH (D.set factorialDaviesSchedule) := by
  rw [add_zero, ENNReal.ofReal_one]
  exact D.le_dimH_set_of_point _ _ (D.point_dimension_one _)

end DaviesData

/-- **Stull, Theorem 29** (CH). There is a plane set of Hausdorff dimension
one all of whose projections in directions `θ ∈ (π/4, 3π/4)` have Hausdorff
dimension zero. -/
theorem stull_theorem29_of_CH (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      dimH E = 1 ∧
      ∀ θ ∈ Set.Ioo (π / 4) (3 * π / 4),
        dimH (projectionImage (kakeyaPlanePoint (Real.cos θ) (Real.sin θ)) E) = 0 := by
  obtain ⟨D⟩ := exists_daviesData_of_CH CH
  obtain ⟨h1, h2⟩ := D.dimH_set_and_proj factorialDaviesSchedule le_rfl
    factorialDaviesSchedule_ratio_tendsto D.dimH_set_factorial
  refine ⟨D.set factorialDaviesSchedule, ?_, fun θ hθ => ?_⟩
  · rw [h1, add_zero, ENNReal.ofReal_one]
  · rw [h2 θ hθ, ENNReal.ofReal_zero]

end Kolmogorov.PointToSet
