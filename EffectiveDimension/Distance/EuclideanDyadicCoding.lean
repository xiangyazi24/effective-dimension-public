/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic

/-! # Finite-alphabet binary addresses for Euclidean cubes
Coordinatewise coding for the compact extraction used by Lutz–Stull,
arXiv:1711.02124v2, Lemma 4.2. -/

namespace Kolmogorov.PointToSet.EuclideanDyadic

open Set Metric
open scoped ENNReal BigOperators

/-- An address is a stream of simultaneous binary digits, one per coordinate.
This is the finite alphabet for compact dyadic coding in Lutz–Stull, Lemma 4.2. -/
abbrev Address (d : ℕ) := ℕ → (Fin d → Fin 2)

/-- A prefix word specifies finitely many simultaneous binary digits.
This is the cylinder index for the compact extraction in Lutz–Stull, Lemma 4.2. -/
abbrev Word (d : ℕ) := Σ n : ℕ, Fin n → (Fin d → Fin 2)

/-- The cylinder of addresses with the specified word, for the dyadic coding
used in Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2. -/
def wordCell {d : ℕ} (w : Word d) : Set (Address d) :=
  {x | ∀ j : Fin w.1, x j.1 = w.2 j}

/-- The coordinatewise binary coding of the closed unit cube,
for the compact extraction in Lutz–Stull, Lemma 4.2. -/
noncomputable def coded {d : ℕ} (x : Address d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => Real.ofDigits (fun j => x j i))

/-- Each coordinate of the Euclidean code is the corresponding binary real.
Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2, compact coding. -/
@[simp] theorem coded_apply {d : ℕ} (x : Address d) (i : Fin d) :
    coded x i = Real.ofDigits (fun j => x j i) := rfl

/-- The coordinatewise coding is continuous for the product topology.
Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2, compact coding. -/
theorem continuous_coded (d : ℕ) : Continuous (coded (d := d)) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro j
  exact (continuous_apply i : Continuous (fun e : Fin d → Fin 2 => e i)).comp
    (continuous_apply j)

/-- The coding map is onto the entire closed unit cube, including its
dyadic boundary. Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2. -/
theorem range_coded (d : ℕ) :
    range (coded (d := d)) =
      {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Icc 0 1} := by
  apply Subset.antisymm
  · rintro y ⟨x, rfl⟩ i
    exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  · intro y hy
    have hs (i : Fin d) : ∃ a : ℕ → Fin 2, Real.ofDigits a = y i := by
      obtain ⟨a, _, ha⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) (hy i)
      exact ⟨a, ha⟩
    choose a ha using hs
    exact ⟨fun j i => a i j, by ext i; exact ha i⟩

/-- The cube coding translated by an integer lattice point.
Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2, unbounded source. -/
noncomputable def translated {d : ℕ} (z : Fin d → ℤ) (x : Address d) :
    EuclideanSpace ℝ (Fin d) :=
  coded x + WithLp.toLp 2 (fun i => (z i : ℝ))

/-- Translated cube codes are continuous. Lutz–Stull,
arXiv:1711.02124v2, Lemma 4.2, unbounded source. -/
theorem continuous_translated {d : ℕ} (z : Fin d → ℤ) :
    Continuous (translated z) :=
  (continuous_coded d).add continuous_const

/-- The countably indexed integer translates cover the whole Euclidean
space. Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2. -/
theorem iUnion_range_translated (d : ℕ) :
    (⋃ z : Fin d → ℤ, range (translated z)) = univ := by
  apply Subset.antisymm (subset_univ _)
  intro p _
  let z : Fin d → ℤ := fun i => ⌊p i⌋
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (z i : ℝ))
  have h : p - u ∈ range (coded (d := d)) := by
    rw [range_coded]
    intro i
    change p i - (⌊p i⌋ : ℝ) ∈ Icc 0 1
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (p i)]⟩
  obtain ⟨x, hx⟩ := h
  exact mem_iUnion.mpr ⟨z, ⟨x, by change coded x + u = p; rw [hx, sub_add_cancel]⟩⟩

/-- In a cylinder of level n, coordinate differences are no larger than
the dyadic side length. Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2. -/
theorem coded_coord_dist_le_of_mem_wordCell {d : ℕ} {w : Word d} {x y : Address d}
    (hx : x ∈ wordCell w) (hy : y ∈ wordCell w) (i : Fin d) :
    dist (coded x i) (coded y i) ≤ ((2 : ℝ) ^ w.1)⁻¹ := by
  rw [Real.dist_eq, coded_apply, coded_apply]
  exact Real.abs_ofDigits_sub_ofDigits_le
    (fun j hj => congrArg (fun e => e i)
      ((hx ⟨j, hj⟩).trans (hy ⟨j, hj⟩).symm))

/-- The image of a cylinder of level n has diameter at most
`(d+1) * 2^(-n)`. Lutz–Stull, arXiv:1711.02124v2, Lemma 4.2. -/
theorem ediam_image_wordCell_le {d : ℕ} (w : Word d) :
    ediam (coded '' wordCell w) ≤ ENNReal.ofReal (((d : ℝ)+1) * ((2 : ℝ) ^ w.1)⁻¹) := by
  apply Metric.ediam_le_of_forall_dist_le
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  let h : ℝ := ((2 : ℝ) ^ w.1)⁻¹
  have h0 : 0 ≤ h := by positivity
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [PiLp.dist_sq_eq_of_L2, mul_pow]
  calc
    ∑ i : Fin d, dist (coded x i) (coded y i)^2 ≤ ∑ _i : Fin d, h^2 :=
      Finset.sum_le_sum fun i _ =>
        (sq_le_sq₀ dist_nonneg h0).mpr (coded_coord_dist_le_of_mem_wordCell hx hy i)
    _ = (d : ℝ) * h^2 := by simp
    _ ≤ ((d : ℝ) + 1)^2 * h^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg h)

end Kolmogorov.PointToSet.EuclideanDyadic
