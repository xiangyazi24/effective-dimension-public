/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWThm27

/-!
# Ren–Wang, Lemma 2.8: thickened incidences pass to coarser tubes

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Lemma 2.8 (text l. 340–352): for a dyadic `δ`-tube `T` and
`30δ < Δ`, `(6T)^{(Δ)} ∩ [-1,2)² ⊂ 6(T^Δ)`.

In the dual-cell encoding (`osNear n K p T`: the square `p` lies within vertical distance `K δ` of the line of `T`)
the statement reads: a `K`-near incidence at scale `δ = 2^{-n}` with `K ≤ c · Δ/δ` gives a `(c + 5)`-near
incidence of the ancestors at scale `Δ = 2^{-m}` (`osNear_ancestor`). With `c = 1` (any `K ≤ Δ/δ`, e.g. `K = 6`
once `Δ ≥ 8δ`) the conclusion is a `6`-near incidence, the printed `6(T^Δ)`. Exact incidence is the case `K = 1`
(`osMeets_near`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

/-- The integer core of the thickening lemma. -/
theorem near_ediv_core {L M K c x1 x2 t1 t2 : ℤ} (hL : 0 < L) (hM : 0 < M)
    (hx0 : 0 ≤ x1 / L) (hx1 : x1 / L < M) (ht0 : -M ≤ t1 / L) (ht1 : t1 / L < M)
    (hKc : K ≤ c * L) (h : |t1 * x1 + t2 * (L * M) - x2 * (L * M)| ≤ K * (L * M)) :
    |(t1 / L) * (x1 / L) + (t2 / L) * M - (x2 / L) * M| ≤ (c + 5) * M := by
  set a := t1 / L
  set b := x1 / L
  set v := t2 / L
  set w := x2 / L
  have ea := Int.mul_ediv_add_emod t1 L
  have eb := Int.mul_ediv_add_emod x1 L
  have ev := Int.mul_ediv_add_emod t2 L
  have ew := Int.mul_ediv_add_emod x2 L
  set u := t1 % L
  set r := x1 % L
  set u2 := t2 % L
  set r2 := x2 % L
  have hu := Int.emod_nonneg t1 hL.ne'
  have hu' := Int.emod_lt_of_pos t1 hL
  have hr := Int.emod_nonneg x1 hL.ne'
  have hr' := Int.emod_lt_of_pos x1 hL
  have hu2 := Int.emod_nonneg t2 hL.ne'
  have hu2' := Int.emod_lt_of_pos t2 hL
  have hr2 := Int.emod_nonneg x2 hL.ne'
  have hr2' := Int.emod_lt_of_pos x2 hL
  set E' := a * b + v * M - w * M
  have key : t1 * x1 + t2 * (L * M) - x2 * (L * M) =
      L ^ 2 * E' + (L * a * r + u * L * b + u * r + u2 * L * M - r2 * L * M) := by
    rw [← ea, ← eb, ← ev, ← ew]; ring
  rw [key, abs_le] at h
  -- bounds on the remainder terms
  have b1 : -(L * M * L) ≤ L * a * r ∧ L * a * r ≤ L * M * L := by
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a + M) hr, mul_nonneg hM.le (by linarith : (0 : ℤ) ≤ L - r)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ M - a) hr, mul_nonneg hM.le (by linarith : (0 : ℤ) ≤ L - r)]
  have b2 : 0 ≤ u * L * b ∧ u * L * b ≤ L * M * L := by
    constructor
    · have := mul_nonneg (mul_nonneg hu hL.le) hx0; exact this
    · nlinarith [mul_nonneg (mul_nonneg hu hL.le) (by linarith : (0 : ℤ) ≤ M - b),
        mul_nonneg (mul_nonneg hL.le hM.le) (by linarith : (0 : ℤ) ≤ L - u)]
  have b3 : 0 ≤ u * r ∧ u * r ≤ L * M * L := by
    constructor
    · exact mul_nonneg hu hr
    · nlinarith [mul_nonneg hu (by linarith : (0 : ℤ) ≤ L - r), mul_nonneg hL.le (by linarith : (0 : ℤ) ≤ L - u),
        mul_nonneg (mul_nonneg hL.le hL.le) (by linarith : (0 : ℤ) ≤ M - 1)]
  have b4 : 0 ≤ u2 * L * M ∧ u2 * L * M ≤ L * M * L := by
    constructor
    · exact mul_nonneg (mul_nonneg hu2 hL.le) hM.le
    · nlinarith [mul_nonneg (mul_nonneg hL.le hM.le) (by linarith : (0 : ℤ) ≤ L - u2)]
  have b5 : 0 ≤ r2 * L * M ∧ r2 * L * M ≤ L * M * L := by
    constructor
    · exact mul_nonneg (mul_nonneg hr2 hL.le) hM.le
    · nlinarith [mul_nonneg (mul_nonneg hL.le hM.le) (by linarith : (0 : ℤ) ≤ L - r2)]
  have hKLM : K * (L * M) ≤ c * L * (L * M) := mul_le_mul_of_nonneg_right hKc (by positivity)
  have hL2 : 0 < L ^ 2 := by positivity
  rw [abs_le]
  constructor
  · have e1 : L ^ 2 * (-((c + 5) * M)) = -(c * L * (L * M)) - 5 * (L * M * L) := by ring
    have : L ^ 2 * (-((c + 5) * M)) ≤ L ^ 2 * E' := by rw [e1]; linarith
    exact le_of_mul_le_mul_left this hL2
  · have e1 : L ^ 2 * ((c + 5) * M) = c * L * (L * M) + 5 * (L * M * L) := by ring
    have : L ^ 2 * E' ≤ L ^ 2 * ((c + 5) * M) := by rw [e1]; linarith
    exact le_of_mul_le_mul_left this hL2

/-- **Ren–Wang, Lemma 2.8 (thickening).** A `K`-near incidence at scale `2^{-n}` with `K ≤ c 2^{n-m}` gives a
`(c+5)`-near incidence of the `m`-level ancestors. -/
theorem osNear_ancestor {m n : ℕ} (hmn : m ≤ n) {K c : ℕ} (hKc : K ≤ c * 2 ^ (n - m))
    {p T : ℤ × ℤ} (hp : OSUnitCell n p) (hT : OSSlopeOK n T) (h : osNear n K p T) :
    osNear m (c + 5) (osAnc m n p) (osAnc m n T) := by
  have hp' := OSUnitCell_ancestor hmn hp
  have hT' := OSSlopeOK_ancestor hmn hT
  simp only [osAnc_eq] at hp' hT' ⊢
  obtain ⟨hx0, hx1, -, -⟩ := hp'
  obtain ⟨ht0, ht1⟩ := hT'
  dsimp only at hx0 hx1 ht0 ht1 ⊢
  have e : (2 : ℤ) ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
  unfold osNear at h ⊢
  rw [e] at h
  have := near_ediv_core (K := K) (c := c) (by positivity) (by positivity) hx0 hx1 ht0 ht1
    (by exact_mod_cast hKc) h
  push_cast
  linarith

end

end Kolmogorov.PointToSet
