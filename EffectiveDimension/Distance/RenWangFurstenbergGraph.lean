/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullChartDimensions
import EffectiveDimension.Projections.LineIncidencePrecision
import EffectiveDimension.Projections.ProjectionScaleConsequences
import EffectiveDimension.Line.FurstenbergSelection
import EffectiveDimension.Line.FurstenbergGeometry
import EffectiveDimension.Line.FurstenbergDirectionDimension

/-!
# Furstenberg sets in a graph chart

Ren–Wang, *Furstenberg sets estimate in the plane* (arXiv:2308.08819v3),
Theorem 1.1, for the lines that are graphs `z₁ = -m z₀ + b`.

A family of line parameters `q = (m, b)` of Hausdorff dimension at least `t`, together with sets
`F ∩ {z₁ = -q₀ z₀ + q₁}` of dimension at least `s` for every `q`, forces
`dim_H F ≥ s + min{t, (s + t)/2, 1}`. The proof is the point-to-set argument of Lutz–Stull for
generalized Furstenberg sets, with the incidence estimate of Ren–Wang (Theorem 4.1) entering through
the pointwise form `csornyeiStull_theorem3_5` of Csörnyei–Stull, Theorem 3.5. The pin is the line
parameter point `q` and the line through it is the dual line of a point `z` of `F`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal

noncomputable section

local notation "K[" A "," z "," r "]" =>
  (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ)

local notation "C[" A "," z "," x "," m "," n "]" =>
  (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A z x m n : ℝ)

local notation "L[" n "]" => Real.logb 2 ((n : ℝ) + 2)

/-- Lowering both exponents by `ε` lowers the incidence exponent by at most `ε`. -/
theorem phi_sub_le_phi_sub (t s ε : ℝ) (hε : 0 ≤ ε) :
    phi t s - ε ≤ phi (t - ε) (s - ε) := by
  unfold phi
  have h1 := min_le_left t (min ((s + t) / 2) 1)
  have h2 := min_le_right t (min ((s + t) / 2) 1)
  have h3 := min_le_left ((s + t) / 2) (1 : ℝ)
  have h4 := min_le_right ((s + t) / 2) (1 : ℝ)
  refine le_min (by linarith) (le_min (by linarith) (by linarith))

/-- The effective form of Ren–Wang's Theorem 1.1 at one point. A pin `q` of effective
dimension above `t` and a point `z` on the dual line of `q` whose dimension relative to the pin
oracle is above `s` has dimension at least `s + phi t s - 3ε` without it. Csörnyei–Stull,
Theorem 3.5, applied with the pin `q` and the line `z`. -/
theorem renWang_graph_point_dimension (A : Set ℕ) (q z : PlanePoint)
    (hz : z 1 = -(q 0) * z 0 + q 1) {t s ε : ℝ} (ht : 0 < t) (hs : 0 < s) (hε : 0 < ε)
    (hq : ENNReal.ofReal t < (staticPointDimensions (euclideanPresentation 2) A q).1)
    (hz' : ENNReal.ofReal s <
      (staticPointDimensions (euclideanPresentation 2) (oracleJoin A (pointOracle q)) z).1) :
    ENNReal.ofReal (s + phi t s - 3 * ε) ≤
      (staticPointDimensions (euclideanPresentation 2) A z).1 := by
  have hinc : (radialChartPoint false q) 1 =
      z 0 * (radialChartPoint false q) 0 + z 1 := by
    have hch : radialChartPoint false q = q := by simp [radialChartPoint]
    rw [hch]
    linarith
  obtain ⟨N, hN⟩ := csornyeiStull_theorem3_5 A false q z hinc ht hq hs hz' ε hε
  obtain ⟨c, hc, hC⟩ :=
    pointOracle_line_bound A q z (oracleJoin A (pointOracle q)) (TuringReducible.refl _)
  obtain ⟨N₂, hN₂⟩ := plane_precision_rate_of_dimension (oracleJoin A (pointOracle q)) z hs.le
    hz'.le ε hε
  refine projectionScale_lower_dimension (euclideanPresentation 2) A z
    (a := s + phi t s - 2 * ε) (C := c) (D := c) (by linarith) ?_
  filter_upwards [eventually_ge_atTop (max N N₂)] with r hr
  have h1 := hN r (le_trans (le_max_left _ _) hr)
  have h2 := hC r r le_rfl
  have h3 := hN₂ r (le_trans (le_max_right _ _) hr)
  linarith

/-- Ren–Wang, Theorem 1.1, for graph lines. Let `P` be a set of line parameters `q = (m, b)` with
`dim_H P ≥ t > 0`, so that the line `z₁ = -m z₀ + b` meets `F` in a set of Hausdorff dimension at
least `s > 0` for every `(m, b) ∈ P`. Then `dim_H F ≥ s + min{t, (s + t)/2, 1}`. The set `F` is
arbitrary. -/
theorem renWang_graph_dimH_lower {F P : Set PlanePoint} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hP : ENNReal.ofReal t ≤ dimH P)
    (hF : ∀ q ∈ P, ENNReal.ofReal s ≤
      dimH (F ∩ {z : PlanePoint | z 1 = -(q 0) * z 0 + q 1})) :
    ENNReal.ofReal (s + phi t s) ≤ dimH F := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle (euclideanPresentation 2) F
  refine le_trans ?_ hA
  set U : ℝ≥0∞ := ⨆ z ∈ F, (staticPointDimensions (euclideanPresentation 2) A z).1
  have key : ∀ ε : ℝ, 0 < ε → ε < min s t →
      ENNReal.ofReal (s + phi t s - 5 * ε) ≤ U := by
    intro ε hε hεst
    have hεs : ε < s := lt_of_lt_of_le hεst (min_le_left _ _)
    have hεt : ε < t := lt_of_lt_of_le hεst (min_le_right _ _)
    obtain ⟨q, hqP, hqdim⟩ := exists_direction_of_dimH A P t ε hP ⟨hε, hεt⟩
    have hS : ENNReal.ofReal s ≤ dimH (lineAbscissas F (-(q 0)) (q 1)) := by
      rw [lineAbscissas_dimH]
      exact hF q hqP
    obtain ⟨x, hxS, hxdim⟩ := exists_abscissa_of_dimH (oracleJoin A (pointOracle q))
      (lineAbscissas F (-(q 0)) (q 1)) s ε hS ⟨hε, hεs⟩
    have hzF : linePoint (-(q 0)) (q 1) (x 0) ∈ F := hxS
    have hz1 : (linePoint (-(q 0)) (q 1) (x 0)) 1 =
        -(q 0) * (linePoint (-(q 0)) (q 1) (x 0)) 0 + q 1 := by
      simp
    have hx : euclideanOne (x 0) = x := by
      apply PiLp.ext
      intro j
      have hj : j = (0 : Fin 1) := Fin.eq_zero j
      subst hj
      rfl
    have hzdim : ENNReal.ofReal (s - ε) <
        (staticPointDimensions (euclideanPresentation 2) (oracleJoin A (pointOracle q))
          (linePoint (-(q 0)) (q 1) (x 0))).1 := by
      refine lt_of_lt_of_le hxdim ?_
      have h := slope_dimension_le_lineParameters (oracleJoin A (pointOracle q)) (x 0)
        (-(q 0) * x 0 + q 1)
      rw [hx] at h
      exact h
    have hpt := renWang_graph_point_dimension A q _ hz1 (t := t - ε) (s := s - ε) (ε := ε)
      (by linarith) (by linarith) hε hqdim hzdim
    have hle : (staticPointDimensions (euclideanPresentation 2) A
        (linePoint (-(q 0)) (q 1) (x 0))).1 ≤ U :=
      le_iSup₂ (f := fun z (_ : z ∈ F) =>
        (staticPointDimensions (euclideanPresentation 2) A z).1) _ hzF
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hpt.trans hle)
    have := phi_sub_le_phi_sub t s ε hε.le
    linarith
  by_cases htop : U = ⊤
  · simp [htop]
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    by_contra hlt
    have hlt := not_le.mp hlt
    set c := s + phi t s
    set ε := min (min s t / 2) ((c - U.toReal) / 10)
    have hmin : 0 < min s t := lt_min hs ht
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hε1 : ε < min s t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε2 : ε ≤ (c - U.toReal) / 10 := min_le_right _ _
    have := (ENNReal.ofReal_le_iff_le_toReal htop).mp (key ε hε0 hε1)
    linarith

end

end Kolmogorov.PointToSet
