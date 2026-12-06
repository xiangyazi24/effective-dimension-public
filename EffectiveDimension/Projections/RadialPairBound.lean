/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialChartTransfer
import EffectiveDimension.Projections.RadialLineParameters
import EffectiveDimension.Optimal.DaviesFibre
import EffectiveDimension.Line.PointsOnLines

/-!
# The radial bound at one good pair

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
proof of Theorem 1.3, (16)–(23), at a single pin–target pair. The pair
comes from Lemma 4.1 (`exists_radial_good_pair`): the pin `x` and target `y`
have dimensions at least `a` and `b` relative to the base oracle `B`, the
target retains its information against `J = (B ⊕ H) ⊕ x`, and the joining
line `ℓ`, read in a chart of slope at most one, has positive dimension
relative to `J`. Then
`d^J(ℓ) ≥ min {b, (a + b)/2, 1}`.

The proof feeds the window elimination `radial_window_elimination` with the
line-information inequalities (Theorem 4.3), Theorem 3.5 at the pin and
Theorem 3.7 at the target, both applied to the chart points.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Computability

/-- A real below the lower dimension gives eventual linear lower bounds. -/
theorem dim_lower_eventually (A : Set ℕ) (z : PlanePoint) {d : ℝ} (hd : 0 ≤ d)
    (h : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A z).1) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (d - δ) * (m:ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius m) : ℝ) := by
  intro δ hδ
  obtain ⟨C, hC⟩ := staticPointDimension_linear_lower 2 A z d hd h (δ/2) (by linarith)
  obtain ⟨N, hN⟩ := eventually_log_add_le 0 C (δ/2) le_rfl (by linarith)
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hC m
  have h2 := hN m hm
  have e : (d - δ) * (m:ℝ) = (d - δ/2) * m - δ/2 * m := by ring
  linarith

theorem min_triple_clip {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    min (min b 2) (min ((min a 2 + min b 2) / 2) 1) = min b (min ((a + b) / 2) 1) := by
  rcases le_total a 2 with h1 | h1 <;> rcases le_total b 2 with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2,
      min_eq_right (show (1:ℝ) ≤ (a + 2) / 2 by linarith),
      min_eq_right (show (1:ℝ) ≤ (a + b) / 2 by linarith),
      min_eq_right (show (1:ℝ) ≤ 2 by norm_num), min_eq_right (show (1:ℝ) ≤ b by linarith)]
  · rw [min_eq_right h1, min_eq_left h2,
      min_eq_right (show (1:ℝ) ≤ (2 + b) / 2 by linarith),
      min_eq_right (show (1:ℝ) ≤ (a + b) / 2 by linarith)]
  · rw [min_eq_right h1, min_eq_right h2,
      min_eq_right (show (1:ℝ) ≤ (2 + 2) / 2 by norm_num),
      min_eq_right (show (1:ℝ) ≤ (a + b) / 2 by linarith),
      min_eq_right (show (1:ℝ) ≤ 2 by norm_num), min_eq_right (show (1:ℝ) ≤ b by linarith)]

/-- **The radial bound at one good pair.** Csörnyei–Stull, proof of
Theorem 1.3, (16)–(23). -/
theorem radial_pair_lower (hRW : RenWangIncidenceEstimate) (B H : Set ℕ)
    (x y : PlanePoint) (t : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hax : ENNReal.ofReal a ≤ (staticPointDimensions (euclideanPresentation 2) B x).1)
    (hby : ENNReal.ofReal b ≤ (staticPointDimensions (euclideanPresentation 2) B y).1)
    (hret : OracleRetention B (oracleJoin (oracleJoin B H) (pointOracle x)) y)
    (hchart : (radialChartPoint t y) 0 ≠ (radialChartPoint t x) 0)
    (hslope : |radialChartSlope t x y| ≤ 1)
    (hpos : 0 < (staticPointDimensions (euclideanPresentation 2)
      (oracleJoin (oracleJoin B H) (pointOracle x)) (radialJoiningParameters t x y)).1) :
    ENNReal.ofReal (min b (min ((a + b) / 2) 1)) ≤
      (staticPointDimensions (euclideanPresentation 2)
        (oracleJoin (oracleJoin B H) (pointOracle x)) (radialJoiningParameters t x y)).1 := by
  set J := oracleJoin (oracleJoin B H) (pointOracle x) with hJdef
  set ℓ := radialJoiningParameters t x y with hℓ
  set D := (staticPointDimensions (euclideanPresentation 2) J ℓ).1 with hD
  rcases eq_or_ne D ⊤ with hDtop | hDtop
  · rw [hDtop]; exact le_top
  set u := D.toReal with hudef
  have hDu : D = ENNReal.ofReal u := (ENNReal.ofReal_toReal hDtop).symm
  have hu0 : 0 < u := ENNReal.toReal_pos hpos.ne' hDtop
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · rw [← hb0, min_eq_left (le_min (by linarith) zero_le_one), ENNReal.ofReal_zero]
    exact bot_le
  rw [hDu]
  apply ENNReal.ofReal_le_ofReal
  rw [← min_triple_clip ha hb]
  set a' := min a 2 with ha'def
  set b' := min b 2 with hb'def
  have ha' : 0 < a' := lt_min ha two_pos
  have hb' : 0 < b' := lt_min hbpos two_pos
  -- oracles
  have hBJ : charOracle B ≤ᵀ charOracle J := (oracle_joins B H).trans (oracle_joins _ _)
  have hxJ : charOracle (oracleJoin B (pointOracle x)) ≤ᵀ charOracle J :=
    oracle_joins_least _ _ _ hBJ (oracle_joins_right _ _)
  -- dimensions
  have hdimx := dim_lower_eventually B x ha'.le
    ((ENNReal.ofReal_le_ofReal (min_le_left a 2)).trans hax)
  have hdimy := dim_lower_eventually B y hb'.le
    ((ENNReal.ofReal_le_ofReal (min_le_left b 2)).trans hby)
  have hdimℓ := dim_lower_eventually J ℓ hu0.le hDu.ge
  have huJ : ∀ s : ℝ, s < u → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      s * (m:ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius m) : ℝ) := by
    intro s hs
    obtain ⟨N, hN⟩ := hdimℓ (u - s) (by linarith)
    exact ⟨N, fun m hm => by have := hN m hm; rwa [sub_sub_cancel] at this⟩
  have hfreq : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius n) : ℝ) ≤
        (u + ε) * n := by
    intro ε hε N
    have hlt : D < ENNReal.ofReal (u + ε) := by
      rw [hDu]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨n, hn, h⟩ := Filter.frequently_atTop.mp
      (frequently_dyadic_lt_of_lowerDimension_lt (euclideanPresentation 2) J ℓ (u + ε)
        (by linarith) hlt) N
    exact ⟨n, hn, h.le⟩
  -- chart points
  set xc := radialChartPoint t x with hxc
  set yc := radialChartPoint t y with hyc
  have hℓ0 : ℓ 0 = radialChartSlope t x y := by
    simp [hℓ, radialJoiningParameters]
  have hℓ1 : ℓ 1 = radialChartIntercept t x (radialChartSlope t x y) := by
    simp [hℓ, radialJoiningParameters]
  have hincy : yc 1 = ℓ 0 * yc 0 + ℓ 1 := by
    rw [hℓ0, hℓ1]; exact radialChart_joining t x y hchart
  have hincx : xc 1 = ℓ 0 * xc 0 + ℓ 1 := by
    rw [hℓ0, hℓ1]; unfold radialChartIntercept; ring
  have hl0 : |ℓ 0| ≤ 1 := hℓ0 ▸ hslope
  -- chart transfers
  obtain ⟨Cp, hCp, hp⟩ := chart_precision_transfer B t
  obtain ⟨Cc, hCc, hc⟩ := chart_conditional_transfer B t
  have hinv : ∀ z : PlanePoint, radialChartPoint t (radialChartPoint t z) = z :=
    radialChartPoint_involutive t
  have hdimxc := dim_lower_of_log_le _ _ a' Cp hCp
    (fun m => by have := hp xc m; rwa [hxc, hinv] at this) hdimx
  have hdimyc := dim_lower_of_log_le _ _ b' Cp hCp
    (fun m => by have := hp yc m; rwa [hyc, hinv] at this) hdimy
  have hJxc : ∃ C : ℝ, 0 ≤ C ∧ ∀ q r : ℕ, q ≤ r →
      (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius q) : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 two_pos two_pos B ℓ xc q r : ℝ) +
          C * Real.logb 2 ((r:ℝ) + 2) + C := by
    obtain ⟨C₁, hC₁, h₁⟩ := pointOracle_line_bound B x ℓ J hxJ
    refine ⟨C₁ + Cc, by positivity, fun q r hqr => ?_⟩
    have e1 := h₁ q r hqr
    have e2 := hc ℓ x q r hqr
    unfold windowLog at e2
    have e : (C₁ + Cc) * Real.logb 2 ((r:ℝ) + 2) =
        C₁ * Real.logb 2 ((r:ℝ) + 2) + Cc * Real.logb 2 ((r:ℝ) + 2) := by ring
    linarith
  have T35 := lineIncidence_precision_T35 B hRW xc ℓ hl0 hincx ha' (min_le_right _ _)
    hdimxc J hJxc huJ
  have T37 := lineIncidence_precision_T37 B hRW yc ℓ hl0 hincy hb' (min_le_right _ _) hdimyc
  have hT35 := hT35_of_log_le
    (fun m => (precisionComplexityNat (euclideanPresentation 2) B ℓ (dyadicRadius m) : ℝ))
    (fun m => (conditionalPrecisionComplexityNat 2 2 two_pos two_pos B ℓ x m m : ℝ))
    (fun m => (conditionalPrecisionComplexityNat 2 2 two_pos two_pos B ℓ xc m m : ℝ))
    a' u Cc hCc (fun m => hc ℓ x m m le_rfl) T35
  have hT37 := hT37_of_log_le
    (fun n => (precisionComplexityNat (euclideanPresentation 2) B ℓ (dyadicRadius n) : ℝ))
    (fun m n => (conditionalPrecisionComplexityNat 2 2 two_pos two_pos B ℓ y m n : ℝ))
    (fun m n => (conditionalPrecisionComplexityNat 2 2 two_pos two_pos B ℓ yc m n : ℝ))
    b' Cc hCc (fun m n hmn => hc ℓ y m n hmn) T37
  have hLI1 := lineInformation_first B x y ℓ (oracleRetention_conditional hxJ hret)
  have hLI2 := lineInformation_second B J hBJ y ℓ hret
  exact radial_window_elimination
    (fun n => (precisionComplexityNat (euclideanPresentation 2) B ℓ (dyadicRadius n) : ℝ))
    (fun m => (conditionalPrecisionComplexityNat 2 2 two_pos two_pos B ℓ x m m : ℝ))
    (fun n => (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius n) : ℝ))
    (fun m n => (conditionalPrecisionComplexityNat 2 2 two_pos two_pos B ℓ y m n : ℝ))
    ha' hu0 hLI1 hLI2 hT35 hT37 hfreq

end Kolmogorov.PointToSet
