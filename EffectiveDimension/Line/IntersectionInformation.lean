/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Intersection
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Oracle.ShortestProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Information obtained from the intersection of two rational lines

The rational intersection computation reads the approximant of the
conditioning line from the machine condition and the approximant of
the competing line from the description. Signed dyadic floors and
a finite-offset reconstruction bound transfer the intersection
abscissa to finite-precision conditional information.

Reference: N. Lutz and D. M. Stull, "Bounding the dimension of
points on a line", Information and Computation 275 (2020),
Lemma 3.2 and Appendix A, Observation A.5.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

private theorem lineIntersection_one_distance (x y : ℝ) :
    dist (euclideanOne x) (euclideanOne y) = dist x y := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne]

private theorem lineIntersection_dyadic_error (z : ℝ) (r : ℕ) :
    |(realDyadicFloor z r : ℝ) - z| ≤ dyadicRadius r := by
  obtain ⟨hlo, hhi⟩ := realDyadicFloor_error z r
  rw [abs_sub_comm, abs_of_nonneg hlo]
  exact hhi.le

private theorem lineIntersection_rational_perturbation
    (a b u v x ε : ℝ) (p q : Fin 2 → ℚ)
    (hinc : u * x + v = a * x + b)
    (ha : |(p 0 : ℝ) - a| ≤ ε)
    (hb : |(p 1 : ℝ) - b| ≤ ε)
    (hu : |(q 0 : ℝ) - u| ≤ ε)
    (hv : |(q 1 : ℝ) - v| ≤ ε)
    (hgap : 2 * ε < |a - u|) :
    |(lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) - x| ≤
      (2 * ε * (1 + |x|)) / (|a - u| - 2 * ε) := by
  have hden : p 0 ≠ q 0 := by
    intro heq
    have heqR : (p 0 : ℝ) = (q 0 : ℝ) := by
      exact_mod_cast heq
    have hfirst : |a - (p 0 : ℝ)| ≤ ε := by
      simpa only [abs_sub_comm] using ha
    have hlast :
        a - u = (a - (p 0 : ℝ)) + ((q 0 : ℝ) - u) := by
      rw [← heqR]
      ring
    have htriangle :
        |a - u| ≤ |a - (p 0 : ℝ)| + |(q 0 : ℝ) - u| := by
      rw [hlast]
      exact abs_add_le _ _
    linarith only [htriangle, hfirst, hu, hgap]
  have hpert :=
    lineIntersection_perturbation_separated
      a b u v x (p 0 : ℝ) (p 1 : ℝ)
      (q 0 : ℝ) (q 1 : ℝ) ε
      hinc ha hb hu hv hgap
  have hrat :
      (lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) =
        ((q 1 : ℝ) - (p 1 : ℝ)) /
          ((p 0 : ℝ) - (q 0 : ℝ)) := by
    simp [lineIntersectionRational, hden]
  rw [hrat]
  exact hpert

private theorem lineIntersection_grid_perturbation
    (a b u v x : ℝ) (r : ℕ)
    (hinc : u * x + v = a * x + b)
    (hgap : 2 * dyadicRadius r < |a - u|) :
    let p := realDyadicGrid (lineParameters a b) r
    let q := realDyadicGrid (lineParameters u v) r
    |(lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) - x| ≤
      (2 * dyadicRadius r * (1 + |x|)) /
        (|a - u| - 2 * dyadicRadius r) := by
  let p := realDyadicGrid (lineParameters a b) r
  let q := realDyadicGrid (lineParameters u v) r
  have ha : |(p 0 : ℝ) - a| ≤ dyadicRadius r := by
    simpa only [p, realDyadicGrid, lineParameters_zero] using
      lineIntersection_dyadic_error a r
  have hb : |(p 1 : ℝ) - b| ≤ dyadicRadius r := by
    simpa only [p, realDyadicGrid, lineParameters_one] using
      lineIntersection_dyadic_error b r
  have hu : |(q 0 : ℝ) - u| ≤ dyadicRadius r := by
    simpa only [q, realDyadicGrid, lineParameters_zero] using
      lineIntersection_dyadic_error u r
  have hv : |(q 1 : ℝ) - v| ≤ dyadicRadius r := by
    simpa only [q, realDyadicGrid, lineParameters_one] using
      lineIntersection_dyadic_error v r
  exact lineIntersection_rational_perturbation
    a b u v x (dyadicRadius r) p q hinc ha hb hu hv hgap

private theorem lineIntersection_natural_le_two_pow (n : ℕ) :
    n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

private theorem lineIntersection_large_scales (x : ℝ) :
    ∃ H : ℕ, ∀ t : ℕ, H ≤ t →
      8 * Real.sqrt (1 + x ^ 2) * dyadicRadius t ≤ 1 := by
  obtain ⟨H, hH⟩ :=
    exists_nat_gt (8 * Real.sqrt (1 + x ^ 2) + 1)
  have htwo : (H : ℝ) ≤ (2 : ℝ) ^ H := by
    exact_mod_cast lineIntersection_natural_le_two_pow H
  have hpow :
      8 * Real.sqrt (1 + x ^ 2) ≤ (2 : ℝ) ^ H := by
    linarith only [hH, htwo]
  have hp : 0 < (2 : ℝ) ^ H := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow (inv_pos.mpr hp).le
  have hbase :
      8 * Real.sqrt (1 + x ^ 2) * dyadicRadius H ≤ 1 := by
    simpa [dyadicRadius, inv_pow, mul_inv_cancel₀ (ne_of_gt hp)] using hmul
  refine ⟨H, ?_⟩
  intro t ht
  have hradius : dyadicRadius t ≤ dyadicRadius H :=
    dyadicRadius_antitone ht
  have hfactor : 0 ≤ 8 * Real.sqrt (1 + x ^ 2) := by
    positivity
  exact (mul_le_mul_of_nonneg_left hradius hfactor).trans hbase

private theorem lineIntersection_grid_near
    (a b u v x : ℝ) (r k : ℕ)
    (hinc : u * x + v = a * x + b)
    (hneq : (u, v) ≠ (a, b))
    (hdist :
      dyadicRadius (k + 1) ≤
        dist (lineParameters a b) (lineParameters u v))
    (hkr : k ≤ r)
    (hscale :
      8 * Real.sqrt (1 + x ^ 2) * dyadicRadius (r - k) ≤ 1) :
    let p := realDyadicGrid (lineParameters a b) r
    let q := realDyadicGrid (lineParameters u v) r
    dist
      (rationalEuclideanPoint
        (fun _ : Fin 1 =>
          lineIntersectionRational (p 0) (p 1) (q 0) (q 1)))
      (euclideanOne x) ≤
        (8 * (1 + |x|) * Real.sqrt (1 + x ^ 2)) *
          dyadicRadius (r - k) := by
  let p := realDyadicGrid (lineParameters a b) r
  let q := realDyadicGrid (lineParameters u v) r
  let S : ℝ := Real.sqrt (1 + x ^ 2)
  let Δ : ℝ := dist (lineParameters a b) (lineParameters u v)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hrad : 0 < dyadicRadius r := dyadicRadius_pos r
  have ht : 0 < dyadicRadius (r - k) :=
    dyadicRadius_pos (r - k)
  have hk : 0 < dyadicRadius k := dyadicRadius_pos k
  have hradProd :
      dyadicRadius r =
        dyadicRadius k * dyadicRadius (r - k) := by
    have hsum : k + (r - k) = r := by omega
    calc
      dyadicRadius r = dyadicRadius (k + (r - k)) :=
        congrArg dyadicRadius hsum.symm
      _ = dyadicRadius k * dyadicRadius (r - k) := by
        simp only [dyadicRadius, pow_add]
  have hradSucc :
      dyadicRadius (k + 1) = dyadicRadius k / 2 := by
    simp [dyadicRadius, pow_succ, div_eq_mul_inv]
  have hbase :
      4 * dyadicRadius r * S ≤ dyadicRadius (k + 1) := by
    rw [hradProd, hradSucc]
    have hm := mul_le_mul_of_nonneg_right hscale hk.le
    dsimp only [S] at *
    nlinarith only [hm]
  obtain ⟨_, _, hgeom⟩ :=
    line_intersection_geometry a b u v x hinc hneq
  have hdistEq : Δ = |a - u| * S := by
    have hh : |a - u| * S = Δ :=
      (eq_div_iff (ne_of_gt hS)).mp hgeom
    exact hh.symm
  have hgapFour : 4 * dyadicRadius r ≤ |a - u| := by
    have htmp :
        4 * dyadicRadius r * S ≤ Δ :=
      hbase.trans hdist
    rw [hdistEq] at htmp
    have htmp' :
        (4 * dyadicRadius r) * S ≤ |a - u| * S := by
      nlinarith only [htmp]
    exact (mul_le_mul_iff_of_pos_right hS).mp htmp'
  have hgap : 2 * dyadicRadius r < |a - u| := by
    linarith only [hgapFour, hrad]
  have herror :
      |(lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) -
          x| ≤
        (2 * dyadicRadius r * (1 + |x|)) /
          (|a - u| - 2 * dyadicRadius r) :=
    lineIntersection_grid_perturbation a b u v x r hinc hgap
  have hden : 0 < |a - u| - 2 * dyadicRadius r := by
    linarith only [hgap]
  have hhalf :
      |a - u| / 2 ≤ |a - u| - 2 * dyadicRadius r := by
    linarith only [hgapFour]
  have hdeltaK :
      dyadicRadius k / 2 ≤ |a - u| * S := by
    calc
      dyadicRadius k / 2 = dyadicRadius (k + 1) := hradSucc.symm
      _ ≤ Δ := hdist
      _ = |a - u| * S := hdistEq
  have hhalfMul :=
    mul_le_mul_of_nonneg_right hhalf hS.le
  have hdenLower :
      dyadicRadius k ≤
        4 * S * (|a - u| - 2 * dyadicRadius r) := by
    have htwice :
        dyadicRadius k ≤ 2 * (|a - u| * S) := by
      linarith only [hdeltaK]
    have hfour :
        2 * (|a - u| * S) ≤
          4 * S * (|a - u| - 2 * dyadicRadius r) := by
      nlinarith only [hhalfMul]
    exact htwice.trans hfour
  have hfactor :
      0 ≤ 2 * dyadicRadius (r - k) * (1 + |x|) := by
    positivity
  have hm := mul_le_mul_of_nonneg_right hdenLower hfactor
  have hnumer :
      2 * dyadicRadius r * (1 + |x|) ≤
        (8 * (1 + |x|) * S) *
          dyadicRadius (r - k) *
            (|a - u| - 2 * dyadicRadius r) := by
    have hlhs :
        2 * dyadicRadius r * (1 + |x|) =
          dyadicRadius k * (2 * dyadicRadius (r - k) * (1 + |x|)) := by
      rw [hradProd]
      ring
    rw [hlhs]
    linarith only [hm]
  have hdiv :
      (2 * dyadicRadius r * (1 + |x|)) /
          (|a - u| - 2 * dyadicRadius r) ≤
        (8 * (1 + |x|) * S) * dyadicRadius (r - k) :=
    (div_le_iff₀ hden).mpr hnumer
  have hp :
      rationalEuclideanPoint
          (fun _ : Fin 1 =>
            lineIntersectionRational (p 0) (p 1) (q 0) (q 1)) =
        euclideanOne
          (lineIntersectionRational (p 0) (p 1) (q 0) (q 1) : ℝ) := by
    apply PiLp.ext
    intro j
    fin_cases j
    simp [rationalEuclideanPoint_apply, euclideanOne]
  change
    dist
      (rationalEuclideanPoint
        (fun _ : Fin 1 =>
          lineIntersectionRational (p 0) (p 1) (q 0) (q 1)))
      (euclideanOne x) ≤
      (8 * (1 + |x|) * S) * dyadicRadius (r - k)
  rw [hp, lineIntersection_one_distance, Real.dist_eq]
  exact herror.trans hdiv

/-- A rational line-code pair determines a rational code for its
intersection abscissa. The conditioning line is the second input;
line coordinates are in slope/intercept order.
See Lutz–Stull (2020), Lemma 3.2 and Observation A.5. -/
def lineIntersectionCode (qCode pCode : BitString) : BitString :=
  let p := rationalEuclideanVectorDecode 2 pCode
  let q := rationalEuclideanVectorDecode 2 qCode
  rationalEuclideanVectorCode 1
    (fun _ => lineIntersectionRational (p 0) (p 1) (q 0) (q 1))

/-- The rational intersection-code transformation is computable
without access to the oracle or to the advice condition.
See Lutz–Stull (2020), Lemma 3.2. -/
theorem lineIntersectionCode_computable :
    Computable
      (fun z : BitString × BitString => lineIntersectionCode z.1 z.2) := by
  have hp : Computable
      (fun z : BitString × BitString =>
        rationalEuclideanVectorDecode 2 z.2) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp
      (Computable.snd :
        Computable (@Prod.snd BitString BitString))
    exact h
  have hq : Computable
      (fun z : BitString × BitString =>
        rationalEuclideanVectorDecode 2 z.1) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp
      (Computable.fst :
        Computable (@Prod.fst BitString BitString))
    exact h
  have hp₀ : Computable
      (fun z : BitString × BitString =>
        rationalEuclideanVectorDecode 2 z.2 0) := by
    have h := Computable.fin_app.comp hp
      (Computable.const (0 : Fin 2))
    exact h
  have hp₁ : Computable
      (fun z : BitString × BitString =>
        rationalEuclideanVectorDecode 2 z.2 1) := by
    have h := Computable.fin_app.comp hp
      (Computable.const (1 : Fin 2))
    exact h
  have hq₀ : Computable
      (fun z : BitString × BitString =>
        rationalEuclideanVectorDecode 2 z.1 0) := by
    have h := Computable.fin_app.comp hq
      (Computable.const (0 : Fin 2))
    exact h
  have hq₁ : Computable
      (fun z : BitString × BitString =>
        rationalEuclideanVectorDecode 2 z.1 1) := by
    have h := Computable.fin_app.comp hq
      (Computable.const (1 : Fin 2))
    exact h
  have hargs : Computable
      (fun z : BitString × BitString =>
        ((rationalEuclideanVectorDecode 2 z.2 0,
          rationalEuclideanVectorDecode 2 z.2 1),
         (rationalEuclideanVectorDecode 2 z.1 0,
          rationalEuclideanVectorDecode 2 z.1 1))) :=
    (hp₀.pair hp₁).pair (hq₀.pair hq₁)
  have hratio : Computable
      (fun z : BitString × BitString =>
        lineIntersectionRational
          (rationalEuclideanVectorDecode 2 z.2 0)
          (rationalEuclideanVectorDecode 2 z.2 1)
          (rationalEuclideanVectorDecode 2 z.1 0)
          (rationalEuclideanVectorDecode 2 z.1 1)) := by
    have h := lineIntersectionRational_computable.comp hargs
    exact h
  have hvec : Computable
      (fun z : BitString × BitString =>
        fun _ : Fin 1 =>
          lineIntersectionRational
            (rationalEuclideanVectorDecode 2 z.2 0)
            (rationalEuclideanVectorDecode 2 z.2 1)
            (rationalEuclideanVectorDecode 2 z.1 0)
            (rationalEuclideanVectorDecode 2 z.1 1)) := by
    apply computable_rational_coordinates
    intro j
    exact hratio
  have h := (rationalEuclideanVectorCode_computable 1).comp hvec
  exact h.of_eq (fun _ => rfl)

/-- The intersection code is recovered from the competitor code
with a constant conditional oracle-prefix overhead, because the
machine may read the conditioning line from its condition.
The constant is independent of the two lines and finite advice.
See Lutz–Stull (2020), Lemma 3.2, information estimate. -/
theorem lineIntersectionCode_conditional_cost (A : Set ℕ) :
    ∃ c : ℕ, ∀ (qCode pCode σ : BitString),
      oraclePrefixComplexityNat A
        (lineIntersectionCode qCode pCode) (pairCode pCode σ) ≤
        oraclePrefixComplexityNat A qCode (pairCode pCode σ) + c := by
  let F : BitString × BitString →. BitString := fun sa =>
    Part.some (lineIntersectionCode sa.1 (decodeFirst sa.2))
  have hF : PartrecIn {charOracle A} F := by
    have hargs : Computable
        (fun sa : BitString × BitString =>
          (sa.1, decodeFirst sa.2)) := by
      have hfst :
          Computable (@Prod.fst BitString BitString) :=
        Computable.fst
      have hsnd :
          Computable (@Prod.snd BitString BitString) :=
        Computable.snd
      exact hfst.pair (decodeFirst_computable.comp hsnd)
    have hf : Computable
        (fun sa : BitString × BitString =>
          lineIntersectionCode sa.1 (decodeFirst sa.2)) := by
      have h := lineIntersectionCode_computable.comp hargs
      exact h
    exact hf.partrecIn
  obtain ⟨c, hc⟩ := oracle_partial_map_le A F hF
  refine ⟨c, ?_⟩
  intro qCode pCode σ
  have hmem :
      lineIntersectionCode qCode pCode ∈
        F (qCode, pairCode pCode σ) := by
    simp [F, decodeFirst_pairCode]
  exact hc qCode (pairCode pCode σ)
    (lineIntersectionCode qCode pCode) hmem

private theorem lineIntersection_gridCode_nearby_cost
    (A : Set ℕ) (M : ℝ) :
    ∃ c : ℝ, ∀ (τ : BitString)
      (z : EuclideanSpace ℝ (Fin 1))
      (q : Fin 1 → ℚ) (t : ℕ),
      dist (rationalEuclideanPoint q) z ≤ M * dyadicRadius t →
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 1 (realDyadicGrid z t)) τ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode 1 q) τ : ℝ) +
          c * Real.logb 2 ((t : ℝ) + 2) + c := by
  obtain ⟨cNear, hNear⟩ :=
    advisedPrecisionComplexityNat_le_nearby_rationalCode
      1 (by decide) A M
  obtain ⟨cGrid, hGrid⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 1 (by decide) A
  let c : ℝ := |cNear| + |cGrid| + 1
  refine ⟨c, ?_⟩
  intro τ z q t hnear
  have hN := hNear τ z q t hnear
  have hG := (hGrid τ z t).2
  have hlog :
      0 ≤ Real.logb 2 ((t : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) t
          linarith)
  have hcoeff : cNear + cGrid ≤ c := by
    dsimp [c]
    linarith [le_abs_self cNear, le_abs_self cGrid]
  have hmul :=
    mul_le_mul_of_nonneg_right hcoeff hlog
  linarith only [hN, hG, hcoeff, hmul]

private theorem lineIntersection_code_information
    (A : Set ℕ) (M : ℝ) :
    ∃ c : ℝ, ∀ (σ pCode qCode : BitString)
      (x : ℝ) (t r : ℕ), t ≤ r →
      dist
        (rationalEuclideanPoint
          (fun _ : Fin 1 =>
            lineIntersectionRational
              (rationalEuclideanVectorDecode 2 pCode 0)
              (rationalEuclideanVectorDecode 2 pCode 1)
              (rationalEuclideanVectorDecode 2 qCode 0)
              (rationalEuclideanVectorDecode 2 qCode 1)))
        (euclideanOne x) ≤ M * dyadicRadius t →
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 1
          (realDyadicGrid (euclideanOne x) t))
        (pairCode pCode σ) : ℝ) ≤
        (oraclePrefixComplexityNat A qCode (pairCode pCode σ) : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨cNear, hNear⟩ :=
    lineIntersection_gridCode_nearby_cost A M
  obtain ⟨cMap, hMap⟩ :=
    lineIntersectionCode_conditional_cost A
  let c : ℝ := |cNear| + (cMap : ℝ) + 1
  refine ⟨c, ?_⟩
  intro σ pCode qCode x t r htr hnear
  let z : Fin 1 → ℚ := fun _ =>
    lineIntersectionRational
      (rationalEuclideanVectorDecode 2 pCode 0)
      (rationalEuclideanVectorDecode 2 pCode 1)
      (rationalEuclideanVectorDecode 2 qCode 0)
      (rationalEuclideanVectorDecode 2 qCode 1)
  have hcode :
      rationalEuclideanVectorCode 1 z =
        lineIntersectionCode qCode pCode := rfl
  have hnearZ :
      dist (rationalEuclideanPoint z) (euclideanOne x) ≤
        M * dyadicRadius t := by
    exact hnear
  have hnearCost :=
    hNear (pairCode pCode σ) (euclideanOne x) z t hnearZ
  rw [hcode] at hnearCost
  have hmapNat := hMap qCode pCode σ
  have hmapReal :
      (oraclePrefixComplexityNat A
        (lineIntersectionCode qCode pCode) (pairCode pCode σ) : ℝ) ≤
        (oraclePrefixComplexityNat A qCode (pairCode pCode σ) : ℝ) +
          (cMap : ℝ) := by
    exact_mod_cast hmapNat
  have hlogT :
      0 ≤ Real.logb 2 ((t : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) t
          linarith)
  have hlogR :
      Real.logb 2 ((t : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    have hcast : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
    linarith
  have hcoeffAbs : |cNear| ≤ c := by
    dsimp [c]
    have hcMap : (0 : ℝ) ≤ (cMap : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hcMap]
  have hconst : cNear + (cMap : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cNear]
  have hmul₁ :=
    mul_le_mul_of_nonneg_right
      (le_abs_self cNear) hlogT
  have hmul₂ :=
    mul_le_mul_of_nonneg_left hlogR (abs_nonneg cNear)
  have hlogRNonneg :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r
          linarith)
  have hmul₃ :=
    mul_le_mul_of_nonneg_right hcoeffAbs hlogRNonneg
  linarith only [hnearCost, hmapReal, hconst,
    hmul₁, hmul₂, hmul₃]

private theorem lineIntersection_small_precision
    (A : Set ℕ) (x : ℝ) (H : ℕ) :
    ∃ c : ℝ, ∀ (σ : BitString)
      (p : PlanePoint) (t r : ℕ), t ≤ r → t ≤ H →
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) A
        (euclideanOne x) p t r σ : ℝ) ≤
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  classical
  obtain ⟨cGrid, hGrid⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      1 2 (by decide) (by decide) A
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let B : ℕ := (Finset.range (H + 1)).sup
    (fun t => oraclePrefixComplexityNat A
      (rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne x) t)) [])
  let c : ℝ := |cGrid| + (B : ℝ) + (cIgnore : ℝ) + 2
  refine ⟨c, ?_⟩
  intro σ p t r htr ht
  let X := rationalEuclideanVectorCode 1
    (realDyadicGrid (euclideanOne x) t)
  let P := rationalEuclideanVectorCode 2 (realDyadicGrid p r)
  have hgrid := (hGrid σ (euclideanOne x) p t r).1
  have hmax : max t r = r := max_eq_right htr
  rw [hmax] at hgrid
  have hignoreNat :
      oraclePrefixComplexityNat A X (pairCode P σ) ≤
        oraclePrefixComplexityNat A X [] + cIgnore := by
    exact hIgnore X (pairCode P σ)
  have hignoreReal :
      (oraclePrefixComplexityNat A X (pairCode P σ) : ℝ) ≤
        (oraclePrefixComplexityNat A X [] : ℝ) +
          (cIgnore : ℝ) := by
    exact_mod_cast hignoreNat
  have hmem : t ∈ Finset.range (H + 1) := by
    exact Finset.mem_range.mpr (by omega)
  have hB :
      oraclePrefixComplexityNat A X [] ≤ B := by
    exact Finset.le_sup (f := fun t =>
      oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 1
          (realDyadicGrid (euclideanOne x) t)) []) hmem
  have hBReal :
      (oraclePrefixComplexityNat A X [] : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hB
  have hlog :
      0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r
          linarith)
  have hcoeff : cGrid ≤ c := by
    dsimp [c]
    linarith [le_abs_self cGrid,
      Nat.cast_nonneg (α := ℝ) B,
      Nat.cast_nonneg (α := ℝ) cIgnore]
  have hconst :
      cGrid + (cIgnore : ℝ) + (B : ℝ) ≤ c := by
    dsimp [c]
    linarith [le_abs_self cGrid]
  have hmul := mul_le_mul_of_nonneg_right hcoeff hlog
  change
    (advisedConditionalPrecisionComplexityNat
      1 2 (by decide) (by decide) A
      (euclideanOne x) p t r σ : ℝ) ≤
    (oraclePrefixComplexityNat A X (pairCode P σ) : ℝ) +
      cGrid * Real.logb 2 ((r : ℝ) + 2) + cGrid at hgrid
  linarith only [hgrid, hignoreReal, hBReal, hconst, hmul]

/-- A distinct line through (x,a*x+b), whose parameter distance
from (a,b) is at least 2^{-(k+1)}, carries enough finite-precision
conditional information to describe x at precision r-k, up to
a logarithmic scale term. The fixed oracle and the coding constant
are uniform in the finite advice and the competing line.
See Lutz–Stull (2020), Lemma 3.2 and Appendix A,
Observation A.5. -/
theorem lineIntersection_information_with_advice
    (A : Set ℕ) (a b x : ℝ) :
    ∃ c : ℝ, ∀ (σ : BitString) (u v : ℝ) (r k : ℕ),
      u * x + v = a * x + b →
      (u, v) ≠ (a, b) →
      dyadicRadius (k + 1) ≤
        dist (lineParameters a b) (lineParameters u v) →
      k ≤ r →
      (advisedConditionalPrecisionComplexityNat
        1 2 (by decide) (by decide) A
        (euclideanOne x) (lineParameters a b) (r - k) r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (lineParameters u v) (lineParameters a b) r r σ : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨H, hH⟩ := lineIntersection_large_scales x
  let M : ℝ := 8 * (1 + |x|) * Real.sqrt (1 + x ^ 2)
  have _hM : 0 ≤ M := by
    dsimp [M]
    positivity
  obtain ⟨cDecode, hDecode⟩ :=
    lineIntersection_code_information A M
  obtain ⟨cSmall, hSmall⟩ :=
    lineIntersection_small_precision A x H
  obtain ⟨cX, hX⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      1 2 (by decide) (by decide) A
  obtain ⟨cQ, hQ⟩ :=
    advisedConditionalPrecisionComplexity_gridCode_equiv
      2 2 (by decide) (by decide) A
  let c : ℝ := |cDecode| + |cSmall| + |cX| + |cQ| + 4
  refine ⟨c, ?_⟩
  intro σ u v r k hinc hneq hdist hkr
  let pCode := rationalEuclideanVectorCode 2
    (realDyadicGrid (lineParameters a b) r)
  let qCode := rationalEuclideanVectorCode 2
    (realDyadicGrid (lineParameters u v) r)
  let t : ℕ := r - k
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have htr : t ≤ r := Nat.sub_le r k
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r
          linarith)
  by_cases hlarge : H ≤ t
  · have hscale := hH t hlarge
    have hnear :
        dist
          (rationalEuclideanPoint
            (fun _ : Fin 1 =>
              lineIntersectionRational
                (rationalEuclideanVectorDecode 2 pCode 0)
                (rationalEuclideanVectorDecode 2 pCode 1)
                (rationalEuclideanVectorDecode 2 qCode 0)
                (rationalEuclideanVectorDecode 2 qCode 1)))
          (euclideanOne x) ≤ M * dyadicRadius t := by
      simpa only [pCode, qCode, t, M,
        rationalEuclideanVectorDecode_code] using
        lineIntersection_grid_near a b u v x r k
          hinc hneq hdist hkr hscale
    have hcostDecode :=
      hDecode σ pCode qCode x t r htr hnear
    have hcostX :=
      (hX σ (euclideanOne x) (lineParameters a b) t r).1
    have hcostQ :=
      (hQ σ (lineParameters u v) (lineParameters a b) r r).2
    have hmax : max t r = r := max_eq_right htr
    rw [hmax] at hcostX
    simp only [max_self] at hcostQ
    have hcombine : cX + cDecode + cQ ≤ c := by
      dsimp [c]
      linarith [le_abs_self cX, le_abs_self cDecode,
        le_abs_self cQ, abs_nonneg cSmall]
    have hcoeff :=
      mul_le_mul_of_nonneg_right hcombine hL
    have hresult :
        (advisedConditionalPrecisionComplexityNat
          1 2 (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) t r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (lineParameters u v) (lineParameters a b) r r σ : ℝ) +
          c * L + c := by
      dsimp only [pCode, qCode, L] at hcostX hcostQ hcostDecode
      linarith only [hcostX, hcostDecode, hcostQ, hcombine, hcoeff]
    simpa only [t, L] using hresult
  · have ht : t ≤ H := by omega
    have hsmall :=
      hSmall σ (lineParameters a b) t r htr ht
    have hnonneg :
        0 ≤ (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (lineParameters u v) (lineParameters a b) r r σ : ℝ) :=
      Nat.cast_nonneg _
    have hcombine : cSmall ≤ c := by
      dsimp [c]
      linarith [le_abs_self cSmall, abs_nonneg cDecode,
        abs_nonneg cX, abs_nonneg cQ]
    have hcoeff :=
      mul_le_mul_of_nonneg_right hcombine hL
    have hresult :
        (advisedConditionalPrecisionComplexityNat
          1 2 (by decide) (by decide) A
          (euclideanOne x) (lineParameters a b) t r σ : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide) A
          (lineParameters u v) (lineParameters a b) r r σ : ℝ) +
          c * L + c := by
      linarith only [hsmall, hnonneg, hcombine, hcoeff]
    simpa only [t, L] using hresult

end Kolmogorov.PointToSet
