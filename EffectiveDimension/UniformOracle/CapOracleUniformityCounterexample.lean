/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.ShortConditionalOutputs
import EffectiveDimension.UniformOracle.IntegerPointCapPrograms
import EffectiveDimension.UniformOracle.CapOracle
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import EffectiveDimension.Projections.DyadicWindowSlope

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory
open scoped ENNReal Computability

noncomputable section

/-- The all-point, common-onset strengthening of the cap-oracle statements in
Lutz–Stull, arXiv:1612.00143v3, Lemma 8, and Stull, arXiv:2102.00134v3,
Lemma 8, is false. We use the intended standard
mixed-precision conditional complexity: the supremum over conditioning
centers at precision `r` of the infimum over output centers at precision `t`,
rather than the typographical formulas on p. 3 of arXiv:2102.00134v3.
Already at cap rate one, capped dimension two and output dimension one,
for every common nonnegative logarithmic constant and common onset there
exist a planar point of lower dimension two and a scale at which every
total oracle violates the profile at precision two or finite conditional
preservation at output precision two for some output point.
This concerns the all-point common-onset assertion on unbounded Euclidean
space. The related cap lemma of Lutz–Stull, arXiv:1711.02124v2,
PDF Lemma 3.4 (p. 11), states its errors using `O(log r)`.
Its library formalization `lutzStull_capLemma_uniformOracle` in
`EffectiveDimension.UniformOracle.CapOracle` explicitly fixes the capped
point before choosing the logarithmic constant and is unaffected.
A universal asymptotic coefficient with point-dependent onset is not
ruled out here. -/
theorem capOracle_all_points_uniform_false :
    ∀ C : ℝ, 0 ≤ C → ∀ R : ℕ,
      ∃ (r : ℕ) (z : PlanePoint),
        R ≤ r ∧ 3 ≤ r ∧
        (staticPointDimensions (euclideanPresentation 2) ∅ z).1 = 2 ∧
        ∀ D : Set ℕ,
          (|(uPrecisionComplexityNat 2 D z 2 : ℝ) -
              min (r : ℝ) (uPrecisionComplexityNat 2 ∅ z 2 : ℝ)| >
            C * (Real.logb 2 ((r : ℝ) + 2) + 1)) ∨
          ∃ y : RealPoint,
            |(uConditionalPrecisionComplexityNat 1 2 D y z 2 r : ℝ) -
              (uConditionalPrecisionComplexityNat 1 2 ∅ y z 2 r : ℝ)| >
              C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  intro C hC R
  obtain ⟨c₁, hc₁⟩ := short_conditional_outputs_low_complexity
  obtain ⟨c, hc⟩ := integer_point_cap_shortest_program
  obtain ⟨a, ha⟩ := exists_nat_ge C
  let B : ℕ := a + 2 * c + 1
  let M : ℕ := c₁ * (B + 2) + B + 1
  obtain ⟨N, _, hN⟩ := exists_scale_log_le_fraction
    (1 / (10 * ((M : ℝ) + 1))) (by positivity)
  let r : ℕ := max (max R (c + 4)) N
  have hR : R ≤ r :=
    (le_max_left R (c + 4)).trans (le_max_left (max R (c + 4)) N)
  have hcr : c + 4 ≤ r :=
    (le_max_right R (c + 4)).trans (le_max_left (max R (c + 4)) N)
  have hr : 3 ≤ r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let g : ℕ := Nat.clog 2 (r + 2)
  let ℓ : ℕ := g + 3
  let h : ℕ := B * ℓ
  let k : ℕ := 2 * r + c + 2
  let E : ℝ := C * (Real.logb 2 ((r : ℝ) + 2) + 1)
  have hlogone : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith only [hrpos])
  have hceil : ⌈Real.logb 2 ((r : ℝ) + 2)⌉₊ = g := by
    simpa only [g, Nat.cast_add, Nat.cast_ofNat] using
      Real.natCeil_logb_natCast 2 (r + 2)
  have hglo : Real.logb 2 ((r : ℝ) + 2) ≤ (g : ℝ) := by
    rw [← hceil]
    exact Nat.le_ceil _
  have hghi : (g : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) + 1 := by
    rw [← hceil]
    exact (Nat.ceil_lt_add_one (by linarith only [hlogone])).le
  have hℓone : (1 : ℝ) ≤ (ℓ : ℝ) := by
    exact_mod_cast (show 1 ≤ ℓ by dsimp [ℓ]; omega)
  have hlogℓ : Real.logb 2 ((r : ℝ) + 2) + 1 ≤ (ℓ : ℝ) := by
    dsimp [ℓ]
    push_cast
    linarith only [hglo]
  have hℓhi : (ℓ : ℝ) ≤ 5 * Real.logb 2 ((r : ℝ) + 2) := by
    dsimp [ℓ]
    push_cast
    linarith only [hghi, hlogone]
  have hscaled : Real.logb 2 ((r : ℝ) + 2) * (10 * ((M : ℝ) + 1)) ≤
      (r : ℝ) := by
    apply (le_div_iff₀ (by positivity : 0 < 10 * ((M : ℝ) + 1))).mp
    calc
      Real.logb 2 ((r : ℝ) + 2) ≤
          (1 / (10 * ((M : ℝ) + 1))) * (r : ℝ) :=
        hN r (le_max_right (max R (c + 4)) N)
      _ = (r : ℝ) / (10 * ((M : ℝ) + 1)) := by ring
  have hlarge : (M : ℝ) * (ℓ : ℝ) < (r : ℝ) := by
    calc
      (M : ℝ) * (ℓ : ℝ) ≤ ((M : ℝ) + 1) * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg ℓ)
      _ ≤ ((M : ℝ) + 1) * (5 * Real.logb 2 ((r : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hℓhi (by positivity)
      _ ≤ (r : ℝ) / 2 := by linarith only [hscaled]
      _ < (r : ℝ) := by linarith only [hrpos]
  have hE : E ≤ (a : ℝ) * (ℓ : ℝ) := by
    calc
      E ≤ C * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hlogℓ hC
      _ ≤ (a : ℝ) * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg ℓ)
  have hcℓ : (c : ℝ) ≤ (c : ℝ) * (ℓ : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hℓone (Nat.cast_nonneg c)
  have hBerr : E + 2 * (c : ℝ) ≤ (B : ℝ) * (ℓ : ℝ) := by
    dsimp [B]
    push_cast
    linarith only [hE, hcℓ, hℓone]
  have hBM : (B : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show B ≤ M by dsimp [M]; omega)
  have herr : E + 2 * (c : ℝ) < (r : ℝ) :=
    (hBerr.trans (mul_le_mul_of_nonneg_right hBM (Nat.cast_nonneg ℓ))).trans_lt hlarge
  have hherr : E + (c : ℝ) * (ℓ : ℝ) + (c : ℝ) ≤ (h : ℝ) := by
    dsimp [h, B]
    push_cast
    linarith only [hE, hcℓ, hℓone]
  have hpow : r + 2 ≤ (2 : ℕ) ^ g := Nat.le_pow_clog (by decide) _
  have hkpow : k + 2 ≤ (2 : ℕ) ^ (g + 2) := by
    rw [pow_add]
    norm_num
    dsimp [k]
    omega
  have hklog : Nat.clog 2 (k + 2) ≤ g + 2 := Nat.clog_le_of_le_pow hkpow
  have hmlog : Nat.clog 2 (2 * r + 2) ≤ g + 2 :=
    (Nat.clog_mono_right 2 (show 2 * r + 2 ≤ k + 2 by dsimp [k]; omega)).trans hklog
  obtain ⟨w, _, hwK, hw⟩ := hc₁ h (2 * r) k
  let z₀ : PlanePoint := lineParameters (Encodable.encode w : ℝ) 0
  have hball : 0 < (volume : Measure PlanePoint)
      (Metric.ball z₀ (dyadicRadius (r + 4))) :=
    Metric.measure_ball_pos (volume : Measure PlanePoint) z₀ (dyadicRadius_pos _)
  have hae : ∀ᵐ z ∂((volume : Measure PlanePoint).restrict
      (Metric.ball z₀ (dyadicRadius (r + 4)))),
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1 = 2 := by
    apply ae_restrict_of_ae
    simpa only [Nat.cast_ofNat] using euclidean_ae_full_relative_dimension 2 (∅ : Set ℕ)
  obtain ⟨z, hz, hdim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hball.ne' hae
  have hnear : dist z (lineParameters (Encodable.encode w : ℝ) 0) <
      dyadicRadius (r + 4) := by
    simpa only [Metric.mem_ball, z₀] using hz
  have hbase := (hc w r z hr hnear ∅).1
  have hkR : (k : ℝ) ≤ (uK ∅ w [] : ℝ) := by exact_mod_cast hwK
  have hmin : min (r : ℝ) (uPrecisionComplexityNat 2 ∅ z 2 : ℝ) = (r : ℝ) := by
    apply min_eq_left
    have hb := (abs_le.mp hbase).1
    dsimp [k] at hkR
    push_cast at hkR
    linarith only [hb, hkR, hrpos]
  refine ⟨r, z, hR, hr, hdim, fun D => ?_⟩
  by_cases hcap : |(uPrecisionComplexityNat 2 D z 2 : ℝ) -
      min (r : ℝ) (uPrecisionComplexityNat 2 ∅ z 2 : ℝ)| > E
  · exact Or.inl hcap
  · have hcap' := abs_le.mp (le_of_not_gt hcap)
    rw [hmin] at hcap'
    obtain ⟨hword, p, hplen, hinc, hcond, hrec⟩ := hc w r z hr hnear D
    have hlo : (r : ℝ) - E - (c : ℝ) ≤ (uK D w [] : ℝ) := by
      linarith only [hcap'.1, (abs_le.mp hword).2]
    have hhi : (uK D w [] : ℝ) ≤ (r : ℝ) + E + (c : ℝ) := by
      linarith only [hcap'.2, (abs_le.mp hword).1]
    have hLle : uK D w [] ≤ 2 * r := by
      have hreal : (uK D w [] : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by
        push_cast
        have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        linarith only [hhi, herr, hc_nonneg]
      exact_mod_cast hreal
    have hplenle : p.length ≤ 2 * r := hplen.trans_le hLle
    have hLlog : Nat.clog 2 (uK D w [] + 2) + 1 ≤ ℓ := by
      have hb := (Nat.clog_mono_right 2 (Nat.add_le_add_right hLle 2)).trans hmlog
      dsimp [ℓ]
      omega
    right
    refine ⟨euclideanOne (Encodable.encode p : ℝ), ?_⟩
    change |(uConditionalPrecisionComplexityNat 1 2 D
        (euclideanOne (Encodable.encode p : ℝ)) z 2 r : ℝ) -
      (uConditionalPrecisionComplexityNat 1 2 ∅
        (euclideanOne (Encodable.encode p : ℝ)) z 2 r : ℝ)| > E
    by_contra! hpres
    have hrecR : (uConditionalPrecisionComplexityNat 1 2 D
        (euclideanOne (Encodable.encode p : ℝ)) z 2 r : ℝ) ≤ (c : ℝ) * (ℓ : ℝ) := by
      exact_mod_cast hrec.trans (Nat.mul_le_mul_left c hLlog)
    have hcondR : (uK ∅ p w : ℝ) ≤
        (uConditionalPrecisionComplexityNat 1 2 ∅
          (euclideanOne (Encodable.encode p : ℝ)) z 2 r : ℝ) + (c : ℝ) := by
      exact_mod_cast hcond
    have hshort : uK ∅ p w ≤ h := by
      have hreal : (uK ∅ p w : ℝ) ≤ (h : ℝ) := by
        linarith only [hrecR, hcondR, (abs_le.mp hpres).1, hherr]
      exact_mod_cast hreal
    have hpK := hw p hplenle hshort
    have hheaders : h + Nat.clog 2 (2 * r + 2) + Nat.clog 2 (k + 2) + 1 ≤
        (B + 2) * ℓ := by
      calc
        _ ≤ h + 2 * ℓ := by dsimp [ℓ]; omega
        _ = (B + 2) * ℓ := by dsimp [h]; ring
    have hlowK : (uK ∅ p [] : ℝ) ≤ (c₁ : ℝ) * (((B + 2) * ℓ : ℕ) : ℝ) := by
      exact_mod_cast hpK.trans (Nat.mul_le_mul_left c₁ hheaders)
    have hsum : (uK ∅ p [] : ℝ) + E + 2 * (c : ℝ) ≤ (M : ℝ) * (ℓ : ℝ) := by
      dsimp [M]
      push_cast at hlowK ⊢
      linarith only [hlowK, hBerr, hℓone]
    have hincR : (uK D w [] : ℝ) ≤ (uK ∅ p [] : ℝ) + (c : ℝ) := by
      exact_mod_cast hinc
    linarith only [hlo, hincR, hsum, hlarge]

/- Lutz–Stull, arXiv:1711.02124v2, PDF Lemma 3.4 (p. 11).
The exact public theorem is already imported from CapOracle. This example
checks its dependent type, without introducing a competing declaration. -/
example (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ D : ℝ → ℕ → Set ℕ,
      (∀ η r, D η r = finiteAdviceOracle (advisedCapAdvice n hn A x η r)) ∧
      CapOracleClauses m n A x D (fun _ => True) :=
  _root_.Kolmogorov.PointToSet.lutzStull_capLemma_uniformOracle m n hm hn A x

end

end Kolmogorov.PointToSet
