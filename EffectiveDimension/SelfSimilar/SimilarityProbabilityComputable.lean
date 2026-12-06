/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioComputable
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.Oracle.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Computability of similarity probabilities

The contraction ratio of a similarity is the distance between the images
of two rational points at distance one. Represented-map evaluation and
the computable metric table therefore give uniform rational approximations
to all contraction ratios.

Lutz–Mayordomo (2008), Lemma 6.5 and equation (6.4).
-/

namespace Kolmogorov.PointToSet

open Metric
open scoped Computability Topology

noncomputable section

open Classical in
/-- The contraction ratios of a represented variable-ratio IFS are
computable reals relative to the representing oracle. The two rational
test points are the origin and the first standard basis vector.
Lutz–Mayordomo (2008), Lemma 6.5, equation (6.4). -/
theorem variableRatio_ratios_computableIn
    {n k : ℕ} (hn : 0 < n) (O : Set ℕ)
    (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn O S) :
    IsComputableRealFamilyIn O S.ratios.ratio := by
  let q₀ : Fin n → ℚ := fun _ => 0
  let q₁ : Fin n → ℚ := fun j => if j.val = 0 then 1 else 0
  have hsum :
      ∑ j : Fin n,
        dist (rationalEuclideanPoint q₀ j)
          (rationalEuclideanPoint q₁ j) ^ 2 = 1 := by
    classical
    let j₀ : Fin n := ⟨0, hn⟩
    rw [Finset.sum_eq_single j₀]
    · simp [q₀, q₁, rationalEuclideanPoint, j₀]
    · intro j hj hne
      have hjval : j.val ≠ 0 := by
        intro hjzero
        apply hne
        apply Fin.ext
        simpa [j₀] using hjzero
      simp [q₀, q₁, rationalEuclideanPoint, hjval]
    · intro hnot
      exact (hnot (Finset.mem_univ j₀)).elim
  have hbase :
      dist (rationalEuclideanPoint q₀)
        (rationalEuclideanPoint q₁) = 1 := by
    rw [EuclideanSpace.dist_eq, hsum]
    norm_num

  obtain ⟨metricApprox, hmetricComp, hmetricErr⟩ := hS.1
  obtain ⟨F, hFComp, hFErr⟩ :=
    variableRatio_generator_family_evaluator O S hS

  have hshift : Computable (fun z : Fin k × ℕ => z.2 + 2) := by
    exact (Computable.succ.comp (Computable.succ.comp
      (Computable.snd : Computable (fun z : Fin k × ℕ => z.2)))).of_eq fun _ => rfl

  have hfirst :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ => z.1) := by
    exact ComputableIn.fst

  have hzero :
      ComputableIn {charOracle O}
        (fun _ : Fin k × ℕ => q₀) :=
    ComputableIn.const q₀

  have hone :
      ComputableIn {charOracle O}
        (fun _ : Fin k × ℕ => q₁) :=
    ComputableIn.const q₁

  have hsecond :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ => z.2 + 2) :=
    hshift.computableIn

  have harg₀ :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ => (z.1, (q₀, z.2 + 2))) :=
    hfirst.pair (hzero.pair hsecond)

  have harg₁ :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ => (z.1, (q₁, z.2 + 2))) :=
    hfirst.pair (hone.pair hsecond)

  have hvalue₀ :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ => F (z.1, (q₀, z.2 + 2))) :=
    hFComp.comp harg₀

  have hvalue₁ :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ => F (z.1, (q₁, z.2 + 2))) :=
    hFComp.comp harg₁

  have hindex :
      ComputableIn {charOracle O} (equalRatioRationalIndex (n := n)) :=
    equalRatioRationalIndex_computable n |>.computableIn

  have hindex₀ :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ =>
          equalRatioRationalIndex (F (z.1, (q₀, z.2 + 2)))) :=
    hindex.comp hvalue₀

  have hindex₁ :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ =>
          equalRatioRationalIndex (F (z.1, (q₁, z.2 + 2)))) :=
    hindex.comp hvalue₁

  have hmetricArgs :
      ComputableIn {charOracle O}
        (fun z : Fin k × ℕ =>
          ((equalRatioRationalIndex (F (z.1, (q₀, z.2 + 2))),
            equalRatioRationalIndex (F (z.1, (q₁, z.2 + 2)))),
            z.2 + 2)) := by
    have h := (hindex₀.pair hindex₁).pair hsecond
    exact h.of_eq fun _ => rfl

  let approx : Fin k × ℕ → ℚ :=
    fun z => metricApprox
      (((equalRatioRationalIndex (F (z.1, (q₀, z.2 + 2))),
        equalRatioRationalIndex (F (z.1, (q₁, z.2 + 2)))),
        z.2 + 2))

  have happComp : ComputableIn {charOracle O} approx := by
    have h := hmetricComp.comp hmetricArgs
    exact h.of_eq fun _ => rfl

  refine ⟨approx, happComp, ?_⟩
  intro i p

  let u : VariableRatioSpace n :=
    rationalEuclideanPoint (F (i, (q₀, p + 2)))
  let v : VariableRatioSpace n :=
    rationalEuclideanPoint (F (i, (q₁, p + 2)))
  let x : VariableRatioSpace n := rationalEuclideanPoint q₀
  let y : VariableRatioSpace n := rationalEuclideanPoint q₁

  have hu : dist u (S.step i x) < dyadicRadius (p + 2) := by
    exact hFErr i q₀ (p + 2)
  have hv : dist v (S.step i y) < dyadicRadius (p + 2) := by
    exact hFErr i q₁ (p + 2)

  have hcent₀ :
      (euclideanPresentation n).ι
          (equalRatioRationalIndex (F (i, (q₀, p + 2)))) = u :=
    equalRatioRationalIndex_center (F (i, (q₀, p + 2)))

  have hcent₁ :
      (euclideanPresentation n).ι
          (equalRatioRationalIndex (F (i, (q₁, p + 2)))) = v :=
    equalRatioRationalIndex_center (F (i, (q₁, p + 2)))

  have hmetric := hmetricErr
    (equalRatioRationalIndex (F (i, (q₀, p + 2))),
      equalRatioRationalIndex (F (i, (q₁, p + 2))))
    (p + 2)

  have hmetric' :
      |(approx (i, p) : ℝ) - dist u v| <
        dyadicRadius (p + 2) := by
    simpa only [approx, hcent₀, hcent₁, dyadicRadius] using hmetric

  have hdistdist :
      |dist u v - dist (S.step i x) (S.step i y)| ≤
        dist u (S.step i x) + dist v (S.step i y) := by
    apply abs_le.mpr
    constructor
    · have h₁ := dist_triangle (S.step i x) u (S.step i y)
      have h₂ := dist_triangle u v (S.step i y)
      rw [dist_comm (S.step i x) u] at h₁
      linarith
    · have h₁ := dist_triangle u (S.step i x) v
      have h₂ := dist_triangle (S.step i x) (S.step i y) v
      rw [dist_comm (S.step i y) v] at h₂
      linarith

  have hcombined :
      |(approx (i, p) : ℝ) -
        dist (S.step i x) (S.step i y)| <
          3 * dyadicRadius (p + 2) := by
    have habsTriangle :
        |(approx (i, p) : ℝ) -
          dist (S.step i x) (S.step i y)| ≤
          |(approx (i, p) : ℝ) - dist u v| +
          |dist u v - dist (S.step i x) (S.step i y)| := by
      apply abs_le.mpr
      constructor
      · have h₁ :
            -|(approx (i, p) : ℝ) - dist u v| ≤
              (approx (i, p) : ℝ) - dist u v :=
          (abs_le.mp
            (le_rfl :
              |(approx (i, p) : ℝ) - dist u v| ≤
                |(approx (i, p) : ℝ) - dist u v|)).1
        have h₂ :
            -|dist u v - dist (S.step i x) (S.step i y)| ≤
              dist u v - dist (S.step i x) (S.step i y) :=
          (abs_le.mp
            (le_rfl :
              |dist u v - dist (S.step i x) (S.step i y)| ≤
                |dist u v - dist (S.step i x) (S.step i y)|)).1
        linarith
      · have h₁ :
            (approx (i, p) : ℝ) - dist u v ≤
              |(approx (i, p) : ℝ) - dist u v| :=
          (abs_le.mp
            (le_rfl :
              |(approx (i, p) : ℝ) - dist u v| ≤
                |(approx (i, p) : ℝ) - dist u v|)).2
        have h₂ :
            dist u v - dist (S.step i x) (S.step i y) ≤
              |dist u v - dist (S.step i x) (S.step i y)| :=
          (abs_le.mp
            (le_rfl :
              |dist u v - dist (S.step i x) (S.step i y)| ≤
                |dist u v - dist (S.step i x) (S.step i y)|)).2
        linarith
    linarith

  have hscale :
      3 * dyadicRadius (p + 2) < dyadicRadius p := by
    rw [dyadicRadius, dyadicRadius, pow_add]
    have hpow : (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hpow]
    have hp : 0 < (2 : ℝ)⁻¹ ^ p := by positivity
    nlinarith

  have hratio :
      dist (S.step i x) (S.step i y) = S.ratios.ratio i := by
    rw [S.step_dist, hbase]
    ring

  rw [hratio] at hcombined
  exact hcombined.trans hscale

end

end Kolmogorov.PointToSet
