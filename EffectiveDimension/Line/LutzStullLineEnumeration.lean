/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationSeparation
import EffectiveDimension.Line.LineEnumerationHittingDescription
import EffectiveDimension.Line.LineEnumerationUniformPool

/-!
# The uniform finite line enumeration inequality

Lutz–Stull, arXiv:1612.00143v3, Lemma 6. Finite effective hitting sets
give a short representative for every frequent approximate-incidence
query. The constant is fixed before the precision, all three rates and
the observation oracle.
-/

namespace Kolmogorov.PointToSet

/-- Lutz–Stull, arXiv:1612.00143v3, Lemma 6. The hypotheses use
unrelativized complexity; the observation and triple use the uniform
oracle machine. The bound holds for positive real rates at all precisions,
without paying for descriptions of the rates. -/
theorem lutzStull1612_lemma6 (a b x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (ε η δ : ℝ), 0 < ε → 0 < η → 0 < δ →
      (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters a b) (dyadicRadius r) : ℝ) ≤
        (η+ε)*r →
      (∀ u v : ℝ, u*x+v=a*x+b →
        dyadicRadius r ≤ dist (lineParameters u v) (lineParameters a b) →
        dist (lineParameters u v) (lineParameters a b) < 1 →
        (η-ε)*r + δ*((r : ℝ) + Real.logb 2 (dist (lineParameters u v) (lineParameters a b))) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅ (lineParameters u v) (dyadicRadius r) : ℝ)) →
      ∀ A : Set ℕ, (uPrecisionComplexityNat 3 A (lineTriplePoint a b x) r : ℝ) ≤
        uPrecisionComplexityNat 2 A (linePoint a b x) r +
        (4*ε/δ)*r + C*(Real.logb 2 ((r : ℝ)+2)+1) := by
  obtain ⟨p₀, M, hp₀, hM, hc⟩ := lineEnumerationTest_complete a b x
  obtain ⟨B, hB⟩ := exists_nat_gt (|x| + |a*x+b|)
  have hbox (r : ℕ) : linePointPrecisionWord a b x r ∈ lineEnumerationQueries B r :=
    linePointPrecisionWord_mem_queries B a b x (by linarith [abs_nonneg (a*x+b)])
      (by linarith [abs_nonneg x]) r
  obtain ⟨C, hC, hbound⟩ := lineEnumeration_of_hit_complexity a b x p₀ M hp₀ hM
    (lineCompatiblePool p₀ M) (fun k q w hw => ((lineCompatiblePool_mem_iff p₀ M k q w).mp hw).2)
    (lineEnumeration_uniform_compatible_bound p₀ M a b x hc) (by
    intro D _
    obtain ⟨D₀, hD₀⟩ := exists_nat_gt D
    obtain ⟨C, _, hs⟩ := lineCompatiblePool_exists_hitting_description p₀ M B D₀
    refine ⟨C, fun r k hk hP => hs r k _ ?_ (hbox r) hP⟩
    have hh := hk.trans (mul_le_mul_of_nonneg_right hD₀.le
      (show 0 ≤ (r : ℝ)+2 by positivity))
    exact_mod_cast hh)
  exact ⟨C, hC, fun r ε η δ hε hη hδ hcost hsep => hbound r ε η δ hε hη hδ ⟨hcost,hsep⟩⟩

end Kolmogorov.PointToSet
