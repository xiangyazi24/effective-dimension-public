/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408SlopeColours
import EffectiveDimension.Distance.FiedlerStull2408ColourPartition

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 19: the unit-slope example under slope colours

`fiedlerStull2408_lemma19_counterexample` gives an optimal prefix machine and the origin for
which the cell `[1, 2]` of the precision profile has slope `1`, so that at `σ = 1/2`,
`t = 1`, `r = 2` no partition of `[1, 2]` into red (slope compared with `1`), `σ`-green and
blue intervals exists. With red compared against `σ` the single interval `[1, 2]` is red, and
the three properties of the repaired Lemma 19 hold for it.
-/

open Set EffectiveDimension.Distance.ProfilePartitionInteger

namespace Kolmogorov.PointToSet

/-- The precision profile `n ↦ K_n(0)` of the origin for the reference machine `U`. -/
noncomputable def machineProfile (U : Map) (n : ℕ) : ℝ :=
  ((machineEuclideanPrecisionComplexity U (0 : PlanePoint) n).toNat : ℝ)

/-- Lemma 19 for the unit-slope example: for the machine of
`fiedlerStull2408_lemma19_counterexample`, at `σ = 1/2`, `t = 1`, `r = 2`, the interval
`[1, 2]` has a partition into red (slope compared with `σ`), `σ`-green and blue intervals
with maximal green, no red-then-blue, and long green in every red–green–blue sequence. -/
theorem fiedlerStull2408_lemma19_counterexample_slope_colours :
    ∃ U : Map, IsOptimalPrefixConditional U ∧
      machineEuclideanPrecisionComplexity U (0 : PlanePoint) 1 = 2 ∧
      machineEuclideanPrecisionComplexity U (0 : PlanePoint) 2 = 3 ∧
      ∃ Q : ColoredPartition
          (fun s => rinterpolate (machineProfile U) s / (1 / 2 : ℝ)) 1 1 2,
        (∀ u v s, 1 ≤ u → u < v → v ≤ 2 → u ≤ s → s ≤ v →
          Green (fun s => rinterpolate (machineProfile U) s / (1 / 2 : ℝ)) 1 u v →
            Q.InGreen s) ∧
        ¬ Q.HasRedBlue ∧ Q.LongRGB := by
  obtain ⟨U, hU, h₁, h₂, -⟩ := fiedlerStull2408_lemma19_counterexample
  refine ⟨U, hU, h₁, h₂, ?_⟩
  have hStep : machineProfile U (1 + 1) = machineProfile U 1 + 1 := by
    change machineProfile U 2 = machineProfile U 1 + 1
    unfold machineProfile
    norm_num [h₁, h₂]
  have hLin (s : ℝ) (hs₁ : 1 ≤ s) (hs₂ : s ≤ 2) :
      rinterpolate (machineProfile U) s = machineProfile U 1 + (s - 1) := by
    have hc := rinterpolate_cell_nat (machineProfile U) 1 (x := s)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hc, hStep]
    push_cast
    ring
  have hRed : Red (fun s => rinterpolate (machineProfile U) s / (1 / 2 : ℝ)) 1 2 :=
    (red_div_iff (σ := 1 / 2) (by norm_num) (rinterpolate (machineProfile U)) 1 2).mpr
      (fun c d hc hcd hd => by
        rw [hLin c hc (by linarith), hLin d (by linarith) hd]
        linarith)
  have hLong : (ColoredPartition.red (by norm_num : (1 : ℝ) < 2) hRed
      (.nil 2) : ColoredPartition
        (fun s => rinterpolate (machineProfile U) s / (1 / 2 : ℝ)) 1 1 2).LongRGB :=
    ⟨True.intro, True.intro⟩
  refine ⟨.red (by norm_num : (1 : ℝ) < 2) hRed (.nil 2), ?_,
    ColoredPartition.not_hasRedBlue_of_longRGB (by norm_num) _ hLong, hLong⟩
  intro u v s hu huv hv _ _ hg
  exact (fiedlerStull2408_lemma19_unitSlope_obstruction (machineProfile U) 1 hStep
    (σ := 1 / 2) (t := 1) (by norm_num) (by norm_num) (by simpa using hu) huv
    (by push_cast; linarith) (Or.inr (Or.inl hg))).elim

end Kolmogorov.PointToSet
