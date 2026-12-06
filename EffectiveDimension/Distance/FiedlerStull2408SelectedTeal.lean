/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Partition
import EffectiveDimension.Distance.FiedlerStull2408Theorem31Algebra
import EffectiveDimension.Distance.FiedlerStullTheorem32

/-!
# Fiedler–Stull (2408.00889), Lemma 27 for the teal steps the partition selects

The partition of §4.2 (`fiedlerStull2408_partition_sum`) chooses, at a teal right endpoint
`b`, the least integer `a` such that the teal condition of (17)–(18)
(`FS2408TealCondition`) holds on all of `[a, b]` (`FS2408PartitionTealStep`). Lemma 27 says
that such an `a` is at least `(c - ε) b` for large `b`, where `c = κ / (D - σ + 2 κ)`
(`fs2408C`). Only the half bound and the suffix clause at `a` are used: the enhanced chord
at `s = a` combines with the two-sided linear strips of the profile of `y` (non-strict
dimension bounds suffice) and the algebra of `fs2408_lemma27_algebra`.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

/-- Fiedler–Stull (2408.00889v2), Lemma 27, (20), for the integer endpoints selected in the
`σ`-partition of the pinned distance profile of `y`: for every `ε > 0` there is a threshold
`R`, depending only on the target and oracle, such that every teal step `[a, b]` with
`R ≤ b` has `(c - ε) b ≤ a`, where `c = fs2408C σ D`. -/
theorem fiedlerStull2408_lemma27_selected
    (A : Set ℕ) (y : PlanePoint) {σ D : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D)
    (hdy : ENNReal.ofReal σ ≤ (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ a b : ℕ, R ≤ b →
      FS2408PartitionTealStep
        (FS2408TealCondition (pinnedDistancePrecisionProfile A y) σ (fs2408Kappa σ D)) a b →
      (fs2408C σ D - ε) * (b : ℝ) ≤ (a : ℝ) := by
  intro ε hε
  obtain ⟨γ₀, hγ₀, hAlgebra⟩ := fs2408_lemma27_algebra hσ hσ1 hσD hε
  set γ : ℝ := min γ₀ (σ / 2) with hγdef
  have hγ : 0 < γ := lt_min hγ₀ (by linarith only [hσ])
  have hγσ : γ < σ := (min_le_right γ₀ (σ / 2)).trans_lt (by linarith only [hσ])
  have hγle : γ ≤ γ₀ := min_le_left _ _
  obtain ⟨c₀, hc₀, hStrip⟩ := fiedlerStull_profile_strips A y hγ hγσ hσD.le hdy hDy
  obtain ⟨B₀, hB₀⟩ := hAlgebra c₀ hc₀
  obtain ⟨R, hR⟩ := exists_nat_gt B₀
  refine ⟨R, fun a b hb hsel => ?_⟩
  obtain ⟨ha, hG, -⟩ := hsel
  have hab : a ≤ b := by omega
  have h2a : 2 * a ≤ b + 1 := by omega
  have hcond := (hG a le_rfl hab).2 h2a
  have hbR : (R : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  exact hB₀ (a : ℝ) (b : ℝ) (pinnedDistancePrecisionProfile A y a)
    (pinnedDistancePrecisionProfile A y b) γ hγ.le hγle (hR.le.trans hbR)
    (Nat.cast_nonneg a) (hStrip a).2 (hStrip b).1 hcond

end

end Kolmogorov.PointToSet
