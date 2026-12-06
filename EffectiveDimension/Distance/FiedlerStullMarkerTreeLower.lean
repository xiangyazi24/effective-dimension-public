/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeBranch

/-!
# A uniform lower bound for the precision profile on the limit set

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

The proof of `profileContract_lower_bound` gives an explicit threshold: the bound
`141 u ≤ 100 F u` holds for every `u` at least the ceiling of the marker level of stage `N₀ + 1`.
The marker level is below `65/64` of the stage scale, and the contract holds from a stage that
depends only on the oracle, so there is one threshold for every point of the limit set of the
marker tree.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

namespace MarkerTree

/-- Fiedler–Stull (2309.11701), Lemma 28: the lower bound `141 u ≤ 100 F u` holds from the ceiling
of the marker level of stage `N₀ + 1`. -/
theorem profileContract_lower_bound_at (F : ℕ → ℕ) (hmono : Monotone F)
    (L m e e' κ lam : ℕ → ℕ) (N₀ : ℕ)
    (hst : ∀ n, N₀ ≤ n → ProfileContractStage F (L n) (m n)
      (stageCeiling (L (n - 1))) (e n) (e' n) (κ n) (lam n)) :
    ∀ u, stageCeiling (L (N₀ + 1)) ≤ u → 141 * u ≤ 100 * F u := by
  have hgrow : ∀ j, j ≤ stageCeiling (L (N₀ + 1 + j)) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hs : ProfileContractStage F (L (N₀ + 1 + j + 1)) (m (N₀ + 1 + j + 1))
          (stageCeiling (L (N₀ + 1 + j))) (e (N₀ + 1 + j + 1))
          (e' (N₀ + 1 + j + 1)) (κ (N₀ + 1 + j + 1)) (lam (N₀ + 1 + j + 1)) :=
        hst _ (by omega)
      have hlt := hs.previous_lt_ceiling
      show j + 1 ≤ stageCeiling (L (N₀ + 1 + j + 1))
      omega
  have hcover : ∀ j u, stageCeiling (L (N₀ + 1)) ≤ u →
      u ≤ stageCeiling (L (N₀ + 1 + j)) → 141 * u ≤ 100 * F u := by
    intro j
    induction j with
    | zero =>
      intro u hu1 hu2
      have hb := (hst (N₀ + 1) (by omega)).ceiling_bound hmono
      have hu : u = stageCeiling (L (N₀ + 1)) := le_antisymm hu2 hu1
      subst hu
      omega
    | succ j ih =>
      intro u hu1 hu2
      rcases le_or_gt u (stageCeiling (L (N₀ + 1 + j))) with hle | hgt
      · exact ih u hu1 hle
      have hs : ProfileContractStage F (L (N₀ + 1 + j + 1)) (m (N₀ + 1 + j + 1))
          (stageCeiling (L (N₀ + 1 + j))) (e (N₀ + 1 + j + 1))
          (e' (N₀ + 1 + j + 1)) (κ (N₀ + 1 + j + 1)) (lam (N₀ + 1 + j + 1)) :=
        hst _ (by omega)
      have hprev := (hst (N₀ + 1 + j) (by omega)).ceiling_bound hmono
      exact hs.interval_bound hmono hprev hgt.le hu2
  exact fun u hu => hcover u u hu (hgrow u)

/-- One threshold for the lower bound `141 u ≤ 100 K_u(y)` on the limit set of the marker tree. -/
theorem exists_uniform_lower (A : Set ℕ) :
    ∃ U₀ : ℕ, ∀ y ∈ (tree A).limitSet, ∀ u : ℕ, U₀ ≤ u → 141 * u ≤ 100 * limitProfile A y u := by
  obtain ⟨E, hE⟩ := limit_contract_of_chain A 16 12
  refine ⟨stageCeiling (2 * stageScale (E + 1 + 1 + 1)), fun y hy u hu => ?_⟩
  obtain ⟨c, hpar, hgood, hball⟩ := exists_chain A hy
  have h1 := (hE c y hpar hgood hball).1
  have hlow := profileContract_lower_bound_at (limitProfile A y) (limitProfile_mono A y)
    (fun n => (c n).L) (fun n => stageScale (n + 1)) (fun n => 2 * (n + 3) + E)
    (fun n => 2 * (stageLog (n + 1) + 1) + E)
    (fun n => oracleNatComplexity A (ratVecCode (c n).P)) (fun n => stageLog (n + 1)) (E + 1)
    (fun n hn => h1 n hn) u
  apply hlow
  have hg := (hgood (E + 1 + 1)).marker_hi
  have : (c (E + 1 + 1)).L ≤ 2 * stageScale (E + 1 + 1 + 1) := by omega
  show stageCeiling (c (E + 1 + 1)).L ≤ u
  refine le_trans ?_ hu
  unfold stageCeiling
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ this)

end MarkerTree

end

end Kolmogorov.PointToSet
