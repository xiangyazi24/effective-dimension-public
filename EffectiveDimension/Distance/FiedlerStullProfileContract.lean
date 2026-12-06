/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageDecoder
import EffectiveDimension.Distance.FiedlerStullSaturatedCrossing

/-!
# Profile contracts of the marker stages

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

A stage with marker level `L`, scale `m`, previous ceiling `p`, slack `e`,
ceiling slack `e'`, marker value `κ` and jump `λ` constrains a monotone integer
profile `F` in four ways: on `[p, m]` it climbs with slope two up to the slack
`e`; at `L - 1` it equals `κ` up to `e`; on `[L, ∞)` it lies above
`κ + λ + min (2 (u - L)) T` with `T = 2 ⌊21 L / 40⌋`; and at the ceiling
`k = ⌊21 L / 10⌋` it lies below `κ + T + e'`.

From these per-stage facts we derive, by pure arithmetic,

* `ProfileContractStage.saturated`: each stage is a saturated profile stage
  with `M = L - 1` and ceiling `k`;
* `ProfileContractStage.ceiling_bound`: `F k ≥ 1.42 k` at the ceiling;
* `ProfileContractStage.interval_bound`: `F u ≥ 1.41 u` on `[p, k]` once
  `F p ≥ 1.42 p` at the previous ceiling;

and, for a sequence of stages whose previous ceiling is the ceiling of the
preceding stage, the two sequence statements `profileContract_saturated`
(every late stage is saturated) and `profileContract_lower_bound`
(`F u ≥ 1.41 u` for all large `u`).
-/

namespace Kolmogorov.PointToSet

/-- Fiedler–Stull (2309.11701), Lemma 28: the arithmetic contract that one
marker stage imposes on a monotone integer profile `F`. The stage has marker
level `L`, scale `m`, previous ceiling `p`, slack `e`, ceiling slack `e'`,
marker value `κ` and jump `lam`; the free block has width
`2 * stageWidth L` and the stage ceiling is `stageCeiling L`. -/
structure ProfileContractStage (F : ℕ → ℕ) (L m p e e' κ lam : ℕ) : Prop where
  /-- The marker level exceeds the scale by the factor `129/128`. -/
  marker_upper : 129 * m ≤ 128 * L
  /-- The marker level is at most `65/64` times the scale. -/
  marker_lower : 64 * L ≤ 65 * m
  /-- The scale is at least `1000`. -/
  scale_large : 1000 ≤ m
  /-- The previous ceiling is at most `m / 10000`. -/
  previous_small : 10000 * p ≤ m
  /-- The slack is at most one percent of the previous ceiling. -/
  slack_small : 100 * e ≤ p
  /-- The jump exceeds four slacks by at least `100`. -/
  jump_large : 4 * e + 100 ≤ lam
  /-- The ceiling slack is at most one percent of the marker level. -/
  ceiling_slack_small : 100 * e' ≤ L
  /-- On `[p, m]` the profile climbs with slope two, up to the slack. -/
  filler : ∀ u, p ≤ u → u ≤ m → F p + 2 * (u - p) ≤ F u + e
  /-- The marker value `κ` is the profile value at `L - 1`, up to the slack. -/
  marker_value : F (L - 1) ≤ κ ∧ κ ≤ F (L - 1) + e
  /-- Above `L` the profile carries the jump and then climbs with slope two
  across the free block. -/
  free_block : ∀ u, L ≤ u →
    κ + lam + min (2 * (u - L)) (2 * stageWidth L) ≤ F u + e
  /-- At the ceiling the profile has climbed no further than the free block. -/
  ceiling_value : F (stageCeiling L) ≤ κ + 2 * stageWidth L + e'

namespace ProfileContractStage

variable {F : ℕ → ℕ} {L m p e e' κ lam : ℕ}

/-- Floor bounds for the half-width `⌊21 L / 40⌋`. -/
theorem stageWidth_bounds (L : ℕ) :
    40 * stageWidth L ≤ 21 * L ∧ 21 * L < 40 * stageWidth L + 40 := by
  unfold stageWidth
  omega

/-- Floor bounds for the ceiling `⌊21 L / 10⌋`. -/
theorem stageCeiling_bounds (L : ℕ) :
    10 * stageCeiling L ≤ 21 * L ∧ 21 * L < 10 * stageCeiling L + 10 := by
  unfold stageCeiling
  omega

/-- Fiedler–Stull (2309.11701), Lemma 28: the profile at the marker
predecessor `L - 1` is at least `2 (m - p) - e` above `F p`. -/
theorem marker_lower_value (h : ProfileContractStage F L m p e e' κ lam)
    (hmono : Monotone F) : F p + 2 * (m - p) ≤ F (L - 1) + e := by
  have h1 := h.marker_upper
  have h2 := h.scale_large
  have hfill := h.filler m (by have := h.previous_small; omega) le_rfl
  have hFm : F m ≤ F (L - 1) := hmono (by omega)
  omega

/-- Fiedler–Stull (2309.11701), Lemma 28: every stage satisfying the profile
contract is a saturated profile stage with `M = L - 1` and ceiling
`stageCeiling L`. -/
theorem saturated (h : ProfileContractStage F L m p e e' κ lam)
    (hmono : Monotone F) : SaturatedProfileStage F (L - 1) (stageCeiling L) := by
  have h1 := h.marker_upper
  have h2 := h.marker_lower
  have h3 := h.scale_large
  have h4 := h.previous_small
  have h5 := h.slack_small
  have h6 := h.jump_large
  have h7 := h.ceiling_slack_small
  have hW := stageWidth_bounds L
  have hK := stageCeiling_bounds L
  obtain ⟨hk1, hk2⟩ := h.marker_value
  have hlow := h.marker_lower_value hmono
  have hF0 : F 0 ≤ F p := hmono (Nat.zero_le _)
  have hjump := h.free_block L le_rfl
  have hceil := h.ceiling_value
  have hL1 : L - 1 + 1 = L := by omega
  rw [SaturatedProfileStage, hL1]
  refine ⟨by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
  intro u hu1 hu2
  have hfb := h.free_block u hu1
  have hmin : u - L ≤ min (2 * (u - L)) (2 * stageWidth L) :=
    le_min (by omega) (by omega)
  omega

/-- Fiedler–Stull (2309.11701), Lemma 28: at the stage ceiling
`k = stageCeiling L` the profile satisfies `F k ≥ 1.42 k`. -/
theorem ceiling_bound (h : ProfileContractStage F L m p e e' κ lam)
    (hmono : Monotone F) : 142 * stageCeiling L ≤ 100 * F (stageCeiling L) := by
  have h1 := h.marker_upper
  have h2 := h.marker_lower
  have h3 := h.scale_large
  have h4 := h.previous_small
  have h5 := h.slack_small
  have h6 := h.jump_large
  have hW := stageWidth_bounds L
  have hK := stageCeiling_bounds L
  obtain ⟨hk1, -⟩ := h.marker_value
  have hlow := h.marker_lower_value hmono
  have hfb := h.free_block (stageCeiling L) (by omega)
  have hmin : 2 * stageWidth L ≤
      min (2 * (stageCeiling L - L)) (2 * stageWidth L) :=
    le_min (by omega) le_rfl
  omega

/-- Fiedler–Stull (2309.11701), Lemma 28: if the profile satisfies
`F p ≥ 1.42 p` at the previous ceiling `p`, then `F u ≥ 1.41 u` for every `u`
between `p` and the stage ceiling `stageCeiling L`. -/
theorem interval_bound (h : ProfileContractStage F L m p e e' κ lam)
    (hmono : Monotone F) (hprev : 142 * p ≤ 100 * F p) {u : ℕ} (hu1 : p ≤ u)
    (hu2 : u ≤ stageCeiling L) : 141 * u ≤ 100 * F u := by
  have h1 := h.marker_upper
  have h2 := h.marker_lower
  have h3 := h.scale_large
  have h4 := h.previous_small
  have h5 := h.slack_small
  rcases le_or_gt u m with hum | hmu
  · have hfill := h.filler u hu1 hum
    omega
  have hfill := h.filler m (by omega) le_rfl
  rcases lt_or_ge u L with huL | hLu
  · have hFu : F m ≤ F u := hmono hmu.le
    omega
  have h6 := h.jump_large
  have hW := stageWidth_bounds L
  have hK := stageCeiling_bounds L
  obtain ⟨hk1, -⟩ := h.marker_value
  have hFm : F m ≤ F (L - 1) := hmono (by omega)
  have hfb := h.free_block u hLu
  rcases le_or_gt (2 * (u - L)) (2 * stageWidth L) with hc | hc
  · rw [min_eq_left hc] at hfb
    omega
  · rw [min_eq_right hc.le] at hfb
    omega

/-- Fiedler–Stull (2309.11701), Lemma 28: the previous ceiling lies strictly
below the stage ceiling. -/
theorem previous_lt_ceiling (h : ProfileContractStage F L m p e e' κ lam) :
    p < stageCeiling L := by
  have h1 := h.marker_upper
  have h3 := h.scale_large
  have h4 := h.previous_small
  have hK := stageCeiling_bounds L
  omega

end ProfileContractStage

/-- Fiedler–Stull (2309.11701), Lemma 28, strict saturation: if every stage
`n ≥ N₀` satisfies the profile contract with the ceiling of stage `n - 1` as
its previous ceiling, then every late stage is a saturated profile stage with
`M = L n - 1` and ceiling `stageCeiling (L n)`. -/
theorem profileContract_saturated (F : ℕ → ℕ) (hmono : Monotone F)
    (L m e e' κ lam : ℕ → ℕ) (N₀ : ℕ)
    (hst : ∀ n, N₀ ≤ n → ProfileContractStage F (L n) (m n)
      (stageCeiling (L (n - 1))) (e n) (e' n) (κ n) (lam n)) :
    ∃ N, ∀ n ≥ N, SaturatedProfileStage F (L n - 1) (stageCeiling (L n)) :=
  ⟨N₀, fun n hn => (hst n hn).saturated hmono⟩

/-- Fiedler–Stull (2309.11701), Lemma 28, lower dimension bound: if every
stage `n ≥ N₀` satisfies the profile contract with the ceiling of stage
`n - 1` as its previous ceiling, then the profile satisfies
`141 u ≤ 100 F u` for all large `u`. -/
theorem profileContract_lower_bound (F : ℕ → ℕ) (hmono : Monotone F)
    (L m e e' κ lam : ℕ → ℕ) (N₀ : ℕ)
    (hst : ∀ n, N₀ ≤ n → ProfileContractStage F (L n) (m n)
      (stageCeiling (L (n - 1))) (e n) (e' n) (κ n) (lam n)) :
    ∃ N, ∀ u ≥ N, 141 * u ≤ 100 * F u := by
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
  exact ⟨stageCeiling (L (N₀ + 1)), fun u hu => hcover u u hu (hgrow u)⟩

end Kolmogorov.PointToSet
