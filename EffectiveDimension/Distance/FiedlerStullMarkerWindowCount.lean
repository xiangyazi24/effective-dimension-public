/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageExistence

/-!
# Counting the incompressible marker levels

Fiedler–Stull (2309.11701), Lemma 28, strict saturation, counting form of
`exists_incompressible_window`. In the window `lo ≤ L < lo + 2^(M-7)` at least three quarters of
the marker levels `L` satisfy `M ≤ K(L | z) + 8`: the others have complexity at most `M - 9`, and
there are at most `2^(M-9)` strings of such complexity given `z`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

open Classical in
/-- The marker offsets `l < 2^(M-7)` whose level `lo + l` is incompressible given `z`. -/
def goodMarkerOffsets (A : Set ℕ) (z : BitString) (M lo : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (M - 7))).filter fun l =>
    M ≤ oraclePrefixComplexityNat A (natBits (lo + l)) z + 8

/-- Membership in the set of good marker offsets. -/
theorem mem_goodMarkerOffsets {A : Set ℕ} {z : BitString} {M lo l : ℕ} :
    l ∈ goodMarkerOffsets A z M lo ↔
      l < 2 ^ (M - 7) ∧ M ≤ oraclePrefixComplexityNat A (natBits (lo + l)) z + 8 := by
  classical
  unfold goodMarkerOffsets
  rw [Finset.mem_filter, Finset.mem_range]

/-- Fiedler–Stull (2309.11701), Lemma 28: at least three quarters of the marker offsets are
good. -/
theorem card_goodMarkerOffsets_ge (A : Set ℕ) (z : BitString) (M lo : ℕ) (hM : 9 ≤ M) :
    3 * 2 ^ (M - 7) ≤ 4 * (goodMarkerOffsets A z M lo).card := by
  classical
  let W := Finset.range (2 ^ (M - 7))
  let Bad : Finset ℕ := W.filter fun l =>
    ¬ M ≤ oraclePrefixComplexityNat A (natBits (lo + l)) z + 8
  have hsplit : (goodMarkerOffsets A z M lo).card + Bad.card = W.card := by
    unfold goodMarkerOffsets
    exact Finset.card_filter_add_card_filter_not (s := W) (fun l =>
      M ≤ oraclePrefixComplexityNat A (natBits (lo + l)) z + 8)
  have hW : W.card = 2 ^ (M - 7) := Finset.card_range _
  have hbad : Bad.card ≤ 2 ^ (M - 9) := by
    have hcard := oracleConditionalSublevel_card_le A z (Bad.image fun l => natBits (lo + l))
      (M - 9) (by
        intro u hu
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
        rw [Finset.mem_filter] at hl
        omega)
    rw [Finset.card_image_of_injective _ (by
      intro a b h
      have := natBits_injective h
      omega)] at hcard
    exact hcard
  have h7 : 2 ^ (M - 7) = 4 * 2 ^ (M - 9) := by
    rw [show M - 7 = (M - 9) + 2 by omega, pow_add]; ring
  omega

end

end Kolmogorov.PointToSet
