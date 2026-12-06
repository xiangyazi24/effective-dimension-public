/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageInformation

/-!
# Chaining marker stages

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. The fine centre of a good stage is
a valid parent of the next stage: it lies on the grid of side `2^(-k)`, the ceiling `k` is
far below the next scale, and every centre within `5/4 · 2^(-k)` of it decodes to it at the
stage that produced it. For a point `y` in the ball around the fine centre, every centre
within `2^(-u)` of `y` with `p ≤ u ≤ m` costs `K(Rold) + 2 (u - p)` up to the logarithmic
error, by the staged chain rule with the previous stage's decoder.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

noncomputable section

/-- The scale of the next stage is the square of the scale of this stage. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem stageScale_succ (n : ℕ) : stageScale (n + 1) = stageScale n * stageScale n := by
  simp only [stageScale]
  rw [← pow_add, show n + 1 + 10 = (n + 10) + 1 by omega, pow_succ]
  congr 1
  ring

/-- The filler lower bound: between the parent precision and the scale the cost of a centre
near `y` grows with slope two above the cost of the parent. -/
theorem stage_info_filler (A : Set ℕ) (C₁ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (Rold : Fin 2 → ℚ) (p : ℕ) (c : StageCentre n) (C₃ : ℕ),
      StageGood A n Rold p c C₁ C₃ → 1 ≤ n → p ≤ stageScale n →
      (∀ q : ℕ, (∀ t, |stageVec q t - Rold t| < 5 / 4 * (2 : ℚ)⁻¹ ^ p) →
        ∃ a : ℕ, a < 4 ∧ decodeFine (4 * (n - 1) + a) q = Rold) →
      ∀ y : PlanePoint,
      dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
        dyadicRadius (stageCeiling c.L + 2) →
      ∀ u : ℕ, p ≤ u → ∀ q : ℕ, dist ((euclideanPresentation 2).ι q) y < dyadicRadius u →
        (oracleNatComplexity A (ratVecCode Rold) : ℝ) +
            ((min (2 * (u - p)) (2 * (stageScale n - p - 5)) : ℕ) : ℝ) ≤
          oracleNatComplexity A q + 2 * Real.logb 2 (((n - 1 : ℕ) : ℝ) + 1) + C := by
  have hΦ : Computable (fun a : ℕ × ℕ => ratVecCode (decodeFine a.1 a.2)) :=
    computable_ratVecCode.comp computable_decodeFine
  obtain ⟨cc, hcc⟩ := exists_decoded_chain A hΦ
  refine ⟨cc + C₁ + 4, fun n Rold p c C₃ hg hn hpm hdec y hy u hu q hq => ?_⟩
  obtain ⟨hL, hk⟩ := hg.sizes hn
  have hyold := hg.nested hn hpm hy
  have hdr := dyadicRadius_anti hu
  have hdr2 : dyadicRadius (p + 2) = dyadicRadius p / 4 := by
    unfold dyadicRadius; rw [pow_add]; norm_num; ring
  have hp0 : 0 < dyadicRadius p := by unfold dyadicRadius; positivity
  have htri1 := dist_triangle ((euclideanPresentation 2).ι q) y
    ((euclideanPresentation 2).ι (ratVecCode Rold))
  obtain ⟨a, ha, hdq⟩ : ∃ a : ℕ, a < 4 ∧ decodeFine (4 * (n - 1) + a) q = Rold := by
    apply hdec
    intro t
    exact abs_stageVec_lt_of_dist q Rold t p (5 / 4) (by push_cast; linarith)
  have h1 := hcc (4 * (n - 1) + a) q
  have hlog := logb_advice_le (n - 1) a ha
  simp only [hdq] at h1
  have hyP := c.dist_coarse_le hk hy
  have hLm : 4 * dyadicRadius c.L ≤ dyadicRadius (stageScale n) := by
    have h2 := dyadicRadius_anti (show stageScale n + 16 ≤ c.L from hL)
    have h3 : dyadicRadius (stageScale n + 16) = dyadicRadius (stageScale n) / 65536 := by
      rw [show stageScale n + 16 = stageScale n + 16 from rfl]
      unfold dyadicRadius; rw [pow_add]; norm_num; ring
    have h4 : 0 < dyadicRadius (stageScale n) := by unfold dyadicRadius; positivity
    linarith
  have hdist : dist ((euclideanPresentation 2).ι q)
      ((euclideanPresentation 2).ι (ratVecCode c.P)) <
        dyadicRadius u + dyadicRadius (stageScale n) := by
    have htri := dist_triangle ((euclideanPresentation 2).ι q) y
      ((euclideanPresentation 2).ι (ratVecCode c.P))
    linarith
  have hcoarse := hg.coarse u hu q hdist
  have h1' : (oracleNatComplexity A (ratVecCode Rold) : ℝ) +
      (oraclePrefixComplexityNat A (natBits q) (stageContext A (ratVecCode Rold)) : ℝ) ≤
      oracleNatComplexity A q + 2 * Real.logb 2 (((4 * (n - 1) + a : ℕ) : ℝ) + 1) + cc := h1
  have hreal : ((min (2 * (u - p)) (2 * (stageScale n - p - 5)) : ℕ) : ℝ) ≤
      (oraclePrefixComplexityNat A (natBits q) (stageContext A (ratVecCode Rold)) : ℝ) +
        C₁ := by exact_mod_cast hcoarse
  linarith

/-- The fine centre of a good stage is an admissible parent of the next stage. -/
theorem StageGood.parentOK_next {A : Set ℕ} {n : ℕ} {Rold : Fin 2 → ℚ} {p : ℕ}
    {c : StageCentre n} {C₁ C₃ : ℕ} (hg : StageGood A n Rold p c C₁ C₃) (hn : 1 ≤ n) :
    ParentOK (n + 1) c.R (stageCeiling c.L) := by
  obtain ⟨hL, hk⟩ := hg.sizes hn
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := c.R_dyadic t
    refine ⟨b * 2 ^ (stageCeiling c.L - stageGridLevel c.L), ?_⟩
    rw [hb]
    have h2 : (2 : ℚ) ^ stageCeiling c.L =
        2 ^ stageGridLevel c.L * 2 ^ (stageCeiling c.L - stageGridLevel c.L) := by
      rw [← pow_add]; congr 1; omega
    rw [h2]
    push_cast
    field_simp
  · rw [stageScale_succ]
    have hm : 100000 ≤ stageScale n := by
      rw [stageScale_eq]
      have h1 : 2048 ≤ stageLog n := by
        unfold stageLog
        calc 2048 = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 100000 ≤ 2 ^ 17 := by norm_num
        _ ≤ 2 ^ stageLog n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmm : 100000 * stageScale n ≤ stageScale n * stageScale n :=
      Nat.mul_le_mul_right _ hm
    have h1 := hg.marker_hi
    unfold stageCeiling
    omega

/-- Every centre within `5/4 · 2^(-k)` of the fine centre decodes to it at the stage that
produced it. -/
theorem StageGood.decode_next {A : Set ℕ} {n : ℕ} {Rold : Fin 2 → ℚ} {p : ℕ}
    {c : StageCentre n} {C₁ C₃ : ℕ} (hg : StageGood A n Rold p c C₁ C₃) (hn : 1 ≤ n) :
    ∀ q : ℕ, (∀ t, |stageVec q t - c.R t| < 5 / 4 * (2 : ℚ)⁻¹ ^ stageCeiling c.L) →
      ∃ a : ℕ, a < 4 ∧ decodeFine (4 * n + a) q = c.R := by
  obtain ⟨hL, hk⟩ := hg.sizes hn
  intro q hq
  apply decode_stage_fine c q
  intro t
  have h := hq t
  have h1 : (2 : ℚ)⁻¹ ^ stageCeiling c.L ≤ (2 : ℚ)⁻¹ ^ (stageGridLevel c.L + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (2 : ℚ)⁻¹ ^ (stageGridLevel c.L + 2) =
      (2 : ℚ)⁻¹ ^ (stageGridLevel c.L + 1) / 2 := by ring
  have h3 : 0 < (2 : ℚ)⁻¹ ^ (stageGridLevel c.L + 1) := by positivity
  linarith

end

end Kolmogorov.PointToSet
