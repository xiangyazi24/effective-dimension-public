/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeMoves

/-!
# Good moves are good stages

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

A good move of stage `n` over an admissible parent is realised by a stage centre that satisfies
all the grid-good properties `StageGood` with the constants `16` and `12`. The fine centre of the
move is the parent centre of the next stage, so every node of the tree carries an admissible
parent datum, and the balls of the tree are nested.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal

noncomputable section

namespace MarkerTree

theorem dyadic_shift (a : ℤ) (i p m : ℕ) (hpm : p ≤ m) :
    (a : ℚ) / 2 ^ p + (i : ℚ) * (2 : ℚ)⁻¹ ^ m =
      ((a * 2 ^ (m - p) + i : ℤ) : ℚ) / 2 ^ m := by
  have h2 : (2 : ℚ) ^ m = 2 ^ p * 2 ^ (m - p) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [inv_pow, h2]
  field_simp

theorem grid_offset_lt (i J s : ℕ) (hi : i < 2 ^ J) :
    0 ≤ (i : ℚ) * (2 : ℚ)⁻¹ ^ (J + s) ∧ (i : ℚ) * (2 : ℚ)⁻¹ ^ (J + s) < (2 : ℚ)⁻¹ ^ s := by
  have h : (i : ℚ) < 2 ^ J := by exact_mod_cast hi
  have hs : (0 : ℚ) < (2 : ℚ)⁻¹ ^ s := by positivity
  refine ⟨by positivity, ?_⟩
  rw [pow_add]
  calc (i : ℚ) * ((2 : ℚ)⁻¹ ^ J * (2 : ℚ)⁻¹ ^ s)
      = ((i : ℚ) * (2 : ℚ)⁻¹ ^ J) * (2 : ℚ)⁻¹ ^ s := by ring
    _ < 1 * (2 : ℚ)⁻¹ ^ s := by
        apply mul_lt_mul_of_pos_right _ hs
        calc (i : ℚ) * (2 : ℚ)⁻¹ ^ J < 2 ^ J * (2 : ℚ)⁻¹ ^ J :=
              mul_lt_mul_of_pos_right h (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
    _ = (2 : ℚ)⁻¹ ^ s := one_mul _

/-- A good grid pair satisfies the complexity bound at any grid level `H` equal to `U + c0 + J`. -/
theorem gridGood_bound {A : Set ℕ} {z : BitString} {c0 C U J : ℕ} {Q0 Q1 : ℝ} {i j H : ℕ}
    (h : GridGood A z c0 C U J Q0 Q1 (i, j)) (hH : U + c0 + J = H) :
    ∀ u : ℕ, U ≤ u → ∀ q : ℕ,
      dist ((euclideanPresentation 2).ι q) (gridPoint Q0 Q1 H i j) <
          dyadicRadius u + dyadicRadius H →
        min (2 * (u - U)) (2 * J) ≤ oraclePrefixComplexityNat A (natBits q) z + C := by
  subst hH
  exact h.2.2

/-- A good move over an admissible parent is realised by a good stage centre. -/
theorem goodMove_stageGood (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n) {Rpar : Fin 2 → ℚ} {p : ℕ}
    (hpar : ParentOK n Rpar p) {t : RawStage} (ht : t ∈ goodMoves A n (Rpar, p)) :
    ∃ c : StageCentre n, c.P = coarseCentre n Rpar t.1 t.2.1 ∧ c.L = levelOf n t.2.2.1 ∧
      c.i = t.2.2.2.1 ∧ c.j = t.2.2.2.2 ∧ StageGood A n Rpar p c 16 12 := by
  classical
  unfold goodMoves at ht
  rw [Finset.mem_image] at ht
  obtain ⟨⟨⟨i₁, j₁⟩, b, ⟨i, j⟩⟩, hx, rfl⟩ := ht
  rw [Finset.mem_sigma] at hx
  obtain ⟨ha, hx⟩ := hx
  rw [Finset.mem_sigma] at hx
  obtain ⟨hb, hc⟩ := hx
  dsimp only at ha hb hc ⊢
  have hMge : 2048 ≤ stageLog n := by
    unfold stageLog
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmM : stageScale n = 2 ^ stageLog n := stageScale_eq n
  have hm2048 : 2048 ≤ stageScale n := by
    rw [hmM]
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ stageLog n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpm : 10000 * p ≤ stageScale n := hpar.small
  have hT : 2 ^ stageLog n = 128 * 2 ^ (stageLog n - 7) := by
    have : 2 ^ stageLog n = 2 ^ ((stageLog n - 7) + 7) := by congr 1; omega
    rw [this, pow_add]; ring
  have hT16 : 16 ≤ 2 ^ (stageLog n - 7) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (stageLog n - 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmT : stageScale n = 128 * 2 ^ (stageLog n - 7) := by rw [hmM]; exact hT
  unfold coarseGood at ha
  have hg₁ := mem_gridGoodSet.mp ha
  obtain ⟨hi₁, hj₁, -⟩ := mem_gridGoodSet.mp ha
  unfold markerGood at hb
  rw [mem_goodMarkerOffsets] at hb
  obtain ⟨hbl, hbw⟩ := hb
  choose a ha using hpar.dyadic
  set P : Fin 2 → ℚ := coarseCentre n Rpar i₁ j₁ with hPdef
  have hP0 : P 0 = Rpar 0 + (i₁ : ℚ) * (2 : ℚ)⁻¹ ^ stageScale n := by
    rw [hPdef]; simp [coarseCentre]
  have hP1 : P 1 = Rpar 1 + (j₁ : ℚ) * (2 : ℚ)⁻¹ ^ stageScale n := by
    rw [hPdef]; simp [coarseCentre]
  obtain ⟨aP, haP⟩ : ∃ aP : Fin 2 → ℤ, ∀ t, P t = (aP t : ℚ) / 2 ^ stageScale n := by
    refine ⟨![a 0 * 2 ^ (stageScale n - p) + i₁, a 1 * 2 ^ (stageScale n - p) + j₁],
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · show P 0 = ((a 0 * 2 ^ (stageScale n - p) + i₁ : ℤ) : ℚ) / 2 ^ stageScale n
      rw [hP0, ha 0]
      exact dyadic_shift (a 0) i₁ p (stageScale n) (by omega)
    · show P 1 = ((a 1 * 2 ^ (stageScale n - p) + j₁ : ℤ) : ℚ) / 2 ^ stageScale n
      rw [hP1, ha 1]
      exact dyadic_shift (a 1) j₁ p (stageScale n) (by omega)
  have hclose : ∀ t, 0 ≤ P t - Rpar t ∧ P t - Rpar t < (2 : ℚ)⁻¹ ^ (p + 5) := by
    have h1 := grid_offset_lt i₁ (stageScale n - p - 5) (p + 5) hi₁
    have h2 := grid_offset_lt j₁ (stageScale n - p - 5) (p + 5) hj₁
    rw [show stageScale n - p - 5 + (p + 5) = stageScale n by omega] at h1 h2
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hP0]; constructor <;> linarith [h1.1, h1.2]
    · rw [hP1]; constructor <;> linarith [h2.1, h2.2]
  have hPι : (euclideanPresentation 2).ι (ratVecCode P) =
      gridPoint (Rpar 0 : ℝ) (Rpar 1 : ℝ) (stageScale n) i₁ j₁ := by
    apply gridPoint_eq_ι
    · rw [hP0]; push_cast; simp [dyadicRadius]
    · rw [hP1]; push_cast; simp [dyadicRadius]
  have hcoarse : ∀ u, p ≤ u → ∀ q : ℕ,
      dist ((euclideanPresentation 2).ι q) ((euclideanPresentation 2).ι (ratVecCode P)) <
          dyadicRadius u + dyadicRadius (stageScale n) →
        min (2 * (u - p)) (2 * (stageScale n - p - 5)) ≤
          oraclePrefixComplexityNat A (natBits q) (stageContext A (ratVecCode Rpar)) + 16 := by
    intro u hu q hq
    rw [hPι] at hq
    exact gridGood_bound hg₁ (H := stageScale n) (by omega) u hu q hq
  -- the marker level
  have hLlow : stageScale n + 4 ≤ levelOf n b := by unfold levelOf; omega
  have hLhigh : levelOf n b + 2 ≤ 2 * stageScale n := by unfold levelOf; omega
  -- the fine block
  unfold fineGood at hc
  have hg₃ := mem_gridGoodSet.mp hc
  obtain ⟨hi, hj, -⟩ := mem_gridGoodSet.mp hc
  have hPc : ∀ t, P t = (aP t : ℚ) / 2 ^ stageScale n := haP
  have hRι : (euclideanPresentation 2).ι (ratVecCode (fineCentre P (levelOf n b) i j)) =
      gridPoint ((P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ levelOf n b : ℚ) : ℝ) (P 1 : ℝ)
        (stageGridLevel (levelOf n b)) i j := by
    apply gridPoint_eq_ι
    · simp [fineCentre, dyadicRadius]
    · simp [fineCentre, dyadicRadius]
  refine ⟨⟨P, aP, levelOf n b, i, j, hPc, hLlow, hLhigh, hi, hj⟩, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨hclose, ?_, ?_, ?_, hcoarse, ?_⟩
  · show stageLog n ≤ oraclePrefixComplexityNat A (natBits (levelOf n b))
      (stageContext A (ratVecCode P)) + 8
    exact hbw
  · show 129 * stageScale n ≤ 128 * levelOf n b
    unfold levelOf; omega
  · show 64 * levelOf n b < 65 * stageScale n
    unfold levelOf; omega
  · intro u hu q hq
    show min (2 * (u - levelOf n b)) (2 * stageWidth (levelOf n b)) ≤
      oraclePrefixComplexityNat A (natBits q)
        (stageContext A (Nat.pair (ratVecCode P) (levelOf n b))) + 12
    have hq' : dist ((euclideanPresentation 2).ι q)
        (gridPoint ((P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ levelOf n b : ℚ) : ℝ) (P 1 : ℝ)
          (stageGridLevel (levelOf n b)) i j) <
        dyadicRadius u + dyadicRadius (stageGridLevel (levelOf n b)) := by
      rw [← hRι]; exact hq
    exact gridGood_bound hg₃ (H := stageGridLevel (levelOf n b)) rfl u hu q hq'

end MarkerTree

end

end Kolmogorov.PointToSet
