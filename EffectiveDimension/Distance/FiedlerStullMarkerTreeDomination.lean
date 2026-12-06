/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeCandidates

/-!
# Domination of the good weights by the candidate weights

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

The weight of a good move is at most `8` times the candidate weight of the move, because the good
coarse offsets, marker offsets and fine offsets have at least half the size of the candidate sets
(`46/64`, `3/4`, `46/64`). Hence the weight of a good node of depth `d` is at most `8^d` times its
candidate weight, and every good node is a candidate node.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal

noncomputable section

namespace MarkerTree

/-- The ceiling recorded by the integer data is the ceiling of the parent datum. -/
theorem candCeil_eq (l : List RawStage) : candCeil l = (chainState l).2 := by
  cases l with
  | nil => rfl
  | cons t l => rfl

/-- A good move is made of a good coarse pair, a good marker offset and a good fine pair. -/
theorem mem_goodMoves {A : Set ℕ} {n : ℕ} {st : (Fin 2 → ℚ) × ℕ} {t : RawStage} :
    t ∈ goodMoves A n st ↔ (t.1, t.2.1) ∈ coarseGood A n st ∧
      t.2.2.1 ∈ markerGood A n (coarseCentre n st.1 t.1 t.2.1) ∧
      (t.2.2.2.1, t.2.2.2.2) ∈
        fineGood A (coarseCentre n st.1 t.1 t.2.1) (levelOf n t.2.2.1) := by
  classical
  unfold goodMoves
  simp only [Finset.mem_image, Finset.mem_sigma]
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, b, c1, c2⟩, ⟨ha, hb, hc⟩, rfl⟩
    exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨(t.1, t.2.1), t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩, ⟨ha, hb, hc⟩, rfl⟩

/-- A good move is in range. -/
theorem rangeCond_of_mem_goodMoves {A : Set ℕ} {n : ℕ} {st : (Fin 2 → ℚ) × ℕ} {t : RawStage}
    (ht : t ∈ goodMoves A n st) : RangeCond n st.2 t := by
  obtain ⟨ha, hb, hc⟩ := mem_goodMoves.mp ht
  unfold coarseGood at ha
  unfold markerGood at hb
  unfold fineGood at hc
  obtain ⟨h1, h2, -⟩ := mem_gridGoodSet.mp ha
  obtain ⟨h4, h5, -⟩ := mem_gridGoodSet.mp hc
  exact ⟨h1, h2, (mem_goodMarkerOffsets.mp hb).1, h4, h5⟩

theorem inv_card_le (c k : ℕ) (h : 2 ^ k ≤ 2 * c) :
    (c : ℝ≥0∞)⁻¹ ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ k := by
  have hpos : 0 < c := by
    have := Nat.one_le_two_pow (n := k)
    omega
  have h2 : ((2 ^ k : ℕ) : ℝ≥0∞) ≤ ((2 * c : ℕ) : ℝ≥0∞) := by exact_mod_cast h
  push_cast at h2
  have h3 : (2 * (c : ℝ≥0∞))⁻¹ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := ENNReal.inv_le_inv.mpr h2
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ENNReal.inv_pow] at h3
  calc (c : ℝ≥0∞)⁻¹ = 2 * (2⁻¹ * (c : ℝ≥0∞)⁻¹) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * (2⁻¹) ^ k := by gcongr

/-- The weight of a good move is at most `8` times its candidate weight. -/
theorem moveWeight_le (A : Set ℕ) {n : ℕ} {st : (Fin 2 → ℚ) × ℕ} {t : RawStage}
    (ht : t ∈ goodMoves A n st) :
    moveWeight A n st t ≤ 8 * ENNReal.ofReal ((1 / 2 : ℝ) ^ moveBits n st.2 t) := by
  obtain ⟨ha, hb, hc⟩ := mem_goodMoves.mp ht
  have hM : 9 ≤ stageLog n := by
    unfold stageLog
    calc 9 ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c1 : 2 ^ (2 * (stageScale n - st.2 - 5)) ≤ 2 * (coarseGood A n st).card := by
    have h := card_gridGoodSet_ge A (stageContext A (ratVecCode st.1)) 5 st.2
      (stageScale n - st.2 - 5) (st.1 0 : ℝ) (st.1 1 : ℝ)
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
    unfold coarseGood
    omega
  have c2 : 2 ^ (stageLog n - 7) ≤
      2 * (markerGood A n (coarseCentre n st.1 t.1 t.2.1)).card := by
    have h := card_goodMarkerOffsets_ge A
      (stageContext A (ratVecCode (coarseCentre n st.1 t.1 t.2.1))) (stageLog n)
      (stageScale n + 2 ^ (stageLog n - 7)) hM
    unfold markerGood
    omega
  have c3 : 2 ^ (2 * stageWidth (levelOf n t.2.2.1)) ≤
      2 * (fineGood A (coarseCentre n st.1 t.1 t.2.1) (levelOf n t.2.2.1)).card := by
    have h := card_gridGoodSet_ge A
      (stageContext A (Nat.pair (ratVecCode (coarseCentre n st.1 t.1 t.2.1)) (levelOf n t.2.2.1)))
      3 (levelOf n t.2.2.1) (stageWidth (levelOf n t.2.2.1))
      ((((coarseCentre n st.1 t.1 t.2.1) 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ levelOf n t.2.2.1 : ℚ)) : ℝ)
      ((coarseCentre n st.1 t.1 t.2.1) 1 : ℝ)
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
    unfold fineGood
    omega
  have h1 := inv_card_le _ _ c1
  have h2 := inv_card_le _ _ c2
  have h3 := inv_card_le _ _ c3
  unfold moveWeight moveBits
  have hr : ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * (stageScale n - st.2 - 5) + (stageLog n - 7) +
      2 * stageWidth (levelOf n t.2.2.1))) =
      (2⁻¹ : ℝ≥0∞) ^ (2 * (stageScale n - st.2 - 5)) * (2⁻¹) ^ (stageLog n - 7) *
        (2⁻¹) ^ (2 * stageWidth (levelOf n t.2.2.1)) := by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, pow_add, pow_add]
  rw [hr]
  calc _ ≤ (2 * (2⁻¹ : ℝ≥0∞) ^ (2 * (stageScale n - st.2 - 5))) * (2 * (2⁻¹) ^ (stageLog n - 7)) *
        (2 * (2⁻¹) ^ (2 * stageWidth (levelOf n t.2.2.1))) := by gcongr
    _ = 8 * _ := by ring

/-- The weight of a good node of depth `d` is at most `8^d` times its candidate weight, and a good
node is a candidate node. -/
theorem listWeight_le (A : Set ℕ) :
    ∀ d, ∀ l ∈ treeNodes A d, candOk l = true ∧
      listWeight A l ≤ 8 ^ d * ENNReal.ofReal (candWeight l) := by
  intro d
  induction d with
  | zero =>
    intro l hl
    have : l = [] := by simpa [treeNodes] using hl
    subst this
    simp [candOk, candState, listWeight, candWeight, candBits]
  | succ d ih =>
    intro u hu
    obtain ⟨t, l, rfl, hl, ht⟩ := mem_treeNodes_succ.mp hu
    obtain ⟨hok, hw⟩ := ih l hl
    have hlen := length_of_mem_treeNodes hl
    have hr := rangeCond_of_mem_goodMoves ht
    have hp : (chainState l).2 = candCeil l := (candCeil_eq l).symm
    rw [hp] at hr
    refine ⟨?_, ?_⟩
    · simp only [candOk, candState, candStep, hlen, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hok, hr⟩
    · have hmw := moveWeight_le A ht
      rw [hp] at hmw
      rw [listWeight_cons, candWeight_cons, hlen, ENNReal.ofReal_mul (by unfold candWeight; positivity),
        pow_succ]
      calc listWeight A l * moveWeight A (d + 1) (chainState l) t
          ≤ (8 ^ d * ENNReal.ofReal (candWeight l)) *
              (8 * ENNReal.ofReal ((1 / 2 : ℝ) ^ moveBits (d + 1) (candCeil l) t)) :=
            mul_le_mul' hw hmw
        _ = _ := by ring

end MarkerTree

end

end Kolmogorov.PointToSet
