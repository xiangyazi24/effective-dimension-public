/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeDomination

/-!
# The integer data of a node records its fine centre

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

For a candidate node whose moves are all in range, the fine centre of the parent datum is the
rational vector with numerators `(A₀, A₁)` over `2^H`, where `(A₀, A₁, H, ...)` is the integer
data of the node, and the grid level `H` is at most the scale of the next stage.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

namespace MarkerTree

theorem coarseCentre_zero (n : ℕ) (R : Fin 2 → ℚ) (a b : ℕ) :
    coarseCentre n R a b 0 = R 0 + (a : ℚ) * (2 : ℚ)⁻¹ ^ stageScale n := by
  simp [coarseCentre]

theorem coarseCentre_one (n : ℕ) (R : Fin 2 → ℚ) (a b : ℕ) :
    coarseCentre n R a b 1 = R 1 + (b : ℚ) * (2 : ℚ)⁻¹ ^ stageScale n := by
  simp [coarseCentre]

theorem fineCentre_zero (P : Fin 2 → ℚ) (L i j : ℕ) :
    fineCentre P L i j 0 =
      P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ L + (i : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel L := by
  simp [fineCentre]

theorem fineCentre_one (P : Fin 2 → ℚ) (L i j : ℕ) :
    fineCentre P L i j 1 = P 1 + (j : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel L := by
  simp [fineCentre]

theorem dyadic_add (A H m i : ℕ) (hH : H ≤ m) :
    (A : ℚ) / 2 ^ H + (i : ℚ) * (2 : ℚ)⁻¹ ^ m = ((A * 2 ^ (m - H) + i : ℕ) : ℚ) / 2 ^ m := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hH
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [inv_pow, pow_add]
  field_simp

theorem dyadic_lift (a m h : ℕ) (hm : m ≤ h) :
    (a : ℚ) / 2 ^ m = ((a * 2 ^ (h - m) : ℕ) : ℚ) / 2 ^ h := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add]
  field_simp

theorem marker_term (L Jf h : ℕ) (hh : h = L + 3 + Jf) :
    (11 / 8 : ℚ) * (2 : ℚ)⁻¹ ^ L = ((11 * 2 ^ Jf : ℕ) : ℚ) / 2 ^ h := by
  subst hh
  push_cast
  rw [inv_pow, pow_add, pow_add]
  field_simp
  norm_num

theorem free_term (i h : ℕ) : (i : ℚ) * (2 : ℚ)⁻¹ ^ h = (i : ℚ) / 2 ^ h := by
  rw [inv_pow, div_eq_mul_inv, mul_comm]

theorem stageGridLevel_le_scale_succ (n b : ℕ) (hn : 1 ≤ n) (hb : b < 2 ^ (stageLog n - 7)) :
    stageGridLevel (levelOf n b) ≤ stageScale (n + 1) := by
  have hMge : 2048 ≤ stageLog n := by
    unfold stageLog
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmM : stageScale n = 2 ^ stageLog n := stageScale_eq n
  have hT : 2 ^ stageLog n = 128 * 2 ^ (stageLog n - 7) := by
    have : 2 ^ stageLog n = 2 ^ ((stageLog n - 7) + 7) := by congr 1; omega
    rw [this, pow_add]; ring
  have hT16 : 16 ≤ 2 ^ (stageLog n - 7) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (stageLog n - 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm4 : 4 * stageScale n ≤ stageScale n * stageScale n :=
    Nat.mul_le_mul_right _ (by omega)
  rw [stageScale_succ]
  unfold stageGridLevel stageWidth levelOf
  omega

/-- The integer data of an in-range node record the fine centre of its parent datum. -/
theorem candState_coords : ∀ l : List RawStage, candOk l = true →
    ((chainState l).1 0 = ((candState l).1 : ℚ) / 2 ^ (candState l).2.2.1 ∧
      (chainState l).1 1 = ((candState l).2.1 : ℚ) / 2 ^ (candState l).2.2.1) ∧
    (candState l).2.2.1 ≤ stageScale (l.length + 1) := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [chainState, candState]
    · simp [chainState, candState]
    · simp [candState]
  | cons t l ih =>
    intro hok
    simp only [candOk, candState, candStep, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hok', hr⟩ := hok
    have hl : candOk l = true := hok'
    obtain ⟨⟨h0, h1⟩, hH⟩ := ih hl
    have hb : t.2.2.1 < 2 ^ (stageLog (l.length + 1) - 7) := hr.2.2.1
    have hgrid := stageGridLevel_le_scale_succ (l.length + 1) t.2.2.1 (by omega) hb
    have hm : stageScale (l.length + 1) ≤ stageGridLevel (levelOf (l.length + 1) t.2.2.1) := by
      unfold stageGridLevel levelOf; omega
    have hhh : stageGridLevel (levelOf (l.length + 1) t.2.2.1) =
        levelOf (l.length + 1) t.2.2.1 + 3 + stageWidth (levelOf (l.length + 1) t.2.2.1) := rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (fineCentre (coarseCentre (l.length + 1) (chainState l).1 t.1 t.2.1)
        (levelOf (l.length + 1) t.2.2.1) t.2.2.2.1 t.2.2.2.2) 0 = _
      rw [fineCentre_zero, coarseCentre_zero, h0]
      simp only [candState, candStep]
      rw [dyadic_add _ _ _ _ hH, dyadic_lift _ _ _ hm, marker_term _ _ _ hhh, free_term,
        ← add_div, ← add_div]
      push_cast
      rfl
    · show (fineCentre (coarseCentre (l.length + 1) (chainState l).1 t.1 t.2.1)
        (levelOf (l.length + 1) t.2.2.1) t.2.2.2.1 t.2.2.2.2) 1 = _
      rw [fineCentre_one, coarseCentre_one, h1]
      simp only [candState, candStep]
      rw [dyadic_add _ _ _ _ hH, dyadic_lift _ _ _ hm, free_term, ← add_div]
      push_cast
      rfl
    · simp only [candState, candStep, List.length_cons]
      exact hgrid

end MarkerTree

end

end Kolmogorov.PointToSet
