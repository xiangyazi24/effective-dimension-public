/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullPlaneGeometry
import EffectiveDimension.Products.ComplementaryKraftCounting

/-!
# Existence of a marker stage

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. Given a parent centre `Rold`
on the grid of side `2^(-p)` and a stage number `n` with `10000 p ≤ m_n`, the Kraft
exclusion on the grid of side `2^(-m_n)` around `Rold` picks the coarse centre `P`;
a counting argument picks a marker level `L` in the window
`[m + m/128, m + m/64)` whose complexity given `P` is at least `log₂ m - 8`;
and the Kraft exclusion on the grid of side `2^(-h)` around `P + 2^(-L) (11/8, 0)` picks
the free block. The result is a stage centre together with the three grid-good
properties used for the lower bounds.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

/-- The binary logarithm of the scale of stage `n`. -/
def stageLog (n : ℕ) : ℕ := 2 ^ (n + 10)

/-- The scale of stage `n` is two to the power `stageLog n`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem stageScale_eq (n : ℕ) : stageScale n = 2 ^ stageLog n := by
  simp only [stageScale, stageLog]

private theorem natBits_injective : Function.Injective natBits := by
  intro a b h
  have := congrArg decodeBits h
  exact (decodeBits_natBits a).symm.trans (this.trans (decodeBits_natBits b))

/-- A window of `2^a` consecutive integers contains one whose complexity given `z` is at
least `a - 1`. -/
theorem exists_incompressible_window (A : Set ℕ) (z : BitString) (lo a : ℕ) :
    ∃ L : ℕ, lo ≤ L ∧ L < lo + 2 ^ a ∧
      a ≤ oraclePrefixComplexityNat A (natBits L) z + 1 := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < 2 ^ a := by positivity
  have ha : 2 ≤ a := by
    by_contra h
    have h1 := hcon lo le_rfl (by omega)
    omega
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  let F : Finset BitString := (Finset.range (2 ^ (2 + b))).image (fun r => natBits (lo + r))
  have hF : ∀ u ∈ F, oraclePrefixComplexityNat A u z ≤ 2 + b - 2 := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    have hr' := Finset.mem_range.mp hr
    have := hcon (lo + r) (by omega) (by omega)
    omega
  have hcard := oracleConditionalSublevel_card_le A z F (2 + b - 2) hF
  have hinj : Function.Injective (fun r : ℕ => natBits (lo + r)) := by
    intro r s h
    have := natBits_injective h
    omega
  have hFcard : F.card = 2 ^ (2 + b) := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  rw [hFcard, Nat.add_sub_cancel_left] at hcard
  have h4 : 2 ^ (2 + b) = 4 * 2 ^ b := by ring
  have : 0 < 2 ^ b := by positivity
  omega

/-- The context string recording a natural number and its complexity. -/
def stageContext (A : Set ℕ) (w : ℕ) : BitString :=
  Kolmogorov.prefixCondComplexityContext [] (natBits w) (oracleNatComplexity A w)

/-- The hypotheses on the parent of a stage: a rational centre on the grid of side `2^(-p)`
with `p` much smaller than the scale of the stage. -/
structure ParentOK (n : ℕ) (Rold : Fin 2 → ℚ) (p : ℕ) : Prop where
  /-- The parent has coordinates in `2^(-p) ℤ`. -/
  dyadic : ∀ t, ∃ a : ℤ, Rold t = (a : ℚ) / 2 ^ p
  /-- The parent precision is at most `m_n / 10000`. -/
  small : 10000 * p ≤ stageScale n

/-- The grid-good properties of a stage centre, relative to its parent. -/
structure StageGood (A : Set ℕ) (n : ℕ) (Rold : Fin 2 → ℚ) (p : ℕ) (c : StageCentre n)
    (C₁ C₃ : ℕ) : Prop where
  /-- The coarse centre lies in the lower corner cell of the parent grid. -/
  close : ∀ t, 0 ≤ c.P t - Rold t ∧ c.P t - Rold t < (2 : ℚ)⁻¹ ^ (p + 5)
  /-- The marker level is incompressible given the coarse centre. -/
  window : stageLog n ≤
    oraclePrefixComplexityNat A (natBits c.L) (stageContext A (ratVecCode c.P)) + 8
  /-- The marker level exceeds the scale by the factor `129/128`. -/
  marker_lo : 129 * stageScale n ≤ 128 * c.L
  /-- The marker level is below `65/64` times the scale. -/
  marker_hi : 64 * c.L < 65 * stageScale n
  /-- Every centre near the coarse centre is complex given the parent. -/
  coarse : ∀ u, p ≤ u → ∀ q : ℕ,
    dist ((euclideanPresentation 2).ι q) ((euclideanPresentation 2).ι (ratVecCode c.P)) <
        dyadicRadius u + dyadicRadius (stageScale n) →
      min (2 * (u - p)) (2 * (stageScale n - p - 5)) ≤
        oraclePrefixComplexityNat A (natBits q) (stageContext A (ratVecCode Rold)) + C₁
  /-- Every centre near the fine centre is complex given the coarse centre and marker level. -/
  fine : ∀ u, c.L ≤ u → ∀ q : ℕ,
    dist ((euclideanPresentation 2).ι q) ((euclideanPresentation 2).ι (ratVecCode c.R)) <
        dyadicRadius u + dyadicRadius (stageGridLevel c.L) →
      min (2 * (u - c.L)) (2 * stageWidth c.L) ≤
        oraclePrefixComplexityNat A (natBits q)
          (stageContext A (Nat.pair (ratVecCode c.P) c.L)) + C₃

private theorem dyadic_shift (a : ℤ) (i p m : ℕ) (hpm : p ≤ m) :
    (a : ℚ) / 2 ^ p + (i : ℚ) * (2 : ℚ)⁻¹ ^ m =
      ((a * 2 ^ (m - p) + i : ℤ) : ℚ) / 2 ^ m := by
  have h2 : (2 : ℚ) ^ m = 2 ^ p * 2 ^ (m - p) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [inv_pow, h2]
  field_simp

private theorem grid_offset_lt (i J s : ℕ) (hi : i < 2 ^ J) :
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

/-- Fiedler–Stull (2309.11701), Lemma 28, strict saturation: every admissible parent has a
stage centre with the grid-good properties. The constants `C₁` and `C₃` depend only on the
oracle. -/
theorem exists_stage_good (A : Set ℕ) :
    ∃ C₁ C₃ : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (Rold : Fin 2 → ℚ) (p : ℕ), ParentOK n Rold p →
      ∃ c : StageCentre n, StageGood A n Rold p c C₁ C₃ := by
  obtain ⟨C₁, hC₁⟩ := exists_kraft_good_grid_point 5
  obtain ⟨C₃, hC₃⟩ := exists_kraft_good_grid_point 3
  refine ⟨C₁, C₃, fun n hn Rold p hpar => ?_⟩
  have hMge : 2048 ≤ stageLog n := by
    unfold stageLog
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨M, hMdef⟩ : ∃ M, M = stageLog n := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = stageScale n := ⟨_, rfl⟩
  have hmM : m = 2 ^ M := by rw [hmdef, hMdef]; exact stageScale_eq n
  rw [← hMdef] at hMge
  have hm2048 : 2048 ≤ m := by
    rw [hmM]
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpm : 10000 * p ≤ m := by rw [hmdef]; exact hpar.small
  have hp5 : p + 5 ≤ m := by omega
  choose a ha using hpar.dyadic
  -- the coarse centre
  obtain ⟨i₁, j₁, hi₁, hj₁, hg₁⟩ :=
    hC₁ A (stageContext A (ratVecCode Rold)) p (m - p - 5) (Rold 0) (Rold 1)
  have hH : p + 5 + (m - p - 5) = m := by omega
  rw [hH] at hg₁
  obtain ⟨P, hP0, hP1⟩ : ∃ P : Fin 2 → ℚ, P 0 = Rold 0 + (i₁ : ℚ) * (2 : ℚ)⁻¹ ^ m ∧
      P 1 = Rold 1 + (j₁ : ℚ) * (2 : ℚ)⁻¹ ^ m :=
    ⟨![Rold 0 + (i₁ : ℚ) * (2 : ℚ)⁻¹ ^ m, Rold 1 + (j₁ : ℚ) * (2 : ℚ)⁻¹ ^ m], rfl, rfl⟩
  obtain ⟨aP, haP⟩ : ∃ aP : Fin 2 → ℤ, ∀ t, P t = (aP t : ℚ) / 2 ^ m := by
    refine ⟨![a 0 * 2 ^ (m - p) + i₁, a 1 * 2 ^ (m - p) + j₁], Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · show P 0 = ((a 0 * 2 ^ (m - p) + i₁ : ℤ) : ℚ) / 2 ^ m
      rw [hP0, ha 0]
      exact dyadic_shift (a 0) i₁ p m (by omega)
    · show P 1 = ((a 1 * 2 ^ (m - p) + j₁ : ℤ) : ℚ) / 2 ^ m
      rw [hP1, ha 1]
      exact dyadic_shift (a 1) j₁ p m (by omega)
  have hclose : ∀ t, 0 ≤ P t - Rold t ∧ P t - Rold t < (2 : ℚ)⁻¹ ^ (p + 5) := by
    have h1 := grid_offset_lt i₁ (m - p - 5) (p + 5) hi₁
    have h2 := grid_offset_lt j₁ (m - p - 5) (p + 5) hj₁
    rw [show m - p - 5 + (p + 5) = m by omega] at h1 h2
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hP0]; constructor <;> linarith [h1.1, h1.2]
    · rw [hP1]; constructor <;> linarith [h2.1, h2.2]
  have hPι : (euclideanPresentation 2).ι (ratVecCode P) =
      gridPoint (Rold 0 : ℝ) (Rold 1 : ℝ) m i₁ j₁ := by
    apply gridPoint_eq_ι
    · rw [hP0]; push_cast; simp [dyadicRadius]
    · rw [hP1]; push_cast; simp [dyadicRadius]
  have hcoarse : ∀ u, p ≤ u → ∀ q : ℕ,
      dist ((euclideanPresentation 2).ι q) ((euclideanPresentation 2).ι (ratVecCode P)) <
          dyadicRadius u + dyadicRadius m →
        min (2 * (u - p)) (2 * (m - p - 5)) ≤
          oraclePrefixComplexityNat A (natBits q) (stageContext A (ratVecCode Rold)) + C₁ := by
    intro u hu q hq
    rw [hPι] at hq
    exact hg₁ u hu q hq
  -- the marker level
  obtain ⟨L, hL1, hL2, hL3⟩ := exists_incompressible_window A (stageContext A (ratVecCode P))
    (2 ^ M + 2 ^ (M - 7)) (M - 7)
  have hT : 2 ^ M = 128 * 2 ^ (M - 7) := by
    have : 2 ^ M = 2 ^ ((M - 7) + 7) := by congr 1; omega
    rw [this, pow_add]; ring
  have hT16 : 16 ≤ 2 ^ (M - 7) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (M - 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmT : m = 128 * 2 ^ (M - 7) := by rw [hmM]; exact hT
  have hLlow : m + 4 ≤ L := by omega
  have hLhigh : L + 2 ≤ 2 * m := by omega
  -- the fine centre
  obtain ⟨i, j, hi, hj, hg₃⟩ := hC₃ A (stageContext A (Nat.pair (ratVecCode P) L)) L
    (stageWidth L) ((P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ L : ℚ) : ℝ) (P 1 : ℝ)
  have hgl : L + 3 + stageWidth L = stageGridLevel L := rfl
  rw [hgl] at hg₃
  have hRι : (euclideanPresentation 2).ι (ratVecCode (fineCentre P L i j)) =
      gridPoint ((P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ L : ℚ) : ℝ) (P 1 : ℝ) (stageGridLevel L) i j := by
    apply gridPoint_eq_ι
    · simp [fineCentre, dyadicRadius]
    · simp [fineCentre, dyadicRadius]
  have hPc : ∀ t, P t = (aP t : ℚ) / 2 ^ stageScale n := by
    intro t; rw [← hmdef]; exact haP t
  have hLlowc : stageScale n + 4 ≤ L := by rw [← hmdef]; exact hLlow
  have hLhighc : L + 2 ≤ 2 * stageScale n := by rw [← hmdef]; exact hLhigh
  obtain ⟨c, hcP, hcL, hci, hcj⟩ : ∃ c : StageCentre n, c.P = P ∧ c.L = L ∧ c.i = i ∧ c.j = j :=
    ⟨⟨P, aP, L, i, j, hPc, hLlowc, hLhighc, hi, hj⟩, rfl, rfl, rfl, rfl⟩
  have hcR : c.R = fineCentre P L i j := by
    unfold StageCentre.R; rw [hcP, hcL, hci, hcj]
  refine ⟨c, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcP]; exact hclose
  · rw [hcP, hcL, ← hMdef]; omega
  · rw [hcL, ← hmdef]; omega
  · rw [hcL, ← hmdef]; omega
  · rw [hcP, ← hmdef]; exact hcoarse
  · intro u hu q hq
    rw [hcL] at hu
    rw [hcR, hRι, hcL] at hq
    rw [hcL, hcP]
    exact hg₃ u hu q hq

end

end Kolmogorov.PointToSet
