/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageDecoder

/-!
# Geometry of a marker stage and its decoders

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. A stage centre consists of
a coarse centre `P` on the grid of side `2^(-m)`, a marker level `L` with
`m + 4 ≤ L ≤ 2 m`, and a free block `(i, j)` with `i, j < 2^J`. The fine centre is
`R = P + 2^(-L) (11/8, 0) + 2^(-h) (i, j)`. Any rational vector `q` within `1.05 · 2^(-L)`
of `R` has first coordinate of `q - P` in `(0.325, 2.55) · 2^(-L)`, so for one of four
corrections `a` the decoders with advice `4 n + a` return `P` and `L`; if `q` is within
`2^(-(h+1))` of `R`, the decoder returns `R`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

/-- The fine centre `P + 2^(-L) (11/8, 0) + 2^(-h) (i, j)` of a stage. -/
def fineCentre (P : Fin 2 → ℚ) (L i j : ℕ) : Fin 2 → ℚ :=
  ![P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ L + (i : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel L,
    P 1 + (j : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel L]

/-- The data of a stage: a coarse centre on the grid of side `2^(-m_n)`, a marker level
and a free block. -/
structure StageCentre (n : ℕ) where
  /-- The coarse centre. -/
  P : Fin 2 → ℚ
  /-- The integer coordinates of the coarse centre at the scale `m_n`. -/
  a : Fin 2 → ℤ
  /-- The marker level. -/
  L : ℕ
  /-- The first coordinate of the free block. -/
  i : ℕ
  /-- The second coordinate of the free block. -/
  j : ℕ
  hP : ∀ t, P t = (a t : ℚ) / 2 ^ stageScale n
  hLlow : stageScale n + 4 ≤ L
  hLhigh : L + 2 ≤ 2 * stageScale n
  hi : i < 2 ^ stageWidth L
  hj : j < 2 ^ stageWidth L

/-- The fine centre of a stage. -/
def StageCentre.R {n : ℕ} (c : StageCentre n) : Fin 2 → ℚ :=
  fineCentre c.P c.L c.i c.j

private theorem inv_two_pow_mul (k : ℕ) : (2 : ℚ)⁻¹ ^ k * 2 ^ k = 1 := by
  rw [← mul_pow]; norm_num

private theorem inv_two_pow_eq (k h : ℕ) (hk : k ≤ h) :
    (2 : ℚ)⁻¹ ^ k = 2 ^ (h - k) / 2 ^ h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

/-- Rounding returns the grid point when the input is within half a grid side of it. -/
theorem roundDyadic_eq (x : ℚ) (k : ℕ) (a : ℤ)
    (hx : |x - (a : ℚ) / 2 ^ k| < (2 : ℚ)⁻¹ ^ (k + 1)) :
    roundDyadic x k = (a : ℚ) / 2 ^ k := by
  have h2 : (0 : ℚ) < 2 ^ k := by positivity
  have hh : (2 : ℚ)⁻¹ ^ (k + 1) * 2 ^ k = 1 / 2 := by
    rw [inv_pow, pow_succ]; field_simp
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  have e1 : (x - (a : ℚ) / 2 ^ k) * 2 ^ k = x * 2 ^ k - a := by field_simp
  have hl' := mul_lt_mul_of_pos_right hl h2
  have hr' := mul_lt_mul_of_pos_right hr h2
  have hfl : ⌊(x + (2 : ℚ)⁻¹ ^ (k + 1)) * 2 ^ k⌋ = a := by
    rw [Int.floor_eq_iff]
    constructor
    · linarith
    · linarith
  unfold roundDyadic rationalDyadicFloor halfGridSide
  rw [hfl]

/-- The doubling search finds the marker level from a value in `[4, 8) · 2^(-L)`. -/
theorem doublingCount_marker (L B : ℕ) (hL : 2 ≤ L) (hB : L - 2 ≤ B) (x : ℚ)
    (hx1 : 4 * (2 : ℚ)⁻¹ ^ L ≤ x) (hx2 : x < 8 * (2 : ℚ)⁻¹ ^ L) :
    doublingCount B x = L - 2 := by
  obtain ⟨e, rfl⟩ : ∃ e, L = e + 2 := ⟨L - 2, by omega⟩
  have hw : (2 : ℚ)⁻¹ ^ (e + 2) * 2 ^ e = 1 / 4 := by
    have h := inv_two_pow_mul e
    calc (2 : ℚ)⁻¹ ^ (e + 2) * 2 ^ e = ((2 : ℚ)⁻¹ ^ e * 2 ^ e) * (2 : ℚ)⁻¹ ^ 2 := by ring
      _ = 1 / 4 := by rw [h]; norm_num
  have hw0 : (0 : ℚ) ≤ (2 : ℚ)⁻¹ ^ (e + 2) := by positivity
  rw [Nat.add_sub_cancel]
  refine doublingCount_eq x e B ?_ ?_ (by omega)
  · have h := mul_le_mul_of_nonneg_right hx1 (pow_pos (by norm_num : (0 : ℚ) < 2) e).le
    linarith
  · intro i hi
    have hi2 : (2 : ℚ) ^ i * 2 ≤ 2 ^ e := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hi
    have hxi := mul_lt_mul_of_pos_right hx2 (pow_pos (by norm_num : (0 : ℚ) < 2) i)
    have h4 : 8 * (2 : ℚ)⁻¹ ^ (e + 2) * 2 ^ i ≤ 1 := by
      calc 8 * (2 : ℚ)⁻¹ ^ (e + 2) * 2 ^ i
          = 4 * (2 : ℚ)⁻¹ ^ (e + 2) * (2 ^ i * 2) := by ring
        _ ≤ 4 * (2 : ℚ)⁻¹ ^ (e + 2) * 2 ^ e := by gcongr
        _ = 1 := by linarith
    linarith

/-- First coordinate of the fine centre. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem StageCentre.R_zero {n : ℕ} (c : StageCentre n) :
    c.R 0 = c.P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ c.L + (c.i : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel c.L := by
  simp [StageCentre.R, fineCentre]

/-- Second coordinate of the fine centre. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem StageCentre.R_one {n : ℕ} (c : StageCentre n) :
    c.R 1 = c.P 1 + (c.j : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel c.L := by
  simp [StageCentre.R, fineCentre]

private theorem free_term_bounds (L i : ℕ) (hi : i < 2 ^ stageWidth L) :
    0 ≤ (i : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel L ∧
      (i : ℚ) * (2 : ℚ)⁻¹ ^ stageGridLevel L < (2 : ℚ)⁻¹ ^ L / 8 := by
  have hgl : (2 : ℚ)⁻¹ ^ stageGridLevel L =
      (2 : ℚ)⁻¹ ^ L / 8 * (2 : ℚ)⁻¹ ^ stageWidth L := by
    unfold stageGridLevel
    ring
  have hlt : (i : ℚ) * (2 : ℚ)⁻¹ ^ stageWidth L < 1 := by
    have h : (i : ℚ) < 2 ^ stageWidth L := by exact_mod_cast hi
    calc (i : ℚ) * (2 : ℚ)⁻¹ ^ stageWidth L
        < 2 ^ stageWidth L * (2 : ℚ)⁻¹ ^ stageWidth L :=
          mul_lt_mul_of_pos_right h (by positivity)
      _ = 1 := by rw [mul_comm]; exact inv_two_pow_mul _
  have hw : (0 : ℚ) < (2 : ℚ)⁻¹ ^ L := by positivity
  constructor
  · positivity
  · rw [hgl]
    calc (i : ℚ) * ((2 : ℚ)⁻¹ ^ L / 8 * (2 : ℚ)⁻¹ ^ stageWidth L)
        = ((i : ℚ) * (2 : ℚ)⁻¹ ^ stageWidth L) * ((2 : ℚ)⁻¹ ^ L / 8) := by ring
      _ < 1 * ((2 : ℚ)⁻¹ ^ L / 8) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = (2 : ℚ)⁻¹ ^ L / 8 := one_mul _

private theorem inv_pow_le (a b : ℕ) (h : a ≤ b) : (2 : ℚ)⁻¹ ^ b ≤ (2 : ℚ)⁻¹ ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Coordinatewise, the fine centre lies in the cell of side `3/2 · 2^(-L)` above the coarse
centre, and its first coordinate is at least `11/8 · 2^(-L)` above. -/
theorem StageCentre.R_sub_P_bounds {n : ℕ} (c : StageCentre n) (t : Fin 2) :
    0 ≤ c.R t - c.P t ∧ c.R t - c.P t < 3 / 2 * (2 : ℚ)⁻¹ ^ c.L := by
  have hi := free_term_bounds c.L c.i c.hi
  have hj := free_term_bounds c.L c.j c.hj
  fin_cases t
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, c.R_zero]
    constructor <;> linarith [hi.1, hi.2]
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, c.R_one]
    constructor <;> linarith [hj.1, hj.2]

/-- The first coordinate of the fine centre is at least `11/8 · 2^(-L)` above the coarse centre. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem StageCentre.R_zero_sub_P_ge {n : ℕ} (c : StageCentre n) :
    11 / 8 * (2 : ℚ)⁻¹ ^ c.L ≤ c.R 0 - c.P 0 := by
  have hi := free_term_bounds c.L c.i c.hi
  rw [c.R_zero]
  linarith [hi.1]

/-- The doubling search reads the marker level from a value in `[(1/2)^e, 2 (1/2)^e)`. -/
theorem doublingCount_octave (e B : ℕ) (hB : e ≤ B) (x : ℚ)
    (hx1 : (2 : ℚ)⁻¹ ^ e ≤ x) (hx2 : x < 2 * (2 : ℚ)⁻¹ ^ e) : doublingCount B x = e := by
  have h4 : (2 : ℚ)⁻¹ ^ (e + 2) = (2 : ℚ)⁻¹ ^ e / 4 := by ring
  have := doublingCount_marker (e + 2) B (by omega) (by omega) x (by linarith) (by linarith)
  simpa using this

/-- The coarse centre is returned by the decoder with any advice whose quotient by four is the
stage number, for every rational vector within `21/20 · 2^(-L)` of the fine centre. -/
theorem decode_stage_coarse {n : ℕ} (c : StageCentre n) (α q : ℕ) (hα : α / 4 = n)
    (hq : ∀ t, |stageVec q t - c.R t| < 21 / 20 * (2 : ℚ)⁻¹ ^ c.L) :
    decodeCoarse α q = c.P := by
  have hw : (0 : ℚ) < (2 : ℚ)⁻¹ ^ c.L := by positivity
  have hwm : (2 : ℚ)⁻¹ ^ c.L ≤ (2 : ℚ)⁻¹ ^ (stageScale n + 4) :=
    inv_pow_le _ _ c.hLlow
  have hm4 : (2 : ℚ)⁻¹ ^ (stageScale n + 4) = (2 : ℚ)⁻¹ ^ stageScale n / 16 := by ring
  have hm1 : (2 : ℚ)⁻¹ ^ (stageScale n + 1) = (2 : ℚ)⁻¹ ^ stageScale n / 2 := by ring
  have hm0 : (0 : ℚ) < (2 : ℚ)⁻¹ ^ stageScale n := by positivity
  funext t
  show roundDyadic (stageVec q t) (stageScale (α / 4)) = c.P t
  rw [hα, c.hP t]
  apply roundDyadic_eq
  rw [← c.hP t]
  obtain ⟨hq1, hq2⟩ := abs_lt.mp (hq t)
  obtain ⟨hd1, hd2⟩ := c.R_sub_P_bounds t
  rw [abs_lt]
  constructor <;> linarith

/-- For every rational vector within `21/20 · 2^(-L)` of the fine centre there is a correction
`a < 4` such that the decoders with advice `4 n + a` return the coarse centre and the marker
level. -/
theorem decode_stage_spec {n : ℕ} (c : StageCentre n) (q : ℕ)
    (hq : ∀ t, |stageVec q t - c.R t| < 21 / 20 * (2 : ℚ)⁻¹ ^ c.L) :
    ∃ a : ℕ, a < 4 ∧ decodeCoarse (4 * n + a) q = c.P ∧ decodeLevel (4 * n + a) q = c.L := by
  have hw : (0 : ℚ) < (2 : ℚ)⁻¹ ^ c.L := by positivity
  have hcoarse : ∀ a : ℕ, a < 4 → decodeCoarse (4 * n + a) q = c.P := fun a ha =>
    decode_stage_coarse c _ q (by omega) hq
  have hi := free_term_bounds c.L c.i c.hi
  have hlo := c.R_zero_sub_P_ge
  have hhi := (c.R_sub_P_bounds 0).2
  obtain ⟨hq1, hq2⟩ := abs_lt.mp (hq 0)
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = stageVec q 0 - c.P 0 := ⟨_, rfl⟩
  have hx1 : 13 / 40 * (2 : ℚ)⁻¹ ^ c.L < x := by rw [hx]; linarith
  have hx2 : x < 51 / 20 * (2 : ℚ)⁻¹ ^ c.L := by rw [hx]; linarith
  have hB : c.L + 2 ≤ 2 * stageScale n := c.hLhigh
  have hL4 : 4 ≤ c.L := by have := c.hLlow; omega
  have hlev : ∀ a : ℕ, a < 4 → ∀ e : ℕ, doublingCount (2 * stageScale n) x = e →
      decodeLevel (4 * n + a) q = e + a - 2 := by
    intro a ha e hde
    unfold decodeLevel
    rw [hcoarse a ha]
    have h1 : (4 * n + a) / 4 = n := by omega
    have h2 : (4 * n + a) % 4 = a := by omega
    rw [h1, h2, ← hx, hde]
  obtain ⟨L', hL'⟩ : ∃ L', c.L = L' + 1 := ⟨c.L - 1, by omega⟩
  have e1 : (2 : ℚ)⁻¹ ^ (c.L + 1) = (2 : ℚ)⁻¹ ^ c.L / 2 := by ring
  have e2 : (2 : ℚ)⁻¹ ^ (c.L + 2) = (2 : ℚ)⁻¹ ^ c.L / 4 := by ring
  have e0 : (2 : ℚ)⁻¹ ^ L' = 2 * (2 : ℚ)⁻¹ ^ c.L := by rw [hL']; ring
  by_cases h3 : 2 * (2 : ℚ)⁻¹ ^ c.L ≤ x
  · refine ⟨3, by norm_num, hcoarse 3 (by norm_num), ?_⟩
    have he : doublingCount (2 * stageScale n) x = L' :=
      doublingCount_octave L' _ (by omega) x (by rw [e0]; exact h3) (by rw [e0]; linarith)
    rw [hlev 3 (by norm_num) L' he]
    omega
  · push Not at h3
    by_cases h4 : (2 : ℚ)⁻¹ ^ c.L ≤ x
    · refine ⟨2, by norm_num, hcoarse 2 (by norm_num), ?_⟩
      have he : doublingCount (2 * stageScale n) x = c.L :=
        doublingCount_octave c.L _ (by omega) x h4 h3
      rw [hlev 2 (by norm_num) c.L he]
      omega
    · push Not at h4
      by_cases h5 : (2 : ℚ)⁻¹ ^ c.L / 2 ≤ x
      · refine ⟨1, by norm_num, hcoarse 1 (by norm_num), ?_⟩
        have he : doublingCount (2 * stageScale n) x = c.L + 1 :=
          doublingCount_octave (c.L + 1) _ (by omega) x (by rw [e1]; exact h5)
            (by rw [e1]; linarith)
        rw [hlev 1 (by norm_num) (c.L + 1) he]
        omega
      · push Not at h5
        refine ⟨0, by norm_num, hcoarse 0 (by norm_num), ?_⟩
        have he : doublingCount (2 * stageScale n) x = c.L + 2 :=
          doublingCount_octave (c.L + 2) _ (by omega) x (by rw [e2]; linarith)
            (by rw [e2]; linarith)
        rw [hlev 0 (by norm_num) (c.L + 2) he]
        omega

/-- The fine centre is dyadic at the grid level of the stage. -/
theorem StageCentre.R_dyadic {n : ℕ} (c : StageCentre n) (t : Fin 2) :
    ∃ b : ℤ, c.R t = (b : ℚ) / 2 ^ stageGridLevel c.L := by
  have hmh : stageScale n ≤ stageGridLevel c.L := by
    have := c.hLlow; unfold stageGridLevel; omega
  have h2h : (2 : ℚ) ^ stageGridLevel c.L =
      2 ^ stageScale n * 2 ^ (stageGridLevel c.L - stageScale n) := by
    rw [← pow_add]; congr 1; omega
  have hP : ∀ t, c.P t = ((c.a t * 2 ^ (stageGridLevel c.L - stageScale n) : ℤ) : ℚ) /
      2 ^ stageGridLevel c.L := by
    intro t
    rw [c.hP t, h2h]
    push_cast
    field_simp
  have hinv : (2 : ℚ)⁻¹ ^ stageGridLevel c.L = 1 / 2 ^ stageGridLevel c.L := by
    rw [inv_pow, one_div]
  have hL3 : c.L + 3 ≤ stageGridLevel c.L := by unfold stageGridLevel; omega
  have hL : (2 : ℚ)⁻¹ ^ (c.L + 3) =
      2 ^ (stageGridLevel c.L - (c.L + 3)) / 2 ^ stageGridLevel c.L :=
    inv_two_pow_eq _ _ hL3
  have hL8 : (11 / 8 : ℚ) * (2 : ℚ)⁻¹ ^ c.L = 11 * (2 : ℚ)⁻¹ ^ (c.L + 3) := by ring
  fin_cases t
  · refine ⟨c.a 0 * 2 ^ (stageGridLevel c.L - stageScale n) +
      11 * 2 ^ (stageGridLevel c.L - (c.L + 3)) + c.i, ?_⟩
    rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, c.R_zero, hP 0, hL8, hL, hinv]
    push_cast
    field_simp
  · refine ⟨c.a 1 * 2 ^ (stageGridLevel c.L - stageScale n) + c.j, ?_⟩
    rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, c.R_one, hP 1, hinv]
    push_cast
    field_simp

/-- The fine decoder returns the fine centre, with a suitable correction, for every rational
vector within half a grid side of it. -/
theorem decode_stage_fine {n : ℕ} (c : StageCentre n) (q : ℕ)
    (hq : ∀ t, |stageVec q t - c.R t| < (2 : ℚ)⁻¹ ^ (stageGridLevel c.L + 1)) :
    ∃ a : ℕ, a < 4 ∧ decodeFine (4 * n + a) q = c.R := by
  have hle : (2 : ℚ)⁻¹ ^ (stageGridLevel c.L + 1) ≤ (2 : ℚ)⁻¹ ^ (c.L + 1) :=
    inv_pow_le _ _ (by unfold stageGridLevel; omega)
  have hw : (0 : ℚ) < (2 : ℚ)⁻¹ ^ c.L := by positivity
  have hp1 : (2 : ℚ)⁻¹ ^ (c.L + 1) = (2 : ℚ)⁻¹ ^ c.L / 2 := by ring
  have hq' : ∀ t, |stageVec q t - c.R t| < 21 / 20 * (2 : ℚ)⁻¹ ^ c.L := by
    intro t
    have := hq t
    linarith
  obtain ⟨a, ha, -, hlev⟩ := decode_stage_spec c q hq'
  refine ⟨a, ha, ?_⟩
  funext t
  show roundDyadic (stageVec q t) (stageGridLevel (decodeLevel (4 * n + a) q)) = c.R t
  rw [hlev]
  obtain ⟨b, hb⟩ := c.R_dyadic t
  rw [hb]
  apply roundDyadic_eq
  rw [← hb]
  exact hq t

/-- The coarse decoder returns the coarse centre for every rational vector within
`3 · 2^(-L)` of the fine centre, when the marker level is at least `m + 8`. -/
theorem decode_stage_coarse_wide {n : ℕ} (c : StageCentre n)
    (hL8 : stageScale n + 8 ≤ c.L) (α q : ℕ) (hα : α / 4 = n)
    (hq : ∀ t, |stageVec q t - c.R t| < 3 * (2 : ℚ)⁻¹ ^ c.L) :
    decodeCoarse α q = c.P := by
  have hw : (0 : ℚ) < (2 : ℚ)⁻¹ ^ c.L := by positivity
  have hwm : (2 : ℚ)⁻¹ ^ c.L ≤ (2 : ℚ)⁻¹ ^ (stageScale n + 8) := inv_pow_le _ _ hL8
  have hm8 : (2 : ℚ)⁻¹ ^ (stageScale n + 8) = (2 : ℚ)⁻¹ ^ stageScale n / 256 := by ring
  have hm1 : (2 : ℚ)⁻¹ ^ (stageScale n + 1) = (2 : ℚ)⁻¹ ^ stageScale n / 2 := by ring
  have hm0 : (0 : ℚ) < (2 : ℚ)⁻¹ ^ stageScale n := by positivity
  funext t
  show roundDyadic (stageVec q t) (stageScale (α / 4)) = c.P t
  rw [hα, c.hP t]
  apply roundDyadic_eq
  rw [← c.hP t]
  obtain ⟨hq1, hq2⟩ := abs_lt.mp (hq t)
  obtain ⟨hd1, hd2⟩ := c.R_sub_P_bounds t
  rw [abs_lt]
  constructor <;> linarith

/-- The second coordinate of the fine centre is at most `2^(-L) / 8` above the coarse centre. -/
theorem StageCentre.R_one_sub_P_lt {n : ℕ} (c : StageCentre n) :
    c.R 1 - c.P 1 < (2 : ℚ)⁻¹ ^ c.L / 8 := by
  have hj := free_term_bounds c.L c.j c.hj
  rw [c.R_one]
  linarith [hj.2]

end

end Kolmogorov.PointToSet
