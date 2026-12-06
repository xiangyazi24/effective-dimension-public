/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullStageExistence

/-!
# Information carried by a marker stage

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. For a point `y` in the closed ball
of radius `2^(-(k+2))` around the fine centre `R` of a stage, every rational centre `q` within
`2^(-u)` of `y`, `u ≥ L`, decodes to the coarse centre and the marker level. The staged chain
rule and the grid-good properties then give
`K(P) + log₂ m + min (2(u-L), 2J) ≤ K(q) + 2 log₂ (n + 1) + C`, and the marker value
`K(P) ≤ K(q) + 2 log₂ (n + 1) + C` already at precision `L - 1`. The constants depend only on
the oracle and the two grid constants.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

noncomputable section

private theorem ratCast_inv_pow (k : ℕ) : (((2 : ℚ)⁻¹ ^ k : ℚ) : ℝ) = dyadicRadius k := by
  push_cast; rfl

/-- A centre within `a · 2^(-k)` of a rational point has coordinates within `a · 2^(-k)`. -/
theorem abs_stageVec_lt_of_dist (q : ℕ) (v : Fin 2 → ℚ) (t : Fin 2) (k : ℕ) (a : ℚ)
    (h : dist ((euclideanPresentation 2).ι q) ((euclideanPresentation 2).ι (ratVecCode v)) <
      (a : ℝ) * dyadicRadius k) : |stageVec q t - v t| < a * (2 : ℚ)⁻¹ ^ k := by
  refine abs_stageVec_sub_lt q v t ?_
  push_cast
  rw [← dyadicRadius]
  simpa [dyadicRadius] using h

/-- Dyadic radii multiply under addition of exponents. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem dyadicRadius_add (a b : ℕ) :
    dyadicRadius (a + b) = dyadicRadius a * dyadicRadius b := by
  simp [dyadicRadius, pow_add]

/-- Dyadic radii decrease with the exponent. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem dyadicRadius_anti {a b : ℕ} (h : a ≤ b) : dyadicRadius b ≤ dyadicRadius a := by
  unfold dyadicRadius
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Dyadic radii are positive. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem dyadicRadius_pos' (a : ℕ) : 0 < dyadicRadius a := by
  unfold dyadicRadius; positivity

/-- Size facts of a good stage used to place the ceiling above the grid level. -/
theorem StageGood.sizes {A : Set ℕ} {n : ℕ} {Rold : Fin 2 → ℚ} {p : ℕ} {c : StageCentre n}
    {C₁ C₃ : ℕ} (hg : StageGood A n Rold p c C₁ C₃) (hn : 1 ≤ n) :
    stageScale n + 16 ≤ c.L ∧ stageGridLevel c.L + 2 ≤ stageCeiling c.L := by
  have hm : 2048 ≤ stageScale n := by
    rw [stageScale_eq]
    have : 2048 ≤ stageLog n := by
      unfold stageLog
      calc 2048 = 2 ^ 11 := by norm_num
        _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2048 ≤ stageLog n := this
      _ ≤ 2 ^ stageLog n := Nat.lt_two_pow_self.le
  have h1 := hg.marker_lo
  have hL : stageScale n + 16 ≤ c.L := by omega
  refine ⟨hL, ?_⟩
  unfold stageGridLevel stageCeiling stageWidth
  omega

/-- The ball around the fine centre has radius at most `2^(-L) / 128`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem ball_small {n : ℕ} (c : StageCentre n)
    (hk : stageGridLevel c.L + 2 ≤ stageCeiling c.L) :
    dyadicRadius (stageCeiling c.L + 2) ≤ dyadicRadius c.L / 128 := by
  have h1 : c.L + 7 ≤ stageCeiling c.L + 2 := by
    unfold stageGridLevel at hk; omega
  have h2 := dyadicRadius_anti h1
  have h3 : dyadicRadius (c.L + 7) = dyadicRadius c.L / 128 := by
    rw [dyadicRadius_add]; unfold dyadicRadius; norm_num; ring
  linarith

/-- A centre within `2^(-u)` of `y`, `u ≥ L`, is within `21/20 · 2^(-L)` of the fine centre in
every coordinate, so for a suitable correction the coarse and level decoders succeed. -/
theorem StageCentre.decode_of_close {n : ℕ} (c : StageCentre n)
    (hk : stageGridLevel c.L + 2 ≤ stageCeiling c.L) {y : PlanePoint}
    (hy : dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
      dyadicRadius (stageCeiling c.L + 2)) {u q : ℕ} (hu : c.L ≤ u)
    (hq : dist ((euclideanPresentation 2).ι q) y < dyadicRadius u) :
    ∃ a : ℕ, a < 4 ∧ decodeCoarse (4 * n + a) q = c.P ∧ decodeLevel (4 * n + a) q = c.L := by
  apply decode_stage_spec c q
  intro t
  have hs := ball_small c hk
  have hu' := dyadicRadius_anti hu
  have hw := dyadicRadius_pos' c.L
  have htri := dist_triangle ((euclideanPresentation 2).ι q) y
    ((euclideanPresentation 2).ι (ratVecCode c.R))
  have := abs_stageVec_lt_of_dist q c.R t c.L (21 / 20) (by push_cast; linarith)
  exact this

/-- At precision `L - 1` the coarse decoder still succeeds, when `L ≥ m + 8`. -/
theorem StageCentre.decode_coarse_of_close {n : ℕ} (c : StageCentre n)
    (hk : stageGridLevel c.L + 2 ≤ stageCeiling c.L) (hL : stageScale n + 8 ≤ c.L)
    {y : PlanePoint}
    (hy : dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
      dyadicRadius (stageCeiling c.L + 2)) {q : ℕ}
    (hq : dist ((euclideanPresentation 2).ι q) y < dyadicRadius (c.L - 1)) :
    decodeCoarse (4 * n) q = c.P := by
  apply decode_stage_coarse_wide c hL (4 * n) q (by omega)
  intro t
  have hs := ball_small c hk
  have hw := dyadicRadius_pos' c.L
  have h2 : dyadicRadius (c.L - 1) = 2 * dyadicRadius c.L := by
    obtain ⟨b, hb⟩ : ∃ b, c.L = b + 1 := ⟨c.L - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel]
    unfold dyadicRadius
    rw [pow_succ]
    ring
  have htri := dist_triangle ((euclideanPresentation 2).ι q) y
    ((euclideanPresentation 2).ι (ratVecCode c.R))
  have := abs_stageVec_lt_of_dist q c.R t c.L 3 (by push_cast; linarith)
  exact this

/-- Coordinatewise closeness to the fine centre for a centre within `2^(-u)` of `y`, `u ≥ L`. -/
theorem StageCentre.coords_of_close {n : ℕ} (c : StageCentre n)
    (hk : stageGridLevel c.L + 2 ≤ stageCeiling c.L) {y : PlanePoint}
    (hy : dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
      dyadicRadius (stageCeiling c.L + 2)) {u q : ℕ} (hu : c.L ≤ u)
    (hq : dist ((euclideanPresentation 2).ι q) y < dyadicRadius u) (t : Fin 2) :
    |stageVec q t - c.R t| < 21 / 20 * (2 : ℚ)⁻¹ ^ c.L := by
  have hs := ball_small c hk
  have hu' := dyadicRadius_anti hu
  have hw := dyadicRadius_pos' c.L
  have htri := dist_triangle ((euclideanPresentation 2).ι q) y
    ((euclideanPresentation 2).ι (ratVecCode c.R))
  have := abs_stageVec_lt_of_dist q c.R t c.L (21 / 20) (by push_cast; linarith)
  exact this

/-- The code of a pair of codes costs at most the code of the paired number. -/
theorem exists_pair_code_le (A : Set ℕ) :
    ∃ c : ℕ, ∀ a b : ℕ, oracleComplexity A (pairCode (natBits a) (natBits b)) ≤
      oracleNatComplexity A (Nat.pair a b) + c := by
  have hf : Computable (fun x : BitString =>
      pairCode (natBits (Nat.unpair (decodeBits x)).1) (natBits (Nat.unpair (decodeBits x)).2)) := by
    have hu : Computable (fun x : BitString => Nat.unpair (decodeBits x)) :=
      Primrec.unpair.to_comp.comp decodeBits_computable
    have h1 := natBits_computable.comp (Computable.fst.comp hu)
    have h2 := natBits_computable.comp (Computable.snd.comp hu)
    have h := pairCode_computable.comp (h1.pair h2)
    exact h
  obtain ⟨c, hc⟩ := oracle_output_map_le A _ hf
  refine ⟨c, fun a b => ?_⟩
  have h := hc (natBits (Nat.pair a b)) []
  have he : pairCode (natBits (Nat.unpair (decodeBits (natBits (Nat.pair a b)))).1)
      (natBits (Nat.unpair (decodeBits (natBits (Nat.pair a b)))).2) =
      pairCode (natBits a) (natBits b) := by
    rw [show decodeBits (natBits (Nat.pair a b)) = Nat.pair a b from decodeBits_natBits _,
      Nat.unpair_pair]
  rw [he] at h
  exact h

/-- At precision `L - 1` the coarse centre costs at most the complexity of `q` plus
`2 log₂ (n + 1)` plus a constant. -/
theorem stage_info_coarse (A : Set ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (Rold : Fin 2 → ℚ) (p : ℕ) (c : StageCentre n) (C₁ C₃ : ℕ),
      StageGood A n Rold p c C₁ C₃ → 1 ≤ n → ∀ y : PlanePoint,
      dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
        dyadicRadius (stageCeiling c.L + 2) →
      ∀ q : ℕ, dist ((euclideanPresentation 2).ι q) y < dyadicRadius (c.L - 1) →
        (oracleNatComplexity A (ratVecCode c.P) : ℝ) ≤
          oracleNatComplexity A q + 2 * Real.logb 2 ((n : ℝ) + 1) + C := by
  have hΦ : Computable (fun a : ℕ × ℕ => ratVecCode (decodeCoarse a.1 a.2)) :=
    computable_ratVecCode.comp computable_decodeCoarse
  obtain ⟨c1, hc1⟩ := exists_decoded_complexity_le A hΦ
  obtain ⟨c3, hc3⟩ := oracleNatComplexity_log_bound A
  refine ⟨(c1 : ℝ) + c3 + 4, fun n Rold p c C₁ C₃ hg hn y hy q hq => ?_⟩
  obtain ⟨hL, hk⟩ := hg.sizes hn
  have hdc := c.decode_coarse_of_close hk (by omega) hy hq
  have h1 := hc1 (4 * n) q
  have h2 := hc3 (4 * n)
  have h3 := logb_advice_le n 0 (by norm_num)
  have h1' : (oracleNatComplexity A (ratVecCode (decodeCoarse (4 * n) q)) : ℝ) ≤
      oracleNatComplexity A q + oracleNatComplexity A (4 * n) + c1 := by exact_mod_cast h1
  rw [hdc] at h1'
  simp only [add_zero] at h3
  linarith

/-- The marker lower bound: above the marker level the cost of `q` exceeds the cost of the
coarse centre by the information in the marker level and the free block read so far. -/
theorem stage_info_marker (A : Set ℕ) (C₃ : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (Rold : Fin 2 → ℚ) (p : ℕ) (c : StageCentre n) (C₁ : ℕ),
      StageGood A n Rold p c C₁ C₃ → 1 ≤ n → ∀ y : PlanePoint,
      dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
        dyadicRadius (stageCeiling c.L + 2) →
      ∀ u : ℕ, c.L ≤ u → ∀ q : ℕ, dist ((euclideanPresentation 2).ι q) y < dyadicRadius u →
        (oracleNatComplexity A (ratVecCode c.P) : ℝ) + stageLog n +
            ((min (2 * (u - c.L)) (2 * stageWidth c.L) : ℕ) : ℝ) ≤
          oracleNatComplexity A q + 2 * Real.logb 2 ((n : ℝ) + 1) + C := by
  have hΦ : Computable (fun a : ℕ × ℕ =>
      Nat.pair (ratVecCode (decodeCoarse a.1 a.2)) (decodeLevel a.1 a.2)) := by
    have h := (Primrec₂.natPair.to_comp : Computable₂ Nat.pair).comp
      (computable_ratVecCode.comp computable_decodeCoarse) computable_decodeLevel
    exact h
  obtain ⟨cc, hcc⟩ := exists_decoded_chain A hΦ
  obtain ⟨b, hb⟩ := oracle_chain_lower_context A
  obtain ⟨c5, hc5⟩ := exists_pair_code_le A
  refine ⟨cc + 8 + b + c5 + C₃ + 4, fun n Rold p c C₁ hg hn y hy u hu q hq => ?_⟩
  obtain ⟨hL, hk⟩ := hg.sizes hn
  obtain ⟨a, ha, hdc, hdl⟩ := c.decode_of_close hk hy hu hq
  have h1 := hcc (4 * n + a) q
  have hlog := logb_advice_le n a ha
  simp only [hdc, hdl] at h1
  have hdist : dist ((euclideanPresentation 2).ι q)
      ((euclideanPresentation 2).ι (ratVecCode c.R)) <
        dyadicRadius u + dyadicRadius (stageGridLevel c.L) := by
    have htri := dist_triangle ((euclideanPresentation 2).ι q) y
      ((euclideanPresentation 2).ι (ratVecCode c.R))
    have h2 : dyadicRadius (stageCeiling c.L + 2) ≤ dyadicRadius (stageGridLevel c.L) :=
      dyadicRadius_anti (by omega)
    linarith
  have hfine := hg.fine u hu q hdist
  have hw := hg.window
  have hbb := hb [] (natBits (ratVecCode c.P)) (natBits c.L)
  have h5 := hc5 (ratVecCode c.P) c.L
  have hbb' : oracleNatComplexity A (ratVecCode c.P) +
      oraclePrefixComplexityNat A (natBits c.L) (stageContext A (ratVecCode c.P)) ≤
      oracleComplexity A (pairCode (natBits (ratVecCode c.P)) (natBits c.L)) + b := hbb
  have h1' : (oracleNatComplexity A (Nat.pair (ratVecCode c.P) c.L) : ℝ) +
      (oraclePrefixComplexityNat A (natBits q)
        (stageContext A (Nat.pair (ratVecCode c.P) c.L)) : ℝ) ≤
      oracleNatComplexity A q + 2 * Real.logb 2 (((4 * n + a : ℕ) : ℝ) + 1) + cc := h1
  have hnat : oracleNatComplexity A (ratVecCode c.P) + stageLog n +
      min (2 * (u - c.L)) (2 * stageWidth c.L) ≤
      oracleNatComplexity A (Nat.pair (ratVecCode c.P) c.L) +
        oraclePrefixComplexityNat A (natBits q)
          (stageContext A (Nat.pair (ratVecCode c.P) c.L)) + (8 + b + c5 + C₃) := by
    omega
  have hreal : (oracleNatComplexity A (ratVecCode c.P) : ℝ) + stageLog n +
      ((min (2 * (u - c.L)) (2 * stageWidth c.L) : ℕ) : ℝ) ≤
      (oracleNatComplexity A (Nat.pair (ratVecCode c.P) c.L) : ℝ) +
        (oraclePrefixComplexityNat A (natBits q)
          (stageContext A (Nat.pair (ratVecCode c.P) c.L)) : ℝ) + (8 + b + c5 + C₃) := by
    exact_mod_cast hnat
  linarith

/-- The coarse centre is within `4 · 2^(-L)` of every point of the ball around the fine
centre. -/
theorem StageCentre.dist_coarse_le {n : ℕ} (c : StageCentre n)
    (hk : stageGridLevel c.L + 2 ≤ stageCeiling c.L) {y : PlanePoint}
    (hy : dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
      dyadicRadius (stageCeiling c.L + 2)) :
    dist y ((euclideanPresentation 2).ι (ratVecCode c.P)) ≤ 4 * dyadicRadius c.L := by
  have hs := ball_small c hk
  have hw := dyadicRadius_pos' c.L
  have hd := dist_le_abs_add_abs ((euclideanPresentation 2).ι (ratVecCode c.R))
    ((euclideanPresentation 2).ι (ratVecCode c.P))
  rw [ι_ratVecCode_apply, ι_ratVecCode_apply, ι_ratVecCode_apply, ι_ratVecCode_apply] at hd
  have h0 := c.R_sub_P_bounds 0
  have h1 := c.R_sub_P_bounds 1
  have h0' : ((c.R 0 : ℚ) : ℝ) - (c.P 0 : ℝ) < 3 / 2 * dyadicRadius c.L := by
    have : ((c.R 0 - c.P 0 : ℚ) : ℝ) < ((3 / 2 * (2 : ℚ)⁻¹ ^ c.L : ℚ) : ℝ) := by
      exact_mod_cast h0.2
    push_cast at this
    simpa [dyadicRadius] using this
  have h1' : ((c.R 1 : ℚ) : ℝ) - (c.P 1 : ℝ) < 3 / 2 * dyadicRadius c.L := by
    have : ((c.R 1 - c.P 1 : ℚ) : ℝ) < ((3 / 2 * (2 : ℚ)⁻¹ ^ c.L : ℚ) : ℝ) := by
      exact_mod_cast h1.2
    push_cast at this
    simpa [dyadicRadius] using this
  have h0n : (0 : ℝ) ≤ ((c.R 0 : ℚ) : ℝ) - (c.P 0 : ℝ) := by
    have : (0 : ℝ) ≤ ((c.R 0 - c.P 0 : ℚ) : ℝ) := by exact_mod_cast h0.1
    push_cast at this; exact this
  have h1n : (0 : ℝ) ≤ ((c.R 1 : ℚ) : ℝ) - (c.P 1 : ℝ) := by
    have : (0 : ℝ) ≤ ((c.R 1 - c.P 1 : ℚ) : ℝ) := by exact_mod_cast h1.1
    push_cast at this; exact this
  rw [abs_of_nonneg h0n, abs_of_nonneg h1n] at hd
  have htri := dist_triangle y ((euclideanPresentation 2).ι (ratVecCode c.R))
    ((euclideanPresentation 2).ι (ratVecCode c.P))
  linarith

/-- The coarse centre is an `(L-1)`-approximant of every point of the ball around the fine
centre. -/
theorem StageCentre.dist_coarse_lt {n : ℕ} (c : StageCentre n)
    (hk : stageGridLevel c.L + 2 ≤ stageCeiling c.L) {y : PlanePoint}
    (hy : dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
      dyadicRadius (stageCeiling c.L + 2)) (hL : 1 ≤ c.L) :
    dist y ((euclideanPresentation 2).ι (ratVecCode c.P)) < dyadicRadius (c.L - 1) := by
  have hs := ball_small c hk
  have hw := dyadicRadius_pos' c.L
  have hd := dist_le_abs_add_abs ((euclideanPresentation 2).ι (ratVecCode c.R))
    ((euclideanPresentation 2).ι (ratVecCode c.P))
  rw [ι_ratVecCode_apply, ι_ratVecCode_apply, ι_ratVecCode_apply, ι_ratVecCode_apply] at hd
  have h0 := c.R_sub_P_bounds 0
  have h1 := c.R_sub_P_bounds 1
  have h1b := c.R_one_sub_P_lt
  have h0' : ((c.R 0 : ℚ) : ℝ) - (c.P 0 : ℝ) < 3 / 2 * dyadicRadius c.L := by
    have : ((c.R 0 - c.P 0 : ℚ) : ℝ) < ((3 / 2 * (2 : ℚ)⁻¹ ^ c.L : ℚ) : ℝ) := by
      exact_mod_cast h0.2
    push_cast at this
    simpa [dyadicRadius] using this
  have h1' : ((c.R 1 : ℚ) : ℝ) - (c.P 1 : ℝ) < dyadicRadius c.L / 8 := by
    have : ((c.R 1 - c.P 1 : ℚ) : ℝ) < (((2 : ℚ)⁻¹ ^ c.L / 8 : ℚ) : ℝ) := by
      exact_mod_cast h1b
    push_cast at this
    simpa [dyadicRadius] using this
  have h0n : (0 : ℝ) ≤ ((c.R 0 : ℚ) : ℝ) - (c.P 0 : ℝ) := by
    have : (0 : ℝ) ≤ ((c.R 0 - c.P 0 : ℚ) : ℝ) := by exact_mod_cast h0.1
    push_cast at this; exact this
  have h1n : (0 : ℝ) ≤ ((c.R 1 : ℚ) : ℝ) - (c.P 1 : ℝ) := by
    have : (0 : ℝ) ≤ ((c.R 1 - c.P 1 : ℚ) : ℝ) := by exact_mod_cast h1.1
    push_cast at this; exact this
  rw [abs_of_nonneg h0n, abs_of_nonneg h1n] at hd
  have h2 : dyadicRadius (c.L - 1) = 2 * dyadicRadius c.L := by
    obtain ⟨b, hb⟩ : ∃ b, c.L = b + 1 := ⟨c.L - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel]
    unfold dyadicRadius
    rw [pow_succ]
    ring
  have htri := dist_triangle y ((euclideanPresentation 2).ι (ratVecCode c.R))
    ((euclideanPresentation 2).ι (ratVecCode c.P))
  linarith

/-- Every point of the ball around the fine centre lies in the ball of radius `2^(-(p+2))`
around the parent. -/
theorem StageGood.nested {A : Set ℕ} {n : ℕ} {Rold : Fin 2 → ℚ} {p : ℕ} {c : StageCentre n}
    {C₁ C₃ : ℕ} (hg : StageGood A n Rold p c C₁ C₃) (hn : 1 ≤ n) (hpm : p ≤ stageScale n)
    {y : PlanePoint}
    (hy : dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
      dyadicRadius (stageCeiling c.L + 2)) :
    dist y ((euclideanPresentation 2).ι (ratVecCode Rold)) ≤ dyadicRadius (p + 2) := by
  obtain ⟨hL, hk⟩ := hg.sizes hn
  have hyP := c.dist_coarse_le hk hy
  have hd := dist_le_abs_add_abs ((euclideanPresentation 2).ι (ratVecCode c.P))
    ((euclideanPresentation 2).ι (ratVecCode Rold))
  rw [ι_ratVecCode_apply, ι_ratVecCode_apply, ι_ratVecCode_apply, ι_ratVecCode_apply] at hd
  have h0 := (hg.close 0)
  have h1 := (hg.close 1)
  have h0' : ((c.P 0 : ℚ) : ℝ) - (Rold 0 : ℝ) < dyadicRadius (p + 5) := by
    have : ((c.P 0 - Rold 0 : ℚ) : ℝ) < (((2 : ℚ)⁻¹ ^ (p + 5) : ℚ) : ℝ) := by
      exact_mod_cast h0.2
    push_cast at this
    simpa [dyadicRadius] using this
  have h1' : ((c.P 1 : ℚ) : ℝ) - (Rold 1 : ℝ) < dyadicRadius (p + 5) := by
    have : ((c.P 1 - Rold 1 : ℚ) : ℝ) < (((2 : ℚ)⁻¹ ^ (p + 5) : ℚ) : ℝ) := by
      exact_mod_cast h1.2
    push_cast at this
    simpa [dyadicRadius] using this
  have h0n : (0 : ℝ) ≤ ((c.P 0 : ℚ) : ℝ) - (Rold 0 : ℝ) := by
    have : (0 : ℝ) ≤ ((c.P 0 - Rold 0 : ℚ) : ℝ) := by exact_mod_cast h0.1
    push_cast at this; exact this
  have h1n : (0 : ℝ) ≤ ((c.P 1 : ℚ) : ℝ) - (Rold 1 : ℝ) := by
    have : (0 : ℝ) ≤ ((c.P 1 - Rold 1 : ℚ) : ℝ) := by exact_mod_cast h1.1
    push_cast at this; exact this
  rw [abs_of_nonneg h0n, abs_of_nonneg h1n] at hd
  have hLp : dyadicRadius c.L ≤ dyadicRadius (p + 5) / 32 := by
    have h2 : p + 5 + 5 ≤ c.L := by omega
    have h3 := dyadicRadius_anti h2
    have h4 : dyadicRadius (p + 5 + 5) = dyadicRadius (p + 5) / 32 := by
      rw [dyadicRadius_add]; unfold dyadicRadius; norm_num; ring
    linarith
  have htri := dist_triangle y ((euclideanPresentation 2).ι (ratVecCode c.P))
    ((euclideanPresentation 2).ι (ratVecCode Rold))
  have h5 : dyadicRadius (p + 5) = dyadicRadius (p + 2) / 8 := by
    rw [show p + 5 = (p + 2) + 3 by omega, dyadicRadius_add]; unfold dyadicRadius; norm_num; ring
  have hp := dyadicRadius_pos' (p + 5)
  linarith

/-- The conditional upper bound at a stage: for every centre within `2^(-L)` of `y` the fine
centre costs at most the block length plus `2 log₂ (n + 1)` plus a constant. -/
theorem stage_info_conditional (A : Set ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (Rold : Fin 2 → ℚ) (p : ℕ) (c : StageCentre n) (C₁ C₃ : ℕ),
      StageGood A n Rold p c C₁ C₃ → 1 ≤ n → ∀ y : PlanePoint,
      dist y ((euclideanPresentation 2).ι (ratVecCode c.R)) ≤
        dyadicRadius (stageCeiling c.L + 2) →
      ∀ q : ℕ, dist ((euclideanPresentation 2).ι q) y < dyadicRadius c.L →
        (oraclePrefixComplexityNat A (natBits (ratVecCode c.R)) (natBits q) : ℝ) ≤
          2 * stageWidth c.L + 2 * Real.logb 2 ((n : ℝ) + 1) + C := by
  obtain ⟨C, hC⟩ := stage_conditional_upper A
  refine ⟨C, fun n Rold p c C₁ C₃ hg hn y hy q hq => ?_⟩
  obtain ⟨-, hk⟩ := hg.sizes hn
  exact hC n c q (fun t => c.coords_of_close hk hy le_rfl hq t)

end

end Kolmogorov.PointToSet
