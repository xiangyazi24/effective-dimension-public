/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceGridTransport
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Distance.PinnedRadialChordRecovery

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

private def chordDirectionCode (k : ℕ) (out ctx : BitString) : BitString :=
  let b := (Nat.unpair k).1
  let s := (Nat.unpair (Nat.unpair k).2).1
  let tags := Nat.unpair (Nat.unpair (Nat.unpair k).2).2
  let p := if tags.1 = 0 then (0 : Fin 2 → ℚ)
    else rationalNormalFromCenters
      (rationalEuclideanVectorDecode 2 (decodeFirst ctx))
      (rationalEuclideanVectorDecode 2 out)
      (b - 1) (tags.1 == 2)
  rationalConditionalNearbyCode 2 (rationalEuclideanVectorCode 2 p) (b - s) tags.2

private theorem chordDirectionCode_computable :
    Computable (fun z : (ℕ × BitString) × BitString =>
      chordDirectionCode z.1.1 z.1.2 z.2) := by
  let T := (ℕ × BitString) × BitString
  let a (z : T) := Nat.unpair z.1.1
  let f (z : T) := Nat.unpair (a z).2
  let g (z : T) := Nat.unpair (f z).2
  have hn : Computable (fun z : T => z.1.1) := Computable.fst.comp Computable.fst
  have ha : Computable a := Primrec.unpair.to_comp.comp hn
  have hf : Computable f := Primrec.unpair.to_comp.comp (Computable.snd.comp ha)
  have hg : Computable g := Primrec.unpair.to_comp.comp (Computable.snd.comp hf)
  have hb : Computable (fun z : T => (a z).1) := Computable.fst.comp ha
  have hs : Computable (fun z : T => (f z).1) := Computable.fst.comp hf
  have ht : Computable (fun z : T => (g z).1) := Computable.fst.comp hg
  have hi : Computable (fun z : T => (g z).2) := Computable.snd.comp hg
  have hY : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 (decodeFirst z.2)) :=
    (rationalEuclideanVectorDecode_computable 2).comp
      (decodeFirst_computable.comp Computable.snd)
  have hW : Computable (fun z : T => rationalEuclideanVectorDecode 2 z.1.2) :=
    (rationalEuclideanVectorDecode_computable 2).comp
      (Computable.snd.comp Computable.fst)
  have hr : Computable (fun z : T => (a z).1 - 1) :=
    Computable₂.comp Primrec.nat_sub.to_comp hb (Computable.const 1)
  have hu : Computable (fun z : T => (a z).1 - (f z).1) :=
    Computable₂.comp Primrec.nat_sub.to_comp hb hs
  have htEq (n : ℕ) : Computable (fun z : T => (g z).1 == n) :=
    Computable₂.comp Primrec.beq.to_comp ht (Computable.const n)
  have hnorm := rationalNormalFromCenters_computable.comp
    ((hY.pair hW).pair (hr.pair (htEq 2)))
  have hf' : Computable (fun z : T =>
    bif (g z).1 == 0 then (0 : Fin 2 → ℚ) else
      rationalNormalFromCenters
        (rationalEuclideanVectorDecode 2 (decodeFirst z.2))
        (rationalEuclideanVectorDecode 2 z.1.2)
        ((a z).1 - 1) ((g z).1 == 2)) :=
    Computable.cond (htEq 0) (Computable.const 0) hnorm
  have hc := (rationalEuclideanVectorCode_computable 2).comp hf'
  exact ((rationalConditionalNearbyCode_computable 2).comp ((hc.pair hu).pair hi)).of_eq
    (fun z => by simp [chordDirectionCode, a, f, g, Bool.cond_eq_ite])

private theorem chordGrid_fine (z : PlanePoint) (b : ℕ) (hb : 1 ≤ b) :
    dist (rationalEuclideanPoint (realDyadicGrid z b)) z ≤ dyadicRadius (b - 1) := by
  have h := realDyadicGrid_dist_le z b
  have h₂ : Real.sqrt 2 ≤ 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith only [hsq, Real.sqrt_nonneg 2]
  have hrad : dyadicRadius (b - 1) = 2 * dyadicRadius b := by
    conv_rhs => rw [← Nat.sub_add_cancel hb]
    simp [dyadicRadius, pow_succ]
    ring
  rw [hrad]
  exact h.trans (mul_le_mul_of_nonneg_right h₂ (dyadicRadius_pos _).le)

private theorem chordParameter_log_bound (N b s t i : ℕ)
    (hs : s ≤ b) (ht : t ≤ 2) (hi : i < N) :
    Real.logb 2 (((Nat.pair b (Nat.pair s (Nat.pair t i))) : ℝ) + 2) ≤
      4 * Real.logb 2 ((b : ℝ) + 2) +
        4 * Real.logb 2 (((N : ℝ) + 6)^2) := by
  let D := (N + 3)^2 + 2
  have htI : max t i + 1 ≤ N + 3 := by omega
  have hii : Nat.pair t i < (N + 3)^2 :=
    (Nat.pair_lt_max_add_one_sq t i).trans_le (Nat.pow_le_pow_left htI _)
  have hm : max s (Nat.pair t i) + 1 ≤ b + D := by dsimp [D]; omega
  have hsI : Nat.pair s (Nat.pair t i) < (b + D)^2 :=
    (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left hm _)
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hbD : b + 1 ≤ b + D := by omega
  have hsq : b + 1 ≤ (b + D)^2 := by
    have hsq' : b + D ≤ (b + D)^2 := by
      nth_rw 1 [← Nat.pow_one (b + D)]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hmq : max b (Nat.pair s (Nat.pair t i)) + 1 ≤ (b + D)^2 := by omega
  have hlt : Nat.pair b (Nat.pair s (Nat.pair t i)) < ((b + D)^2)^2 :=
    (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left hmq _)
  have hlt' : ((Nat.pair b (Nat.pair s (Nat.pair t i))) : ℝ) + 2 ≤
      ((b : ℝ) + (D : ℝ) + 1)^4 := by
    have hh : ((Nat.pair b (Nat.pair s (Nat.pair t i))) : ℝ) + 1 ≤
        (((b : ℝ) + (D : ℝ))^2)^2 := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hb' : 1 ≤ (b : ℝ) + (D : ℝ) := by
      have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast hD
      linarith [Nat.cast_nonneg (α := ℝ) b]
    nlinarith only [hh, hb', sq_nonneg ((b : ℝ) + (D : ℝ)),
      mul_nonneg (show 0 ≤ ((b : ℝ) + (D : ℝ))^3 from by positivity)
        (show (0 : ℝ) ≤ 4 by norm_num)]
  have hbd : (b : ℝ) + (D : ℝ) + 1 ≤ ((b : ℝ) + 2) * ((N : ℝ) + 6)^2 := by
    dsimp [D]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) N,
      sq_nonneg (N : ℝ), mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg (N : ℝ)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) N)]
  have hp := pow_le_pow_left₀ (show 0 ≤ (b : ℝ) + (D : ℝ) + 1 by positivity) hbd 4
  have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
    (show 0 < ((Nat.pair b (Nat.pair s (Nat.pair t i))) : ℝ) + 2 by positivity)
    (hlt'.trans hp)
  rw [Real.logb_pow, Real.logb_mul (by positivity : ((b : ℝ) + 2) ≠ 0)
    (by positivity : ((N : ℝ) + 6)^2 ≠ 0)] at hlog
  simpa only [Nat.cast_ofNat, mul_add] using hlog

/-- The signed normal computed from the two fine grids yields the
radial grid of the remaining precision, with logarithmic uniform
conditional overhead in the scale. The cap advice is untouched. -/
theorem pinnedDistanceChordDirectionFromFineGrid
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : PlanePoint) (b s : ℕ) (σ : BitString),
      w ≠ y → dist x w = dist x y → s ≤ b → b - s ≤ s →
      dyadicRadius s ≤ dist w y → dist w y < 2 * dyadicRadius s →
      (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedRadialDirection x y) y (b - s) b σ : ℝ) ≤
      (oraclePrefixComplexityNat A
        (rationalEuclideanVectorCode 2 (realDyadicGrid w b))
        (pairCode (rationalEuclideanVectorCode 2 (realDyadicGrid y b)) σ) : ℝ) +
        C * Real.logb 2 ((b : ℝ) + 2) + C := by
  let e := pinnedRadialDirection x y
  obtain ⟨M, hM⟩ := exists_nat_gt (64 + 4 / dist x y + 16)
  obtain ⟨N, hN⟩ := pinnedDistanceGridOffset M
  obtain ⟨CC, hCC, hC⟩ := oracle_output_parameter_condition_map_le A
    chordDirectionCode chordDirectionCode_computable
  obtain ⟨CG, hG⟩ := advisedConditionalPrecisionComplexity_gridCode_equiv
    2 2 (by decide) (by decide) A
  let L₀ := Real.logb 2 (((N : ℝ) + 6)^2)
  have hL₀ : 0 ≤ L₀ := by
    apply Real.logb_nonneg (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg (N : ℝ)]
  let C := 8 + 8 * L₀ + CC + |CG|
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro w b s σ hwy heq hs hus hl hh
  let U := rationalEuclideanVectorCode 2 (realDyadicGrid w b)
  let Q := rationalEuclideanVectorCode 2 (realDyadicGrid y b)
  let E := rationalEuclideanVectorCode 2 (realDyadicGrid e (b - s))
  have hM' : 64 + 4 / dist x y ≤ (M : ℝ) := by linarith only [hM]
  have hM₁₆ : 16 ≤ (M : ℝ) := by
    linarith only [hM, div_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (dist_nonneg (x := x) (y := y))]
  have hpar : ∃ t i : ℕ, t ≤ 2 ∧ i < N ∧
      chordDirectionCode (Nat.pair b (Nat.pair s (Nat.pair t i))) U (pairCode Q σ) = E := by
    by_cases hsmall : b - s < 4
    · have hb : (16 : ℝ) * dyadicRadius (b - s) ≥ 1 := by
        have h := dyadicRadius_antitone (show b - s ≤ 4 by omega)
        have hconst : dyadicRadius 4 = (1 : ℝ) / 16 := by norm_num [dyadicRadius]
        rw [hconst] at h
        linarith only [h]
      have hzero : dist (rationalEuclideanPoint (0 : Fin 2 → ℚ)) e ≤
          (M : ℝ) * dyadicRadius (b - s) := by
        have hh : rationalEuclideanPoint (0 : Fin 2 → ℚ) = 0 := by ext j; simp
        rw [hh, dist_zero_left, show ‖e‖ = 1 from pinnedRadialDirection_unit x y hxy]
        exact hb.trans (mul_le_mul_of_nonneg_right hM₁₆ (dyadicRadius_pos _).le)
      obtain ⟨i, hi, hcode⟩ := hN e 0 (b - s) hzero
      exact ⟨0, i, by omega, hi, by simpa [chordDirectionCode, E] using hcode⟩
    · have hb : 1 ≤ b := by omega
      have hs₀ : 1 ≤ s := by omega
      have hsy : dyadicRadius (s - 1) = 2 * dyadicRadius s := by
        conv_rhs => rw [← Nat.sub_add_cancel hs₀]
        simp [dyadicRadius, pow_succ]
        ring
      have hhigh : dist y w < dyadicRadius (s - 1) := by simpa [hsy, dist_comm y w] using hh
      have hlow : dyadicRadius s ≤ dist y w := by simpa [dist_comm y w] using hl
      obtain ⟨sign, hsign⟩ := pinnedRadialDirection_from_comparable_chord_centers
        x y w hxy hwy.symm heq.symm (realDyadicGrid y b) (realDyadicGrid w b)
        (b - 1) s hs₀ (by omega) (by omega) hlow hhigh
        (chordGrid_fine y b hb) (chordGrid_fine w b hb)
      let p := rationalNormalFromCenters (realDyadicGrid y b) (realDyadicGrid w b) (b - 1) sign
      have hbsub : (b - s - 1) + 1 = b - s := by omega
      have hstep : dyadicRadius (b - 1 - s) = 2 * dyadicRadius (b - s) := by
        have hi : b - 1 - s = b - s - 1 := by omega
        rw [hi]
        conv_rhs => rw [← hbsub]
        simp [dyadicRadius, pow_succ]
        ring
      have hdist : dist (rationalEuclideanPoint p) e ≤ (M : ℝ) * dyadicRadius (b - s) := by
        rw [dist_eq_norm]
        change ‖rationalEuclideanPoint p - e‖ ≤ _
        exact (show ‖rationalEuclideanPoint p - e‖ ≤
          (32 + 2 / dist x y) * dyadicRadius (b - 1 - s) from hsign).trans
          (by
            rw [hstep, ← mul_assoc]
            apply mul_le_mul_of_nonneg_right
            · calc
                _ = 64 + 4 / dist x y := by ring
                _ ≤ _ := hM'
            · exact (dyadicRadius_pos _).le)
      obtain ⟨i, hi, hcode⟩ := hN e p (b - s) hdist
      cases sign
      · refine ⟨1, i, by omega, hi, ?_⟩
        simp only [chordDirectionCode, Nat.unpair_pair, U, Q, decodeFirst_pairCode,
          rationalEuclideanVectorDecode_code]
        exact hcode
      · refine ⟨2, i, by omega, hi, ?_⟩
        simp only [chordDirectionCode, Nat.unpair_pair, U, Q, decodeFirst_pairCode,
          rationalEuclideanVectorDecode_code]
        exact hcode
  obtain ⟨t, i, ht, hi, hf⟩ := hpar
  have hcode := hC (Nat.pair b (Nat.pair s (Nat.pair t i))) U (pairCode Q σ)
  rw [hf] at hcode
  have hlog := chordParameter_log_bound N b s t i hs ht hi
  let L := Real.logb 2 ((b : ℝ) + 2)
  have hLn : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) b])
  let K := (oraclePrefixComplexityNat A U (pairCode Q σ) : ℝ)
  let KE := (oraclePrefixComplexityNat A E (pairCode Q σ) : ℝ)
  let P := (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e y (b - s) b σ : ℝ)
  have hEg : P ≤ KE + CG * L + CG := by
    simpa only [max_eq_right (Nat.sub_le _ _), P, KE, E, Q, L] using (hG σ e y (b - s) b).1
  have hc₀ : KE ≤ K + 8 * L + 8 * L₀ + CC := by
    change KE ≤ K + 2 * Real.logb 2 (((Nat.pair b (Nat.pair s (Nat.pair t i))) : ℝ) + 2) + CC at hcode
    change _ ≤ 4 * L + 4 * L₀ at hlog
    linarith only [hcode, hlog]
  have hcg := mul_le_mul_of_nonneg_right (le_abs_self CG) hLn
  have hcoef : (8 + |CG|) * L ≤ C * L :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hL₀, hCC]) hLn
  change P ≤ K + C * L + C
  dsimp only [C] at hcoef ⊢
  nlinarith only [hEg, hc₀, hcg, hcoef, le_abs_self CG]

end

end Kolmogorov.PointToSet
