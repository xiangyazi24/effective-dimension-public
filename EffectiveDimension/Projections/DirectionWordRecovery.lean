/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionWordDecoder
import EffectiveDimension.Projections.AnnularDirectionRecovery

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped BigOperators

/-- Finite endpoint and retained-direction words suffice for approximate
decoding of the omitted pair. The original retained rationals need not be
in [-1,1]; the decoder clips them without worsening their accuracy. -/
theorem annular_direction_word_recovery {n : ℕ} (hn : 0 < n)
    (e : EuclideanSpace ℝ (Fin n)) (hne : ∀ k, e k ≠ 0)
    (heu : ∑ k, (e k)^2 = 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (w z : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
        t ≤ r → inner ℝ (w-z) e = 0 → (2 : ℝ)^(-(t : ℤ)) ≤ ‖w-z‖ →
        (2 : ℝ)^(-((r-t : ℕ) : ℤ)) ≤ ε₀ →
        ∃ i j : Fin n, i ≠ j ∧
        ∀ (w' z' e' : Fin n → ℚ),
          ‖rationalEuclideanVector w'-w‖ ≤ (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) →
          ‖rationalEuclideanVector z'-z‖ ≤ (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) →
          (∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ (2 : ℝ)^(-((r-t : ℕ) : ℤ))) →
          ∃ positive : Bool,
            let input := directionDecoderInput (rationalEuclideanVectorCode n w')
              (rationalEuclideanVectorCode n z') (rationalEuclideanVectorCode n e') r (r-t)
            let out := rationalEuclideanVectorDecode 2 (directionWordDecoder i j positive input)
            |e i-(out 0 : ℝ)| ≤ C*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) ∧
            |e j-(out 1 : ℝ)| ≤ C*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) := by
  obtain ⟨ε₀,C,hε₀,hC,hrec⟩ := annular_direction_recovery hn e hne heu
  refine ⟨ε₀,C,hε₀,hC,?_⟩
  intro w z t r htr horth hsep hu
  obtain ⟨i,j,hij,hp⟩ := hrec w z t r htr horth hsep hu
  refine ⟨i,j,hij,?_⟩
  intro w' z' e' hw hz he'
  have hunit (k : Fin n) : |e k| ≤ 1 := by
    have h := Finset.single_le_sum (f := fun l => (e l)^2)
      (fun l _ => sq_nonneg (e l)) (Finset.mem_univ k)
    rw [heu, ← sq_abs] at h
    nlinarith [abs_nonneg (e k)]
  obtain ⟨branch,hx,hy⟩ := hp w' z' (fun k => directionClip (e' k)) hw hz
    (fun k _ _ => directionClip_abs_le (e' k))
    (fun k hi hj => directionClip_error (e' k) (hunit k) (he' k hi hj))
  have heval := directionWordDecoder_code i j branch w' z' e' r (r-t)
  refine ⟨branch, ?_, ?_⟩
  · dsimp only at heval ⊢
    simpa only [heval, eq_self, ite_true] using hx
  · dsimp only at heval ⊢
    have H : (1 : Fin 2) ≠ 0 := by decide
    simpa only [heval, H, ite_false] using hy

/-- `annular_direction_word_recovery` for an arbitrary unit direction, with
constants depending only on `n`. -/
theorem annular_direction_word_recovery_general {n : ℕ} (hn : 0 < n) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (e : EuclideanSpace ℝ (Fin n)), (∑ k, (e k)^2) = 1 → ∀ (w z : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
        t ≤ r → inner ℝ (w-z) e = 0 → (2 : ℝ)^(-(t : ℤ)) ≤ ‖w-z‖ →
        (2 : ℝ)^(-((r-t : ℕ) : ℤ)) ≤ ε₀ →
        ∃ i j : Fin n, i ≠ j ∧
        ∀ (w' z' e' : Fin n → ℚ),
          ‖rationalEuclideanVector w'-w‖ ≤ (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) →
          ‖rationalEuclideanVector z'-z‖ ≤ (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) →
          (∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ (2 : ℝ)^(-((r-t : ℕ) : ℤ))) →
          ∃ positive : Bool,
            let input := directionDecoderInput (rationalEuclideanVectorCode n w')
              (rationalEuclideanVectorCode n z') (rationalEuclideanVectorCode n e') r (r-t)
            let out := rationalEuclideanVectorDecode 2 (directionWordDecoder i j positive input)
            |e i-(out 0 : ℝ)| ≤ C*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) ∧
            |e j-(out 1 : ℝ)| ≤ C*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) := by
  obtain ⟨ε₀,C,hε₀,hC,hrec⟩ := annular_direction_recovery_general hn
  refine ⟨ε₀,C,hε₀,hC,?_⟩
  intro e heu w z t r htr horth hsep hu
  obtain ⟨i,j,hij,hp⟩ := hrec e heu w z t r htr horth hsep hu
  refine ⟨i,j,hij,?_⟩
  intro w' z' e' hw hz he'
  have hunit (k : Fin n) : |e k| ≤ 1 := by
    have h := Finset.single_le_sum (f := fun l => (e l)^2)
      (fun l _ => sq_nonneg (e l)) (Finset.mem_univ k)
    rw [heu, ← sq_abs] at h
    nlinarith [abs_nonneg (e k)]
  obtain ⟨branch,hx,hy⟩ := hp w' z' (fun k => directionClip (e' k)) hw hz
    (fun k _ _ => directionClip_abs_le (e' k))
    (fun k hi hj => directionClip_error (e' k) (hunit k) (he' k hi hj))
  have heval := directionWordDecoder_code i j branch w' z' e' r (r-t)
  refine ⟨branch, ?_, ?_⟩
  · dsimp only at heval ⊢
    simpa only [heval, eq_self, ite_true] using hx
  · dsimp only at heval ⊢
    have H : (1 : Fin 2) ≠ 0 := by decide
    simpa only [heval, H, ite_false] using hy


end Kolmogorov.PointToSet
