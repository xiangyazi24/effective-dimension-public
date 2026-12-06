/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanEntropyGridSearch
import EffectiveDimension.Distance.FrostmanEntropyPolytope
import EffectiveDimension.Projections.StullPinnedLemma2

/-!
# Rounding all cuts of a finite Frostman distribution

Fiedler–Stull, arXiv:2309.11701, Lemma 39. Encoding the rounded cumulative
masses as digits makes every prefix interval accessible at the same grid
precision. The error in one marginal is independent of its number of leaves.
-/

namespace Kolmogorov.PointToSet

open Finset

/-- A bounded natural number encodes the simultaneously rounded cumulative
masses. Each prefix interval retains every cap which is a multiple of the grid
step, including cap zero. -/
theorem exists_frostmanCDF_grid_code {N Q : ℕ} (hQ : 0 < Q) (C : FrostmanCDFLevel N) :
    ∃ code < (Q + 1) ^ (4 ^ N + 1),
      let digit := fun i : ℕ => code / (Q + 1) ^ i % (Q + 1)
      digit 0 = 0 ∧ digit (4 ^ N) = Q ∧
      (∀ i j : Fin (4 ^ N + 1), i ≤ j → digit i ≤ digit j) ∧
      ∀ k (hk : k ≤ N) (i : Fin (4 ^ k)),
        let l := frostmanCDFCut hk i.castSucc
        let h := frostmanCDFCut hk i.succ
        let m := frostmanCDFMass (frostmanCDFPrefix hk C) i
        let d : ℤ := (digit h : ℤ) - (digit l : ℤ)
        |(d : ℝ) / Q - m| < (Q : ℝ)⁻¹ ∧
          ∀ c : ℤ, (Q : ℝ) * m ≤ (c : ℝ) → d ≤ c := by
  let f (i : Fin (4 ^ N + 1)) := ⌊(Q : ℝ) * frostmanCDFEval C i⌋
  have hf (i) : 0 ≤ f i := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (C.1 i).2.1)
  have hfQ (i) : f i ≤ Q := by
    have h := Int.floor_mono (mul_le_mul_of_nonneg_left (C.1 i).2.2 (Nat.cast_nonneg (α := ℝ) Q))
    simpa [f, frostmanCDFEval] using h
  let L := List.ofFn (fun i => (f i).toNat)
  have hL : ∀ a ∈ L, a < Q + 1 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have := hfQ i
    omega
  let code := Nat.ofDigits (Q + 1) L
  have hc : code < (Q + 1) ^ (4 ^ N + 1) := by
    simpa [code, L] using Nat.ofDigits_lt_base_pow_length (b := Q + 1) (by omega) hL
  let digit := fun i : ℕ => code / (Q + 1) ^ i % (Q + 1)
  have hd (i : Fin (4 ^ N + 1)) : digit i.val = (f i).toNat := by
    dsimp [digit, code]
    rw [ofDigits_div_pow_mod (by omega) L hL]
    have hlen : i.val < L.length := by
      simp only [L, List.length_ofFn]
      exact i.isLt
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [L, List.getElem_ofFn, Fin.eta]
  have hdZ (i : Fin (4 ^ N + 1)) : (digit i.val : ℤ) = f i := by
    rw [hd, Int.toNat_of_nonneg (hf i)]
  refine ⟨code, hc, ?_, ?_, ?_, ?_⟩
  · change digit 0 = 0
    simpa [f] using hd (0 : Fin (4 ^ N + 1))
  · change digit (4 ^ N) = Q
    simpa [f] using hd (Fin.last (4 ^ N))
  · intro i j hij
    have h := Int.floor_mono (mul_le_mul_of_nonneg_left (frostmanCDFEval_mono C hij)
      (Nat.cast_nonneg (α := ℝ) Q))
    change digit i ≤ digit j
    rw [hd, hd]
    exact Int.toNat_le_toNat h
  · intro k hk i
    let l := frostmanCDFCut hk i.castSucc
    let h := frostmanCDFCut hk i.succ
    have hlh : l ≤ h := by
      change i.val * 4 ^ (N - k) ≤ (i.val + 1) * 4 ^ (N - k)
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have ha := cumulative_mass_floor_difference (frostmanCDFEval_mono C hlh) hQ
    change |(((digit h : ℤ) - (digit l : ℤ) : ℤ) : ℝ) / Q -
        (frostmanCDFEval C h - frostmanCDFEval C l)| < (Q : ℝ)⁻¹ ∧ _
    rw [hdZ, hdZ]
    exact ha.2

/-- An exact feasible CDF gives an accepted code whenever the grid clears
the cap denominators. At every level the coordinate error is below one step. -/
theorem exists_frostmanGridAccept_of_feasible {N Q : ℕ} (hQ : 0 < Q)
    (cap : ℕ × ℕ → ℚ) (C : FrostmanCDFLevel N)
    (hc : FrostmanCDFFeasible (fun k i => cap (k, i.val)) C)
    (hden : ∀ k ≤ N, ∀ i < 4^k, ∃ z : ℤ, (Q : ℚ) * cap (k,i) = z) :
    ∃ c < frostmanGridCodeBound N Q, frostmanGridAccept cap N Q c = true ∧
      ∀ k (hk : k ≤ N) (i : Fin (4^k)),
        |(frostmanGridMass N Q c k i : ℝ) - frostmanCDFMass (frostmanCDFPrefix hk C) i| <
          (Q : ℝ)⁻¹ := by
  obtain ⟨c, hbound, hz, he, hm, hh⟩ := exists_frostmanCDF_grid_code hQ C
  let d := frostmanGridDigit Q c
  have hdiff (k : ℕ) (hk : k ≤ N) (i : Fin (4^k)) :
      (frostmanGridMass N Q c k i : ℝ) =
        (((d (frostmanCDFCut hk i.succ) : ℤ) - (d (frostmanCDFCut hk i.castSucc) : ℤ) : ℤ) : ℝ) / Q := by
    simp [d, frostmanGridMass, frostmanCDFCut]
  refine ⟨c, hbound, (frostmanGridAccept_spec _ _ _ _).2 ⟨hQ, hz, he, ?_⟩, ?_⟩
  · intro k hk i hi
    let a : Fin (4^k) := ⟨i,hi⟩
    let l := frostmanCDFCut hk a.castSucc
    let u := frostmanCDFCut hk a.succ
    have hlu : l ≤ u := Nat.mul_le_mul_right _ (Nat.le_succ i)
    have hd : d l ≤ d u := hm l u hlu
    obtain ⟨z,hz'⟩ := hden k hk i hi
    have hzR : (Q : ℝ) * (cap (k,i) : ℝ) = z := by exact_mod_cast hz'
    have hle : (Q : ℝ) * frostmanCDFMass (frostmanCDFPrefix hk C) a ≤ z :=
      (mul_le_mul_of_nonneg_left (hc k hk a) (Nat.cast_nonneg _)).trans_eq hzR
    have hle' : (d u : ℤ) - (d l : ℤ) ≤ z := (hh k hk a).2 z hle
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hmass : 0 ≤ (frostmanGridMass N Q c k a : ℝ) := by
      rw [hdiff k hk a, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      apply div_nonneg _ hQR.le
      exact sub_nonneg.mpr (by exact_mod_cast hd)
    have hcap : (frostmanGridMass N Q c k a : ℝ) ≤ (cap (k,i) : ℝ) := by
      rw [hdiff k hk a, div_le_iff₀ hQR, mul_comm, hzR]
      exact_mod_cast hle'
    exact ⟨by exact_mod_cast hmass, by exact_mod_cast hcap⟩
  · intro k hk i
    rw [hdiff k hk i]
    exact (hh k hk i).1

end Kolmogorov.PointToSet
