/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.FiniteState.OutputMass
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

/-!
# Rational output potentials for information-lossless transducers

A finite truncation of the weighted output masses gives a positive rational potential.
For every rational multiplier greater than one, a sufficiently long truncation satisfies
the one-step potential inequality at every state reachable from the initial state.
This is the potential construction in the compressor-to-gale argument of
Dai–Lathrop–Lutz–Mayordomo (2004), Section 7.
-/

namespace Kolmogorov.Gale.FiniteStateTransducer

open scoped BigOperators

/-- The total inverse-power-of-two output mass of all input words of length j
started from state q. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
def outputMass {k : ℕ} (C : FiniteStateTransducer k)
    (q : Fin k) (j : ℕ) : ℚ :=
  ∑ w : Fin j → Bool,
    (1 / 2 : ℚ) ^ (outputFrom C q (List.ofFn w)).length

/-- The output mass of the empty input word is one.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem outputMass_zero {k : ℕ} (C : FiniteStateTransducer k) (q : Fin k) :
    outputMass C q 0 = 1 := by
  simp [outputMass, outputFrom]

/-- Output mass factors through the first input bit.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem outputMass_succ {k : ℕ} (C : FiniteStateTransducer k)
    (q : Fin k) (j : ℕ) :
    outputMass C q (j + 1) =
      ∑ b : Bool,
        (1 / 2 : ℚ) ^ (C.emit q b).length *
          outputMass C (C.next q b) j := by
  let e : (Bool × (Fin j → Bool)) ≃ (Fin (j + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (j + 1) => Bool)
  calc
    (∑ w : Fin (j + 1) → Bool,
        (1 / 2 : ℚ) ^ (outputFrom C q (List.ofFn w)).length)
        =
      ∑ p : Bool × (Fin j → Bool),
        (1 / 2 : ℚ) ^ (outputFrom C q (List.ofFn (e p))).length := by
          symm
          exact Fintype.sum_equiv e
            (fun p => (1 / 2 : ℚ) ^
              (outputFrom C q (List.ofFn (e p))).length)
            (fun w => (1 / 2 : ℚ) ^
              (outputFrom C q (List.ofFn w)).length)
            (by intro p; rfl)
    _ = ∑ b : Bool, ∑ w : Fin j → Bool,
          (1 / 2 : ℚ) ^
            (outputFrom C q (List.ofFn (e (b, w)))).length := by
          rw [Fintype.sum_prod_type]
    _ = ∑ b : Bool, ∑ w : Fin j → Bool,
          (1 / 2 : ℚ) ^ (outputFrom C q (b :: List.ofFn w)).length := by
          simp [e, Fin.consEquiv]
    _ = ∑ b : Bool, ∑ w : Fin j → Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            (1 / 2 : ℚ) ^
              (outputFrom C (C.next q b) (List.ofFn w)).length := by
          simp only [outputFrom, List.length_append, pow_add]
    _ = ∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            outputMass C (C.next q b) j := by
          simp_rw [← Finset.mul_sum]
          simp [outputMass]

/-- Every output mass is nonnegative.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
private theorem outputMass_nonneg {k : ℕ}
    (C : FiniteStateTransducer k) (q : Fin k) (j : ℕ) :
    0 ≤ outputMass C q j := by
  unfold outputMass
  apply Finset.sum_nonneg
  intro w hw
  exact pow_nonneg (by norm_num : (0 : ℚ) ≤ (1 / 2 : ℚ)) _

/-- The finite rational potential obtained by truncating the weighted output masses.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
def potential {k : ℕ} (C : FiniteStateTransducer k)
    (γ : ℚ) (N : ℕ) (q : Fin k) : ℚ :=
  ∑ j ∈ Finset.range (N + 1), γ⁻¹ ^ j * outputMass C q j

/-- Every positive-multiplier output potential is at least one.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem one_le_potential {k : ℕ} (C : FiniteStateTransducer k)
    (γ : ℚ) (hγ : 0 < γ) (N : ℕ) (q : Fin k) :
    1 ≤ potential C γ N q := by
  unfold potential
  calc
    1 = γ⁻¹ ^ 0 * outputMass C q 0 := by simp [outputMass_zero]
    _ ≤ ∑ j ∈ Finset.range (N + 1), γ⁻¹ ^ j * outputMass C q j :=
      Finset.single_le_sum
        (fun j hj =>
          mul_nonneg
            (pow_nonneg (le_of_lt (inv_pos.mpr hγ)) _)
            (outputMass_nonneg C q j))
        (by simp)

/-- The shifted sum of output masses telescopes to the potential and its terminal mass.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
private theorem weighted_output_mass_sum_identity {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (N : ℕ)
    (q : Fin k) (hγ : γ ≠ 0) :
    (∑ j ∈ Finset.range (N + 1),
        γ⁻¹ ^ j * outputMass C q (j + 1)) =
      γ * (potential C γ N q - 1) +
        γ⁻¹ ^ N * outputMass C q (N + 1) := by
  induction N with
  | zero =>
      simp [potential, outputMass_zero]
  | succ N ih =>
      have hpot :
          potential C γ (N + 1) q =
            potential C γ N q +
              γ⁻¹ ^ (N + 1) * outputMass C q (N + 1) := by
        simp only [potential, Finset.sum_range_succ]
      have hpow : γ * γ⁻¹ ^ (N + 1) = γ⁻¹ ^ N := by
        rw [pow_succ]
        calc
          γ * (γ⁻¹ ^ N * γ⁻¹) =
              γ⁻¹ ^ N * (γ * γ⁻¹) := by ring
          _ = γ⁻¹ ^ N := by simp [hγ]
      calc
        (∑ j ∈ Finset.range (N + 1 + 1),
            γ⁻¹ ^ j * outputMass C q (j + 1)) =
          (∑ j ∈ Finset.range (N + 1),
            γ⁻¹ ^ j * outputMass C q (j + 1)) +
            γ⁻¹ ^ (N + 1) * outputMass C q (N + 1 + 1) := by
              rw [Finset.sum_range_succ]
        _ =
          γ * (potential C γ N q - 1) +
            γ⁻¹ ^ N * outputMass C q (N + 1) +
            γ⁻¹ ^ (N + 1) * outputMass C q (N + 1 + 1) := by
              rw [ih]
        _ =
          γ * (potential C γ N q +
              γ⁻¹ ^ (N + 1) * outputMass C q (N + 1) - 1) +
            γ⁻¹ ^ (N + 1) * outputMass C q (N + 1 + 1) := by
              rw [← hpow]
              ring
        _ =
          γ * (potential C γ (N + 1) q - 1) +
            γ⁻¹ ^ (N + 1) * outputMass C q (N + 1 + 1) := by
              rw [← hpot]

/-- The one-step output-weighted potential is the potential minus its initial
mass, multiplied by γ, plus the terminal output-mass term.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem potential_step_identity {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (N : ℕ)
    (q : Fin k) (hγ : γ ≠ 0) :
    (∑ b : Bool,
        (1 / 2 : ℚ) ^ (C.emit q b).length *
          potential C γ N (C.next q b)) =
      γ * (potential C γ N q - 1) +
        γ⁻¹ ^ N * outputMass C q (N + 1) := by
  have hsum :
      (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            potential C γ N (C.next q b)) =
        ∑ j ∈ Finset.range (N + 1),
          γ⁻¹ ^ j * outputMass C q (j + 1) := by
    calc
      _ =
          (∑ j ∈ Finset.range (N + 1),
            (1 / 2 : ℚ) ^ (C.emit q true).length *
              (γ⁻¹ ^ j * outputMass C (C.next q true) j)) +
          (∑ j ∈ Finset.range (N + 1),
            (1 / 2 : ℚ) ^ (C.emit q false).length *
              (γ⁻¹ ^ j * outputMass C (C.next q false) j)) := by
            rw [Fintype.sum_bool]
            simp only [potential, Finset.mul_sum]
      _ =
          ∑ j ∈ Finset.range (N + 1),
            ((1 / 2 : ℚ) ^ (C.emit q true).length *
                (γ⁻¹ ^ j * outputMass C (C.next q true) j) +
              (1 / 2 : ℚ) ^ (C.emit q false).length *
                (γ⁻¹ ^ j * outputMass C (C.next q false) j)) := by
            rw [← Finset.sum_add_distrib]
      _ =
          ∑ j ∈ Finset.range (N + 1),
            γ⁻¹ ^ j *
              ((1 / 2 : ℚ) ^ (C.emit q true).length *
                  outputMass C (C.next q true) j +
                (1 / 2 : ℚ) ^ (C.emit q false).length *
                  outputMass C (C.next q false) j) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ =
          ∑ j ∈ Finset.range (N + 1),
            γ⁻¹ ^ j *
              (∑ b : Bool,
                (1 / 2 : ℚ) ^ (C.emit q b).length *
                  outputMass C (C.next q b) j) := by
            apply Finset.sum_congr rfl
            intro j hj
            simp only [Fintype.sum_bool]
      _ =
          ∑ j ∈ Finset.range (N + 1),
            γ⁻¹ ^ j * outputMass C q (j + 1) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [← outputMass_succ]
  calc
    _ = ∑ j ∈ Finset.range (N + 1),
          γ⁻¹ ^ j * outputMass C q (j + 1) := hsum
    _ = γ * (potential C γ N q - 1) +
          γ⁻¹ ^ N * outputMass C q (N + 1) :=
      weighted_output_mass_sum_identity C γ N q hγ

/-- The rational output mass is bounded by the real output-mass estimate
for every state reachable from the initial state.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
private theorem outputMass_real_le {k : ℕ}
    (C : FiniteStateTransducer k) (hC : IsInformationLossless C)
    (p : BitString) (q : Fin k)
    (hp : runFrom C C.initial p = q)
    (L n : ℕ) (hL : ∀ q b, (C.emit q b).length ≤ L) :
    (outputMass C q n : ℝ) ≤
      (k : ℝ) * ((L * n : ℝ) + 1) := by
  have h := Kolmogorov.Gale.finiteStateOutputMass_le C hC p q hp L n hL
  unfold outputMass
  push_cast
  exact h

/-- For a rational multiplier greater than one, a sufficiently large power
dominates every fixed linear function. This is the elementary growth estimate
used in the potential construction of Dai–Lathrop–Lutz–Mayordomo (2004),
Section 7. -/
private theorem exists_linear_le_pow
    (γ : ℚ) (hγ : 1 < γ) (a b : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ((a * n + b : ℕ) : ℚ) ≤ γ ^ n := by
  let δ : ℚ := γ - 1
  let d : ℚ := 2 * (a : ℚ) + b
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hd : 0 ≤ d := by
    dsimp [d]
    positivity
  have hδ2 : 0 < δ ^ 2 := by positivity
  obtain ⟨t, ht⟩ := exists_nat_gt (d / δ ^ 2)
  have htD : d < (t : ℚ) * δ ^ 2 :=
    (div_lt_iff₀ hδ2).mp ht
  have htpos : 0 < t := by
    have hnonneg : 0 ≤ d / δ ^ 2 := div_nonneg hd hδ2.le
    exact_mod_cast (lt_of_le_of_lt hnonneg ht)
  have htQ : (1 : ℚ) ≤ (t : ℚ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr htpos)
  have hbern : 1 + (t : ℚ) * δ ≤ γ ^ t := by
    calc
      1 + (t : ℚ) * δ ≤ (1 + δ) ^ t :=
        one_add_mul_le_pow (a := δ) (by linarith [hδ]) t
      _ = γ ^ t := by
        congr 1
        dsimp [δ]
        ring
  have hbernSq : (1 + (t : ℚ) * δ) ^ 2 ≤ γ ^ (2 * t) := by
    calc
      (1 + (t : ℚ) * δ) ^ 2 ≤ (γ ^ t) ^ 2 :=
        pow_le_pow_left₀
          (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg t) hδ.le)) hbern 2
      _ = γ ^ (t * 2) := by rw [← pow_mul]
      _ = γ ^ (2 * t) := by congr 1; omega
  have htposQ : 0 < (t : ℚ) := by exact_mod_cast htpos
  have hprod : d * (t : ℚ) < ((t : ℚ) * δ ^ 2) * (t : ℚ) :=
    mul_lt_mul_of_pos_right htD htposQ
  have htδ : 0 ≤ (t : ℚ) * δ :=
    mul_nonneg (Nat.cast_nonneg t) hδ.le
  have hquad : d * (t : ℚ) ≤ (1 + (t : ℚ) * δ) ^ 2 := by
    nlinarith [hprod, htδ]
  have hlin :
      (a : ℚ) * (2 * (t : ℚ)) + (b : ℚ) ≤ d * (t : ℚ) := by
    dsimp [d]
    have hb0 : 0 ≤ (b : ℚ) := Nat.cast_nonneg _
    have htm : 0 ≤ (t : ℚ) - 1 := sub_nonneg.mpr htQ
    nlinarith [mul_nonneg hb0 htm]
  have hfinal :
      (a : ℚ) * (2 * (t : ℚ)) + (b : ℚ) ≤ γ ^ (2 * t) :=
    hlin.trans (hquad.trans hbernSq)
  refine ⟨2 * t, by omega, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hfinal

private theorem exists_emit_length_bound {k : ℕ} (C : FiniteStateTransducer k) :
    ∃ L : ℕ, ∀ q b, (C.emit q b).length ≤ L :=
  ⟨(Finset.univ : Finset (Fin k × Bool)).sup
      (fun z : Fin k × Bool => (C.emit z.1 z.2).length),
    fun q b => Finset.le_sup
      (f := fun z : Fin k × Bool => (C.emit z.1 z.2).length)
      (Finset.mem_univ (q, b))⟩

private theorem inv_pow_mul_pow_succ (γ : ℚ) (hγ0 : γ ≠ 0) (N : ℕ) :
    γ⁻¹ ^ N * γ ^ (N + 1) = γ := by
  rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ0, one_pow, one_mul]

private theorem polynomial_le_pow_real (γ : ℚ) (k L n : ℕ)
    (hnpoly : (((k * L) * n + k : ℕ) : ℚ) ≤ γ ^ n) :
    (k : ℝ) * ((L : ℝ) * (n : ℝ) + 1) ≤ (γ : ℝ) ^ n := by
  have h := (Rat.cast_le (K := ℝ)).mpr hnpoly
  rw [Rat.cast_natCast, Rat.cast_pow] at h
  have he : (((k * L) * n + k : ℕ) : ℝ) = (k : ℝ) * ((L : ℝ) * (n : ℝ) + 1) := by
    push_cast
    ring
  rw [he] at h
  exact h

private theorem outputMass_le_pow {k : ℕ}
    (C : FiniteStateTransducer k) (hC : IsInformationLossless C)
    (p : BitString) (q : Fin k) (hp : runFrom C C.initial p = q)
    (L : ℕ) (hL : ∀ q b, (C.emit q b).length ≤ L) (γ : ℚ) (n : ℕ)
    (hpoly : (k : ℝ) * ((L : ℝ) * (n : ℝ) + 1) ≤ (γ : ℝ) ^ n) :
    outputMass C q n ≤ γ ^ n := by
  have hmassReal := outputMass_real_le C hC p q hp L n hL
  have hR : ((outputMass C q n : ℚ) : ℝ) ≤ ((γ ^ n : ℚ) : ℝ) := by
    rw [Rat.cast_pow]
    exact hmassReal.trans hpoly
  exact Rat.cast_le.mp hR

/-- A single truncation length makes the one-step potential inequality hold
at every state reachable from the initial state.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem exists_potential_step {k : ℕ}
    (C : FiniteStateTransducer k)
    (hC : IsInformationLossless C)
    (γ : ℚ) (hγ : 1 < γ) :
    ∃ N : ℕ, ∀ (p : BitString) (q : Fin k),
      runFrom C C.initial p = q →
        (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            potential C γ N (C.next q b)) ≤
          γ * potential C γ N q := by
  obtain ⟨L, hL⟩ := exists_emit_length_bound C
  obtain ⟨n, hnpos, hnpoly⟩ := exists_linear_le_pow γ hγ (k * L) k
  have hpoly := polynomial_le_pow_real γ k L n hnpoly
  have hγ0 : γ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hγ)
  have hγnn : 0 ≤ γ⁻¹ := inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hγ))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N + 1 = n := ⟨n - 1, by omega⟩
  subst hN
  refine ⟨N, ?_⟩
  intro p q hp
  have hmass := outputMass_le_pow C hC p q hp L hL γ (N + 1) hpoly
  have htail : γ⁻¹ ^ N * outputMass C q (N + 1) ≤ γ := by
    calc
      γ⁻¹ ^ N * outputMass C q (N + 1) ≤ γ⁻¹ ^ N * γ ^ (N + 1) :=
        mul_le_mul_of_nonneg_left hmass (pow_nonneg hγnn N)
      _ = γ := inv_pow_mul_pow_succ γ hγ0 N
  rw [potential_step_identity C γ N q hγ0]
  linarith

/-- A transition from a reachable state remains reachable.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem reachable_next {k : ℕ}
    (C : FiniteStateTransducer k) (p : BitString) (q : Fin k)
    (b : Bool) (hp : runFrom C C.initial p = q) :
    runFrom C C.initial (p ++ [b]) = C.next q b := by
  rw [runFrom_append, hp]
  rfl

end Kolmogorov.Gale.FiniteStateTransducer
