/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.FiniteState.Machines
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn


/-!
# Block probabilities of a finite-state gambler

The probabilities a finite-state gambler assigns to the words of a fixed length, started from
any state, sum to one (`sum_weightFrom_ofFn`, and its real-valued form); word probabilities
are at most one and multiply along concatenation from the reached state. These are the block
distributions coded by the compressors of the gale-to-compressor direction of
Dai–Lathrop–Lutz–Mayordomo (2004), Section 7.
-/

namespace Kolmogorov.Gale.FiniteStateGambler

/-- The recursive probability of a nonempty word factors through its first bit.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 3. -/
theorem weightFrom_cons {k : ℕ} (G : FiniteStateGambler k)
    (q : Fin k) (b : Bool) (w : BitString) :
    weightFrom G q (b :: w) =
      weightBit G q b * weightFrom G (G.next q b) w := rfl

/-- Each one-bit probability of a finite-state gambler is at most one.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 3. -/
theorem weightBit_le_one {k : ℕ} (G : FiniteStateGambler k)
    (q : Fin k) (b : Bool) :
    weightBit G q b ≤ 1 := by
  have hbet0 : 0 ≤ (G.bet q : ℝ) := by
    exact_mod_cast G.bet_nonneg q
  have hbet1 : (G.bet q : ℝ) ≤ 1 := by
    exact_mod_cast G.bet_le_one q
  cases b with
  | false =>
      change ENNReal.ofReal (1 - (G.bet q : ℝ)) ≤ 1
      calc
        ENNReal.ofReal (1 - (G.bet q : ℝ))
            ≤ ENNReal.ofReal 1 :=
              ENNReal.ofReal_le_ofReal (by linarith)
        _ = 1 := by simp
  | true =>
      change ENNReal.ofReal (G.bet q : ℝ) ≤ 1
      calc
        ENNReal.ofReal (G.bet q : ℝ)
            ≤ ENNReal.ofReal 1 :=
              ENNReal.ofReal_le_ofReal hbet1
        _ = 1 := by simp

/-- Every finite word has probability at most one from every gambler state.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 3. -/
theorem weightFrom_le_one {k : ℕ} (G : FiniteStateGambler k)
    (q : Fin k) (w : BitString) :
    weightFrom G q w ≤ 1 := by
  induction w generalizing q with
  | nil =>
      simp [weightFrom]
  | cons b w ih =>
      rw [weightFrom_cons]
      calc
        weightBit G q b * weightFrom G (G.next q b) w
            ≤ weightBit G q b * 1 :=
              mul_le_mul_right (ih (G.next q b)) (weightBit G q b)
        _ ≤ 1 * 1 :=
              mul_le_mul_left (weightBit_le_one G q b) 1
        _ = 1 := by simp

/-- Every finite-word probability of a finite-state gambler is finite.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 3. -/
theorem weightFrom_ne_top {k : ℕ} (G : FiniteStateGambler k)
    (q : Fin k) (w : BitString) :
    weightFrom G q w ≠ ⊤ := by
  exact ne_of_lt
    (lt_of_le_of_lt (weightFrom_le_one G q w) (by norm_num))

/-- The probabilities of all words of a fixed length sum to one.
The induction separates the first bit from the remaining tuple using
Fin.consEquiv. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 3. -/
theorem sum_weightFrom_ofFn {k : ℕ} (G : FiniteStateGambler k)
    (q : Fin k) (n : ℕ) :
    ∑ w : Fin n → Bool, weightFrom G q (List.ofFn w) = 1 := by
  induction n generalizing q with
  | zero =>
      simp [weightFrom]
  | succ n ih =>
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
      calc
        (∑ w : Fin (n + 1) → Bool, weightFrom G q (List.ofFn w))
            = ∑ p : Bool × (Fin n → Bool),
                weightFrom G q (List.ofFn (e p)) := by
                  symm
                  exact Fintype.sum_equiv e
                    (fun p => weightFrom G q (List.ofFn (e p)))
                    (fun w => weightFrom G q (List.ofFn w))
                    (by intro p; rfl)
        _ = ∑ b : Bool, ∑ w : Fin n → Bool,
              weightFrom G q (List.ofFn (e (b, w))) := by
                rw [Fintype.sum_prod_type]
        _ = ∑ b : Bool, ∑ w : Fin n → Bool,
              weightFrom G q (b :: List.ofFn w) := by
                simp [e, Fin.consEquiv]
        _ = ∑ b : Bool, ∑ w : Fin n → Bool,
              weightBit G q b *
                weightFrom G (G.next q b) (List.ofFn w) := by
                simp only [weightFrom_cons]
        _ = ∑ b : Bool, weightBit G q b *
              (∑ w : Fin n → Bool,
                weightFrom G (G.next q b) (List.ofFn w)) := by
                simp_rw [← Finset.mul_sum]
        _ = ∑ b : Bool, weightBit G q b * 1 := by
                apply Finset.sum_congr rfl
                intro b hb
                rw [ih (G.next q b)]
        _ = 1 := by
                rw [Fintype.sum_bool]
                simp only [mul_one]
                simpa [add_comm] using weightBit_false_add_true G q

/-- The real-valued probabilities of all words of a fixed length sum to one.
Finiteness follows from the pointwise probability bound. See
Dai–Lathrop–Lutz–Mayordomo (2004), Section 3. -/
theorem sum_weightFrom_ofFn_toReal {k : ℕ}
    (G : FiniteStateGambler k) (q : Fin k) (n : ℕ) :
    ∑ w : Fin n → Bool, (weightFrom G q (List.ofFn w)).toReal = 1 := by
  rw [← ENNReal.toReal_sum
    (fun w hw => weightFrom_ne_top G q (List.ofFn w))]
  rw [sum_weightFrom_ofFn]
  simp

/-- The finite-state gambler's gale is its length scale times the word probability.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 3. -/
theorem gale_eq {k : ℕ} (G : FiniteStateGambler k)
    (s : ℝ) (w : BitString) :
    G.gale s w = scale s w.length * weightFrom G G.initial w := rfl

/-- Word probabilities multiply across concatenation, with the second factor
started at the state reached after the first word.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 3. -/
theorem weightFrom_append_run {k : ℕ} (G : FiniteStateGambler k)
    (u v : BitString) :
    weightFrom G G.initial (u ++ v) =
      weightFrom G G.initial u * weightFrom G (G.run u) v := by
  simpa [run] using (weightFrom_append G G.initial u v)

end Kolmogorov.Gale.FiniteStateGambler
