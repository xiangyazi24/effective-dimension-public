/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.FiniteState.Machines
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum


/-!
# Output mass of an information-lossless transducer

For an information-lossless finite-state transducer with `k` states and at most `L` output
bits per transition, the words of length `n` read from a reachable state have total output
weight `∑ 2^{-|output|} ≤ k (L n + 1)` (`finiteStateOutputMass_le`). Output strings need not
be prefix-free; the bound counts distinct outputs per final state and output length
(`weighted_word_count_le`), using injectivity of output and final state from a reachable
state (`outputRun_injective_of_reachable`). This is the polynomial Kraft bound of the
compressor-to-gale direction of Dai–Lathrop–Lutz–Mayordomo (2004), Section 7.
-/

namespace Kolmogorov.Gale

open scoped BigOperators

/-- Cancellation of a common finite prefix.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
private theorem list_append_left_cancel {α : Type*} (p : List α) :
    ∀ {u v : List α}, p ++ u = p ++ v → u = v := by
  induction p with
  | nil =>
      intro u v h
      simpa using h
  | cons a p ih =>
      intro u v h
      exact ih (List.cons.inj h).2

/-- A finite family of words with distinct state-word pairs has total
binary weight at most the number of states times the number of possible
word lengths. This is the bounded-length counting estimate underlying
the output-mass argument of Dai–Lathrop–Lutz–Mayordomo (2004),
Section 7. -/
theorem weighted_word_count_le
    {α : Type*} [Fintype α] {k : ℕ}
    (f : α → BitString) (g : α → Fin k)
    (hinj : Function.Injective (fun a => (f a, g a)))
    (M : ℕ) (hM : ∀ a, (f a).length ≤ M) :
    (∑ a : α, (1 / 2 : ℝ) ^ (f a).length) ≤
      (k : ℝ) * ((M : ℝ) + 1) := by
  classical
  let key : α → Fin k × Fin (M + 1) := fun a =>
    (g a, ⟨(f a).length, Nat.lt_succ_of_le (hM a)⟩)
  have hfiber (z : Fin k × Fin (M + 1)) :
      (∑ a : {a : α // key a = z},
        (1 / 2 : ℝ) ^ (f a).length) ≤ 1 := by
    let fiber := {a : α // key a = z}
    let T : Finset BitString :=
      Finset.univ.image (fun a : fiber => f a)
    have hlen (a : fiber) : (f a).length = z.2.val := by
      have hh :=
        congrArg (fun t : Fin k × Fin (M + 1) => t.2.val) a.property
      simpa [key] using hh
    have hinjFiber : Function.Injective (fun a : fiber => f a) := by
      intro a b hab
      apply Subtype.ext
      apply hinj
      have hstate : g a = g b := by
        calc
          g a = z.1 := by
            have hh := congrArg Prod.fst a.property
            simpa [key] using hh
          _ = g b := by
            symm
            have hh := congrArg Prod.fst b.property
            simpa [key] using hh
      exact Prod.ext hab hstate
    have hcardImage :
        T.card = Fintype.card fiber := by
      calc
        T.card =
            (Finset.univ.image (fun a : fiber => f a)).card := rfl
        _ = (Finset.univ : Finset fiber).card :=
          Finset.card_image_of_injective Finset.univ hinjFiber
        _ = Fintype.card fiber := by simp
    have hTlen : ∀ w ∈ T, w.length = z.2.val := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, ha, hEq⟩
      rw [← hEq]
      exact hlen a
    have hfilter :
        T.filter (fun w : BitString => w.length = z.2.val) = T := by
      ext w
      simp only [Finset.mem_filter]
      constructor
      · intro h
        exact h.1
      · intro hw
        exact ⟨hw, hTlen w hw⟩
    have hcardT : T.card ≤ 2 ^ z.2.val := by
      calc
        T.card =
            (T.filter (fun w : BitString => w.length = z.2.val)).card := by
              rw [hfilter]
        _ ≤ Fintype.card Bool ^ z.2.val :=
          Finset.card_filter_length_eq_le
        _ = 2 ^ z.2.val := by simp
    have hcardFiber : Fintype.card fiber ≤ 2 ^ z.2.val := by
      rw [← hcardImage]
      exact hcardT
    have hcardReal :
        (Fintype.card fiber : ℝ) ≤ (2 : ℝ) ^ z.2.val := by
      calc
        (Fintype.card fiber : ℝ) ≤ ((2 ^ z.2.val : ℕ) : ℝ) :=
          Nat.cast_le.mpr hcardFiber
        _ = (2 : ℝ) ^ z.2.val := by simp
    have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) :=
      div_nonneg zero_le_one (Nat.cast_nonneg 2)
    calc
      (∑ a : fiber, (1 / 2 : ℝ) ^ (f a).length) =
          (Fintype.card fiber : ℝ) * (1 / 2 : ℝ) ^ z.2.val := by
            simp [hlen]
      _ ≤ (2 : ℝ) ^ z.2.val * (1 / 2 : ℝ) ^ z.2.val :=
        mul_le_mul_of_nonneg_right hcardReal (pow_nonneg hhalf _)
      _ = 1 := by
        rw [← mul_pow]
        norm_num
  calc
    (∑ a : α, (1 / 2 : ℝ) ^ (f a).length) =
        ∑ z : Fin k × Fin (M + 1),
          ∑ a : {a : α // key a = z}, (1 / 2 : ℝ) ^ (f a).length := by
            symm
            exact Fintype.sum_fiberwise key
              (fun a => (1 / 2 : ℝ) ^ (f a).length)
    _ ≤ ∑ z : Fin k × Fin (M + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      exact hfiber z
    _ = (k : ℝ) * ((M : ℝ) + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin, Nat.cast_add]

namespace FiniteStateTransducer

/-- A reachable state inherits injectivity of the output-final-state
map when used as the starting state. The proof prepends a word reaching
that state and applies information-losslessness at the original initial
state. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem outputRun_injective_of_reachable
    {k : ℕ} (C : FiniteStateTransducer k)
    (hC : IsInformationLossless C)
    (p : BitString) (q : Fin k)
    (hp : runFrom C C.initial p = q) :
    Function.Injective
      (fun w : BitString => (outputFrom C q w, runFrom C q w)) := by
  intro u v huv
  have hout : C.output (p ++ u) = C.output (p ++ v) := by
    calc
      C.output (p ++ u) =
          C.output p ++ outputFrom C q u := by
            change outputFrom C C.initial (p ++ u) =
              outputFrom C C.initial p ++ outputFrom C q u
            rw [outputFrom_append, hp]
      _ = C.output p ++ outputFrom C q v :=
        congrArg (fun t : BitString => C.output p ++ t)
          (congrArg Prod.fst huv)
      _ = C.output (p ++ v) := by
            change outputFrom C C.initial p ++ outputFrom C q v =
              outputFrom C C.initial (p ++ v)
            rw [outputFrom_append, hp]
  have hrun : C.run (p ++ u) = C.run (p ++ v) := by
    calc
      C.run (p ++ u) = runFrom C q u := by
        change runFrom C C.initial (p ++ u) = runFrom C q u
        rw [runFrom_append, hp]
      _ = runFrom C q v := congrArg Prod.snd huv
      _ = C.run (p ++ v) := by
        change runFrom C q v = runFrom C C.initial (p ++ v)
        rw [runFrom_append, hp]
  have hpair :
      (C.output (p ++ u), C.run (p ++ u)) =
        (C.output (p ++ v), C.run (p ++ v)) :=
    Prod.ext hout hrun
  exact list_append_left_cancel p (hC hpair)

end FiniteStateTransducer

/-- The sum of inverse powers of two of output lengths over all
length-n input words is at most the number of states times the
maximum possible output-length count. This is the output-mass estimate
for an information-lossless finite-state transducer
(Dai–Lathrop–Lutz–Mayordomo, 2004, Section 7). -/
theorem finiteStateOutputMass_le
    {k : ℕ} (C : FiniteStateTransducer k)
    (hC : IsInformationLossless C)
    (p : BitString) (q : Fin k)
    (hp : FiniteStateTransducer.runFrom C C.initial p = q)
    (L n : ℕ)
    (hL : ∀ q b, (C.emit q b).length ≤ L) :
    (∑ w : Fin n → Bool,
      (1 / 2 : ℝ) ^
        (FiniteStateTransducer.outputFrom C q (List.ofFn w)).length) ≤
      (k : ℝ) * ((L * n : ℝ) + 1) := by
  have hReach :=
    FiniteStateTransducer.outputRun_injective_of_reachable C hC p q hp
  have hInjective :
      Function.Injective
        (fun w : Fin n → Bool =>
          (FiniteStateTransducer.outputFrom C q (List.ofFn w),
            FiniteStateTransducer.runFrom C q (List.ofFn w))) := by
    intro u v huv
    exact List.ofFn_injective
      (hReach huv)
  have hcast : ((L * n : ℕ) : ℝ) = (L : ℝ) * n := by push_cast; ring
  rw [← hcast]
  refine weighted_word_count_le
    (fun w : Fin n → Bool =>
      FiniteStateTransducer.outputFrom C q (List.ofFn w))
    (fun w : Fin n → Bool =>
      FiniteStateTransducer.runFrom C q (List.ofFn w))
    hInjective (L * n) ?_
  intro w
  calc
    (FiniteStateTransducer.outputFrom C q (List.ofFn w)).length ≤
        L * (List.ofFn w).length :=
      FiniteStateTransducer.outputFrom_length_le C L hL q (List.ofFn w)
    _ = L * n := by simp

end Kolmogorov.Gale
