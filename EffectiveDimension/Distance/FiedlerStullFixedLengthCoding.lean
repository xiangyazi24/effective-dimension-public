/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Coding by programs of a prescribed length

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. When the length of the
program is a computable function of the condition, the domain of the machine
at each condition consists of strings of one length, hence is prefix-free, and no
self-delimiting header is needed: the output costs the program length plus a
constant that depends only on the two computable maps.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

noncomputable section

/-- Fixed-length coding: if the program length is the computable function `t` of the
condition and the output is the computable function `g` of the program and the
condition, then the conditional prefix complexity of the output is at most the
program length plus a constant. -/
theorem oracle_fixed_length_le (A : Set ℕ) {t : BitString → ℕ}
    {g : BitString → BitString → BitString} (ht : Computable t)
    (hg : Computable (fun pr : BitString × BitString => g pr.1 pr.2)) :
    ∃ c : ℕ, ∀ y p : BitString, p.length = t y →
      oraclePrefixComplexityNat A (g p y) y ≤ p.length + c := by
  classical
  let f : BitString × BitString → Option BitString := fun pr =>
    if pr.1.length = t pr.2 then some (g pr.1 pr.2) else none
  have hdec : Computable (fun pr : BitString × BitString =>
      decide (pr.1.length = t pr.2)) := by
    have h1 : Computable (fun pr : BitString × BitString => pr.1.length) :=
      Computable.list_length.comp Computable.fst
    have h2 : Computable (fun pr : BitString × BitString => t pr.2) :=
      ht.comp Computable.snd
    have h := Computable₂.comp (PrimrecRel.decide (Primrec.eq (α := ℕ))).to_comp h1 h2
    exact h
  have hf : Computable f := by
    have h := Computable.cond hdec (Computable.option_some.comp hg)
      (Computable.const (none : Option BitString))
    refine h.of_eq (fun pr => ?_)
    by_cases hh : pr.1.length = t pr.2 <;> simp [f, hh]
  let D : Map := fun pr => (f pr : Part BitString)
  have hU := exists_optimalOraclePrefix_spec A
  have hDpart : PartrecIn {charOracle A} D := (Computable.ofOption hf).partrecIn
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn (charOracle A) D).mpr hDpart
  have hDdom : ∀ p y : BitString, (D (p, y)).Dom ↔ p.length = t y := by
    intro p y
    by_cases hh : p.length = t y <;> simp [D, f, hh]
  have hDprefix : IsPrefixMachine D := by
    intro y p hp q hq hpre
    have hp' : p.length = t y := (hDdom p y).mp hp
    have hq' : q.length = t y := (hDdom q y).mp hq
    exact hpre.eq_of_length (hp'.trans hq'.symm)
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDprefix
  refine ⟨c, fun y p hp => ?_⟩
  have hprod : produces D p y (g p y) := by
    have : D (p, y) = Part.some (g p y) := by simp [D, f, hp]
    show g p y ∈ D (p, y)
    rw [this]
    exact Part.mem_some _
  have h1 : KP D (g p y) y ≤ (p.length : ENat) := KP_le_programLength_of_produces hprod
  have h2 : KP (optimalOraclePrefix A) (g p y) y ≤ KP D (g p y) y + (c : ENat) :=
    hc (g p y) y
  have h3 : (oraclePrefixComplexityNat A (g p y) y : ENat) ≤ ((p.length + c : ℕ) : ENat) := by
    rw [oraclePrefixComplexity_coe]
    calc oraclePrefixComplexity A (g p y) y
        = KP (optimalOraclePrefix A) (g p y) y := rfl
      _ ≤ KP D (g p y) y + (c : ENat) := h2
      _ ≤ (p.length : ENat) + (c : ENat) := by gcongr
      _ = ((p.length + c : ℕ) : ENat) := by push_cast; rfl
  exact_mod_cast h3

end

end Kolmogorov.PointToSet
