/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Complexity of decoded objects

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. An object computed from a
rational vector `q` and a stage number `n` costs at most the complexity of `q` plus
`2 log₂ (n + 1)` plus a constant, and the staged chain rule turns this into a lower
bound on the complexity of `q` in terms of the decoded object. Both estimates have
one constant for each computable decoder, independent of `n` and `q`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

noncomputable section

/-- The first staged chain inequality with the complexity value in the context, as an
inequality of natural numbers. -/
theorem oracle_chain_lower_context (A : Set ℕ) :
    ∃ b : ℕ, ∀ z v u : BitString,
      oraclePrefixComplexityNat A v z +
        oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v
            (oraclePrefixComplexityNat A v z)) ≤
        oraclePrefixComplexityNat A (pairCode v u) z + b := by
  obtain ⟨b, hb⟩ := oracle_chain_lower A
  refine ⟨b, ?_⟩
  intro z v u
  let k := oraclePrefixComplexityNat A v z
  have hk : (k : ENat) = oraclePrefixComplexity A v z :=
    oraclePrefixComplexity_coe A v z
  have h := hb z v u k hk
  have hcast :
      ((k + oraclePrefixComplexityNat A u
        (Kolmogorov.prefixCondComplexityContext z v k) : ℕ) : ENat) ≤
        ((oraclePrefixComplexityNat A (pairCode v u) z + b : ℕ) : ENat) := by
    calc
      ((k + oraclePrefixComplexityNat A u
          (Kolmogorov.prefixCondComplexityContext z v k) : ℕ) : ENat) =
          (k : ENat) + oraclePrefixComplexity A u
            (Kolmogorov.prefixCondComplexityContext z v k) := by
        simp only [Nat.cast_add, oraclePrefixComplexity_coe]
      _ ≤ oraclePrefixComplexity A (pairCode v u) z + (b : ENat) := h
      _ = ((oraclePrefixComplexityNat A (pairCode v u) z + b : ℕ) : ENat) := by
        simp only [Nat.cast_add, oraclePrefixComplexity_coe]
  exact ENat.natCast_le_natCast.mp hcast

/-- Two inputs, each given by the binary code of a natural number, are read off a
list of two strings. -/
private def readPair (ws : List BitString) : ℕ × ℕ :=
  (decodeBits (ws.getD 1 []), decodeBits (ws.getD 0 []))

private theorem readPair_computable : Computable readPair := by
  have h0 : Computable (fun ws : List BitString => ws.getD 0 []) :=
    ((Primrec.list_getD ([] : BitString)).to_comp : Computable₂ _).comp
      Computable.id (Computable.const 0)
  have h1 : Computable (fun ws : List BitString => ws.getD 1 []) :=
    ((Primrec.list_getD ([] : BitString)).to_comp : Computable₂ _).comp
      Computable.id (Computable.const 1)
  exact (decodeBits_computable.comp h1).pair (decodeBits_computable.comp h0)

private theorem readPair_pair (q n : ℕ) :
    readPair [natBits q, natBits n] = (n, q) := by
  simp only [readPair, List.getD_cons_zero, List.getD_cons_succ]
  exact Prod.ext (decodeBits_natBits n) (decodeBits_natBits q)

/-- An object decoded from `(n, q)` by a computable map has complexity at most that of `q`
plus that of `n` and a constant. -/
theorem exists_decoded_complexity_le (A : Set ℕ) {Φ : ℕ × ℕ → ℕ} (hΦ : Computable Φ) :
    ∃ c : ℕ, ∀ n q : ℕ,
      oracleNatComplexity A (Φ (n, q)) ≤
        oracleNatComplexity A q + oracleNatComplexity A n + c := by
  let F : List BitString →. BitString := fun ws => ((natBits (Φ (readPair ws)) : BitString) : Part BitString)
  have hFc : Computable (fun ws : List BitString => natBits (Φ (readPair ws))) :=
    natBits_computable.comp (hΦ.comp readPair_computable)
  have hF : PartrecIn {charOracle A} F := hFc.partrec.partrecIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 2 F hF
  refine ⟨c, fun n q => ?_⟩
  have h := hc [natBits q, natBits n] (natBits (Φ (n, q))) rfl (by
    simp only [F, readPair_pair]
    exact Part.mem_some _)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    oracleNatComplexity] using h

/-- The pair code of a decoded object and the vector itself has complexity at most that of `q`
plus that of `n` and a constant. -/
theorem exists_decoded_pair_complexity_le (A : Set ℕ) {Φ : ℕ × ℕ → ℕ} (hΦ : Computable Φ) :
    ∃ c : ℕ, ∀ n q : ℕ,
      oracleComplexity A (pairCode (natBits (Φ (n, q))) (natBits q)) ≤
        oracleNatComplexity A q + oracleNatComplexity A n + c := by
  let F : List BitString →. BitString := fun ws =>
    ((pairCode (natBits (Φ (readPair ws))) (ws.getD 0 []) : BitString) : Part BitString)
  have h0 : Computable (fun ws : List BitString => ws.getD 0 []) :=
    ((Primrec.list_getD ([] : BitString)).to_comp : Computable₂ _).comp
      Computable.id (Computable.const 0)
  have hFc : Computable (fun ws : List BitString =>
      pairCode (natBits (Φ (readPair ws))) (ws.getD 0 [])) := by
    have hn : Computable (fun ws : List BitString => natBits (Φ (readPair ws))) :=
      natBits_computable.comp (hΦ.comp readPair_computable)
    have h := pairCode_computable.comp (hn.pair h0)
    exact h
  have hF : PartrecIn {charOracle A} F := hFc.partrec.partrecIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 2 F hF
  refine ⟨c, fun n q => ?_⟩
  have h := hc [natBits q, natBits n] (pairCode (natBits (Φ (n, q))) (natBits q)) rfl (by
    simp only [F, readPair_pair]
    exact Part.mem_some _)
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    oracleNatComplexity] using h

/-- Staged chain inequality for a decoded object: the complexity of the decoded object
plus the complexity of `q` given the decoded object and its complexity is at most the
complexity of `q` plus `2 log₂ (n + 1)` plus a constant. -/
theorem exists_decoded_chain (A : Set ℕ) {Φ : ℕ × ℕ → ℕ} (hΦ : Computable Φ) :
    ∃ c : ℝ, ∀ n q : ℕ,
      (oracleNatComplexity A (Φ (n, q)) : ℝ) +
        (oraclePrefixComplexityNat A (natBits q)
          (Kolmogorov.prefixCondComplexityContext [] (natBits (Φ (n, q)))
            (oracleNatComplexity A (Φ (n, q)))) : ℝ) ≤
        (oracleNatComplexity A q : ℝ) + 2 * Real.logb 2 ((n : ℝ) + 1) + c := by
  obtain ⟨b, hb⟩ := oracle_chain_lower_context A
  obtain ⟨c1, hc1⟩ := exists_decoded_pair_complexity_le A hΦ
  obtain ⟨c2, hc2⟩ := oracleNatComplexity_log_bound A
  refine ⟨(b : ℝ) + c1 + c2, fun n q => ?_⟩
  have h1 := hb [] (natBits (Φ (n, q))) (natBits q)
  have h2 := hc1 n q
  have h3 := hc2 n
  have h1' : oracleNatComplexity A (Φ (n, q)) +
      oraclePrefixComplexityNat A (natBits q)
        (Kolmogorov.prefixCondComplexityContext [] (natBits (Φ (n, q)))
          (oracleNatComplexity A (Φ (n, q)))) ≤
      oracleComplexity A (pairCode (natBits (Φ (n, q))) (natBits q)) + b := by
    simpa only [oracleNatComplexity, oracleComplexity] using h1
  have h1r : (oracleNatComplexity A (Φ (n, q)) : ℝ) +
      (oraclePrefixComplexityNat A (natBits q)
        (Kolmogorov.prefixCondComplexityContext [] (natBits (Φ (n, q)))
          (oracleNatComplexity A (Φ (n, q)))) : ℝ) ≤
      (oracleComplexity A (pairCode (natBits (Φ (n, q))) (natBits q)) : ℝ) + b := by
    exact_mod_cast h1'
  have h2r : (oracleComplexity A (pairCode (natBits (Φ (n, q))) (natBits q)) : ℝ) ≤
      (oracleNatComplexity A q : ℝ) + oracleNatComplexity A n + c1 := by
    exact_mod_cast h2
  linarith

end

end Kolmogorov.PointToSet
