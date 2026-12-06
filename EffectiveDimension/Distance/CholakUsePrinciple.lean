/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule
import KolmogorovMathlib.Foundation.FixedPointFree.ArslanovCompleteness

/-!
# Finite oracle prefixes as surrogate centres

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorems 3 and 4, §§4–5.
The printed proofs replace the exact centre oracle by a rational centre
that "simulates the finitely many queries" of a halting computation.
With least-index point names this simulation has boundary cases. Here the
surrogate is a finite prefix of the joined oracle itself: by the use
principle (`exists_string_operator`), one partial computable operator Φ
runs the optimal relative machine on any finite oracle string, is
monotone in that string, and reproduces every halting computation on
long enough prefixes of the true oracle.

A finite string also carries a rational centre: the first index whose
precision-`r` point-oracle bit is set in its odd positions. For a long
enough prefix of `oracleJoin A (pointOracle e)` this is the canonical
precision-`r` name of `e`.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-- The total characteristic function of a set, with values 0 and 1. -/
def oracleIndicator (O : Set ℕ) : ℕ → ℕ := by
  classical
  exact fun n => if n ∈ O then 1 else 0

theorem charOracle_eq_totalOracle (O : Set ℕ) :
    charOracle O = totalOracle (oracleIndicator O) := by
  classical
  funext n
  simp only [charOracle, totalOracle, oracleIndicator]

/-- The use principle for the fixed optimal relative prefix machine. -/
theorem exists_universal_string_operator (O : Set ℕ) :
    ∃ Φ : List ℕ × ℕ →. ℕ, Partrec Φ ∧
      (∀ w w' : List ℕ, w <+: w' → ∀ n v, v ∈ Φ (w, n) → v ∈ Φ (w', n)) ∧
      (∀ n v, v ∈ mapToNatFun (optimalOraclePrefix O) n →
        ∃ u, v ∈ Φ (oraclePrefix (oracleIndicator O) u, n)) := by
  have h := (exists_optimalOraclePrefix_spec O).1
  unfold IsDecompressorIn at h
  rw [charOracle_eq_totalOracle] at h
  exact exists_string_operator h

/-- A finite family of halting computations is reproduced on one prefix. -/
theorem exists_common_prefix {α : ℕ → ℕ} (Φ : List ℕ × ℕ →. ℕ)
    (hmono : ∀ w w' : List ℕ, w <+: w' → ∀ n v, v ∈ Φ (w, n) → v ∈ Φ (w', n))
    (F : Finset (ℕ × ℕ))
    (hF : ∀ z ∈ F, ∃ u, z.2 ∈ Φ (oraclePrefix α u, z.1)) (u₀ : ℕ) :
    ∃ u, u₀ ≤ u ∧ ∀ z ∈ F, z.2 ∈ Φ (oraclePrefix α u, z.1) := by
  classical
  choose! g hg using hF
  refine ⟨max u₀ (F.sup g), le_max_left _ _, ?_⟩
  intro z hz
  apply hmono _ _ (oraclePrefix_prefix ?_) _ _ (hg z hz)
  exact (Finset.le_sup hz).trans (le_max_right _ _)

theorem oraclePrefix_getD {α : ℕ → ℕ} {u n : ℕ} (h : n < u) :
    (oraclePrefix α u).getD n 0 = α n := by
  unfold oraclePrefix
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- The odd position carrying the point-oracle bit for the pair `(r,i)`. -/
def centreBitPosition (r i : ℕ) : ℕ := 2 * Nat.pair r i + 1

/-- Whether the finite string sets the precision-`r` point-oracle bit at `i`. -/
def centreBit (r : ℕ) (w : List ℕ) (i : ℕ) : Bool :=
  w.getD (centreBitPosition r i) 0 == 1

/-- The first index whose precision-`r` point-oracle bit is set; the
length of the string when there is none. -/
def readCentreIndex (r : ℕ) (w : List ℕ) : ℕ :=
  (List.range w.length).findIdx (centreBit r w)

theorem readCentreIndex_primrec :
    Primrec (fun z : ℕ × List ℕ => readCentreIndex z.1 z.2) := by
  have hpos : Primrec (fun p : (ℕ × List ℕ) × ℕ => centreBitPosition p.1.1 p.2) := by
    unfold centreBitPosition
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (Primrec.const 1)
  have hget : Primrec (fun p : (ℕ × List ℕ) × ℕ =>
      p.1.2.getD (centreBitPosition p.1.1 p.2) 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) hpos
  have hbit : Primrec₂ (fun (z : ℕ × List ℕ) (i : ℕ) => centreBit z.1 z.2 i) :=
    (Primrec.beq.comp hget (Primrec.const 1)).to₂
  have hrange : Primrec (fun z : ℕ × List ℕ => List.range z.2.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)
  exact Primrec.list_findIdx hrange hbit

theorem pointOracle_join_indicator_odd (A : Set ℕ) {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d)) (r i : ℕ) :
    oracleIndicator (oracleJoin A (pointOracle e)) (centreBitPosition r i) =
      if i = euclideanPointIndex e r then 1 else 0 := by
  classical
  have hmod : (2 * Nat.pair r i + 1) % 2 = 1 := by omega
  have hdiv : (2 * Nat.pair r i + 1) / 2 = Nat.pair r i := by omega
  simp only [oracleIndicator, centreBitPosition, oracleJoin, Set.mem_ofPred_eq, hmod,
    one_ne_zero, ite_false, hdiv, pointOracle_graph]

theorem readCentreIndex_oraclePrefix (A : Set ℕ) {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d)) (r u : ℕ)
    (hu : centreBitPosition r (euclideanPointIndex e r) < u) :
    readCentreIndex r (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle e))) u) =
      euclideanPointIndex e r := by
  classical
  set I := euclideanPointIndex e r
  set w := oraclePrefix (oracleIndicator (oracleJoin A (pointOracle e))) u
  have hlen : w.length = u := by simp [w, oraclePrefix]
  have hpos (i : ℕ) : i ≤ centreBitPosition r i := by
    unfold centreBitPosition
    have := Nat.right_le_pair r i
    omega
  have hbit (i : ℕ) (hi : centreBitPosition r i < u) :
      centreBit r w i = (i == I) := by
    unfold centreBit
    rw [oraclePrefix_getD hi, pointOracle_join_indicator_odd]
    by_cases h : i = I <;> simp [h, I]
  have hmono : ∀ i, i ≤ I → centreBitPosition r i < u := by
    intro i hi
    refine lt_of_le_of_lt ?_ hu
    unfold centreBitPosition
    rcases hi.lt_or_eq with h | h
    · have := Nat.pair_lt_pair_right r h
      omega
    · rw [h]
  have hIu : I < u := lt_of_le_of_lt (hpos I) hu
  unfold readCentreIndex
  rw [List.findIdx_eq (by simpa [hlen] using hIu)]
  refine ⟨?_, ?_⟩
  · rw [List.getElem_range, hbit I (hmono I le_rfl)]
    simp
  · intro j hj
    rw [List.getElem_range, hbit j (hmono j hj.le)]
    simp [Nat.ne_of_lt hj]

end

end Kolmogorov.PointToSet.Cholak
