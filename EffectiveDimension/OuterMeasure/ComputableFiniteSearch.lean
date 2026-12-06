/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.Foundation.PrimrecExtras
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort

/-!
# Computable finite searches on rational reports

Computable rational comparison, nonnegative maximization, and enumeration
of sublists supply building blocks for finite approximation witnesses.
-/

namespace Kolmogorov.PointToSet

/-- Comparing two rationals is computable using subtraction and the
repository's computable unit-threshold test. -/
theorem computable_ratLe : Computable₂ (fun a b : ℚ => decide (a ≤ b)) := by
  have h : Computable (fun p : ℚ × ℚ => p.1 - p.2 + 1) :=
    Computable₂.comp Kolmogorov.computable₂_ratAdd Kolmogorov.computable₂_ratSub
      (Computable.const 1)
  exact (Kolmogorov.computable_ratLeOne.comp h).of_eq fun p => by simp

/-- Taking the maximum of two rational outputs is computable. -/
theorem computable_ratMax : Computable₂ (max : ℚ → ℚ → ℚ) := by
  exact (Computable.cond computable_ratLe Computable.snd Computable.fst).of_eq fun p => by
    by_cases hp : p.1 ≤ p.2
    · simp [hp]
    · simp [hp, max_eq_left (le_of_not_ge hp)]

/-- Taking the minimum of two rational outputs is computable. -/
theorem computable_ratMin : Computable₂ (min : ℚ → ℚ → ℚ) := by
  exact (Computable.cond computable_ratLe Computable.fst Computable.snd).of_eq fun p => by
    by_cases hp : p.1 ≤ p.2
    · simp [hp]
    · simp [hp, min_eq_right (le_of_not_ge hp)]

/-- Enumerating all order-preserving sublists is primitive recursive. -/
theorem primrec_listSublists {Q : Type*} [Primcodable Q] :
    Primrec (@List.sublists' Q) := by
  let step (w : Q × List (List Q)) := w.2 ++ w.2.map (List.cons w.1)
  have hmap : Primrec (fun w : Q × List (List Q) => w.2.map (List.cons w.1)) :=
    Primrec.list_map Primrec.snd ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
  have hstep : Primrec step := Primrec.list_append.comp Primrec.snd hmap
  apply (Primrec.list_foldr Primrec.id (Primrec.const ([[]] : List (List Q)))
    (hstep.comp Primrec.snd).to₂).of_eq
  intro l
  induction l with
  | nil => simp
  | cons a L ih =>
    simp only [id_eq] at ih ⊢
    rw [List.foldr_cons, List.sublists'_cons]
    simp only [step, ih]


/-- Canonical natural-code names use a bounded enumeration, listing each
member exactly once in ascending order. -/
def canonicalNatNames (L : List ℕ) : List ℕ :=
  (List.range (L.sum + 1)).filter (fun n => decide (n ∈ L))

/-- Canonical naming of a finite set of natural codes is primitive recursive. -/
theorem primrec_canonicalNatNames : Primrec canonicalNatNames := by
  have hsum : Primrec (fun L : List ℕ => L.sum) := by
    apply (Primrec.list_foldr Primrec.id (Primrec.const (0 : ℕ))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [id_eq] at ih ⊢; simp [ih]
  exact list_filter_primrec (Primrec.list_range.comp (Primrec.succ.comp hsum))
    (listMemDecide_primrec.comp Primrec.snd Primrec.fst).to₂

private theorem le_sum_of_mem_nat {n : ℕ} {L : List ℕ} (h : n ∈ L) : n ≤ L.sum := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rcases List.mem_cons.1 h with h | h
    · subst a
      simp
    · exact (ih h).trans (by simp)

/-- Canonical names preserve all set members and introduce no new codes. -/
theorem mem_canonicalNatNames {L : List ℕ} {n : ℕ} :
    n ∈ canonicalNatNames L ↔ n ∈ L := by
  simp only [canonicalNatNames, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨by have := le_sum_of_mem_nat h; omega, h⟩⟩

private theorem canonicalNatNames_pairwise (L : List ℕ) :
    (canonicalNatNames L).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- Inclusion of represented finite sets makes their canonical names a
sublist, independently of the order and duplicates in either input. -/
theorem canonicalNatNames_sublist {L K : List ℕ} (h : L ⊆ K) :
    List.Sublist (canonicalNatNames L) (canonicalNatNames K) := by
  have hsub : canonicalNatNames L ⊆ canonicalNatNames K :=
    fun _ hn => mem_canonicalNatNames.2 (h (mem_canonicalNatNames.1 hn))
  exact List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset (canonicalNatNames_pairwise L).nodup hsub)
    (canonicalNatNames_pairwise L) (canonicalNatNames_pairwise K)

/-- The canonical list depends only on membership of the represented codes. -/
theorem canonicalNatNames_ext {L K : List ℕ} (h : ∀ n, n ∈ L ↔ n ∈ K) :
    canonicalNatNames L = canonicalNatNames K :=
  (canonicalNatNames_sublist (fun n hn => (h n).1 hn)).antisymm
    (canonicalNatNames_sublist (fun n hn => (h n).2 hn))

end Kolmogorov.PointToSet
