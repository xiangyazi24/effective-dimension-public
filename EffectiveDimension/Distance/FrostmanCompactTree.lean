/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanCompactRectangles
import EffectiveDimension.Projections.StullPinnedLemma2

/-!
# Finite tests for the prescribed compact tree

Fiedler–Stull, arXiv:2309.11701, Lemma 39. At depth N one may inspect
the first N enumerated rectangles and test whether any certified ancestor
excludes the current word. Along any coherent infinite address every
certificate is eventually tested.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Set
open scoped Computability

/-- The depth and lexicographic index of the ancestor at a given level. -/
def frostmanAncestor (w : ℕ × ℕ) (k : ℕ) : ℕ × ℕ :=
  (k, w.2 / 4 ^ (w.1 - k))

private def frostmanTreeStep (w : ℕ × ℕ) (o : Option (ℕ × ℕ)) : Bool :=
  let a := o.getD (w.1 + 1, 0)
  decide (w.1 < a.1 ∨ w.2 / 4 ^ (w.1 - a.1) ≠ a.2)

private theorem frostmanTreeStep_computable : Computable₂ frostmanTreeStep := by
  let X := (ℕ × ℕ) × Option (ℕ × ℕ)
  have hn : Computable (fun x : X => x.1.1) := Computable.fst.comp Computable.fst
  have hi : Computable (fun x : X => x.1.2) := Computable.snd.comp Computable.fst
  have ha := Computable.option_getD (Computable.snd : Computable (Prod.snd : X → _))
    ((Computable.succ.comp hn).pair (Computable.const 0))
  have hk := Computable.fst.comp ha
  have hj := Computable.snd.comp ha
  have hanc := Primrec.nat_div.to_comp.comp hi
    (nat_pow_primrec₂.to_comp.comp (Computable.const 4) (Primrec.nat_sub.to_comp.comp hn hk))
  have hlt := Primrec.nat_lt.decide.to_comp.comp hn hk
  have heq := Primrec.eq.decide.to_comp.comp hanc hj
  have h := Primrec.or.to_comp.comp hlt (Primrec.not.to_comp.comp heq)
  exact (h.of_eq (g := fun x : X => frostmanTreeStep x.1 x.2)
    (fun x => by simp [frostmanTreeStep])).to₂

private theorem frostmanTreeStep_true_iff (w : ℕ × ℕ) (o : Option (ℕ × ℕ)) :
    frostmanTreeStep w o = true ↔ ∀ k ≤ w.1, o ≠ some (frostmanAncestor w k) := by
  cases o with
  | none => simp [frostmanTreeStep]
  | some a =>
    rcases a with ⟨j, i⟩
    have hdec : frostmanTreeStep w (some (j, i)) =
        decide (w.1 < j ∨ w.2 / 4 ^ (w.1 - j) ≠ i) := rfl
    rw [hdec, decide_eq_true_iff]
    constructor
    · rintro (hj | hi) k hk heq
      · obtain ⟨h1, -⟩ := Prod.mk.inj (Option.some.inj heq)
        omega
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj heq)
        subst h1
        exact hi h2.symm
    · intro h
      by_cases hj : w.1 < j
      · exact Or.inl hj
      · exact Or.inr fun he => h j (Nat.le_of_not_gt hj) (by simp only [frostmanAncestor, he])

private def frostmanTreeRow (e : ℕ → Option (ℕ × ℕ)) (w : ℕ × ℕ) : ℕ → Bool :=
  Nat.rec true (fun t keep => keep && frostmanTreeStep w (e t))

private theorem frostmanTreeRow_spec (e : ℕ → Option (ℕ × ℕ)) (w : ℕ × ℕ) (s : ℕ) :
    frostmanTreeRow e w s = true ↔ ∀ t < s, ∀ k ≤ w.1, e t ≠ some (frostmanAncestor w k) := by
  induction s with
  | zero => simp [frostmanTreeRow]
  | succ s ih =>
    have hrow : frostmanTreeRow e w (s + 1) =
        (frostmanTreeRow e w s && frostmanTreeStep w (e s)) := rfl
    rw [hrow, Bool.and_eq_true, ih, frostmanTreeStep_true_iff]
    exact ⟨fun h t ht => (lt_or_eq_of_le (Nat.le_of_lt_succ ht)).elim (fun h' => h.1 t h')
      (fun h' => h' ▸ h.2), fun h => ⟨fun t ht => h t (Nat.lt_succ_of_lt ht), h s (Nat.lt_succ_self _)⟩⟩

/-- Relative to the given cover oracle, bounded tests recognize exactly the
infinite addresses whose closed rectangles all meet the source. Coherence
means that deleting low base-four digits recovers the ancestor index. -/
theorem EffectivelyCompactIn.exists_rectangle_tree {K : Set PlanePoint} {A : Set ℕ}
    (hK : EffectivelyCompactIn 2 A K) (box : ℕ × ℕ → RationalRectangle) (hb : Computable box) :
    ∃ T : ℕ × ℕ → Bool, ComputableIn {charOracle A} T ∧
      (∀ w k, k ≤ w.1 → T w = true → T (frostmanAncestor w k) = true) ∧
      ∀ path : ℕ → ℕ, (∀ k n, k ≤ n → path n / 4 ^ (n-k) = path k) →
        ((∀ n, T (n, path n) = true) ↔ ∀ n, ¬ Disjoint K (box (n, path n)).carrier) := by
  obtain ⟨e, he, hs⟩ := (relative_enumeration A _).mp
    (hK.isRE_disjoint_rectangle.comp hb.computableIn)
  let T (w : ℕ × ℕ) := frostmanTreeRow e w w.1
  have hstep : ComputableIn₂ {charOracle A} (fun (w : ℕ × ℕ) (p : ℕ × Bool) =>
      p.2 && frostmanTreeStep w (e p.1)) := by
    have ht := frostmanTreeStep_computable.computableIn₂.comp
      (ComputableIn.fst : ComputableIn {charOracle A} (Prod.fst : (ℕ × ℕ) × (ℕ × Bool) → _))
      (he.comp (ComputableIn.fst.comp ComputableIn.snd))
    exact ((Primrec.and.to_comp.computableIn₂.comp (ComputableIn.snd.comp ComputableIn.snd) ht)).to₂
  refine ⟨T, ComputableIn.nat_rec ComputableIn.fst (ComputableIn.const true) hstep, ?_, ?_⟩
  · intro w k hk hw
    apply (frostmanTreeRow_spec _ _ _).2
    intro t ht j hj
    change j ≤ k at hj
    have h := (frostmanTreeRow_spec _ _ _).1 hw t (lt_of_lt_of_le ht hk) j (hj.trans hk)
    convert h using 1
    simp only [frostmanAncestor, Nat.div_div_eq_div_mul, ← pow_add,
      show w.1 - k + (k - j) = w.1 - j by omega]
  · intro path hpath
    constructor
    · intro h n hbad
      obtain ⟨t, ht⟩ := (hs (n, path n)).mp hbad
      let d := max n (t+1)
      have hn : n ≤ d := le_max_left _ _
      have htt : t < d := (Nat.lt_succ_self t).trans_le (le_max_right _ _)
      have hne := (frostmanTreeRow_spec _ _ _).1 (h d) t htt n hn
      exact hne (by simpa [frostmanAncestor, hpath n d hn] using ht)
    · intro h n
      apply (frostmanTreeRow_spec _ _ _).2
      intro t _ k hk ht
      exact h k ((hs (k, path k)).mpr ⟨t, by simpa [frostmanAncestor, hpath k n hk] using ht⟩)

end Kolmogorov.PointToSet
