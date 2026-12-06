/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionMaximal
import EffectiveDimension.Distance.ProfilePartitionOrdered

namespace EffectiveDimension.Distance.ProfilePartitionInteger

/-- Finite tree for the operation of taking a longest positive green in
each gap. A leaf certifies no positive green remains there. -/
inductive GreedyTree (f : ℝ → ℝ) (t : ℝ) : ℝ → ℝ → Type where
  | leaf {a b} : a ≤ b →
      (∀ c d, a ≤ c → c < d → d ≤ b → ¬ Green f t c d) →
      GreedyTree f t a b
  | split {a b c d} : a ≤ c → c < d → d ≤ b → Green f t c d →
      (∀ x y, a ≤ x → x ≤ y → y ≤ b → Green f t x y → y-x ≤ d-c) →
      GreedyTree f t a c → GreedyTree f t d b → GreedyTree f t a b

private theorem gapLt_wf : WellFounded GapLt :=
  (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- Existence of the finite longest-green split tree. Selection is
noncomputable over the reals; recursion is justified by the gap rank. -/
theorem greedyTree_exists (F : ℕ → ℝ) {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) :
    Nonempty (GreedyTree (rinterpolate F) t a b) := by
  let rank (ab : ℝ × ℝ) := gapRank t ab.1 ab.2
  let R := InvImage GapLt rank
  have hw : WellFounded R := InvImage.wf rank gapLt_wf
  suffices H : ∀ ab : ℝ × ℝ, ab.1 ≤ ab.2 →
      Nonempty (GreedyTree (rinterpolate F) t ab.1 ab.2) from H (a,b) hab
  intro ab
  induction ab using hw.induction with
  | h ab ih =>
    intro horder
    obtain ⟨c,d,ha,hcd,hb,hG,hm⟩ := longestGreen_exists
      (continuous_rinterpolate F) horder ht.le
    by_cases hpos : c < d
    · obtain ⟨hL,hR⟩ := longestGreen_childrenRank F ht ha hb hpos hG hm
      have hl : Nonempty (GreedyTree (rinterpolate F) t ab.1 c) := by
        rcases lt_or_eq_of_le ha with h | h
        · exact ih (ab.1,c) (hL h) ha
        · rw [← h]
          exact ⟨.leaf le_rfl (fun x y ha hxy hb _ => (not_lt_of_ge (hb.trans ha)) hxy)⟩
      have hr : Nonempty (GreedyTree (rinterpolate F) t d ab.2) := by
        rcases lt_or_eq_of_le hb with h | h
        · exact ih (d,ab.2) (hR h) hb
        · rw [h]
          exact ⟨.leaf le_rfl (fun x y ha hxy hb _ => (not_lt_of_ge (hb.trans ha)) hxy)⟩
      exact ⟨.split ha hpos hb hG hm hl.some hr.some⟩
    · exact ⟨.leaf horder (fun x y ha hxy hb hg => by
        have h := hm x y ha hxy.le hb hg
        linarith)⟩


end EffectiveDimension.Distance.ProfilePartitionInteger
