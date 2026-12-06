/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionCanonical

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

/-- A coloured chain whose finite state remembers whether a red piece has
been passed. A blue piece is allowed only in the initial state. -/
inductive OrderedColors (f : ℝ → ℝ) (t : ℝ) :
    Bool → ℝ → ℝ → Type where
  | nil (seen : Bool) (a : ℝ) : OrderedColors f t seen a a
  | red {seen a b c} : a < b → Red f a b → OrderedColors f t true b c →
      OrderedColors f t seen a c
  | green {seen a b c} : a < b → Green f t a b → OrderedColors f t seen b c →
      OrderedColors f t seen a c
  | blue {a b c} : a < b → Blue f a b → OrderedColors f t false b c →
      OrderedColors f t false a c

theorem orderedColors_yellow_tail {f : ℝ → ℝ} {t a b : ℝ}
    (p : OrderedColors f t true a b) :
    ∃ n, Nonempty (Chain (fun x y => Red f x y ∨ Green f t x y) a b n) := by
  generalize h : true = seen at p
  induction p with
  | nil => exact ⟨0, ⟨.nil _⟩⟩
  | red hab hr _ ih =>
    obtain ⟨n, ⟨q⟩⟩ := ih rfl
    exact ⟨n+1, ⟨.cons hab (Or.inl hr) q⟩⟩
  | green hab hg _ ih =>
    obtain ⟨n, ⟨q⟩⟩ := ih h
    exact ⟨n+1, ⟨.cons hab (Or.inr hg) q⟩⟩
  | blue => contradiction

theorem orderedColors_first_red {f : ℝ → ℝ} {t a b : ℝ} {seen : Bool}
    (p : OrderedColors f t seen a b) (hseen : seen = false)
    (h : f a - a < f b - b) :
    ∃ d ≥ a, f d - d ≤ f a - a ∧
      ∃ n, Nonempty (Chain (fun x y => Red f x y ∨ Green f t x y) d b n) := by
  induction p with
  | nil => exact False.elim (lt_irrefl _ h)
  | red hab hr tail _ =>
    obtain ⟨n, ⟨q⟩⟩ := orderedColors_yellow_tail tail
    exact ⟨_, le_rfl, le_rfl, n+1, ⟨.cons hab (Or.inl hr) q⟩⟩
  | green hab hg _ ih =>
    obtain ⟨d, hd, he, n, q⟩ := ih hseen (hg.2.2.symm ▸ h)
    exact ⟨d, hab.le.trans hd, he.trans hg.2.2.le, n, q⟩
  | @blue a d b hab hb _ ih =>
    have hf := hb (show d ∈ Icc a d from ⟨hab.le, le_rfl⟩)
    have hh : f d - d ≤ f a - a := by linarith
    obtain ⟨e, he, hk, n, q⟩ := ih rfl (hh.trans_lt h)
    exact ⟨e, hab.le.trans he, hk.trans hh, n, q⟩

/-- The endpoint tail-growth argument gives a profile-only cutoff for
the first red piece in the no-blue-after-red certificate. -/
theorem lemma21_of_ordered_colors {f : ℝ → ℝ} {t r s : ℝ}
    (C : ℕ) (hC : 2 ≤ C) (hf : Continuous f)
    (ht : 0 < t) (hst : s ≤ t) (hsr : s ≤ r)
    (hlen : r ≤ (C : ℝ) * t)
    (hGrowth : ∀ x ≥ s, f 0 < f x - x)
    (p : OrderedColors f t false 0 r) :
    ∃ n ≤ 3*C, ∃ q : Chain (Admissible f t) 0 r n,
      q.sum (nonYellow f) ≤ s := by
  have hr := hGrowth r hsr
  obtain ⟨d, hd, hv, n, ⟨q⟩⟩ := orderedColors_first_red p rfl (by simpa using hr)
  have hs : d ≤ s := by
    by_contra! hs
    have hbad := hGrowth d hs.le
    linarith
  exact lemma21_of_red_green_tail C hC hf hd (hs.trans hst) ht hlen hs q


end EffectiveDimension.Distance.ProfilePartitionInteger
