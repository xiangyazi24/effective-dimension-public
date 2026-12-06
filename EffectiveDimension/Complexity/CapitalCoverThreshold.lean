/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Complexity.ExactCapitalCover
import EffectiveDimension.Complexity.CountablePrefixGrowthCapital
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact-capital and prefix-cover critical multipliers

For a set `E` of paths and a multiplier `r`, `ExactCapitalOn E r` says some finite-root capital
with child sum `r` times the parent strongly succeeds on `E`, and `SubcriticalPrefixCover E r`
says `E` lies in a countable union of sets whose prefix counts grow at rates below `r`.
Subcritical covers give exact capitals at the same `r`; an exact capital at `s` gives a
subcritical cover at every `r > s`. Hence the two infima over `r ≥ 1` coincide
(`sInf_capitalRates_eq_sInf_coverRates`). The multipliers are child-sum multipliers, not
base-two dimension exponents; all constructions are classical.
-/

namespace EffectiveDimension.CapitalCoverThreshold

noncomputable section

open Kolmogorov Filter
open scoped ENNReal Topology

/-- Existential packaging of finite-root, exact-child-equation
and real-valued strong-success interface. -/
def ExactCapitalOn (E : Set CantorSeq) (r : ℝ) : Prop :=
  ∃ D : BitString → ℝ≥0∞,
    D [] ≠ ⊤ ∧
    (∀ w, D (w ++ [false]) + D (w ++ [true]) = ENNReal.ofReal r * D w) ∧
    (∀ x ∈ E,
      Tendsto (fun n => (D (cantorPrefix x n)).toReal) atTop atTop)

/-- Existential packaging of countable cover interface.
Each piece has its own rate, coefficient, and starting length. -/
def SubcriticalPrefixCover (E : Set CantorSeq) (r : ℝ) : Prop :=
  ∃ A : ℕ → Set CantorSeq,
    (E ⊆ ⋃ i, A i) ∧
    (∀ i, ∃ (p C : ℝ) (N : ℕ),
      1 ≤ p ∧ p < r ∧ 0 ≤ C ∧
      ∀ n, N ≤ n →
        (((fun x => cantorPrefix x n) '' A i).ncard : ℝ) ≤ C * p ^ n)

/-- The countable mixture supplies an everywhere-finite capital, hence a
finite root. No uniform gap or uniform growth data are required. -/
theorem subcriticalPrefixCover_to_exactCapitalOn (E : Set CantorSeq) (r : ℝ)
    (h : SubcriticalPrefixCover E r) : ExactCapitalOn E r := by
  obtain ⟨A, hcover, hgrowth⟩ := h
  obtain ⟨D, _hrootBound, hfinite, hchildren, hlim⟩ :=
    CountablePrefixGrowth.prefix_growth_cover_to_exact_capital E A r hcover hgrowth
  exact ⟨D, hfinite [], hchildren, hlim⟩

/-- A capital at s gives a subcritical cover at every strictly larger r.
The explicit cover has p_i = s, C_i = D([]).toReal, and N_i = i. -/
theorem exactCapitalOn_to_subcriticalPrefixCover (E : Set CantorSeq)
    {s r : ℝ} (hs : 1 ≤ s) (hsr : s < r)
    (h : ExactCapitalOn E s) : SubcriticalPrefixCover E r := by
  obtain ⟨D, hroot, hchildren, hlim⟩ := h
  obtain ⟨hcover, hcount⟩ := ExactCapitalCover.exact_real_capital_to_prefix_cover
    E s (by linarith) D hroot hchildren hlim
  refine ⟨ExactCapitalCover.tailAboveOne E D, hcover.subset, ?_⟩
  intro i
  exact ⟨s, (D []).toReal, i, hs, hsr, ENNReal.toReal_nonneg,
    fun n hn => hcount i n hn⟩

/-- Equality of the strict-above-threshold conditions, including q = 1.
Neither side requires a witness at the boundary q. -/
theorem forall_gt_exactCapitalOn_iff_subcriticalPrefixCover
    (E : Set CantorSeq) (q : ℝ) (hq : 1 ≤ q) :
    (∀ r : ℝ, q < r → ExactCapitalOn E r) ↔
      (∀ r : ℝ, q < r → SubcriticalPrefixCover E r) := by
  constructor
  · intro h r hqr
    let s : ℝ := (q + r) / 2
    have hqs : q < s := by dsimp [s]; linarith
    have hsr : s < r := by dsimp [s]; linarith
    exact exactCapitalOn_to_subcriticalPrefixCover E
      (by linarith) hsr (h s hqs)
  · intro h r hqr
    exact subcriticalPrefixCover_to_exactCapitalOn E r (h r hqr)

/-- Nonemptiness comes from counting theorem applied to constant
unit capital at multiplier 2, not from a new word-counting development. -/
theorem subcriticalPrefixCover_of_two_lt (E : Set CantorSeq)
    {r : ℝ} (hr : 2 < r) : SubcriticalPrefixCover E r := by
  refine ⟨fun _ => E, ?_, ?_⟩
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨0, hx⟩
  · intro i
    refine ⟨2, 1, 0, by norm_num, hr, by norm_num, ?_⟩
    intro n _hn
    have hcount := ExactCapitalCover.prefix_ncard_toReal_le_of_one_le
      (q := (2 : ℝ≥0∞)) (D := fun _ => 1)
      (by norm_num) (by simp) (by intro w; norm_num) E n
      (by intro x hx; exact le_rfl)
    simpa using hcount

/-- Admissible raw capital multipliers, restricted explicitly to [1, infinity). -/
def capitalRates (E : Set CantorSeq) : Set ℝ :=
  {r | 1 ≤ r ∧ ExactCapitalOn E r}

/-- Admissible raw countable-cover multipliers with the same lower cutoff. -/
def coverRates (E : Set CantorSeq) : Set ℝ :=
  {r | 1 ≤ r ∧ SubcriticalPrefixCover E r}

/-- Equality of the genuine witness-set infima, not just equality of two
threshold-set definitions. Both sets are nonempty and bounded below. -/
theorem sInf_capitalRates_eq_sInf_coverRates (E : Set CantorSeq) :
    sInf (capitalRates E) = sInf (coverRates E) := by
  have hcover3 : SubcriticalPrefixCover E 3 :=
    subcriticalPrefixCover_of_two_lt E (by norm_num)
  have hcoverNe : (coverRates E).Nonempty := ⟨3, by norm_num, hcover3⟩
  have hcapitalNe : (capitalRates E).Nonempty :=
    ⟨3, by norm_num, subcriticalPrefixCover_to_exactCapitalOn E 3 hcover3⟩
  have hcapitalBdd : BddBelow (capitalRates E) := ⟨1, fun _ hr => hr.1⟩
  have hcoverBdd : BddBelow (coverRates E) := ⟨1, fun _ hr => hr.1⟩
  apply le_antisymm
  · apply le_csInf hcoverNe
    intro r hr
    exact csInf_le hcapitalBdd
      ⟨hr.1, subcriticalPrefixCover_to_exactCapitalOn E r hr.2⟩
  · apply le_csInf hcapitalNe
    intro s hs
    by_contra hnot
    have hslt : s < sInf (coverRates E) := lt_of_not_ge hnot
    let r : ℝ := (s + sInf (coverRates E)) / 2
    have hsr : s < r := by dsimp [r]; linarith
    have hrt : r < sInf (coverRates E) := by dsimp [r]; linarith
    have hr : r ∈ coverRates E :=
      ⟨by linarith [hs.1],
        exactCapitalOn_to_subcriticalPrefixCover E hs.1 hsr hs.2⟩
    have hle : sInf (coverRates E) ≤ r := csInf_le hcoverBdd hr
    linarith

end

end EffectiveDimension.CapitalCoverThreshold
