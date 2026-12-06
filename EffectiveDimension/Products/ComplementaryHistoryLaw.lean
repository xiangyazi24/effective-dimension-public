/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryKraftCounting
import EffectiveDimension.Products.ComplementaryBlocks
import Mathlib.Data.List.Infix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite distributions on complementary block histories

N. Lutz, Section 6, Lemmas 11 and 12. A stage keeps the original
joint-complexity test, but its random branch ranges over all admissible
words. Iterated finite averages give normalized probabilities, with
consistent marginal probabilities at all earlier prefix lengths.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped BigOperators ENNReal

noncomputable section

/-- The legal block choices for a given accumulated word.
N. Lutz, Section 6, zero and incompressible alternatives. -/
def complementaryBlockChoices {n : ℕ} (P : ComplementaryBlockParameters n)
    (j : ℕ) (u : BitString) : Finset BitString := by
  classical
  exact if complementaryStageThreshold P j <
      complementaryStageJointComplexity P j u then
    {List.replicate (complementaryBlockBitLength P j) false}
  else
    complementaryAdmissibleWords (complementaryJoinedOracle P) u
      (complementaryBlockBitLength P j)

/-- Each stage has a legal continuation, including empty blocks.
N. Lutz, Section 6, construction of complementary words. -/
theorem complementaryBlockChoices_nonempty {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString) :
    (complementaryBlockChoices P j u).Nonempty := by
  classical
  unfold complementaryBlockChoices
  split_ifs
  · exact ⟨_, Finset.mem_singleton_self _⟩
  · exact complementaryAdmissibleWords_nonempty _ _ _

/-- All choices in a stage have the prescribed length.
N. Lutz, Section 6, block lengths. -/
theorem complementaryBlockChoices_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u v : BitString)
    (hv : v ∈ complementaryBlockChoices P j u) :
    v.length = complementaryBlockBitLength P j := by
  classical
  unfold complementaryBlockChoices at hv
  split_ifs at hv
  · rw [Finset.mem_singleton.mp hv, List.length_replicate]
  · exact (mem_complementaryAdmissibleWords _ _ _ _).mp hv |>.1

/-- The accumulated bit lengths telescope across a block.
N. Lutz, Section 6, geometric scales. -/
theorem complementaryStageThreshold_add_block {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    complementaryStageThreshold P j + complementaryBlockBitLength P j =
      complementaryStageThreshold P (j + 1) := by
  have hmono := complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ j)
  unfold complementaryStageThreshold complementaryBlockBitLength
    complementaryBlockGap complementaryStageScale
  rw [← Nat.mul_add, Nat.add_sub_of_le hmono]

/-- Averaging a function of the next accumulated word over the legal
choices of one block. N. Lutz, Section 6, finite conditional probability. -/
def complementaryBlockAverage {n : ℕ} (P : ComplementaryBlockParameters n)
    (j : ℕ) (f : BitString → ℝ) (u : BitString) : ℝ :=
  (∑ v ∈ complementaryBlockChoices P j u, f (u ++ v)) /
    ((complementaryBlockChoices P j u).card : ℝ)

private theorem complementaryBlockChoice_card_pos {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString) :
    (0 : ℝ) < ((complementaryBlockChoices P j u).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr (complementaryBlockChoices_nonempty P j u)

/-- The constant function has its own value as its stage average.
N. Lutz, Section 6, normalization of a block law. -/
theorem complementaryBlockAverage_const {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString) (c : ℝ) :
    complementaryBlockAverage P j (fun _ => c) u = c := by
  unfold complementaryBlockAverage
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact (div_eq_iff (complementaryBlockChoice_card_pos P j u).ne').2
    (mul_comm _ _)

/-- Monotonicity of a block average on its finite support.
N. Lutz, Section 6, finite probability. -/
theorem complementaryBlockAverage_mono {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString)
    {f g : BitString → ℝ}
    (h : ∀ v ∈ complementaryBlockChoices P j u, f (u ++ v) ≤ g (u ++ v)) :
    complementaryBlockAverage P j f u ≤ complementaryBlockAverage P j g u := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h)
    (complementaryBlockChoice_card_pos P j u).le

/-- Linearity of a block average under addition.
N. Lutz, Section 6, finite probability. -/
theorem complementaryBlockAverage_add {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString)
    (f g : BitString → ℝ) :
    complementaryBlockAverage P j (fun v => f v + g v) u =
      complementaryBlockAverage P j f u + complementaryBlockAverage P j g u := by
  unfold complementaryBlockAverage
  rw [Finset.sum_add_distrib, add_div]

/-- Linearity of a block average under scalar multiplication.
N. Lutz, Section 6, finite probability. -/
theorem complementaryBlockAverage_mul {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString)
    (f : BitString → ℝ) (c : ℝ) :
    complementaryBlockAverage P j (fun v => c * f v) u =
      c * complementaryBlockAverage P j f u := by
  unfold complementaryBlockAverage
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Iterated stage averages, starting with the prescribed n zero bits.
N. Lutz, Section 6, finite distributions on legal histories. -/
def complementaryHistoryExpectation {n : ℕ} (P : ComplementaryBlockParameters n) :
    ℕ → (BitString → ℝ) → ℝ
  | 0, f => f (List.replicate n false)
  | j + 1, f => complementaryHistoryExpectation P j
      (complementaryBlockAverage P j f)

/-- The finite history law is normalized.
N. Lutz, Section 6, total history mass. -/
theorem complementaryHistoryExpectation_const {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (c : ℝ) :
    complementaryHistoryExpectation P j (fun _ => c) = c := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [complementaryHistoryExpectation]
      have h : complementaryBlockAverage P j (fun _ => c) =
          fun _ => c := by
        funext u
        exact complementaryBlockAverage_const P j u c
      rw [h, ih]

/-- The law at stage j is supported on words of length n r_j.
Only the values of an integrand on that support matter.
N. Lutz, Section 6, finite history distributions. -/
theorem complementaryHistoryExpectation_mono {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ)
    {f g : BitString → ℝ}
    (h : ∀ u : BitString, u.length = complementaryStageThreshold P j →
      f u ≤ g u) :
    complementaryHistoryExpectation P j f ≤
      complementaryHistoryExpectation P j g := by
  induction j generalizing f g with
  | zero =>
      apply h
      simp [complementaryStageThreshold, complementaryStageScale]
  | succ j ih =>
      simp only [complementaryHistoryExpectation]
      apply ih
      intro u hu
      apply complementaryBlockAverage_mono
      intro v hv
      apply h
      rw [List.length_append, hu, complementaryBlockChoices_length P j u v hv,
        complementaryStageThreshold_add_block]

/-- Extensionality on the prescribed stage length.
N. Lutz, Section 6, finite history probabilities. -/
theorem complementaryHistoryExpectation_congr {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ)
    {f g : BitString → ℝ}
    (h : ∀ u : BitString, u.length = complementaryStageThreshold P j →
      f u = g u) :
    complementaryHistoryExpectation P j f =
      complementaryHistoryExpectation P j g :=
  le_antisymm
    (complementaryHistoryExpectation_mono P j fun u hu => (h u hu).le)
    (complementaryHistoryExpectation_mono P j fun u hu => (h u hu).ge)

/-- Finite history expectations preserve addition.
N. Lutz, Section 6, finite event bounds. -/
theorem complementaryHistoryExpectation_add {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (f g : BitString → ℝ) :
    complementaryHistoryExpectation P j (fun u => f u + g u) =
      complementaryHistoryExpectation P j f +
        complementaryHistoryExpectation P j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
      simp only [complementaryHistoryExpectation]
      have h : complementaryBlockAverage P j (fun u => f u + g u) =
          fun u => complementaryBlockAverage P j f u +
            complementaryBlockAverage P j g u := by
        funext u
        exact complementaryBlockAverage_add P j u f g
      rw [h, ih]

/-- Finite history expectations preserve scalar multiplication.
N. Lutz, Section 6, cylinder probabilities. -/
theorem complementaryHistoryExpectation_mul {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (f : BitString → ℝ) (c : ℝ) :
    complementaryHistoryExpectation P j (fun u => c * f u) =
      c * complementaryHistoryExpectation P j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
      simp only [complementaryHistoryExpectation]
      have h : complementaryBlockAverage P j (fun u => c * f u) =
          fun u => c * complementaryBlockAverage P j f u := by
        funext u
        exact complementaryBlockAverage_mul P j u f c
      rw [h, ih]

/-- A real indicator of a proposition.
N. Lutz, Section 6, event masses. -/
def complementaryEventIndicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

/-- The probability of a prefix cylinder in a finite stage law.
N. Lutz, Section 6, Kraft counting of observed words. -/
def complementaryHistoryCylinder {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString) : ℝ :=
  complementaryHistoryExpectation P j
    (fun v => complementaryEventIndicator (u <+: v))

/-- At any finite stage, the probability of a cylinder lies in [0,1].
N. Lutz, Section 6, finite history probabilities. -/
theorem complementaryHistoryCylinder_bounds {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString) :
    0 ≤ complementaryHistoryCylinder P j u ∧
      complementaryHistoryCylinder P j u ≤ 1 := by
  constructor
  · rw [← complementaryHistoryExpectation_const P j 0]
    unfold complementaryHistoryCylinder
    apply complementaryHistoryExpectation_mono
    intro v _
    unfold complementaryEventIndicator
    split_ifs <;> norm_num
  · rw [← complementaryHistoryExpectation_const P j 1]
    unfold complementaryHistoryCylinder
    apply complementaryHistoryExpectation_mono
    intro v _
    unfold complementaryEventIndicator
    split_ifs <;> norm_num

/-- Marginalization across one later block preserves expectations of
functions of any earlier prefix. N. Lutz, Section 6, consistent laws. -/
theorem complementaryHistoryExpectation_take_succ {n : ℕ}
    (P : ComplementaryBlockParameters n) (j k : ℕ)
    (hk : k ≤ complementaryStageThreshold P j) (f : BitString → ℝ) :
    complementaryHistoryExpectation P (j + 1) (fun u => f (u.take k)) =
      complementaryHistoryExpectation P j (fun u => f (u.take k)) := by
  rw [complementaryHistoryExpectation]
  apply complementaryHistoryExpectation_congr
  intro u hu
  have htake (v : BitString) : (u ++ v).take k = u.take k := by
    have hku : k ≤ u.length := hu ▸ hk
    rw [List.take_append, Nat.sub_eq_zero_of_le hku]
    simp
  calc
    _ = complementaryBlockAverage P j (fun _ => f (u.take k)) u := by
      unfold complementaryBlockAverage
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      show f ((u ++ v).take k) = f (u.take k)
      rw [htake]
    _ = _ := complementaryBlockAverage_const P j u _

/-- A cylinder at an observed length already reached by a stage has
the same mass at every subsequent stage.
N. Lutz, Section 6, consistent prefix marginals. -/
theorem complementaryHistoryCylinder_succ_of_le {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString)
    (hu : u.length ≤ complementaryStageThreshold P j) :
    complementaryHistoryCylinder P (j + 1) u =
      complementaryHistoryCylinder P j u := by
  unfold complementaryHistoryCylinder
  rw [complementaryHistoryExpectation]
  apply complementaryHistoryExpectation_congr
  intro w hw
  have hprefix (v : BitString) : (u <+: w ++ v) ↔ (u <+: w) :=
    List.isPrefix_append_of_length (hw ▸ hu)
  calc
    _ = complementaryBlockAverage P j
          (fun _ => complementaryEventIndicator (u <+: w)) w := by
      unfold complementaryBlockAverage
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      show complementaryEventIndicator (u <+: w ++ v) =
        complementaryEventIndicator (u <+: w)
      rw [hprefix v]
    _ = _ := complementaryBlockAverage_const P j w _

/-- The probability of a visible segment in a legal next block.
N. Lutz, Section 6, conditional cylinder mass. -/
def complementaryBlockCylinder {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u v : BitString) : ℝ := by
  classical
  exact (((complementaryBlockChoices P j u).filter
    (fun b => v <+: b)).card : ℝ) /
      ((complementaryBlockChoices P j u).card : ℝ)

/-- Probability of a block cylinder is at most one.
N. Lutz, Section 6, conditional probabilities. -/
theorem complementaryBlockCylinder_le_one {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u v : BitString) :
    complementaryBlockCylinder P j u v ≤ 1 := by
  classical
  unfold complementaryBlockCylinder
  apply (div_le_iff₀ (complementaryBlockChoice_card_pos P j u)).2
  rw [one_mul]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- In an incompressible stage, a visible segment of t bits has
conditional probability at most 2 * 2^(-t).
N. Lutz, Section 6, Lemma 12, partial-block probabilities. -/
theorem complementaryBlockCylinder_random_le {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u v : BitString)
    (hz : ¬ complementaryStageThreshold P j <
      complementaryStageJointComplexity P j u)
    (hv : v.length ≤ complementaryBlockBitLength P j) :
    complementaryBlockCylinder P j u v * (2 : ℝ) ^ v.length ≤ 2 := by
  unfold complementaryBlockCylinder complementaryBlockChoices
  simp only [hz, ↓reduceIte]
  exact complementaryAdmissibleCylinder_le
    (complementaryJoinedOracle P) u v (complementaryBlockBitLength P j) hv

private theorem complementary_append_prefix_iff
    (u p v b : BitString) (hlen : u.length = p.length) :
    (u ++ v <+: p ++ b) ↔ p = u ∧ v <+: b := by
  constructor
  · intro h
    have he : u ++ v ++ (p ++ b).drop (u ++ v).length = p ++ b :=
      List.prefix_iff_eq_append.mp h
    rw [List.append_assoc] at he
    have htake := congrArg (List.take u.length) he
    rw [List.take_left, hlen, List.take_left] at htake
    have hp : p = u := htake.symm
    subst p
    exact ⟨rfl, ⟨_, List.append_cancel_left he⟩⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by simp only [List.append_assoc, ht]⟩

/-- Exact multiplication of a preceding cylinder by the conditional
cylinder of a partial next block. No independence assumption about
the complexity-dependent stage switch is needed.
N. Lutz, Section 6, Lemma 12, cylinder product. -/
theorem complementaryHistoryCylinder_append {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u v : BitString)
    (hu : u.length = complementaryStageThreshold P j) :
    complementaryHistoryCylinder P (j + 1) (u ++ v) =
      complementaryHistoryCylinder P j u *
        complementaryBlockCylinder P j u v := by
  classical
  unfold complementaryHistoryCylinder
  rw [complementaryHistoryExpectation]
  rw [mul_comm]
  rw [← complementaryHistoryExpectation_mul]
  apply complementaryHistoryExpectation_congr
  intro p hp
  have heq (b : BitString) :
      (u ++ v <+: p ++ b) ↔ p = u ∧ v <+: b :=
    complementary_append_prefix_iff u p v b (hu.trans hp.symm)
  have hprefix : (u <+: p) ↔ p = u := by
    constructor
    · intro h
      have ht := List.prefix_iff_eq_take.mp h
      rw [hu, ← hp, List.take_length] at ht
      exact ht.symm
    · intro h
      subst p
      exact List.prefix_refl _
  by_cases hpu : p = u
  · subst p
    unfold complementaryBlockAverage complementaryBlockCylinder
      complementaryEventIndicator
    simp only [List.prefix_refl u, ↓reduceIte, mul_one]
    simp only [heq, eq_self, true_and]
    have hcount :
        (∑ b ∈ complementaryBlockChoices P j u,
          if v <+: b then (1 : ℝ) else 0) =
          (((complementaryBlockChoices P j u).filter
            (fun b => v <+: b)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    rw [hcount]
  · unfold complementaryBlockAverage complementaryEventIndicator
    have hn : ¬ (u <+: p) := fun h => hpu (hprefix.mp h)
    simp only [hn, ↓reduceIte, mul_zero]
    have hfalse (b : BitString) : ¬ (u ++ v <+: p ++ b) :=
      fun h => hpu (heq b |>.mp h |>.1)
    simp [hfalse]

/-- Number of random-branch bits visible in a complete stage word.
The selector is evaluated at its actual preceding prefix.
N. Lutz, Section 6, literal bit budget. -/
def complementaryHistoryRandomBits {n : ℕ} (P : ComplementaryBlockParameters n) :
    ℕ → BitString → ℕ
  | 0, _ => 0
  | j + 1, u =>
      let p := u.take (complementaryStageThreshold P j)
      complementaryHistoryRandomBits P j p +
        if complementaryStageThreshold P j <
            complementaryStageJointComplexity P j p then 0
        else complementaryBlockBitLength P j

/-- At a stage boundary, its word's probability times 2 to the number
of visible random bits is at most 2 to the number of stages.
N. Lutz, Section 6, Lemma 12, global cylinder estimate. -/
theorem complementaryHistoryCylinder_scaled_le {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString)
    (hu : u.length = complementaryStageThreshold P j) :
    complementaryHistoryCylinder P j u *
        (2 : ℝ) ^ complementaryHistoryRandomBits P j u ≤ (2 : ℝ) ^ j := by
  induction j generalizing u with
  | zero =>
      simpa [complementaryHistoryRandomBits] using
        (complementaryHistoryCylinder_bounds P 0 u).2
  | succ j ih =>
      have hlen : complementaryStageThreshold P j ≤ u.length := by
        rw [hu, ← complementaryStageThreshold_add_block]
        omega
      let p := u.take (complementaryStageThreshold P j)
      let v := u.drop (complementaryStageThreshold P j)
      have hp : p.length = complementaryStageThreshold P j := by
        simp only [p, List.length_take, min_eq_left hlen]
      have hv : v.length = complementaryBlockBitLength P j := by
        simp only [v, List.length_drop, hu, ← complementaryStageThreshold_add_block]
        omega
      have hsplit : p ++ v = u := List.take_append_drop _ _
      have hc : complementaryHistoryCylinder P (j + 1) u =
          complementaryHistoryCylinder P j p * complementaryBlockCylinder P j p v := by
        rw [← hsplit]
        exact complementaryHistoryCylinder_append P j p v hp
      have hprev := ih p hp
      have hprev0 : 0 ≤ complementaryHistoryCylinder P j p *
          (2 : ℝ) ^ complementaryHistoryRandomBits P j p :=
        mul_nonneg (complementaryHistoryCylinder_bounds P j p).1 (by positivity)
      by_cases hz : complementaryStageThreshold P j <
          complementaryStageJointComplexity P j p
      · have hbits : complementaryHistoryRandomBits P (j + 1) u =
            complementaryHistoryRandomBits P j p := by
          simp only [complementaryHistoryRandomBits, p, hz, ↓reduceIte, Nat.add_zero]
        have hnext := complementaryBlockCylinder_le_one P j p v
        rw [hc, hbits, pow_succ]
        calc
          _ = (complementaryHistoryCylinder P j p *
              (2 : ℝ) ^ complementaryHistoryRandomBits P j p) *
              complementaryBlockCylinder P j p v := by ring
          _ ≤ (complementaryHistoryCylinder P j p *
              (2 : ℝ) ^ complementaryHistoryRandomBits P j p) * 1 :=
            mul_le_mul_of_nonneg_left hnext hprev0
          _ ≤ (2 : ℝ) ^ j * 2 := by
            rw [mul_one]
            exact hprev.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
      · have hbits : complementaryHistoryRandomBits P (j + 1) u =
            complementaryHistoryRandomBits P j p + v.length := by
          simp only [complementaryHistoryRandomBits, p, hz, ↓reduceIte, hv]
        have hnext := complementaryBlockCylinder_random_le P j p v hz hv.le
        rw [hc, hbits, pow_add, pow_succ]
        calc
          _ = (complementaryHistoryCylinder P j p *
              (2 : ℝ) ^ complementaryHistoryRandomBits P j p) *
              (complementaryBlockCylinder P j p v * (2 : ℝ) ^ v.length) := by ring
          _ ≤ (complementaryHistoryCylinder P j p *
              (2 : ℝ) ^ complementaryHistoryRandomBits P j p) * 2 :=
            mul_le_mul_of_nonneg_left hnext hprev0
          _ ≤ (2 : ℝ) ^ j * 2 :=
            mul_le_mul_of_nonneg_right hprev (by norm_num)

end

end Kolmogorov.PointToSet
