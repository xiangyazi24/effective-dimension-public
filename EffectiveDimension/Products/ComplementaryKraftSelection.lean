/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryKraftBudget
import Mathlib.Order.KonigLemma
import Mathlib.Data.List.Infix

/-!
# Coherent complementary histories avoiding Kraft deficits

N. Lutz, Section 6, Lemmas 11 and 12. Finite legal histories
avoid all positive-precision deficits below their horizon.
König's infinity lemma produces compatible choices at every
geometric scale, hence a coherent family of interleaved words.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped BigOperators ENNReal

noncomputable section

/-- A legal finite history uses the original zero-or-incompressible
branch test at every completed stage.
N. Lutz, Section 6, complementary blocks. -/
def ComplementaryLegalHistory {n : ℕ} (P : ComplementaryBlockParameters n) :
    ℕ → BitString → Prop
  | 0, u => u = List.replicate n false
  | j + 1, u => ∃ p v : BitString, ComplementaryLegalHistory P j p ∧
      v ∈ complementaryBlockChoices P j p ∧ u = p ++ v

/-- Legal histories have the prescribed accumulated bit lengths.
N. Lutz, Section 6, block geometry. -/
theorem complementaryLegalHistory_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) (u : BitString)
    (hu : ComplementaryLegalHistory P j u) :
    u.length = complementaryStageThreshold P j := by
  induction j generalizing u with
  | zero =>
      change u = List.replicate n false at hu
      rw [hu]
      simp [complementaryStageThreshold, complementaryStageScale]
  | succ j ih =>
      obtain ⟨p, v, hp, hv, rfl⟩ := hu
      rw [List.length_append, ih p hp,
        complementaryBlockChoices_length P j p v hv,
        complementaryStageThreshold_add_block]

/-- A legal history restricted to any earlier stage is legal.
N. Lutz, Section 6, coherent finite histories. -/
theorem complementaryLegalHistory_take {n : ℕ}
    (P : ComplementaryBlockParameters n) {i j : ℕ} (hij : i ≤ j)
    (u : BitString) (hu : ComplementaryLegalHistory P j u) :
    ComplementaryLegalHistory P i
      (u.take (complementaryStageThreshold P i)) := by
  induction j generalizing i u with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      rw [← complementaryLegalHistory_length P 0 u hu, List.take_length]
      exact hu
  | succ j ih =>
      by_cases hi : i = j + 1
      · subst i
        rw [← complementaryLegalHistory_length P (j + 1) u hu, List.take_length]
        exact hu
      · have hij' : i ≤ j := by omega
        obtain ⟨p, v, hp, _, rfl⟩ := hu
        have hlen : complementaryStageThreshold P i ≤ p.length := by
          rw [complementaryLegalHistory_length P j p hp]
          exact complementaryStageThreshold_mono P hij'
        have ht : (p ++ v).take (complementaryStageThreshold P i) =
            p.take (complementaryStageThreshold P i) := by
          rw [List.take_append, Nat.sub_eq_zero_of_le hlen]
          simp
        rw [ht]
        exact ih hij' p hp

/-- The finite law is supported on legal histories, so inequalities
need only hold on those histories.
N. Lutz, Section 6, admissible block probabilities. -/
theorem complementaryHistoryExpectation_mono_legal {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ)
    {f g : BitString → ℝ}
    (h : ∀ u, ComplementaryLegalHistory P j u → f u ≤ g u) :
    complementaryHistoryExpectation P j f ≤
      complementaryHistoryExpectation P j g := by
  induction j generalizing f g with
  | zero => exact h _ rfl
  | succ j ih =>
      simp only [complementaryHistoryExpectation]
      apply ih
      intro u hu
      apply complementaryBlockAverage_mono
      intro v hv
      exact h (u ++ v) ⟨u, v, hu, hv, rfl⟩

/-- A finite legal history avoids every bad event strictly below
its horizon. N. Lutz, Section 6, Lemma 12, finite selection. -/
theorem exists_complementaryKraftHistory {n : ℕ}
    (P : ComplementaryBlockParameters n) (J : ℕ) :
    ∃ u : BitString, ComplementaryLegalHistory P J u ∧
      ∀ r : ℕ, 1 ≤ r → r < complementaryStageScale P J →
        ¬ complementaryKraftBad P r (u.take (n * r)) := by
  classical
  let N := complementaryStageScale P J - 1
  by_contra hnone
  have hpoint (u : BitString) (hu : ComplementaryLegalHistory P J u) :
      (1 : ℝ) ≤ ∑ k ∈ Finset.range N, complementaryKraftBadEvent P (k + 1) u := by
    have hbad : ∃ r : ℕ, 1 ≤ r ∧ r < complementaryStageScale P J ∧
        complementaryKraftBad P r (u.take (n * r)) := by
      by_contra hn
      apply hnone
      refine ⟨u, hu, ?_⟩
      intro r hr hJ hb
      exact hn ⟨r, hr, hJ, hb⟩
    obtain ⟨r, hr, hJ, hb⟩ := hbad
    let k := r - 1
    have hk : k + 1 = r := by dsimp only [k]; omega
    have hmem : k ∈ Finset.range N := by
      apply Finset.mem_range.mpr
      dsimp only [k, N]
      omega
    have hvalue : complementaryKraftBadEvent P (k + 1) u = 1 := by
      rw [hk]
      simp only [complementaryKraftBadEvent, complementaryEventIndicator, hb, ↓reduceIte]
    rw [← hvalue]
    exact Finset.single_le_sum (fun a _ =>
      complementaryEventIndicator_nonneg
        (complementaryKraftBad P (a + 1) (u.take (n * (a + 1))))) hmem
  have hsum : (1 : ℝ) ≤ ∑ k ∈ Finset.range N,
      complementaryHistoryExpectation P J (complementaryKraftBadEvent P (k + 1)) := by
    calc
      _ = complementaryHistoryExpectation P J (fun _ => 1) :=
        (complementaryHistoryExpectation_const P J 1).symm
      _ ≤ complementaryHistoryExpectation P J
          (fun u => ∑ k ∈ Finset.range N, complementaryKraftBadEvent P (k + 1) u) :=
        complementaryHistoryExpectation_mono_legal P J hpoint
      _ = _ := complementaryHistoryExpectation_sum P J _ _
  have hbudget : (∑ k ∈ Finset.range N,
      complementaryHistoryExpectation P J (complementaryKraftBadEvent P (k + 1))) ≤
        1 / 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range N,
          ((1 : ℝ) / 2) ^ complementaryKraftDeficit (k + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hJ : k + 1 < complementaryStageScale P J := by
          dsimp only [N] at hk'
          omega
        exact complementaryKraftBadEvent_le P J (k + 1) (by omega) hJ
      _ ≤ _ := complementaryKraftBudget_sum_le N
  linarith only [hsum, hbudget]

/-- The finite type of legal histories avoiding every preceding
precision deficit. N. Lutz, Section 6, finite truncations. -/
def ComplementaryKraftLevel {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :=
  {u : BitString // ComplementaryLegalHistory P j u ∧
    ∀ r : ℕ, 1 ≤ r → r < complementaryStageScale P j →
      ¬ complementaryKraftBad P r (u.take (n * r))}

instance complementaryKraftLevel_finite {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    Finite (ComplementaryKraftLevel P j) := by
  let f : ComplementaryKraftLevel P j →
      ↥(stringsOfLength (complementaryStageThreshold P j)) :=
    fun u => ⟨u.1, (mem_stringsOfLength _ _).mpr
      (complementaryLegalHistory_length P j u.1 u.2.1)⟩
  apply Finite.of_injective f
  intro a b hab
  apply Subtype.ext
  have h2 : (f a).1 = (f b).1 := congrArg Subtype.val hab
  exact h2

instance complementaryKraftLevel_nonempty {n : ℕ}
    (P : ComplementaryBlockParameters n) (j : ℕ) :
    Nonempty (ComplementaryKraftLevel P j) := by
  obtain ⟨u, hu⟩ := exists_complementaryKraftHistory P j
  exact ⟨⟨u, hu⟩⟩

/-- Restriction from one good finite horizon to an earlier horizon.
N. Lutz, Section 6, the inverse system of histories. -/
def complementaryKraftProject {n : ℕ}
    (P : ComplementaryBlockParameters n) {i j : ℕ} (hij : i ≤ j)
    (u : ComplementaryKraftLevel P j) : ComplementaryKraftLevel P i := by
  refine ⟨u.1.take (complementaryStageThreshold P i),
    complementaryLegalHistory_take P hij u.1 u.2.1, ?_⟩
  intro r hr hri
  have hrj : r < complementaryStageScale P j :=
    hri.trans_le (complementaryScale_monotone P.ratio P.ratio_pos hij)
  have hlen : n * r ≤ complementaryStageThreshold P i :=
    Nat.mul_le_mul_left n hri.le
  rw [List.take_take, min_eq_left hlen]
  exact u.2.2 r hr hrj

/-- The good-history restrictions compose and each level is finite
and nonempty. König's lemma gives a compatible infinite sequence.
N. Lutz, Section 6, Lemma 12, global selection. -/
theorem exists_complementaryKraftStageBranch {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ Y : ℕ → BitString,
      (∀ j, ComplementaryLegalHistory P j (Y j)) ∧
      (∀ {i j : ℕ}, i ≤ j →
        (Y j).take (complementaryStageThreshold P i) = Y i) ∧
      (∀ j r, 1 ≤ r → r < complementaryStageScale P j →
        ¬ complementaryKraftBad P r ((Y j).take (n * r))) := by
  classical
  have hrefl (i : ℕ) (a : ComplementaryKraftLevel P i) :
      complementaryKraftProject P (le_refl i) a = a := by
    apply Subtype.ext
    change a.1.take (complementaryStageThreshold P i) = a.1
    rw [← complementaryLegalHistory_length P i a.1 a.2.1, List.take_length]
  have htrans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
      (a : ComplementaryKraftLevel P k) :
      complementaryKraftProject P hij (complementaryKraftProject P hjk a) =
        complementaryKraftProject P (hij.trans hjk) a := by
    apply Subtype.ext
    change (a.1.take (complementaryStageThreshold P j)).take
        (complementaryStageThreshold P i) =
      a.1.take (complementaryStageThreshold P i)
    rw [List.take_take, min_eq_left (complementaryStageThreshold_mono P hij)]
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite
    (α := ComplementaryKraftLevel P)
    (fun {i j} hij => complementaryKraftProject P (i := i) (j := j) hij)
    (fun {i} a => hrefl i a)
    (fun _ _ _ hij hjk a => htrans hij hjk a)
    (fun _ _ => Set.toFinite _)
  refine ⟨fun j => (f j).1, fun j => (f j).2.1, ?_, ?_⟩
  · intro i j hij
    exact congrArg Subtype.val (hf hij)
  · intro j r hr hJ
    exact (f j).2.2 r hr hJ

private theorem complementaryKraftCoverStage_exists {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) :
    ∃ j, r ≤ complementaryStageScale P j := by
  exact ((complementaryScale_tendsto P.ratio P.ratio_pos).eventually_ge_atTop r).exists

private def complementaryKraftCoverStage {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) : ℕ :=
  Nat.find (complementaryKraftCoverStage_exists P r)

private theorem complementaryKraftCoverStage_spec {n : ℕ}
    (P : ComplementaryBlockParameters n) (r : ℕ) :
    r ≤ complementaryStageScale P (complementaryKraftCoverStage P r) :=
  Nat.find_spec (complementaryKraftCoverStage_exists P r)

private theorem complementaryKraftCoverStage_le {n : ℕ}
    (P : ComplementaryBlockParameters n) {r j : ℕ}
    (h : r ≤ complementaryStageScale P j) :
    complementaryKraftCoverStage P r ≤ j := by
  unfold complementaryKraftCoverStage
  exact Nat.find_min' _ h

private def complementaryKraftInterpolated {n : ℕ}
    (P : ComplementaryBlockParameters n) (Y : ℕ → BitString) (r : ℕ) :
    BitString :=
  (Y (complementaryKraftCoverStage P r)).take (n * r)

private theorem complementaryKraftInterpolated_length {n : ℕ}
    (P : ComplementaryBlockParameters n) (Y : ℕ → BitString)
    (hY : ∀ j, ComplementaryLegalHistory P j (Y j)) (r : ℕ) :
    (complementaryKraftInterpolated P Y r).length = n * r := by
  unfold complementaryKraftInterpolated
  rw [List.length_take, complementaryLegalHistory_length P _ _ (hY _)]
  exact min_eq_left (Nat.mul_le_mul_left n (complementaryKraftCoverStage_spec P r))

private theorem complementaryKraftInterpolated_eq_take {n : ℕ}
    (P : ComplementaryBlockParameters n) (Y : ℕ → BitString)
    (hproj : ∀ {i j : ℕ}, i ≤ j →
      (Y j).take (complementaryStageThreshold P i) = Y i)
    {r j : ℕ} (hrj : r ≤ complementaryStageScale P j) :
    complementaryKraftInterpolated P Y r = (Y j).take (n * r) := by
  unfold complementaryKraftInterpolated
  rw [← hproj (complementaryKraftCoverStage_le P hrj)]
  rw [List.take_take]
  have h : n * r ≤
      complementaryStageThreshold P (complementaryKraftCoverStage P r) :=
    Nat.mul_le_mul_left n (complementaryKraftCoverStage_spec P r)
  rw [min_eq_left h]

/-- The global Kraft choice has the same legal stage alternatives as
the complementary construction and retains almost all visible literal
bits relative to the joined oracle at every positive precision.
N. Lutz, Section 6, Lemmas 11 and 12.
This theorem is an information lower bound, not yet the ordinary
description-length estimate of Lemma 12. -/
theorem exists_complementaryKraftCoherentWords {n : ℕ}
    (P : ComplementaryBlockParameters n) :
    ∃ W : CoherentInterleavedWords n,
      W.word (complementaryStageScale P 0) = List.replicate n false ∧
      (∀ j, ∃ v ∈ complementaryBlockChoices P j (W.word (complementaryStageScale P j)),
        W.word (complementaryStageScale P (j + 1)) =
          W.word (complementaryStageScale P j) ++ v) ∧
      (∀ r : ℕ, 1 ≤ r →
        complementaryPrecisionRandomBits P r (W.word r) ≤
          oracleComplexity (complementaryJoinedOracle P) (W.word r) +
            (complementaryPrecisionStage P r + 1) + complementaryKraftDeficit r) := by
  obtain ⟨Y, hY, hproj, hgood⟩ := exists_complementaryKraftStageBranch P
  let W : CoherentInterleavedWords n :=
    { word := complementaryKraftInterpolated P Y
      word_length := complementaryKraftInterpolated_length P Y hY
      word_isPrefix := by
        intro r s hrs
        apply List.prefix_iff_eq_take.mpr
        change complementaryKraftInterpolated P Y r =
          (complementaryKraftInterpolated P Y s).take
            (complementaryKraftInterpolated P Y r).length
        rw [complementaryKraftInterpolated_length P Y hY r]
        have hr := complementaryKraftInterpolated_eq_take P Y hproj
          (hrs.trans (complementaryKraftCoverStage_spec P s))
        have hs := complementaryKraftInterpolated_eq_take P Y hproj
          (complementaryKraftCoverStage_spec P s)
        rw [hr, hs, List.take_take, min_eq_left (Nat.mul_le_mul_left n hrs)] }
  have hstage (j : ℕ) : W.word (complementaryStageScale P j) = Y j := by
    change complementaryKraftInterpolated P Y (complementaryStageScale P j) = Y j
    rw [complementaryKraftInterpolated_eq_take P Y hproj (j := j) le_rfl]
    change (Y j).take (complementaryStageThreshold P j) = Y j
    rw [← complementaryLegalHistory_length P j (Y j) (hY j), List.take_length]
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [hstage]
    exact hY 0
  · intro j
    obtain ⟨p, v, hp, hv, heq⟩ := hY (j + 1)
    have htake := hproj (Nat.le_succ j)
    rw [heq, ← complementaryLegalHistory_length P j p hp, List.take_left] at htake
    subst p
    simp only [hstage]
    exact ⟨v, hv, heq⟩
  · intro r hr
    have hj := (complementaryPrecisionStage_spec P r hr).2
    have hw : W.word r =
        (Y (complementaryPrecisionStage P r + 1)).take (n * r) :=
      complementaryKraftInterpolated_eq_take P Y hproj hj.le
    have hb := hgood (complementaryPrecisionStage P r + 1) r hr hj
    rw [← hw] at hb
    exact Nat.le_of_not_gt hb

end

end Kolmogorov.PointToSet
