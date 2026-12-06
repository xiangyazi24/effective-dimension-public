/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanEntropyPolytope
import EffectiveDimension.Distance.FrostmanAddressRank
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A probability from cumulative quadtree cylinder masses

For the entropy selection argument for Fiedler–Stull, arXiv:2309.11701,
Lemma 39, a half-open subinterval of the unit interval represents each
cylinder, with length equal to its assigned mass. Consistent cumulative
masses identify the corresponding nested sequence of cylinders.
-/

namespace Kolmogorov.PointToSet

open Quadtree MeasureTheory Set
open scoped ENNReal

/-- A cylinder corresponds to the interval between its two cumulative cuts. -/
def frostmanCDFInterval {k : ℕ} (C : FrostmanCDFLevel k) (i : Fin (4 ^ k)) : Set ℝ :=
  Ico (frostmanCDFEval C i.castSucc) (frostmanCDFEval C i.succ)

/-- Each quantile interval lies inside the half-open unit interval. -/
theorem frostmanCDFInterval_subset {k : ℕ} (C : FrostmanCDFLevel k) (i : Fin (4 ^ k)) :
    frostmanCDFInterval C i ⊆ Ico (0 : ℝ) 1 := by
  intro x hx
  exact ⟨(C.1 i.castSucc).2.1.trans hx.1, hx.2.trans_le (C.1 i.succ).2.2⟩

private theorem frostmanCDFInterval_unique {k : ℕ} {C : FrostmanCDFLevel k} {i j : Fin (4 ^ k)}
    {x : ℝ} (hi : x ∈ frostmanCDFInterval C i) (hj : x ∈ frostmanCDFInterval C j) : i = j := by
  have hnot (a b : Fin (4 ^ k)) (ha : x ∈ frostmanCDFInterval C a)
      (hb : x ∈ frostmanCDFInterval C b) : ¬ a < b := by
    intro h
    have hab := frostmanCDFEval_mono C (show a.succ ≤ b.castSucc from Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hab.trans hb.1)) ha.2
  exact le_antisymm (le_of_not_gt (hnot j i hj hi)) (le_of_not_gt (hnot i j hi hj))

private theorem exists_frostmanCDF_cut_above {k : ℕ} (C : FrostmanCDFLevel k) {x : ℝ}
    (hx : x < 1) : ∃ i : ℕ, ∃ hi : i < 4 ^ k, x < frostmanCDFEval C (⟨i, hi⟩ : Fin (4 ^ k)).succ := by
  have hp : 0 < (4 : ℕ) ^ k := by positivity
  let i : Fin (4 ^ k) := ⟨4 ^ k - 1, by omega⟩
  have hi : i.succ = Fin.last (4 ^ k) := by
    apply Fin.ext
    change (4 ^ k - 1) + 1 = 4 ^ k
    omega
  exact ⟨i.val, i.isLt, by rw [hi, frostmanCDFEval_last]; exact hx⟩

private noncomputable def frostmanCDFQuantileOn {k : ℕ} (C : FrostmanCDFLevel k) {x : ℝ}
    (hx : x < 1) : Fin (4 ^ k) := by
  classical
  let h := exists_frostmanCDF_cut_above C hx
  exact ⟨Nat.find h, (Nat.find_spec h).choose⟩

private theorem frostmanCDFQuantileOn_mem {k : ℕ} (C : FrostmanCDFLevel k) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : x ∈ frostmanCDFInterval C (frostmanCDFQuantileOn C hx.2) := by
  classical
  let i := frostmanCDFQuantileOn C hx.2
  let h := exists_frostmanCDF_cut_above C hx.2
  have hfind : i.val = Nat.find h := rfl
  constructor
  · change frostmanCDFEval C i.castSucc ≤ x
    by_cases hi : i.val = 0
    · have hi0 : i.castSucc = 0 := Fin.ext hi
      rw [hi0, frostmanCDFEval_zero]
      exact hx.1
    · by_contra! hlt
      let j : Fin (4 ^ k) := ⟨i.val - 1, by omega⟩
      have hj : j.succ = i.castSucc := by
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega
      have hji : j.val < Nat.find h := by
        rw [← hfind]
        change i.val - 1 < i.val
        omega
      exact Nat.find_min h hji ⟨j.isLt, by rw [hj]; exact hlt⟩
  · exact (Nat.find_spec h).choose_spec

private noncomputable def frostmanCDFQuantile {k : ℕ} (C : FrostmanCDFLevel k) (x : ℝ) : Fin (4 ^ k) :=
  if hx : x ∈ Ico (0 : ℝ) 1 then frostmanCDFQuantileOn C hx.2 else ⟨0, by positivity⟩

private theorem frostmanCDFQuantile_mem {k : ℕ} (C : FrostmanCDFLevel k) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : x ∈ frostmanCDFInterval C (frostmanCDFQuantile C x) := by
  rw [frostmanCDFQuantile, dite_eq_left hx]
  exact frostmanCDFQuantileOn_mem C hx

private theorem frostmanCDFQuantile_eq_iff {k : ℕ} (C : FrostmanCDFLevel k) (i : Fin (4 ^ k)) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : frostmanCDFQuantile C x = i ↔ x ∈ frostmanCDFInterval C i := by
  constructor
  · intro hi
    rw [← hi]
    exact frostmanCDFQuantile_mem C hx
  · intro hi
    exact frostmanCDFInterval_unique (frostmanCDFQuantile_mem C hx) hi

private theorem measurable_frostmanCDFQuantile {k : ℕ} (C : FrostmanCDFLevel k) :
    Measurable (frostmanCDFQuantile C) := by
  classical
  apply measurable_to_countable'
  intro i
  let z : Fin (4 ^ k) := ⟨0, by positivity⟩
  have he : {x | frostmanCDFQuantile C x = i} =
      frostmanCDFInterval C i ∪ (Ico (0 : ℝ) 1)ᶜ ∩ {x | z = i} := by
    ext x
    change (frostmanCDFQuantile C x = i) ↔ _
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · rw [frostmanCDFQuantile_eq_iff C i hx]
      simp only [mem_union, mem_inter_iff, mem_compl_iff, hx, not_true_eq_false,
        false_and, or_false]
    · rw [frostmanCDFQuantile, dite_eq_right hx]
      have hi : x ∉ frostmanCDFInterval C i := fun h => hx (frostmanCDFInterval_subset C i h)
      simp only [mem_union, mem_inter_iff, mem_compl_iff, hi, hx, not_false_eq_true,
        true_and, false_or, Set.mem_ofPred_eq, z]
  change MeasurableSet {x | frostmanCDFQuantile C x = i}
  rw [he]
  by_cases hi : z = i
  · simp only [hi, Set.ofPred_true, inter_univ]
    exact measurableSet_Ico.union measurableSet_Ico.compl
  · simp only [hi, Set.ofPred_false, inter_empty, union_empty]
    exact measurableSet_Ico

/-- Adjacent levels agree at each cut that is a multiple of four. -/
def FrostmanCDFConsistent (A : FrostmanCDFArray) : Prop :=
  ∀ n : ℕ, frostmanCDFPrefix (Nat.le_succ n) (A (n + 1)) = A n

/-- An array satisfying every finite stage is consistent at every pair of levels. -/
theorem frostmanCDFConsistent_of_mem_stages {cap : ∀ n : ℕ, Fin (4 ^ n) → ℚ}
    {A : FrostmanCDFArray} (hA : ∀ N, A ∈ frostmanCDFStage cap N) : FrostmanCDFConsistent A :=
  fun n => (frostmanCDFStage_prefix (hA (n + 1)) (Nat.le_succ n)).symm

private theorem frostmanCDFQuantile_succ {A : FrostmanCDFArray} (hA : FrostmanCDFConsistent A)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (frostmanCDFQuantile (A (n + 1)) x).val =
      4 * (frostmanCDFQuantile (A n) x).val + (frostmanCDFQuantile (A (n + 1)) x).val % 4 := by
  let i := frostmanCDFQuantile (A n) x
  let j := frostmanCDFQuantile (A (n + 1)) x
  have hi : x ∈ frostmanCDFInterval (A n) i := frostmanCDFQuantile_mem (A n) hx
  have hj : x ∈ frostmanCDFInterval (A (n + 1)) j := frostmanCDFQuantile_mem (A (n + 1)) hx
  let cut := frostmanCDFCut (Nat.le_succ n)
  have hcut (v : Fin (4 ^ n + 1)) : (cut v).val = 4 * v.val := by
    change v.val * 4 ^ (n + 1 - n) = 4 * v.val
    rw [show n + 1 - n = 1 by omega, pow_one, Nat.mul_comm]
  have hval (v : Fin (4 ^ n + 1)) : frostmanCDFEval (A (n + 1)) (cut v) = frostmanCDFEval (A n) v :=
    (frostmanCDFEval_prefix (Nat.le_succ n) (A (n + 1)) v).symm.trans (congrArg (fun C => frostmanCDFEval C v) (hA n))
  have hlo : 4 * i.val ≤ j.val := by
    by_contra! hlt
    have horder : j.succ ≤ cut i.castSucc := by
      change j.val + 1 ≤ (cut i.castSucc).val
      rw [hcut]
      change j.val + 1 ≤ 4 * i.val
      omega
    have h := (frostmanCDFEval_mono (A (n + 1)) horder).trans_eq (hval i.castSucc)
    exact (not_lt_of_ge (h.trans hi.1)) hj.2
  have hup : j.val < 4 * (i.val + 1) := by
    by_contra! hle
    have horder : cut i.succ ≤ j.castSucc := by
      change (cut i.succ).val ≤ j.val
      rw [hcut]
      exact hle
    have h := (hval i.succ).symm.trans_le (frostmanCDFEval_mono (A (n + 1)) horder)
    exact (not_lt_of_ge (h.trans hj.1)) hi.2
  change j.val = 4 * i.val + j.val % 4
  omega

/-- Select the quadtree address whose nested cumulative intervals contain the
given point of the unit interval. -/
noncomputable def frostmanCDFAddress (A : FrostmanCDFArray) (x : ℝ) : Address :=
  fun n => ⟨(frostmanCDFQuantile (A (n + 1)) x).val % 4, Nat.mod_lt _ (by decide)⟩

/-- Quantile decoding from the unit interval is measurable. -/
theorem measurable_frostmanCDFAddress (A : FrostmanCDFArray) : Measurable (frostmanCDFAddress A) := by
  apply measurable_pi_iff.mpr
  intro n
  exact (measurable_of_countable (fun i : Fin (4 ^ (n + 1)) =>
    (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))).comp (measurable_frostmanCDFQuantile (A (n + 1)))

private theorem frostmanAddressRank_cdfAddress {A : FrostmanCDFArray} (hA : FrostmanCDFConsistent A)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    frostmanAddressRank (frostmanCDFAddress A x) n = (frostmanCDFQuantile (A n) x).val := by
  induction n with
  | zero =>
    have hi := (frostmanCDFQuantile (A 0) x).isLt
    rw [frostmanAddressRank_zero]
    simp only [pow_zero] at hi
    omega
  | succ n ih =>
    rw [frostmanAddressRank_succ, ih]
    exact (frostmanCDFQuantile_succ hA hx n).symm

/-- The probability induced by sampling cumulative intervals uniformly. -/
noncomputable def frostmanCDFMeasure (A : FrostmanCDFArray) : Measure Address :=
  (volume.restrict (Ico (0 : ℝ) 1)).map (frostmanCDFAddress A)

/-- Quantile decoding pushes the unit probability to a probability on addresses. -/
instance (A : FrostmanCDFArray) : IsProbabilityMeasure (frostmanCDFMeasure A) := by
  constructor
  rw [frostmanCDFMeasure, Measure.map_apply (measurable_frostmanCDFAddress A) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply' measurableSet_Ico, univ_inter, Real.volume_Ico]
  norm_num

/-- Each quadtree cylinder has precisely the mass assigned by the consistent
cumulative array. -/
theorem frostmanCDFMeasure_wordCell {A : FrostmanCDFArray} (hA : FrostmanCDFConsistent A)
    (w : Word) :
    frostmanCDFMeasure A (wordCell w) = ENNReal.ofReal
      (frostmanCDFMass (A w.1) ⟨frostmanAddressRank (extend w) w.1, frostmanAddressRank_lt _ _⟩) := by
  let i : Fin (4 ^ w.1) := ⟨frostmanAddressRank (extend w) w.1, frostmanAddressRank_lt _ _⟩
  have hset : frostmanCDFAddress A ⁻¹' wordCell w ∩ Ico (0 : ℝ) 1 = frostmanCDFInterval (A w.1) i := by
    ext x
    constructor
    · intro hx
      apply (frostmanCDFQuantile_eq_iff (A w.1) i hx.2).mp
      apply Fin.ext
      exact (frostmanAddressRank_cdfAddress hA hx.2 w.1).symm.trans
        (mem_wordCell_iff_frostmanAddressRank.mp hx.1)
    · intro hx
      have hunit := frostmanCDFInterval_subset (A w.1) i hx
      have hidx := (frostmanCDFQuantile_eq_iff (A w.1) i hunit).mpr hx
      exact ⟨mem_wordCell_iff_frostmanAddressRank.mpr
        ((frostmanAddressRank_cdfAddress hA hunit w.1).trans (congrArg Fin.val hidx)), hunit⟩
  rw [frostmanCDFMeasure, Measure.map_apply (measurable_frostmanCDFAddress A) (wordCell_isClosed w).measurableSet,
    Measure.restrict_apply' measurableSet_Ico, hset, frostmanCDFInterval, Real.volume_Ico, frostmanCDFMass]

/-- The mass formula stated directly for the fibre of a finite rank. -/
theorem frostmanCDFMeasure_rankCell {A : FrostmanCDFArray} (hA : FrostmanCDFConsistent A)
    (n : ℕ) (i : Fin (4 ^ n)) :
    frostmanCDFMeasure A {a | frostmanAddressRank a n = i.val} =
      ENNReal.ofReal (frostmanCDFMass (A n) i) := by
  rw [← wordCell_frostmanRankWord, frostmanCDFMeasure_wordCell hA, frostmanRankWord_depth]
  have hi : (⟨frostmanAddressRank (extend (frostmanRankWord n i)) n,
      frostmanAddressRank_lt _ _⟩ : Fin (4 ^ n)) = i := Fin.ext (frostmanAddressRank_rankWord n i)
  rw [hi]

end Kolmogorov.PointToSet
