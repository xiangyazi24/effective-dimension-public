/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmLemmaB3

/-! # Shmerkin, Lemma B.3: finite heavy families

The selection argument applies to any measurable family in a probability space,
independently of the geometry of the plates.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

private theorem shm_sq_sum_measureReal_le_sum_inter {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {ι : Type*}
    (F : Finset ι) (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    (∑ i ∈ F, ν.real (A i)) ^ 2 ≤ ∑ i ∈ F, ∑ j ∈ F, ν.real (A i ∩ A j) := by
  classical
  set f : X → ℝ := fun y => ∑ i ∈ F, (A i).indicator 1 y with hf
  have hfm : Measurable f := Finset.measurable_sum _ fun i _ => measurable_one.indicator (hA i)
  have hbd : ∀ y, ‖f y‖ ≤ (F.card : ℝ) := by
    intro y
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ F, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            by_cases h : y ∈ A i <;> simp [h]
      _ = F.card := by simp
  have hmem : MemLp f 2 ν := MemLp.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hbd)
  have hvar := ProbabilityTheory.variance_nonneg f ν
  rw [ProbabilityTheory.variance_eq_sub hmem] at hvar
  have hint : ∀ s, MeasurableSet s → Integrable (s.indicator (1 : X → ℝ)) ν :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  have h1 : ∫ y, f y ∂ν = ∑ i ∈ F, ν.real (A i) := by
    rw [hf, integral_finsetSum _ fun i _ => hint _ (hA i)]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hA i)
  have h2 : ∫ y, (f ^ 2) y ∂ν = ∑ i ∈ F, ∑ j ∈ F, ν.real (A i ∩ A j) := by
    have hpt : f ^ 2 = fun y => ∑ i ∈ F, ∑ j ∈ F, (A i ∩ A j).indicator 1 y := by
      funext y
      simp only [Pi.pow_apply, hf, sq, Finset.sum_mul_sum, inter_indicator_one, Pi.mul_apply]
    rw [hpt, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint _ ((hA i).inter (hA j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint _ ((hA i).inter (hA j))]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one ((hA i).inter (hA j))
  rw [h1, h2] at hvar
  linarith

/-- The counting step of Lemma B.3: sets of mass `≥ a` with pairwise overlaps `≤ a²/4` number at most `2/a`. -/
private theorem shm_card_mul_le_two_of_pairwise {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {ι : Type*}
    (F : Finset ι) (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) {a : ℝ} (ha : 0 < a)
    (hlarge : ∀ i ∈ F, a ≤ ν.real (A i))
    (hpair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ν.real (A i ∩ A j) ≤ a ^ 2 / 4) :
    (F.card : ℝ) * a ≤ 2 := by
  classical
  set S := ∑ i ∈ F, ν.real (A i)
  set m := (F.card : ℝ)
  have hS : m * a ≤ S := by
    have := Finset.card_nsmul_le_sum F (fun i => ν.real (A i)) a hlarge
    rwa [nsmul_eq_mul] at this
  have hdiag : ∑ i ∈ F, ∑ j ∈ F, ν.real (A i ∩ A j) ≤ S + m * (m * (a ^ 2 / 4)) := by
    calc
      _ = ∑ i ∈ F, (ν.real (A i) + ∑ j ∈ F.erase i, ν.real (A i ∩ A j)) :=
          Finset.sum_congr rfl fun i hi => by rw [← Finset.add_sum_erase _ _ hi, inter_self]
      _ ≤ ∑ i ∈ F, (ν.real (A i) + m * (a ^ 2 / 4)) := by
          refine Finset.sum_le_sum fun i hi => add_le_add le_rfl ?_
          calc
            _ ≤ ∑ _j ∈ F.erase i, a ^ 2 / 4 := Finset.sum_le_sum fun j hj =>
                hpair i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
            _ ≤ m * (a ^ 2 / 4) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                gcongr
                simp only [m]; exact_mod_cast (Finset.card_erase_le : (F.erase i).card ≤ F.card)
      _ = S + m * (m * (a ^ 2 / 4)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hL2 := shm_sq_sum_measureReal_le_sum_inter (ν := ν) F A hA
  by_contra hcon
  push Not at hcon
  have hS2 : 2 < S := hcon.trans_le hS
  have hm0 : 0 ≤ m * a := by positivity
  have hsq : (m * a) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hm0 hS 2
  have : S ^ 2 ≤ S + S ^ 2 / 4 := by nlinarith
  nlinarith

/-- A maximal family in the selection argument of Shmerkin, Lemma B.3 and Proposition B.2:
there are at most `2 / a` heavy sets, and every set of mass at least `a` overlaps a chosen
set with mass greater than `a² / 4`. -/
theorem shm_exists_heavy_family {X I : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (A : I → Set X)
    (hA : ∀ i, MeasurableSet (A i)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ F : Finset I, (F.card : ℝ) * a ≤ 2 ∧ (∀ i ∈ F, ENNReal.ofReal a ≤ ν (A i)) ∧
      ∀ i, ENNReal.ofReal a ≤ ν (A i) →
        ∃ j ∈ F, ENNReal.ofReal (a ^ 2 / 4) < ν (A i ∩ A j) := by
  classical
  let Good (F : Finset I) : Prop :=
    (∀ i ∈ F, ENNReal.ofReal a ≤ ν (A i)) ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
        ν (A i ∩ A j) ≤ ENNReal.ofReal (a ^ 2 / 4)
  have hcardle : ∀ F, Good F → (F.card : ℝ) * a ≤ 2 := by
    intro F hF
    refine shm_card_mul_le_two_of_pairwise (ν := ν) F A hA ha (fun i hi => ?_)
      (fun i hi j hj hij => ?_)
    · rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hF.1 i hi)
    · rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hF.2 i hi j hj hij)
  set S : Set ℕ := {n | ∃ F, Good F ∧ F.card = n}
  have hne : S.Nonempty := ⟨0, ∅, by simp [Good], rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨⌊2 / a⌋₊, ?_⟩
    rintro n ⟨F, hF, rfl⟩
    exact Nat.le_floor ((le_div_iff₀ ha).2 (hcardle F hF))
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨F, hcardle F hF, hF.1, fun i hheavy => ?_⟩
  by_contra hcon
  push Not at hcon
  by_cases hmem : i ∈ F
  · have h1 := hcon i hmem
    rw [inter_self] at h1
    have h2 : ENNReal.ofReal (a ^ 2 / 4) < ENNReal.ofReal a :=
      (ENNReal.ofReal_lt_ofReal_iff ha).2 (by nlinarith)
    exact absurd (h2.trans_le hheavy) (not_lt.2 h1)
  · have hF' : Good (insert i F) := by
      refine ⟨fun j hj => ?_, fun j hj j' hj' hne => ?_⟩
      · rcases Finset.mem_insert.1 hj with heq | hj
        · subst j
          exact hheavy
        · exact hF.1 j hj
      · rcases Finset.mem_insert.1 hj with heq | hj
        · subst j
          rcases Finset.mem_insert.1 hj' with heq' | hj'
          · subst j'
            exact absurd rfl hne
          · exact hcon j' hj'
        · rcases Finset.mem_insert.1 hj' with heq' | hj'
          · subst j'
            rw [inter_comm]
            exact hcon j hj
          · exact hF.2 j hj j' hj' hne
    have h1 := le_csSup hbdd (⟨_, hF', rfl⟩ : (insert i F).card ∈ S)
    rw [Finset.card_insert_of_notMem hmem, ← hcard] at h1
    omega

end Kolmogorov.PointToSet
