/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmTubeGeom
import Mathlib.Probability.Moments.Variance

/-! # Shmerkin, Lemma B.3 in the plane

Shmerkin, arXiv:2003.01636v2, Appendix B, Lemma B.3 with `k = 1`, `d = 2`: if `ν` is a probability measure on
the closed unit disc with `ν(B(x,r)) ≤ C_ν r^κ`, then a family of at most `2/a` tubes of width
`3δ + 88 C_ν (3δ)^κ / a²` covers (inside the disc) every `δ`-tube of `ν`-mass at least `a`. With `a = δ^η`
the width is `≲ C_ν δ^{κ−2η}`, as printed.

The proof is the printed `L²` argument. The family is one of maximal cardinality among families of heavy
tubes with pairwise overlaps at most `a²/4` (the source uses `a²/2`, which needs the strict count
`m(m−1) < m²`); maximal families exist because the `L²` bound caps their size at `2/a`. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- The `L²` (variance) inequality for a finite family of sets under a probability measure. -/
theorem sq_sum_measureReal_le_sum_inter {ν : Measure PlanePoint} [IsProbabilityMeasure ν] {ι : Type*}
    (F : Finset ι) (A : ι → Set PlanePoint) (hA : ∀ i, MeasurableSet (A i)) :
    (∑ i ∈ F, ν.real (A i)) ^ 2 ≤ ∑ i ∈ F, ∑ j ∈ F, ν.real (A i ∩ A j) := by
  set f : PlanePoint → ℝ := fun y => ∑ i ∈ F, (A i).indicator 1 y with hf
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
  have hint : ∀ s, MeasurableSet s → Integrable (s.indicator (1 : PlanePoint → ℝ)) ν :=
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
theorem card_mul_le_two_of_pairwise {ν : Measure PlanePoint} [IsProbabilityMeasure ν] {ι : Type*}
    (F : Finset ι) (A : ι → Set PlanePoint) (hA : ∀ i, MeasurableSet (A i)) {a : ℝ} (ha : 0 < a)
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
  have hL2 := sq_sum_measureReal_le_sum_inter (ν := ν) F A hA
  by_contra hcon
  push Not at hcon
  have hS2 : 2 < S := hcon.trans_le hS
  have hm0 : 0 ≤ m * a := by positivity
  have hsq : (m * a) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hm0 hS 2
  have : S ^ 2 ≤ S + S ^ 2 / 4 := by nlinarith
  nlinarith

/-- A family of heavy `δ`-tubes with small pairwise overlaps (Shmerkin, proof of Lemma B.3). -/
def IsShmFamily (ν : Measure PlanePoint) (δ a : ℝ) (F : Finset (PlanePoint × PlanePoint)) : Prop :=
  (∀ τ ∈ F, ‖τ.2‖ = 1 ∧ ENNReal.ofReal a ≤ ν (pinLineTube τ.1 τ.2 δ)) ∧
    ∀ τ ∈ F, ∀ τ' ∈ F, τ ≠ τ' →
      ν (pinLineTube τ.1 τ.2 δ ∩ pinLineTube τ'.1 τ'.2 δ) ≤ ENNReal.ofReal (a ^ 2 / 4)

theorem IsShmFamily.card_mul_le {ν : Measure PlanePoint} [IsProbabilityMeasure ν] {δ a : ℝ}
    {F : Finset (PlanePoint × PlanePoint)} (hF : IsShmFamily ν δ a F) (ha : 0 < a) :
    (F.card : ℝ) * a ≤ 2 := by
  refine card_mul_le_two_of_pairwise (ν := ν) F (fun τ => pinLineTube τ.1 τ.2 δ)
    (fun τ => measurableSet_pinLineTube _ _ _) ha (fun τ hτ => ?_) (fun τ hτ τ' hτ' hne => ?_)
  · rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hF.1 τ hτ).2
  · rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hF.2 τ hτ τ' hτ' hne)

/-- A heavy-tube family of maximal cardinality: every heavy `δ`-tube overlaps one of its tubes by more
than `a²/4`. -/
theorem exists_maximal_shmFamily {ν : Measure PlanePoint} [IsProbabilityMeasure ν] (δ : ℝ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ F, IsShmFamily ν δ a F ∧ ∀ p e : PlanePoint, ‖e‖ = 1 →
      ENNReal.ofReal a ≤ ν (pinLineTube p e δ) →
        ∃ τ ∈ F, ENNReal.ofReal (a ^ 2 / 4) < ν (pinLineTube p e δ ∩ pinLineTube τ.1 τ.2 δ) := by
  classical
  set S : Set ℕ := {n | ∃ F, IsShmFamily ν δ a F ∧ F.card = n}
  have hne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨⌊2 / a⌋₊, ?_⟩
    rintro n ⟨F, hF, rfl⟩
    exact Nat.le_floor ((le_div_iff₀ ha).2 (hF.card_mul_le ha))
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨F, hF, fun p e he hheavy => ?_⟩
  by_contra hcon
  push Not at hcon
  by_cases hmem : (p, e) ∈ F
  · have h1 := hcon (p, e) hmem
    rw [inter_self] at h1
    have h2 : ENNReal.ofReal (a ^ 2 / 4) < ENNReal.ofReal a :=
      (ENNReal.ofReal_lt_ofReal_iff ha).2 (by nlinarith)
    exact absurd (h2.trans_le hheavy) (not_lt.2 h1)
  · have hF' : IsShmFamily ν δ a (insert (p, e) F) := by
      refine ⟨fun τ hτ => ?_, fun τ hτ τ' hτ' hne => ?_⟩
      · rcases Finset.mem_insert.1 hτ with rfl | hτ
        · exact ⟨he, hheavy⟩
        · exact hF.1 τ hτ
      · rcases Finset.mem_insert.1 hτ with rfl | hτ <;> rcases Finset.mem_insert.1 hτ' with rfl | hτ'
        · exact absurd rfl hne
        · exact hcon τ' hτ'
        · rw [inter_comm]; exact hcon τ hτ
        · exact hF.2 τ hτ τ' hτ' hne
    have h1 := le_csSup hbdd (⟨_, hF', rfl⟩ : (insert (p, e) F).card ∈ S)
    rw [Finset.card_insert_of_notMem hmem, ← hcard] at h1
    omega

/-- **Shmerkin, Lemma B.3** (plane, `k = 1`). A probability measure on the closed unit disc with
`ν(B(x,r)) ≤ C_ν r^κ` admits at most `2/a` tubes of width `3δ + 88 C_ν (3δ)^κ / a²` such that, inside the
disc, every `δ`-tube of mass at least `a` lies in one of them. -/
theorem shm_lemma_B3 {ν : Measure PlanePoint} [IsProbabilityMeasure ν] {κ : ℝ≥0} {Cν : ℝ}
    (hν : FrostmanBallBound ν κ Cν) (hsupp : ν (closedBall (0 : PlanePoint) 1)ᶜ = 0)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ F : Finset (PlanePoint × PlanePoint), (F.card : ℝ) * a ≤ 2 ∧ (∀ τ ∈ F, ‖τ.2‖ = 1) ∧
      ∀ p e : PlanePoint, ‖e‖ = 1 → ENNReal.ofReal a ≤ ν (pinLineTube p e δ) →
        ∃ τ ∈ F, pinLineTube p e δ ∩ closedBall 0 1 ⊆
          pinLineTube τ.1 τ.2 (3 * δ + 88 * (Cν * (3 * δ) ^ (κ : ℝ)) / a ^ 2) := by
  obtain ⟨F, hF, hmax⟩ := exists_maximal_shmFamily (ν := ν) δ ha ha1
  refine ⟨F, hF.card_mul_le ha, fun τ hτ => (hF.1 τ hτ).1, fun p e he hheavy => ?_⟩
  obtain ⟨τ, hτ, hbig⟩ := hmax p e he hheavy
  have hf := (hF.1 τ hτ).1
  set B := Cν * (3 * δ) ^ (κ : ℝ) with hBdef
  have hB : 0 ≤ B := mul_nonneg hν.constant_pos.le (Real.rpow_nonneg (by positivity) _)
  set c := |planeCross e τ.2| with hcdef
  have hc1 : c ≤ 1 := by
    have := abs_planeCross_le e τ.2
    rwa [he, hf, mul_one] at this
  have hc : c ≤ 44 * B / a ^ 2 := by
    rcases (abs_nonneg (planeCross e τ.2)).eq_or_lt with h0 | hpos
    · rw [hcdef, ← h0]; positivity
    · have hc0 : c ≠ 0 := hpos.ne'
      have hle := measure_pinLineTube_inter_le hν he hf p τ.1 hδ hpos
      have hlt := hbig.trans_le hle
      have hr : 0 < (8 / c + 3) * B := by
        by_contra hn
        push Not at hn
        rw [ENNReal.ofReal_of_nonpos hn] at hlt
        exact absurd hlt (not_lt.2 bot_le)
      rw [ENNReal.ofReal_lt_ofReal_iff hr] at hlt
      have h8 : (8 / c + 3) * B ≤ 11 * B / c := by
        rw [le_div_iff₀ hpos]
        have : (8 / c + 3) * B * c = 8 * B + 3 * c * B := by field_simp
        rw [this]
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      have h11 : a ^ 2 / 4 * c < 11 * B := by
        have := hlt.trans_le h8
        rwa [lt_div_iff₀ hpos] at this
      nlinarith
  -- a point of `W ∩ Y` in the disc
  have hpos : ν (pinLineTube p e δ ∩ pinLineTube τ.1 τ.2 δ ∩ closedBall 0 1) ≠ 0 := by
    intro h0
    have h := measure_le_inter_add_sdiff ν (pinLineTube p e δ ∩ pinLineTube τ.1 τ.2 δ)
      (closedBall (0 : PlanePoint) 1)
    rw [h0, zero_add] at h
    have h' := h.trans (measure_mono fun z hz => hz.2 : _ ≤ ν (closedBall (0 : PlanePoint) 1)ᶜ)
    rw [hsupp] at h'
    exact absurd (hbig.trans_le h') (not_lt.2 bot_le)
  obtain ⟨z₀, ⟨hz₀W, hz₀Y⟩, hz₀B⟩ := nonempty_of_measure_ne_zero hpos
  refine ⟨τ, hτ, ?_⟩
  rintro z ⟨hzW, hzB⟩
  rw [mem_pinLineTube_iff hf]
  rw [mem_pinLineTube_iff he] at hzW hz₀W
  rw [mem_pinLineTube_iff hf] at hz₀Y
  have hD : ‖z - z₀‖ ≤ 2 := by
    rw [mem_closedBall_zero_iff] at hzB hz₀B
    linarith [norm_sub_le z z₀]
  have htr := abs_planeCross_transfer he hf p τ.1 z₀ z hD
  have h2c : 2 * c ≤ 88 * B / a ^ 2 := by
    have : 88 * B / a ^ 2 = 2 * (44 * B / a ^ 2) := by ring
    linarith
  linarith

end Kolmogorov.PointToSet
