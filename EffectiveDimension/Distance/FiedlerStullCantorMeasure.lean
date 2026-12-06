/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.HalfDimensionalCantorSet
import KolmogorovMathlib.MonotoneComplexity.CylinderMass
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-
# A critical probability measure on the quarter-scale Cantor attractor

For the slope factor in the counterexample to Fiedler–Stull,
arXiv:2309.11701v1, Theorem 37, we use the existing half-dimensional
attractor, not a generic existence theorem at the critical exponent.

Two addresses agreeing on their first n letters have coded points at
distance at most (1/4)^n. If their first n letters differ, their coded
points have distance at least 2*(1/4)^n. Consequently an open ball of
radius at most (1/4)^n meets the image of at most one length-n cylinder.
The fair binary product measure gives each such cylinder mass (1/2)^n.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

private theorem cantor_step_coord (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (halfCantorIFS.step i x) 0 =
      x 0 / 4 + (3 / 4 : ℝ) * (i.val : ℝ) := rfl

private theorem cantor_step_preserves_interval (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 1)) (hx : x 0 ∈ Icc (0 : ℝ) 1) :
    (halfCantorIFS.step i x) 0 ∈ Icc (0 : ℝ) 1 := by
  rcases hx with ⟨hl, hu⟩
  rw [cantor_step_coord, Set.mem_Icc]
  fin_cases i <;> norm_num <;> constructor <;> linarith only [hl, hu]

private theorem cantor_word_preserves_interval (w : List (Fin 2)) :
    (variableRatioWordMap halfCantorIFS w 0) 0 ∈ Icc (0 : ℝ) 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
      rw [variableRatioWordMap_cons]
      exact cantor_step_preserves_interval i _ ih

private theorem cantor_coding_interval (T : ℕ → Fin 2) :
    (variableCodingMap halfCantorIFS T) 0 ∈ Icc (0 : ℝ) 1 := by
  have hp : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have ht : Tendsto
      (fun n : ℕ => (variableRatioWordMap halfCantorIFS (kAryPrefix T n) 0) 0)
      atTop (𝓝 ((variableCodingMap halfCantorIFS T) 0)) :=
    hp.continuousAt.tendsto.comp (halfCantorIFS.tendsto_codingMap T)
  exact isClosed_Icc.mem_of_tendsto ht
    (Eventually.of_forall fun n => cantor_word_preserves_interval (kAryPrefix T n))

private theorem cantor_step_continuous (i : Fin 2) :
    Continuous (halfCantorIFS.step i) := by
  have h : LipschitzWith (1 : ℝ≥0) (halfCantorIFS.step i) := by
    apply LipschitzWith.mk_one
    intro x y
    rw [halfCantorIFS.step_dist]
    change (1 / 4 : ℝ) * dist x y ≤ dist x y
    have hn : 0 ≤ dist x y := dist_nonneg
    linarith only [hn]
  exact h.continuous

private theorem cantor_prefix_cons (T : ℕ → Fin 2) (n : ℕ) :
    kAryPrefix T (n + 1) = T 0 :: kAryPrefix (fun i => T (i + 1)) n := by
  simp only [kAryPrefix, List.range_succ_eq_map, List.map_cons,
    List.map_map, Function.comp_def, Nat.succ_eq_add_one]

private theorem cantor_coding_cons (T : ℕ → Fin 2) :
    variableCodingMap halfCantorIFS T =
      halfCantorIFS.step (T 0)
        (variableCodingMap halfCantorIFS (fun i => T (i + 1))) := by
  have hleft : Tendsto
      (fun n : ℕ => variableRatioWordMap halfCantorIFS (kAryPrefix T (n + 1)) 0)
      atTop (𝓝 (variableCodingMap halfCantorIFS T)) :=
    (halfCantorIFS.tendsto_codingMap T).comp (tendsto_add_atTop_nat 1)
  have hright : Tendsto
      (fun n : ℕ => halfCantorIFS.step (T 0)
        (variableRatioWordMap halfCantorIFS (kAryPrefix (fun i => T (i + 1)) n) 0))
      atTop (𝓝 (halfCantorIFS.step (T 0)
        (variableCodingMap halfCantorIFS (fun i => T (i + 1))))) :=
    (cantor_step_continuous (T 0)).continuousAt.tendsto.comp
      (halfCantorIFS.tendsto_codingMap (fun i => T (i + 1)))
  simp only [cantor_prefix_cons, variableRatioWordMap_cons] at hleft
  exact tendsto_nhds_unique hleft hright

private theorem cantor_coding_dist_le (n : ℕ) (T U : ℕ → Fin 2)
    (h : ∀ i < n, T i = U i) :
    dist (variableCodingMap halfCantorIFS T)
      (variableCodingMap halfCantorIFS U) ≤ (1 / 4 : ℝ) ^ n := by
  induction n generalizing T U with
  | zero =>
      have ht := cantor_coding_interval T
      have hu := cantor_coding_interval U
      rw [pow_zero, EuclideanSpace.dist_eq, Fin.sum_univ_one,
        Real.sqrt_sq dist_nonneg, Real.dist_eq, abs_le]
      exact ⟨by linarith only [ht.1, hu.2], by linarith only [ht.2, hu.1]⟩
  | succ n ih =>
      have hfirst : T 0 = U 0 := h 0 (Nat.zero_lt_succ n)
      have htail : ∀ i < n, T (i + 1) = U (i + 1) :=
        fun i hi => h (i + 1) (by omega)
      rw [cantor_coding_cons T, cantor_coding_cons U, hfirst, halfCantorIFS.step_dist]
      change (1 / 4 : ℝ) *
          dist (variableCodingMap halfCantorIFS (fun i => T (i + 1)))
            (variableCodingMap halfCantorIFS (fun i => U (i + 1))) ≤
        (1 / 4 : ℝ) ^ (n + 1)
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left
        (ih (fun i => T (i + 1)) (fun i => U (i + 1)) htail) (by norm_num)

private theorem cantor_step_eq_of_close (i j : Fin 2)
    (x y : EuclideanSpace ℝ (Fin 1))
    (hx : x 0 ∈ Icc (0 : ℝ) 1) (hy : y 0 ∈ Icc (0 : ℝ) 1)
    (h : dist (halfCantorIFS.step i x) (halfCantorIFS.step j y) < 1 / 2) :
    i = j := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one,
    Real.sqrt_sq dist_nonneg, Real.dist_eq] at h
  simp only [cantor_step_coord] at h
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    norm_num at hlo hhi
    linarith only [hlo, hhi, hx0, hx1, hy0, hy1]
  · exfalso
    norm_num at hlo hhi
    linarith only [hlo, hhi, hx0, hx1, hy0, hy1]
  · rfl

private theorem cantor_prefix_eq_of_close (n : ℕ) (T U : ℕ → Fin 2)
    (h : dist (variableCodingMap halfCantorIFS T)
      (variableCodingMap halfCantorIFS U) < 2 * (1 / 4 : ℝ) ^ n) :
    ∀ i < n, T i = U i := by
  induction n generalizing T U with
  | zero =>
      intro i hi
      omega
  | succ n ih =>
      have hp : (1 / 4 : ℝ) ^ n ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hscale : 2 * (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
        rw [pow_succ]
        linarith only [hp]
      have hfirst : T 0 = U 0 := by
        apply cantor_step_eq_of_close (T 0) (U 0)
          (variableCodingMap halfCantorIFS (fun i => T (i + 1)))
          (variableCodingMap halfCantorIFS (fun i => U (i + 1)))
          (cantor_coding_interval _) (cantor_coding_interval _)
        rw [← cantor_coding_cons T, ← cantor_coding_cons U]
        exact h.trans_le hscale
      have ht : dist (variableCodingMap halfCantorIFS (fun i => T (i + 1)))
          (variableCodingMap halfCantorIFS (fun i => U (i + 1))) <
          2 * (1 / 4 : ℝ) ^ n := by
        rw [cantor_coding_cons T, cantor_coding_cons U, hfirst,
          halfCantorIFS.step_dist] at h
        change (1 / 4 : ℝ) *
            dist (variableCodingMap halfCantorIFS (fun i => T (i + 1)))
              (variableCodingMap halfCantorIFS (fun i => U (i + 1))) <
          2 * (1 / 4 : ℝ) ^ (n + 1) at h
        rw [pow_succ] at h
        linarith only [h]
      have ha := ih (fun i => T (i + 1)) (fun i => U (i + 1)) ht
      intro i hi
      cases i with
      | zero => exact hfirst
      | succ i => exact ha i (by omega)

-- Boolean coordinates use the standard discrete topology and measurable space.
-- Their coding is exactly the existing Fin 2 coding, by a letter bijection.
private def cantorDigit (b : Bool) : Fin 2 :=
  if b then 1 else 0

private theorem cantorDigit_injective : Function.Injective cantorDigit := by
  intro a b h
  cases a <;> cases b <;> simp [cantorDigit] at h ⊢

private theorem cantorDigit_encode (i : Fin 2) :
    cantorDigit (i == 1) = i := by
  fin_cases i <;> decide

private def cantorAddress (b : ℕ → Bool) : ℕ → Fin 2 :=
  fun i => cantorDigit (b i)

private def cantorPoint (b : ℕ → Bool) : EuclideanSpace ℝ (Fin 1) :=
  variableCodingMap halfCantorIFS (cantorAddress b)

private theorem cantorPoint_range : Set.range cantorPoint = halfCantorSet := by
  change Set.range cantorPoint = Set.range (variableCodingMap halfCantorIFS)
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨cantorAddress b, rfl⟩
  · rintro ⟨T, rfl⟩
    refine ⟨fun i => T i == 1, ?_⟩
    have he : cantorAddress (fun i => T i == 1) = T := by
      funext i
      exact cantorDigit_encode (T i)
    change variableCodingMap halfCantorIFS
      (cantorAddress (fun i => T i == 1)) = _
    rw [he]

private theorem cantor_prefix_eventually (a : ℕ → Bool) (n : ℕ) :
    ∀ᶠ b in 𝓝 a, ∀ i < n, b i = a i := by
  change PiNat.cylinder a n ∈ 𝓝 a
  exact (PiNat.isOpen_cylinder (fun _ : ℕ => Bool) a n).mem_nhds
    (PiNat.self_mem_cylinder a n)

private theorem cantorPoint_continuous : Continuous cantorPoint := by
  rw [continuous_iff_continuousAt]
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  filter_upwards [cantor_prefix_eventually a n] with b hb
  have hdist := cantor_coding_dist_le n (cantorAddress b) (cantorAddress a)
    (fun i hi => congrArg cantorDigit (hb i hi))
  exact hdist.trans_lt hn

private theorem cantor_compact : IsCompact halfCantorSet := by
  rw [← cantorPoint_range]
  exact isCompact_range cantorPoint_continuous

private def cantorProbability : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Kolmogorov.uniformMeasure.map cantorPoint

private instance cantorProbability_isProbability :
    IsProbabilityMeasure cantorProbability := by
  constructor
  rw [cantorProbability, Measure.map_apply cantorPoint_continuous.measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

private theorem cantorProbability_compl : cantorProbability halfCantorSetᶜ = 0 := by
  rw [cantorProbability,
    Measure.map_apply cantorPoint_continuous.measurable cantor_compact.isClosed.measurableSet.compl]
  have h : cantorPoint ⁻¹' halfCantorSetᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hm : cantorPoint b ∈ halfCantorSet := by
      rw [← cantorPoint_range]
      exact ⟨b, rfl⟩
    exact hb hm
  rw [h, measure_empty]

-- At this radius any two preimages of the open ball must agree on
-- all the constrained digits. There is no need to count intersecting
-- grid cells or to discard any exceptional binary expansions.
private theorem cantorProbability_ball_at_scale
    (z : EuclideanSpace ℝ (Fin 1)) (r : ℝ) (n : ℕ)
    (hr : r ≤ (1 / 4 : ℝ) ^ n) :
    cantorProbability (Metric.ball z r) ≤ (ENNReal.ofReal (1 / 2 : ℝ)) ^ n := by
  classical
  rw [cantorProbability, Measure.map_apply cantorPoint_continuous.measurable
    Metric.isOpen_ball.measurableSet]
  by_cases h : (cantorPoint ⁻¹' Metric.ball z r).Nonempty
  · obtain ⟨a, ha⟩ := h
    have hsub : cantorPoint ⁻¹' Metric.ball z r ⊆
        cantorCylinder (cantorPrefix a n) := by
      intro b hb
      have hb' : dist (cantorPoint b) z < r := hb
      have ha' : dist (cantorPoint a) z < r := ha
      have hd : dist (cantorPoint b) (cantorPoint a) < 2 * (1 / 4 : ℝ) ^ n := by
        have ht := dist_triangle (cantorPoint b) z (cantorPoint a)
        rw [dist_comm z (cantorPoint a)] at ht
        linarith only [ht, hb', ha', hr]
      have he := cantor_prefix_eq_of_close n (cantorAddress b) (cantorAddress a) hd
      change IsCantorPrefix (cantorPrefix a n) b
      intro i hi
      have hin : i < n := by simpa only [cantorPrefix_length] using hi
      rw [cantorPrefix_getElem a n i hi]
      exact cantorDigit_injective (he i hin)
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) :=
      ENNReal.ofReal_eq_ofNat.mpr rfl
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), htwo]
    calc
      _ ≤ Kolmogorov.uniformMeasure (cantorCylinder (cantorPrefix a n)) :=
        measure_mono hsub
      _ = (2 : ℝ≥0∞)⁻¹ ^ n := by
        rw [Kolmogorov.uniformMeasure_cantorCylinder, cantorPrefix_length]
      _ = (ENNReal.ofReal (1 / 2 : ℝ)) ^ n := by rw [hhalf]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact bot_le

private theorem cantor_scale_exists {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ n : ℕ, (1 / 4 : ℝ) ^ (n + 1) < r ∧ r ≤ (1 / 4 : ℝ) ^ n := by
  classical
  have ht : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n : ℕ, (1 / 4 : ℝ) ^ n < r :=
    (ht.eventually_lt_const hr).exists
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have hs := Nat.find_spec hex
    rw [h, pow_zero] at hs
    exact (not_lt_of_ge hr1) hs
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨n, ?_, ?_⟩
  · have hs := Nat.find_spec hex
    rw [hn] at hs
    exact hs
  · apply le_of_not_gt
    intro h
    have hmin := Nat.find_min' hex h
    omega

private theorem cantor_scale_mass_le_sqrt {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hn : (1 / 4 : ℝ) ^ (n + 1) < r) :
    (1 / 2 : ℝ) ^ n ≤ 2 * Real.sqrt r := by
  have hsq : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [pow_two, ← mul_pow]
    norm_num
  rw [pow_succ] at hn
  by_contra h
  have hlt : 2 * Real.sqrt r < (1 / 2 : ℝ) ^ n := lt_of_not_ge h
  have hprod := mul_pos (sub_pos.mpr hlt)
    (show 0 < (1 / 2 : ℝ) ^ n + 2 * Real.sqrt r by positivity)
  nlinarith only [hprod, hsq, hn, Real.sq_sqrt hr.le]

private theorem cantorProbability_ball (z : EuclideanSpace ℝ (Fin 1))
    (r : ℝ) (hr : 0 < r) :
    cantorProbability (Metric.ball z r) ≤ ENNReal.ofReal (2 * r ^ (1/2 : ℝ)) := by
  by_cases hr1 : r ≤ 1
  · obtain ⟨n, hn, hnr⟩ := cantor_scale_exists hr hr1
    calc
      _ ≤ (ENNReal.ofReal (1 / 2 : ℝ)) ^ n := cantorProbability_ball_at_scale z r n hnr
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
      _ ≤ ENNReal.ofReal (2 * r ^ (1/2 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.sqrt_eq_rpow]
        exact cantor_scale_mass_le_sqrt hr n hn
  · calc
      _ ≤ cantorProbability univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (2 * r ^ (1/2 : ℝ)) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hs : 1 ≤ r ^ (1/2 : ℝ) :=
          Real.one_le_rpow (le_of_not_ge hr1) (by norm_num)
        linarith only [hs]

/-- The existing quarter-scale Cantor attractor is compact, contained
in the unit interval, and carries a probability measure with the critical
one-half power ball bound. This supplies the Cantor slope factor for the
counterexample to Fiedler–Stull, arXiv:2309.11701v1, Theorem 37 (p. 28).
The measure is the pushforward of the library's uniform Cantor probability. -/
theorem fs2309_halfCantor_critical_measure :
    IsCompact halfCantorSet ∧
    (∀ z ∈ halfCantorSet, 0 ≤ z 0 ∧ z 0 ≤ 1) ∧
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      IsProbabilityMeasure ν ∧ ν halfCantorSetᶜ = 0 ∧ 0 < C ∧
      ∀ z : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ, 0 < r →
        ν (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ (1/2 : ℝ)) := by
  refine ⟨cantor_compact, ?_, cantorProbability, 2, inferInstance,
    cantorProbability_compl, by norm_num, cantorProbability_ball⟩
  rintro z ⟨T, rfl⟩
  exact cantor_coding_interval T

end

end Kolmogorov.PointToSet
