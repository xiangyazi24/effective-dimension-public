/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.Presentation
import EffectiveDimension.Distance.PinnedMeasureDyadicBudget
import EffectiveDimension.Projections.OptimalPackingOracle
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Critical-exponent logarithmic lower complexity for AD-regular measures

Fiedler--Stull, Universal Sets for Projections, Section 5.2,
equations (18)--(20) and Lemma 22.

The measure bound uses the actual Hausdorff exponent, not a strictly
smaller exponent. The lower complexity estimate holds for every
oracle, separately almost everywhere for that oracle, at every
natural precision. The finite initial precisions are absorbed by a
point-dependent additive constant.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology Computability

/-- The restriction of alpha-dimensional Hausdorff measure to E.
Fiedler--Stull, equation (18). -/
noncomputable def adRegularMeasure {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.hausdorffMeasure α).restrict E

/-- The geometric two-sided Ahlfors--David regularity condition.
The extended diameter also accommodates unbounded closed sets.
Fiedler--Stull, equation (18). -/
def IsADRegular {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (α C : ℝ) : Prop :=
  IsClosed E ∧ 0 ≤ α ∧ 1 ≤ C ∧
    ∀ x ∈ E, ∀ ρ : ℝ, 0 < ρ →
      ENNReal.ofReal ρ < Metric.ediam E →
      ENNReal.ofReal (C⁻¹ * ρ ^ α) ≤
        Measure.hausdorffMeasure α (E ∩ Metric.ball x ρ) ∧
      Measure.hausdorffMeasure α (E ∩ Metric.ball x ρ) ≤
        ENNReal.ofReal (C * ρ ^ α)

/-- A pointwise logarithmic complexity corridor, with the logarithm
stabilized at small precisions. Fiedler--Stull, equation (19). -/
def IsADRegularPoint {n : ℕ} (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (α D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ r : ℕ,
    α * (r : ℝ) - D * Real.logb 2 ((r : ℝ) + 2) - D ≤
      (precisionComplexityNat (euclideanPresentation n) A x
        (dyadicRadius r) : ℝ) ∧
    (precisionComplexityNat (euclideanPresentation n) A x
      (dyadicRadius r) : ℝ) ≤
        α * (r : ℝ) + D * Real.logb 2 ((r : ℝ) + 2) + D

/-- Almost every point of E has a logarithmic corridor relative
to A, with a constant allowed to depend on the point.
Fiedler--Stull, equation (20). -/
def IsADRegularOracle {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) (A : Set ℕ) : Prop :=
  ∀ᵐ x ∂adRegularMeasure E α, ∃ D : ℝ, IsADRegularPoint A x α D

/-- The stabilized binary logarithm of a natural precision is
nonnegative. Fiedler--Stull, Lemma 22. -/
theorem adRegularLog_nonneg (r : ℕ) :
    0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  apply Real.logb_nonneg (by norm_num)
  linarith only [Nat.cast_nonneg (α := ℝ) r]

/-- Real dyadic powers expressed as powers with real exponent.
Fiedler--Stull, equation (18), dyadic scales. -/
theorem adRegular_dyadic_rpow (α : ℝ) (r : ℕ) :
    dyadicRadius r ^ α = ((2 : ℝ)⁻¹) ^ (α * (r : ℝ)) := by
  unfold dyadicRadius
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  rw [mul_comm (r : ℝ) α]

/-- Casting a natural dyadic weight to the extended nonnegative
reals commutes with taking its natural power.
Fiedler--Stull, Lemma 22, measure budgets. -/
theorem adRegular_ofReal_dyadic_weight (k : ℕ) :
    ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) =
      ((2 : ℝ≥0∞)⁻¹) ^ k := by
  rw [ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat]

/-- If a measure has a critical-exponent upper dyadic ball bound
at all sufficiently fine scales, every oracle has a logarithmic
lower precision-complexity corridor almost everywhere.
No measurability assumption on the complexity sublevel sets
is needed. Fiedler--Stull, Lemma 22, lower estimate. -/
theorem ae_precisionComplexity_lower_of_dyadic_ball_bound
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Presentation X) (μ : Measure X)
    (α : ℝ) (hα : 0 ≤ α) (M : ℝ≥0∞) (hM : M < ⊤)
    (R : ℕ)
    (hball : ∀ r : ℕ, R ≤ r → ∀ z : X,
      μ (Metric.ball z (dyadicRadius r)) ≤
        M * ((2 : ℝ≥0∞)⁻¹) ^ ⌊α * (r : ℝ)⌋₊)
    (B : Set ℕ) :
    ∀ᵐ x ∂μ, ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      α * (r : ℝ) - D * Real.logb 2 ((r : ℝ) + 2) - D ≤
        (precisionComplexityNat P B x (dyadicRadius r) : ℝ) := by
  classical
  let bad : ℕ → Set X := fun r =>
    if R ≤ r then {x |
      precisionComplexityNat P B x (dyadicRadius r) +
        pinnedMeasureScale r < ⌊α * (r : ℝ)⌋₊} else ∅
  have hmass (r : ℕ) :
      μ (bad r) ≤ M * ((2 : ℝ≥0∞)⁻¹) ^ pinnedMeasureScale r := by
    by_cases hr : R ≤ r
    · let cells : ℕ → Set X := fun i =>
        if oracleNatComplexity B i + pinnedMeasureScale r <
            ⌊α * (r : ℝ)⌋₊ then
          Metric.ball (P.ι i) (dyadicRadius r)
        else ∅
      have hcover : bad r ⊆ ⋃ i, cells i := by
        intro x hx
        have hx' :
            precisionComplexityNat P B x (dyadicRadius r) +
              pinnedMeasureScale r < ⌊α * (r : ℝ)⌋₊ := by
          simpa only [bad, hr, ↓reduceIte, Set.mem_ofPred_eq] using hx
        obtain ⟨i, hi, hk⟩ :=
          staticPointDimensions_attained P B x (dyadicRadius r)
            (dyadicRadius_pos r)
        have hnat :
            precisionComplexityNat P B x (dyadicRadius r) =
              oracleNatComplexity B i := by
          simp only [precisionComplexityNat, hk, ENat.toNat_natCast]
        have hc : oracleNatComplexity B i + pinnedMeasureScale r <
            ⌊α * (r : ℝ)⌋₊ := by
          simpa only [hnat] using hx'
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        simpa only [cells, hc, ↓reduceIte, Metric.mem_ball, dist_comm] using hi
      have hcell (i : ℕ) : μ (cells i) ≤
          (M * ((2 : ℝ≥0∞)⁻¹) ^ pinnedMeasureScale r) *
            ((2 : ℝ≥0∞)⁻¹) ^ oracleNatComplexity B i := by
        by_cases hc : oracleNatComplexity B i + pinnedMeasureScale r <
            ⌊α * (r : ℝ)⌋₊
        · rw [show cells i = Metric.ball (P.ι i) (dyadicRadius r)
                by simp only [cells, hc, ↓reduceIte]]
          have hpow : ((2 : ℝ≥0∞)⁻¹) ^ ⌊α * (r : ℝ)⌋₊ ≤
              ((2 : ℝ≥0∞)⁻¹) ^
                (pinnedMeasureScale r + oracleNatComplexity B i) :=
            pow_le_pow_of_le_one (by positivity)
              (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) (by omega)
          calc
            μ (Metric.ball (P.ι i) (dyadicRadius r)) ≤
                M * ((2 : ℝ≥0∞)⁻¹) ^ ⌊α * (r : ℝ)⌋₊ :=
              hball r hr (P.ι i)
            _ ≤ M * ((2 : ℝ≥0∞)⁻¹) ^
                (pinnedMeasureScale r + oracleNatComplexity B i) :=
              mul_le_mul_right hpow M
            _ = _ := by rw [pow_add, mul_assoc]
        · simp only [cells, hc, ↓reduceIte, measure_empty, zero_le]
      calc
        μ (bad r) ≤ μ (⋃ i, cells i) := measure_mono hcover
        _ ≤ ∑' i, μ (cells i) := measure_iUnion_le _
        _ ≤ ∑' i : ℕ,
            (M * ((2 : ℝ≥0∞)⁻¹) ^ pinnedMeasureScale r) *
              ((2 : ℝ≥0∞)⁻¹) ^ oracleNatComplexity B i :=
          ENNReal.tsum_le_tsum hcell
        _ ≤ M * ((2 : ℝ≥0∞)⁻¹) ^ pinnedMeasureScale r := by
          rw [ENNReal.tsum_mul_left]
          simpa only [mul_one] using
            mul_le_mul_right (oracle_kraft B)
              (M * ((2 : ℝ≥0∞)⁻¹) ^ pinnedMeasureScale r)
    · simp only [bad, hr, ↓reduceIte, measure_empty, zero_le]
  have hsum :
      (∑' r, M * ((2 : ℝ≥0∞)⁻¹) ^ pinnedMeasureScale r) < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hM pinnedMeasureScale_mass
  have hfin := ae_finite_setOfPred_mem (μ := μ) (s := bad)
    ((lt_of_le_of_lt (ENNReal.tsum_le_tsum hmass) hsum).ne)
  filter_upwards [hfin] with x hx
  obtain ⟨N, hN⟩ := hx.bddAbove
  let T : ℕ := max R (N + 1)
  let D : ℝ := 3 + α * (T : ℝ)
  have hDlarge : 3 ≤ D := by
    dsimp only [D]
    linarith only [mul_nonneg hα (Nat.cast_nonneg (α := ℝ) T)]
  have hD : 0 ≤ D := by linarith only [hDlarge]
  refine ⟨D, hD, ?_⟩
  intro r
  have hlog := adRegularLog_nonneg r
  by_cases hTr : T ≤ r
  · have hr : R ≤ r := (le_max_left _ _).trans hTr
    have hn : N + 1 ≤ r := (le_max_right _ _).trans hTr
    have hgood : ⌊α * (r : ℝ)⌋₊ ≤
        precisionComplexityNat P B x (dyadicRadius r) +
          pinnedMeasureScale r := by
      by_contra hnot
      have hbad : x ∈ bad r := by
        simp only [bad, hr, ↓reduceIte, Set.mem_ofPred_eq]
        exact lt_of_not_ge hnot
      have hnr : r ≤ N := hN (show r ∈ {j | x ∈ bad j} from hbad)
      omega
    have hgoodReal :
        (⌊α * (r : ℝ)⌋₊ : ℝ) ≤
          (precisionComplexityNat P B x (dyadicRadius r) : ℝ) +
            (pinnedMeasureScale r : ℝ) := by exact_mod_cast hgood
    have hfloor := Nat.lt_floor_add_one (α * (r : ℝ))
    have htail := pinnedMeasureScale_log r
    have hscale : 2 * Real.logb 2 ((r : ℝ) + 2) ≤
        D * Real.logb 2 ((r : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hDlarge]) hlog
    linarith only [hgoodReal, hfloor, htail, hDlarge, hscale]
  · have hr : (r : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (lt_of_not_ge hTr).le
    have hlinear : α * (r : ℝ) ≤ D := by
      dsimp only [D]
      linarith only [mul_le_mul_of_nonneg_left hr hα]
    have hK : 0 ≤ (precisionComplexityNat P B x
        (dyadicRadius r) : ℝ) := Nat.cast_nonneg _
    linarith only [hlinear, hK, mul_nonneg hD hlog]

/-- A centered upper regularity estimate for Hausdorff measure
implies an upper estimate for balls about arbitrary points after
doubling the radius. Fiedler--Stull, Lemma 22, ball recentering. -/
theorem adRegularMeasure_ball_upper {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C ρ : ℝ)
    (hupper : ∀ x ∈ E, ∀ t : ℝ, 0 < t → t < ρ →
      Measure.hausdorffMeasure α (E ∩ Metric.ball x t) ≤
        ENNReal.ofReal (C * t ^ α))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (ht : 0 < t) (htρ : 2 * t < ρ) :
    adRegularMeasure E α (Metric.ball z t) ≤
      ENNReal.ofReal (C * (2 * t) ^ α) := by
  unfold adRegularMeasure
  rw [Measure.restrict_apply measurableSet_ball]
  by_cases hm : (Metric.ball z t ∩ E).Nonempty
  · obtain ⟨y, hy, hyE⟩ := hm
    have hsubset : Metric.ball z t ∩ E ⊆
        E ∩ Metric.ball y (2 * t) := by
      intro w hw
      refine ⟨hw.2, Metric.mem_ball.mpr ?_⟩
      have hwz := Metric.mem_ball.mp hw.1
      have hyz := Metric.mem_ball.mp hy
      have hzy : dist z y < t := by simpa only [dist_comm] using hyz
      exact (dist_triangle w z y).trans_lt (by linarith only [hwz, hzy])
    exact (measure_mono hsubset).trans
      (hupper y hyE (2 * t) (by linarith only [ht]) htρ)
  · have he : Metric.ball z t ∩ E = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw => hm ⟨w, hw⟩
    rw [he, measure_empty]
    exact bot_le

/-- The Hausdorff restriction with an upper power law at the
critical exponent has a logarithmic lower complexity bound for
every oracle, at almost every point and at all precisions.
Only the upper AD inequality at small positive radii is required.
Fiedler--Stull, Lemma 22, lower half. -/
theorem adRegular_lower_corridor_of_upper_bound {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C ρ : ℝ)
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hupper : ∀ x ∈ E, ∀ t : ℝ, 0 < t → t < ρ →
      Measure.hausdorffMeasure α (E ∩ Metric.ball x t) ≤
        ENNReal.ofReal (C * t ^ α))
    (B : Set ℕ) :
    ∀ᵐ x ∂adRegularMeasure E α, ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      α * (r : ℝ) - D * Real.logb 2 ((r : ℝ) + 2) - D ≤
        (precisionComplexityNat (euclideanPresentation n) B x
          (dyadicRadius r) : ℝ) := by
  obtain ⟨R, hR⟩ := exists_dyadicRadius_lt (show 0 < ρ / 2 by positivity)
  let M : ℝ≥0∞ := ENNReal.ofReal (C * (2 : ℝ) ^ α)
  have hM : M < ⊤ := ENNReal.ofReal_lt_top
  apply ae_precisionComplexity_lower_of_dyadic_ball_bound
    (euclideanPresentation n) (adRegularMeasure E α) α hα M hM R _ B
  intro r hr z
  have hδ : dyadicRadius r ≤ dyadicRadius R := dyadicRadius_antitone hr
  have hsmall : 2 * dyadicRadius r < ρ := by linarith only [hδ, hR]
  have hupperAt := adRegularMeasure_ball_upper E α C ρ hupper z
    (dyadicRadius r) (dyadicRadius_pos r) hsmall
  have hfloor : (⌊α * (r : ℝ)⌋₊ : ℝ) ≤ α * (r : ℝ) :=
    Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg _))
  have hpow :
      dyadicRadius r ^ α ≤ ((2 : ℝ)⁻¹) ^ ⌊α * (r : ℝ)⌋₊ := by
    rw [adRegular_dyadic_rpow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hfloor
  have hprod :
      C * (2 * dyadicRadius r) ^ α ≤
        (C * (2 : ℝ) ^ α) * ((2 : ℝ)⁻¹) ^ ⌊α * (r : ℝ)⌋₊ := by
    rw [Real.mul_rpow (by norm_num) (dyadicRadius_pos r).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
  calc
    adRegularMeasure E α (Metric.ball z (dyadicRadius r)) ≤
        ENNReal.ofReal (C * (2 * dyadicRadius r) ^ α) := hupperAt
    _ ≤ ENNReal.ofReal
          ((C * (2 : ℝ) ^ α) * ((2 : ℝ)⁻¹) ^ ⌊α * (r : ℝ)⌋₊) :=
      ENNReal.ofReal_le_ofReal hprod
    _ = M * ((2 : ℝ≥0∞)⁻¹) ^ ⌊α * (r : ℝ)⌋₊ := by
      rw [ENNReal.ofReal_mul
        (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)),
        adRegular_ofReal_dyadic_weight]

/-- Positive extended diameter supplies a positive real radius
below which equation (18) applies, including for unbounded E.
Fiedler--Stull, Section 5.2. -/
theorem adRegular_diameter_cutoff {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hd : 0 < Metric.ediam E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, t < ρ →
      ENNReal.ofReal t < Metric.ediam E := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Metric.ediam_pos_iff'.mp hd
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  refine ⟨dist x y, hdist, ?_⟩
  intro t ht
  calc
    ENNReal.ofReal t < ENNReal.ofReal (dist x y) :=
      (ENNReal.ofReal_lt_ofReal_iff hdist).mpr ht
    _ = edist x y := (edist_dist x y).symm
    _ ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem hx hy

/-- A set of diameter zero has zero positive-dimensional Hausdorff
measure. Fiedler--Stull, Lemma 22, degenerate diameter. -/
theorem adRegularMeasure_eq_zero_of_ediam_zero {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (hα : 0 < α) (hd : Metric.ediam E = 0) :
    adRegularMeasure E α = 0 := by
  unfold adRegularMeasure
  apply Measure.restrict_eq_zero.mpr
  have hsub := Metric.ediam_eq_zero_iff.mp hd
  rcases Set.eq_empty_or_nonempty E with he | ⟨x, hx⟩
  · rw [he, measure_empty]
  · let _ : NullSingletonClass
        (Measure.hausdorffMeasure α :
          Measure (EuclideanSpace ℝ (Fin n))) :=
      Measure.nullSingletonClass_hausdorff _ hα
    apply measure_mono_null (t := {x})
    · intro y hy
      exact Set.mem_singleton_iff.mpr (hsub hy hx)
    · exact measure_singleton x

/-- For every oracle, the geometric AD hypothesis implies the
critical lower logarithmic corridor almost everywhere, at every
precision. The exponent may be zero. Fiedler--Stull, Lemma 22. -/
theorem adRegular_lower_corridor {n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (α C : ℝ)
    (hAD : IsADRegular E α C) (B : Set ℕ) :
    ∀ᵐ x ∂adRegularMeasure E α, ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ,
      α * (r : ℝ) - D * Real.logb 2 ((r : ℝ) + 2) - D ≤
        (precisionComplexityNat (euclideanPresentation n) B x
          (dyadicRadius r) : ℝ) := by
  obtain ⟨_, hα, hC, hbounds⟩ := hAD
  by_cases ha : α = 0
  · subst α
    exact ae_of_all _ fun x =>
      ⟨0, le_rfl, fun r => by
        simpa only [zero_mul, sub_zero] using
          (Nat.cast_nonneg (α := ℝ)
            (precisionComplexityNat (euclideanPresentation n) B x
              (dyadicRadius r)))⟩
  · have hapos : 0 < α := lt_of_le_of_ne hα (Ne.symm ha)
    by_cases hd : Metric.ediam E = 0
    · rw [adRegularMeasure_eq_zero_of_ediam_zero E α hapos hd]
      simp
    · obtain ⟨ρ, hρ, hcut⟩ :=
        adRegular_diameter_cutoff E (pos_iff_ne_zero.mpr hd)
      exact adRegular_lower_corridor_of_upper_bound E α C ρ hα
        (by linarith only [hC]) hρ
        (fun x hx t ht htρ =>
          (hbounds x hx t ht (hcut t htρ)).2) B

end Kolmogorov.PointToSet
