/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanFrostmanExistence
import EffectiveDimension.Distance.EuclideanFrostmanDyadic
import EffectiveDimension.Distance.MetricFrostmanBallBound
import EffectiveDimension.Projections.CofinalHausdorffMeasures
import EffectiveDimension.Projections.EuclideanAnalyticCofinal
import EffectiveDimension.Projections.OptimalOracleMeasureRetention
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cofinal point-dimension measures from dyadic Frostman bounds

Stull (2021), Theorem 13 and Corollary 14, general measure route.
The half-open dyadic cells are exactly the rational grid-code fibres.
Their geometric upper bound implies a Frostman ball bound and hence
the Hausdorff-null criterion for lower point dimension.

The coding domination hypothesis in precision retention has an
oracle-complexity exponent. It is supplied inside the cofinal-measure
closure theorem, separately from the geometric exponent.

For analytic sets, the cofinal conclusion is also given by
`euclideanAnalytic_hasCofinalPointDimensionMeasures`.
Compact extraction and Mattila, Theorem 8.8, supply the geometric
hypothesis below; compare Stull (2021), Lemma 15.
-/

namespace Kolmogorov.PointToSet

open Classical Filter MeasureTheory Set EuclideanFrostmanDyadic
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

/-- An eventual upper dyadic cell-mass estimate for a measure supported
on a set. The positive constant and starting scale precede all scales,
points and cell labels. Stull (2021), Theorem 13. -/
def FrostmanDyadicUpperBound (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ≥0) (C : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < C ∧ ν Eᶜ = 0 ∧
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ᵐ x ∂ν,
      ∀ a : Index n, x ∈ cell r a →
        ν (cell r a) ≤ ENNReal.ofReal (C * side r ^ (t : ℝ))

/-- An almost-everywhere upper bound on containing cells bounds every
cell, because a cell violating it is null.
Stull (2021), Theorem 13, dyadic mass estimates. -/
theorem FrostmanDyadicUpperBound.cell_bound
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {t : ℝ≥0} {C : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (h : FrostmanDyadicUpperBound n E t C ν) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ a : Index n,
      ν (cell r a) ≤ ENNReal.ofReal (C * side r ^ (t : ℝ)) := by
  obtain ⟨R, hR⟩ := h.2.2
  refine ⟨R, ?_⟩
  intro r hr a
  by_contra hbad
  have hz : ν (cell r a) = 0 := by
    apply measure_mono_null ?_ (ae_iff.mp (hR r hr))
    intro x hx hgood
    exact hbad (hgood a hx)
  apply hbad
  rw [hz]
  exact bot_le

/-- A rational grid-code fibre is exactly its half-open dyadic cell,
with no enlargement of the geometric constant.
Stull (2021), Theorem 13, dyadic measure coding. -/
theorem realDyadicGrid_code_fibre_eq_cell (n r : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    {y : EuclideanSpace ℝ (Fin n) |
      rationalEuclideanVectorCode n (realDyadicGrid y r) =
        rationalEuclideanVectorCode n (realDyadicGrid x r)} =
      cell r (label r x) := by
  ext y
  change
    (rationalEuclideanVectorCode n (realDyadicGrid y r) =
      rationalEuclideanVectorCode n (realDyadicGrid x r)) ↔
    label r y = label r x
  constructor
  · intro h
    have hg := congrArg (rationalEuclideanVectorDecode n) h
    simp only [rationalEuclideanVectorDecode_code] at hg
    funext i
    have hi := congrFun hg i
    have hz : (2 : ℚ) ^ r ≠ 0 := by positivity
    have hi' := congrArg (fun q : ℚ => q * (2 : ℚ) ^ r) hi
    dsimp only [realDyadicGrid, realDyadicFloor] at hi'
    rw [div_mul_cancel₀ _ hz, div_mul_cancel₀ _ hz] at hi'
    have hi'' :
        ⌊y i * (2 : ℝ) ^ r⌋ = ⌊x i * (2 : ℝ) ^ r⌋ := by
      exact_mod_cast hi'
    simpa only [label, coord, side, one_div, inv_pow,
      div_inv_eq_mul] using hi''
  · intro h
    apply congrArg (rationalEuclideanVectorCode n)
    funext i
    have hi := congrFun h i
    have hi' :
        ⌊y i * (2 : ℝ) ^ r⌋ = ⌊x i * (2 : ℝ) ^ r⌋ := by
      simpa only [label, coord, side, one_div, inv_pow,
        div_inv_eq_mul] using hi
    simp only [realDyadicGrid, realDyadicFloor, hi']

/-- The geometric upper bound controls the precise fibres used by
measure precision retention, including unused codes, with the same
constant and threshold. Stull (2021), Theorem 13. -/
theorem FrostmanDyadicUpperBound.gridCode_bound
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {t : ℝ≥0} {C : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (h : FrostmanDyadicUpperBound n E t C ν) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ w : BitString,
      ν {y : EuclideanSpace ℝ (Fin n) |
        rationalEuclideanVectorCode n (realDyadicGrid y r) = w} ≤
          ENNReal.ofReal (C * side r ^ (t : ℝ)) := by
  obtain ⟨R, hR⟩ := h.cell_bound
  refine ⟨R, ?_⟩
  intro r hr w
  by_cases hw : ∃ x : EuclideanSpace ℝ (Fin n),
      rationalEuclideanVectorCode n (realDyadicGrid x r) = w
  · obtain ⟨x, rfl⟩ := hw
    rw [realDyadicGrid_code_fibre_eq_cell n r x]
    exact hR r hr (label r x)
  · have he : {y : EuclideanSpace ℝ (Fin n) |
        rationalEuclideanVectorCode n (realDyadicGrid y r) = w} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hw ⟨y, hy⟩
    rw [he, measure_empty]
    exact bot_le

private theorem exists_dyadic_scale_ge {R : ℕ} {r : ℝ}
    (hr : 0 < r) (hsmall : r ≤ side R) :
    ∃ j : ℕ, R ≤ j ∧ r ≤ side j ∧ side j ≤ 2 * r := by
  have hlim : Tendsto side atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ j : ℕ, side j < r := (hlim.eventually_lt_const hr).exists
  have hRone : side R ≤ 1 := by
    dsimp [side]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hzero : Nat.find hex ≠ 0 := by
    intro hz
    have hs := Nat.find_spec hex
    rw [hz] at hs
    exact (not_lt_of_ge (hsmall.trans hRone)) (by simpa [side] using hs)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  have hlt := Nat.find_spec hex
  rw [hj] at hlt
  have hRj : R ≤ j := by
    by_contra hnot
    have hjR : j + 1 ≤ R := by omega
    have hside : side R ≤ side (j + 1) := by
      dsimp [side]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjR
    exact (not_lt_of_ge (hsmall.trans hside)) hlt
  refine ⟨j, hRj, le_of_not_gt (Nat.find_min hex (by rw [hj]; omega)), ?_⟩
  rw [side_succ] at hlt
  linarith only [hlt]

/-- Eventual upper dyadic cell estimates for a finite measure imply
a Frostman ball bound at the same exponent.
Mattila, Theorem 8.8; Stull (2021), Theorem 13. -/
theorem metricFrostmanBallBound_of_dyadicUpper
    {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure ν] {t : ℝ≥0} (ht : 0 < t)
    {C : ℝ} (hC : 0 < C) (R : ℕ)
    (hcell : ∀ r : ℕ, R ≤ r → ∀ a : Index n,
      ν (cell r a) ≤ ENNReal.ofReal (C * side r ^ (t : ℝ))) :
    ∃ D : ℝ, MetricFrostmanBallBound ν t D := by
  let A : ℝ := ((3 : ℝ) ^ n * C) * (2 : ℝ) ^ (t : ℝ)
  let B : ℝ := (ν univ).toReal / side R ^ (t : ℝ)
  have hside : 0 < side R ^ (t : ℝ) :=
    Real.rpow_pos_of_pos (side_pos R) _
  have hA : 0 < A :=
    mul_pos (mul_pos (by positivity) hC)
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hB : 0 ≤ B :=
    div_nonneg ENNReal.toReal_nonneg hside.le
  have hAA : A ≤ A + B := by linarith only [hB]
  have hBB : B ≤ A + B := by linarith only [hA]
  refine ⟨A + B, ⟨ht, add_pos_of_pos_of_nonneg hA hB, ?_⟩⟩
  intro x r hr
  have hrpow : 0 ≤ r ^ (t : ℝ) := Real.rpow_nonneg hr.le _
  by_cases hsmall : r ≤ side R
  · obtain ⟨j, hRj, hlow, hupp⟩ := exists_dyadic_scale_ge hr hsmall
    have hball :
        ν (Metric.ball x r) ≤
          (3 : ℝ≥0∞) ^ n * ENNReal.ofReal (C * side j ^ (t : ℝ)) := by
      calc
        ν (Metric.ball x r) ≤ ν (⋃ a ∈ nearby j x, cell j a) :=
          measure_mono (ball_subset_cells hlow)
        _ ≤ ∑ a ∈ nearby j x, ν (cell j a) :=
          measure_biUnion_finset_le _ _
        _ ≤ ∑ _a ∈ nearby j x, ENNReal.ofReal (C * side j ^ (t : ℝ)) :=
          Finset.sum_le_sum fun a _ => hcell j hRj a
        _ = (3 : ℝ≥0∞) ^ n *
            ENNReal.ofReal (C * side j ^ (t : ℝ)) := by
          simp [card_nearby, nsmul_eq_mul]
    have hpow := Real.rpow_le_rpow (side_pos j).le hupp t.prop
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hpow
    have hcast :
        (3 : ℝ≥0∞) ^ n * ENNReal.ofReal (C * side j ^ (t : ℝ)) ≤
          ENNReal.ofReal (A * r ^ (t : ℝ)) := by
      have hthree :
          (3 : ℝ≥0∞) ^ n = ENNReal.ofReal ((3 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        norm_num
      rw [hthree, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        (3 : ℝ) ^ n * (C * side j ^ (t : ℝ)) =
            ((3 : ℝ) ^ n * C) * side j ^ (t : ℝ) := by ring
        _ ≤ ((3 : ℝ) ^ n * C) *
            ((2 : ℝ) ^ (t : ℝ) * r ^ (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (by positivity) hC.le)
        _ = A * r ^ (t : ℝ) := by dsimp [A]; ring
    exact (hball.trans hcast).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAA hrpow))
  · have hpow : side R ^ (t : ℝ) ≤ r ^ (t : ℝ) :=
      Real.rpow_le_rpow (side_pos R).le (le_of_not_ge hsmall) t.prop
    have hmass : (ν univ).toReal ≤ (A + B) * r ^ (t : ℝ) := by
      calc
        (ν univ).toReal = B * side R ^ (t : ℝ) := by
          dsimp [B]
          exact (div_mul_cancel₀ _ hside.ne').symm
        _ ≤ (A + B) * r ^ (t : ℝ) :=
          mul_le_mul hBB hpow hside.le (add_nonneg hA.le hB)
    calc
      ν (Metric.ball x r) ≤ ν univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (ν univ).toReal :=
        (ENNReal.ofReal_toReal (measure_lt_top ν univ).ne).symm
      _ ≤ ENNReal.ofReal ((A + B) * r ^ (t : ℝ)) :=
        ENNReal.ofReal_le_ofReal hmass

/-- An upper dyadic Frostman estimate forces lower point dimension
at least its exponent almost everywhere for each oracle.
Stull (2021), Theorem 13, dimension of measure-typical points. -/
theorem FrostmanDyadicUpperBound.ae_pointDimension_ge
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {t : ℝ≥0} {C : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure ν] (h : FrostmanDyadicUpperBound n E t C ν)
    (ht : 0 < t) (P : Presentation (EuclideanSpace ℝ (Fin n)))
    (J : Set ℕ) :
    ∀ᵐ x ∂ν, (t : ℝ≥0∞) ≤ (staticPointDimensions P J x).1 := by
  obtain ⟨R, hR⟩ := h.cell_bound
  obtain ⟨D, hD⟩ := metricFrostmanBallBound_of_dyadicUpper ν ht h.1 R hR
  exact ae_pointDimension_ge_of_hausdorffNull P ν t
    (fun S hS => hD.measure_zero_of_dimH_lt hS) J

/-- Subcritical upper dyadic Frostman measures give cofinal point-dimension
measures for any Euclidean presentation. The measure precedes the oracle.
Stull (2021), Theorem 13 and Corollary 14. -/
theorem hasCofinalPointDimensionMeasures_of_frostmanUpper
    {n : ℕ} (P : Presentation (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < dimH E →
      ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
        IsFiniteMeasure ν ∧ ν ≠ 0 ∧
          ∃ C : ℝ, FrostmanDyadicUpperBound n E t C ν) :
    HasCofinalPointDimensionMeasures P E := by
  intro q hq hqE
  let t : ℝ≥0 := Real.toNNReal (q : ℝ)
  have htr : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.le
  have ht : 0 < t := by exact_mod_cast (htr.symm ▸ hq)
  have htE : (t : ℝ≥0∞) < dimH E := hqE
  obtain ⟨ν, hfinite, hnz, C, hF⟩ := h t ht htE
  let : IsFiniteMeasure ν := hfinite
  refine ⟨ν, hfinite, hnz, hF.2.1, fun J => ?_⟩
  change ∀ᵐ x ∂ν, (t : ℝ≥0∞) ≤ (staticPointDimensions P J x).1
  exact hF.ae_pointDimension_ge ht P J

/-- A nonempty Euclidean set with subcritical upper dyadic Frostman
measures has an optimal Hausdorff oracle. The cofinal-measure theorem
supplies the required precision retention.
Stull (2021), Theorem 13 and Corollary 14. -/
theorem exists_optimalHausdorffOracle_of_frostmanUpper
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (hne : E.Nonempty)
    (h : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < dimH E →
      ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
        IsFiniteMeasure ν ∧ ν ≠ 0 ∧
          ∃ C : ℝ, FrostmanDyadicUpperBound n E t C ν) :
    ∃ B : Set ℕ, OptimalHausdorffOracle (euclideanPresentation n) E B :=
  exists_optimalHausdorffOracle_euclidean_of_cofinalMeasures n E hne
    (hasCofinalPointDimensionMeasures_of_frostmanUpper
      (euclideanPresentation n) E h)

/-- A Frostman ball bound gives the dyadic upper bound with constant
multiplied by dimension plus two to the exponent, starting at scale zero.
Mattila, Theorem 8.8; Stull (2021), Theorem 13. -/
theorem MetricFrostmanBallBound.frostmanDyadicUpperBound
    {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} {t : ℝ≥0} {C : ℝ}
    (hF : MetricFrostmanBallBound ν t C) (hE : ν Eᶜ = 0) :
    FrostmanDyadicUpperBound n E t
      (C * ((n : ℝ) + 2) ^ (t : ℝ)) ν := by
  refine ⟨mul_pos hF.constant_pos
    (Real.rpow_pos_of_pos (by positivity) _), hE, 0, ?_⟩
  intro r _
  apply Filter.Eventually.of_forall
  intro x a hx
  have hsub : cell r a ⊆ Metric.ball x (((n : ℝ) + 2) * side r) := by
    intro y hy
    have hed :
        edist y x ≤ ENNReal.ofReal (((n : ℝ) + 1) * side r) :=
      (Metric.edist_le_ediam_of_mem hy hx).trans (ediam_cell_le r a)
    have hnonneg : 0 ≤ ((n : ℝ) + 1) * side r :=
      mul_nonneg (by positivity) (side_pos r).le
    have hd : dist y x ≤ ((n : ℝ) + 1) * side r :=
      (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
        (by simpa only [edist_dist] using hed)
    exact Metric.mem_ball.mpr
      (hd.trans_lt (mul_lt_mul_of_pos_right (by linarith) (side_pos r)))
  calc
    ν (cell r a) ≤ ν (Metric.ball x (((n : ℝ) + 2) * side r)) :=
      measure_mono hsub
    _ ≤ ENNReal.ofReal (C * (((n : ℝ) + 2) * side r) ^ (t : ℝ)) :=
      hF.bound x _ (mul_pos (by positivity) (side_pos r))
    _ = ENNReal.ofReal
        ((C * ((n : ℝ) + 2) ^ (t : ℝ)) * side r ^ (t : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (side_pos r).le]
      congr 1
      ring

/-- A compact subset above a positive dimension exponent supplies
a finite nonzero upper dyadic Frostman measure supported on the larger set.
Mattila, Theorem 8.8; Stull (2021), Lemma 15. -/
theorem exists_frostmanDyadicUpperBound_of_compact_subset
    {n : ℕ} {E K : Set (EuclideanSpace ℝ (Fin n))}
    (hKE : K ⊆ E) (hK : IsCompact K) {t : ℝ≥0}
    (ht : 0 < t) (htK : (t : ℝ≥0∞) < dimH K) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsFiniteMeasure ν ∧ ν ≠ 0 ∧
        ∃ C : ℝ, FrostmanDyadicUpperBound n E t C ν := by
  obtain ⟨ν, hν, hνK, D, hD⟩ := euclideanFrostmanLemma hK ht htK
  have hfinite : IsFiniteMeasure ν := ⟨by simp [hν]⟩
  have hnz : ν ≠ 0 := by intro hz; simp [hz] at hν
  have hsupport : ν Eᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hKE) hνK
  exact ⟨ν, hfinite, hnz, D * ((n : ℝ) + 2) ^ (t : ℝ),
    hD.frostmanDyadicUpperBound hsupport⟩

/-- Analytic Euclidean sets have upper dyadic Frostman measures at every
positive subcritical exponent, by compact extraction.
Stull (2021), Lemma 15; Mattila, Theorem 8.8. -/
theorem exists_frostmanDyadicUpperBound_of_analytic
    {n : ℕ} (hn : 0 < n) (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE : AnalyticSet E) {t : ℝ≥0} (ht : 0 < t)
    (htE : (t : ℝ≥0∞) < dimH E) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsFiniteMeasure ν ∧ ν ≠ 0 ∧
        ∃ C : ℝ, FrostmanDyadicUpperBound n E t C ν := by
  obtain ⟨K, hKE, hK, htK⟩ :=
    euclidean_exists_compact_dimH_gt_of_analytic hn hE htE
  exact exists_frostmanDyadicUpperBound_of_compact_subset hKE hK ht htK

end

end Kolmogorov.PointToSet
