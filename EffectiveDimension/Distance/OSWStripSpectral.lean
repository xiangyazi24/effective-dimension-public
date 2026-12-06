/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWStripRiesz
import EffectiveDimension.Distance.OSWStripIncidence
import EffectiveDimension.Distance.OSWUniformIncidenceRate

/-! # Spectral incidence comparison for the weighted strip axis law -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Metric Classical EffectiveDimension
open scoped ENNReal NNReal BigOperators SchwartzMap FourierTransform
universe u

/-- Coordinate version of the strip axis, with intercept (v+au). -/
def stripAxisCoordinates {ι : Type*} (s : ι → ℝ) (i : ι) (x : PlanePoint) : ℝ × ℝ :=
  (s i, x.ofLp 1+s i*x.ofLp 0)

/-- The slope-and-intercept coordinates of a strip are measurable. -/
theorem measurable_stripAxisCoordinates {ι : Type*} (s : ι → ℝ) (i : ι) :
    Measurable (stripAxisCoordinates s i) := by
  unfold stripAxisCoordinates
  fun_prop

/-- Returning to the Euclidean chart recovers the very same strip law. -/
theorem map_stripAxisCoordinates_eq {ι Y : Type*} [MeasurableSpace Y]
    (μ : Measure PlanePoint) (ν : Measure Y) (E : ι → Set (PlanePoint × Y)) (s : ι → ℝ) :
    (stripChartLaw μ ν E (stripAxisCoordinates s)).map oswBandPlane =
      stripChartLaw μ ν E (stripAxisMap s) := by
  unfold stripChartLaw weightedChartLaw
  rw [Measure.map_sum oswBandPlane.measurable.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_map oswBandPlane.measurable (measurable_stripAxisCoordinates s i)]
  rfl

private theorem axisLaw_total_le {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    (μ : Measure PlanePoint) (ν : Measure Y) [IsFiniteMeasure ν]
    (E : ι → Set (PlanePoint × Y)) (s : ι → ℝ) (hE : ∀ i, MeasurableSet (E i))
    {A : ℝ≥0∞} (htotal : ∀ x : PlanePoint, ∑ i, stripSectionWeight ν (E i) x ≤ A) :
    stripChartLaw μ ν E (stripAxisCoordinates s) univ ≤ A * μ univ := by
  rw [stripChartLaw_apply_univ μ ν E _ hE (measurable_stripAxisCoordinates s)]
  simp_rw [Measure.prod_apply (hE _)]
  change (∑ i, ∫⁻ x, stripSectionWeight ν (E i) x ∂μ) ≤ _
  rw [← lintegral_finsetSum _ (fun i _ => measurable_stripSectionWeight ν (hE i))]
  exact (lintegral_mono htotal).trans_eq (lintegral_const A)

private theorem axisLaw_ae_slope {ι Y : Type*} [MeasurableSpace Y]
    (μ : Measure PlanePoint) (ν : Measure Y) (E : ι → Set (PlanePoint × Y)) (s : ι → ℝ)
    {L : ℝ} (hL : ∀ i, |s i| ≤ L) :
    ∀ᵐ f ∂(stripChartLaw μ ν E (stripAxisCoordinates s)), |f.1| ≤ L := by
  apply ae_iff.mpr
  have hS : MeasurableSet {f : ℝ×ℝ | ¬ |f.1| ≤ L} :=
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).compl
  unfold stripChartLaw weightedChartLaw
  rw [Measure.sum_apply _ hS]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  rw [Measure.map_apply (measurable_stripAxisCoordinates s i) hS]
  have hh : stripAxisCoordinates s i ⁻¹' {f : ℝ×ℝ | ¬ |f.1| ≤ L} = ∅ := by
    ext x
    simp [stripAxisCoordinates, hL i]
  rw [hh, measure_empty]

/-- Choose the vertical cutoff radius before the slope bound. For each fixed
slope bound, a common finite coefficient compares heavy-section incidence
with the spectral upper bound, uniformly in the strips and mesh. -/
theorem exists_stripAxis_spectral_comparison
    (μ : Measure PlanePoint) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q : ℝ≥0} {Cp a σ γ D M Xwin : ℝ} {A B Dtarget : ℝ≥0∞}
    (hf : FrostmanBallBound μ q Cp) (ha : 0 ≤ a) (haq : a < (q:ℝ))
    (hA : A < ⊤) (hB : B < ⊤) (hDt : Dtarget < ⊤)
    (hγ₀ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (hσa₀ : 0 ≤ σ+a) (hσa₂ : σ+a ≤ 2)
    (hb : 0 < 3/2-γ/2-(σ+a)/2)
    (hpin : ∀ᵐ xy ∂(μ.prod μ), dist xy.1 xy.2 ≤ D ∧ |xy.2.ofLp 0| ≤ M) :
    ∃ T : ℝ, 0 < T ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {ι : Type u} [Fintype ι] (E : ι → Set (PlanePoint × (ℝ×ℝ))) (s : ι → ℝ)
        {mesh δ dtarget : ℝ},
      (∀ i, MeasurableSet (E i)) → (∀ i, |s i| ≤ L) →
      0 < mesh → 0 < δ → δ ≤ 1 → mesh ≤ (T/δ)⁻¹ → dtarget ≤ (T/δ)⁻¹ →
      (∀ r : ℝ, dtarget ≤ r → ((ν.map oswBandPlane).prod (ν.map oswBandPlane))
        {p : PlanePoint × PlanePoint | dist p.1 p.2 ≤ r} ≤ Dtarget * (ENNReal.ofReal r)^γ) →
      (∀ x : PlanePoint, ∑ i, stripSectionWeight ν (E i) x ≤ A) →
      (∀ (x : PlanePoint) (c r : ℝ), mesh ≤ r →
        ∑ i ∈ Finset.univ.filter (fun i => |s i-c| ≤ r), stripSectionWeight ν (E i) x ≤
          A * ENNReal.ofReal (r^a)) →
      (∀ (x : PlanePoint) (c r : ℝ), mesh ≤ r →
        ∑ i ∈ Finset.univ.filter (fun i => |s i-c| ≤ r), stripSectionWeight ν (E i) x ≤
          B * ENNReal.ofReal (r^σ)) →
      ∀ h : ℝ≥0∞,
      (∀ i x y, (x,y) ∈ E i → (y,stripAxisCoordinates s i x) ∈ lineTubeEvent Xwin δ) →
      (∀ i, ∀ᵐ x ∂μ, stripSectionWeight ν (E i) x = 0 ∨ h ≤ stripSectionWeight ν (E i) x) →
      let mass := (ν.prod (stripChartLaw μ ν E (stripAxisCoordinates s))) (lineTubeEvent Xwin δ)
      h * (∑ i, (μ.prod ν) (E i)) ≤ mass ∧
        mass ≤ C * ENNReal.ofReal (δ^((γ+(σ+a)-1)/2)) := by
  obtain ⟨H,T,hT,hH,_,hHpos,hHone⟩ := exists_bandlimited_interval_majorant 1
  obtain ⟨K,X,hX,hK,hKim,hKpos,hKone⟩ := exists_bandlimited_interval_majorant Xwin
  refine ⟨T,hT,?_⟩
  intro L hL₀
  let J := (A*B*ENNReal.ofReal ((max D (2*(L+1)*(M+1)))^a)*ENNReal.ofReal ((2:ℝ)^a)) *
    (∫⁻ xy : PlanePoint × PlanePoint, ENNReal.ofReal ((dist xy.1 xy.2)^(-a)) ∂(μ.prod μ))
  have hJ : J < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA hB) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
    (hf.lintegral_pair_dist_rpow_lt_top ha haq)
  obtain ⟨C,hC,hub⟩ := exists_uniform_lineTubeEvent_measure_le_rate_of_cutoffs H K
    (U := L) (Mμ := ν.real univ) (Mν := (A*μ univ).toReal) hDt hJ hX.le hL₀
    measureReal_nonneg hγ₀ hγ₂ hσa₀ hσa₂ hb (fun ξ h => hK ξ h.le) (fun t h => hH t h.le)
    hKim hKpos hKone hHpos hHone
  refine ⟨C,hC,?_⟩
  intro ι _ E s mesh δ dtarget hE hL hmesh hδ hδ₁ hm hd htarget htotal hfirst hsecond h hadmit hheavy
  let law := stripChartLaw μ ν E (stripAxisCoordinates s)
  have hφ := measurable_stripAxisCoordinates s
  let : IsFiniteMeasure law := isFiniteMeasure_stripChartLaw μ ν E _ hE hφ
  have hmL : law.real univ ≤ (A*μ univ).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_lt_top hA (measure_lt_top _ _)).ne
      (axisLaw_total_le μ ν E s hE htotal)
  have hpair := (stripAxisLaw_pairDist_le μ ν E s hE hf ha haq hA hB hmesh hL₀
    hpin hL htotal hfirst hsecond).2
  refine ⟨mul_sum_stripMass_le_prod_stripChartLaw μ ν E _ hE hφ
    (measurableSet_lineTubeEvent Xwin δ) h hadmit hheavy, ?_⟩
  apply hub ν law le_rfl hmL (axisLaw_ae_slope μ ν E s hL) hδ hδ₁ hd hm htarget
  intro r hr
  rw [map_stripAxisCoordinates_eq]
  rw [ENNReal.ofReal_rpow_of_pos (hmesh.trans_le hr)]
  exact hpair r hr

end Kolmogorov.PointToSet
