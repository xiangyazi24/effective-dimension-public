/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWAxisRiesz
import EffectiveDimension.Distance.OSWPinEnergy
import EffectiveDimension.Distance.OSWStripPairEnergy
import EffectiveDimension.Distance.OSWSlopeBand

/-! # Euclidean pair correlation for weighted axis strips -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Classical
open scoped ENNReal NNReal BigOperators

private theorem sq_dist_plane (x y : PlanePoint) :
    dist x y ^ 2 = |x.ofLp 0-y.ofLp 0|^2 + |x.ofLp 1-y.ofLp 1|^2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rfl

private theorem coord0_dist_le (x y : PlanePoint) : |x.ofLp 0-y.ofLp 0| ≤ dist x y := by
  nlinarith [sq_dist_plane x y, sq_nonneg |x.ofLp 1-y.ofLp 1|, dist_nonneg (x := x) (y := y),
    abs_nonneg (x.ofLp 0-y.ofLp 0)]

private theorem coord1_dist_le (x y : PlanePoint) : |x.ofLp 1-y.ofLp 1| ≤ dist x y := by
  nlinarith [sq_dist_plane x y, sq_nonneg |x.ofLp 0-y.ofLp 0|, dist_nonneg (x := x) (y := y),
    abs_nonneg (x.ofLp 1-y.ofLp 1)]

private theorem half_dist_le_coord_max (x y : PlanePoint) :
    dist x y / 2 ≤ max |x.ofLp 0-y.ofLp 0| |x.ofLp 1-y.ofLp 1| := by
  let d := max |x.ofLp 0-y.ofLp 0| |x.ofLp 1-y.ofLp 1|
  have h0 := pow_le_pow_left₀ (abs_nonneg (x.ofLp 0-y.ofLp 0))
    (show |x.ofLp 0-y.ofLp 0| ≤ d from le_max_left _ _) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg (x.ofLp 1-y.ofLp 1))
    (show |x.ofLp 1-y.ofLp 1| ≤ d from le_max_right _ _) 2
  change dist x y / 2 ≤ d
  nlinarith [sq_dist_plane x y, sq_nonneg d, dist_nonneg (x := x) (y := y),
    (abs_nonneg (x.ofLp 0-y.ofLp 0)).trans (le_max_left _ _ : _ ≤ d)]

private theorem scale_dist_rpow (d a : ℝ) (hd : 0 < d) :
    (d/2)^(-a) = (2:ℝ)^a*d^(-a) := by
  rw [Real.div_rpow hd.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  simp [div_eq_mul_inv, mul_comm]

/-- The map sending a plane point to the pair (slope, intercept) of the line of slope
`s i` through it, placed in the plane. -/
noncomputable def stripAxisMap {ι : Type*} (s : ι → ℝ) (i : ι) (x : PlanePoint) : PlanePoint :=
  oswBandPlane (s i,x.ofLp 1+s i*x.ofLp 0)

/-- A Frostman pin law and directional bounds on strip-section weights give
Euclidean pair correlation for the actual chart law, uniformly for positive
radii above the mesh. The constant uses the Euclidean pin Riesz energy. -/
theorem stripAxisLaw_pairDist_le {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    (μ : Measure PlanePoint) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : ι → Set (PlanePoint × Y)) (s : ι → ℝ) (hE : ∀ i, MeasurableSet (E i))
    {q : ℝ≥0} {C a σ D M L mesh : ℝ} {A B : ℝ≥0∞}
    (hf : FrostmanBallBound μ q C) (ha : 0 ≤ a) (haq : a < (q:ℝ))
    (hA : A < ⊤) (hB : B < ⊤) (hmesh : 0 < mesh) (hL₀ : 0 ≤ L)
    (hpin : ∀ᵐ xy ∂(μ.prod μ), dist xy.1 xy.2 ≤ D ∧ |xy.2.ofLp 0| ≤ M)
    (hL : ∀ i, |s i| ≤ L)
    (htotal : ∀ x : PlanePoint, ∑ i, stripSectionWeight ν (E i) x ≤ A)
    (hfirst : ∀ (x : PlanePoint) (c r : ℝ), mesh ≤ r →
      ∑ i ∈ Finset.univ.filter (fun i => |s i-c| ≤ r), stripSectionWeight ν (E i) x ≤
        A * ENNReal.ofReal (r^a))
    (hsecond : ∀ (x : PlanePoint) (c r : ℝ), mesh ≤ r →
      ∑ i ∈ Finset.univ.filter (fun i => |s i-c| ≤ r), stripSectionWeight ν (E i) x ≤
        B * ENNReal.ofReal (r^σ)) :
    let K := (A*B*ENNReal.ofReal ((max D (2*(L+1)*(M+1)))^a)*ENNReal.ofReal ((2:ℝ)^a)) *
      (∫⁻ xy : PlanePoint × PlanePoint, ENNReal.ofReal ((dist xy.1 xy.2)^(-a)) ∂(μ.prod μ))
    K < ⊤ ∧ ∀ ρ : ℝ, mesh ≤ ρ →
      ((stripChartLaw μ ν E (stripAxisMap s)).prod
        (stripChartLaw μ ν E (stripAxisMap s))) {p | dist p.1 p.2 ≤ ρ} ≤
          K * ENNReal.ofReal (ρ^(σ+a)) := by
  let : NullSingletonClass μ := ⟨hf.measure_singleton_eq_zero⟩
  let R := max D (2*(L+1)*(M+1))
  let W : PlanePoint × PlanePoint → ℝ≥0∞ :=
    fun xy => ENNReal.ofReal ((dist xy.1 xy.2)^(-a))
  let J := A*B*ENNReal.ofReal (R^a)*ENNReal.ofReal ((2:ℝ)^a)
  let P := ∫⁻ xy, W xy ∂(μ.prod μ)
  have hP : P < ⊤ := hf.lintegral_pair_dist_rpow_lt_top ha haq
  have hJ : J < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA hB) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  refine ⟨ENNReal.mul_lt_top hJ hP, ?_⟩
  intro ρ hρ
  have hp : 0 < ρ := hmesh.trans_le hρ
  let V : Set (PlanePoint × PlanePoint) := {p | dist p.1 p.2 ≤ ρ}
  let F := V.indicator (1 : PlanePoint × PlanePoint → ℝ≥0∞)
  have hv : MeasurableSet V :=
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hφ (i : ι) : Measurable (stripAxisMap s i) := by
    unfold stripAxisMap
    exact oswBandPlane.measurable.comp (by fun_prop)
  have hI : Measurable F := measurable_const.indicator hv
  have hW : Measurable W :=
    ((continuous_fst.dist continuous_snd).measurable.pow_const _).ennreal_ofReal
  change (_ : ℝ≥0∞) ≤ _
  rw [← lintegral_indicator_one hv, lintegral_stripChartLaw_prod μ ν E _ hE hφ F hI]
  have hbound : (∫⁻ xy, ∑ ij : ι×ι,
      (ν (Prod.mk xy.1 ⁻¹' E ij.1)*ν (Prod.mk xy.2 ⁻¹' E ij.2)) *
        F (stripAxisMap s ij.1 xy.1,stripAxisMap s ij.2 xy.2) ∂(μ.prod μ)) ≤
      ∫⁻ xy, (J*ENNReal.ofReal (ρ^(σ+a)))*W xy ∂(μ.prod μ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_pair_ne_of_noAtoms μ, hpin] with xy hne hxy
    let x := xy.1
    let y := xy.2
    let w := fun i => stripSectionWeight ν (E i) x
    let z := fun i => stripSectionWeight ν (E i) y
    let Q i j := axisPairClose (x.ofLp 0) (x.ofLp 1) (y.ofLp 0) (y.ofLp 1) ρ (s i) (s j)
    have hbin : ∀ i j, (stripAxisMap s i x,stripAxisMap s j y) ∈ V → Q i j := by
      intro i j hij
      have h : dist (stripAxisMap s i x) (stripAxisMap s j y) ≤ ρ := hij
      constructor
      · rw [abs_sub_comm]
        exact (coord0_dist_le (stripAxisMap s i x) (stripAxisMap s j y)).trans h
      · exact (coord1_dist_le (stripAxisMap s i x) (stripAxisMap s j y)).trans h
    calc
      _ ≤ ∑ ij : ι×ι, if Q ij.1 ij.2 then w ij.1*z ij.2 else 0 := by
        apply Finset.sum_le_sum
        intro ij _
        by_cases hij : (stripAxisMap s ij.1 x,stripAxisMap s ij.2 y) ∈ V
        · rw [ite_eq_left (hbin _ _ hij)]
          change (w ij.1*z ij.2) * V.indicator (1 : PlanePoint × PlanePoint → ℝ≥0∞)
            (stripAxisMap s ij.1 x,stripAxisMap s ij.2 y) ≤ _
          rw [indicator_of_mem hij]
          simp
        · change (w ij.1*z ij.2) * V.indicator (1 : PlanePoint × PlanePoint → ℝ≥0∞)
            (stripAxisMap s ij.1 x,stripAxisMap s ij.2 y) ≤ _
          rw [indicator_of_notMem hij, mul_zero]
          exact bot_le
      _ = ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ.filter (Q i), w i*z j := by
        simpa only [Finset.univ_product_univ] using
          weightedClosePairSum_eq_product Finset.univ Finset.univ w z Q
      _ ≤ (A*B*ENNReal.ofReal (R^a)) * ENNReal.ofReal
          (ρ^(σ+a)*(dist x y / 2)^(-a)) := by
        have hd : 0 < dist x y := dist_pos.mpr hne
        exact weightedCloseAxisPairSum_le_riesz Finset.univ Finset.univ s s w z
          hp (half_pos hd) (by linarith [hxy.1]) hρ hL₀ hxy.2 ha (fun i _ => hL i)
          (half_dist_le_coord_max x y) (htotal x) (hfirst x)
          (fun c => hsecond y c ρ hρ)
      _ = _ := by
        rw [scale_dist_rpow _ _ (dist_pos.mpr hne)]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        change _ = (A*B*ENNReal.ofReal (R^a)*ENNReal.ofReal ((2:ℝ)^a)*
          ENNReal.ofReal (ρ^(σ+a))) * ENNReal.ofReal ((dist x y)^(-a))
        ac_rfl
  refine hbound.trans_eq ?_
  rw [lintegral_const_mul _ hW]
  change (J * ENNReal.ofReal (ρ^(σ+a))) * P = J * P * ENNReal.ofReal (ρ^(σ+a))
  ac_rfl

end Kolmogorov.PointToSet
