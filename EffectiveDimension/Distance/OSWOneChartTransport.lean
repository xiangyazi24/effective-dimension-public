/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWOneChartImprovement
import EffectiveDimension.Distance.OSWCoordinateSwap
import EffectiveDimension.Distance.OSWPinLineTubeChart

/-! # Transport the one-chart improvement to the Euclidean plane -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal

private noncomputable abbrev planeCoords := oswBandPlane.symm

/-- Restricting to a relation section commutes with a measurable coordinate
equivalence in each variable. -/
theorem map_section_apply_equiv
    {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    (e : X ≃ᵐ X') (f : Y ≃ᵐ Y') (ν : Measure Y) (G : Set (X×Y))
    (hG : MeasurableSet G) (x : X) {B : Set Y'} (hB : MeasurableSet B) :
    ((ν.map f).restrict (Prod.mk (e x) ⁻¹' ((e.prodCongr f).symm ⁻¹' G))) B =
      (ν.restrict (Prod.mk x ⁻¹' G)) (f ⁻¹' B) := by
  have hS : MeasurableSet (Prod.mk (e x) ⁻¹' ((e.prodCongr f).symm ⁻¹' G)) :=
    measurable_prodMk_left ((e.prodCongr f).symm.measurable hG)
  rw [Measure.restrict_apply hB, Measure.restrict_apply (f.measurable hB),
    Measure.map_apply f.measurable (hB.inter hS)]
  congr 1
  ext y
  simp
  intro _
  change ((e.prodCongr f).symm ((e.prodCongr f) (x,y)) ∈ G ↔ (x,y) ∈ G)
  rw [MeasurableEquiv.symm_apply_apply]

/-- Euclidean tube bounds on surviving target sections give the required
signed-chart bound for every real slope, without a bounded-slope
hypothesis. The chart radius may be widened by the fixed factor two. -/
theorem signedSection_le_of_pinLineTube
    (ν : Measure PlanePoint) {G : Set (PlanePoint × PlanePoint)} (hG : MeasurableSet G)
    (T : PlanePoint ≃ₗᵢ[ℝ] PlanePoint) {K : ℝ≥0∞} {σ w : ℝ} (hw : 0 < w)
    (hdir : ∀ (x e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      (ν.restrict (Prod.mk x ⁻¹' G)) (pinLineTube x e r) ≤ K * ENNReal.ofReal (r^σ)) :
    let P := T.toHomeomorph.toMeasurableEquiv
    let Y := P.trans planeCoords
    let H := (P.prodCongr Y).symm ⁻¹' G
    ∀ (x : PlanePoint) (c ρ : ℝ), 0 < ρ →
      ((ν.map Y).restrict (Prod.mk x ⁻¹' H))
        (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c (w*ρ)) ≤
      (K * ENNReal.ofReal ((2*w)^σ)) * ENNReal.ofReal (ρ^σ) := by
  let P := T.toHomeomorph.toMeasurableEquiv
  let Y := P.trans planeCoords
  let H := (P.prodCongr Y).symm ⁻¹' G
  dsimp only
  intro u c ρ hρ
  let x := P.symm u
  have hxu : P x = u := P.apply_symm_apply _
  have hwρ : 0 < w*ρ := mul_pos hw hρ
  let B := oswThroughPinTube (u.ofLp 0,u.ofLp 1) c (w*ρ)
  have hB := measurableSet_oswThroughPinTube (u.ofLp 0,u.ofLp 1) c (w*ρ)
  have hsub : Y ⁻¹' B ⊆ pinLineTube x (T.symm (oswSlopeUnit c)) (2*(w*ρ)) := by
    intro y hy
    have hmem : T y ∈ pinLineTube u (oswSlopeUnit c) (2*(w*ρ)) :=
      oswThroughPinTube_subset_pinLineTube u c (w*ρ) _ (by linarith) hy
    have he := preimage_pinLineTube_linearIsometryEquiv T x
      (T.symm (oswSlopeUnit c)) (2*(w*ρ))
    rw [T.apply_symm_apply, show T x = u from hxu] at he
    exact he ▸ hmem
  change ((ν.map Y).restrict (Prod.mk u ⁻¹' H)) B ≤ _
  rw [← hxu, map_section_apply_equiv P Y ν G hG x hB]
  refine (measure_mono hsub).trans ((hdir x _ (by rw [T.symm.norm_map, norm_oswSlopeUnit])
    _ (by positivity)).trans_eq ?_)
  rw [show 2*(w*ρ) = (2*w)*ρ by ring, Real.mul_rpow (by positivity) hρ.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc]

private theorem plane_dist_le_twice_coord_max (x y : PlanePoint) :
    dist x y ≤ 2*max |y.ofLp 0-x.ofLp 0| |y.ofLp 1-x.ofLp 1| := by
  let d := max |y.ofLp 0-x.ofLp 0| |y.ofLp 1-x.ofLp 1|
  have h0 := pow_le_pow_left₀ (abs_nonneg (y.ofLp 0-x.ofLp 0))
    (show |y.ofLp 0-x.ofLp 0| ≤ d from le_max_left _ _) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg (y.ofLp 1-x.ofLp 1))
    (show |y.ofLp 1-x.ofLp 1| ≤ d from le_max_right _ _) 2
  have hs : dist x y ^ 2 = |y.ofLp 0-x.ofLp 0|^2 + |y.ofLp 1-x.ofLp 1|^2 := by
    rw [dist_comm, dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl
  change dist x y ≤ 2*d
  nlinarith [sq_nonneg d, dist_nonneg (x := x) (y := y),
    (abs_nonneg (y.ofLp 0-x.ofLp 0)).trans (le_max_left _ _ : _ ≤ d)]

/-- In either isometric chart (identity or coordinate swap), a Euclidean
input tube bound gives a Borel improvement with the same additive loss
on the original product measure. The finite improved constant is uniform
over the starting relation. -/
theorem exists_oswOneChartImprovement_plane
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (T : PlanePoint ≃ₗᵢ[ℝ] PlanePoint)
    {p q : ℝ≥0} {Cp Cq R g W D M a σ η : ℝ} {K ε : ℝ≥0∞}
    (hpin : FrostmanBallBound μ q Cq) (htarget : FrostmanBallBound ν p Cp)
    (hp₂ : (p:ℝ) ≤ 2) (ha : 0 ≤ a) (haq : a < (q:ℝ))
    (haσ : a ≤ σ) (hK : K < ⊤) (hε : 0 < ε) (hη : 0 < η)
    (hR : 0 ≤ R) (hg : 0 < g) (hWgeom : 1+2*R ≤ W) (hσa₂ : σ+a ≤ 2)
    (hb : 0 < 3/2-(p:ℝ)/2-(σ+a)/2)
    (he : σ+2*η < ((p:ℝ)+(σ+a)-1)/2)
    (hpinBound : ∀ᵐ xy ∂(μ.prod μ), dist xy.1 xy.2 ≤ D ∧ ‖xy.2‖ ≤ M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ G : Set (PlanePoint × PlanePoint), MeasurableSet G →
      (∀ x y, (x,y) ∈ G → ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ 2*g ≤ dist x y) →
      (∀ (x e : PlanePoint), ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        (ν.restrict (Prod.mk x ⁻¹' G)) (pinLineTube x e r) ≤ K * ENNReal.ofReal (r^σ)) →
      ∃ G' ⊆ G, MeasurableSet G' ∧ (μ.prod ν) (G \ G') < ε ∧
        ∀ (x : PlanePoint) (c r : ℝ), |c| ≤ 1 → 0 < r →
          (ν.restrict (Prod.mk x ⁻¹' G'))
            ((fun y : PlanePoint => ((T y).ofLp 0,(T y).ofLp 1)) ⁻¹'
              oswThroughPinTube ((T x).ofLp 0,(T x).ofLp 1) c r) ≤
            C * ENNReal.ofReal (r^(σ+η)) := by
  let P := T.toHomeomorph.toMeasurableEquiv
  let Y := P.trans planeCoords
  let F := P.prodCongr Y
  let μ' := μ.map P
  let ν' := ν.map Y
  have hμ' : FrostmanBallBound μ' q Cq := hpin.map_linearIsometryEquiv T
  have hν' : FrostmanBallBound (ν'.map oswBandPlane) p Cp := by
    dsimp only [ν']
    rw [Measure.map_map oswBandPlane.measurable Y.measurable]
    have hy : oswBandPlane ∘ Y = T := by
      funext y
      exact oswBandPlane.apply_symm_apply (T y)
    rw [hy]
    exact htarget.map_linearIsometryEquiv T
  have hpin' : ∀ᵐ xy ∂(μ'.prod μ'), dist xy.1 xy.2 ≤ D ∧ |xy.2.ofLp 0| ≤ M := by
    have hm : μ'.prod μ' = (μ.prod μ).map (P.prodCongr P) :=
      Measure.map_prod_map μ μ P.measurable P.measurable
    rw [hm, ae_map_iff (P.prodCongr P).measurable.aemeasurable]
    · filter_upwards [hpinBound] with xy hxy
      change dist (T xy.1) (T xy.2) ≤ D ∧ |(T xy.2).ofLp 0| ≤ M
      exact ⟨(T.isometry.dist_eq _ _).trans_le hxy.1,
        (PiLp.norm_apply_le (T xy.2) 0).trans ((T.norm_map _).trans_le hxy.2)⟩
    · exact (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const).inter
        (measurableSet_le (show Measurable fun xy : PlanePoint × PlanePoint => |xy.2.ofLp 0|
          from (by fun_prop : Continuous _).measurable) measurable_const)
  have hW : 0 < W := by linarith
  have hw : 0 < W+4*R := by linarith
  obtain ⟨C,hC,hs⟩ := exists_oswOneChartImprovement μ' ν'
    (R := R) (A := R) (Ks := K * ENNReal.ofReal ((2*(W+4*R))^σ))
    hμ' hν' hp₂ ha haq haσ (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top)
    hε hη hg hW hWgeom hσa₂ hb he hpin'
  refine ⟨C,hC,?_⟩
  intro G hG hgeom hdir
  let H := F.symm ⁻¹' G
  have hH : MeasurableSet H := F.symm.measurable hG
  have hgeom' (x : PlanePoint) (y : ℝ×ℝ) (hxy : (x,y) ∈ H) :
      |x.ofLp 0| ≤ R ∧ |y.1| ≤ R ∧ |y.1| ≤ R ∧
        g ≤ max |y.1-x.ofLp 0| |y.2-x.ofLp 1| := by
    let x₀ := P.symm x
    let y₀ := Y.symm y
    obtain ⟨hx,hy,hxy'⟩ := hgeom x₀ y₀ hxy
    have hx' : T x₀ = x := P.apply_symm_apply _
    have hy' : T y₀ = oswBandPlane y := by
      have h := congrArg oswBandPlane (Y.apply_symm_apply y)
      change oswBandPlane (planeCoords (T y₀)) = _
        at h
      rwa [MeasurableEquiv.apply_symm_apply] at h
    have h1 : |x.ofLp 0| ≤ R := (PiLp.norm_apply_le x 0).trans (by
      rw [← hx', T.norm_map]; exact hx)
    have h2 : |y.1| ≤ R := (PiLp.norm_apply_le (oswBandPlane y) 0).trans (by
      rw [← hy', T.norm_map]; exact hy)
    have hd : 2*g ≤ dist x (oswBandPlane y) := by
      rw [← hx', ← hy', T.isometry.dist_eq]
      exact hxy'
    have hh := hd.trans (plane_dist_le_twice_coord_max x (oswBandPlane y))
    exact ⟨h1,h2,h2,by
      change 2*g ≤ 2*max |y.1-x.ofLp 0| |y.2-x.ofLp 1| at hh
      linarith⟩
  obtain ⟨H',hsub,hH',hloss,hout⟩ := hs H hH hgeom'
    (signedSection_le_of_pinLineTube ν hG T hw hdir)
  let G' := F ⁻¹' H'
  have hG' : MeasurableSet G' := F.measurable hH'
  have hg' : G' ⊆ G := by
    intro z hz
    have hh : F.symm (F z) ∈ G := hsub hz
    simpa only [MeasurableEquiv.symm_apply_apply] using hh
  refine ⟨G',hg',hG',?_ ,?_⟩
  · have hprod : μ'.prod ν' = (μ.prod ν).map F := Measure.map_prod_map μ ν P.measurable Y.measurable
    rw [hprod, Measure.map_apply F.measurable (hH.diff hH')] at hloss
    have hpre : F ⁻¹' (H \ H') = G \ G' := by
      ext z
      change (F.symm (F z) ∈ G ∧ F z ∉ H') ↔ (z ∈ G ∧ F z ∉ H')
      rw [MeasurableEquiv.symm_apply_apply]
    rwa [hpre] at hloss
  · intro x c r hc hr
    let B := oswThroughPinTube ((T x).ofLp 0,(T x).ofLp 1) c r
    have hB := measurableSet_oswThroughPinTube ((T x).ofLp 0,(T x).ofLp 1) c r
    change (ν.restrict (Prod.mk x ⁻¹' G')) (Y ⁻¹' B) ≤ _
    rw [← map_section_apply_equiv P Y ν G' hG' x hB]
    have hpre : F.symm ⁻¹' G' = H' := by
      ext z
      change F (F.symm z) ∈ H' ↔ z ∈ H'
      rw [MeasurableEquiv.apply_symm_apply]
    change ((ν.map Y).restrict (Prod.mk (P x) ⁻¹' (F.symm ⁻¹' G'))) B ≤ _
    rw [hpre]
    exact hout (T x) c r hc hr

end Kolmogorov.PointToSet
