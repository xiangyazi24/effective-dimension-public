/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWForwardStripTransposition
import EffectiveDimension.Distance.OSWOneChartTransport
import EffectiveDimension.Distance.OSWTwoChartStep
import EffectiveDimension.Distance.OSWBootstrapParameters

/-! # Restricted forward thin tubes via annular spectral improvement -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

private theorem annular_pinLineTube_measurable (x e : PlanePoint) (r : ℝ) :
    MeasurableSet (pinLineTube x e r) := by
  have h : pinLineTube x e r = ⋃ t : ℝ, ball (x+t • e) r := by
    ext y
    simp [pinLineTube, mem_ball]
  rw [h]
  exact (isOpen_iUnion fun _ => isOpen_ball).measurableSet

private theorem annular_stripBound_restrict
    {ν : Measure PlanePoint} {s : ℝ} {G : Set (PlanePoint × PlanePoint)}
    (h : OSWRelationStripBound ν s G) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      (ν.restrict (Prod.mk x ⁻¹' G)) (pinLineTube x e r) ≤ K * ENNReal.ofReal (r^s) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨ENNReal.ofReal K,ENNReal.ofReal_lt_top,?_⟩
  intro x e he r hr
  rw [Measure.restrict_apply (annular_pinLineTube_measurable x e r),
    inter_comm, ← ENNReal.ofReal_mul hK.le]
  exact h x e he r hr

private theorem annular_chartBound_restrict
    {ν : Measure PlanePoint} {G : Set (PlanePoint×PlanePoint)} (i j : Fin 2)
    (W : ℝ → ℝ≥0∞)
    (h : ∀ (x : PlanePoint) (a r : ℝ), |a| ≤ 1 → 0 < r →
      (ν.restrict (Prod.mk x ⁻¹' G))
        ((fun y : PlanePoint => (y.ofLp i,y.ofLp j)) ⁻¹'
          oswThroughPinTube (x.ofLp i,x.ofLp j) a r) ≤ W r) :
    oswChartRelationBound ν G i j W := by
  intro x a r ha hr
  have hm : Measurable (fun y : PlanePoint => (y.ofLp i,y.ofLp j)) :=
    (show Continuous (fun y : PlanePoint => (y.ofLp i,y.ofLp j)) from by fun_prop).measurable
  have hh := h x a r ha hr
  rw [Measure.restrict_apply (hm (measurableSet_oswThroughPinTube _ _ _)),inter_comm] at hh
  exact hh

/-- In the restricted range p>1, q>0, p+q≤2, every exponent β∈(0,q)
has a forward Borel thin-tube subrelation on bounded separated supports.
The chosen strict mass threshold may be any value below the mass of the
initial Borel relation. No one-step improvement is assumed. -/
theorem exists_osw_annular_forward_relation
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q : ℝ≥0} {Cμ Cν R β L g : ℝ}
    (hμ : FrostmanBallBound μ p Cμ) (hν : FrostmanBallBound ν q Cν)
    (hp : 1 < p) (hpq : (p:ℝ)+(q:ℝ) ≤ 2)
    (hR : 0 ≤ R) (hβ : 0 < β) (hβq : β < (q:ℝ))
    (hL : 0 < L) (hg : 0 < g)
    (X Y : Set PlanePoint) (hY : MeasurableSet Y)
    (hsX : μ Xᶜ = 0) (hsY : ν Yᶜ = 0)
    (hXnorm : ∀ x ∈ X, ‖x‖ ≤ R) (hYnorm : ∀ y ∈ Y, ‖y‖ ≤ R)
    (hgap : ∀ x ∈ X, ∀ y ∈ Y, g ≤ dist y x ∧ dist y x ≤ L)
    (E : Set (PlanePoint×PlanePoint)) (hE : MeasurableSet E) (hEXY : E ⊆ X ×ˢ Y)
    {m : ℝ≥0∞} (hm : m < (μ.prod ν) E) :
    ∃ (F : Set (PlanePoint×PlanePoint)) (K : ℝ≥0∞),
      MeasurableSet F ∧ F ⊆ E ∧ m < (μ.prod ν) F ∧ K < ⊤ ∧
      ∀ x ∈ X, ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        (ν.restrict (Prod.mk x ⁻¹' F)) (pinLineTube x e r) ≤ K*(ENNReal.ofReal r)^β := by
  have hp' : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have hq : 0 < (q:ℝ) := hβ.trans hβq
  have hp₂ : (p:ℝ) ≤ 2 := by linarith
  have hXae : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr hsX
  have hYae : ∀ᵐ y ∂ν, y ∈ Y := ae_iff.mpr hsY
  have hμnorm : ∀ᵐ x ∂μ, ‖x‖ ≤ R := hXae.mono hXnorm
  have hνnorm : ∀ᵐ y ∂ν, ‖y‖ ≤ R := hYae.mono hYnorm
  have hPin : ∀ᵐ xy ∂(ν.prod ν), dist xy.1 xy.2 ≤ 2*R ∧ ‖xy.2‖ ≤ R := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν) |>.ae hνnorm
    have h2 := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν) |>.ae hνnorm
    filter_upwards [h1,h2] with xy hx hy
    refine ⟨?_,hy⟩
    have hd := dist_triangle xy.1 0 xy.2
    rw [dist_zero_right,dist_zero_left] at hd
    linarith
  refine exists_osw_forward_relation_of_reverse_step μ ν hμ hν hp hpq hR hμnorm
    hβ hβq hL hg X Y hY hsX hsY hgap E hE hEXY hm ?_
  dsimp only
  intro s t hs ht hη hη₁ S hS hSm hStrip loss hLoss
  let η := t-s
  let a := min (q:ℝ) s - min (q:ℝ) ((p:ℝ)-1)/8
  obtain ⟨ha,haq,haσ,hσa₂,hcritical,hgapE⟩ :=
    osw_reverse_step_exponents hp' hq hpq hs (le_of_lt (by linarith)) hη₁
  have hb : 0 < 3/2-(p:ℝ)/2-(s+a)/2 := by dsimp [a]; linarith
  have he : s+2*η < ((p:ℝ)+(s+a)-1)/2 := by dsimp [a,η]; linarith
  have hgeom (x y : PlanePoint) (hxy : (x,y) ∈ S) :
      ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ 2*(g/2) ≤ dist x y := by
    have hxy' : (y,x) ∈ E := hS hxy
    obtain ⟨hy,hx⟩ := hEXY hxy'
    exact ⟨hYnorm x hx,hXnorm y hy,by linarith [(hgap y hy x hx).1]⟩
  obtain ⟨K,hK,hDir⟩ := annular_stripBound_restrict hStrip
  have hε : 0 < ENNReal.ofReal (loss/2) := by positivity
  have hg₂ : 0 < g/2 := by positivity
  obtain ⟨C₀,hC₀,hHorizontal⟩ :=
    exists_oswOneChartImprovement_plane ν μ (LinearIsometryEquiv.refl ℝ PlanePoint)
      (W := 1+2*R) hν hμ hp₂ ha.le haq haσ hK hε hη hR hg₂ le_rfl hσa₂ hb he hPin
  obtain ⟨C₁,hC₁,hVertical⟩ :=
    exists_oswOneChartImprovement_plane ν μ oswCoordinateSwap
      (W := 1+2*R) hν hμ hp₂ ha.le haq haσ hK hε hη hR hg₂ le_rfl hσa₂ hb he hPin
  obtain ⟨S₀,hS₀,hS₀m,hM₀,hT₀⟩ := hHorizontal S hSm hgeom hDir
  obtain ⟨S₁,hS₁,hS₁m,hM₁,hT₁⟩ := hVertical S hSm hgeom hDir
  have hst : s+(t-s)=t := by ring
  have hrfl (x : PlanePoint) : (LinearIsometryEquiv.refl ℝ PlanePoint) x = x := rfl
  have hB₀ : oswChartRelationBound μ S₀ 0 1 (fun r => C₀*ENNReal.ofReal (r^t)) :=
    annular_chartBound_restrict 0 1 _ (by simpa only [hrfl,hst] using hT₀)
  have hB₁ : oswChartRelationBound μ S₁ 1 0 (fun r => C₁*ENNReal.ofReal (r^t)) :=
    annular_chartBound_restrict 1 0 _ (by simpa only [oswCoordinateSwap_zero,oswCoordinateSwap_one,hst] using hT₁)
  exact exists_oswRelationStripBound_of_chart_steps ν μ S S₀ S₁ hS₀m hS₁m hS₀ hS₁
    hLoss.le hC₀ hC₁ hM₀.le hM₁.le hB₀ hB₁

end Kolmogorov.PointToSet
