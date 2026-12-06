/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullYellowBlocks
import EffectiveDimension.Projections.FractionalDirectionLocal
import EffectiveDimension.Projections.ProjectionScaleConsequences
import EffectiveDimension.Distance.PinnedTheorem28Limit

/-! # Direction-uniform near-linear projection from fractional local bounds -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal RealInnerProductSpace

/-- Bounds on the lower and upper effective dimensions give a two-sided
eventual strip on the ordinary dyadic information profile. -/
theorem fiedlerStull_eventually_nearLinearStrip
    (A : Set ℕ) (x : PlanePoint) {d γ : ℝ}
    (hLower : ENNReal.ofReal (d-γ) <
      (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hUpper : (staticPointDimensions (euclideanPresentation 2) A x).2 <
      ENNReal.ofReal (d+γ)) :
    ∃ a : ℕ, ∀ u ≥ a,
      (d-γ)*(u:ℝ) ≤ pinnedDistancePrecisionProfile A x u ∧
      pinnedDistancePrecisionProfile A x u ≤ (d+γ)*(u:ℝ) := by
  obtain ⟨L,hL⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A x hLower
  obtain ⟨U,hU⟩ := eventually_atTop.mp
    (precisionDyadic_eventually_le_of_upperDimension_lt (euclideanPresentation 2) A x hUpper)
  exact ⟨max L U,fun u hu => ⟨hL u ((le_max_left _ _).trans hu),
    hU u ((le_max_right _ _).trans hu)⟩⟩

/-- The quantitative local interface for the near-linear proof of
Fiedler–Stull Proposition 38. The threshold precedes the direction and
both endpoints. The growth hypothesis is a profile difference, and
the bound includes exactly one linear error for the local block. -/
def FiedlerStullFractionalYellowBound
    (A : Set ℕ) (x : PlanePoint) (Ddir σ θ loss : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ (p q t : ℕ) (v : PlanePoint), N ≤ p →
    0 < p → p < q → q-p ≤ t → ‖v‖ = 1 →
    FractionalDirectionProfile A x Ddir σ t v →
    0 < pinnedDistancePrecisionProfile A x p + σ * ((q:ℝ)-(p:ℝ)) - 3*θ*(q:ℝ) →
    (∀ (u : ℕ), p ≤ u → u ≤ q → σ*((u:ℝ)-(p:ℝ)) - θ*(q:ℝ) ≤
      pinnedDistancePrecisionProfile A x u - pinnedDistancePrecisionProfile A x p) →
    stullProjectionCanonicalLocalInformation A x v q p ≤
      pinnedDistancePrecisionProfile A x q - pinnedDistancePrecisionProfile A x p -
        σ*((q:ℝ)-(p:ℝ)) + loss*(q:ℝ) + D*Real.logb 2 ((q:ℝ)+2) + D

/-- The equal-block proof of the uniform near-linear projection estimate.
A coarse prefix independent of the terminal scale avoids any need to
find a red interval. The explicit budgets show how the strip width and
the local linear loss must be chosen. -/
theorem fiedlerStull_projection_of_strip_and_fractionalYellow
    (A : Set ℕ) (x : PlanePoint) (C : ℕ) (hC : 0 < C)
    {Ddir d σ θ γ loss ε : ℝ}
    (hσ : σ ≤ d) (hγ : 0 ≤ γ) (hl : 0 ≤ loss)
    (hstripBudget : 2*γ*(4*(C:ℝ)) ≤ θ)
    (hcap : 0 < σ-γ-3*θ) (hlossBudget : (2*(C:ℝ))*loss < ε)
    (hstrip : ∃ a : ℕ, ∀ u ≥ a,
      (d-γ)*(u:ℝ) ≤ pinnedDistancePrecisionProfile A x u ∧
      pinnedDistancePrecisionProfile A x u ≤ (d+γ)*(u:ℝ))
    (hlocal : FiedlerStullFractionalYellowBound A x Ddir σ θ loss) :
    ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r → r ≤ C*t → ‖v‖ = 1 →
      FractionalDirectionProfile A x Ddir σ t v →
      stullProjectionConditionalInformation A x v r ≤
        pinnedDistancePrecisionProfile A x r - σ*(r:ℝ) + ε*(r:ℝ) := by
  obtain ⟨a₀,ha₀⟩ := hstrip
  obtain ⟨D,hD,N,hN⟩ := hlocal
  let a := max a₀ (N+1)
  let m := 2*C
  obtain ⟨F,_,hSum⟩ := fiedlerStull_projection_sumBlocks A m D hD
  have hbudget : 0 < ε - (m:ℝ)*loss := by
    dsimp only [m]
    push_cast
    linarith only [hlossBudget]
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (projectionScale_log_error_eventually F (F+σ*(a:ℝ)) hbudget)
  refine ⟨max L (2*(a+2*C)),?_⟩
  intro r t v hr ht hv hprof
  obtain ⟨hp₀,hp₁,hp⟩ := fiedlerStullBlockEndpoint_spec a r C t hC
    ((le_max_right _ _).trans hr) ht
  let p := fiedlerStullBlockEndpoint a r m
  have har : a ≤ r := by
    have hh : 2*(a+2*C) ≤ r := (le_max_right _ _).trans hr
    omega
  have haN : N ≤ a := (Nat.le_succ N).trans (le_max_right _ _)
  have ha₁ : 0 < a := (Nat.zero_lt_succ N).trans_le (le_max_right _ _)
  have haStrip : a₀ ≤ a := le_max_left _ _
  have heach (j : ℕ) (hj : j < m) :
      stullProjectionCanonicalLocalInformation A x v (p (j+1)) (p j) ≤
        pinnedDistancePrecisionProfile A x (p (j+1)) -
          pinnedDistancePrecisionProfile A x (p j) -
          σ*((p (j+1):ℝ)-(p j:ℝ)) + loss*(r:ℝ) +
          D*Real.logb 2 ((r:ℝ)+2) + D := by
    obtain ⟨haj,hjq,hqr,hwidth,hrq⟩ := hp j hj
    change a ≤ p j at haj
    change p j < p (j+1) at hjq
    change p (j+1) ≤ r at hqr
    change p (j+1)-p j ≤ t at hwidth
    change r ≤ (2*m)*p (j+1) at hrq
    have hpstrip := ha₀ (p j) (haStrip.trans haj)
    have hjq' : (p j : ℝ) ≤ p (j+1) := by exact_mod_cast hjq.le
    have hqr' : (p (j+1) : ℝ) ≤ r := by exact_mod_cast hqr
    have hratio : (r:ℝ) ≤ (4*(C:ℝ))*(p (j+1):ℝ) := by
      have hh : (r:ℝ) ≤ ((2*m : ℕ):ℝ) * (p (j+1):ℝ) := by exact_mod_cast hrq
      dsimp only [m] at hh
      push_cast at hh
      nlinarith only [hh]
    have hsq : 2*γ*(r:ℝ) ≤ θ*(p (j+1):ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*γ by positivity)
      have hk := mul_le_mul_of_nonneg_right hstripBudget (Nat.cast_nonneg (α := ℝ) (p (j+1)))
      linarith only [hh,hk]
    have hcap' : 0 < pinnedDistancePrecisionProfile A x (p j) +
        σ*((p (j+1):ℝ)-(p j:ℝ)) - 3*θ*(p (j+1):ℝ) := by
      have hh := mul_pos hcap (show 0 < (p (j+1):ℝ) by
        exact_mod_cast ha₁.trans_le (haj.trans hjq.le))
      have hk := mul_nonneg hγ (sub_nonneg.mpr hjq')
      have hm := mul_nonneg (sub_nonneg.mpr hσ) (Nat.cast_nonneg (α := ℝ) (p j))
      nlinarith only [hpstrip.1,hh,hk,hm]
    have hgrow (u : ℕ) (hju : p j ≤ u) (huq : u ≤ p (j+1)) :
        σ*((u:ℝ)-(p j:ℝ)) - θ*(p (j+1):ℝ) ≤
          pinnedDistancePrecisionProfile A x u - pinnedDistancePrecisionProfile A x (p j) := by
      have hu := ha₀ u (haStrip.trans (haj.trans hju))
      have hh := fiedlerStull_yellowProfile_of_strip A x hσ hγ hju (huq.trans hqr) hpstrip.2 hu.1
      linarith only [hh,hsq]
    have hh := hN (p j) (p (j+1)) t v (haN.trans haj)
      (ha₁.trans_le haj) hjq hwidth hv hprof hcap' hgrow
    have hlin := mul_le_mul_of_nonneg_left hqr' hl
    have hlog := mul_le_mul_of_nonneg_left (stullLocal_log_mono (p (j+1)) r hqr) hD
    linarith only [hh,hlin,hlog]
  have hS := hSum x v m a r p σ (loss*(r:ℝ)) le_rfl har hp₀ hp₁
    (fun j hj => (hp j hj).2.2.1) heach
  have hErr := hL r ((le_max_left _ _).trans hr)
  linarith only [hS,hErr]

/-- Uniform near-linearity tolerance in Proposition 38. The tolerance
depends on the target direction slope, permitted loss, number of scale
blocks, and the coefficient in the local yellow bound; it is chosen
before the base oracle, source point, or direction. -/
theorem fiedlerStull_projection_uniformTolerance_of_fractionalYellow
    (C : ℕ) (hC : 0 < C) {σ ε κ : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x : PlanePoint) (Ddir d : ℝ), σ ≤ d →
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d+γ) →
      (∀ θ : ℚ, 0 < θ → FiedlerStullFractionalYellowBound A x Ddir σ (θ:ℝ) (κ*(θ:ℝ))) →
      ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r → r ≤ C*t → ‖v‖ = 1 →
        FractionalDirectionProfile A x Ddir σ t v →
        stullProjectionConditionalInformation A x v r ≤
          pinnedDistancePrecisionProfile A x r - σ*(r:ℝ) + ε*(r:ℝ) := by
  have hCr : 0 < (C:ℝ) := by exact_mod_cast hC
  have hden : 0 < 4*(C:ℝ)*(κ+1) := by positivity
  obtain ⟨θ,hθ,hθtop⟩ := exists_rat_btwn
    (show 0 < min (σ/16) (ε/(4*(C:ℝ)*(κ+1))) from
      lt_min (by positivity) (div_pos hε hden))
  have hθsmall := hθtop.trans_le (min_le_left _ _)
  let γ : ℝ := (θ:ℝ)/(8*(C:ℝ))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hCr₁ : 1 ≤ (C:ℝ) := by exact_mod_cast hC
  have hγθ : γ ≤ (θ:ℝ) := by
    apply (div_le_iff₀ (show 0 < 8*(C:ℝ) by positivity)).2
    have h := mul_nonneg hθ.le (show 0 ≤ 8*(C:ℝ)-1 by linarith)
    linarith only [h]
  have hcap : 0 < σ-γ-3*(θ:ℝ) := by linarith only [hγθ,hθsmall,hσ]
  have hstripBudget : 2*γ*(4*(C:ℝ)) ≤ (θ:ℝ) := by
    dsimp [γ]
    apply le_of_eq
    field_simp [hCr.ne']; ring
  have hloss : (2*(C:ℝ))*(κ*(θ:ℝ)) < ε := by
    have h := (lt_div_iff₀ hden).1 (hθtop.trans_le (min_le_right _ _))
    have hcoef : 0 ≤ (θ:ℝ)*((C:ℝ)*(2*κ+4)) := by positivity
    nlinarith only [h,hcoef]
  refine ⟨γ,hγ,?_⟩
  intro A x Ddir d hd hLow hUp hLocal
  have hd₀ : 0 ≤ d-γ := by linarith only [hγθ,hθsmall,hσ,hd]
  have hlower : ENNReal.ofReal (d-γ) <
      (staticPointDimensions (euclideanPresentation 2) A x).1 := by
    rw [hLow]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd₀).2 (sub_lt_self _ hγ)
  have hstrip := fiedlerStull_eventually_nearLinearStrip A x hlower hUp
  exact fiedlerStull_projection_of_strip_and_fractionalYellow A x C hC hd hγ.le
    (mul_nonneg hκ hθ.le) hstripBudget hcap hloss hstrip
    (hLocal θ (by exact_mod_cast hθ))

/-- A bound for finite three-precision fibre complexity gives the
canonical-grid local bound used by the block assembly, after adding
a uniform logarithmic conversion cost. -/
theorem fiedlerStullFractionalYellowBound_of_fibre
    (A : Set ℕ) (x : PlanePoint) (Ddir σ θ loss : ℝ)
    (hFibre : ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ (p q t : ℕ) (v : PlanePoint), N ≤ q →
      1 ≤ p → p ≤ q → q-p ≤ t → ‖v‖ = 1 →
      FractionalDirectionProfile A x Ddir σ t v →
      0 ≤ pinnedDistancePrecisionProfile A x p + σ*((q:ℝ)-(p:ℝ)) - 3*θ*(q:ℝ) →
      (∀ (u : ℕ), p ≤ u → u ≤ q →
        pinnedDistancePrecisionProfile A x p + σ*((u:ℝ)-(p:ℝ)) - θ*(q:ℝ) ≤
          pinnedDistancePrecisionProfile A x u) →
      (fibreConditionalComplexityNat A x v q p : ℝ) ≤
        pinnedDistancePrecisionProfile A x q - pinnedDistancePrecisionProfile A x p -
          σ*((q:ℝ)-(p:ℝ)) + loss*(q:ℝ) + D*Real.logb 2 ((q:ℝ)+2) + D) :
    FiedlerStullFractionalYellowBound A x Ddir σ θ loss := by
  obtain ⟨D,hD,N,hN⟩ := hFibre
  obtain ⟨C,hC,hGrid⟩ := stullProjection_canonicalLocalInformation_le_fibre A
  refine ⟨D+C,add_nonneg hD hC,N,?_⟩
  intro p q t v hpN hp₁ hpq hqt hv hprof hcap hgrow
  have hgrow' (u : ℕ) (hpu : p ≤ u) (huq : u ≤ q) :
      pinnedDistancePrecisionProfile A x p + σ*((u:ℝ)-(p:ℝ)) - θ*(q:ℝ) ≤
        pinnedDistancePrecisionProfile A x u := by
    linarith only [hgrow u hpu huq]
  have h := hN p q t v (hpN.trans hpq.le) hp₁ hpq.le hqt hv hprof hcap.le hgrow'
  linarith only [h, hGrid x v q p hpq.le]

end Kolmogorov.PointToSet
