/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialFiniteDirections
import EffectiveDimension.Projections.RadialInputMeasures
import EffectiveDimension.Projections.RadialSeedScales
import EffectiveDimension.Projections.RadialTransformedInput

/-!
# Discrete radial projections in a common unit square

Csörnyei–Stull, arXiv:2508.18228v4, §2.1 and Theorem 5.3.
Uniform occupied-cell measures and the rectangle estimate give a
weighted relation on a finite family of actual representatives.
The separated signed chart permits the incidence iteration. The
directions are returned to the original coordinates before selecting
their occupied cells.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section

/-- The common closed unit square for the two inputs to the discrete
radial projection theorem. -/
def radialClosedUnitSquare : Set PlanePoint :=
  {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}

private theorem radialDyadicWeightBound_increase {n : ℕ} {X : Finset PlanePoint}
    {u : PlanePoint → ℝ} {A B b : ℝ} (hA : RadialDyadicWeightBound n X u A b)
    (hAB : A ≤ B) : RadialDyadicWeightBound n X u B b :=
  ⟨hA.1, hA.2.1, fun m hm Q => (hA.2.2 m hm Q).trans
    (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (FrostmanDyadic.side_pos m).le _))⟩

/-- **Csörnyei–Stull, Theorem 5.3.** For inputs in one common unit
square, the measured thin rectangle condition gives an actual pin and
one finite nonempty set of its radial directions satisfying the
dyadic ball estimate at every exponent
`τ ≤ max 0 (min {t, (s+t)/2, 1} - ε)`. The measures can distribute the
common mass within each occupied cell arbitrarily. -/
theorem csornyeiStull_discrete_radial {s t c σ ε : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (P T : Set PlanePoint), P ⊆ radialClosedUnitSquare → T ⊆ radialClosedUnitSquare →
      RadialCellNonconcentration n s (FrostmanDyadic.side n ^ (-η)) P →
      RadialCellNonconcentration n t (FrostmanDyadic.side n ^ (-η)) T →
      ∀ (μ ν : Measure PlanePoint), IsUniformOnRadialCells n P μ → IsUniformOnRadialCells n T ν →
      ∀ E : Set (PlanePoint × PlanePoint), MeasurableSet E → ENNReal.ofReal c ≤ (μ.prod ν) E →
      (∀ (x a e : PlanePoint) (l r : ℝ), ‖e‖ = 1 → FrostmanDyadic.side n ≤ r → r ≤ l →
        x ∈ radialRectangle a e l r →
        ν {y | (x, y) ∈ E ∧ y ∈ radialRectangle a e l r} ≤
          ENNReal.ofReal (FrostmanDyadic.side n ^ (-η) * r ^ σ)) →
      ∃ x ∈ P, ∃ S : Finset PlanePoint,
        (S : Set PlanePoint) ⊆ pinnedRadialDirection x '' (T \ {x}) ∧
        ∀ τ ≤ max 0 (renWangExponent s t - ε),
          RadialCellNonconcentration n τ (FrostmanDyadic.side n ^ (-ε)) (S : Set PlanePoint) := by
  classical
  let b := min (min s t) (min 1 σ)
  let a := b / 4
  have hb : 0 < b := lt_min (lt_min hs ht) (lt_min zero_lt_one hσ)
  have ha : 0 < a := div_pos hb (by norm_num)
  have hbs : b ≤ s := (min_le_left (min s t) (min 1 σ)).trans (min_le_left s t)
  have hbt : b ≤ t := (min_le_left (min s t) (min 1 σ)).trans (min_le_right s t)
  have hb1 : b ≤ 1 := (min_le_right (min s t) (min 1 σ)).trans (min_le_left 1 σ)
  have hbσ : b ≤ σ := (min_le_right (min s t) (min 1 σ)).trans (min_le_right 1 σ)
  have has : 2 * a ≤ s := by dsimp only [a]; linarith only [hb, hbs]
  have hat : 2 * a ≤ t := by dsimp only [a]; linarith only [hb, hbt]
  have ha1 : 2 * a ≤ 1 := by dsimp only [a]; linarith only [hb, hb1]
  have haσ : a ≤ σ := by dsimp only [a]; linarith only [hb, hbσ]
  obtain ⟨γ, hγ, hγsmall, _, κ, _, hκγ, hfinite⟩ :=
    exists_radial_finite_directions ha has hat ha1 hε
  obtain ⟨η, hη, hηγ, hinput⟩ := exists_radial_input_loss hγ hγsmall hκγ ht hc
  let B := (1 : ℝ) / (1 / 2 : ℝ) ^ t
  let K := ((2 : ℝ) ^ σ * (7 : ℝ) ^ σ) / (1 / 2 : ℝ) ^ σ * (8 : ℝ) ^ σ
  let C₁ := ((1 : ℝ) / (1 / 2 : ℝ) ^ s) * (3 : ℝ) ^ s
  let C₂ := ((1 : ℝ) / (1 / 2 : ℝ) ^ t) * (3 : ℝ) ^ t
  let C := max C₁ C₂
  refine ⟨η, hη, ?_⟩
  filter_upwards [hfinite (C := C) hηγ, hinput B 4 K (by norm_num)] with n hfinite_n hmargins
  intro P T hP hT hPnc hTnc μ ν hμ hν E hE hmass hrect
  have _hμprob : IsProbabilityMeasure μ := hμ.1
  have _hνprob : IsProbabilityMeasure ν := hν.1
  let δ := FrostmanDyadic.side n
  let d := δ ^ γ
  have hδ : 0 < δ := FrostmanDyadic.side_pos n
  have hδ1 : δ ≤ 1 := FrostmanDyadic.side_antitone (Nat.zero_le n)
  have hd : 0 < d := Real.rpow_pos_of_pos hδ _
  have hd1 : d ≤ 1 := Real.rpow_le_one hδ.le hδ1 hγ.le
  let A := δ ^ (-η)
  have hA : 1 ≤ A :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (neg_nonpos.mpr hη.le)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  let M := RadialMeasuredCells.ofUniform hPnc.2.1 hPnc.1 hμ
  let N := RadialMeasuredCells.ofUniform hTnc.2.1 hTnc.1 hν
  let Xs := M.representatives
  let Ys := N.representatives
  let u : PlanePoint → ℝ := fun _ => M.weight
  let v : PlanePoint → ℝ := fun _ => N.weight
  let f := M.representativeFraction N E
  have hXs : ∀ x ∈ Xs, 0 ≤ u x ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 :=
    fun x hx => ⟨M.weight_pos.le, hP (M.representatives_subset hx)⟩
  have hYs : ∀ y ∈ Ys, 0 ≤ v y ∧ 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 :=
    fun y hy => ⟨N.weight_pos.le, hT (N.representatives_subset hy)⟩
  have hu : (∑ x ∈ Xs, u x) ≤ 1 := M.representatives_total_weight.le
  have hv : (∑ y ∈ Ys, v y) ≤ 1 := N.representatives_total_weight.le
  have hf : ∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y ∧ f x y ≤ 1 :=
    fun _ hx _ hy => M.representativeFraction_bounds N E hx hy
  have hmassR : c ≤ radialRelationMass Xs Ys u v f := by
    have hm := ENNReal.toReal_mono (measure_ne_top (μ.prod ν) E) hmass
    rw [ENNReal.toReal_ofReal hc.le] at hm
    exact hm.trans_eq (M.representativeFraction_mass N hE).symm
  have hBX : RadialWeightedBallBound n Xs u A s :=
    RadialWeightedBallBound.of_unit_radii hA hs.le (fun x hx => (hXs x hx).1) hu (M.ball_bound hPnc)
  have hBY : RadialWeightedBallBound n Ys v A t :=
    RadialWeightedBallBound.of_unit_radii hA ht.le (fun y hy => (hYs y hy).1) hv (N.ball_bound hTnc)
  have hstripMeasured (x e : PlanePoint) (he : ‖e‖ = 1) (r : ℝ) (hr : δ ≤ r) :
      ν {y | (x, y) ∈ E ∧ |planeCross (y - x) e| ≤ r} ≤
        ENNReal.ofReal ((A * (2 : ℝ) ^ σ) * r ^ σ) := by
    have h := radial_strip_le_of_rectangles hδ hrect x e he r hr
    rw [Real.mul_rpow (by norm_num) (hδ.le.trans hr), ← mul_assoc] at h
    exact h
  have hstrip : RadialWeightedStripBound n Xs Ys v f ((A * (2 : ℝ) ^ σ) * (7 : ℝ) ^ σ) σ := by
    intro x hx e r he hr
    exact M.representativeFraction_strip_le N hE
      (mul_nonneg hA0 (Real.rpow_nonneg (by norm_num) _)) hstripMeasured x hx e he r hr
  have hnear : A / (1 / 2 : ℝ) ^ t * (4 * d) ^ t ≤ c / 2 := by
    calc
      _ = B * A * (4 * d) ^ t := by dsimp only [B]; ring
      _ ≤ _ := hmargins.2.1
  obtain ⟨sw, mi, neg, X, Y, u', v', g, hXpre, hYpre, hX, hY, hchart, hsep, horient,
    hkeep, hstrip'⟩ :=
    exists_radial_transformed_weighted_input hc hd hd1 hmargins.1.1
      hnear Xs Ys u v f hXs hYs hu hv hf hmassR hBX hBY hstrip
  have hCX : A / (1 / 2 : ℝ) ^ s * (3 : ℝ) ^ s ≤ C * A := by
    calc
      _ = C₁ * A := by dsimp only [C₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hA0
  have hCY : A / (1 / 2 : ℝ) ^ t * (3 : ℝ) ^ t ≤ C * A := by
    calc
      _ = C₂ * A := by dsimp only [C₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hA0
  have hseedConst : ((A * (2 : ℝ) ^ σ) * (7 : ℝ) ^ σ) / (1 / 2 : ℝ) ^ σ * (8 : ℝ) ^ σ ≤
      δ ^ (-κ) := by
    calc
      _ = K * A := by dsimp only [K]; ring
      _ ≤ _ := hmargins.2.2.2
  have hseed : RadialForwardFibreBound n X Y v' g κ a :=
    hstrip'.forwardFibreBound (fun x hx => (hX.1 x hx).2) hY.1 hchart haσ
      (by positivity) hseedConst
  let F := (radialUnitDirectionLinearIsometryEquiv sw mi).symm
  obtain ⟨x, hx, S, hS, hNC⟩ := hfinite_n X Y u' v' g neg F
    (radialDyadicWeightBound_increase hX hCX) (radialDyadicWeightBound_increase hY hCY)
    hchart horient hsep hseed (hmargins.2.2.1.trans hkeep)
  let e := radialInteriorEquiv.trans (radialUnitChartEquiv sw mi)
  refine ⟨e.symm x, M.representatives_subset (hXpre x hx), S, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (hS hz)
    obtain ⟨hyx, hyY⟩ := Finset.mem_erase.mp hy
    have hyT : e.symm y ∈ T := N.representatives_subset (hYpre y hyY)
    have hne : e.symm y ≠ e.symm x := fun he => hyx (e.symm.injective he)
    have hdir : F (pinnedRadialDirection x y) =
        pinnedRadialDirection (e.symm x) (e.symm y) :=
      radial_transformed_direction_symm sw mi x y
    exact ⟨e.symm y, ⟨hyT, fun hmem => hne (Set.mem_singleton_iff.mp hmem)⟩,
      hdir.symm.trans heq⟩
  · intro τ hτ
    exact (radialCellNonconcentration_finset n τ _ S).mpr (hNC τ hτ)

end

end Kolmogorov.PointToSet
