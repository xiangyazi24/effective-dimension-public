/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWCor221
import EffectiveDimension.Distance.FiedlerStullTubeRadial
import EffectiveDimension.Distance.FiedlerStullRadialFibre
import EffectiveDimension.Distance.FrostmanPointDimension
import EffectiveDimension.Distance.PinnedMeasureGridOracle
import EffectiveDimension.Distance.FiedlerStull2408TealChords
import EffectiveDimension.Distance.PinnedTheorem28Limit

/-!
# Fiedler–Stull (2408.00889), Lemma 33

Good pairs from thin tubes. Let `μ, ν` be `s`-Frostman probability measures (`0 < s ≤ 1`) with compact
supports `X, Y` and `μ(ℓ) ν(ℓ) < 1` for every line `ℓ`. For every oracle `A` there is an oracle `B` above `A`
and a set `P ⊆ X` with `dim_H P ≥ s` such that every pin `x ∈ P` has a target `y ∈ Y` satisfying (C1)–(C3)
relative to `B` at any prescribed exponent `σ < s`.

The proof is the paper's: OSW Corollary 2.21 (`osw_thin_tubes_estimate`) at an exponent `τ ∈ (σ, s)`, positive
fibres on a set of positive `μ`-measure, the radial pushforward of a fibre is `τ`-Frostman, and the point-to-set
principle makes almost every direction have dimension above `σ`. Retention (C3) is
`pinnedProbabilityMeasureRetention`; the oracle `B` plays the role of the paper's "`ν` computable from `A`".

The paper concludes only `dim_H P ≥ σ`; it also asserts `dim_H X₂ = s`, but an `s`-Frostman bound only gives
`dim_H X₂ ≥ s`, which is what is proved here.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal Computability

noncomputable section

/-- If the radial pushforward of `ν` from `x` is `τ`-Frostman and `σ < τ`, then `ν`-almost every target
gives a direction of effective dimension above `σ` relative to any oracle `J`. -/
theorem ae_pinnedRadialDirection_dimension_gt {ν : Measure PlanePoint}
    (J : Set ℕ) (x : PlanePoint) {σ : ℝ≥0∞} {τ : ℝ≥0} {C : ℝ}
    (hστ : σ < (τ : ℝ≥0∞))
    (hf : FrostmanBallBound (radialPushforward ν x) τ C) :
    ∀ᵐ y ∂ν, σ < (staticPointDimensions (euclideanPresentation 2) J
      (pinnedRadialDirection x y)).1 := by
  let S : Set PlanePoint :=
    {z | (staticPointDimensions (euclideanPresentation 2) J z).1 ≤ σ}
  have hHD : dimH S ≤ σ :=
    (hausdorffLeSupPointDimension (euclideanPresentation 2) S J).trans
      (iSup_le fun z => iSup_le fun hz => hz)
  let μ := radialPushforward ν x
  have hT : μ S = 0 := hf.measure_zero_of_dimH_lt (hHD.trans_lt hστ)
  let U := toMeasurable μ S
  have hUn : μ U = 0 := by simpa only [U, measure_toMeasurable] using hT
  have hUp : ν (pinnedRadialDirection x ⁻¹' U) = 0 := by
    rw [← radialPushforward_apply (measurableSet_toMeasurable μ S)]
    exact hUn
  have hae : ∀ᵐ y ∂ν, y ∉ pinnedRadialDirection x ⁻¹' U :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hUp)
  filter_upwards [hae] with y hy
  exact lt_of_not_ge fun hle => hy (subset_toMeasurable μ S hle)

/-- Condition (C2) from a lower dimension bound on the direction: the finitely many small precisions are
absorbed into the constant. -/
theorem fiedlerStull2408C2_of_dimension_gt {A : Set ℕ} {σ : ℝ} {x y : PlanePoint} (hσ : 0 ≤ σ)
    (h : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) (pinnedRadialDirection x y)).1) :
    FiedlerStull2408C2 A σ x y := by
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2)
    (oracleJoin A (pointOracle x)) _ h
  refine ⟨σ * N, by positivity, fun r => ?_⟩
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hK : (0 : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2)
      (oracleJoin A (pointOracle x)) (pinnedRadialDirection x y) (dyadicRadius r) : ℝ) :=
    Nat.cast_nonneg _
  have hσN : 0 ≤ σ * N := by positivity
  have hprod : 0 ≤ σ * N * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hσN hlog
  rcases le_or_gt N r with hr | hr
  · have := hN r hr
    linarith
  · have : σ * (r : ℝ) ≤ σ * N :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hr.le) hσ
    linarith

/-- Lemma 33 keeping the pin's own Frostman exponent `sX` (Fiedler–Stull, 2408.00889, proof
of Theorem 40): the pins also satisfy `sX ≤ dim^B x`. -/
theorem fiedlerStull2408_lemma33_pin {X Y : Set PlanePoint} (hX : IsCompact X) (hY : IsCompact Y)
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) {s : ℝ≥0} {Cμ Cν : ℝ} (hs1 : s ≤ 1)
    (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν)
    {sX : ℝ≥0} {CX : ℝ} (hμp : FrostmanBallBound μ sX CX)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)
    (A : Set ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (hσs : σ < s) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∃ P ⊆ X, (s : ℝ≥0∞) ≤ dimH P ∧ ∀ x ∈ P,
        (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
        (sX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
        ∃ y ∈ Y, x ≠ y ∧
          (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B y).1 ∧
          FiedlerStull2408C2 B σ x y ∧ PinnedConditionC4 B x y := by
  obtain ⟨B, hAB, hret⟩ := pinnedProbabilityMeasureRetention ν (by simp) A
  refine ⟨B, hAB, ?_⟩
  -- the tube exponent
  set τr : ℝ := (σ + s) / 2 with hτrdef
  have hτr0 : 0 < τr := by
    have : (0 : ℝ) < s := hμ.exponent_pos
    rw [hτrdef]; linarith
  have hστ : σ < τr := by rw [hτrdef]; linarith
  have hτs : τr < s := by rw [hτrdef]; linarith
  obtain ⟨E, hEm, hEpos, C, hC, htube⟩ := osw_thin_tubes_estimate s μ ν Cμ Cν hs1 inferInstance
    inferInstance ⟨X, hX, hμX⟩ ⟨Y, hY, hνY⟩ hμ hν hline τr hτr0.le hτs
  -- the pins
  let F : Set PlanePoint := {x | 0 < ν (Prod.mk x ⁻¹' E)}
  have hF : 0 < μ F := pin_fibreMass_pos_of_prod_pos μ ν E hEm hEpos
  let P : Set PlanePoint :=
    {x | x ∈ X ∧ x ∈ F ∧ ((s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
      (sX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1)}
  have hgood : ∀ᵐ x ∂μ, x ∈ X ∧
      ((s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
      (sX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1) :=
    (ae_iff.mpr (by simpa only [Set.compl_def] using hμX)).and
      ((frostman_point_dimension_ae_of_ball_bound hμ B).and
        (frostman_point_dimension_ae_of_ball_bound hμp B))
  have hPpos : 0 < μ P := by
    have hnull : μ {x | ¬ (x ∈ X ∧
        ((s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
        (sX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1))} = 0 :=
      ae_iff.mp hgood
    have hsub : F ⊆ P ∪ {x | ¬ (x ∈ X ∧
        ((s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
        (sX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1))} := by
      intro x hx
      by_cases h : x ∈ X ∧ ((s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
        (sX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1)
      · exact Or.inl ⟨h.1, hx, h.2⟩
      · exact Or.inr h
    have := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
    rw [hnull, add_zero] at this
    exact hF.trans_le this
  refine ⟨P, fun x hx => hx.1, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hPpos.ne' (hμ.measure_zero_of_dimH_lt hlt)
  intro x hx
  obtain ⟨-, hxF, hxd, hxdX⟩ := hx
  refine ⟨hxd, hxdX, ?_⟩
  let G : Set PlanePoint := Prod.mk x ⁻¹' E
  have hGm : MeasurableSet G := measurable_prodMk_left hEm
  have hGpos : 0 < ν G := hxF
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hY.isBounded
  have hMpos : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hYae : ∀ᵐ y ∂ν, y ∈ Y := ae_iff.mpr (by simpa only [Set.compl_def] using hνY)
  have hneq : ∀ᵐ y ∂ν, x ≠ y := by
    apply ae_iff.mpr
    simpa [eq_comm] using hν.measure_singleton_eq_zero x
  have hbound : ∀ᵐ y ∂ν.restrict G, x ≠ y ∧ dist y x ≤ max 1 M := by
    apply ae_restrict_of_ae
    filter_upwards [hYae, hneq] with y hy hne
    exact ⟨hne, (Metric.mem_closedBall.mp (hM hy)).trans (le_max_right _ _)⟩
  let τ : ℝ≥0 := Real.toNNReal τr
  have hτ : ((τ : ℝ≥0) : ℝ) = τr := Real.coe_toNNReal _ hτr0.le
  have hτpos : 0 < τ := Real.toNNReal_pos.mpr hτr0
  have htube' : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ q : ℝ, 0 < q →
      (ν.restrict G) (pinLineTube x e q) ≤ ENNReal.ofReal (C * q ^ (τ : ℝ)) := by
    intro e he q hq
    rw [Measure.restrict_apply (measurableSet_pinLineTube x e q), hτ, inter_comm]
    exact htube x e he q hq
  have hf := radialPushforward_frostman_of_pinLineTube (ν.restrict G) x hτpos hC hMpos hbound htube'
  have hστ' : ENNReal.ofReal σ < ((τ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hτ]
    exact (ENNReal.ofReal_lt_ofReal_iff hτr0).mpr hστ
  have hae := (ae_restrict_of_ae (μ := ν) (s := G)
      (hYae.and (hneq.and ((frostman_point_dimension_ae_of_ball_bound hν B).and (hret x))))).and
    (ae_pinnedRadialDirection_dimension_gt (oracleJoin B (pointOracle x)) x hστ' hf)
  obtain ⟨y, -, ⟨hyY, hyx, hyd, hyret⟩, hdir⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hGpos.ne' hae
  exact ⟨y, hyY, hyx, hyd, fiedlerStull2408C2_of_dimension_gt hσ hdir, hyret⟩

/-- **Fiedler–Stull (2408.00889), Lemma 33** (with `dim_H P ≥ s`). -/
theorem fiedlerStull2408_lemma33 {X Y : Set PlanePoint} (hX : IsCompact X) (hY : IsCompact Y)
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) {s : ℝ≥0} {Cμ Cν : ℝ} (hs1 : s ≤ 1)
    (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)
    (A : Set ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (hσs : σ < s) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∃ P ⊆ X, (s : ℝ≥0∞) ≤ dimH P ∧ ∀ x ∈ P,
        (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
        ∃ y ∈ Y, x ≠ y ∧
          (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B y).1 ∧
          FiedlerStull2408C2 B σ x y ∧ PinnedConditionC4 B x y := by
  obtain ⟨B, hAB, P, hPX, hP, hgood⟩ := fiedlerStull2408_lemma33_pin hX hY μ ν hμX hνY hs1
    hμ hν hμ hline A hσ hσs
  exact ⟨B, hAB, P, hPX, hP, fun x hx => ⟨(hgood x hx).1, (hgood x hx).2.2⟩⟩

end

end Kolmogorov.PointToSet
