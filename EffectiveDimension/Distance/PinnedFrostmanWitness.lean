/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedFrostmanSplit
import EffectiveDimension.Distance.OrponenRadialTheorem
import EffectiveDimension.Distance.PinnedPointToSet
import EffectiveDimension.Distance.PinnedLemma31Circle
import EffectiveDimension.Distance.PinnedLemma36CircleNull
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet

namespace Kolmogorov.PointToSet

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Lemma 30 before the C5 upgrade: the effectively compact oracle
is selected before the pin, and may encode measure information. -/
def PinnedCompactWitness (d : ℝ) (K : Set PlanePoint) : Prop :=
  ∃ (A : Set ℕ) (B : Set PlanePoint),
    EffectivelyCompactIn 2 A K ∧ dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B → ∃ y ∈ K, PinnedConditionsC1C4 d A x y

/-- Lower finite precision complexity for arc-length-almost-every
direction, relative to any fixed oracle. Stull, Lemma 36(i). -/
def PinnedArcDirectionConull : Prop :=
  ∀ J : Set ℕ, ∀ᵐ e ∂planarArcLength,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) J e (dyadicRadius r) : ℝ)

/-- The constant-deficit circle Kraft bound implies the logarithmic
arc-length lower estimate of Stull, Lemma 36(i). -/
theorem pinnedArcDirectionConull : PinnedArcDirectionConull := by
  intro J
  have h : ∀ᵐ e ∂planarArcLength, ∃ k : ℕ, ∀ r : ℕ,
      r ≤ precisionComplexityNat (euclideanPresentation 2) J e (dyadicRadius r) + k :=
    pinnedCircle_lowerPrecision_ae J
  filter_upwards [h] with e he
  obtain ⟨k, hk⟩ := he
  refine ⟨k, by positivity, fun r => ?_⟩
  have hkr : (r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) J e (dyadicRadius r) : ℝ) +
      (k : ℝ) := by exact_mod_cast hk r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  linarith only [hkr, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hlog]

/-- The relative-independence part of Stull, Lemma 36(ii), for a
finite Frostman witness: a single oracle codes the compact set and
both measures before the arbitrary pin is introduced. -/
def PinnedFrostmanRetention : Prop :=
  ∀ (K : Set PlanePoint) (t : ℝ≥0), IsCompact K →
    ∀ m₀ m₁ : FrostmanMeasureWitness K t,
      ∃ A : Set ℕ, EffectivelyCompactIn 2 A K ∧
        ∀ x : PlanePoint,
          (∀ᵐ y ∂m₀.measure, PinnedConditionC4 A x y) ∧
          (∀ᵐ y ∂m₁.measure, PinnedConditionC4 A x y)

/-- The bad pins for C1 have dimension at most one, for any fixed
oracle, whether or not that oracle is dimension-achieving. -/
theorem pinnedBadPin_dimH_le_one (A : Set ℕ) :
    dimH {x : PlanePoint | ¬ PinnedConditionC1 A x} ≤ (1 : ℝ≥0∞) := by
  refine (hausdorffLeSupPointDimension (euclideanPresentation 2) _ A).trans ?_
  exact iSup_le fun x => iSup_le fun hx =>
    le_of_not_gt (show ¬ (1 : ℝ≥0∞) < (staticPointDimensions (euclideanPresentation 2) A x).1 from hx)

/-- A Frostman measure is concentrated on C3 points up to and
including its exponent. A countable union of rational strict
sublevels supplies the endpoint case. -/
theorem pinnedConditionC3_ae_of_frostman
    {μ : Measure PlanePoint} {C d : ℝ} {t : ℝ≥0}
    (hμ : FrostmanBallBound μ t C) (hd : ENNReal.ofReal d ≤ (t : ℝ≥0∞))
    (A : Set ℕ) :
    ∀ᵐ y ∂μ, PinnedConditionC3 d A y := by
  let D (y : PlanePoint) := (staticPointDimensions (euclideanPresentation 2) A y).1
  let S (q : ℚ) := {y : PlanePoint | D y ≤ ENNReal.ofReal (q : ℝ) ∧
    ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)}
  have hS (q : ℚ) : μ (S q) = 0 := by
    by_cases hq : ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)
    · apply hμ.measure_zero_of_dimH_lt
      calc
        dimH (S q) ≤ ⨆ y ∈ S q, D y :=
          hausdorffLeSupPointDimension (euclideanPresentation 2) (S q) A
        _ ≤ ENNReal.ofReal (q : ℝ) := iSup_le fun y => iSup_le fun hy => hy.1
        _ < _ := hq
    · have he : S q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => hq hy.2
      rw [he, measure_empty]
  show μ {y : PlanePoint | ¬ PinnedConditionC3 d A y} = 0
  apply measure_mono_null _ (measure_iUnion_null_iff.mpr hS)
  intro y hy
  have hy' : D y < ENNReal.ofReal d := lt_of_not_ge hy
  have hd' : 0 < d := ENNReal.ofReal_pos.mp ((bot_le : 0 ≤ D y).trans_lt hy')
  have hyfin : D y ≠ ⊤ := ne_top_of_lt hy'
  have hyr : (D y).toReal < d := by
    simpa only [ENNReal.toReal_ofReal hd'.le] using
      (ENNReal.toReal_lt_toReal hyfin ENNReal.ofReal_ne_top).mpr hy'
  obtain ⟨q, hl, hu⟩ := exists_rat_btwn hyr
  refine Set.mem_iUnion.mpr ⟨q, ?_⟩
  change D y ≤ ENNReal.ofReal (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < (t : ℝ≥0∞)
  constructor
  · rw [← ENNReal.ofReal_toReal hyfin]
    exact ENNReal.ofReal_le_ofReal hl.le
  · exact ((ENNReal.ofReal_lt_ofReal_iff hd').mpr hu).trans_le hd

private theorem ae_radial_of_ac
    {μ : Measure PlanePoint} {x : PlanePoint}
    (h : radialPushforward μ x ≪ planarArcLength)
    {p : PlanePoint → Prop} (hp : ∀ᵐ e ∂planarArcLength, p e) :
    ∀ᵐ y ∂μ, p (pinnedRadialDirection x y) := by
  let S := {e : PlanePoint | ¬ p e}
  have hzero : planarArcLength S = 0 := hp
  have hnull : μ (pinnedRadialDirection x ⁻¹' toMeasurable planarArcLength S) = 0 :=
    radial_preimage_measure_zero h (measurableSet_toMeasurable _ _)
      ((measure_toMeasurable S).trans hzero)
  show μ (pinnedRadialDirection x ⁻¹' S) = 0
  exact le_antisymm ((measure_mono (preimage_mono (subset_toMeasurable _ _))).trans_eq hnull) bot_le

private theorem pinnedConditionC2_of_lower_bound {A : Set ℕ} {x y : PlanePoint}
    (hne : x ≠ y) (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) (pinnedRadialDirection x y) (dyadicRadius r) : ℝ)) :
    PinnedConditionC2 A x y := by
  obtain ⟨Cl, hCl, hl⟩ := h
  obtain ⟨Cu, hCu, hu⟩ := pinnedUnitCirclePrecisionBound
    (oracleJoin A (pointOracle x)) (pinnedRadialDirection x y)
    (pinnedRadialDirection_unit x y hne)
  refine ⟨Cl + Cu, add_nonneg hCl hCu, fun r => abs_le.mpr ?_⟩
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  constructor <;> nlinarith only [hl r, hu r, hCl, hCu,
    mul_nonneg hCl hlog, mul_nonneg hCu hlog]

/-- Almost every point of a Frostman measure off the support of the pin satisfies
C1–C4 with that pin, once the radial projection is absolutely continuous and C4
holds almost everywhere. -/
theorem pinnedConditionsC1C4_ae_oneMeasure
    {K : Set PlanePoint} {t : ℝ≥0} {d : ℝ} {A : Set ℕ}
    (m : FrostmanMeasureWitness K t) (hd : ENNReal.ofReal d ≤ (t : ℝ≥0∞))
    (hdir : PinnedArcDirectionConull) (x : PlanePoint)
    (hx : x ∉ m.measure.support) (hC1 : PinnedConditionC1 A x)
    (hproj : radialPushforward m.measure x ≪ planarArcLength)
    (hret : ∀ᵐ y ∂m.measure, PinnedConditionC4 A x y) :
    ∀ᵐ y ∂m.measure, y ∈ K ∧ PinnedConditionsC1C4 d A x y := by
  have hs : ∀ᵐ y ∂m.measure, y ∈ m.measure.support := Measure.support_mem_ae
  have hk : ∀ᵐ y ∂m.measure, y ∈ K := mem_ae_iff.mpr m.supported
  have h3 := pinnedConditionC3_ae_of_frostman m.growth hd A
  have h2 := ae_radial_of_ac hproj (hdir (oracleJoin A (pointOracle x)))
  filter_upwards [hs, hk, h3, h2, hret] with y hys hy h3 h2 h4
  have hxy : x ≠ y := fun h => hx (h.symm ▸ hys)
  exact ⟨hy, hxy, hC1, pinnedConditionC2_of_lower_bound hxy h2, h3, h4⟩

theorem pinnedCompactWitness_oneMeasure
    {K : Set PlanePoint} {t : ℝ≥0} {d : ℝ} {A : Set ℕ}
    (m : FrostmanMeasureWitness K t) (hd : ENNReal.ofReal d ≤ (t : ℝ≥0∞))
    (hdir : PinnedArcDirectionConull) (x : PlanePoint)
    (hx : x ∉ m.measure.support) (hC1 : PinnedConditionC1 A x)
    (hproj : radialPushforward m.measure x ≪ planarArcLength)
    (hret : ∀ᵐ y ∂m.measure, PinnedConditionC4 A x y) :
    ∃ y ∈ K, PinnedConditionsC1C4 d A x y := by
  have hw := pinnedConditionsC1C4_ae_oneMeasure m hd hdir x hx hC1 hproj hret
  let _ : NeBot (ae m.measure) := ae_neBot.mpr m.nonzero
  exact hw.exists

/-- Orponen's radial theorem and two disjoint Frostman supports give
the corrected existential-oracle witness. The only finite-information
inputs are the two parts of Stull's Lemma 36 written above. -/
theorem pinnedCompactWitness_of_frostman
    {K : Set PlanePoint} {t : ℝ≥0} {d : ℝ}
    (hK : IsCompact K) (hμ : FrostmanMeasureExists K t)
    (ht₁ : 1 < (t : ℝ)) (ht₂ : (t : ℝ) ≤ 2)
    (hd : ENNReal.ofReal d ≤ (t : ℝ≥0∞))
    (hdir : PinnedArcDirectionConull) (hret : PinnedFrostmanRetention) :
    PinnedCompactWitness d K := by
  obtain ⟨m₀, m₁, h₀, h₁, hdis⟩ := pinnedFrostman_disjoint_supports hK hμ
  obtain ⟨A, hA, hr⟩ := hret K t hK m₀ m₁
  let _ : IsFiniteMeasure m₀.measure := m₀.finite
  let _ : IsFiniteMeasure m₁.measure := m₁.finite
  obtain ⟨B₀, _, hB₀, hp₀⟩ := orponen_radial_exceptional_frostman m₀.measure h₀
    m₀.growth ht₁ ht₂
  obtain ⟨B₁, _, hB₁, hp₁⟩ := orponen_radial_exceptional_frostman m₁.measure h₁
    m₁.growth ht₁ ht₂
  let Bad := {x : PlanePoint | ¬ PinnedConditionC1 A x}
  have ht : ENNReal.ofReal (2 - (t : ℝ)) ≤ (1 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal (show 2 - (t : ℝ) ≤ (1 : ℝ) by linarith)
  refine ⟨A, (B₀ ∪ B₁) ∪ Bad, hA, ?_, ?_⟩
  · rw [dimH_union, dimH_union]
    exact max_le (max_le (hB₀.trans ht) (hB₁.trans ht)) (pinnedBadPin_dimH_le_one A)
  · intro x hx
    have hxb : x ∉ B₀ ∪ B₁ := fun h => hx (Or.inl h)
    have hC1 : PinnedConditionC1 A x := by
      by_contra h
      exact hx (Or.inr h)
    by_cases hs : x ∈ m₀.measure.support
    · have hns : x ∉ m₁.measure.support :=
        fun hx₁ => Set.disjoint_left.mp hdis hs hx₁
      exact pinnedCompactWitness_oneMeasure m₁ hd hdir x hns hC1
        (hp₁ x (fun h => h.elim (fun hB => hxb (Or.inr hB)) hns)) (hr x).2
    · exact pinnedCompactWitness_oneMeasure m₀ hd hdir x hs hC1
        (hp₀ x (fun h => h.elim (fun hB => hxb (Or.inl hB)) hs)) (hr x).1

end

end Kolmogorov.PointToSet
