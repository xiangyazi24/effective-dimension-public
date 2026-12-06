/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem43
import EffectiveDimension.Distance.FiedlerStullWeakPinPieces
import EffectiveDimension.Distance.PinnedTheoremOneFrostman

/-!
# Fiedler–Stull (2309.11701), Theorems 44 and 7

**Theorem 7.** Let `Y ⊆ ℝ²` be analytic with `dim_H Y > 1` and let `X ⊆ ℝ²` be
any set with `dim_H X = dim_P X > 1`. Then there is `F ⊆ X` with
`dim_H(Δ_x Y) = 1` for every `x ∈ F`, and `dim_H(X \ F) < dim_H X`.

The proof is the reduction of Theorem 44: a compact Frostman piece `K ⊆ Y`,
one oracle `A` that is above a packing oracle for `X`, makes `K` effectively
compact and gives C1–C4 for a pin outside a set of dimension at most one
(Stull's Lemma 30 with Orponen's radial theorem), C5 from the uniform
projection theorem, and the removal of the pins with `dim^A x` below
`dim_H X - γ/2`.

The printed statement of Theorem 44 adds a parameter `d_x`; it is not needed.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Computability

noncomputable section

/-- Stull's Lemma 30 with the retention oracle above a prescribed base
oracle `J`. -/
theorem pinnedCompactWitness_above
    {K : Set PlanePoint} {t : ℝ≥0} {d : ℝ}
    (hK : IsCompact K) (hμ : FrostmanMeasureExists K t)
    (ht₁ : 1 < (t : ℝ)) (ht₂ : (t : ℝ) ≤ 2)
    (hd : ENNReal.ofReal d ≤ (t : ℝ≥0∞)) (J : Set ℕ) :
    ∃ (A : Set ℕ) (B : Set PlanePoint), charOracle J ≤ᵀ charOracle A ∧
      EffectivelyCompactIn 2 A K ∧ dimH B ≤ (1 : ℝ≥0∞) ∧
      ∀ x : PlanePoint, x ∉ B → ∃ y ∈ K, PinnedConditionsC1C4 d A x y := by
  obtain ⟨m₀, m₁, h₀, h₁, hdis⟩ := pinnedFrostman_disjoint_supports hK hμ
  obtain ⟨Q, hQ⟩ := isCompact_exists_effectivelyCompactIn hK
  let _ : IsFiniteMeasure m₀.measure := m₀.finite
  let _ : IsFiniteMeasure m₁.measure := m₁.finite
  let μ := m₀.measure + m₁.measure
  let _ : IsFiniteMeasure μ := inferInstance
  obtain ⟨A, hJQA, hA4⟩ :=
    pinnedFiniteMeasureRetention_of_probabilityMeasure pinnedProbabilityMeasureRetention
      μ (oracleJoin J Q)
  have hJA : charOracle J ≤ᵀ charOracle A := (oracle_joins J Q).trans hJQA
  have hQA : charOracle Q ≤ᵀ charOracle A := (oracle_joins_right J Q).trans hJQA
  have hr : ∀ x : PlanePoint, (∀ᵐ y ∂m₀.measure, PinnedConditionC4 A x y) ∧
      (∀ᵐ y ∂m₁.measure, PinnedConditionC4 A x y) := by
    intro x
    refine ⟨?_, ?_⟩
    · have h₀' : m₀.measure ≤ μ := by
        intro s
        change m₀.measure s ≤ (m₀.measure + m₁.measure) s
        rw [Measure.add_apply]
        exact le_add_right le_rfl
      exact (ae_mono h₀') (hA4 x)
    · have h₁' : m₁.measure ≤ μ := by
        intro s
        change m₁.measure s ≤ (m₀.measure + m₁.measure) s
        rw [Measure.add_apply]
        exact le_add_left le_rfl
      exact (ae_mono h₁') (hA4 x)
  obtain ⟨B₀, _, hB₀, hp₀⟩ := orponen_radial_exceptional_frostman m₀.measure h₀
    m₀.growth ht₁ ht₂
  obtain ⟨B₁, _, hB₁, hp₁⟩ := orponen_radial_exceptional_frostman m₁.measure h₁
    m₁.growth ht₁ ht₂
  let Bad := {x : PlanePoint | ¬ PinnedConditionC1 A x}
  have ht : ENNReal.ofReal (2 - (t : ℝ)) ≤ (1 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal (show 2 - (t : ℝ) ≤ (1 : ℝ) by linarith)
  refine ⟨A, (B₀ ∪ B₁) ∪ Bad, hJA, hQ.monoOracle hQA, ?_, ?_⟩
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
      exact pinnedCompactWitness_oneMeasure m₁ hd pinnedArcDirectionConull x hns hC1
        (hp₁ x (fun h => h.elim (fun hB => hxb (Or.inr hB)) hns)) (hr x).2
    · exact pinnedCompactWitness_oneMeasure m₀ hd pinnedArcDirectionConull x hs hC1
        (hp₀ x (fun h => h.elim (fun hB => hxb (Or.inl hB)) hs)) (hr x).1

/-- The lower point dimension is at most the upper one. -/
theorem staticPointDimensions_fst_le_snd_plane (A : Set ℕ) (x : PlanePoint) :
    (staticPointDimensions (euclideanPresentation 2) A x).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A x).2 :=
  liminf_le_limsup

/-- **Fiedler–Stull (2309.11701), Theorem 7** (via Theorem 44). -/
theorem fiedlerStullTheorem7 (X Y : Set PlanePoint) (hY : AnalyticSet Y)
    (hY1 : 1 < dimH Y) (hreg : metricPackingDimension X = dimH X) (hX1 : 1 < dimH X) :
    ∃ F ⊆ X, (∀ x ∈ F, dimH (pinnedDistanceSet x Y) = 1) ∧ dimH (X \ F) < dimH X := by
  have hle2 : ∀ Z : Set PlanePoint, dimH Z ≤ 2 := fun Z => by
    calc dimH Z ≤ dimH (Set.univ : Set PlanePoint) := dimH_mono (Set.subset_univ Z)
      _ = 2 := by rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
  have hfin : ∀ Z : Set PlanePoint, dimH Z ≠ ⊤ := fun Z =>
    ((hle2 Z).trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  -- Exponents.
  set s : ℝ := (dimH X).toReal with hs_def
  have hsX : dimH X = ENNReal.ofReal s := (ENNReal.ofReal_toReal (hfin X)).symm
  have hs1 : 1 < s := by
    by_contra hc
    push Not at hc
    have : ENNReal.ofReal s ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hc
    rw [← hsX, ENNReal.ofReal_one] at this
    exact absurd this (not_le.mpr hX1)
  set sY : ℝ := (dimH Y).toReal with hsY_def
  have hsYY : dimH Y = ENNReal.ofReal sY := (ENNReal.ofReal_toReal (hfin Y)).symm
  have hsY1 : 1 < sY := by
    by_contra hc
    push Not at hc
    have : ENNReal.ofReal sY ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hc
    rw [← hsYY, ENNReal.ofReal_one] at this
    exact absurd this (not_le.mpr hY1)
  have hsY2 : sY ≤ 2 := by
    have h := hle2 Y
    rw [hsYY, ← ENNReal.ofReal_ofNat] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  let dy : ℝ := (1 + sY) / 2
  have hdy : 1 < dy := by dsimp [dy]; linarith
  let t : ℝ≥0 := ⟨(dy + sY) / 2, by dsimp [dy]; linarith⟩
  have ht₁ : 1 < (t : ℝ) := by change 1 < (dy + sY) / 2; dsimp [dy]; linarith
  have ht₂ : (t : ℝ) ≤ 2 := by change (dy + sY) / 2 ≤ 2; dsimp [dy]; linarith
  have htpos : 0 < t := by exact_mod_cast (show (0 : ℝ) < t by linarith)
  have htdef : (t : ℝ≥0∞) = ENNReal.ofReal ((dy + sY) / 2) :=
    (ENNReal.ofReal_coe_nnreal (p := t)).symm
  have htY : (t : ℝ≥0∞) < dimH Y := by
    rw [htdef, hsYY]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp [dy]; linarith)
  have hdyt : ENNReal.ofReal dy ≤ (t : ℝ≥0∞) := by
    rw [htdef]
    exact ENNReal.ofReal_le_ofReal (by dsimp [dy]; linarith)
  obtain ⟨K, hKY, hK, _, hμ⟩ := exists_compact_frostman_of_analytic hY htpos htY
  let d₀ : ℝ := (1 + s) / 2
  have hd₀ : 1 < d₀ := by dsimp [d₀]; linarith
  obtain ⟨γ, hγ, h43⟩ := fiedlerStullTheorem43 hd₀ hdy
  -- The common oracle.
  obtain ⟨P, hP⟩ := packingAchievingOracle (euclideanPresentation 2) X
  obtain ⟨A, B₁, hPA, hAK, hB₁, hW⟩ := pinnedCompactWitness_above hK hμ ht₁ ht₂ hdyt P
  have hpack := packingAchievingOracle_stable (euclideanPresentation 2) X P A hP hPA
  let τ : ℝ := max d₀ (s - γ / 2)
  have hτs : τ < s := max_lt (by dsimp [d₀]; linarith) (by linarith)
  let Bad : Set PlanePoint :=
    {x | (staticPointDimensions (euclideanPresentation 2) A x).1 ≤ ENNReal.ofReal τ}
  have hBad : dimH Bad ≤ ENNReal.ofReal τ :=
    (hausdorffLeSupPointDimension (euclideanPresentation 2) Bad A).trans
      (iSup₂_le fun x hx => hx)
  refine ⟨X \ (B₁ ∪ Bad), Set.sdiff_subset, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxX, hxB⟩ := hx
    have hxB₁ : x ∉ B₁ := fun h => hxB (Or.inl h)
    have hxBad : ENNReal.ofReal τ < (staticPointDimensions (euclideanPresentation 2) A x).1 :=
      lt_of_not_ge fun h => hxB (Or.inr h)
    obtain ⟨y, hyK, hC⟩ := hW x hxB₁
    have hPC := pinned28Lemma31_of_projection hC (stullProjectionUniform A x)
    have hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal s := by
      rw [← hsX, ← hreg]
      exact (le_iSup₂ (f := fun x (_ : x ∈ X) =>
        (staticPointDimensions (euclideanPresentation 2) A x).2) x hxX).trans hpack
    have hdimtop : (staticPointDimensions (euclideanPresentation 2) A x).1 ≠ ⊤ :=
      ((staticPointDimensions_fst_le_snd_plane A x).trans hDim |>.trans_lt
        ENNReal.ofReal_lt_top).ne
    set d : ℝ := (staticPointDimensions (euclideanPresentation 2) A x).1.toReal with hd_def
    have hdeq : (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d :=
      (ENNReal.ofReal_toReal hdimtop).symm
    have hτd : τ < d := by
      rw [hdeq] at hxBad
      by_contra hc
      push Not at hc
      exact absurd (ENNReal.ofReal_le_ofReal hc) (not_le.mpr hxBad)
    have hd₀d : d₀ ≤ d := (le_max_left _ _).trans hτd.le
    have hDimlt : (staticPointDimensions (euclideanPresentation 2) A x).2 <
        ENNReal.ofReal (d + γ) := by
      refine hDim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_)
      have := (le_max_right d₀ (s - γ / 2)).trans hτd.le
      linarith
    have hlow := h43 A x y d hC.1 hd₀d hdeq hDimlt hC.2.2.2.1 hC.2.2.1 hC.2.2.2.2 hPC.2
    have hdist : ENNReal.ofReal 1 ≤
        (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y))).1 := by
      apply pinnedDyadicLowerDimension_of_eventual
      intro ε hε
      obtain ⟨R, hR⟩ := hlow ε hε
      exact ⟨R, fun r hr => by have := hR r hr; linarith⟩
    apply le_antisymm
    · calc dimH (pinnedDistanceSet x Y) ≤ dimH (Set.univ : Set ℝ) :=
            dimH_mono (Set.subset_univ _)
        _ = 1 := Real.dimH_univ
    · calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ _ := hdist
        _ ≤ dimH (pinnedDistanceSet x K) := by
          rw [pinnedDistanceSet_pointToSet A x K hAK]
          exact le_iSup_of_le y (le_iSup_of_le hyK le_rfl)
        _ ≤ _ := dimH_mono (pinnedDistanceSet_mono x hKY)
  · have hsub : X \ (X \ (B₁ ∪ Bad)) ⊆ B₁ ∪ Bad := by
      intro z hz
      by_contra h
      exact hz.2 ⟨hz.1, h⟩
    refine (dimH_mono hsub).trans_lt ?_
    rw [dimH_union]
    refine max_lt (hB₁.trans_lt hX1) (hBad.trans_lt ?_)
    rw [hsX]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hτs

end

end Kolmogorov.PointToSet
