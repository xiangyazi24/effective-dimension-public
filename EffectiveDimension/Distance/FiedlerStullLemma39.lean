/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullHausdorffWitness
import EffectiveDimension.Distance.FrostmanCDFRetention
import EffectiveDimension.Distance.FrostmanEntropyGridCertificate
import EffectiveDimension.Distance.FrostmanOracleRetention

/-!
# Fiedler–Stull, Lemma 39, for the prescribed effective-compactness oracle

The finite cumulative programs approximate one limiting Frostman measure
and certify its logarithmic oracle retention. A rational exponent strictly
between one and the source dimension suffices for the radial deduction.
Fiedler–Stull, arXiv:2309.11701, Lemma 39.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Set Filter
open scoped ENNReal NNReal Computability Topology

/-- Certified rational grid maximization supplies retention for every fixed
comparison oracle at the chosen entropy maximizer. -/
theorem frostmanEntropyGridRetention (A : Set ℕ) : FrostmanEntropyGridRetention A := by
  intro cap hcap hden P hP hscore q hq hlim J
  obtain ⟨upper, hupper, hcert, happrox, C, m, hm, hfeasible, hnear, hmass⟩ :=
    exists_computableIn_frostmanGridCertificates A cap hcap hden q hq
  exact frostmanCDFMeasure_wordRetention_ae A J (fun k i => cap (k, i.val)) P hP hscore
    (fun n => frostmanCDFTerminalScore (q n)) (fun n D hD => (hq n).2 D hD) hlim
    upper hupper hcert happrox C hfeasible hnear m hm hmass

/-- The prescribed effective-compactness oracle gives a single subcritical
Frostman measure with retention against each fixed comparison oracle. -/
theorem exists_frostmanMeasure_with_oracleRetention {K : Set PlanePoint} {A : Set ℕ}
    (hK : EffectivelyCompactIn 2 A K) (u : ℚ) (hu : 0 < (u : ℝ))
    (hdim : ENNReal.ofReal (u : ℝ) < dimH K) :
    ∃ m : FrostmanMeasureWitness K ⟨(u : ℝ), hu.le⟩,
      ∀ J : Set ℕ, ∀ᵐ y ∂m.measure, OracleRetention A J y := by
  have hplane : dimH K ≤ 2 := by
    calc
      _ ≤ dimH (Set.univ : Set PlanePoint) := dimH_mono (Set.subset_univ K)
      _ = 2 := by rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
  have hu₂ : u ≤ 2 := by
    have hs : ENNReal.ofReal (u : ℝ) ≤ ENNReal.ofReal 2 := by
      rw [ENNReal.ofReal_ofNat]
      exact hdim.le.trans hplane
    exact_mod_cast (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp hs
  exact exists_frostmanMeasure_with_oracleRetention_of_grid hK u hu hu₂ hdim
    (frostmanEntropyGridRetention A)

/-- Fiedler–Stull, arXiv:2309.11701, Lemma 39, with any prescribed
subcritical lower bound `d > 1` on the witness point dimension. -/
theorem fiedlerStull2309_lemma39_of_effectivelyCompact {Y : Set PlanePoint} {s : ℝ≥0} {dx d : ℝ}
    (hdx : 1 < dx) (hd : 1 < d) (hds : d < (s : ℝ))
    (hypos : 0 < Measure.hausdorffMeasure (s : ℝ) Y)
    (hyfin : Measure.hausdorffMeasure (s : ℝ) Y < ⊤)
    (A : Set ℕ) (hA : EffectivelyCompactIn 2 A Y) :
    ∃ G : Set PlanePoint, dimH G ≤ ENNReal.ofReal dx ∧
      ∀ x : PlanePoint, x ∉ G → ∀ B : Set ℕ,
        ∃ y ∈ Y, x ≠ y ∧
          ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
          PinnedConditionC3 d A y ∧ PinnedConditionC2 A x y ∧
          OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y ∧
          PinnedConditionC5 A (pinnedRadialDirection x y) y := by
  have hsY : (s : ℝ≥0∞) = dimH Y :=
    le_antisymm (le_dimH_of_hausdorffMeasure_ne_zero hypos.ne')
      (dimH_le_of_hausdorffMeasure_ne_top hyfin.ne)
  obtain ⟨u, hdu, hus⟩ := exists_rat_btwn hds
  have hu₁ : 1 < (u : ℝ) := hd.trans hdu
  have hdim : ENNReal.ofReal (u : ℝ) < dimH Y := by
    rw [← hsY, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans (hu₁.trans hus))).mpr hus
  have hplane : dimH Y ≤ 2 := by
    calc
      _ ≤ dimH (Set.univ : Set PlanePoint) := dimH_mono (Set.subset_univ Y)
      _ = 2 := by rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
  have hs₂ : (s : ℝ) ≤ 2 := by exact_mod_cast hsY.le.trans hplane
  obtain ⟨m, hret⟩ := exists_frostmanMeasure_with_oracleRetention hA u (zero_lt_one.trans hu₁) hdim
  obtain ⟨G, hG, hw⟩ := fiedlerStull2309_lemma39_of_retainingFrostman hA.1
    (s := ⟨(u : ℝ), (zero_lt_one.trans hu₁).le⟩) hu₁ (hus.le.trans hs₂) hdx m A hret
  refine ⟨G, hG, fun x hx B => ?_⟩
  obtain ⟨y, hy, hxy, hxD, hyD, hC2, hC3, hC4⟩ := hw x hx B
  exact ⟨y, hy, hxy, hxD, (ENNReal.ofReal_le_ofReal hdu.le).trans hyD, hC2, hC3, hC4⟩

/-- **Fiedler–Stull, arXiv:2309.11701, Lemma 39.** The exceptional set
works for every extra oracle, using the prescribed oracle for all four
complexity conditions. -/
theorem fiedlerStull2309_lemma39 {Y : Set PlanePoint} {s : ℝ≥0} {dx : ℝ}
    (hs : 1 < (s : ℝ)) (hdx : 1 < dx)
    (hypos : 0 < Measure.hausdorffMeasure (s : ℝ) Y)
    (hyfin : Measure.hausdorffMeasure (s : ℝ) Y < ⊤)
    (A : Set ℕ) (hA : EffectivelyCompactIn 2 A Y) :
    ∃ G : Set PlanePoint, dimH G ≤ ENNReal.ofReal dx ∧
      ∀ x : PlanePoint, x ∉ G → ∀ B : Set ℕ,
        ∃ y ∈ Y, x ≠ y ∧
          ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 ∧
          1 < (staticPointDimensions (euclideanPresentation 2) A y).1 ∧ PinnedConditionC2 A x y ∧
          OracleRetention A (oracleJoin (oracleJoin A (pointOracle x)) B) y ∧
          PinnedConditionC5 A (pinnedRadialDirection x y) y := by
  let d := (1 + (s : ℝ)) / 2
  have hd : 1 < d := by dsimp [d]; linarith
  have hds : d < (s : ℝ) := by dsimp [d]; linarith
  obtain ⟨G, hG, hw⟩ := fiedlerStull2309_lemma39_of_effectivelyCompact hdx hd hds hypos hyfin A hA
  refine ⟨G, hG, fun x hx B => ?_⟩
  obtain ⟨y, hy, hxy, hxD, hyD, hC2, hC3, hC4⟩ := hw x hx B
  have hd' : (1 : ℝ≥0∞) < ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hd)).mpr hd
  exact ⟨y, hy, hxy, hxD, hd'.trans_le hyD, hC2, hC3, hC4⟩

end Kolmogorov.PointToSet
