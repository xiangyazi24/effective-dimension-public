/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDefinitions
import EffectiveDimension.Distance.FiedlerStull2408Theorem35

/-!
# From pointwise to analytic pinned distances

Cholak et al., arXiv:2509.05211v2, §6, Theorems 11 and 12.
Fiedler–Stull's two witness lemmas produce the four premises at a common
pin and endpoint. A measure concentrated on a line is handled separately.
-/

namespace Kolmogorov.PointToSet.Cholak

open MeasureTheory Filter
open scoped ENNReal NNReal Computability Topology

/-- The four bounds used by Fiedler–Stull imply the common logarithmic
budget and the uniform inner cutoff in Cholak et al., Theorem 11. -/
theorem theorem11Conditions_of_fiedlerStull {A : Set ℕ} {x y : PlanePoint} {σ : ℝ}
    (hxy : x ≠ y) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hx : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hy : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hc2 : FiedlerStull2408C2 A σ x y) (hc3 : PinnedConditionC4 A x y)
    (hc4 : FiedlerStull2408C4 A σ x y) : Theorem11Conditions A x y σ := by
  obtain ⟨a, ha, h2⟩ := hc2
  obtain ⟨b, hb, R, h3⟩ := hc3
  obtain ⟨c, hc, S, h4⟩ := hc4
  let C := 2 * (a + b + c) + 1
  have hbudget (r : ℕ) (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ a + b + c) :
      k * Real.logb 2 ((r : ℝ) + 2) + k < C * Real.logb 2 ((r : ℝ) + 2) := by
    dsimp [C]
    have hL : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      simpa only [Real.rpow_one] using (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) r) : 2 ≤ (r : ℝ) + 2)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ Real.logb 2 ((r : ℝ) + 2) by linarith),
      mul_nonneg hk (sub_nonneg.mpr hL), hL, hk']
  refine ⟨hxy, hσ, hσ1, hx, hy, C, by dsimp [C]; positivity, ?_, max R S, ?_⟩
  · intro r _
    linarith only [h2 r, hbudget r a ha (by linarith)]
  · intro r hr
    constructor
    · linarith only [h3 r (le_trans (le_max_left _ _) hr), hbudget r b hb (by linarith)]
    · intro t ht
      linarith only [h4 t r (le_trans (le_max_right _ _) hr) ht, hbudget r c hc (by linarith)]

private theorem exists_pin_of_theorem11
    (H : ∀ A x y σ, Theorem11 A x y σ) {E : Set PlanePoint} (hE : AnalyticSet E)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hσE : ENNReal.ofReal σ < dimH E) :
    ∃ x ∈ E, ENNReal.ofReal (3 * σ / 4) ≤ dimH (pinnedDistanceSet x E) := by
  have hlt : ENNReal.ofReal σ < min (dimH E) 1 := lt_min hσE (by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hσ1)
  obtain ⟨s, hσs, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hs1 : s ≤ 1 := by exact_mod_cast (hs.trans_le (min_le_right _ _)).le
  have hσsr : σ < (s : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hσs
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hσs).1
  have hspos : 0 < s := by exact_mod_cast hσ.trans hσsr
  obtain ⟨K, hKE, hK, -, ⟨w⟩⟩ := exists_compact_frostman_of_analytic hE hspos
    (hs.trans_le (min_le_left _ _))
  obtain ⟨μ, hprob, hμK, C, hμ⟩ := w.exists_probability
  by_cases hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * μ L < 1
  swap
  · push Not at hline
    obtain ⟨L, hL, hmass⟩ := hline
    have hμL : μ L = 1 := le_antisymm prob_le_one
      (hmass.trans (mul_le_of_le_one_right zero_le prob_le_one))
    have hpos : 0 < μ (L ∩ K) := by rw [measure_inter_conull hμK, hμL]; norm_num
    obtain ⟨x, hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos.ne'
    refine ⟨x, hKE hx.2, ?_⟩
    calc ENNReal.ofReal (3 * σ / 4) ≤ ENNReal.ofReal σ := ENNReal.ofReal_le_ofReal (by linarith)
         _ ≤ dimH (L ∩ K) := hσs.le.trans (hμ.le_dimH_of_pos hpos)
         _ ≤ dimH (pinnedDistanceSet x (L ∩ K)) :=
           dimH_le_pinnedDistanceSet_of_line hL hx.1 Set.inter_subset_left
         _ ≤ _ := dimH_mono (pinnedDistanceSet_mono x (Set.inter_subset_right.trans hKE))
  obtain ⟨Q, hQ⟩ := isCompact_exists_effectivelyCompactIn hK
  obtain ⟨τ, hστ, hτs⟩ := exists_between hσsr
  obtain ⟨B, hQB, P, hPK, hsP, hp⟩ := fiedlerStull2408_lemma33 hK hK μ μ hμK hμK hs1
    hμ hμ hline Q (hσ.trans hστ).le hτs
  obtain ⟨x, hx⟩ : P.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [dimH_empty, nonpos_iff_eq_zero] at hsP
    exact (ne_of_gt (show (0 : ℝ≥0∞) < s by exact_mod_cast hspos)) hsP
  obtain ⟨hxD, y, hy, hxy, hyD, h2, h3⟩ := hp x hx
  have hDim : (staticPointDimensions (euclideanPresentation 2) B x).2 ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]; exact_mod_cast euclidean_upper_relative_dimension_le_ambient 2 B x
  have hτs' : ENNReal.ofReal τ < (s : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hτs
  have h4 := fiedlerStull2408_lemma34 B x y hxy hσ hστ
    (hτs.le.trans (by exact_mod_cast hs1)) (hτs'.trans_le hxD) hDim h2 h3
  have hlow := H B x y σ (theorem11Conditions_of_fiedlerStull hxy hσ hσ1
    (hσs.trans_le hxD) (hσs.trans_le hyD) (fiedlerStull2408C2_mono h2 hστ.le) h3 h4)
  refine ⟨x, hKE (hPK hx), hlow.trans ?_⟩
  refine le_trans ?_ (dimH_mono (pinnedDistanceSet_mono x hKE))
  rw [pinnedDistanceSet_pointToSet B x K (hQ.monoOracle hQB)]
  exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)

/-- Cholak et al., Theorem 12 from Theorem 11, including the empty set. -/
theorem cholak_theorem12_of_theorem11 (H : ∀ A x y σ, Theorem11 A x y σ)
    (E : Set PlanePoint) (hE : AnalyticSet E) (h1 : dimH E ≤ (1 : ℝ≥0∞)) :
    (3 : ℝ≥0∞) * dimH E / 4 ≤ ⨆ x ∈ E, dimH (pinnedDistanceSet x E) := by
  have hfin : dimH E ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) h1
  let d := (dimH E).toReal
  have hdE : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hfin
  by_cases hzero : dimH E = 0
  · simp [hzero]
  have hd : 0 < d := ENNReal.toReal_pos hzero hfin
  have hd1 : d ≤ 1 := by simpa [d] using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) h1
  have hcoef : ENNReal.ofReal (3 * d / 4) = 3 * dimH E / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_mul (by norm_num), hdE]
    norm_num
  rw [← hcoef]
  have hcont : Continuous (fun σ : ℝ => 3 * σ / 4) := by fun_prop
  refine fs2408_le_iSup_of_tendsto hd (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  intro σ hσ hσd
  exact exists_pin_of_theorem11 H hE hσ (hσd.trans_le hd1)
    (hdE ▸ (ENNReal.ofReal_lt_ofReal_iff hd).mpr hσd)

end Kolmogorov.PointToSet.Cholak
