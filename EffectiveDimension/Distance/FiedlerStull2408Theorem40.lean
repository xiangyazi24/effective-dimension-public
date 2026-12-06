/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Theorem35
import EffectiveDimension.Distance.FiedlerStull2408Theorem39
import EffectiveDimension.Distance.UniversalPinBounds
import EffectiveDimension.Projections.RadialFrostmanPairs

/-!
# Fiedler–Stull (2408.00889), Theorem 40 and Corollary 41: weakly regular pin sets

**Theorem 40 (corrected weak form).** If `X ⊆ ℝ²` is analytic and weakly regular
(`dim_P X ≤ dim_H X`) and `Y ⊆ ℝ²` is analytic with `dim_H Y < dim_H X`, then
`sup_{x ∈ X} dim_H Δ_x Y = min(dim_H Y, 1)`.

The printed Theorem 40 of Fiedler–Stull (arXiv:2408.00889v2) says "universal".
The result formalized here is weak universality, the supremum identity of
the introductory Theorem 4 and equation (3), not general exact attainment
by a single pin. The proof follows the paper's strategy with the corrected
selection.
For rational `0 < q < min(dim_H X, dim_H Y, 1)` and `ξ > 0`, first choose
the tolerance `γ > 0` from Theorem 39. Then choose a common Frostman
exponent `s` with `q < s < min(dim_H X, dim_H Y, 1)` and a separate pin
exponent `max(s, dim_H X - γ) < s_X < dim_H X`.
In the radial case, the corrected Lemma 33 selection retains the lower
effective dimension bound `dim^B(x) ≥ s_X`, in addition to the common-exponent
bounds. The packing-achieving oracle gives
`Dim^B(x) ≤ dim_P X = dim_H X`, so Theorem 39's near-regularity tolerance
is satisfied. Lemma 34 supplies (C4), and the fixed-oracle point-to-set
principle transfers the distance complexity bound. The common-full-mass-line
case is handled directly. The pin may depend on the target and the accuracy;
general exact attainment is not established in this module.

The argument does not require the comparison `dim_H Y < dim_H X` for
the stronger supremum lower bound `min(dim_H Y, 1, dim_H X)` for every
analytic `Y`. It still requires `q < dim_H X`, `q < dim_H Y` and `q < 1`
at each positive rational approximation level.
With `dim_H X ≥ 1` this gives the weak form of **Corollary 41** directly,
without Theorem 37 for targets of dimension greater than one. This includes
the endpoint `dim_H X = 1`, strengthening the strict inequality
`dim_H X > 1` in the printed Corollary 41 and introductory Corollary 5.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-- Choose a common Frostman exponent strictly above the desired slope and
a pin exponent strictly above the Hausdorff dimension of the pins minus
the near-regularity tolerance. Fiedler–Stull, proof of Theorem 40. -/
private theorem theorem40_frostman_exponents {X Y : Set PlanePoint} {σ γ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hγ : 0 < γ)
    (hXσ : ENNReal.ofReal σ < dimH X) (hYσ : ENNReal.ofReal σ < dimH Y) :
    ∃ (DX : ℝ) (s sX : ℝ≥0), dimH X = ENNReal.ofReal DX ∧
      ENNReal.ofReal σ < (s : ℝ≥0∞) ∧
      σ < (s : ℝ) ∧ 0 < s ∧ s ≤ 1 ∧
      (s : ℝ≥0∞) < dimH Y ∧
      s ≤ sX ∧ DX - γ < (sX : ℝ) ∧ (sX : ℝ≥0∞) < dimH X := by
  -- the size of `X`
  have hX2 : dimH X ≤ 2 := plane_dimH_le_two X
  set DX : ℝ := (dimH X).toReal with hDXdef
  have hDX : dimH X = ENNReal.ofReal DX :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) hX2)).symm
  have hDXpos : σ < DX := by
    have := hXσ; rw [hDX] at this
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp this).1
  -- the common Frostman exponent `s`
  have hm : ENNReal.ofReal σ < min (min (dimH X) (dimH Y)) 1 := by
    refine lt_min (lt_min hXσ hYσ) ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hσ1
  obtain ⟨s, hσs', hsm⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hm
  have hsX : (s : ℝ≥0∞) < dimH X := hsm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsY : (s : ℝ≥0∞) < dimH Y := hsm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs1 : s ≤ 1 := by
    have := (hsm.trans_le (min_le_right _ _)).le
    exact_mod_cast this
  have hσs : σ < s := by
    have := hσs'
    rw [← ENNReal.ofReal_coe_nnreal] at this
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp this).1
  have hspos : 0 < s := by exact_mod_cast (show (0 : ℝ) < s by linarith only [hσ, hσs])
  -- the pin exponent `sX > max(s, dim_H X - γ)`
  have hm2 : max (s : ℝ≥0∞) (ENNReal.ofReal (DX - γ)) < dimH X := by
    refine max_lt hsX ?_
    rw [hDX]
    exact (ENNReal.ofReal_lt_ofReal_iff (hσ.trans hDXpos)).mpr (by linarith only [hγ])
  obtain ⟨sX, hsX1, hsX2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hm2
  have hssX : s ≤ sX := by
    have := (le_max_left _ _).trans hsX1.le
    exact_mod_cast this
  have hsXγ : DX - γ < sX := by
    have := (le_max_right _ _).trans_lt hsX1
    rw [← ENNReal.ofReal_coe_nnreal] at this
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp this).1
  exact ⟨DX, s, sX, hDX, hσs', hσs, hspos, hs1, hsY, hssX, hsXγ, hsX2⟩

/-- If the two Frostman probabilities are carried by a common line, the
target's positive-mass line piece already gives a pin with distance
dimension at least its Frostman exponent. Fiedler–Stull, Theorem 40. -/
private theorem theorem40_common_line_pin {X Y KX KY : Set PlanePoint}
    (hKX : KX ⊆ X) (hKY : KY ⊆ Y)
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ KXᶜ = 0) (hνY : ν KYᶜ = 0) {s : ℝ≥0} {Cν : ℝ}
    (hν : FrostmanBallBound ν s Cν)
    (hline : ¬ (∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)) :
    ∃ x ∈ X, (s : ℝ≥0∞) ≤ dimH (pinnedDistanceSet x Y) := by
  push Not at hline
  obtain ⟨L, hL, h1⟩ := hline
  have hμL : μ L = 1 := le_antisymm prob_le_one
    (h1.trans (mul_le_of_le_one_right (zero_le) prob_le_one))
  have hνL : ν L = 1 := le_antisymm prob_le_one
    (h1.trans (mul_le_of_le_one_left (zero_le) prob_le_one))
  have hμP : 0 < μ (L ∩ KX) := by rw [measure_inter_conull hμX, hμL]; norm_num
  have hνP : 0 < ν (L ∩ KY) := by rw [measure_inter_conull hνY, hνL]; norm_num
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hμP.ne'
  refine ⟨x, hKX hx.2, ?_⟩
  calc (s : ℝ≥0∞) ≤ dimH (L ∩ KY) := hν.le_dimH_of_pos hνP
    _ ≤ dimH (pinnedDistanceSet x (L ∩ KY)) :=
      dimH_le_pinnedDistanceSet_of_line hL hx.1 Set.inter_subset_left
    _ ≤ dimH (pinnedDistanceSet x Y) :=
      dimH_mono (pinnedDistanceSet_mono x (Set.inter_subset_right.trans hKY))

/-- Lemma 33 with the packing-achieving and compact-cover oracles
adjoined before selecting a pin and target point. The stronger pin
Frostman exponent survives the selection. Fiedler–Stull, Theorem 40. -/
private theorem theorem40_radial_pair {X KX KY : Set PlanePoint}
    (hKX : KX ⊆ X) (hKXc : IsCompact KX) (hKYc : IsCompact KY)
    {DX : ℝ} (hpack : metricPackingDimension X ≤ ENNReal.ofReal DX)
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμX : μ KXᶜ = 0) (hνY : ν KYᶜ = 0)
    {s sX : ℝ≥0} {Cμ Cν CX : ℝ} (hspos : 0 < s) (hs1 : s ≤ 1)
    (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν)
    (hμp : FrostmanBallBound μ sX CX)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)
    {σ' : ℝ} (hσ' : 0 ≤ σ') (hσ's : σ' < (s : ℝ)) :
    ∃ (B : Set ℕ) (x y : PlanePoint), x ∈ X ∧ y ∈ KY ∧ x ≠ y ∧
      EffectivelyCompactIn 2 B KY ∧
      (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
      (sX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 ∧
      (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B y).1 ∧
      (staticPointDimensions (euclideanPresentation 2) B x).2 ≤ ENNReal.ofReal DX ∧
      FiedlerStull2408C2 B σ' x y ∧ PinnedConditionC4 B x y := by
  obtain ⟨PX, hPX⟩ := packingAchievingOracle (euclideanPresentation 2) X
  obtain ⟨Q, hQ⟩ := isCompact_exists_effectivelyCompactIn hKYc
  set A₀ : Set ℕ := oracleJoin PX Q with hA₀
  obtain ⟨B, hA₀B, P, hPK, hPdim, hP⟩ :=
    fiedlerStull2408_lemma33_pin hKXc hKYc μ ν hμX hνY hs1 hμ hν hμp hline A₀ hσ' hσ's
  have hPXB : charOracle PX ≤ᵀ charOracle B := (oracle_joins PX Q).trans hA₀B
  have hQB : charOracle Q ≤ᵀ charOracle B := (oracle_joins_right PX Q).trans hA₀B
  have hpackX := packingAchievingOracle_stable (euclideanPresentation 2) X PX B hPX hPXB
  have hBK : EffectivelyCompactIn 2 B KY := hQ.monoOracle hQB
  obtain ⟨x, hx⟩ : P.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [dimH_empty, nonpos_iff_eq_zero] at hPdim
    exact hspos.ne' (by exact_mod_cast hPdim)
  obtain ⟨hxs, hxsX, y, hyK, hxy, hys, hc2, hc3⟩ := hP x hx
  have hxX : x ∈ X := hKX (hPK hx)
  have hDimx : (staticPointDimensions (euclideanPresentation 2) B x).2 ≤ ENNReal.ofReal DX :=
    ((le_iSup₂ (f := fun x (_ : x ∈ X) =>
      (staticPointDimensions (euclideanPresentation 2) B x).2) x hxX).trans hpackX).trans hpack
  exact ⟨B, x, y, hxX, hyK, hxy, hBK, hxs, hxsX, hys, hDimx, hc2, hc3⟩

/-- A pin with lower effective dimension at least the stronger Frostman
exponent and upper effective dimension at most DX satisfies the real
dimension-gap premise of Theorem 39. Fiedler–Stull, Theorem 40. -/
private theorem theorem40_pin_dimension_gap (B : Set ℕ) (x : PlanePoint)
    {σ DX γ : ℝ} {s sX : ℝ≥0} (hσ : 0 < σ) (hγ : 0 < γ)
    (hσs : σ < (s : ℝ)) (hssX : s ≤ sX) (hsXγ : DX - γ < (sX : ℝ))
    (hxsX : (sX : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1)
    (hDimx : (staticPointDimensions (euclideanPresentation 2) B x).2 ≤ ENNReal.ofReal DX) :
    ∃ d : ℝ, σ ≤ d ∧
      (staticPointDimensions (euclideanPresentation 2) B x).1 = ENNReal.ofReal d ∧
      (staticPointDimensions (euclideanPresentation 2) B x).2 < ENNReal.ofReal (d + γ) := by
  have hdimle : (staticPointDimensions (euclideanPresentation 2) B x).1 ≤
      (staticPointDimensions (euclideanPresentation 2) B x).2 := Filter.liminf_le_limsup
  set d : ℝ := (staticPointDimensions (euclideanPresentation 2) B x).1.toReal with hddef
  have hLow : (staticPointDimensions (euclideanPresentation 2) B x).1 = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hdimle.trans hDimx))).symm
  have hsXd : (sX : ℝ) ≤ d := by
    have := hxsX
    rw [hLow, ← ENNReal.ofReal_coe_nnreal] at this
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp this
  have hσd : σ ≤ d := by
    have : (s : ℝ) ≤ sX := by exact_mod_cast hssX
    linarith only [this, hσs, hsXd]
  have hUp : (staticPointDimensions (euclideanPresentation 2) B x).2 <
      ENNReal.ofReal (d + γ) :=
    hDimx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by linarith only [hσ, hσd, hγ])).mpr (by linarith only [hsXγ, hsXd]))
  exact ⟨d, hσd, hLow, hUp⟩

/-- An eventual dyadic lower bound for one distance transfers to the
Hausdorff dimension of its effectively compact pinned distance set.
Fiedler–Stull, proof of Theorem 40, via the fixed-oracle point-to-set formula. -/
private theorem theorem40_distance_dimension (B : Set ℕ) (x y : PlanePoint)
    {KY : Set PlanePoint} (hBK : EffectivelyCompactIn 2 B KY) (hyK : y ∈ KY)
    {a : ℝ} (R : ℕ)
    (hR : ∀ r : ℕ, R ≤ r → a * (r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) (oracleJoin B (pointOracle x))
        (euclideanOne (dist x y)) (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal a ≤ dimH (pinnedDistanceSet x KY) := by
  have hdist := pinnedDyadicLowerDimension_of_eventual (euclideanPresentation 1)
    (oracleJoin B (pointOracle x)) (euclideanOne (dist x y)) a (fun ε hε =>
      ⟨R, fun r hr => by
        have hle : (a - ε) * (r : ℝ) ≤ a * (r : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hε]) (Nat.cast_nonneg r)
        exact hle.trans (hR r hr)⟩)
  calc ENNReal.ofReal a ≤ _ := hdist
    _ ≤ dimH (pinnedDistanceSet x KY) := by
      rw [pinnedDistanceSet_pointToSet B x KY hBK]
      exact le_iSup_of_le y (le_iSup_of_le hyK le_rfl)

/-- Approximation at one rational level in the corrected weak form of
Fiedler–Stull (arXiv:2408.00889v2), Theorem 40.
For analytic weakly regular `X` and analytic `Y`, assume rational
`0 < q < 1`, `q < dim_H X`, `q < dim_H Y`, and real slack `ξ > 0`.
There exists `x ∈ X` with
`dim_H Δ_x Y ≥ ENNReal.ofReal (q - ξ)`, where the right-hand side is
the nonnegative truncation of `q - ξ` in the extended nonnegative reals.
The pin may depend on `Y, q, ξ`; no pin common to all accuracies, or
general exact attainment, is asserted. -/
theorem fiedlerStull2408Theorem40_pin {X Y : Set PlanePoint} (hX : AnalyticSet X)
    (hY : AnalyticSet Y) (hreg : metricPackingDimension X ≤ dimH X)
    {q : ℚ} (hq : 0 < q) (hq1 : (q : ℝ) < 1)
    (hXq : ENNReal.ofReal q < dimH X) (hYq : ENNReal.ofReal q < dimH Y)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ x ∈ X, ENNReal.ofReal ((q : ℝ) - ξ) ≤ dimH (pinnedDistanceSet x Y) := by
  set σ : ℝ := (q : ℝ) with hσdef
  have hσ : 0 < σ := by rw [hσdef]; exact_mod_cast hq
  obtain ⟨γ, hγ, h39⟩ := fiedlerStull2408Theorem39 q hq hq1.le hξ
  obtain ⟨DX, s, sX, hDX, hσs', hσs, hspos, hs1, hsY, hssX, hsXγ, hsX2⟩ :=
    theorem40_frostman_exponents hσ hq1 hγ hXq hYq
  have hsXpos : 0 < sX := hspos.trans_le hssX
  obtain ⟨KX, hKX, hKXc, -, ⟨wX⟩⟩ := exists_compact_frostman_of_analytic hX hsXpos hsX2
  obtain ⟨KY, hKY, hKYc, -, ⟨wY⟩⟩ := exists_compact_frostman_of_analytic hY hspos hsY
  obtain ⟨μ, hμprob, hμX, CμX, hμp⟩ := wX.exists_probability
  obtain ⟨ν, hνprob, hνY, Cν, hν⟩ := wY.exists_probability
  have hμ := hμp.of_exponent_le hspos hssX
  by_cases hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1
  · -- A radial pair with the packing bound and the stronger pin exponent.
    set σ' : ℝ := (σ + s) / 2 with hσ'def
    have hσσ' : σ < σ' := by rw [hσ'def]; linarith only [hσs]
    have hσ's : σ' < s := by rw [hσ'def]; linarith only [hσs]
    have hσ'1 : σ' ≤ 1 := by
      have hs1r : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
      linarith only [hσ's, hs1r]
    have hσ'0 : 0 ≤ σ' := (hσ.trans hσσ').le
    obtain ⟨B, x, y, hxX, hyK, hxy, hBK, hxs, hxsX, hys, hDimx, hc2, hc3⟩ :=
      theorem40_radial_pair hKX hKXc hKYc (hreg.trans hDX.le)
        μ ν hμX hνY hspos hs1 hμ hν hμp hline hσ'0 hσ's
    have hσ's' : ENNReal.ofReal σ' < (s : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hσ's
    have hdimx' : ENNReal.ofReal σ' < (staticPointDimensions (euclideanPresentation 2) B x).1 :=
      hσ's'.trans_le hxs
    have hC4 := fiedlerStull2408_lemma34 B x y hxy hσ hσσ' hσ'1 hdimx' hDimx hc2 hc3
    obtain ⟨d, hσd, hLow, hUp⟩ :=
      theorem40_pin_dimension_gap B x hσ hγ hσs hssX hsXγ hxsX hDimx
    have hdimy : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) B y).1 :=
      hσs'.trans_le hys
    obtain ⟨R, hR⟩ := h39 B x y d hxy (fiedlerStull2408C2_mono hc2 hσσ'.le) hc3 hC4 hσd hLow
      hUp hdimy
    refine ⟨x, hxX, ?_⟩
    exact (theorem40_distance_dimension B x y hBK hyK R hR).trans
      (dimH_mono (pinnedDistanceSet_mono x hKY))
  · obtain ⟨x, hxX, hx⟩ := theorem40_common_line_pin hKX hKY μ ν hμX hνY hν hline
    refine ⟨x, hxX, ?_⟩
    calc ENNReal.ofReal (σ - ξ) ≤ ENNReal.ofReal σ :=
          ENNReal.ofReal_le_ofReal (by linarith only [hξ])
      _ ≤ (s : ℝ≥0∞) := hσs'.le
      _ ≤ dimH (pinnedDistanceSet x Y) := hx

/-- The supremum lower bound from the corrected selection in Fiedler–Stull
(arXiv:2408.00889v2), Theorem 40: for analytic weakly regular
`X` and every analytic `Y`,
`sup_{x ∈ X} dim_H Δ_x Y ≥ min(dim_H Y, 1, dim_H X)`.
The comparison `dim_H Y < dim_H X` is not needed. The proof still uses
positive rational levels `q < min(dim_H X, dim_H Y, 1)`; the pin can
vary with the level and slack. -/
theorem fiedlerStull2408_weaklyRegular_lower {X Y : Set PlanePoint} (hX : AnalyticSet X)
    (hY : AnalyticSet Y) (hreg : metricPackingDimension X ≤ dimH X) :
    min (min (dimH Y) 1) (dimH X) ≤ ⨆ x ∈ X, dimH (pinnedDistanceSet x Y) := by
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨r₁, hr₁, har₁, hr₁m⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
  obtain ⟨r₂, -, hr₁₂, hr₂m⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr₁m
  have hr₁₂' : r₁ < r₂ := by
    by_contra h
    push Not at h
    exact (ENNReal.ofReal_le_ofReal h).not_gt hr₁₂
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hr₁₂'
  have hq : 0 < q := by exact_mod_cast hr₁.trans_lt hq₁
  have hqm : ENNReal.ofReal q < min (min (dimH Y) 1) (dimH X) :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq₂).trans hr₂m
  have hqY : ENNReal.ofReal q < dimH Y := hqm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hqX : ENNReal.ofReal q < dimH X := hqm.trans_le (min_le_right _ _)
  have hq1 : (q : ℝ) < 1 := by
    have := hqm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [← ENNReal.ofReal_one] at this
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp this).1
  obtain ⟨x, hx, hle⟩ := fiedlerStull2408Theorem40_pin hX hY hreg hq hq1 hqX hqY
    (ξ := (q : ℝ) - r₁) (by linarith)
  rw [show (q : ℝ) - ((q : ℝ) - r₁) = r₁ by ring] at hle
  exact har₁.trans_le (hle.trans
    (le_iSup₂ (f := fun x (_ : x ∈ X) => dimH (pinnedDistanceSet x Y)) x hx))

/-- **Fiedler–Stull (arXiv:2408.00889v2), Theorem 40, corrected weak form**
(introductory Theorem 4 and equation (3)).
For analytic `X` with `dim_P X ≤ dim_H X` and analytic `Y` with
`dim_H Y < dim_H X`, the supremum satisfies
`sup_{x ∈ X} dim_H Δ_x Y = min(dim_H Y, 1)`.

The corrected selection retains in Lemma 33 the
separate pin Frostman exponent `s_X > dim_H X - γ`, with `γ` supplied
by Theorem 39 before choosing the Frostman pieces. This and the packing
bound ensure the required near-regularity of the selected pin.
The lower-bound argument does not need the comparison of the two sets'
dimensions, but does require each rational approximation level to satisfy
`0 < q < min(dim_H X, dim_H Y, 1)`.
Unlike the printed universality assertion, this theorem proves a supremum
identity, not general exact attainment by one pin for a given target.
The latter is not established here. -/
theorem fiedlerStull2408Theorem40 {X Y : Set PlanePoint} (hX : AnalyticSet X)
    (hY : AnalyticSet Y) (hreg : metricPackingDimension X ≤ dimH X)
    (hYX : dimH Y < dimH X) :
    (⨆ x ∈ X, dimH (pinnedDistanceSet x Y)) = min (dimH Y) 1 := by
  apply le_antisymm
  · exact iSup_le fun x => iSup_le fun _ => dimH_pinnedDistanceSet_le x Y
  · have h := fiedlerStull2408_weaklyRegular_lower hX hY hreg
    rwa [min_eq_left (((min_le_left _ _).trans hYX.le))] at h

/-- **Fiedler–Stull (arXiv:2408.00889v2), Corollary 41 and introductory
Corollary 5, weak form with the endpoint strengthening.**
For analytic `X` with `dim_P X ≤ dim_H X` and `dim_H X ≥ 1`, every
analytic `Y` satisfies
`sup_{x ∈ X} dim_H Δ_x Y = min(dim_H Y, 1)`.

The printed corollaries require `dim_H X > 1`. The non-strict bound here
also covers `dim_H X = 1`, by the stronger supremum lower bound in
`fiedlerStull2408_weaklyRegular_lower`, without Theorem 37.
This is weak universality; general single-pin attainment is not asserted. -/
theorem fiedlerStull2408Corollary41 {X Y : Set PlanePoint} (hX : AnalyticSet X)
    (hY : AnalyticSet Y) (hreg : metricPackingDimension X ≤ dimH X) (hX1 : 1 ≤ dimH X) :
    (⨆ x ∈ X, dimH (pinnedDistanceSet x Y)) = min (dimH Y) 1 := by
  apply le_antisymm
  · exact iSup_le fun x => iSup_le fun _ => dimH_pinnedDistanceSet_le x Y
  · have h := fiedlerStull2408_weaklyRegular_lower hX hY hreg
    rwa [min_eq_left ((min_le_right _ _).trans hX1)] at h

end

end Kolmogorov.PointToSet
