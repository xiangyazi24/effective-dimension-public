/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Lemma33
import EffectiveDimension.Distance.FiedlerStull2408Lemma34
import EffectiveDimension.Distance.FiedlerStull2408Theorem31
import EffectiveDimension.Distance.FiedlerStullTheorem5
import EffectiveDimension.Distance.AnalyticCompactFrostman
import EffectiveDimension.Distance.PinnedPreimageCodesExist
import EffectiveDimension.Projections.CsornyeiStullRadialProjection

/-!
# Fiedler–Stull (2408.00889), Theorem 35 and Corollary 36

**Theorem 35.** Let `X, Y ⊆ ℝ²` be analytic with `dim_H X, dim_H Y > σ` (`0 < σ < 1`) and
`dim_P X, dim_P Y ≤ D`. Then for a set of pins `x ∈ X` of Hausdorff dimension at least `σ`,
`dim_H Δ_x Y ≥ fs2408Bound σ D`.

The proof is the paper's: compact `s`-Frostman pieces for some `σ < s ≤ 1`; if some line carries
both measures the bound is trivial (distances from a pin on the line are isometric on each
half-line); otherwise Lemma 33 (at some `σ' ∈ (σ, s)`) above the join of packing oracles for `X`
and `Y` and an oracle making the piece of `Y` effectively compact, Lemma 34 for (C4), Theorem 31,
and the point-to-set principle for pinned distance sets.

**Corollary 36** is Theorem 35 with `D = 2`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-- The bound of Theorem 31 is at most `σ`. -/
theorem fs2408Bound_le_sigma {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D) :
    fs2408Bound σ D ≤ σ := by
  obtain ⟨hα, hα2⟩ := fs2408_alpha_bounds hσ1 hσD
  have hαD : 0 < fs2408Alpha σ D * D - σ ^ 2 := by nlinarith
  have hρ : σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) / (fs2408Alpha σ D * D - σ ^ 2) ≤ σ := by
    rw [div_le_iff₀ hαD]
    nlinarith [mul_nonneg hσ.le (mul_nonneg (sub_nonneg.2 hα.le) (sub_nonneg.2 hσD.le))]
  unfold fs2408Bound fs2408Beta
  have : 0 ≤ (σ - σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) / (fs2408Alpha σ D * D - σ ^ 2)) /
      (1 + σ - σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) / (fs2408Alpha σ D * D - σ ^ 2)) :=
    div_nonneg (by linarith) (by linarith)
  linarith

/-- (C2) at a larger exponent gives (C2) at a smaller one. -/
theorem fiedlerStull2408C2_mono {A : Set ℕ} {σ σ' : ℝ} {x y : PlanePoint}
    (h : FiedlerStull2408C2 A σ' x y) (hσσ' : σ ≤ σ') : FiedlerStull2408C2 A σ x y := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun r => le_trans ?_ (h r)⟩
  have : σ * (r : ℝ) ≤ σ' * r := mul_le_mul_of_nonneg_right hσσ' (Nat.cast_nonneg _)
  linarith

/-- From a pin on a line, the distance map does not lower the Hausdorff dimension of a subset
of the line: on each half-line it is an isometry. -/
theorem dimH_le_pinnedDistanceSet_of_line {L : Set PlanePoint} (hL : IsPlaneAffineLine L)
    {x : PlanePoint} (hx : x ∈ L) {Z : Set PlanePoint} (hZ : Z ⊆ L) :
    dimH Z ≤ dimH (pinnedDistanceSet x Z) := by
  obtain ⟨p, e, he, rfl⟩ := hL
  obtain ⟨t₀, rfl⟩ := hx
  have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  set u : PlanePoint := ‖e‖⁻¹ • e with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  set x₀ : PlanePoint := p + t₀ • e with hx₀
  let g : ℝ → PlanePoint := fun r => x₀ + r • u
  let h : ℝ → PlanePoint := fun r => x₀ - r • u
  have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun a b => by
    have : g a - g b = (a - b) • u := by simp only [g, sub_smul]; abel
    rw [dist_eq_norm, this, norm_smul, hu1, Real.norm_eq_abs, ← Real.dist_eq]; simp
  have hh : LipschitzWith 1 h := LipschitzWith.of_dist_le_mul fun a b => by
    have : h a - h b = (b - a) • u := by simp only [h, sub_smul]; abel
    rw [dist_eq_norm, this, norm_smul, hu1, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]; simp
  have hsub : Z ⊆ g '' pinnedDistanceSet x₀ Z ∪ h '' pinnedDistanceSet x₀ Z := by
    intro y hy
    obtain ⟨t, rfl⟩ := hZ hy
    have hdiff : (p + t • e) - x₀ = ((t - t₀) * ‖e‖) • u := by
      rw [hu, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one, sub_smul, hx₀]; abel
    have hdist : dist x₀ (p + t • e) = |t - t₀| * ‖e‖ := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_mul,
        abs_norm]
    have hmem : dist x₀ (p + t • e) ∈ pinnedDistanceSet x₀ Z := ⟨_, hy, rfl⟩
    rcases le_total t₀ t with h1 | h1
    · left
      refine ⟨_, hmem, ?_⟩
      simp only [g]
      rw [hdist, abs_of_nonneg (by linarith), ← hdiff]
      abel
    · right
      refine ⟨_, hmem, ?_⟩
      simp only [h]
      rw [hdist, abs_of_nonpos (by linarith), neg_mul, neg_smul, sub_neg_eq_add, ← hdiff]
      abel
  calc dimH Z ≤ dimH (g '' pinnedDistanceSet x₀ Z ∪ h '' pinnedDistanceSet x₀ Z) :=
        dimH_mono hsub
    _ = max (dimH (g '' pinnedDistanceSet x₀ Z)) (dimH (h '' pinnedDistanceSet x₀ Z)) :=
        dimH_union _ _
    _ ≤ dimH (pinnedDistanceSet x₀ Z) := max_le (hg.dimH_image_le _) (hh.dimH_image_le _)

/-- **Fiedler–Stull (2408.00889), Theorem 35.** -/
theorem fiedlerStull2408Theorem35 {X Y : Set PlanePoint} (hX : AnalyticSet X)
    (hY : AnalyticSet Y) {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hXσ : ENNReal.ofReal σ < dimH X) (hYσ : ENNReal.ofReal σ < dimH Y)
    (hXD : metricPackingDimension X ≤ ENNReal.ofReal D)
    (hYD : metricPackingDimension Y ≤ ENNReal.ofReal D) :
    ∃ P ⊆ X, ENNReal.ofReal σ ≤ dimH P ∧
      ∀ x ∈ P, ENNReal.ofReal (fs2408Bound σ D) ≤ dimH (pinnedDistanceSet x Y) := by
  have hσD : σ < D := by
    have := (hXσ.trans_le (plane_dimH_le_packing X)).trans_le hXD
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp this).1
  have hbound : ENNReal.ofReal (fs2408Bound σ D) ≤ ENNReal.ofReal σ :=
    ENNReal.ofReal_le_ofReal (fs2408Bound_le_sigma hσ hσ1.le hσD)
  -- the Frostman exponent `s`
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
  have hspos : 0 < s := by exact_mod_cast (show (0 : ℝ) < s by linarith)
  obtain ⟨KX, hKX, hKXc, -, ⟨wX⟩⟩ := exists_compact_frostman_of_analytic hX hspos hsX
  obtain ⟨KY, hKY, hKYc, -, ⟨wY⟩⟩ := exists_compact_frostman_of_analytic hY hspos hsY
  obtain ⟨μ, hμprob, hμX, Cμ, hμ⟩ := wX.exists_probability
  obtain ⟨ν, hνprob, hνY, Cν, hν⟩ := wY.exists_probability
  by_cases hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1
  swap
  · -- both measures live on one line
    push Not at hline
    obtain ⟨L, hL, h1⟩ := hline
    have hμL : μ L = 1 := le_antisymm prob_le_one
      (h1.trans (mul_le_of_le_one_right (zero_le) prob_le_one))
    have hνL : ν L = 1 := le_antisymm prob_le_one
      (h1.trans (mul_le_of_le_one_left (zero_le) prob_le_one))
    have hμP : 0 < μ (L ∩ KX) := by rw [measure_inter_conull hμX, hμL]; norm_num
    have hνP : 0 < ν (L ∩ KY) := by rw [measure_inter_conull hνY, hνL]; norm_num
    refine ⟨L ∩ KX, Set.inter_subset_right.trans hKX,
      hσs'.le.trans (hμ.le_dimH_of_pos hμP), fun x hx => ?_⟩
    calc ENNReal.ofReal (fs2408Bound σ D) ≤ ENNReal.ofReal σ := hbound
      _ ≤ (s : ℝ≥0∞) := hσs'.le
      _ ≤ dimH (L ∩ KY) := hν.le_dimH_of_pos hνP
      _ ≤ dimH (pinnedDistanceSet x (L ∩ KY)) :=
        dimH_le_pinnedDistanceSet_of_line hL hx.1 Set.inter_subset_left
      _ ≤ dimH (pinnedDistanceSet x Y) :=
        dimH_mono (pinnedDistanceSet_mono x (Set.inter_subset_right.trans hKY))
  -- the oracle
  obtain ⟨PX, hPX⟩ := packingAchievingOracle (euclideanPresentation 2) X
  obtain ⟨PY, hPY⟩ := packingAchievingOracle (euclideanPresentation 2) Y
  obtain ⟨Q, hQ⟩ := isCompact_exists_effectivelyCompactIn hKYc
  set A₀ : Set ℕ := oracleJoin (oracleJoin PX PY) Q with hA₀
  set σ' : ℝ := (σ + s) / 2 with hσ'def
  have hσσ' : σ < σ' := by rw [hσ'def]; linarith
  have hσ's : σ' < s := by rw [hσ'def]; linarith
  have hσ'1 : σ' ≤ 1 := by have : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
                           linarith
  obtain ⟨B, hA₀B, P, hPK, hPdim, hP⟩ :=
    fiedlerStull2408_lemma33 hKXc hKYc μ ν hμX hνY hs1 hμ hν hline A₀ (by linarith) hσ's
  have hPXB : charOracle PX ≤ᵀ charOracle B :=
    ((oracle_joins PX PY).trans (oracle_joins _ Q)).trans hA₀B
  have hPYB : charOracle PY ≤ᵀ charOracle B :=
    ((oracle_joins_right PX PY).trans (oracle_joins _ Q)).trans hA₀B
  have hQB : charOracle Q ≤ᵀ charOracle B := (oracle_joins_right _ Q).trans hA₀B
  have hpackX := packingAchievingOracle_stable (euclideanPresentation 2) X PX B hPX hPXB
  have hpackY := packingAchievingOracle_stable (euclideanPresentation 2) Y PY B hPY hPYB
  have hBK : EffectivelyCompactIn 2 B KY := hQ.monoOracle hQB
  refine ⟨P, hPK.trans hKX, hσs'.le.trans hPdim, fun x hx => ?_⟩
  obtain ⟨hxs, y, hyK, hxy, hys, hc2, hc3⟩ := hP x hx
  have hxX : x ∈ X := hKX (hPK hx)
  have hyY : y ∈ Y := hKY hyK
  have hDimx : (staticPointDimensions (euclideanPresentation 2) B x).2 ≤ ENNReal.ofReal D :=
    ((le_iSup₂ (f := fun x (_ : x ∈ X) =>
      (staticPointDimensions (euclideanPresentation 2) B x).2) x hxX).trans hpackX).trans hXD
  have hDimy : (staticPointDimensions (euclideanPresentation 2) B y).2 ≤ ENNReal.ofReal D :=
    ((le_iSup₂ (f := fun x (_ : x ∈ Y) =>
      (staticPointDimensions (euclideanPresentation 2) B x).2) y hyY).trans hpackY).trans hYD
  have hσ's' : ENNReal.ofReal σ' < (s : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hσ's
  have hdimx' : ENNReal.ofReal σ' < (staticPointDimensions (euclideanPresentation 2) B x).1 :=
    hσ's'.trans_le hxs
  have hC4 := fiedlerStull2408_lemma34 B x y hxy hσ hσσ' hσ'1 hdimx' hDimx hc2 hc3
  have hlow := fiedlerStull2408Theorem31 B x y hxy hσ hσ1.le (fiedlerStull2408C2_mono hc2 hσσ'.le)
    hc3 hC4 (hσs'.trans_le hxs) hDimx (hσs'.le.trans hys) hDimy
  have hdist := pinnedDyadicLowerDimension_of_eventual (euclideanPresentation 1)
    (oracleJoin B (pointOracle x)) (euclideanOne (dist x y)) _ hlow
  calc ENNReal.ofReal (fs2408Bound σ D) ≤ _ := hdist
    _ ≤ dimH (pinnedDistanceSet x KY) := by
      rw [pinnedDistanceSet_pointToSet B x KY hBK]
      exact le_iSup_of_le y (le_iSup_of_le hyK le_rfl)
    _ ≤ dimH (pinnedDistanceSet x Y) := dimH_mono (pinnedDistanceSet_mono x hKY)

/-- The bound of Theorem 31 at `D = 2`: `σ(1 - (2 - σ)/(2 + 4σ - 2σ²))`. -/
theorem fs2408Bound_two {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    fs2408Bound σ 2 = σ * (1 - (2 - σ) / (2 + 4 * σ - 2 * σ ^ 2)) := by
  have hσD : σ < 2 := by linarith
  rw [fs2408Bound_closed hσ hσ1 hσD]
  have hα : fs2408Alpha σ 2 = 1 + σ := by
    unfold fs2408Alpha; exact min_eq_right (by linarith)
  rw [hα]
  ring

/-- **Fiedler–Stull (2408.00889), Corollary 36.** -/
theorem fiedlerStull2408Corollary36 {X Y : Set PlanePoint} (hX : AnalyticSet X)
    (hY : AnalyticSet Y) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hXσ : ENNReal.ofReal σ < dimH X) (hYσ : ENNReal.ofReal σ < dimH Y) :
    ∃ P ⊆ X, ENNReal.ofReal σ ≤ dimH P ∧
      ∀ x ∈ P, ENNReal.ofReal (σ * (1 - (2 - σ) / (2 + 4 * σ - 2 * σ ^ 2))) ≤
        dimH (pinnedDistanceSet x Y) := by
  have h2 : ∀ Z : Set PlanePoint, metricPackingDimension Z ≤ ENNReal.ofReal 2 := fun Z => by
    rw [ENNReal.ofReal_ofNat]; exact plane_packing_le_two Z
  rw [← fs2408Bound_two hσ hσ1.le]
  exact fiedlerStull2408Theorem35 hX hY hσ hσ1 hXσ hYσ (h2 X) (h2 Y)

/-! ### Theorem 2 and Corollary 3 -/

/-- One pin from Theorem 35 with `X = Y = E`. -/
theorem fiedlerStull2408Theorem2_sigma {E : Set PlanePoint} (hE : AnalyticSet E) {σ D : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hσE : ENNReal.ofReal σ < dimH E)
    (hED : metricPackingDimension E ≤ ENNReal.ofReal D) :
    ∃ x ∈ E, ENNReal.ofReal (fs2408Bound σ D) ≤ dimH (pinnedDistanceSet x E) := by
  obtain ⟨P, hPE, hPdim, hP⟩ := fiedlerStull2408Theorem35 hE hE hσ hσ1 hσE hσE hED hED
  obtain ⟨x, hx⟩ : P.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [dimH_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hPdim
    linarith
  exact ⟨x, hPE hx, hP x hx⟩

/-- Passing from pins at every `σ < d` to the supremum, along a left limit. -/
theorem fs2408_le_iSup_of_tendsto {E : Set PlanePoint} {d b : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[<] d) (𝓝 b))
    (h : ∀ σ, 0 < σ → σ < d → ∃ x ∈ E, ENNReal.ofReal (f σ) ≤ dimH (pinnedDistanceSet x E)) :
    ENNReal.ofReal b ≤ ⨆ x ∈ E, dimH (pinnedDistanceSet x E) := by
  refine le_of_forall_lt fun c hc => ?_
  have ht : Tendsto (fun σ => ENNReal.ofReal (f σ)) (𝓝[<] d) (𝓝 (ENNReal.ofReal b)) :=
    (ENNReal.continuous_ofReal.tendsto b).comp hf
  have h1 : ∀ᶠ σ in 𝓝[<] d, c < ENNReal.ofReal (f σ) := ht.eventually (lt_mem_nhds hc)
  have h2 : ∀ᶠ σ in 𝓝[<] d, σ ∈ Set.Ioo 0 d := Ioo_mem_nhdsLT hd
  obtain ⟨σ, hc', hσ⟩ := (h1.and h2).exists
  obtain ⟨x, hx, hle⟩ := h σ hσ.1 hσ.2
  exact hc'.trans_le (hle.trans
    (le_iSup₂ (f := fun x (_ : x ∈ E) => dimH (pinnedDistanceSet x E)) x hx))

/-- The bound of Theorem 31 is at least the teal rate `ρ = σ²(D + α - 2σ)/(αD - σ²)`. -/
theorem fs2408_rho_le_bound {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D) :
    σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) / (fs2408Alpha σ D * D - σ ^ 2) ≤ fs2408Bound σ D := by
  obtain ⟨hα, hα2⟩ := fs2408_alpha_bounds hσ1 hσD
  have hαD : 0 < fs2408Alpha σ D * D - σ ^ 2 := by nlinarith
  have hρ : σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) / (fs2408Alpha σ D * D - σ ^ 2) ≤ σ := by
    rw [div_le_iff₀ hαD]
    nlinarith [mul_nonneg hσ.le (mul_nonneg (sub_nonneg.2 hα.le) (sub_nonneg.2 hσD.le))]
  unfold fs2408Bound fs2408Beta
  have := div_le_self (sub_nonneg.2 hρ) (show (1 : ℝ) ≤
    1 + σ - σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) / (fs2408Alpha σ D * D - σ ^ 2) by linarith)
  linarith

/-- Continuity of the bound of Theorem 31 in `σ`. -/
theorem fs2408Bound_continuousAt_sigma {d D : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hdD : d < D) :
    ContinuousAt (fun σ => fs2408Bound σ D) d := by
  obtain ⟨hα, hα2⟩ := fs2408_alpha_bounds hd1 hdD
  have hαD : 0 < fs2408Alpha d D * D - d ^ 2 := by nlinarith
  have hρd : d ^ 2 * (D + fs2408Alpha d D - 2 * d) / (fs2408Alpha d D * D - d ^ 2) ≤ d := by
    rw [div_le_iff₀ hαD]
    nlinarith [mul_nonneg hd.le (mul_nonneg (sub_nonneg.2 hα.le) (sub_nonneg.2 hdD.le))]
  have hαc : Continuous fun σ : ℝ => fs2408Alpha σ D := by
    unfold fs2408Alpha; exact continuous_const.min (continuous_const.add continuous_id)
  have hρc : ContinuousAt (fun σ : ℝ =>
      σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ) / (fs2408Alpha σ D * D - σ ^ 2)) d := by
    refine ContinuousAt.div (f := fun σ : ℝ => σ ^ 2 * (D + fs2408Alpha σ D - 2 * σ))
      (g := fun σ : ℝ => fs2408Alpha σ D * D - σ ^ 2) ?_ ?_ hαD.ne'
    · exact ((continuous_pow 2).mul ((continuous_const.add hαc).sub
        (continuous_const.mul continuous_id))).continuousAt
    · exact ((hαc.mul continuous_const).sub (continuous_pow 2)).continuousAt
  unfold fs2408Bound fs2408Beta
  apply continuousAt_id.sub
  apply (continuousAt_id.sub hρc).div ((continuousAt_const.add continuousAt_id).sub hρc)
  apply ne_of_gt
  show 0 < 1 + d - d ^ 2 * (D + fs2408Alpha d D - 2 * d) / (fs2408Alpha d D * D - d ^ 2)
  linarith

/-- **Fiedler–Stull (2408.00889), Theorem 2**, for `dim_H E = d < D` with `dim_P E ≤ D`:
`sup_{x ∈ E} dim_H Δ_x E ≥ fs2408Bound d D`. -/
theorem fiedlerStull2408Theorem2 {E : Set PlanePoint} (hE : AnalyticSet E) {d D : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hdE : dimH E = ENNReal.ofReal d)
    (hED : metricPackingDimension E ≤ ENNReal.ofReal D) (hdD : d < D) :
    ENNReal.ofReal (fs2408Bound d D) ≤ ⨆ x ∈ E, dimH (pinnedDistanceSet x E) := by
  refine fs2408_le_iSup_of_tendsto hd
    ((fs2408Bound_continuousAt_sigma hd hd1 hdD).tendsto.mono_left nhdsWithin_le_nhds) ?_
  intro σ hσ hσd
  refine fiedlerStull2408Theorem2_sigma hE hσ (by linarith) ?_ hED
  rw [hdE]; exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr hσd

/-- **Fiedler–Stull (2408.00889), Theorem 2**, regular case `dim_P E = dim_H E = d ≤ 1`, where the
printed formula is `0/0`; its limit, and the conclusion, is `sup_{x ∈ E} dim_H Δ_x E ≥ d`. -/
theorem fiedlerStull2408Theorem2_regular {E : Set PlanePoint} (hE : AnalyticSet E) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hdE : dimH E = ENNReal.ofReal d)
    (hED : metricPackingDimension E ≤ ENNReal.ofReal d) :
    ENNReal.ofReal d ≤ ⨆ x ∈ E, dimH (pinnedDistanceSet x E) := by
  have hcont : ContinuousAt (fun σ : ℝ => 2 * σ ^ 2 / (d + σ)) d :=
    ((continuous_const.mul (continuous_pow 2)).continuousAt).div
      (continuous_const.add continuous_id).continuousAt (ne_of_gt (show (0:ℝ) < d + d by linarith))
  have hval : 2 * d ^ 2 / (d + d) = d := by field_simp; ring
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio d))
  rw [hval] at ht
  refine fs2408_le_iSup_of_tendsto hd ht ?_
  intro σ hσ hσd
  obtain ⟨x, hx, hle⟩ := fiedlerStull2408Theorem2_sigma hE hσ (by linarith)
    (by rw [hdE]; exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr hσd) hED
  refine ⟨x, hx, le_trans (ENNReal.ofReal_le_ofReal ?_) hle⟩
  have hρ := fs2408_rho_le_bound hσ (by linarith) hσd
  have hα : fs2408Alpha σ d = d := by unfold fs2408Alpha; exact min_eq_left (by linarith)
  rw [hα] at hρ
  have h1 : d * d - σ ^ 2 ≠ 0 := by nlinarith
  have h2 : d + σ ≠ 0 := by linarith
  have heq : σ ^ 2 * (d + d - 2 * σ) / (d * d - σ ^ 2) = 2 * σ ^ 2 / (d + σ) := by
    rw [div_eq_div_iff h1 h2]; ring
  rw [heq] at hρ
  exact hρ

/-- **Fiedler–Stull (2408.00889), Corollary 3**: for analytic `E` with `dim_H E = d ≤ 1`,
`sup_{x ∈ E} dim_H Δ_x E ≥ d(1 - (2 - d)/(2 + 4d - 2d²))`. -/
theorem fiedlerStull2408Corollary3 {E : Set PlanePoint} (hE : AnalyticSet E) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hdE : dimH E = ENNReal.ofReal d) :
    ENNReal.ofReal (d * (1 - (2 - d) / (2 + 4 * d - 2 * d ^ 2))) ≤
      ⨆ x ∈ E, dimH (pinnedDistanceSet x E) := by
  have hden : 0 < 2 + 4 * d - 2 * d ^ 2 := by nlinarith
  have hcont : ContinuousAt (fun σ : ℝ => σ * (1 - (2 - σ) / (2 + 4 * σ - 2 * σ ^ 2))) d := by
    apply continuousAt_id.mul
    apply continuousAt_const.sub
    refine ContinuousAt.div (f := fun σ : ℝ => 2 - σ)
      (g := fun σ : ℝ => 2 + 4 * σ - 2 * σ ^ 2) (continuousAt_const.sub continuousAt_id) ?_ hden.ne'
    exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_pow 2))).continuousAt
  refine fs2408_le_iSup_of_tendsto hd (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  intro σ hσ hσd
  have h2 : metricPackingDimension E ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]; exact plane_packing_le_two E
  rw [← fs2408Bound_two hσ (by linarith)]
  exact fiedlerStull2408Theorem2_sigma hE hσ (by linarith)
    (by rw [hdE]; exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr hσd) h2

end

end Kolmogorov.PointToSet
