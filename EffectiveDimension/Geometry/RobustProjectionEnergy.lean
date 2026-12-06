/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.CellProjectionContinuity
import EffectiveDimension.Distance.KaufmanEnergy

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: energies of cell measures

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2, first step.
For a cell set `E ⊆ ℝ²` with the non-concentration `|E ∩ B(x,r)| ≤ C r^β |E|` (`x ∈ E`, `r ≥ δ`, `β ≤ 2`) the
normalised Lebesgue measure `μ_E` satisfies `μ_E(B(x,r)) ≤ 4C r^β` for all `r > 0`: below `δ` one uses
`|E| ≥ δ^{2−β}/C` (a ball of radius `δ` about a point of `E` contains an open square of `E`). Hence
`I_s(μ_E) ≤ 1 + 4C c(s,β)` for `s < β` (Lemma 2.6), and Kaufman (Theorem 2.9) with Markov bounds the
`ν`-measure of the energy-bad directions.

Also: monotonicity and homogeneity of the energy in the measure, and its behaviour under `x ↦ a x`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

/-- The normalised Lebesgue measure on a cell set. -/
noncomputable def cellMeasure (δ : ℝ) (P : Finset (ℤ × ℤ)) : Measure (ℝ × ℝ) :=
  (volume (cellUnion2 δ P))⁻¹ • volume.restrict (cellUnion2 δ P)

theorem volume_cellUnion2_pos (hδ : 0 < δ) {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) :
    volume (cellUnion2 δ P) ≠ 0 := by
  rw [volume_cellUnion2 hδ]
  have : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem cellMeasure_apply (δ : ℝ) (P : Finset (ℤ × ℤ)) (s : Set (ℝ × ℝ)) :
    cellMeasure δ P s = (volume (cellUnion2 δ P))⁻¹ * volume (s ∩ cellUnion2 δ P) := by
  rw [cellMeasure, Measure.smul_apply, Measure.restrict_apply' (measurableSet_cellUnion2 δ P),
    smul_eq_mul]

theorem isProbabilityMeasure_cellMeasure' (hδ : 0 < δ) {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) :
    IsProbabilityMeasure (cellMeasure δ P) := by
  constructor
  rw [cellMeasure_apply, univ_inter]
  exact ENNReal.inv_mul_cancel (volume_cellUnion2_pos hδ hP)
    (isCompact_cellUnion2 δ P).measure_lt_top.ne

theorem cellMeasure_compl (δ : ℝ) (P : Finset (ℤ × ℤ)) : cellMeasure δ P (cellUnion2 δ P)ᶜ = 0 := by
  rw [cellMeasure_apply, compl_inter_self, measure_empty, mul_zero]

/-- A sub-cell set has density at most `|P|/|Q|` against `μ_P`. -/
theorem cellMeasure_le_smul (hδ : 0 < δ) {P Q : Finset (ℤ × ℤ)} (hQP : Q ⊆ P) (hQ : Q.Nonempty) :
    cellMeasure δ Q ≤ ENNReal.ofReal (P.card / Q.card) • cellMeasure δ P := by
  rw [Measure.le_iff]
  intro s _
  rw [Measure.smul_apply, cellMeasure_apply, cellMeasure_apply, smul_eq_mul, volume_cellUnion2 hδ,
    volume_cellUnion2 hδ]
  have hq : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hp : (0 : ℝ) < P.card := by exact_mod_cast (hQ.mono hQP).card_pos
  have hmono : volume (s ∩ cellUnion2 δ Q) ≤ volume (s ∩ cellUnion2 δ P) :=
    measure_mono (inter_subset_inter_right _ (cellUnion2_mono hQP))
  have hc : ENNReal.ofReal (P.card / Q.card) * (ENNReal.ofReal (δ ^ 2 * P.card))⁻¹ =
      (ENNReal.ofReal (δ ^ 2 * Q.card))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [← mul_assoc, hc]
  gcongr

/-- A ball of radius `δ` about a point of a cell set contains an open square of the set. -/
theorem sq_le_volume_inter_ball (hδ : 0 ≤ δ) {P : Finset (ℤ × ℤ)} {x : ℝ × ℝ}
    (hx : x ∈ cellUnion2 δ P) : ENNReal.ofReal (δ ^ 2) ≤ volume (cellUnion2 δ P ∩ ball x δ) := by
  obtain ⟨a, ha, hxa⟩ := mem_cellUnion2.1 hx
  simp only [cell2, cellIcc, mem_prod, mem_Icc] at hxa
  have hsub : Ioo ((a.1 : ℝ) * δ) ((a.1 + 1) * δ) ×ˢ Ioo ((a.2 : ℝ) * δ) ((a.2 + 1) * δ) ⊆
      cellUnion2 δ P ∩ ball x δ := by
    rintro ⟨y₁, y₂⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨mem_cellUnion2.2 ⟨a, ha, ⟨h1.le, h2.le⟩, h3.le, h4.le⟩, ?_⟩
    rw [← ball_prod_same]
    refine ⟨?_, ?_⟩ <;> rw [mem_ball, Real.dist_eq, abs_lt] <;> constructor <;> linarith
  calc ENNReal.ofReal (δ ^ 2) = volume (Ioo ((a.1 : ℝ) * δ) ((a.1 + 1) * δ) ×ˢ
        Ioo ((a.2 : ℝ) * δ) ((a.2 + 1) * δ)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by nlinarith)]
        congr 1; ring
    _ ≤ _ := measure_mono hsub

/-- **Frostman bound for `μ_E`** at all scales. -/
theorem cellMeasure_ball_le (hδ : 0 < δ) {β C : ℝ} (hβ2 : β ≤ 2) (hC : 0 ≤ C)
    {P : Finset (ℤ × ℤ)}
    (hE : ∀ x ∈ cellUnion2 δ P, ∀ r : ℝ, δ ≤ r →
      volume (cellUnion2 δ P ∩ ball x r) ≤ ENNReal.ofReal (C * r ^ β) * volume (cellUnion2 δ P))
    {x : ℝ × ℝ} (hx : x ∈ cellUnion2 δ P) {r : ℝ} (hr : 0 < r) :
    cellMeasure δ P (ball x r) ≤ ENNReal.ofReal (4 * C * r ^ β) := by
  have hP : P.Nonempty := by
    obtain ⟨a, ha, -⟩ := mem_cellUnion2.1 hx; exact ⟨a, ha⟩
  set e : ℝ := δ ^ 2 * P.card
  have he : 0 < e := by
    have : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
    positivity
  have hvol : volume (cellUnion2 δ P) = ENNReal.ofReal e := volume_cellUnion2 hδ P
  -- `δ² ≤ C δ^β e`
  have hlow : δ ^ 2 ≤ C * δ ^ β * e := by
    have h1 := (sq_le_volume_inter_ball hδ.le hx).trans (hE x hx δ le_rfl)
    rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  rw [cellMeasure_apply, hvol, inter_comm]
  rcases le_or_gt δ r with hδr | hrδ
  · have h := hE x hx r hδr
    rw [hvol] at h
    calc (ENNReal.ofReal e)⁻¹ * volume (cellUnion2 δ P ∩ ball x r)
        ≤ (ENNReal.ofReal e)⁻¹ * (ENNReal.ofReal (C * r ^ β) * ENNReal.ofReal e) := by gcongr
      _ = ENNReal.ofReal (C * r ^ β) := by
        rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 he).ne'
          ENNReal.ofReal_ne_top, mul_one]
      _ ≤ ENNReal.ofReal (4 * C * r ^ β) := by
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ C * r ^ β := by positivity
        nlinarith
  · have hball : volume (cellUnion2 δ P ∩ ball x r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
      refine (measure_mono inter_subset_right).trans (le_of_eq ?_)
      rw [← ball_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball,
        Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have key : 4 * r ^ 2 ≤ 4 * C * r ^ β * e := by
      -- `r² = r^β r^{2−β} ≤ r^β δ^{2−β}` and `δ^{2−β} δ^β = δ² ≤ C δ^β e`
      have h1 : r ^ 2 = r ^ β * r ^ (2 - β) := by
        rw [← Real.rpow_add hr, add_sub_cancel, Real.rpow_two]
      have h2 : r ^ (2 - β) ≤ δ ^ (2 - β) :=
        Real.rpow_le_rpow hr.le hrδ.le (by linarith)
      have h3 : δ ^ (2 - β) * δ ^ β = δ ^ 2 := by
        rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_two]
      have hδβ : 0 < δ ^ β := Real.rpow_pos_of_pos hδ β
      have h4 : δ ^ (2 - β) ≤ C * e := by
        have : δ ^ (2 - β) * δ ^ β ≤ C * e * δ ^ β := by rw [h3]; linarith
        exact le_of_mul_le_mul_right this hδβ
      have hrβ : 0 ≤ r ^ β := Real.rpow_nonneg hr.le β
      calc 4 * r ^ 2 = 4 * (r ^ β * r ^ (2 - β)) := by rw [h1]
        _ ≤ 4 * (r ^ β * (C * e)) := by gcongr; exact h2.trans h4
        _ = 4 * C * r ^ β * e := by ring
    calc (ENNReal.ofReal e)⁻¹ * volume (cellUnion2 δ P ∩ ball x r)
        ≤ (ENNReal.ofReal e)⁻¹ * ENNReal.ofReal (4 * C * r ^ β * e) := by
          gcongr; exact hball.trans (ENNReal.ofReal_le_ofReal key)
      _ = ENNReal.ofReal (4 * C * r ^ β) := by
        rw [ENNReal.ofReal_mul' he.le, mul_comm, mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 he).ne' ENNReal.ofReal_ne_top, mul_one]

/-- **Energy of `μ_E`** (Lemma 2.6). -/
theorem metricEnergy_cellMeasure_le (hδ : 0 < δ) {β C s : ℝ} (hβ2 : β ≤ 2) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hsβ : s < β) {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hE : ∀ x ∈ cellUnion2 δ P, ∀ r : ℝ, δ ≤ r →
      volume (cellUnion2 δ P ∩ ball x r) ≤ ENNReal.ofReal (C * r ^ β) * volume (cellUnion2 δ P)) :
    metricEnergy (cellMeasure δ P) s ≤ 1 + ENNReal.ofReal (4 * C) * energyConst s β := by
  have := isProbabilityMeasure_cellMeasure' hδ hP
  have hae : ∀ᵐ x ∂(cellMeasure δ P), x ∈ cellUnion2 δ P := by
    rw [ae_iff]; exact cellMeasure_compl δ P
  exact metricEnergy_le_of_prob (by positivity) hs hsβ (hae.mono fun x hx r hr =>
    (cellMeasure_ball_le hδ hβ2 hC hE hx hr).trans_eq (by ring_nf))

/-! ### Energy: monotonicity, homogeneity, scaling -/

section Energy

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]

theorem metricEnergy_mono {μ ν : Measure α} (h : μ ≤ ν) (t : ℝ) :
    metricEnergy μ t ≤ metricEnergy ν t := by
  unfold metricEnergy
  calc ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-t) ∂μ ∂μ
      ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-t) ∂ν ∂μ :=
        lintegral_mono fun x => lintegral_mono' h le_rfl
    _ ≤ _ := lintegral_mono' h le_rfl

theorem metricEnergy_smul {c : ℝ≥0∞} (hc : c ≠ ⊤) (μ : Measure α) (t : ℝ) :
    metricEnergy (c • μ) t = c ^ 2 * metricEnergy μ t := by
  unfold metricEnergy
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hc, ← mul_assoc, sq]

/-- Pushing forward by `x ↦ a x` multiplies the `t`-energy by `|a|^{−t}`. -/
theorem metricEnergy_map_mul_le (μ : Measure ℝ) [SFinite μ] {a : ℝ} (ha : a ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    metricEnergy (μ.map (fun x => a * x)) t ≤ ENNReal.ofReal |a| ^ (-t) * metricEnergy μ t := by
  have hm : Measurable fun x : ℝ => a * x := measurable_const_mul a
  unfold metricEnergy
  have hpt : ∀ x y : ℝ, (ENNReal.ofReal (dist (a * x) (a * y))) ^ (-t) ≤
      ENNReal.ofReal |a| ^ (-t) * (ENNReal.ofReal (dist x y)) ^ (-t) := by
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h | h
    · rw [← h, ENNReal.ofReal_zero, mul_zero]
      rcases eq_or_lt_of_le ht with h0 | h0
      · simp [← h0]
      · rw [ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top]
        exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (abs_pos.2 ha)) ENNReal.ofReal_ne_top).ne'
    · rw [ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.2 ha)).ne'
        (ENNReal.ofReal_pos.2 h).ne']
  calc ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-t) ∂μ.map (fun x => a * x) ∂μ.map (fun x => a * x)
      = ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (dist (a * x) (a * y))) ^ (-t) ∂μ ∂μ := by
        rw [lintegral_map' _ hm.aemeasurable]
        · congr 1; ext x
          rw [lintegral_map' _ hm.aemeasurable]
          exact (((Measurable.dist measurable_const measurable_id).ennreal_ofReal.pow_const
            (-t))).aemeasurable
        · exact (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
            (ENNReal.ofReal (dist p.1 p.2)) ^ (-t))
            ((measurable_fst.dist measurable_snd).ennreal_ofReal.pow_const _)).aemeasurable
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal |a| ^ (-t) * (ENNReal.ofReal (dist x y)) ^ (-t) ∂μ ∂μ :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ENNReal.ofReal |a| ^ (-t) * ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-t) ∂μ ∂μ := by
        have hne : ENNReal.ofReal |a| ^ (-t) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.2 ha)).ne' ENNReal.ofReal_ne_top
        simp_rw [lintegral_const_mul' _ _ hne]

end Energy

/-- The energy of the projections, as a function of the direction, is measurable. -/
theorem measurable_metricEnergy_map (μ : Measure (ℝ × ℝ)) [SFinite μ] (κ : ℝ) :
    Measurable fun t => metricEnergy (μ.map (bourgainProj t)) κ := by
  set k : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    (ENNReal.ofReal (dist (bourgainProj p.1 p.2.1) (bourgainProj p.1 p.2.2))) ^ (-κ) with hk
  have h : Measurable k := measurable_proj_kernel κ
  have h0 : Measurable fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => k (q.1.1, q.1.2, q.2) :=
    h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h1 : Measurable fun q : ℝ × (ℝ × ℝ) => ∫⁻ w, k (q.1, q.2, w) ∂μ :=
    h0.lintegral_prod_right'
  have h2 : Measurable fun t : ℝ => ∫⁻ z, ∫⁻ w, k (t, z, w) ∂μ ∂μ :=
    h1.lintegral_prod_right'
  convert h2 using 2 with t
  exact metricEnergy_map_bourgainProj μ t κ

/-- **Kaufman and Markov**: the directions with large projected energy have small measure. -/
theorem measure_energyBad_le {ν : Measure ℝ} [SFinite ν] {κ α C : ℝ} (hκ : 0 < κ) (hκα : κ < α)
    (hC : 0 ≤ C) (hν : ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ α))
    (hνI : ν (Icc (-1) 1)ᶜ = 0) (μ : Measure (ℝ × ℝ)) [SFinite μ] {T : ℝ≥0∞} (hT : T ≠ 0)
    (hT' : T ≠ ⊤) :
    ν {t | T ≤ metricEnergy (μ.map (bourgainProj t)) κ} ≤
      kaufmanConst ν κ α C * metricEnergy μ κ / T :=
  (meas_ge_le_lintegral_div (measurable_metricEnergy_map μ κ).aemeasurable hT hT').trans
    (ENNReal.div_le_div_right (lintegral_metricEnergy_map_le hκ hκα hC hν hνI μ) _)

/-- Projected energy of a sub-cell set. -/
theorem metricEnergy_map_cellMeasure_le (hδ : 0 < δ) {P Q : Finset (ℤ × ℤ)} (hQP : Q ⊆ P)
    (hQ : Q.Nonempty) (t s : ℝ) :
    metricEnergy ((cellMeasure δ Q).map (bourgainProj t)) s ≤
      ENNReal.ofReal (P.card / Q.card) ^ 2 *
        metricEnergy ((cellMeasure δ P).map (bourgainProj t)) s := by
  have hm := (continuous_bourgainProj t).measurable
  calc metricEnergy ((cellMeasure δ Q).map (bourgainProj t)) s
      ≤ metricEnergy ((ENNReal.ofReal (P.card / Q.card) • cellMeasure δ P).map (bourgainProj t)) s :=
        metricEnergy_mono (Measure.map_mono (cellMeasure_le_smul hδ hQP hQ) hm) s
    _ = _ := by
      rw [Measure.map_smul, metricEnergy_smul ENNReal.ofReal_ne_top]
      exact hm.aemeasurable


end Kolmogorov.PointToSet
