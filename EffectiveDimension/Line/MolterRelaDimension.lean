/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.MolterRelaDyadicCovers
import EffectiveDimension.Line.MolterRelaScaleBudget
import EffectiveDimension.Line.FurstenbergDimension

/-!
# The combinatorial lower bound for generalized Furstenberg sets

Molter and Rela, *Furstenberg sets for a fractal set of directions*,
arXiv:1009.0481, Corollary 4.4. This is the first term in Theorem 11 of
Lutz and Stull, *Bounding the dimension of points on a line*,
arXiv:1612.00143v3. The second term follows from their Theorem 12.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

private theorem molterRela_dyadic_power (t : ℝ) (r : ℕ) :
    dyadicRadius r ^ t = (((2 : ℝ)⁻¹) ^ t) ^ r := by
  have hbase : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  change (((2 : ℝ)⁻¹) ^ r) ^ t = _
  rw [← Real.rpow_natCast_mul hbase, mul_comm, Real.rpow_mul_natCast hbase]

private theorem molterRela_dyadic_power_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun r : ℕ => dyadicRadius r ^ t) atTop (𝓝 0) := by
  have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ t := by positivity
  have hlt : ((2 : ℝ)⁻¹) ^ t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ht
  simp_rw [molterRela_dyadic_power]
  exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hp])

private theorem molterRela_dyadic_cost (q : ℝ) (r : ℕ) :
    (ENNReal.ofReal (dyadicRadius r)) ^ q = (2 : ℝ≥0∞) ^ (-q * r) := by
  change (ENNReal.ofReal (((2 : ℝ)⁻¹) ^ r)) ^ q = _
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), htwo,
    ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul]
  congr 1
  ring

private theorem molterRela_stage_geometry
    (a b q ε : ℝ) (ha : 0 < a) (hε : 0 < ε ∧ ε < 1)
    (hExponent : 2 * q ≤ (1 - ε) * (2 * a + b)) :
    ∀ᶠ r : ℕ in atTop,
      2 * dyadicRadius r ≤ dyadicRadius r ^ ε ∧
      2 ≤ (dyadicRadius r ^ ε / dyadicRadius r) ^ a ∧
      (dyadicRadius r / dyadicRadius r ^ ε) ^ (2 * a + b) ≤ dyadicRadius r ^ (2 * q) := by
  have hOne : 0 < 1 - ε := sub_pos.mpr hε.2
  have ht₁ := (molterRela_dyadic_power_tendsto (1 - ε) hOne).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  have ht₂ := (molterRela_dyadic_power_tendsto ((1 - ε) * a) (mul_pos hOne ha)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ht₁, ht₂] with r h₁ h₂
  let d := dyadicRadius r
  have hd : 0 < d := dyadicRadius_pos r
  have hdle : d ≤ 1 := by
    change ((2 : ℝ)⁻¹) ^ r ≤ 1
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hp : 0 < d ^ ε := Real.rpow_pos_of_pos hd ε
  have hratio : d / d ^ ε = d ^ (1 - ε) := by
    rw [Real.rpow_sub hd, Real.rpow_one]
  have hscale : (d / d ^ ε) ^ a = d ^ ((1 - ε) * a) := by
    rw [hratio, ← Real.rpow_mul hd.le]
  have hinv : (d ^ ε / d) ^ a = ((d / d ^ ε) ^ a)⁻¹ := by
    rw [← Real.inv_rpow (div_nonneg hd.le hp.le), inv_div]
  have hsep : 2 * d ≤ d ^ ε := by
    have h₁' : d / d ^ ε ≤ 1 / 2 := by rw [hratio]; exact h₁.le
    have h := (div_le_iff₀ hp).mp h₁'
    linarith only [h]
  have hpair : 2 ≤ (d ^ ε / d) ^ a := by
    rw [hinv]
    have h₂' : (d / d ^ ε) ^ a ≤ 1 / 2 := by rw [hscale]; exact h₂.le
    rw [← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (div_pos hd hp) a)).mpr
    linarith only [h₂']
  refine ⟨hsep, hpair, ?_⟩
  change (d / d ^ ε) ^ (2 * a + b) ≤ d ^ (2 * q)
  rw [hratio, ← Real.rpow_mul hd.le]
  exact Real.rpow_le_rpow_of_exponent_ge hd hdle hExponent

private theorem molterRela_stage_content_tail
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (c : ℝ≥0∞) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop,
      (∑' k : ℕ, 2 * (ENNReal.ofReal (2 * dyadicRadius (k + M) ^ ε)) ^ a) < c := by
  let θ : ℝ := ((2 : ℝ)⁻¹) ^ (ε * a)
  let P := ENNReal.ofReal θ
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hP : P < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) (mul_pos hε ha))
  let H : ℝ≥0∞ := 2 * (2 : ℝ≥0∞) ^ a
  have hWeight (r : ℕ) : 2 * (ENNReal.ofReal (2 * dyadicRadius r ^ ε)) ^ a = H * P ^ r := by
    have hpow : 0 ≤ dyadicRadius r ^ ε := Real.rpow_nonneg (dyadicRadius_pos r).le ε
    have hTwo : 0 ≤ 2 * dyadicRadius r ^ ε := mul_nonneg (by norm_num) hpow
    have he : (2 * dyadicRadius r ^ ε) ^ a = (2 : ℝ) ^ a * θ ^ r := by
      rw [Real.mul_rpow (by norm_num) hpow, ← Real.rpow_mul (dyadicRadius_pos r).le,
        molterRela_dyadic_power]
    rw [ENNReal.ofReal_rpow_of_nonneg hTwo ha.le, he,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ a),
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hθ]
    exact (mul_assoc _ _ _).symm
  have hSeries : (∑' k : ℕ, P ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hP)
  have hH : H < ⊤ := by
    dsimp only [H]
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.rpow_lt_top_of_nonneg ha.le (by norm_num))
  have ht : Tendsto (fun M : ℕ => (H * ∑' k : ℕ, P ^ k) * P ^ M) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hP) (Or.inr (ENNReal.mul_lt_top hH hSeries).ne)
  filter_upwards [ht.eventually_lt_const hc] with M hM
  calc
    _ = ∑' k : ℕ, H * P ^ (k + M) := tsum_congr (fun k => hWeight (k + M))
    _ = (H * ∑' k : ℕ, P ^ k) * P ^ M := by
      simp only [pow_add, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ < c := hM

private theorem molterRela_dimH_shifted_cost
    (E J : Set PlanePoint) (base : PlanePoint → PlanePoint) (a b : ℝ≥0)
    (ha : 0 < a) (hb : 0 < b) (q : ℝ) (hq : 0 < q)
    (hTarget : 2 * q < 2 * (a : ℝ) + b) (hE : dimH E < ENNReal.ofReal q)
    (hJ : (b : ℝ≥0∞) < dimH J) (hUnit : ∀ e ∈ J, ‖e‖ = 1)
    (hFiber : ∀ e ∈ J, (a : ℝ≥0∞) < dimH (E ∩ lineCarrier (base e) e)) : False := by
  borelize PlanePoint
  let μ := molterRelaHausdorffContent PlanePoint a
  let ν := molterRelaHausdorffContent PlanePoint b
  let X (e : PlanePoint) := E ∩ lineCarrier (base e) e
  obtain ⟨c, hc, _, J', hJ'sub, hJ'pos, hF⟩ := molterRela_uniform_fiber_content μ ν J X
    (molterRelaHausdorffContent_pos_of_dimH_lt b hb J hJ)
    (fun e he => molterRelaHausdorffContent_pos_of_dimH_lt a ha (X e) (hFiber e he))
  let T : ℝ := 2 * (a : ℝ) + b
  have hT : 0 < T := by dsimp only [T]; positivity
  let ε : ℝ := (T - 2 * q) / (2 * T)
  have hεpos : 0 < ε := div_pos (sub_pos.mpr hTarget) (by positivity)
  have hεmul : ε * T = (T - 2 * q) / 2 := by
    dsimp only [ε]
    field_simp [hT.ne']
  have hεlt : ε < 1 := by
    apply lt_of_mul_lt_mul_right _ hT.le
    linarith only [hεmul, hT, hq]
  have hExponent : 2 * q ≤ (1 - ε) * T := by
    rw [sub_mul, one_mul, hεmul]
    linarith only [hTarget]
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((molterRela_stage_geometry a b q ε ha ⟨hεpos, hεlt⟩ hExponent).and
      (molterRela_stage_content_tail a ε ha hεpos c hc))
  let K : ℝ := 8 * (16 : ℝ) ^ (b : ℝ)
  let u : ℝ≥0∞ := min 1 (ν J')
  have hu : 0 < u := lt_min (by norm_num) hJ'pos
  have huFin : u ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_left _ _)
  let η : ℝ := min 1 (u.toReal / (2 * (K + 1)))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have huet : 0 < u.toReal := ENNReal.toReal_pos hu.ne' huFin
  have hη : 0 < η := lt_min (by norm_num) (div_pos huet (by positivity))
  have hηle : η ≤ 1 := min_le_left _ _
  have hSmallCost : ENNReal.ofReal K * ENNReal.ofReal η ^ 2 < ν J' := by
    have hbound : η * (2 * (K + 1)) ≤ u.toReal :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hsq : η ^ 2 ≤ η := by nlinarith only [mul_le_mul_of_nonneg_left hηle hη.le]
    have hpay := mul_le_mul_of_nonneg_left hsq hK
    have hcost : K * η ^ 2 < u.toReal := by nlinarith only [hbound, hpay, hη, hK]
    calc
      _ = ENNReal.ofReal (K * η ^ 2) := by rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow hη.le]
      _ < ENNReal.ofReal u.toReal := (ENNReal.ofReal_lt_ofReal_iff huet).mpr hcost
      _ ≤ ν J' := by rw [ENNReal.ofReal_toReal huFin]; exact min_le_right _ _
  obtain ⟨C, hEmpty, hCover, hCost⟩ := molterRela_small_dyadic_cover_by_scale E q hE M η hη
  let V (k : ℕ) : Set PlanePoint :=
    ⋃ i ∈ C (k + M), Metric.ball ((euclideanPresentation 2).ι i) (dyadicRadius (k + M))
  let vol (k : ℕ) : ℝ≥0∞ :=
    ((C (k + M)).card : ℝ≥0∞) * (ENNReal.ofReal (dyadicRadius (k + M))) ^ q
  let g (k : ℕ) : ℝ≥0∞ := 2 * (ENNReal.ofReal (2 * dyadicRadius (k + M) ^ ε)) ^ (a : ℝ)
  let Jk (k : ℕ) : Set PlanePoint := {e ∈ J' | g k < μ (X e ∩ V k)}
  have hEcover : E ⊆ ⋃ k, V k := by
    intro x hx
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hCover hx)
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hr
    have hrM : M ≤ r := by
      by_contra hrM
      rw [hEmpty r (lt_of_not_ge hrM)] at hi
      simp at hi
    refine Set.mem_iUnion.mpr ⟨r - M, ?_⟩
    dsimp only [V]
    rw [Nat.sub_add_cancel hrM]
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  have hJcover : J' ⊆ ⋃ k, Jk k := by
    intro e he
    by_contra hmiss
    have hsmall (k : ℕ) : μ (X e ∩ V k) ≤ g k := by
      apply le_of_not_gt
      exact fun hbig => hmiss (Set.mem_iUnion.mpr ⟨k, he, hbig⟩)
    have hXcover : X e ⊆ ⋃ k, X e ∩ V k := by
      intro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hEcover hx.1)
      exact Set.mem_iUnion.mpr ⟨k, hx, hk⟩
    have h := (measure_mono (μ := μ) hXcover).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hsmall))
    exact (not_lt_of_ge ((hF e he).trans h)) (hM M le_rfl).2
  have hJk (k : ℕ) : ν (Jk k) ≤ ENNReal.ofReal K * (vol k) ^ 2 := by
    have hUnit' (e : PlanePoint) (he : e ∈ Jk k) : ‖e‖ = 1 := hUnit e (hJ'sub he.1)
    have hTot : TotallyBounded (Jk k) :=
      (isCompact_sphere (0 : PlanePoint) 1).totallyBounded.subset (by
        intro e he
        rw [Metric.mem_sphere, dist_zero_right]
        exact hUnit' e he)
    obtain ⟨hsep, hRatio, hPower⟩ := (hM (k + M) (Nat.le_add_left M k)).1
    exact molterRela_singleScale_directionContent (Jk k) hTot (C (k + M)) base
      (fun e => X e ∩ V k) (euclideanPresentation 2).ι a b q _ _ a.coe_nonneg b.coe_nonneg hq.le
      (dyadicRadius_pos _) hsep hUnit'
      (fun _ _ _ hx => hx.1.2) (fun _ _ _ hx => hx.2) (fun _ he => he.2) hRatio hPower
  have hsum : (∑' k, vol k) < ENNReal.ofReal η := by
    simp_rw [vol, molterRela_dyadic_cost q]
    exact (ENNReal.tsum_comp_le_tsum_of_injective
      (show Function.Injective (fun k : ℕ => k + M) from fun _ _ h => Nat.add_right_cancel h)
      (fun r => ((C r).card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (-q * r))).trans_lt hCost
  have hsumSq : (∑' k, vol k ^ 2) ≤ ENNReal.ofReal η ^ 2 := by
    calc
      _ ≤ ∑' k, ENNReal.ofReal η * vol k := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [pow_two]
        exact mul_le_mul' ((ENNReal.le_tsum k).trans hsum.le) le_rfl
      _ ≤ _ := by rw [ENNReal.tsum_mul_left, pow_two]; exact mul_le_mul' le_rfl hsum.le
  have h := (measure_mono (μ := ν) hJcover).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hJk))
  rw [ENNReal.tsum_mul_left] at h
  exact (not_lt_of_ge (h.trans (mul_le_mul' le_rfl hsumSq))) hSmallCost

/-- A generalized Furstenberg set has Hausdorff dimension at least
`α + β / 2`. Molter–Rela, arXiv:1009.0481, Corollary 4.4. -/
theorem generalizedFurstenberg_dimH_lower_add_half
    (E : Set PlanePoint) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hF : IsGeneralizedFurstenberg α β E) :
    ENNReal.ofReal (α + β / 2) ≤ dimH E := by
  classical
  by_contra hDim
  have hnotTop : dimH E ≠ ⊤ := ne_of_lt ((lt_of_not_ge hDim).trans ENNReal.ofReal_lt_top)
  have hStrict : (dimH E).toReal < α + β / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hnotTop).mp (lt_of_not_ge hDim)
  let q := ((dimH E).toReal + α + β / 2) / 2
  have hq : 0 < q := by
    dsimp only [q]
    linarith only [hα, hβ, ENNReal.toReal_nonneg (a := dimH E)]
  have hqE : dimH E < ENNReal.ofReal q :=
    (ENNReal.lt_ofReal_iff_toReal_lt hnotTop).mpr (by dsimp only [q]; linarith only [hStrict])
  have hGap : 0 < α + β / 2 - q := by dsimp only [q]; linarith only [hStrict]
  let σ := min (α / 2) (min (β / 2) ((α + β / 2 - q) / 4))
  have hσ : 0 < σ := lt_min (half_pos hα) (lt_min (half_pos hβ) (by positivity))
  have hσα : σ ≤ α / 2 := min_le_left _ _
  have hσβ : σ ≤ β / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσgap : σ ≤ (α + β / 2 - q) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let a := Real.toNNReal (α - σ)
  let b := Real.toNNReal (β - σ)
  have haVal : (a : ℝ) = α - σ := Real.coe_toNNReal _ (by linarith only [hα, hσα])
  have hbVal : (b : ℝ) = β - σ := Real.coe_toNNReal _ (by linarith only [hβ, hσβ])
  have ha : 0 < a := by
    change (0 : ℝ) < (a : ℝ)
    rw [haVal]
    linarith only [hα, hσα]
  have hb : 0 < b := by
    change (0 : ℝ) < (b : ℝ)
    rw [hbVal]
    linarith only [hβ, hσβ]
  have haStrict : (a : ℝ≥0∞) < ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_coe_nnreal, haVal]
    exact (ENNReal.ofReal_lt_ofReal_iff hα).mpr (by linarith only [hσ])
  have hbStrict : (b : ℝ≥0∞) < ENNReal.ofReal β := by
    rw [← ENNReal.ofReal_coe_nnreal, hbVal]
    exact (ENNReal.ofReal_lt_ofReal_iff hβ).mpr (by linarith only [hσ])
  have hTarget : 2 * q < 2 * (a : ℝ) + b := by
    rw [haVal, hbVal]
    linarith only [hGap, hσgap]
  obtain ⟨J, hUnit, hDJ, hSections⟩ := hF
  let base (e : PlanePoint) : PlanePoint := if h : e ∈ J then (hSections e h).choose else 0
  have hFiber (e : PlanePoint) (he : e ∈ J) :
      (a : ℝ≥0∞) < dimH (E ∩ lineCarrier (base e) e) := by
    exact haStrict.trans_le (by simpa only [base, dite_eq_left he] using (hSections e he).choose_spec)
  exact molterRela_dimH_shifted_cost E J base a b ha hb q hq hTarget hqE
    (hbStrict.trans_le hDJ) hUnit hFiber

/-- The full cited generalized Furstenberg lower bound in Lutz–Stull,
arXiv:1612.00143v3, Theorem 11, from Molter–Rela, arXiv:1009.0481. -/
theorem lutzStull1612_theorem11
    (E : Set PlanePoint) (α β : ℝ) (hα : 0 < α ∧ α ≤ 1) (hβ : 0 < β ∧ β ≤ 1)
    (hF : IsGeneralizedFurstenberg α β E) :
    ENNReal.ofReal (α + max (β / 2) (α + β - 1)) ≤ dimH E := by
  rcases le_total (β / 2) (α + β - 1) with hl | hr
  · rw [max_eq_right hl]
    have hMin : α + β - 1 ≤ min β α :=
      le_min (by linarith only [hα.2]) (by linarith only [hβ.2])
    exact (ENNReal.ofReal_le_ofReal (add_le_add (le_rfl : α ≤ α) hMin)).trans
      (generalizedFurstenberg_dimH_lower E α β hα hβ hF)
  · rw [max_eq_left hr]
    exact generalizedFurstenberg_dimH_lower_add_half E α β hα.1 hβ.1 hF

end Kolmogorov.PointToSet
