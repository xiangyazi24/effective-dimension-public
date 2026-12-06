/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp36CoarseTubes

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

/-- Thin tubes in the radial-projection sense of Definition 3.5 of
Orponen–Shmerkin, as used in Proposition 3.6. The balls on the unit
circle are in the metric inherited from the direction plane. -/
def OSRadialThin (μ ν : Measure PlanePoint) (σ K c : ℝ) : Prop :=
  ∃ G : Set (PlanePoint × PlanePoint), MeasurableSet G ∧
    ENNReal.ofReal c ≤ μ.prod ν G ∧
    ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ν ({y | y ≠ x ∧ pinnedRadialDirection x y ∈ ball e r} ∩
        Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (K * r ^ σ)

/-- Proposition 3.6 of Orponen–Shmerkin: pin-axis thin tubes imply the
radial version on the unit disc, with the fixed factor `2^σ`. -/
theorem os36_radial_of_thin {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {σ K c : ℝ}
    (hμ : μ.support ⊆ closedBall (0 : PlanePoint) 1)
    (hν : ν.support ⊆ closedBall (0 : PlanePoint) 1)
    (h : OSWThin μ ν σ K c) : OSRadialThin μ ν σ (K * 2 ^ σ) c := by
  obtain ⟨G, hG, hm, hb⟩ := h
  let S := μ.support ×ˢ ν.support
  have hSm : MeasurableSet S := Measure.isClosed_support.measurableSet.prod
    Measure.isClosed_support.measurableSet
  have hSc : μ.prod ν Sᶜ = 0 := by
    dsimp [S]
    rw [compl_prod_eq_union]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, Measure.measure_compl_support, zero_mul]
    · rw [Measure.prod_prod, Measure.measure_compl_support, mul_zero]
  refine ⟨G ∩ S, hG.inter hSm, ?_, ?_⟩
  · rwa [measure_inter_conull hSc]
  intro x e he r hr
  have hsub : {y | y ≠ x ∧ pinnedRadialDirection x y ∈ ball e r} ∩
      Prod.mk x ⁻¹' (G ∩ S) ⊆ pinLineTube x e (2 * r) ∩ Prod.mk x ⁻¹' G := by
    rintro y ⟨⟨hyx, hyr⟩, hxyG, hxS, hyS⟩
    refine ⟨?_, hxyG⟩
    have hx : ‖x‖ ≤ 1 := by simpa using hμ hxS
    have hy : ‖y‖ ≤ 1 := by simpa using hν hyS
    have hD : dist y x ≤ 2 := by rw [dist_eq_norm]; linarith [norm_sub_le y x]
    have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hyx)
    have hrepr : y = x + dist y x • pinnedRadialDirection x y := by
      have hv : dist y x • pinnedRadialDirection x y = y - x := by
        rw [dist_eq_norm, pinnedRadialDirection, smul_smul, mul_inv_cancel₀ hn, one_smul]
      rw [hv]
      abel
    refine ⟨dist y x, ?_⟩
    have heq : dist y (x + dist y x • e) =
        dist y x * dist (pinnedRadialDirection x y) e := by
      calc
        _ = dist (x + dist y x • pinnedRadialDirection x y) (x + dist y x • e) :=
          congrArg (fun q => dist q (x + dist y x • e)) hrepr
        _ = dist (dist y x • pinnedRadialDirection x y) (dist y x • e) := by simp
        _ = _ := by rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    rw [heq]
    have hrr := mem_ball.1 hyr
    calc
      _ ≤ 2 * dist (pinnedRadialDirection x y) e :=
        mul_le_mul_of_nonneg_right hD dist_nonneg
      _ < 2 * r := mul_lt_mul_of_pos_left hrr (by norm_num)
  refine (measure_mono hsub).trans ((hb x e he (2 * r) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]

/-- **Orponen–Shmerkin Proposition 3.6, as printed.** The constants are
chosen before both scales and exponents. The tube bound is required
only for radii between `δ` and `1`; the radial conclusion holds at every
positive radius in both orders of the measures. -/
theorem os_prop_36_printed {t s σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hσ : 0 < σ) (hσs : σ < s) (hs1 : s ≤ 1) :
    ∃ K δ₀ ε₀ : ℝ, 0 < K ∧ 0 < δ₀ ∧ 0 < ε₀ ∧
      ∀ δ ε : ℝ, 0 < δ → δ < δ₀ → 0 < ε → ε < ε₀ →
        ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
          μ.support ⊆ closedBall 0 1 → ν.support ⊆ closedBall 0 1 →
          (∀ z r, 0 < r → μ (ball z r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ s)) →
          (∀ z r, 0 < r → ν (ball z r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ s)) →
          (∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, δ ≤ r → r ≤ 1 →
            μ (pinLineTube x e r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ t) ∧
            ν (pinLineTube x e r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ t)) →
          (∀ x ∈ μ.support, ∀ y ∈ ν.support, δ ^ ε ≤ dist x y) →
          OSRadialThin μ ν σ (δ ^ (-(K * ε))) (1 - K * δ ^ ε) ∧
            OSRadialThin ν μ σ (δ ^ (-(K * ε))) (1 - K * δ ^ ε) := by
  obtain ⟨a, H, L, ha, hH, hL, hcoarse⟩ := os36_coarse_tubes ht ht1 hσ hσs hs1
  let K := max (max H 2) (L + 1)
  have hK : 1 ≤ K := hH.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨K, 1, 1 / a, by linarith, one_pos, by positivity, ?_⟩
  intro δ ε hδ hδ1 hε hεa μ ν _ _ hμS hνS hμ hν htube hsep
  let U := δ ^ (-ε)
  have hU0 : 0 < U := Real.rpow_pos_of_pos hδ _
  have hU1 : 1 ≤ U := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  have hUinv : 1 / U = δ ^ ε := by dsimp [U]; rw [Real.rpow_neg hδ.le, one_div, inv_inv]
  have hUK : U ^ K = δ ^ (-(K * ε)) := by
    dsimp [U]
    rw [← Real.rpow_mul hδ.le]
    congr 1
    ring
  by_cases hu : max H 2 ≤ U
  · have hrδ : δ ≤ U ^ (-a) := by
      have hae : a * ε ≤ 1 := by
        have := (lt_div_iff₀ (by linarith : 0 < a)).1 hεa
        nlinarith
      dsimp [U]
      rw [← Real.rpow_mul hδ.le]
      calc δ = δ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by nlinarith)
    have hr1 : U ^ (-a) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hU1 (show -a ≤ 0 from by linarith)
    have hb : closedBall (0 : PlanePoint) 1 ⊆ box3 := by
      intro z hz
      have hz' : ‖z‖ ≤ 1 := by simpa using hz
      exact ⟨(abs_ofLp_zero_le_norm z).trans (by linarith),
        (abs_ofLp_one_le_norm z).trans (by linarith)⟩
    have hs' : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 1 / U ≤ ‖y - x‖ := by
      intro x hx y hy
      rw [hUinv, ← dist_eq_norm, dist_comm]
      exact hsep x hx y hy
    obtain ⟨g₁, g₂⟩ := hcoarse U ((le_max_left _ _).trans hu) μ ν μ.support ν.support
      Measure.isClosed_support.measurableSet Measure.isClosed_support.measurableSet
      (hμS.trans hb) (hνS.trans hb) Measure.measure_compl_support Measure.measure_compl_support
      hs' hμ hν (fun x e he => htube x e he _ hrδ hr1)
    have hσ1 : σ ≤ 1 := hσs.le.trans hs1
    have hHbig : 2 ≤ U := (le_max_right _ _).trans hu
    have hconst : U ^ L * 2 ^ σ ≤ δ ^ (-(K * ε)) := by
      rw [← hUK]
      have h2 : (2 : ℝ) ^ σ ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hσ1
      calc
        _ ≤ U ^ L * U := mul_le_mul_of_nonneg_left (h2.trans hHbig) (by positivity)
        _ = U ^ (L + 1) := by rw [Real.rpow_add hU0, Real.rpow_one]
        _ ≤ U ^ K := Real.rpow_le_rpow_of_exponent_le hU1 (le_max_right _ _)
    have hc : 1 - K * δ ^ ε ≤ 1 - L / U := by
      rw [← hUinv, mul_one_div]
      have hh : L ≤ K := le_trans (by linarith) (le_max_right _ _)
      linarith [div_le_div_of_nonneg_right hh hU0.le]
    have lift : ∀ (ρ τ : Measure PlanePoint) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ],
        ρ.support ⊆ closedBall 0 1 → τ.support ⊆ closedBall 0 1 →
        OSWThin ρ τ σ (U ^ L) (1 - L / U) →
        OSRadialThin ρ τ σ (δ ^ (-(K * ε))) (1 - K * δ ^ ε) := by
      intro ρ τ _ _ hρ hτ g
      obtain ⟨G, hG, hm, hg⟩ := os36_radial_of_thin hρ hτ g
      exact ⟨G, hG, (ENNReal.ofReal_le_ofReal hc).trans hm, fun x e he r hr =>
        (hg x e he r hr).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hr.le _)))⟩
    exact ⟨lift μ ν hμS hνS g₁, lift ν μ hνS hμS g₂⟩
  · have hc : 1 - K * δ ^ ε ≤ 0 := by
      rw [← hUinv, mul_one_div, sub_nonpos, one_le_div hU0]
      exact le_trans (le_of_not_ge hu) (le_max_left _ _)
    have hzero : ∀ (ρ τ : Measure PlanePoint), OSRadialThin ρ τ σ (δ ^ (-(K * ε))) (1 - K * δ ^ ε) := by
      intro ρ τ
      refine ⟨∅, MeasurableSet.empty, ?_, ?_⟩
      · rw [ENNReal.ofReal_eq_zero.mpr hc, measure_empty]
      · intros
        simp
    exact ⟨hzero μ ν, hzero ν μ⟩

end Kolmogorov.PointToSet
