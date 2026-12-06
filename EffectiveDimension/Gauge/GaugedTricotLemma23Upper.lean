/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedTricotLemma23
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lutz–Lutz–Mayordomo, Lemma 2.3(2): gauged Tricot upper inequality

Lutz, Lutz and Mayordomo (arXiv:2004.07798v3), Lemma 2.3(2): if `φ` has a precision
family then `dim_P^φ(E) ≤ inf { sup_i dim̄_M^φ(E_i) : E ⊆ ⋃ E_i countable }`.

`actualGaugePackingDimension_le_coverUpperMinkowskiIndex` proves it in every nontrivial
finite-dimensional real normed space, with the paper's conventions (actual diameters for
packing balls, radius-`δ` covers with factor `φ_s(δ)`) and the paper's precision family
(`PaperPrecisionFamily`, no monotonicity of the radii). Together with part (1)
(`coverUpperMinkowskiIndex_le_actualGaugePackingDimension`) this gives the equality
`lutzLutzMayordomo_lemma23_finiteDimensional`.

Proof: a packing ball of diameter `d` is assigned to the index `r` with
`α_s(r+1) ≤ d < α_s(r)`. Balls in one class have radius at least `α_s(r+1)/2`, so there are
at most `N(F, α_s(r+1)/4) ≤ K·N(F, α_s(r+1))` of them (doubling in finite dimension), each
of weight at most `φ_t(α_s(r))`. The precision-family conditions bound the class sum by a
constant times `φ_t(α_s r)/φ_s(α_s r)`, whose tail sums tend to zero.
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal

section Packing

variable {X : Type*} [MetricSpace X]

/-- In an actual-diameter packing family the balls of radius at least `ρ₀` number at most
the covering number at radius `ρ₀ / 2`. -/
theorem actualGaugePackingFamily_encard_le_coveringNumber {F : Set X} {δ : ℝ≥0∞}
    {P : Set (X × ℝ)} (hP : ActualGaugePackingFamily F δ P) (ρ₀ : ℝ) :
    ({p ∈ P | ρ₀ ≤ p.2} : Set (X × ℝ)).encard ≤ openBallCoveringNumber F (ρ₀ / 2) := by
  classical
  unfold openBallCoveringNumber
  refine le_iInf fun C => le_iInf fun hC => ?_
  have hmem : ∀ p ∈ ({p ∈ P | ρ₀ ≤ p.2} : Set (X × ℝ)),
      ∃ c ∈ C, p.1 ∈ ball c (ρ₀ / 2) := by
    intro p hp
    have := hC (hP.2.1 p hp.1).1
    simp only [Set.mem_iUnion] at this
    obtain ⟨c, hc, h⟩ := this
    exact ⟨c, hc, h⟩
  let f : X × ℝ → X := fun p =>
    if h : ∃ c ∈ C, p.1 ∈ ball c (ρ₀ / 2) then h.choose else p.1
  have hf : ∀ p ∈ ({p ∈ P | ρ₀ ≤ p.2} : Set (X × ℝ)),
      f p ∈ C ∧ p.1 ∈ ball (f p) (ρ₀ / 2) := by
    intro p hp
    have h := hmem p hp
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  have hle := Set.encard_le_encard_of_injOn (f := f) (t := C) (fun p hp => (hf p hp).1) ?_
  · exact_mod_cast hle
  intro p hp q hq hpq
  by_contra hne
  have hd : dist p.1 q.1 < ρ₀ := by
    have h1 := (hf p hp).2
    have h2 := (hf q hq).2
    rw [mem_ball] at h1 h2
    rw [hpq] at h1
    calc dist p.1 q.1 ≤ dist p.1 (f q) + dist q.1 (f q) := dist_triangle_right _ _ _
      _ < ρ₀ / 2 + ρ₀ / 2 := add_lt_add h1 h2
      _ = ρ₀ := by ring
  have hdisj := hP.2.2 hp.1 hq.1 hne
  have hq1 : q.1 ∈ ball p.1 p.2 := by
    rw [mem_ball, dist_comm]; exact hd.trans_le hp.2
  have hq2 : q.1 ∈ ball q.1 q.2 := mem_ball_self (hP.2.1 q hq.1).2.1
  exact Set.disjoint_left.mp hdisj hq1 hq2

end Packing

section FiniteDim

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Doubling of covering numbers in a finite-dimensional real normed space: covers by balls
of radius `β/4` cost at most a fixed factor more than covers by balls of radius `β`. -/
theorem exists_quarter_covering_constant :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (F : Set X) (β : ℝ), 0 < β →
      openBallCoveringNumber F (β / 4) ≤ (K : ℝ≥0∞) * openBallCoveringNumber F β := by
  classical
  obtain ⟨Y, -, hYfin, hYcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : X) 1) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hKpos : 1 ≤ hYfin.toFinset.card := by
    have h0 : (0 : X) ∈ closedBall (0 : X) 1 := mem_closedBall_self zero_le_one
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.mp (hYcov h0)
    exact Finset.card_pos.mpr ⟨y, hYfin.mem_toFinset.mpr hy⟩
  refine ⟨hYfin.toFinset.card, hKpos, ?_⟩
  intro F β hβ
  have hK0 : ((hYfin.toFinset.card : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0∞) < hYfin.toFinset.card := by exact_mod_cast hKpos
    exact this.ne'
  unfold openBallCoveringNumber
  rw [ENNReal.mul_iInf_of_ne hK0 (ENNReal.natCast_ne_top _)]
  refine le_iInf fun C => ?_
  rw [ENNReal.mul_iInf_of_ne hK0 (ENNReal.natCast_ne_top _)]
  refine le_iInf fun hC => ?_
  by_cases hCfin : C.Finite
  · let C' : Finset X :=
      Finset.image₂ (fun c y => c + β • y) hCfin.toFinset hYfin.toFinset
    have hcov' : F ⊆ ⋃ c ∈ (C' : Set X), ball c (β / 4) := by
      intro z hz
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hC hz)
      have hw : β⁻¹ • (z - c) ∈ closedBall (0 : X) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hβ]
        rw [mem_ball, dist_eq_norm] at hzc
        rw [inv_mul_le_iff₀ hβ]
        linarith
      obtain ⟨y, hy, hwy⟩ := Set.mem_iUnion₂.mp (hYcov hw)
      refine Set.mem_iUnion₂.mpr ⟨c + β • y, ?_, ?_⟩
      · simp only [C', Finset.coe_image₂]
        exact ⟨c, by simpa using hc, y, by simpa using hy, rfl⟩
      · rw [mem_ball, dist_eq_norm]
        rw [mem_ball, dist_eq_norm] at hwy
        have heq : z - (c + β • y) = β • (β⁻¹ • (z - c) - y) := by
          rw [smul_sub, smul_inv_smul₀ hβ.ne']
          abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
        calc β * ‖β⁻¹ • (z - c) - y‖ < β * (1 / 4) := mul_lt_mul_of_pos_left hwy hβ
          _ = β / 4 := by ring
    calc (⨅ C'' : Set X, ⨅ (_ : F ⊆ ⋃ c ∈ C'', ball c (β / 4)),
          (C''.encard : ℝ≥0∞))
        ≤ ((C' : Set X).encard : ℝ≥0∞) := iInf_le_of_le _ (iInf_le _ hcov')
      _ = (C'.card : ℝ≥0∞) := by rw [Set.encard_coe_eq_coe_finsetCard]; rfl
      _ ≤ ((hCfin.toFinset.card * hYfin.toFinset.card : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Finset.card_image₂_le _ _ _
      _ = (hYfin.toFinset.card : ℝ≥0∞) * (C.encard : ℝ≥0∞) := by
          rw [hCfin.encard_eq_coe_toFinset_card]
          push_cast
          ring
  · rw [Set.Infinite.encard_eq hCfin]
    simp [ENNReal.mul_top hK0]

variable [Nontrivial X]

/-- **Core of Lemma 2.3(2).** If the covering mass at parameter `s` is eventually at most
one, then the actual-diameter packing premeasure at every larger parameter `t` vanishes. -/
theorem actualGaugePackingPremeasure_eq_zero_of_coveringMass (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (F : Set X) {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (hN : ∀ᶠ r : ℝ in 𝓝[>] 0,
      openBallCoveringNumber F r * (φ.gaugeAt s).weight (ENNReal.ofReal r) ≤ 1) :
    actualGaugePackingPremeasure (φ.gaugeAt t) F = 0 := by
  classical
  set a : ℕ → ℝ := fun r => (α.alpha s r : ℝ) with ha_def
  have ha_pos : ∀ r, 0 < a r := fun r => by
    simp only [ha_def]; exact_mod_cast α.alpha_pos s r
  set ws : ℝ → ℝ≥0∞ := fun x => (φ.gaugeAt s).weight (ENNReal.ofReal x) with hws
  set wt : ℝ → ℝ≥0∞ := fun x => (φ.gaugeAt t).weight (ENNReal.ofReal x) with hwt
  have hws_pos : ∀ x, 0 < x → 0 < ws x ∧ ws x < ⊤ := fun x hx =>
    (φ.gaugeAt s).pos_finite _ (by simpa using hx) ENNReal.ofReal_lt_top
  have hwt_pos : ∀ x, 0 < x → 0 < wt x ∧ wt x < ⊤ := fun x hx =>
    (φ.gaugeAt t).pos_finite _ (by simpa using hx) ENNReal.ofReal_lt_top
  obtain ⟨K, -, hK⟩ := exists_quarter_covering_constant (X := X)
  obtain ⟨M, -, hM⟩ := α.next_cost s
  set u : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal ((wt (a r)).toReal / (ws (a r)).toReal)
    with hu
  have hu_sum : ∑' r, u r ≠ ⊤ := by
    have hs := α.cross_summable s t hst
    rw [hu, ← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hwt_eq : ∀ r, wt (a r) = u r * ws (a r) := by
    intro r
    have h1 := hws_pos (a r) (ha_pos r)
    have h2 := hwt_pos (a r) (ha_pos r)
    simp only [hu]
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h1.1.ne' h1.2.ne),
      ENNReal.ofReal_toReal h2.2.ne, ENNReal.ofReal_toReal h1.2.ne,
      ENNReal.div_mul_cancel h1.1.ne' h1.2.ne]
  -- eventual covering mass along the precision sequence
  have htend : Tendsto (fun r => a (r + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun r => ha_pos (r + 1)⟩
    exact (α.alpha_zero s).comp (tendsto_add_atTop_nat 1)
  have hNev := htend.eventually hN
  have hMev : ∀ᶠ r in atTop, ws (a r) ≤ ENNReal.ofReal M * ws (a (r + 1)) := hM
  obtain ⟨R₀, hR₀⟩ := (hNev.and hMev).exists_forall_of_atTop
  set Cst : ℝ≥0∞ := (K : ℝ≥0∞) * ENNReal.ofReal M with hCst
  have hterm : ∀ r, R₀ ≤ r →
      (K : ℝ≥0∞) * openBallCoveringNumber F (a (r + 1)) * wt (a r) ≤ Cst * u r := by
    intro r hr
    obtain ⟨hNr, hMr⟩ := hR₀ r hr
    rw [hwt_eq r]
    calc (K : ℝ≥0∞) * openBallCoveringNumber F (a (r + 1)) * (u r * ws (a r))
        ≤ (K : ℝ≥0∞) * openBallCoveringNumber F (a (r + 1)) *
            (u r * (ENNReal.ofReal M * ws (a (r + 1)))) := by gcongr
      _ = Cst * u r * (openBallCoveringNumber F (a (r + 1)) * ws (a (r + 1))) := by
          rw [hCst]; ring
      _ ≤ Cst * u r * 1 := by gcongr
      _ = Cst * u r := mul_one _
  -- the content bound at the cut-off below the first R radii
  have hcontent : ∀ R, R₀ ≤ R →
      actualGaugePackingPremeasure (φ.gaugeAt t) F ≤ Cst * ∑' k, u (k + R) := by
    intro R hR
    set m : ℝ := (Finset.range (R + 1)).inf' ⟨0, by simp⟩ a with hm
    have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => ha_pos i
    have hm_le : ∀ i ≤ R, m ≤ a i := fun i hi =>
      Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    unfold actualGaugePackingPremeasure
    refine iInf_le_of_le (ENNReal.ofReal (m / 2))
      (iInf_le_of_le (by simpa using hm_pos) ?_)
    unfold actualGaugePackingContent
    refine iSup₂_le fun P hP => ?_
    -- index of a packing ball
    have hρ : ∀ p : P, 0 < 2 * p.1.2 := fun p => by
      have := (hP.2.1 p.1 p.2).2.1; linarith
    have hex : ∀ p : P, ∃ j, a j < 2 * p.1.2 := fun p =>
      ((α.alpha_zero s).eventually (gt_mem_nhds (hρ p))).exists
    let j : P → ℕ := fun p => Nat.find (hex p)
    have hdiam : ∀ p : P, ediam (ball p.1.1 p.1.2) = ENNReal.ofReal (2 * p.1.2) :=
      fun p => ediam_ball_normed _ (hP.2.1 p.1 p.2).2.1.le
    have hsmall : ∀ p : P, 2 * p.1.2 ≤ m / 2 := by
      intro p
      have h := (hP.2.1 p.1 p.2).2.2
      rw [hdiam p] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    have hjR : ∀ p : P, R < j p := by
      intro p
      by_contra hle
      push Not at hle
      have h1 := Nat.find_spec (hex p)
      have h2 := hm_le (j p) hle
      have h3 := hsmall p
      have h4 : 2 * p.1.2 < m := by linarith
      change a (j p) < 2 * p.1.2 at h1
      linarith
    have hj_lower : ∀ p : P, a (j p - 1 + 1) < 2 * p.1.2 := by
      intro p
      rw [Nat.sub_add_cancel (by have := hjR p; omega)]
      exact Nat.find_spec (hex p)
    have hj_upper : ∀ p : P, 2 * p.1.2 ≤ a (j p - 1) := by
      intro p
      have := Nat.find_min (hex p) (show j p - 1 < j p by have := hjR p; omega)
      push Not at this
      exact this
    let g : P → ℕ := fun p => j p - 1
    have hfiber : ∀ r, ∑' b : g ⁻¹' {r}, (φ.gaugeAt t).weight (ediam (ball b.1.1.1 b.1.1.2)) ≤
        if R ≤ r then Cst * u r else 0 := by
      intro r
      split_ifs with hRr
      · calc ∑' b : g ⁻¹' {r}, (φ.gaugeAt t).weight (ediam (ball b.1.1.1 b.1.1.2))
            ≤ ∑' _b : g ⁻¹' {r}, wt (a r) := by
              refine ENNReal.tsum_le_tsum fun b => ?_
              have hb : g b.1 = r := b.2
              rw [hdiam b.1]
              apply (φ.gaugeAt t).mono
              apply ENNReal.ofReal_le_ofReal
              have := hj_upper b.1
              simp only [g] at hb
              rw [hb] at this
              exact this
          _ = (ENat.card (g ⁻¹' {r}) : ℝ≥0∞) * wt (a r) := ENNReal.tsum_const _
          _ ≤ (K : ℝ≥0∞) * openBallCoveringNumber F (a (r + 1)) * wt (a r) := by
              gcongr
              have hsub : (Subtype.val '' (g ⁻¹' {r}) : Set (X × ℝ)) ⊆
                  {p ∈ P | a (r + 1) / 2 ≤ p.2} := by
                rintro _ ⟨b, hb, rfl⟩
                refine ⟨b.2, ?_⟩
                have hb' : j b - 1 = r := hb
                have := hj_lower b
                rw [hb'] at this
                linarith
              have hcard : (ENat.card (g ⁻¹' {r}) : ℝ≥0∞) =
                  ((Subtype.val '' (g ⁻¹' {r}) : Set (X × ℝ)).encard : ℝ≥0∞) := by
                rw [Subtype.val_injective.injOn.encard_image]
                rfl
              rw [hcard]
              calc ((Subtype.val '' (g ⁻¹' {r}) : Set (X × ℝ)).encard : ℝ≥0∞)
                  ≤ (({p ∈ P | a (r + 1) / 2 ≤ p.2} : Set (X × ℝ)).encard : ℝ≥0∞) := by
                    exact_mod_cast Set.encard_le_encard hsub
                _ ≤ openBallCoveringNumber F (a (r + 1) / 2 / 2) :=
                    actualGaugePackingFamily_encard_le_coveringNumber hP _
                _ = openBallCoveringNumber F (a (r + 1) / 4) := by
                    congr 1; ring
                _ ≤ (K : ℝ≥0∞) * openBallCoveringNumber F (a (r + 1)) :=
                    hK F _ (ha_pos _)
          _ ≤ Cst * u r := hterm r (hR.trans hRr)
      · refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun b => ?_)
        exfalso
        have hb : j b.1 - 1 = r := b.2
        have := hjR b.1
        omega
    calc ∑' p : P, (φ.gaugeAt t).weight (ediam (ball p.1.1 p.1.2))
        = ∑' r, ∑' b : g ⁻¹' {r}, (φ.gaugeAt t).weight (ediam (ball b.1.1.1 b.1.1.2)) :=
          (ENNReal.tsum_fiberwise _ g).symm
      _ ≤ ∑' r, (if R ≤ r then Cst * u r else 0) := ENNReal.tsum_le_tsum hfiber
      _ = ∑ r ∈ Finset.range R, (if R ≤ r then Cst * u r else 0) +
            ∑' k, (if R ≤ k + R then Cst * u (k + R) else 0) :=
          (Summable.sum_add_tsum_nat_add' ENNReal.summable).symm
      _ = Cst * ∑' k, u (k + R) := by
          rw [Finset.sum_eq_zero fun r hr => by
            simp [show ¬ R ≤ r from by simpa using Finset.mem_range.mp hr]]
          simp only [le_add_iff_nonneg_left, zero_le, ite_true, zero_add]
          rw [ENNReal.tsum_mul_left]
  have hCst_top : Cst ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun R => Cst * ∑' k, u (k + R)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_sum_nat_add u hu_sum)
      (Or.inr hCst_top)
  refine le_antisymm ?_ bot_le
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨R₀, hcontent⟩)

/-- Upper Minkowski dimension below `s` forces the packing premeasure at every `t > s` to
vanish. -/
theorem actualGaugePackingPremeasure_eq_zero_of_upperMinkowski_lt (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (F : Set X) {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (hF : gaugedUpperMinkowskiDimension φ F < ENNReal.ofReal s.1) :
    actualGaugePackingPremeasure (φ.gaugeAt t) F = 0 := by
  rw [gaugedUpperMinkowskiDimension_eq] at hF
  obtain ⟨v, hv⟩ := iInf_lt_iff.mp hF
  obtain ⟨hvlim, hvs⟩ := iInf_lt_iff.mp hv
  have hvs' : v.1 < s.1 := (ENNReal.ofReal_lt_ofReal_iff s.2).mp hvs
  apply actualGaugePackingPremeasure_eq_zero_of_coveringMass φ α F hst
  have htend : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using this
  have hlo := htend.eventually (φ.little_o v s hvs' 1 one_pos)
  have hlt := eventually_lt_of_limsup_lt (show limsup (fun r : ℝ => openBallCoveringNumber F r *
      (φ.gaugeAt v).weight (ENNReal.ofReal r)) (𝓝[>] 0) < 1 by rw [hvlim]; exact one_pos)
  filter_upwards [hlo, hlt] with r hr1 hr2
  calc openBallCoveringNumber F r * (φ.gaugeAt s).weight (ENNReal.ofReal r)
      ≤ openBallCoveringNumber F r *
          (((1 : NNReal) : ℝ≥0∞) * (φ.gaugeAt v).weight (ENNReal.ofReal r)) := by gcongr
    _ = openBallCoveringNumber F r * (φ.gaugeAt v).weight (ENNReal.ofReal r) := by simp
    _ ≤ 1 := hr2.le

/-- **Lutz–Lutz–Mayordomo, Lemma 2.3(2)** in every nontrivial finite-dimensional real normed
space: with a precision family, the actual-diameter gauged packing dimension is at most the
countable-cover upper Minkowski index. -/
theorem actualGaugePackingDimension_le_coverUpperMinkowskiIndex (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (E : Set X) :
    actualGaugePackingDimension φ E ≤ coverUpperMinkowskiIndex φ E := by
  unfold coverUpperMinkowskiIndex
  refine le_iInf fun U => le_iInf fun hU => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb0, hDb, hbP⟩ := ENNReal.lt_iff_exists_real_btwn.mp hcon
  obtain ⟨a, ha0, hDa, hab⟩ := ENNReal.lt_iff_exists_real_btwn.mp hDb
  have ha : 0 < a := ENNReal.ofReal_pos.mp (bot_le.trans_lt hDa)
  have hab' : a < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).mp hab
  let s : PositiveGaugeIndex := ⟨a, ha⟩
  let t : PositiveGaugeIndex := ⟨b, ha.trans hab'⟩
  have hzero : actualGaugePackingOuterMeasure (φ.gaugeAt t) E = 0 := by
    refine le_antisymm ?_ bot_le
    unfold actualGaugePackingOuterMeasure
    refine iInf_le_of_le U (iInf_le_of_le hU ?_)
    refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun n => ?_)
    exact actualGaugePackingPremeasure_eq_zero_of_upperMinkowski_lt φ α (U n) (s := s)
      (t := t) hab' ((le_iSup (fun n => gaugedUpperMinkowskiDimension φ (U n)) n).trans_lt hDa)
  have hle : actualGaugePackingDimension φ E ≤ ENNReal.ofReal b := by
    unfold actualGaugePackingDimension
    exact iInf_le_of_le t (iInf_le_of_le hzero le_rfl)
  exact not_le_of_gt hbP hle

/-- **Lutz–Lutz–Mayordomo, Lemma 2.3**, both parts, in every nontrivial finite-dimensional
real normed space (in particular `ℝⁿ`, `n ≥ 1`), for any gauge family with a precision
family: the actual-diameter gauged packing dimension equals the countable-cover upper
gauged Minkowski index. -/
theorem lutzLutzMayordomo_lemma23_finiteDimensional (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (E : Set X) :
    actualGaugePackingDimension φ E = coverUpperMinkowskiIndex φ E :=
  le_antisymm (actualGaugePackingDimension_le_coverUpperMinkowskiIndex φ α E)
    (coverUpperMinkowskiIndex_le_actualGaugePackingDimension φ E)

end FiniteDim

end Kolmogorov.PointToSet
