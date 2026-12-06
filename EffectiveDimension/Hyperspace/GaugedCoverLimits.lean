/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.GaugedCoverGrowth

/-! Radius rescaling and critical-index comparisons for the hyperspace
Minkowski theorem of Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal NNReal

private abbrev radiusFilter : Filter ℝ := 𝓝[>] (0 : ℝ)

/-- Cross-parameter doubling of a gauge family at positive radii, as
required by Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
def GaugeCrossScale (φ : GaugeFamily) : Prop :=
  ∀ s t : PositiveGaugeIndex, s.1 < t.1 → ∃ M : ℝ≥0, 0 < M ∧
    ∀ᶠ r : ℝ in radiusFilter,
      (φ.gaugeAt t).weight (ENNReal.ofReal (2*r)) ≤
        (M : ℝ≥0∞)*(φ.gaugeAt s).weight (ENNReal.ofReal r)

private abbrev w (φ : GaugeFamily) (s : PositiveGaugeIndex) (r : ℝ) : ℝ≥0∞ :=
  (φ.gaugeAt s).weight (ENNReal.ofReal r)

private theorem tendsto_ofReal_radius : Tendsto ENNReal.ofReal radiusFilter (𝓝 (0 : ℝ≥0∞)) := by
  simpa using ENNReal.tendsto_ofReal (tendsto_id.mono_left
    (show radiusFilter ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds))

private theorem weight_pos_finite (φ : GaugeFamily) (s : PositiveGaugeIndex) {r : ℝ}
    (hr : 0 < r) : 0 < w φ s r ∧ w φ s r < ⊤ :=
  (φ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_lt_top

private theorem weight_tendsto_zero (φ : GaugeFamily) (s : PositiveGaugeIndex) :
    Tendsto (w φ s) radiusFilter (𝓝 0) := by
  let g := φ.gaugeAt s
  have hcont : ContinuousWithinAt g.weight {x | x < ⊤} 0 :=
    g.continuous_finite 0 ENNReal.zero_lt_top
  have harg : Tendsto ENNReal.ofReal radiusFilter (𝓝[{x | x < ⊤}] (0 : ℝ≥0∞)) := by
    rw [nhdsWithin]
    apply tendsto_inf.mpr
    refine ⟨tendsto_ofReal_radius, tendsto_principal.mpr ?_⟩
    exact Eventually.of_forall (fun x => show ENNReal.ofReal x < ⊤ from ENNReal.ofReal_lt_top)
  have H := hcont.tendsto.comp harg
  change Tendsto (w φ s) radiusFilter (𝓝 (g.weight 0)) at H
  rw [g.zero] at H
  exact H

private theorem cross_scale_small (φ : GaugeFamily) (hφ : GaugeCrossScale φ)
    (k : ℕ) (s t : PositiveGaugeIndex) (hst : s.1 < t.1)
    (c : ℝ≥0) (hc : 0 < c) :
    ∀ᶠ r : ℝ in radiusFilter, w φ t ((2:ℝ)^k*r) ≤ (c : ℝ≥0∞)*w φ s r := by
  induction k generalizing t c with
  | zero =>
    simpa only [pow_zero, one_mul] using
      tendsto_ofReal_radius.eventually (φ.little_o s t hst c hc)
  | succ k ih =>
    obtain ⟨u, hsu, hut⟩ := exists_between hst
    let v : PositiveGaugeIndex := ⟨u, s.2.trans hsu⟩
    obtain ⟨M,hM,hD⟩ := hφ v t hut
    have hpow : 0 < (2:ℝ)^k := by positivity
    have hD' := eventually_nhdsGT_zero_mul_left hpow hD
    have hh := ih v hsu (c/M) (div_pos hc hM)
    filter_upwards [hD',hh] with r ha hb
    rw [pow_succ', mul_assoc]
    calc
      _ ≤ (M : ℝ≥0∞)*w φ v ((2:ℝ)^k*r) := ha
      _ ≤ (M : ℝ≥0∞)*((c/M : ℝ≥0) : ℝ≥0∞)*w φ s r := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl hb
      _ = _ := by
        rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hM.ne']

private def radiusBound (upper : Bool) (P : ℝ → Prop) : Prop :=
  if upper then ∀ᶠ r in radiusFilter, P r else ∃ᶠ r in radiusFilter, P r

private noncomputable def radiusLim (upper : Bool) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  if upper then limsup f radiusFilter else liminf f radiusFilter

private theorem radius_bound_imp {upper : Bool} {P Q : ℝ → Prop}
    (h : radiusBound upper P) (hPQ : ∀ᶠ r in radiusFilter, P r → Q r) :
    radiusBound upper Q := by
  cases upper
  · exact (h.and_eventually hPQ).mono fun _ h => h.2 h.1
  · exact h.mp hPQ

private theorem radius_bound_scale {upper : Bool} {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (h : radiusBound upper P) : radiusBound upper (fun r => P (c*r)) := by
  cases upper
  · change ∃ᶠ r in radiusFilter, P (c*r)
    intro hn
    have H := eventually_nhdsGT_zero_mul_left (inv_pos.mpr hc) hn
    apply h
    simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using H
  · exact eventually_nhdsGT_zero_mul_left hc h

private theorem radius_bound_one_of_zero {upper : Bool} {f : ℝ → ℝ≥0∞}
    (h : radiusLim upper f = 0) : radiusBound upper (fun r => f r ≤ 1) := by
  cases upper
  · change liminf f radiusFilter = 0 at h
    exact (frequently_lt_of_liminf_lt (by isBoundedDefault) (show liminf f radiusFilter < 1 by rw [h]; exact zero_lt_one)).mono
      fun _ h => h.le
  · change limsup f radiusFilter = 0 at h
    exact (eventually_lt_of_limsup_lt (show limsup f radiusFilter < 1 by rw [h]; exact zero_lt_one)).mono
      fun _ h => h.le

private theorem radius_lim_zero_of_small {upper : Bool} {f : ℝ → ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → radiusBound upper (fun r => f r ≤ ε)) :
    radiusLim upper f = 0 := by
  apply le_antisymm ?_ bot_le
  cases upper
  · change liminf f radiusFilter ≤ 0
    apply (liminf_le_iff' (by isBoundedDefault) (by isBoundedDefault)).2
    intro ε hε
    exact h ε hε
  · change limsup f radiusFilter ≤ 0
    apply (limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)).2
    intro ε hε
    exact h ε hε

private theorem jump_half_tendsto_zero (φ : GaugeFamily) (t : PositiveGaugeIndex) :
    Tendsto (fun r : ℝ => (2 : ℝ≥0∞)^(-((w φ t r).toReal⁻¹/2))) radiusFilter (𝓝 0) := by
  have hR : Tendsto (fun r : ℝ => (w φ t r).toReal) radiusFilter (𝓝 0) := by
    have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (weight_tendsto_zero φ t)
    change Tendsto (fun r : ℝ => (w φ t r).toReal) radiusFilter (𝓝 ((0 : ℝ≥0∞).toReal)) at H
    simpa only [ENNReal.toReal_zero] using H
  have hpos : ∀ᶠ r in radiusFilter, 0 < (w φ t r).toReal := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr
    have H := weight_pos_finite φ t (Set.mem_Ioi.mp hr)
    exact ENNReal.toReal_pos H.1.ne' H.2.ne
  have hR' : Tendsto (fun r => (w φ t r).toReal) radiusFilter (𝓝[>] (0 : ℝ)) := by
    rw [nhdsWithin]
    apply tendsto_inf.mpr
    exact ⟨hR, tendsto_principal.mpr hpos⟩
  have hI := hR'.inv_tendsto_nhdsGT_zero
  have hA : Tendsto (fun r : ℝ => -((w φ t r).toReal⁻¹/2)) radiusFilter atBot :=
    tendsto_neg_atTop_atBot.comp (hI.atTop_div_const (by norm_num))
  have hZ := (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp hA
  convert ENNReal.tendsto_ofReal hZ using 1
  · ext r
    change (2 : ℝ≥0∞) ^ (-((w φ t r).toReal⁻¹/2)) =
      ENNReal.ofReal ((2:ℝ) ^ (-((w φ t r).toReal⁻¹/2)))
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · simp


/-- The critical scale index of gauged covering masses, using either
their upper or their lower limit at zero. -/
noncomputable def gaugedCoverCriticalIndex (upper : Bool)
    (mass : PositiveGaugeIndex → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ s : PositiveGaugeIndex, ⨅ (_ : radiusLim upper (mass s) = 0), ENNReal.ofReal s.1

/-- An index whose upper covering mass has vanishing limsup bounds the
upper critical index from above. -/
theorem gaugedCoverCriticalIndex_true_le (mass : PositiveGaugeIndex → ℝ → ℝ≥0∞)
    (s : PositiveGaugeIndex) (h : limsup (mass s) radiusFilter = 0) :
    gaugedCoverCriticalIndex true mass ≤ ENNReal.ofReal s.1 :=
  iInf_le_of_le s (iInf_le _ h)

/-- If no index at most t has vanishing upper limit, the upper critical
index is at least t. -/
theorem le_gaugedCoverCriticalIndex_true (mass : PositiveGaugeIndex → ℝ → ℝ≥0∞)
    (t : ℝ) (h : ∀ u : PositiveGaugeIndex, u.1 ≤ t → limsup (mass u) radiusFilter ≠ 0) :
    ENNReal.ofReal t ≤ gaugedCoverCriticalIndex true mass := by
  refine le_iInf fun u => le_iInf fun hu => ?_
  by_contra hlt
  have hlt' : ENNReal.ofReal u.1 < ENNReal.ofReal t := lt_of_not_ge hlt
  have hut : u.1 ≤ t := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg u.2.le).mp hlt').le
  exact h u hut hu

private theorem critical_le_of_vanishing_transfer (upper : Bool)
    (f g : PositiveGaugeIndex → ℝ → ℝ≥0∞)
    (h : ∀ s t : PositiveGaugeIndex, s.1 < t.1 →
      radiusLim upper (f s) = 0 → radiusLim upper (g t) = 0) :
    gaugedCoverCriticalIndex upper g ≤ gaugedCoverCriticalIndex upper f := by
  unfold gaugedCoverCriticalIndex
  refine le_iInf fun s => le_iInf fun hs => ?_
  by_contra! H
  obtain ⟨a,ha,ha'⟩ := exists_between H
  have hat : a ≠ ⊤ := (ha'.trans_le le_top).ne
  have hsa : s.1 < a.toReal := by
    have hs' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hat).2 ha
    simpa only [ENNReal.toReal_ofReal s.2.le] using hs'
  let t : PositiveGaugeIndex := ⟨a.toReal,s.2.trans hsa⟩
  have ht := h s t hsa hs
  have hle : (⨅ u : PositiveGaugeIndex, ⨅ (_ : radiusLim upper (g u) = 0),
      ENNReal.ofReal u.1) ≤ ENNReal.ofReal t.1 := iInf_le_of_le t (iInf_le _ ht)
  have heq : ENNReal.ofReal t.1 = a := ENNReal.ofReal_toReal hat
  exact (not_le_of_gt ha') (heq ▸ hle)

private theorem base_to_jump_small (φ : GaugeFamily) (hφ : GaugeCrossScale φ)
    (upper : Bool) (N H : ℝ → ℝ≥0∞)
    (hbound : ∀ᶠ r in radiusFilter, H r ≤ twoPowCover (N ((1/2:ℝ)*r)))
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (hzero : radiusLim upper (fun r => N r * w φ s r) = 0) :
    radiusLim upper (fun r => H r * coverJumpWeight (w φ t r)) = 0 := by
  have hB := radius_bound_scale (P := fun r => N r * w φ s r ≤ 1)
    (by norm_num : 0 < (1/2:ℝ)) (radius_bound_one_of_zero hzero)
  have hcross := eventually_nhdsGT_zero_mul_left (by norm_num : 0 < (1/2:ℝ))
    (cross_scale_small φ hφ 1 s t hst (1/2) (by norm_num))
  have hS : ∀ᶠ r : ℝ in radiusFilter, 2*w φ t r ≤ w φ s ((1/2:ℝ)*r) := by
    filter_upwards [hcross] with r h
    have he : (2:ℝ)^1*((1/2:ℝ)*r) = r := by ring
    rw [he] at h
    calc
      _ ≤ 2 * (((1/2 : ℝ≥0) : ℝ≥0∞) * w φ s ((1/2:ℝ)*r)) := mul_le_mul' le_rfl h
      _ = _ := by
        rw [← mul_assoc]
        have h2 : ((1/2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by norm_num
        rw [h2, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  apply radius_lim_zero_of_small
  intro ε hε
  have hsmall := (jump_half_tendsto_zero φ t).eventually (gt_mem_nhds hε)
  apply radius_bound_imp hB
  filter_upwards [hS,hbound,hsmall,self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))]
    with r hs hb hsmall hr h
  have ha := weight_pos_finite φ s (show 0 < (1/2:ℝ)*r from mul_pos (by norm_num) hr)
  have ht := weight_pos_finite φ t hr
  exact (coverJumpMass_upper ha.1.ne' ha.2.ne ht.1.ne' ht.2.ne hs hb h).trans hsmall.le

private theorem jump_to_base_small (φ : GaugeFamily) (hφ : GaugeCrossScale φ)
    (upper : Bool) (N H : ℝ → ℝ≥0∞)
    (hbound : ∀ᶠ r in radiusFilter, twoPowCover (N (4*r)) ≤ H r+1)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (hzero : radiusLim upper (fun r => H r * coverJumpWeight (w φ s r)) = 0) :
    radiusLim upper (fun r => N r * w φ t r) = 0 := by
  have hB := radius_bound_one_of_zero hzero
  apply radius_lim_zero_of_small
  intro ε hε
  obtain ⟨b,hb,hbε⟩ := exists_between hε
  have hbt : b ≠ ⊤ := (hbε.trans_le le_top).ne
  let c : ℝ≥0 := b.toNNReal/2
  have hc : 0 < c := div_pos (ENNReal.toNNReal_pos hb.ne' hbt) (by norm_num)
  have hsum : (c : ℝ≥0∞)+(c : ℝ≥0∞) = b := by
    rw [← ENNReal.coe_add, show c+c=b.toNNReal by dsimp [c]; ring,
      ENNReal.coe_toNNReal hbt]
  have hS : ∀ᶠ r : ℝ in radiusFilter, w φ t (4*r) ≤ (c : ℝ≥0∞)*w φ s r := by
    have he : (2:ℝ)^2 = 4 := by norm_num
    simpa only [he] using cross_scale_small φ hφ 2 s t hst c hc
  have hsmall := eventually_nhdsGT_zero_mul_left (by norm_num : 0 < (4:ℝ))
    ((weight_tendsto_zero φ t).eventually (gt_mem_nhds (show (0:ℝ≥0∞)<c by exact_mod_cast hc)))
  have H : radiusBound upper (fun r => N (4*r) * w φ t (4*r) ≤ ε) := by
    apply radius_bound_imp hB
    filter_upwards [hS,hsmall,hbound,self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))]
      with r hs hg hbound hr h
    have ha := weight_pos_finite φ s hr
    have hv : (w φ s r)⁻¹ * w φ t (4*r) ≤ (c : ℝ≥0∞) := by
      calc
        _ ≤ (w φ s r)⁻¹ * ((c:ℝ≥0∞)*w φ s r) := mul_le_mul' le_rfl hs
        _ = (w φ s r * (w φ s r)⁻¹) * (c:ℝ≥0∞) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel ha.1.ne' ha.2.ne, one_mul]
    exact ((coverMass_lower ha.1.ne' ha.2.ne hbound h).trans
      ((add_le_add hv hg.le).trans_eq hsum)).trans hbε.le
  have hh := radius_bound_scale (by norm_num : 0 < (1/4:ℝ)) H
  simpa only [show ∀ x : ℝ, 4*((1/4:ℝ)*x)=x from fun x => by ring] using hh

/-- The abstract exponential covering comparison yields the gauged
upper and lower Minkowski identities. The coverings use numerical
radii, with scale factors absorbed by cross-parameter doubling. -/
theorem gaugedCoverCriticalIndex_jump_eq (φ : GaugeFamily) (hφ : GaugeCrossScale φ)
    (upper : Bool) (N H : ℝ → ℝ≥0∞)
    (hupper : ∀ᶠ r in radiusFilter, H r ≤ twoPowCover (N ((1/2:ℝ)*r)))
    (hlower : ∀ᶠ r in radiusFilter, twoPowCover (N (4*r)) ≤ H r+1) :
    gaugedCoverCriticalIndex upper (fun s r => H r * coverJumpWeight (w φ s r)) =
      gaugedCoverCriticalIndex upper (fun s r => N r * w φ s r) := by
  apply le_antisymm
  · exact critical_le_of_vanishing_transfer upper _ _
      (fun _ _ hst => base_to_jump_small φ hφ upper N H hupper hst)
  · exact critical_le_of_vanishing_transfer upper _ _
      (fun _ _ hst => jump_to_base_small φ hφ upper N H hlower hst)

end Kolmogorov.PointToSet
