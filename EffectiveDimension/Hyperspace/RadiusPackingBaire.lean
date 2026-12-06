/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.RadiusPackingMeasure
import EffectiveDimension.Hyperspace.GaugedMinkowskiCriticalIndex
import EffectiveDimension.Hyperspace.LocalUpperMinkowski
import EffectiveDimension.Hyperspace.SeparatedNets
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Finite specified-radius premeasure and the Baire lower bound

Lutz, Lutz and Mayordomo (2023), Theorem 5.2, repaired proof, equations (4.11)–(4.14).

* A set of finite specified-radius premeasure at index `s` has closure of upper `Ψ`-Minkowski
  dimension at most `s` (maximal separated nets, the cross-parameter scale condition and the
  little-o property of the gauge family).
* If every nonempty relatively open part of a compact set `Y` has upper Minkowski dimension at
  least `b`, then the specified-radius packing dimension of `Y` is at least `b` (Baire
  category theorem).
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal NNReal

variable {W : Type*} [MetricSpace W]

/-- A bound for all indices strictly above `s` gives a bound at `s`. -/
theorem le_ofReal_of_forall_gt {D : ℝ≥0∞} {s : ℝ} (hs : 0 < s)
    (h : ∀ t : ℝ, s < t → D ≤ ENNReal.ofReal t) : D ≤ ENNReal.ofReal s := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  have := h (s + ε) (by linarith)
  rwa [ENNReal.ofReal_add hs.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal] at this

/-- The covering number of the closure of a set of finite specified-radius content at cutoff
`δ₀`, weighted at twice the radius, is bounded by that content.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.12). -/
theorem openBallCoveringNumber_closure_mul_le_content (g : Gauge) {A : Set W} {δ₀ r : ℝ}
    (hr : 0 < r) (hrδ : r ≤ δ₀) (hfin : radiusPackingContent g A δ₀ ≠ ⊤) :
    openBallCoveringNumber (closure A) (3 * r) * g.weight (ENNReal.ofReal (2 * r)) ≤
      radiusPackingContent g A δ₀ := by
  classical
  by_cases hA : A = ∅
  · simp [hA]
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hA
  set c : ℝ≥0∞ := g.weight (ENNReal.ofReal (2 * r)) with hc
  have hcpos := g.pos_finite (ENNReal.ofReal (2 * r)) (ENNReal.ofReal_pos.mpr (by linarith))
    ENNReal.ofReal_lt_top
  -- every finite `2r`-separated subset gives a packing
  have hpack : ∀ P : Finset W, (↑P : Set W) ⊆ A →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * r ≤ dist p q) →
      (P.card : ℝ≥0∞) * c ≤ radiusPackingContent g A δ₀ := by
    intro P hPA hsep
    let F : Set (W × ℝ) := (fun p => (p, r)) '' (↑P : Set W)
    have hinj : Function.Injective (fun p : W => (p, r)) := fun p q h => (Prod.mk.inj h).1
    have hF : IsMetricPacking A δ₀ F := by
      refine ⟨⟨(P.finite_toSet.image _).countable, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨hPA hp, hr⟩
      · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
        have hpq : p ≠ q := fun h => hne (by rw [h])
        refine Set.disjoint_left.mpr fun z hzp hzq => ?_
        have h1 : dist z p < r := mem_ball.mp hzp
        have h2 : dist z q < r := mem_ball.mp hzq
        have h3 := dist_triangle_left p q z
        have := hsep p hp q hq hpq
        linarith
      · rintro _ ⟨p, _, rfl⟩
        exact hrδ
    have hsum : ∑' a : F, g.weight (ENNReal.ofReal (2 * a.1.2)) = (P.card : ℝ≥0∞) * c := by
      have : ∀ a : F, g.weight (ENNReal.ofReal (2 * a.1.2)) = c := by
        rintro ⟨_, p, _, rfl⟩
        rfl
      have hFc : F.encard = (P.card : ℕ∞) := by
        show ((fun p : W => (p, r)) '' (↑P : Set W)).encard = _
        rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
      rw [tsum_congr this, ENNReal.tsum_set_const, hFc]
      simp
    rw [← hsum]
    exact tsum_le_radiusPackingContent g hF
  -- cardinality bound for separated sets
  have hB : ∃ B : ℕ, ∀ P : Finset W, (↑P : Set W) ⊆ A → x₀ ∈ P →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * r ≤ dist p q) → P.card ≤ B := by
    refine ⟨⌈(radiusPackingContent g A δ₀ / c).toReal⌉₊, fun P hPA _ hsep => ?_⟩
    have h1 : (P.card : ℝ≥0∞) ≤ radiusPackingContent g A δ₀ / c :=
      ENNReal.le_div_iff_mul_le (Or.inl hcpos.1.ne') (Or.inl hcpos.2.ne) |>.mpr
        (hpack P hPA hsep)
    have hne : radiusPackingContent g A δ₀ / c ≠ ⊤ :=
      ENNReal.div_ne_top hfin hcpos.1.ne'
    have h2 := ENNReal.toReal_mono hne h1
    rw [ENNReal.toReal_natCast] at h2
    exact_mod_cast h2.trans (Nat.le_ceil _)
  obtain ⟨B, hB⟩ := hB
  obtain ⟨P, hPA, -, hsep, hcov⟩ :=
    exists_separated_net A hx₀ (ρ := 2 * r) (by linarith) B hB
  have hcl : closure A ⊆ ⋃ p ∈ P, ball p (3 * r) := by
    intro z hz
    obtain ⟨a, haA, haz⟩ := Metric.mem_closure_iff.mp hz r hr
    obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp (hcov haA)
    refine Set.mem_iUnion₂.mpr ⟨p, hp, mem_ball.mpr ?_⟩
    have := dist_triangle z a p
    have := mem_ball.mp hap
    linarith
  calc openBallCoveringNumber (closure A) (3 * r) * c ≤ (P.card : ℝ≥0∞) * c := by
        gcongr
        exact openBallCoveringNumber_le_of_net P hcl
    _ ≤ _ := hpack P hPA hsep

/-- Finite specified-radius premeasure at index `s` bounds the upper Minkowski dimension of the
closure by `s`. Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention),
equation (4.13). -/
theorem gaugedUpperMinkowskiDimension_closure_le_of_premeasure_ne_top (Ψ : GaugeFamily)
    (hcross : GaugeCrossScale Ψ) {A : Set W} (s : PositiveGaugeIndex)
    (h : radiusPackingPremeasure (Ψ.gaugeAt s) A ≠ ⊤) :
    gaugedUpperMinkowskiDimension Ψ (closure A) ≤ ENNReal.ofReal s.1 := by
  obtain ⟨δ₀, hδ₀, hfin⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ radiusPackingContent (Ψ.gaugeAt s) A δ₀ ≠ ⊤ := by
    have h' : radiusPackingPremeasure (Ψ.gaugeAt s) A < ⊤ := lt_top_iff_ne_top.mpr h
    unfold radiusPackingPremeasure at h'
    obtain ⟨δ, hδ⟩ := iInf_lt_iff.mp h'
    obtain ⟨hδpos, hlt⟩ := iInf_lt_iff.mp hδ
    exact ⟨δ, hδpos, hlt.ne⟩
  set Mfin := radiusPackingContent (Ψ.gaugeAt s) A δ₀ with hMfin
  -- all indices above `s`
  refine le_ofReal_of_forall_gt s.2 fun t hst => ?_
  have ht0 : 0 < t := s.2.trans hst
  let tt : PositiveGaugeIndex := ⟨t, ht0⟩
  let u : PositiveGaugeIndex := ⟨(s.1 + t) / 2, by linarith [s.2]⟩
  have hsu : s.1 < u.1 := by change s.1 < (s.1 + t) / 2; linarith
  have hut : u.1 < tt.1 := by change (s.1 + t) / 2 < t; linarith
  obtain ⟨MC, hMC, hcr⟩ := hcross u tt hut
  have hlim : limsup (fun r : ℝ =>
      openBallCoveringNumber (closure A) r * (Ψ.gaugeAt tt).weight (ENNReal.ofReal r))
      (𝓝[>] (0 : ℝ)) = 0 := by
    apply le_antisymm ?_ bot_le
    apply (limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)).2
    intro ε hε
    -- the constant multiplier
    obtain ⟨c, hc0, hcε⟩ : ∃ c : ℝ≥0, 0 < c ∧ (MC : ℝ≥0∞) * (c * Mfin) ≤ ε := by
      by_cases hM0 : (MC : ℝ≥0∞) * Mfin = 0
      · exact ⟨1, one_pos, by
          calc (MC : ℝ≥0∞) * (((1 : ℝ≥0) : ℝ≥0∞) * Mfin) = (MC : ℝ≥0∞) * Mfin := by simp
            _ = 0 := hM0
            _ ≤ ε := bot_le⟩
      · have hMt : (MC : ℝ≥0∞) * Mfin ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
        obtain ⟨c, hc0, hc⟩ := ENNReal.exists_nnreal_pos_mul_lt hMt hε.ne'
        exact ⟨c, hc0, by
          calc (MC : ℝ≥0∞) * ((c : ℝ≥0∞) * Mfin) = (c : ℝ≥0∞) * ((MC : ℝ≥0∞) * Mfin) := by ring
            _ ≤ ε := hc.le⟩
    have hlo : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        (Ψ.gaugeAt u).weight (ENNReal.ofReal (2 * r)) ≤
          (c : ℝ≥0∞) * (Ψ.gaugeAt s).weight (ENNReal.ofReal (2 * r)) := by
      have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using h0.const_mul 2
      have hT : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal h2
      exact hT.eventually (Ψ.little_o s u hsu c hc0)
    have hcr' : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        (Ψ.gaugeAt tt).weight (ENNReal.ofReal (2 * (2 * r))) ≤
          (MC : ℝ≥0∞) * (Ψ.gaugeAt u).weight (ENNReal.ofReal (2 * r)) :=
      eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 2) hcr
    have hδ' : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ δ₀ :=
      (eventually_le_nhds hδ₀).filter_mono nhdsWithin_le_nhds
    have hmain : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        openBallCoveringNumber (closure A) (3 * r) *
          (Ψ.gaugeAt tt).weight (ENNReal.ofReal (3 * r)) ≤ ε := by
      filter_upwards [hlo, hcr', hδ', self_mem_nhdsWithin] with r h1 h2 h3 h4
      have hr : 0 < r := h4
      have hNS := openBallCoveringNumber_closure_mul_le_content (Ψ.gaugeAt s) hr h3 hfin
      calc openBallCoveringNumber (closure A) (3 * r) *
            (Ψ.gaugeAt tt).weight (ENNReal.ofReal (3 * r))
          ≤ openBallCoveringNumber (closure A) (3 * r) *
            (Ψ.gaugeAt tt).weight (ENNReal.ofReal (2 * (2 * r))) :=
            mul_le_mul' le_rfl
              ((Ψ.gaugeAt tt).mono (ENNReal.ofReal_le_ofReal (by linarith)))
        _ ≤ openBallCoveringNumber (closure A) (3 * r) *
            ((MC : ℝ≥0∞) * ((c : ℝ≥0∞) * (Ψ.gaugeAt s).weight (ENNReal.ofReal (2 * r)))) :=
            mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h1))
        _ = (MC : ℝ≥0∞) * ((c : ℝ≥0∞) *
              (openBallCoveringNumber (closure A) (3 * r) *
                (Ψ.gaugeAt s).weight (ENNReal.ofReal (2 * r)))) := by ring
        _ ≤ (MC : ℝ≥0∞) * ((c : ℝ≥0∞) * Mfin) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hNS)
        _ ≤ ε := hcε
    have hscale := eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 1 / 3) hmain
    filter_upwards [hscale] with r hr
    simpa only [show 3 * (1 / 3 * r) = r by ring] using hr
  exact (gaugedUpperMinkowskiDimension_le_of_limsup_eq_zero Ψ (closure A) tt hlim)

/-- Lutz–Lutz–Mayordomo (2023), Theorem 5.2, repaired proof, equation (4.14): if every
nonempty relatively open part of a nonempty compact set `Y` has upper `Ψ`-Minkowski dimension at
least `b`, then the specified-radius packing dimension of `Y` is at least `b`. The Baire
category theorem handles arbitrary countable outer covers. -/
theorem le_radiusPackingDimension_of_locally_full (Ψ : GaugeFamily)
    (hcross : GaugeCrossScale Ψ) {Y : Set W} (hY : IsCompact Y) (hne : Y.Nonempty) {b : ℝ}
    (hfull : ∀ U : Set W, IsOpen U → (U ∩ Y).Nonempty →
      ENNReal.ofReal b ≤ gaugedUpperMinkowskiDimension Ψ (U ∩ Y)) :
    ENNReal.ofReal b ≤ radiusPackingDimension Ψ Y := by
  refine le_iInf₂ fun s hs => ?_
  by_contra hlt
  have hlt' : ENNReal.ofReal s.1 < ENNReal.ofReal b := not_le.mp hlt
  -- a countable cover by sets of finite premeasure
  have hzero : radiusPackingOuterMeasure (Ψ.gaugeAt s) Y < 1 := by rw [hs]; exact zero_lt_one
  unfold radiusPackingOuterMeasure at hzero
  obtain ⟨U, hU⟩ := iInf_lt_iff.mp hzero
  obtain ⟨hUY, hsum⟩ := iInf_lt_iff.mp hU
  have hfin : ∀ n, radiusPackingPremeasure (Ψ.gaugeAt s) (U n ∩ Y) ≠ ⊤ := by
    intro n hn
    have h0 := radiusPackingPremeasure_mono (Ψ.gaugeAt s) (Set.inter_subset_left : U n ∩ Y ⊆ U n)
    rw [hn] at h0
    have h1 : radiusPackingPremeasure (Ψ.gaugeAt s) (U n) = ⊤ := top_le_iff.mp h0
    have h2 := ENNReal.le_tsum (f := fun m => radiusPackingPremeasure (Ψ.gaugeAt s) (U m)) n
    simp only [h1] at h2
    exact absurd h2 (not_le.mpr (hsum.trans ENNReal.one_lt_top))
  -- Baire category in the compact set
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  have : Nonempty Y := hne.to_subtype
  let C : ℕ → Set Y := fun n => closure ((↑) ⁻¹' (U n ∩ Y) : Set Y)
  have hcover : ⋃ n, C n = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hUY z.2)
    exact Set.mem_iUnion.mpr ⟨n, subset_closure ⟨hn, z.2⟩⟩
  obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed (fun n => isClosed_closure) hcover
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := C n))
  have hzV : (z : W) ∈ V := by
    have : z ∈ ((↑) ⁻¹' V : Set Y) := by rw [hVeq]; exact hz
    exact this
  have hsub : V ∩ Y ⊆ closure (U n ∩ Y) := by
    intro y hy
    have hyC : (⟨y, hy.2⟩ : Y) ∈ C n := by
      have : (⟨y, hy.2⟩ : Y) ∈ interior (C n) := by rw [← hVeq]; exact hy.1
      exact interior_subset this
    have hcl : C n ⊆ ((↑) ⁻¹' closure (U n ∩ Y) : Set Y) :=
      closure_minimal (Set.preimage_mono subset_closure)
        (isClosed_closure.preimage continuous_subtype_val)
    exact hcl hyC
  have hfull' := hfull V hVopen ⟨z, hzV, z.2⟩
  have hcl := gaugedUpperMinkowskiDimension_closure_le_of_premeasure_ne_top Ψ hcross s (hfin n)
  have hmono := lutzLutzMayordomo_gaugedUpperMinkowski_mono Ψ hsub
  exact absurd (hfull'.trans (hmono.trans hcl)) (not_le.mpr hlt')

end Kolmogorov.PointToSet
