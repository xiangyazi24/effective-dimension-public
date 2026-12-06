/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem54Hyperspace
import EffectiveDimension.Gauge.GaugedTricotLemma23Upper

/-!
# Sparse covers force zero jump packing dimension

For the journal Theorem 5.6 of Lutz–Lutz–Mayordomo, consider spaces
with at most `n + 1` covering centres at dyadic scale `2^(-n)`.
Taking all nonempty subsets of the centres gives at most `2^(n+1)`
covering centres for the hyperspace. If jump weights at dyadic scales
are eventually smaller than `4^(-n)`, actual-diameter packing
premeasure on the hyperspace vanishes by a geometric tail bound.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X]

private def sparseDyadic (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem sparseDyadic_pos (n : ℕ) : 0 < sparseDyadic n := by
  unfold sparseDyadic
  positivity

private theorem sparseDyadic_tendsto : Tendsto sparseDyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem sparseHyperspace_cover
    (hc : ∀ n : ℕ, ∃ C : Finset X, C.card ≤ n + 1 ∧
      ∀ x : X, ∃ y ∈ C, dist x y ≤ sparseDyadic n) (n : ℕ) :
    openBallCoveringNumber (hyperspaceOver (Set.univ : Set X))
      (sparseDyadic (n + 1) / 4) ≤ (2 : ℝ≥0∞) ^ (n + 5) := by
  obtain ⟨C, hC, hcover⟩ := hc (n + 4)
  have hS := hyperspaceSubsetCentres_cover C (Set.univ : Set X)
    (sparseDyadic_pos (n + 4)).le (fun x _ => hcover x)
  refine (openBallCoveringNumber_le_finset_card _ _ (hyperspaceSubsetCentres C)
    (fun K hK => ?_)).trans ?_
  · obtain ⟨L, hL, hd⟩ := hS K (by exact subset_univ _)
    refine ⟨L, hL, hd.trans_lt ?_⟩
    unfold sparseDyadic
    rw [pow_add, pow_add]
    have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
    norm_num
    linarith
  · rw [hyperspaceSubsetCentres_card]
    have hle : 2 ^ C.card - 1 ≤ (2 : ℕ) ^ (n + 5) :=
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast hle

private theorem sparsePackingPremeasure_zero
    (g : Gauge)
    (hc : ∀ n : ℕ, ∃ C : Finset X, C.card ≤ n + 1 ∧
      ∀ x : X, ∃ y ∈ C, dist x y ≤ sparseDyadic n)
    (hw : ∀ᶠ n : ℕ in atTop,
      g.weight (ENNReal.ofReal (sparseDyadic n)) ≤ (1 / 4 : ℝ≥0∞) ^ n) :
    actualGaugePackingPremeasure g (hyperspaceOver (Set.univ : Set X)) = 0 := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw
  let u : ℕ → ℝ≥0∞ := fun n => 32 * (1 / 2 : ℝ≥0∞) ^ n
  have hsum : (∑' n, u n) ≠ ⊤ := by
    dsimp [u]
    rw [show (1 / 2 : ℝ≥0∞) = 2⁻¹ by simp [one_div],
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    norm_num
  have hbound : ∀ M : ℕ, N ≤ M →
      actualGaugePackingPremeasure g (hyperspaceOver (Set.univ : Set X)) ≤
        ∑' k, u (k + M) := by
    intro M hM
    unfold actualGaugePackingPremeasure
    refine iInf_le_of_le (ENNReal.ofReal (sparseDyadic M))
      (iInf_le_of_le (ENNReal.ofReal_pos.mpr (sparseDyadic_pos M)) ?_)
    unfold actualGaugePackingContent
    refine iSup₂_le fun P hP => ?_
    let d : P → ℝ≥0∞ := fun p => ediam (ball p.1.1 p.1.2)
    let w : P → ℝ≥0∞ := fun p => g.weight (d p)
    let S : Set P := {p | d p ≠ 0}
    have hsupp : Function.support w ⊆ S := by
      intro p hp hd
      exact hp (by simp [w, hd, g.zero])
    have hcut (p : P) : d p ≤ ENNReal.ofReal (sparseDyadic M) :=
      (hP.2.1 p.1 p.2).2.2
    have hdlim : Tendsto (fun k : ℕ => ENNReal.ofReal (sparseDyadic (k + M + 1)))
        atTop (𝓝 0) := by
      simpa [Nat.add_assoc] using ENNReal.tendsto_ofReal
        (sparseDyadic_tendsto.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat M)))
    have hex (p : S) : ∃ k : ℕ, ENNReal.ofReal (sparseDyadic (k + M + 1)) < d p.1 :=
      (hdlim.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr p.2))).exists
    let idx : S → ℕ := fun p => Nat.find (hex p)
    have hlo (p : S) : ENNReal.ofReal (sparseDyadic (idx p + M + 1)) < d p.1 :=
      Nat.find_spec (hex p)
    have hhi (p : S) : d p.1 ≤ ENNReal.ofReal (sparseDyadic (idx p + M)) := by
      by_cases hz : idx p = 0
      · simpa [hz] using hcut p.1
      · have hpred : idx p - 1 < Nat.find (hex p) := by
          change idx p - 1 < idx p
          omega
        have hh := not_lt.mp (Nat.find_min (hex p) hpred)
        change d p.1 ≤ ENNReal.ofReal (sparseDyadic (idx p - 1 + M + 1)) at hh
        rw [show idx p - 1 + M + 1 = idx p + M by omega] at hh
        exact hh
    have hfiber (k : ℕ) :
        (∑' b : idx ⁻¹' {k}, w b.1.1) ≤ u (k + M) := by
      have hcard :
          (ENat.card (idx ⁻¹' {k}) : ℝ≥0∞) ≤
            (2 : ℝ≥0∞) ^ (k + M + 5) := by
        let f : S → NonemptyCompacts X × ℝ := fun p => p.1.1
        have hsub :
            f '' (idx ⁻¹' {k}) ⊆ {p ∈ P | sparseDyadic (k + M + 1) / 2 ≤ p.2} := by
          rintro _ ⟨b, hb, rfl⟩
          refine ⟨b.1.2, ?_⟩
          have hb' : idx b = k := hb
          have hrad := hlo b
          rw [hb'] at hrad
          have hdiam : d b.1 ≤ ENNReal.ofReal (2 * b.1.1.2) :=
            LutzLutzMayordomoTheorem54.ediam_ball_le_two_mul _
          have hlt := hrad.trans_le hdiam
          have hpos : 0 < 2 * b.1.1.2 :=
            by linarith [(hP.2.1 b.1.1 b.1.2).2.1]
          have hreal := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt
          change sparseDyadic (k + M + 1) / 2 ≤ b.1.1.2
          linarith
        have hinj : Function.Injective f := by
          intro a b heq
          exact Subtype.ext (Subtype.ext heq)
        have hcount : (ENat.card (idx ⁻¹' {k}) : ℝ≥0∞) =
            ((f '' (idx ⁻¹' {k})).encard : ℝ≥0∞) := by
          rw [hinj.injOn.encard_image]
          rfl
        rw [hcount]
        calc ((f '' (idx ⁻¹' {k})).encard : ℝ≥0∞)
            ≤ (({p ∈ P | sparseDyadic (k + M + 1) / 2 ≤ p.2} :
              Set (NonemptyCompacts X × ℝ)).encard : ℝ≥0∞) := by
                exact_mod_cast Set.encard_le_encard hsub
          _ ≤ openBallCoveringNumber (hyperspaceOver (Set.univ : Set X))
                (sparseDyadic (k + M + 1) / 2 / 2) :=
            actualGaugePackingFamily_encard_le_coveringNumber hP _
          _ = openBallCoveringNumber (hyperspaceOver (Set.univ : Set X))
                (sparseDyadic (k + M + 1) / 4) := by congr 1; ring
          _ ≤ (2 : ℝ≥0∞) ^ (k + M + 5) := sparseHyperspace_cover hc (k + M)
      calc (∑' b : idx ⁻¹' {k}, w b.1.1)
          ≤ ∑' _b : idx ⁻¹' {k}, g.weight (ENNReal.ofReal (sparseDyadic (k + M))) := by
              refine ENNReal.tsum_le_tsum fun b => g.mono ?_
              have hb : idx b.1 = k := b.2
              simpa only [hb] using hhi b.1
        _ = (ENat.card (idx ⁻¹' {k}) : ℝ≥0∞) *
            g.weight (ENNReal.ofReal (sparseDyadic (k + M))) := ENNReal.tsum_const _
        _ ≤ (2 : ℝ≥0∞) ^ (k + M + 5) * (1 / 4 : ℝ≥0∞) ^ (k + M) :=
            mul_le_mul' hcard (hN _ (by omega))
        _ = u (k + M) := by
            rw [pow_add]
            change (2 : ℝ≥0∞) ^ (k + M) * 2 ^ 5 * (1 / 4) ^ (k + M) =
              32 * (1 / 2) ^ (k + M)
            rw [mul_comm ((2 : ℝ≥0∞) ^ (k + M)) (2 ^ 5), mul_assoc, ← mul_pow]
            have heq : (2 : ℝ≥0∞) * (1 / 4) = 1 / 2 := by
              rw [one_div, one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
                ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            rw [heq]
            norm_num
    change (∑' p : P, w p) ≤ _
    rw [← tsum_subtype_eq_of_support_subset hsupp,
      ← ENNReal.tsum_fiberwise (fun p : S => w p.1) idx]
    exact ENNReal.tsum_le_tsum hfiber
  refine le_antisymm ?_ bot_le
  exact ge_of_tendsto (ENNReal.tendsto_sum_nat_add u hsum)
    (eventually_atTop.mpr ⟨N, hbound⟩)

/-- Spaces with at most `n + 1` dyadic cover centres have hyperspace
packing dimension zero whenever every positive jump index has eventually
geometrically small dyadic weights. Lutz–Lutz–Mayordomo, journal Theorem 5.6. -/
theorem sparseHyperspace_jumpPackingDimension_eq_zero (φ : GaugeFamily)
    (hc : ∀ n : ℕ, ∃ C : Finset X, C.card ≤ n + 1 ∧
      ∀ x : X, ∃ y ∈ C, dist x y ≤ (1 / 2 : ℝ) ^ n)
    (hw : ∀ s : PositiveGaugeIndex, ∀ᶠ n : ℕ in atTop,
      ((jumpGauge φ).gaugeAt s).weight (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ≤
        (1 / 4 : ℝ≥0∞) ^ n) :
    actualGaugePackingDimension (jumpGauge φ) (hyperspaceOver (Set.univ : Set X)) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  let s : PositiveGaugeIndex := ⟨(ε : ℝ), NNReal.coe_pos.mpr hε⟩
  have hpre := sparsePackingPremeasure_zero ((jumpGauge φ).gaugeAt s) hc (hw s)
  have hz : actualGaugePackingOuterMeasure ((jumpGauge φ).gaugeAt s)
        (hyperspaceOver (Set.univ : Set X)) = 0 :=
    le_antisymm ((LutzLutzMayordomoTheorem54.om_le_premeasure _ _).trans hpre.le) bot_le
  calc actualGaugePackingDimension (jumpGauge φ) (hyperspaceOver (Set.univ : Set X))
      ≤ ENNReal.ofReal s.1 := iInf₂_le s hz
    _ = ε := ENNReal.ofReal_coe_nnreal

end

end Kolmogorov.PointToSet
