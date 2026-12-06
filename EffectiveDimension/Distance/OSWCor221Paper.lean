/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWCor221

/-! # OSW Corollary 2.21 exactly as stated in the paper

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, Corollary 2.21:

> Let `s ∈ (0, 1]`, and let `μ, ν ∈ P(ℝ²)` be measures which satisfy the `s`-dimensional Frostman
> condition `μ(B(x, r)) ≲ r^s` and `ν(B(x, r)) ≲ r^s` for all `x ∈ ℝ²` and `r > 0`. Assume that
> `μ(ℓ) ν(ℓ) < 1` for every line `ℓ ⊂ ℝ²`. Then `(μ, ν)` has `σ`-thin tubes for all `0 ≤ σ < s`.

`osw_thin_tubes_estimate` (file `OSWCor221`) proves this for compactly supported `μ, ν`, with the tube
bound for tubes around lines through the pin. This file removes the compact support assumption
(`osw_thin_tubes_estimate_general`) and then states the conclusion with the paper's Definition 2.1
(`OSWHasThinTubes`): a Borel set `G ⊆ spt μ × spt ν` with `(μ × ν)(G) ≥ c` such that
`ν(T ∩ G|ₓ) ≤ K r^σ` for every `x ∈ spt μ`, every `r > 0` and every `r`-tube `T` containing `x`
(`osw_cor_221`). An `r`-tube is taken to be the closed `r`-neighbourhood of a line, the larger of the two
readings, so the statement also covers open neighbourhoods.

The reduction to compact supports: for a large closed ball `B` the normalised restrictions `μ_B, ν_B`
still satisfy `μ_B(ℓ) ν_B(ℓ) < 1` for every line. Otherwise, for every large `B` both restrictions would
live on one line `ℓ_B`; since `μ` has no atoms, all these lines coincide, and then `μ(ℓ) = ν(ℓ) = 1`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

/-! ## Removing the compact support assumption -/

/-- A tube bound for `(μ, ν)` with positive mass, recast as `OSWThin` with `c = (μ × ν)(E)`. -/
theorem oswThin_of_tube_bound {μ ν : Measure PlanePoint} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set (PlanePoint × PlanePoint)} (hE : MeasurableSet E) {σ C : ℝ}
    (hb : ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ)) :
    OSWThin μ ν σ C (μ.prod ν E).toReal := by
  refine ⟨E, hE, ?_, fun x e he r hr => ?_⟩
  · rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [inter_comm]; exact hb x e he r hr

/-- For a large closed ball, the normalised restrictions of `μ` and `ν` charge no common line fully. -/
theorem exists_closedBall_no_common_line {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hatom : ∀ x : PlanePoint, μ {x} = 0)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1) :
    ∃ R : ℝ, μ (closedBall (0 : PlanePoint) R) ≠ 0 ∧ ν (closedBall (0 : PlanePoint) R) ≠ 0 ∧
      ∀ L : Set PlanePoint, IsPlaneAffineLine L →
        μ (closedBall (0 : PlanePoint) R \ L) ≠ 0 ∨ ν (closedBall (0 : PlanePoint) R \ L) ≠ 0 := by
  set A : ℕ → Set PlanePoint := fun n => closedBall (0 : PlanePoint) n with hAdef
  have hmono : Monotone A := fun m n hmn =>
    closedBall_subset_closedBall (by exact_mod_cast hmn)
  have hU : (⋃ n, A n) = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (dist z 0)
    exact ⟨n, mem_closedBall.2 hn⟩
  have hev : ∀ (m : Measure PlanePoint) [IsProbabilityMeasure m], ∀ᶠ n in atTop, 0 < m (A n) := by
    intro m _
    have ht := tendsto_measure_iUnion_atTop (μ := m) hmono
    rw [hU, measure_univ] at ht
    exact ht.eventually (lt_mem_nhds one_pos)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hev μ).and (hev ν))
  -- some ball past `n₀` is good
  have key : ∃ n, n₀ ≤ n ∧ ∀ L : Set PlanePoint, IsPlaneAffineLine L →
      μ (A n \ L) ≠ 0 ∨ ν (A n \ L) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    choose! Lf hLf hμLf hνLf using hcon
    set L₀ := Lf n₀
    have hL₀ : IsPlaneAffineLine L₀ := hLf n₀ le_rfl
    -- every bad line equals `L₀`
    have hsub : ∀ n, n₀ ≤ n → Lf n ⊆ L₀ := by
      intro n hn
      refine hL₀.subset_of_measure_inter_pos hatom (hLf n hn) ?_
      have hcov : A n₀ ⊆ (A n₀ \ L₀) ∪ (A n \ Lf n) ∪ (L₀ ∩ Lf n) := by
        intro z hz
        by_cases h0 : z ∈ L₀
        · by_cases h1 : z ∈ Lf n
          · exact Or.inr ⟨h0, h1⟩
          · exact Or.inl (Or.inr ⟨hmono hn hz, h1⟩)
        · exact Or.inl (Or.inl ⟨hz, h0⟩)
      have h1 := measure_mono (μ := μ) hcov
      have h2 := measure_union_le (μ := μ) ((A n₀ \ L₀) ∪ (A n \ Lf n)) (L₀ ∩ Lf n)
      have h3 := measure_union_le (μ := μ) (A n₀ \ L₀) (A n \ Lf n)
      rw [hμLf n₀ le_rfl, hμLf n hn, zero_add] at h3
      have h4 : μ ((A n₀ \ L₀) ∪ (A n \ Lf n)) = 0 := le_antisymm h3 zero_le
      rw [h4, zero_add] at h2
      exact lt_of_lt_of_le (hn₀ n₀ le_rfl).1 (h1.trans h2)
    have hnull : ∀ (m : Measure PlanePoint), (∀ n, n₀ ≤ n → m (A n \ Lf n) = 0) → m L₀ᶜ = 0 := by
      intro m hm
      have hc : L₀ᶜ ⊆ ⋃ n, A (max n n₀) \ Lf (max n n₀) := by
        intro z hz
        obtain ⟨n, hn⟩ := mem_iUnion.1 (hU ▸ mem_univ z : z ∈ ⋃ n, A n)
        exact mem_iUnion.2 ⟨n, hmono (le_max_left n n₀) hn,
          fun h => hz (hsub _ (le_max_right n n₀) h)⟩
      exact measure_mono_null hc (measure_iUnion_null fun n => hm _ (le_max_right n n₀))
    have hμ1 : μ L₀ = 1 :=
      (prob_compl_eq_zero_iff hL₀.measurableSet).1 (hnull μ hμLf)
    have hν1 : ν L₀ = 1 :=
      (prob_compl_eq_zero_iff hL₀.measurableSet).1 (hnull ν hνLf)
    have := hline L₀ hL₀
    rw [hμ1, hν1, one_mul] at this
    exact lt_irrefl _ this
  obtain ⟨n, hn, hgood⟩ := key
  exact ⟨n, ((hn₀ n hn).1).ne', ((hn₀ n hn).2).ne', hgood⟩

/-- A normalised restriction misses a line with mass if the restriction charges its complement. -/
theorem oswNRestrict_line_lt_one {μ : Measure PlanePoint} [IsFiniteMeasure μ] {A L : Set PlanePoint}
    (hA : MeasurableSet A) (hL : MeasurableSet L) (h0 : μ A ≠ 0) (h : μ (A \ L) ≠ 0) :
    oswNRestrict μ A L < 1 := by
  have := isProbabilityMeasure_oswNRestrict μ hA h0
  refine lt_of_le_of_ne prob_le_one fun h1 => ?_
  have hc : oswNRestrict μ A Lᶜ = 0 := (prob_compl_eq_zero_iff hL).2 h1
  rw [oswNRestrict_apply μ hA, inter_comm, ← sdiff_eq] at hc
  rcases mul_eq_zero.1 hc with h' | h'
  · exact ENNReal.inv_ne_zero.2 (measure_ne_top μ A) h'
  · exact h h'

/-- **OSW Corollary 2.21 without compact supports**, in the tube form of `OSWThinTubesEstimate`. -/
theorem osw_thin_tubes_estimate_general {s : ℝ≥0} (hs1 : s ≤ 1) (μ ν : Measure PlanePoint)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Cμ Cν : ℝ}
    (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσs : σ < s) :
    ∃ E : Set (PlanePoint × PlanePoint), MeasurableSet E ∧ 0 < μ.prod ν E ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x e : PlanePoint, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
        ν (Prod.mk x ⁻¹' E ∩ pinLineTube x e r) ≤ ENNReal.ofReal (C * r ^ σ) := by
  obtain ⟨R, hμR, hνR, hgood⟩ := exists_closedBall_no_common_line hμ.measure_singleton_eq_zero hline
  set B := closedBall (0 : PlanePoint) R with hBdef
  have hB : MeasurableSet B := measurableSet_closedBall
  have hpμ := isProbabilityMeasure_oswNRestrict μ hB hμR
  have hpν := isProbabilityMeasure_oswNRestrict ν hB hνR
  have hline' : ∀ L : Set PlanePoint, IsPlaneAffineLine L →
      oswNRestrict μ B L * oswNRestrict ν B L < 1 := by
    intro L hL
    rcases hgood L hL with h | h
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' prob_le_one)
        (oswNRestrict_line_lt_one hB hL.measurableSet hμR h)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' prob_le_one)
        (oswNRestrict_line_lt_one hB hL.measurableSet hνR h)
  obtain ⟨E, hE, hpos, C, -, hb⟩ := osw_thin_tubes_estimate s (oswNRestrict μ B) (oswNRestrict ν B)
    _ _ hs1 hpμ hpν ⟨B, isCompact_closedBall _ _, oswNRestrict_compl μ hB⟩
    ⟨B, isCompact_closedBall _ _, oswNRestrict_compl ν hB⟩ (hμ.oswNRestrict hB hμR)
    (hν.oswNRestrict hB hνR) hline' σ hσ0 hσs
  exact thin_of_oswNRestrict hB hB hνR (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _))
    (oswThin_of_tube_bound hE hb)

/-! ## Definition 2.1 and the paper's statement -/

/-- **Thin tubes** (Orponen–Shmerkin–Wang, Definition 2.1, in the plane): `(μ, ν)` has
`(t, K, c)`-thin tubes if some Borel `G ⊆ spt μ × spt ν` with `(μ × ν)(G) ≥ c` satisfies
`ν(T ∩ G|ₓ) ≤ K r^t` for every `x ∈ spt μ`, every `r > 0` and every `r`-tube `T` containing `x`.
An `r`-tube is the closed `r`-neighbourhood of a line. -/
def OSWHasThinTubes (μ ν : Measure PlanePoint) (t K c : ℝ) : Prop :=
  ∃ G : Set (PlanePoint × PlanePoint), MeasurableSet G ∧ G ⊆ μ.support ×ˢ ν.support ∧
    ENNReal.ofReal c ≤ μ.prod ν G ∧
    ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → ∀ L : Set PlanePoint, IsPlaneAffineLine L →
      x ∈ cthickening r L → ν (cthickening r L ∩ Prod.mk x ⁻¹' G) ≤ ENNReal.ofReal (K * r ^ t)

/-- A closed `r`-neighbourhood of a line containing `x` lies in the `4r`-tube around the parallel line
through `x`. -/
theorem cthickening_lineCarrier_subset_pinLineTube {p u x : PlanePoint} (hu : u ≠ 0) {r : ℝ}
    (hr : 0 < r) (hx : x ∈ cthickening r (lineCarrier p u)) :
    cthickening r (lineCarrier p u) ⊆ pinLineTube x (‖u‖⁻¹ • u) (4 * r) := by
  have hsub : cthickening r (lineCarrier p u) ⊆ thickening (2 * r) (lineCarrier p u) :=
    cthickening_subset_thickening' (by positivity : (0 : ℝ) < 2 * r) (by linarith : r < 2 * r) _
  obtain ⟨z₀, ⟨t₀, rfl⟩, hz₀⟩ := mem_thickening_iff.1 (hsub hx)
  intro y hy
  obtain ⟨z, ⟨t, rfl⟩, hz⟩ := mem_thickening_iff.1 (hsub hy)
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  refine ⟨(t - t₀) * ‖u‖, ?_⟩
  have hsm : ((t - t₀) * ‖u‖) • (‖u‖⁻¹ • u) = (t - t₀) • u := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnu, mul_one]
  rw [hsm]
  have heq : dist (p + t • u) (x + (t - t₀) • u) = dist (p + t₀ • u) x := by
    rw [dist_eq_norm, dist_eq_norm, sub_smul]
    congr 1; abel
  calc dist y (x + (t - t₀) • u) ≤ dist y (p + t • u) + dist (p + t • u) (x + (t - t₀) • u) :=
        dist_triangle _ _ _
    _ < 2 * r + 2 * r := by
        rw [heq, dist_comm (p + t₀ • u) x]; exact add_lt_add hz hz₀
    _ = 4 * r := by ring

/-- **Orponen–Shmerkin–Wang, Corollary 2.21**, as stated in the paper. Let `s ∈ (0, 1]` and let `μ, ν` be
Borel probability measures on the plane with `μ(B(x, r)), ν(B(x, r)) ≲ r^s`, and `μ(ℓ) ν(ℓ) < 1` for every
line `ℓ`. Then `(μ, ν)` has `σ`-thin tubes for every `0 ≤ σ < s`. No compact support is assumed. -/
theorem osw_cor_221 {s : ℝ≥0} (hs1 : s ≤ 1) (μ ν : Measure PlanePoint)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Cμ Cν : ℝ}
    (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσs : σ < s) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ OSWHasThinTubes μ ν σ K c := by
  obtain ⟨E, hE, hpos, C, hC, hb⟩ := osw_thin_tubes_estimate_general hs1 μ ν hμ hν hline hσ0 hσs
  set S := μ.support ×ˢ ν.support with hSdef
  have hSm : MeasurableSet S :=
    (Measure.isClosed_support (μ := μ)).measurableSet.prod
      (Measure.isClosed_support (μ := ν)).measurableSet
  have hSc : μ.prod ν Sᶜ = 0 := by
    rw [hSdef, compl_prod_eq_union]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, Measure.measure_compl_support, zero_mul]
    · rw [Measure.prod_prod, Measure.measure_compl_support, mul_zero]
  have hGE : μ.prod ν (E ∩ S) = μ.prod ν E := measure_inter_conull hSc
  refine ⟨C * 4 ^ σ, (μ.prod ν E).toReal, by positivity,
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _), E ∩ S, hE.inter hSm, inter_subset_right, ?_, ?_⟩
  · rw [hGE, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rintro x - r hr L ⟨p, u, hu, rfl⟩ hx
    have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
    have hT := cthickening_lineCarrier_subset_pinLineTube hu hr hx
    have hsub : cthickening r (lineCarrier p u) ∩ Prod.mk x ⁻¹' (E ∩ S) ⊆
        Prod.mk x ⁻¹' E ∩ pinLineTube x (‖u‖⁻¹ • u) (4 * r) :=
      fun y hy => ⟨hy.2.1, hT hy.1⟩
    refine (measure_mono hsub).trans ((hb x _ hu1 (4 * r) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    rw [Real.mul_rpow (by norm_num) hr.le]; ring

end Kolmogorov.PointToSet
