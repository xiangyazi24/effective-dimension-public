/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Dispersed
import EffectiveDimension.Distance.OSWL28Annuli

/-! # OSW Lemma 2.8, the concentrated case: the set `H'`

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, proof of Lemma 2.8 (text l. 575–600). The pairs `(x, y)` with
`y ∈ Y_x` in the concentration ball of a concentrated tube `τ ∈ T_x`:

* `oswConcSet`: this set `H'`, measurable (`measurableSet_oswConcSet`; a countable union over the grid);
* `oswConcSet_pt`: every `(x, y) ∈ H'` lies in `G` and on a tube `U(τ)` with `ν(U(τ) ∩ B(y, 8w)) ≥ b/4`, the input
  of `annulus_bound`;
* `conc_section_lower`: at `x ∈ X`, `|concentrated tubes of T_x| · b/4 ≤ M ν(H'|ₓ)` (overlap (F3)). -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- OSW's `H'`. -/
def oswConcSet (ν : Measure PlanePoint) (G : Set (PlanePoint × PlanePoint)) (n : ℕ) (h b w : ℝ) :
    Set (PlanePoint × PlanePoint) :=
  oswYset ν G n h b ∩ ⋃ τ ∈ oswTubeIdx n, ⋃ q : ℤ × ℤ,
    {x | τ ∈ oswTx ν G n h b x ∧ ν (oswTube n τ ∩ oswYx ν G n h b x) ≤
      4 * ν (oswTube n τ ∩ oswYx ν G n h b x ∩ Metric.ball (oswGridPt w q) (4 * w))} ×ˢ
    (oswTube n τ ∩ Metric.ball (oswGridPt w q) (4 * w))

theorem measurableSet_mem_oswTx (ν : Measure PlanePoint) [SFinite ν] {G : Set (PlanePoint × PlanePoint)}
    (hG : MeasurableSet G) (n : ℕ) (h b : ℝ) (τ : Bool × (ℤ × ℤ)) :
    MeasurableSet {x | τ ∈ oswTx ν G n h b x} := by
  classical
  by_cases hτ : τ ∈ oswTubeIdx n
  · have e : {x | τ ∈ oswTx ν G n h b x} = {x | oswHeavy ν G n h x τ} ∩
        {x | ENNReal.ofReal b ≤ ν (oswTube n τ ∩ Prod.mk x ⁻¹' oswGH ν G n h)} := by
      ext x; simp [oswTx, oswHeavyIdx, Finset.mem_filter, hτ]
    rw [e]
    exact (measurableSet_oswHeavy ν hG n h τ).inter (measurableSet_le measurable_const
      (measurable_measure_inter_section ν (measurableSet_oswGH ν hG n h) (measurableSet_oswTube n τ)))
  · have e : {x | τ ∈ oswTx ν G n h b x} = ∅ := by
      ext x; simp [oswTx, oswHeavyIdx, Finset.mem_filter, hτ]
    rw [e]; exact MeasurableSet.empty

theorem measurableSet_oswConcSet (ν : Measure PlanePoint) [SFinite ν] {G : Set (PlanePoint × PlanePoint)}
    (hG : MeasurableSet G) (n : ℕ) (h b w : ℝ) : MeasurableSet (oswConcSet ν G n h b w) := by
  have hY := measurableSet_oswYset ν hG n h b
  have hf : ∀ A : Set PlanePoint, MeasurableSet A → Measurable fun x => ν (A ∩ oswYx ν G n h b x) :=
    fun A hA => measurable_measure_inter_section ν hY hA
  refine hY.inter (Finset.measurableSet_biUnion _ fun τ _ => MeasurableSet.iUnion fun q => ?_)
  have hU := measurableSet_oswTube n τ
  have hB : MeasurableSet (Metric.ball (oswGridPt w q) (4 * w)) := Metric.isOpen_ball.measurableSet
  refine MeasurableSet.prod ((measurableSet_mem_oswTx ν hG n h b τ).inter ?_) (hU.inter hB)
  have h2 : Measurable fun x => ν (oswTube n τ ∩ Metric.ball (oswGridPt w q) (4 * w) ∩ oswYx ν G n h b x) :=
    hf _ (hU.inter hB)
  have e : ∀ x, oswTube n τ ∩ oswYx ν G n h b x ∩ Metric.ball (oswGridPt w q) (4 * w) =
      oswTube n τ ∩ Metric.ball (oswGridPt w q) (4 * w) ∩ oswYx ν G n h b x := fun x => by
    rw [inter_assoc, inter_comm (oswYx ν G n h b x), ← inter_assoc]
  simp only [e]
  exact measurableSet_le (hf _ hU) (h2.const_mul 4)

/-- From `ν(A) ≤ 4 ν(B)` and `b ≤ ν(A)`: `b/4 ≤ ν(B)`. -/
theorem quarter_le {a c : ℝ≥0∞} {b : ℝ} (h1 : ENNReal.ofReal b ≤ a) (h2 : a ≤ 4 * c) :
    ENNReal.ofReal (b / 4) ≤ c := by
  rcases le_or_gt b 0 with hb | hb
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
  have e : ENNReal.ofReal b = 4 * ENNReal.ofReal (b / 4) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [e] at h1
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 (h1.trans h2)

/-- Every pair of `H'` lies in `G` and on a tube with `ν(U(τ) ∩ B(y, 8w)) ≥ b/4`. -/
theorem oswConcSet_pt {ν : Measure PlanePoint} {G : Set (PlanePoint × PlanePoint)} {n : ℕ} {h b w : ℝ}
    {p : PlanePoint × PlanePoint} (hp : p ∈ oswConcSet ν G n h b w) :
    p ∈ G ∧ ∃ τ ∈ oswTubeIdx n, p.1 ∈ oswTube n τ ∧ p.2 ∈ oswTube n τ ∧
      ENNReal.ofReal (b / 4) ≤ ν (oswTube n τ ∩ Metric.ball p.2 (8 * w)) := by
  classical
  obtain ⟨hY, hU⟩ := hp
  refine ⟨hY.1.1, ?_⟩
  obtain ⟨τ, hτ, hU⟩ := mem_iUnion₂.1 hU
  obtain ⟨q, ⟨hTx, hconc⟩, hyτ, hyB⟩ := mem_iUnion.1 hU
  have hheavy := (Finset.mem_filter.1 (Finset.mem_filter.1 hTx).1).2
  refine ⟨τ, hτ, hheavy.1, hyτ, ?_⟩
  have hb : ENNReal.ofReal b ≤ ν (oswTube n τ ∩ oswYx ν G n h b p.1) :=
    (Finset.mem_filter.1 hTx).2.trans (measure_mono (tube_inter_sec_subset_Yx hTx))
  refine (quarter_le hb hconc).trans (measure_mono ?_)
  rintro z ⟨⟨hzτ, -⟩, hz⟩
  refine ⟨hzτ, ?_⟩
  rw [Metric.mem_ball] at hz hyB ⊢
  calc dist z p.2 ≤ dist z (oswGridPt w q) + dist p.2 (oswGridPt w q) := dist_triangle_right _ _ _
    _ < 8 * w := by linarith

open Classical in
/-- **The sections of `H'`.** At `x ∈ X` the concentrated tubes of `T_x` give
`|concentrated| · b/4 ≤ M ν(H'|ₓ)`. -/
theorem conc_section_lower {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {s C σ K : ℝ}
    (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G)
    [SFinite ν] {n : ℕ} (hn : 32 * FrostmanDyadic.side n ≤ 1 / C) {h b w : ℝ} {x : PlanePoint} (hx : x ∈ X) :
    (((oswTx ν G n h b x).filter fun τ => oswConcAt ν G n h b w x τ).card : ℝ≥0∞) * ENNReal.ofReal (b / 4) ≤
      oswOverlap C * ν (Prod.mk x ⁻¹' oswConcSet ν G n h b w) := by
  classical
  set Cc := (oswTx ν G n h b x).filter fun τ => oswConcAt ν G n h b w x τ
  set Hx := Prod.mk x ⁻¹' oswConcSet ν G n h b w
  have hHm : MeasurableSet Hx := measurable_prodMk_left (measurableSet_oswConcSet ν hG.meas n h b w)
  have hmem : ∀ τ ∈ Cc, τ ∈ oswTx ν G n h b x ∧ oswConcAt ν G n h b w x τ := fun τ hτ => Finset.mem_filter.1 hτ
  have hTxI : ∀ τ ∈ oswTx ν G n h b x, τ ∈ oswTubeIdx n ∧ x ∈ oswTube n τ := fun τ hτ => by
    obtain ⟨hI, hh⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1
    exact ⟨hI, hh.1⟩
  have haux : ∀ y ∈ Hx, ∀ S : Finset (Bool × (ℤ × ℤ)), (∀ τ ∈ S, τ ∈ Cc ∧ y ∈ oswTube n τ) →
      S.card ≤ oswOverlap C := by
    intro y hy S hSτ
    have hyY : y ∈ Y := (hG.sub hy.1.1.1).2
    refine le_trans (Finset.card_le_card fun τ hτ => ?_) (card_tubes_pair_le_overlap hS hn hx hyY)
    obtain ⟨hτC, hyτ⟩ := hSτ τ hτ
    obtain ⟨hI, hxτ⟩ := hTxI τ (hmem τ hτC).1
    exact Finset.mem_filter.2 ⟨hI, hxτ, hyτ⟩
  have hover := sum_measure_inter_le_of_overlap ν Cc (oswTube n) (fun τ _ => measurableSet_oswTube n τ) hHm
    (oswOverlap C) (fun y hy => haux y hy _ fun τ hτ => by simp only [Finset.mem_filter] at hτ; exact hτ)
  refine le_trans ?_ hover
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun τ hτ => ?_
  obtain ⟨hTx, q, hq⟩ := hmem τ hτ
  have hb : ENNReal.ofReal b ≤ ν (oswTube n τ ∩ oswYx ν G n h b x) :=
    (Finset.mem_filter.1 hTx).2.trans (measure_mono (tube_inter_sec_subset_Yx hTx))
  refine (quarter_le hb hq).trans (measure_mono ?_)
  rintro y ⟨⟨hyτ, hyY⟩, hyB⟩
  refine ⟨hyτ, hyY, mem_iUnion₂.2 ⟨τ, (hTxI τ hTx).1, mem_iUnion.2 ⟨q, ⟨hTx, hq⟩, hyτ, hyB⟩⟩⟩

end Kolmogorov.PointToSet
