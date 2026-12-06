/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.RelativeMartinLofRandomReal
import KolmogorovMathlib.Oracle.Universal.Enumeration

/-! # Existence of relative Martin-Löf random reals -/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Filter
open scoped ENNReal Computability

private theorem relativeTestIndex (B : Set ℕ) (W : ℕ × ℕ × ℕ → Prop)
    (hW : IsREIn B W) :
    ∃ e : ℕ, ∀ w, W w ↔ ∃ t v, oracleStage B t e (Encodable.encode w) = some v := by
  obtain ⟨f, hf, hdom⟩ := hW
  let g : ℕ →. ℕ := fun n =>
    (Part.ofOption (Encodable.decode (α := ℕ × ℕ × ℕ) n)).bind f
  have hg : PartrecIn {charOracle B} g :=
    PartrecIn.bind (Partrec.partrecIn (Computable.ofOption Computable.decode))
      (PartrecIn.comp hf ComputableIn.snd)
  obtain ⟨e, he⟩ := oracleStage_universal B g hg
  refine ⟨e, fun w => ?_⟩
  rw [hdom w, Part.dom_iff_mem]
  constructor
  · rintro ⟨v, hv⟩
    have hgv : v ∈ g (Encodable.encode w) :=
      Part.mem_bind_iff.mpr ⟨w, Part.mem_ofOption.mpr (Encodable.encodek w), hv⟩
    obtain ⟨t, ht⟩ := (he _ _).mp hgv
    exact ⟨t, v, ht⟩
  · rintro ⟨t, v, ht⟩
    have hgv := (he (Encodable.encode w) v).mpr ⟨t, ht⟩
    obtain ⟨w', hw', hv⟩ := Part.mem_bind_iff.mp hgv
    have heq : w' = w := Option.some.inj
      ((Part.mem_ofOption.mp hw').symm.trans (Encodable.encodek w))
    exact ⟨v, heq ▸ hv⟩

/-- For every oracle there is a relative Martin-Löf random real in the unit
interval, as required for the randomness hypothesis in Stull,
arXiv:2102.00134v3, Section 4.2. -/
theorem exists_isRelativeMartinLofRandomReal (B : Set ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ IsRelativeMartinLofRandomReal B x := by
  classical
  let T := {W : ℕ × ℕ × ℕ → Prop // IsRelativeMartinLofRealTest B W}
  have hidx (W : T) := relativeTestIndex B W.val W.property.1
  let idx (W : T) : ℕ := (hidx W).choose
  have hinj : Function.Injective idx := by
    intro W V he
    apply Subtype.ext
    funext w
    apply propext
    rw [(hidx W).choose_spec w, (hidx V).choose_spec w]
    change (∃ t v, oracleStage B t (idx W) (Encodable.encode w) = some v) ↔
      (∃ t v, oracleStage B t (idx V) (Encodable.encode w) = some v)
    rw [he]
  let : Countable T := hinj.countable
  let N (W : T) : Set ℝ := ⋂ n, relativeRealTestLevel W.val n
  have hN (W : T) : (volume : Measure ℝ) (N W) = 0 := by
    have hbound (n : ℕ) :
        (volume : Measure ℝ) (N W) ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
      (measure_mono (Set.iInter_subset _ n)).trans (W.property.2 n)
    have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall hbound)) bot_le
  have hnull : (volume : Measure ℝ) (⋃ W, N W) = 0 := measure_iUnion_null hN
  have hproper : ¬ Set.Ico (0 : ℝ) 1 ⊆ ⋃ W, N W := by
    intro hsub
    have hm := measure_mono_null hsub hnull
    rw [Real.volume_Ico] at hm
    norm_num at hm
  obtain ⟨x, hx, havoid⟩ := Set.not_subset.mp hproper
  refine ⟨x, hx.1, hx.2, fun W hW => ?_⟩
  by_contra! h
  apply havoid
  exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, Set.mem_iInter.mpr h⟩

end Kolmogorov.PointToSet
