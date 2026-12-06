/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.AlgorithmicProbability.KraftChaitin
import KolmogorovMathlib.Prefix.Properties.Part01

/-! # Uniform coding for computable aggregation of prefix-machine mass -/

namespace Kolmogorov

open scoped ENNReal

private def aggregatePrefixMap (U : Map) (f : BitString → BitString → BitString) : Map :=
  fun pz => (U (pz.1, [])).map (f pz.2)

private theorem aggregatePrefixMap_isPrefixDecompressor (U : Map)
    (hU : IsPrefixDecompressor U) (f : BitString → BitString → BitString)
    (hf : Computable₂ f) : IsPrefixDecompressor (aggregatePrefixMap U f) := by
  refine ⟨?_, fun z => ?_⟩
  · have hi : Computable (fun pz : BitString × BitString => (pz.1, ([] : BitString))) :=
      Computable.fst.pair (Computable.const [])
    have hp : Partrec (fun pz : BitString × BitString => U (pz.1, [])) :=
      hU.isDecompressor.comp hi
    have hg : Computable₂ (fun (pz : BitString × BitString) (a : BitString) => f pz.2 a) :=
      (hf.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
    exact hp.map hg
  · change IsPrefixFree (domainAt U [])
    exact hU.isPrefixMachine []

private theorem aggregateMass_le_aprioriMeasure (U : Map)
    (f : BitString → BitString → BitString) (x z : BitString) :
    (∑' a : BitString, if f z a = x then aprioriMeasure U a [] else 0) ≤
      aprioriMeasure (aggregatePrefixMap U f) x z := by
  classical
  simp only [aprioriMeasure]
  calc
    _ = ∑' a : BitString, ∑' p : BitString,
        if f z a = x then (if produces U p [] a then progWeight p else 0) else 0 := by
          apply tsum_congr
          intro a
          by_cases h : f z a = x <;> simp [h]
    _ ≤ _ := ?_
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases hp : ∃ a, produces U p [] a ∧ f z a = x
  · obtain ⟨a₀, ha₀, hx₀⟩ := hp
    rw [tsum_eq_single a₀]
    · have hout : produces (aggregatePrefixMap U f) p z x := by
        change x ∈ Part.map (f z) (U (p, []))
        rw [Part.mem_map_iff]
        exact ⟨a₀, ha₀, hx₀⟩
      simp [ha₀, hx₀, hout]
    · intro a hne
      have hna : ¬ produces U p [] a := fun ha => hne (Part.mem_unique ha ha₀)
      simp [hna]
  · have hz (a : BitString) : (if f z a = x then
        (if produces U p [] a then progWeight p else 0) else 0) = 0 := by
      by_cases ha : f z a = x
      · have hh : ¬ produces U p [] a := fun h => hp ⟨a, h, ha⟩
        simp [ha, hh]
      · simp [ha]
    simp [hz]

/-- The mass of a uniformly computable aggregate of plain-context outputs is
bounded by the optimal conditional prefix weight, with one constant across
all parameters and output codes. -/
theorem uniformAggregateMass_le_prefixWeight (U : Map)
    (hU : IsOptimalPrefixConditional U)
    (f : BitString → BitString → BitString) (hf : Computable₂ f) :
    ∃ c : ℕ, ∀ x z : BitString,
      (2 : ℝ≥0∞)⁻¹ ^ c *
        (∑' a : BitString, if f z a = x then aprioriMeasure U a [] else 0) ≤
          complexityWeight (KP U x z) := by
  obtain ⟨c, hc⟩ := aprioriMeasure_le_complexityWeight_optimal hU
    (aggregatePrefixMap_isPrefixDecompressor U hU.isPrefixDecompressor f hf)
  refine ⟨c, fun x z => le_trans ?_ (hc x z)⟩
  gcongr
  exact aggregateMass_le_aprioriMeasure U f x z

private theorem aggregate_complexityWeight_add (a b : ENat) :
    complexityWeight (a + b) = complexityWeight a * complexityWeight b := by
  induction a using ENat.recTopCoe with
  | top => rw [top_add, complexityWeight_top, zero_mul]
  | coe k =>
      induction b using ENat.recTopCoe with
      | top => rw [add_top, complexityWeight_top, mul_zero]
      | coe m => rw [← Nat.cast_add, complexityWeight_coe, complexityWeight_coe,
            complexityWeight_coe, pow_add]

/-- A plain-context code for an aggregate pays the optimal prefix weight
of the parameter once, with a single additional machine constant. -/
theorem uniformAggregateMass_mul_parameterWeight_le_prefixWeight (U : Map)
    (hU : IsOptimalPrefixConditional U)
    (f : BitString → BitString → BitString) (hf : Computable₂ f) :
    ∃ c : ℕ, ∀ x z : BitString,
      (2 : ℝ≥0∞)⁻¹ ^ c * complexityWeight (KPPlain U z) *
        (∑' a : BitString, if f z a = x then aprioriMeasure U a [] else 0) ≤
          complexityWeight (KPPlain U x) := by
  obtain ⟨c, hc⟩ := uniformAggregateMass_le_prefixWeight U hU f hf
  obtain ⟨d, hd⟩ := KPPlain_le_KPPlain_add_KP U hU
  refine ⟨c + d, fun x z => ?_⟩
  have hm := complexityWeight_le_of_le (hd x z)
  rw [complexityWeight_add_nat, aggregate_complexityWeight_add] at hm
  apply le_trans _ hm
  rw [pow_add]
  calc
    _ = (2 : ℝ≥0∞)⁻¹ ^ d * (complexityWeight (KPPlain U z) *
      ((2 : ℝ≥0∞)⁻¹ ^ c *
        (∑' a : BitString, if f z a = x then aprioriMeasure U a [] else 0))) := by ac_rfl
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ d * (complexityWeight (KPPlain U z) * complexityWeight (KP U x z)) := by
      gcongr
      exact hc x z
    _ = _ := by ac_rfl

end Kolmogorov
