/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanAddressComplexity
import EffectiveDimension.Distance.FrostmanAddressCap
import EffectiveDimension.Distance.FrostmanAddressTree
import EffectiveDimension.Distance.FrostmanCDFMarginals
import EffectiveDimension.Distance.FrostmanCDFPushforward
import EffectiveDimension.Distance.FrostmanExistence
import EffectiveDimension.Projections.RadialOracleRetention

/-!
# Transfer of Frostman oracle retention to the plane

For Fiedler–Stull, arXiv:2309.11701, Lemma 39, the logarithmic comparison
between prefix complexity and planar precision complexity carries symbolic
retention to the translated planar pushforward.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Quadtree FrostmanDyadic MeasureTheory Set Filter
open scoped ENNReal NNReal Computability Topology

private theorem isOpen_precisionComplexity_sublevel (A : Set ℕ) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    IsOpen {x : PlanePoint | precisionComplexityNat (euclideanPresentation 2) A x δ ≤ m} := by
  let P := euclideanPresentation 2
  let I := {i : ℕ // oracleNatComplexity A i ≤ m}
  have he : {x : PlanePoint | precisionComplexityNat P A x δ ≤ m} =
      ⋃ i : I, Metric.ball (P.ι i.val) δ := by
    ext x
    obtain ⟨j, hj, hmin⟩ := staticPointDimensions_attained P A x δ hδ
    have hnat : precisionComplexityNat P A x δ = oracleNatComplexity A j := by
      rw [precisionComplexityNat, hmin, ENat.toNat_natCast]
    change (precisionComplexityNat P A x δ ≤ m) ↔ _
    rw [hnat]
    constructor
    · intro hm
      exact mem_iUnion.mpr ⟨⟨j, hm⟩, by simpa only [Metric.mem_ball, dist_comm] using hj⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hid : dist (P.ι i.val) x < δ := by simpa only [Metric.mem_ball, dist_comm] using hi
      have hc : precisionComplexity P A x δ ≤ (oracleNatComplexity A i.val : ENat) := by
        unfold precisionComplexity
        exact iInf₂_le_of_le i.val hid le_rfl
      rw [hmin] at hc
      exact (show oracleNatComplexity A j ≤ oracleNatComplexity A i.val by exact_mod_cast hc).trans i.2
  change IsOpen {x : PlanePoint | precisionComplexityNat P A x δ ≤ m}
  rw [he]
  exact isOpen_iUnion fun _ => Metric.isOpen_ball

private theorem measurable_precisionComplexityNat (A : Set ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Measurable (fun x : PlanePoint => precisionComplexityNat (euclideanPresentation 2) A x δ) := by
  apply measurable_to_countable'
  intro m
  let f (x : PlanePoint) := precisionComplexityNat (euclideanPresentation 2) A x δ
  change MeasurableSet {x | f x = m}
  cases m with
  | zero =>
    have he : {x | f x = 0} = {x | f x ≤ 0} := by
      ext x
      change f x = 0 ↔ f x ≤ 0
      omega
    rw [he]
    exact (isOpen_precisionComplexity_sublevel A δ hδ 0).measurableSet
  | succ m =>
    have he : {x | f x = m + 1} = {x | f x ≤ m + 1} \ {x | f x ≤ m} := by
      ext x
      change f x = m + 1 ↔ f x ≤ m + 1 ∧ ¬ f x ≤ m
      omega
    rw [he]
    exact (isOpen_precisionComplexity_sublevel A δ hδ (m + 1)).measurableSet.diff
      (isOpen_precisionComplexity_sublevel A δ hδ m).measurableSet

private def retainsAt (A J : Set ℕ) (c : ℝ) (r : ℕ) (y : PlanePoint) : Prop :=
  (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2) J y (dyadicRadius r) : ℝ) +
      c * Real.logb 2 ((r : ℝ) + 2) + c

private theorem log_precision_nonneg (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])

private theorem oracleRetention_iff_natural (A J : Set ℕ) (y : PlanePoint) :
    OracleRetention A J y ↔ ∃ c R : ℕ, ∀ r, R ≤ r → retainsAt A J c r y := by
  constructor
  · rintro ⟨c, _, R, hR⟩
    obtain ⟨k, hk⟩ := exists_nat_ge c
    refine ⟨k, R, fun r hr => ?_⟩
    have h := mul_le_mul_of_nonneg_right hk (log_precision_nonneg r)
    unfold retainsAt
    linarith only [hR r hr, hk, h]
  · rintro ⟨k, R, hR⟩
    exact ⟨k, Nat.cast_nonneg _, R, hR⟩

/-- The points retaining precision complexity between two prescribed oracles form a Borel set. -/
theorem measurableSet_oracleRetention (A J : Set ℕ) : MeasurableSet {y | OracleRetention A J y} := by
  have he : {y | OracleRetention A J y} =
      ⋃ c : ℕ, ⋃ R : ℕ, ⋂ r : {r : ℕ // R ≤ r}, {y | retainsAt A J c r.val y} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_iInter, oracleRetention_iff_natural]
    exact ⟨fun ⟨c, R, h⟩ => ⟨c, R, fun r => h r.val r.2⟩,
      fun ⟨c, R, h⟩ => ⟨c, R, fun r hr => h ⟨r, hr⟩⟩⟩
  rw [he]
  refine MeasurableSet.iUnion (fun c => MeasurableSet.iUnion (fun R => MeasurableSet.iInter (fun r => ?_)))
  have hδ : 0 < dyadicRadius r.val := by unfold dyadicRadius; positivity
  have hcast := measurable_of_countable (fun n : ℕ => (n : ℝ))
  exact measurableSet_le (hcast.comp (measurable_precisionComplexityNat A _ hδ))
    (((hcast.comp (measurable_precisionComplexityNat J _ hδ)).add measurable_const).add measurable_const)

/-- Retention of address prefixes gives retention of planar precision
complexity for the pushforward measure. -/
theorem oracleRetention_ae_map_translatedPoint (ν : Measure Address) (z : Fin 2 → ℤ) (A J : Set ℕ)
    (h : ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ a ∂ν, ∃ R : ℕ, ∀ r, R ≤ r →
      (oracleComplexity A (frostmanAddressCode a r) : ℝ) ≤
        (oracleComplexity J (frostmanAddressCode a r) : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c) :
    ∀ᵐ y ∂ν.map (frostmanTranslatedPoint z), OracleRetention A J y := by
  have hf := (continuous_frostmanTranslatedPoint z).measurable
  apply (ae_map_iff hf.aemeasurable (measurableSet_oracleRetention A J)).mpr
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨CA, hCA, hA⟩ := frostmanAddress_precisionComplexity_equiv A z
  obtain ⟨CJ, hCJ, hJ⟩ := frostmanAddress_precisionComplexity_equiv J z
  filter_upwards [h] with a ha
  obtain ⟨R, hR⟩ := ha
  refine ⟨c + 12 + CA + CJ, by positivity, R, fun r hr => ?_⟩
  have hlog := log_precision_nonneg r
  nlinarith only [(hA a r).2, (hJ a r).1, hR r hr,
    mul_nonneg hCA hlog, mul_nonneg hCJ hlog]

/-- Symbolic retention for the optimizing array of any rational cylinder
caps computable in the prescribed oracle and cleared by the grid denominator. -/
def FrostmanEntropyGridRetention (A : Set ℕ) : Prop :=
  ∀ (cap : ℕ × ℕ → ℚ), ComputableIn {charOracle A} cap →
    (∀ N k, k ≤ N → ∀ i < 4 ^ k, ∃ b : ℤ, ((2 ^ (2 * N) : ℕ) : ℚ) * cap (k, i) = b) →
    ∀ (P : FrostmanCDFArray), (∀ N, P ∈ frostmanCDFStage (fun k i => cap (k, i.val)) N) →
    frostmanCDFScore P ∈ Set.Icc 0 3 →
    ∀ (q : ∀ n : ℕ, FrostmanCDFLevel (n + 1)),
      (∀ n, FrostmanCDFFeasible (fun k i => cap (k, i.val)) (q n) ∧
        ∀ C : FrostmanCDFLevel (n + 1), FrostmanCDFFeasible (fun k i => cap (k, i.val)) C →
          frostmanCDFTerminalScore C ≤ frostmanCDFTerminalScore (q n)) →
      Tendsto (fun n => frostmanCDFTerminalScore (q n) + frostmanEntropyTail n)
        atTop (𝓝 (frostmanCDFScore P)) →
      ∀ J : Set ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ a ∂frostmanCDFMeasure P,
        ∃ R : ℕ, ∀ r, R ≤ r →
          (oracleComplexity A (frostmanAddressCode a r) : ℝ) ≤
            (oracleComplexity J (frostmanAddressCode a r) : ℝ) +
              c * Real.logb 2 ((r : ℝ) + 2) + c

/-- The effective compactness oracle and symbolic retention give one
subcritical Frostman measure with retention against every fixed oracle. -/
theorem exists_frostmanMeasure_with_oracleRetention_of_grid {K : Set PlanePoint} {A : Set ℕ}
    (hK : EffectivelyCompactIn 2 A K) (u : ℚ) (hu : 0 < (u : ℝ)) (hu₂ : u ≤ 2)
    (hdim : ENNReal.ofReal (u : ℝ) < dimH K) (hgrid : FrostmanEntropyGridRetention A) :
    ∃ m : FrostmanMeasureWitness K ⟨(u : ℝ), hu.le⟩,
      ∀ J : Set ℕ, ∀ᵐ y ∂m.measure, OracleRetention A J y := by
  let t : ℝ≥0 := ⟨(u : ℝ), hu.le⟩
  have ht : 0 < t := hu
  have htdim : (t : ℝ≥0∞) < dimH K := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact hdim
  obtain ⟨initial⟩ := frostmanLemma K hK.1 t ht htdim
  obtain ⟨z, ν, hν, hsupp, C, hC, hcyl⟩ := initial.exists_address_lift hK.1.isClosed
  let _ : IsProbabilityMeasure ν := hν
  obtain ⟨T, hT, -, hpath⟩ := hK.exists_frostmanAddressTree z
  obtain ⟨M, hM⟩ := exists_nat_ge C
  have hMpos : 0 < (M : ℝ) := hC.trans_le hM
  have huQ : 0 ≤ u := by exact_mod_cast hu.le
  let b := frostmanTreeCap T M u
  let cap (n : ℕ) (i : Fin (4 ^ n)) := b (n, i.val)
  have hcap_lower (n : ℕ) (i : Fin (4 ^ n)) :
      (ν {a : Address | frostmanAddressRank a n = i.val}).toReal ≤ (frostmanAddressCap M u n : ℝ) := by
    have hm := hcyl (frostmanRankWord n i)
    rw [wordCell_frostmanRankWord, frostmanRankWord_depth] at hm
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    have hnonneg : 0 ≤ C * side n ^ (t : ℝ) := mul_nonneg hC.le (Real.rpow_nonneg (side_pos n).le _)
    rw [ENNReal.toReal_ofReal hnonneg] at hreal
    exact hreal.trans ((mul_le_mul_of_nonneg_right hM
      (Real.rpow_nonneg (side_pos n).le _)).trans (frostmanAddressCap_bounds M huQ n).1)
  have hνtree : ∀ᵐ a : Address ∂ν, ∀ n, T (n, frostmanAddressRank a n) = true :=
    hsupp.mono fun a ha => (hpath a).mpr ha
  have hfeas (n : ℕ) : ∃ D : FrostmanCDFLevel (n + 1), FrostmanCDFFeasible cap D :=
    exists_frostmanCDFFeasible_of_addressMeasure_tree ν T (fun k _ => frostmanAddressCap M u k)
      hνtree hcap_lower (n + 1)
  obtain ⟨P, hP, -, hscore, q, hq, -, hlim⟩ := exists_frostmanCDFEntropy_maximizers cap hfeas
  have hzero (n : ℕ) (i : Fin (4 ^ n)) (hi : T (n, i.val) = false) : cap n i = 0 := by
    simp [cap, b, frostmanTreeCap, hi]
  have hcap_upper (n : ℕ) (i : Fin (4 ^ n)) : (cap n i : ℝ) ≤ (2 * (M : ℝ)) * side n ^ (u : ℝ) := by
    cases hi : T (n, i.val) with
    | false =>
      rw [hzero n i hi, Rat.cast_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (side_pos n).le _)
    | true => simpa [cap, b, frostmanTreeCap, hi] using (frostmanAddressCap_bounds M huQ n).2
  obtain ⟨m, hm⟩ := exists_frostmanMeasureWitness_of_CDF hK.1.isClosed z ht
    (show 0 < 2 * (M : ℝ) by positivity) hP T hzero hcap_upper hpath
  refine ⟨m, fun J => ?_⟩
  rw [hm]
  apply oracleRetention_ae_map_translatedPoint
  exact hgrid b (frostmanTreeCap_computableIn hT M u)
    (fun N k hk i _ => frostmanTreeCap_integral T M hu₂ N k hk i)
    P hP hscore q hq hlim J

end Kolmogorov.PointToSet
