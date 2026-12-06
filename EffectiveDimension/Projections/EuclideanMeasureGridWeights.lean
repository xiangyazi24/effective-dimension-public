/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedMeasureRequestOracle
import EffectiveDimension.Distance.PinnedMeasureDyadicBudget
import EffectiveDimension.Distance.PinnedMeasureDeficit
import EffectiveDimension.Distance.PinnedGridAtoms

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal Computability

/-- Dyadic grid codes form Borel atoms in every finite Euclidean
dimension. The construction uses integer coordinate floors. -/
theorem euclideanGridCode_measurableSet_fibre (n r : ℕ) (w : BitString) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin n) |
      rationalEuclideanVectorCode n (realDyadicGrid y r) = w} := by
  let z (y : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
    fun i => ⌊y i * (2 : ℝ)^r⌋
  let decode (q : Fin n → ℤ) : Fin n → ℚ :=
    fun i => (q i : ℚ) / (2 : ℚ)^r
  let S : Set (Fin n → ℤ) := {q | rationalEuclideanVectorCode n (decode q) = w}
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hf : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable' (f := (Int.floor : ℝ → ℤ)) fun (x : ℤ) => by
      simpa only [Int.preimage_floor_singleton] using
        (measurableSet_Ico (a := (x : ℝ)) (b := (x : ℝ) + 1))
  have hz : Measurable z := Measurable.of_eval fun i =>
    hf.comp ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.mul_const _)
  have heq (y : EuclideanSpace ℝ (Fin n)) : decode (z y) = realDyadicGrid y r := by
    funext i
    simp [z, decode, realDyadicGrid, realDyadicFloor]
  have hpre : z ⁻¹' S =
      {y : EuclideanSpace ℝ (Fin n) | rationalEuclideanVectorCode n (realDyadicGrid y r) = w} := by
    ext y
    change (rationalEuclideanVectorCode n (decode (z y)) = w) ↔ _
    rw [heq]
    rfl
  rw [← hpre]
  exact hz hS

/-- Dyadic grid atoms partition finite Euclidean space, with unused
codes contributing zero mass. -/
theorem euclideanGridCode_tsum_fibres (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (r : ℕ) :
    (∑' w : BitString, μ {y : EuclideanSpace ℝ (Fin n) |
      rationalEuclideanVectorCode n (realDyadicGrid y r) = w}) = μ univ := by
  let S (w : BitString) :=
    {y : EuclideanSpace ℝ (Fin n) | rationalEuclideanVectorCode n (realDyadicGrid y r) = w}
  have hU : (⋃ w : BitString, S w) = univ := by
    refine eq_univ_of_forall fun y => ?_
    exact mem_iUnion.mpr ⟨rationalEuclideanVectorCode n (realDyadicGrid y r), rfl⟩
  have hD : Pairwise (fun a b => Disjoint (S a) (S b)) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.symm.trans hb)
  calc
    _ = μ (⋃ w : BitString, S w) :=
      (measure_iUnion hD (euclideanGridCode_measurableSet_fibre n r)).symm
    _ = _ := by rw [hU]

private theorem gridWeight_halfCancel (b : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ b * 2 ^ b = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

private theorem pinnedScale_unitBudget :
    ∃ b : ℕ, (∑' r, (2 : ℝ≥0∞)⁻¹ ^ (pinnedMeasureScale r + b)) ≤ 1 := by
  obtain ⟨b, hb⟩ := ENNReal.exists_nat_gt pinnedMeasureScale_mass.ne
  have hpow : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ pinnedMeasureScale r) ≤ (2 : ℝ≥0∞)^b :=
    hb.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le)
  refine ⟨b, ?_⟩
  simp_rw [pow_add, mul_comm _ ((2 : ℝ≥0∞)⁻¹ ^ b)]
  rw [ENNReal.tsum_mul_left, ← gridWeight_halfCancel b]
  exact mul_le_mul_right hpow _

private noncomputable def requestAt (z : ℕ × BitString → ℝ≥0∞) (ℓ : ℕ × BitString → ℕ)
    (p : ℕ × BitString) : Option (BitString × ℕ) :=
  if z p = 0 then none else some (p.2, ℓ p)

private noncomputable def reqWeight (req : Option (BitString × ℕ)) : ℝ≥0∞ :=
  req.elim 0 (fun u => (2 : ℝ≥0∞)⁻¹ ^ u.2)

private theorem extend_request_mass (r : ℕ × BitString → Option (BitString × ℕ)) :
    oracleRequestMass (Function.extend Encodable.encode r (fun _ => none)) =
      ∑' p, reqWeight (r p) := by
  have henc : Function.Injective (Encodable.encode : ℕ × BitString → ℕ) :=
    Encodable.encode_injective
  rw [← tsum_extend_zero henc (fun p => reqWeight (r p))]
  unfold oracleRequestMass
  apply tsum_congr
  intro j
  change reqWeight (Function.extend Encodable.encode r (fun _ => none) j) =
    Function.extend Encodable.encode (fun p => reqWeight (r p)) 0 j
  by_cases h : j ∈ Set.range (Encodable.encode : ℕ × BitString → ℕ)
  · obtain ⟨p,rfl⟩ := h
    rw [henc.extend_apply, henc.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    rfl

/-- Integer dyadic requests realize a common oracle above any base for the
grid atoms of a subprobability measure. The oracle may use the measure
non-effectively, and does not depend on a pin or on the later joined oracle. -/
theorem euclideanMeasureGridWeights (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ univ ≤ 1)
    (A : Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧ ∃ b : ℕ,
      ∀ r w, μ {y : EuclideanSpace ℝ (Fin n) | rationalEuclideanVectorCode n (realDyadicGrid y r) = w}
        ≤ (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity B w - (pinnedMeasureScale r + b)) := by
  classical
  obtain ⟨b, hb⟩ := pinnedScale_unitBudget
  let cell (p : ℕ × BitString) :=
    μ {y : EuclideanSpace ℝ (Fin n) | rationalEuclideanVectorCode n (realDyadicGrid y p.1) = p.2}
  let k (r : ℕ) := pinnedMeasureScale r + b
  let w (p : ℕ × BitString) := cell p * (2 : ℝ≥0∞)⁻¹ ^ k p.1
  have hc (p : ℕ × BitString) : cell p ≤ 1 :=
    (measure_mono (subset_univ _)).trans hμ
  have hw1 (p : ℕ × BitString) : w p ≤ 1 := by
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ k p.1 ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    exact (mul_le_mul' (hc p) hpow).trans_eq (by simp)
  have chooseLength (p : ℕ × BitString) : ∃ ℓ : ℕ,
      w p ≠ 0 → (2 : ℝ≥0∞)⁻¹ ^ ℓ ≤ w p ∧ w p ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ ℓ := by
    by_cases h : w p = 0
    · exact ⟨0, fun hn => False.elim (hn h)⟩
    · obtain ⟨l,h1,h2⟩ := pinnedDyadicWeightLength h (hw1 p)
      exact ⟨l, fun _ => ⟨h1,h2⟩⟩
  choose ℓ hℓ using chooseLength
  let orig := requestAt w ℓ
  let req := Function.extend Encodable.encode orig (fun _ => none)
  have hmass : oracleRequestMass req ≤ 1 := by
    rw [show oracleRequestMass req = ∑' p, reqWeight (orig p) from extend_request_mass orig]
    calc
      _ ≤ ∑' p, w p := by
        apply ENNReal.tsum_le_tsum
        intro p
        by_cases h : w p = 0
        · simp [orig, requestAt, h, reqWeight]
        · simpa [orig, requestAt, h, reqWeight] using (hℓ p h).1
      _ ≤ 1 := by
        rw [ENNReal.tsum_prod']
        refine (ENNReal.tsum_le_tsum fun r => ?_).trans hb
        show (∑' u : BitString, cell (r,u) * (2 : ℝ≥0∞)⁻¹ ^ k r) ≤
          (2 : ℝ≥0∞)⁻¹ ^ k r
        simp_rw [mul_comm (cell _)]
        rw [ENNReal.tsum_mul_left]
        have hrow : (∑' u : BitString, cell (r,u)) ≤ 1 := by
          rw [show (∑' u : BitString, cell (r,u)) = μ univ from euclideanGridCode_tsum_fibres n μ r]
          exact hμ
        simpa only [mul_one] using mul_le_mul_right hrow ((2 : ℝ≥0∞)⁻¹ ^ k r)
  obtain ⟨B,hAB,c,hcpl⟩ := pinnedRequestOracle A req hmass
  refine ⟨B,hAB,b+c+1,?_⟩
  intro r u
  let p : ℕ × BitString := (r,u)
  let pad := pinnedMeasureScale r + (b+c+1)
  change cell p ≤ (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity B u - pad)
  by_cases hz : cell p = 0
  · simp [hz]
  by_cases hk : oracleComplexity B u ≤ pad
  · simpa only [Nat.sub_eq_zero_of_le hk, pow_zero] using hc p
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
  have hw : w p ≠ 0 := mul_ne_zero hz (pow_ne_zero _ hhalf)
  have hrq : req (Encodable.encode p) = some (u, ℓ p) := by
    change Function.extend Encodable.encode orig (fun _ => none) (Encodable.encode p) = _
    rw [Encodable.encode_injective.extend_apply]
    simp [orig, requestAt, hw, p]
  have hK := hcpl (Encodable.encode p) u (ℓ p) hrq
  let q := oracleComplexity B u - pad
  have hq : q + k r + 1 ≤ ℓ p := by
    dsimp only [q,k,pad]
    dsimp only [pad] at hk
    omega
  have hw_bound : w p ≤ (2 : ℝ≥0∞)⁻¹ ^ q * (2 : ℝ≥0∞)⁻¹ ^ k r := by
    calc
      w p ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ ℓ p := (hℓ p hw).2
      _ ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ (q + k r + 1) :=
        mul_le_mul_right (pow_le_pow_of_le_one (by positivity) (by norm_num) hq) 2
      _ = _ := by
        rw [pow_succ, ← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one, pow_add]
  change cell p * (2 : ℝ≥0∞)⁻¹ ^ k r ≤ _ at hw_bound
  calc
    cell p = (cell p * (2 : ℝ≥0∞)⁻¹ ^ k r) * 2 ^ k r := by rw [mul_assoc, gridWeight_halfCancel, mul_one]
    _ ≤ ((2 : ℝ≥0∞)⁻¹ ^ q * (2 : ℝ≥0∞)⁻¹ ^ k r) * 2 ^ k r :=
      mul_le_mul_left hw_bound _
    _ = (2 : ℝ≥0∞)⁻¹ ^ q := by rw [mul_assoc, gridWeight_halfCancel, mul_one]

end Kolmogorov.PointToSet
