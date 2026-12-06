/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.MetricOuterMeasureSemimeasure
import KolmogorovMathlib.Oracle.KraftChaitin

/-! # Relative program-sum domination

Stull, arXiv:2101.11152v2, Lemma 10. Strict dyadic thresholds are
enumerated in the supplied oracle, not in a stronger oracle.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open Kolmogorov
open Kolmogorov.ComputableReals
open MeasureTheory

private noncomputable def binaryWeight (k : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ k

private theorem binaryWeight_anti : Antitone binaryWeight :=
  fun _ _ hk ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) hk

private theorem exists_binaryWeight_lt {w : ℝ≥0∞} (hw : 0 < w) (hf : w ≠ ⊤) :
    ∃ k, binaryWeight k < w := by
  have hr : 0 < w.toReal := ENNReal.toReal_pos hw.ne' hf
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hr (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨k, ?_⟩
  rw [← ENNReal.ofReal_toReal hf]
  have hb : binaryWeight k = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    unfold binaryWeight
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hb]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hk

private theorem binaryWeight_succ (k : ℕ) :
    2 * binaryWeight (k + 1) = binaryWeight k := by
  unfold binaryWeight
  rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem binaryWeight_tail (w : ℝ≥0∞) (hf : w ≠ ⊤) :
    (∑' k : {k : ℕ // binaryWeight k < w}, binaryWeight k.val) ≤ 2 * w := by
  by_cases hw : w = 0
  · subst w
    have : IsEmpty {k : ℕ // binaryWeight k < 0} :=
      ⟨fun k ↦ not_lt_zero k.property⟩
    simp
  · classical
    let hex := exists_binaryWeight_lt (bot_lt_iff_ne_bot.mpr hw) hf
    let k := Nat.find hex
    have hk : binaryWeight k < w := Nat.find_spec hex
    have htail (j : ℕ) : binaryWeight j < w ↔ k ≤ j :=
      ⟨Nat.find_min' hex, fun hj ↦ (binaryWeight_anti hj).trans_lt hk⟩
    let e : ℕ ≃ {j : ℕ // binaryWeight j < w} :=
      { toFun := fun j ↦ ⟨k+j, (htail _).mpr (Nat.le_add_right k j)⟩
        invFun := fun j ↦ j.val-k
        left_inv := fun j ↦ Nat.add_sub_cancel_left k j
        right_inv := fun ⟨j,hj⟩ ↦ Subtype.ext (Nat.add_sub_cancel' ((htail _).mp hj)) }
    rw [(Equiv.tsum_eq e _).symm]
    change (∑' j : ℕ, binaryWeight (k+j)) ≤ _
    simp_rw [binaryWeight, pow_add]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]
    exact mul_le_mul_right hk.le _

private theorem binaryWeight_close {w : ℝ≥0∞} (hw : 0 < w) (hle : w ≤ 1) :
    ∃ k, binaryWeight k < w ∧ w ≤ 2 * binaryWeight k := by
  classical
  let hex := exists_binaryWeight_lt hw (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
  let k := Nat.find hex
  have hk : binaryWeight k < w := Nat.find_spec hex
  have hkpos : k ≠ 0 := by
    intro hz
    have := (show (1 : ℝ≥0∞) < w by simpa [hz, binaryWeight] using hk)
    exact (not_lt_of_ge hle) this
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
  refine ⟨k,hk,?_⟩
  rw [hj, binaryWeight_succ]
  exact le_of_not_gt (Nat.find_min hex (by omega : j < k))

private theorem computable_binaryRatWeight :
    Computable (fun k : ℕ ↦ (2 : ℚ)⁻¹ ^ k) := by
  refine computable_of_num_den (Computable.const (1 : ℤ)) comp_pow
    (fun k ↦ by positivity) (fun k ↦ ?_)
  rw [inv_pow, Nat.cast_pow]
  norm_num

private theorem threshold_isRE {α : Type*} [Primcodable α] (A : Set ℕ)
    (p : α → ℝ≥0∞) (hf : ∀ a, p a ≠ ⊤)
    (hp : IsLowerSemicomputableIn A (fun a ↦ (p a).toReal)) :
    IsREIn A (fun j : α × ℕ ↦ binaryWeight j.2 < p j.1) := by
  have hmap : Computable (fun j : α × ℕ ↦ (j.1, (2 : ℚ)⁻¹ ^ j.2)) :=
    Computable.fst.pair (computable_binaryRatWeight.comp Computable.snd)
  have h := hp.comp hmap.computableIn
  convert h using 2
  rename_i j
  have hb : binaryWeight j.2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (by simpa [binaryWeight] using binaryWeight_anti (Nat.zero_le j.2))
  rw [← ENNReal.toReal_lt_toReal hb (hf j.1)]
  simp [binaryWeight, ENNReal.toReal_pow, ENNReal.toReal_inv]

private theorem shiftedRequestMass_le {α : Type*} (code : α → BitString)
    (p : α → ℝ≥0∞) (b : ℕ) (e : ℕ → Option (α × ℕ))
    (hvalid : ∀ s j, e s = some j → binaryWeight j.2 < p j.1)
    (hinj : ∀ s t r, e s = some r → e t = some r → s = t) :
    oracleRequestMass (fun s ↦ (e s).map fun j ↦ (code j.1,j.2+b)) ≤
      (∑' a : α, ∑' n : {n : ℕ // binaryWeight n < p a}, binaryWeight n.val) *
      binaryWeight b := by
  classical
  let S := {s : ℕ // (e s).isSome}
  let r (s : S) := (e s.val).get s.property
  have hr (s : S) : e s.val = some (r s) := (Option.some_get s.property).symm
  let f : S → Σ a : α, {n : ℕ // binaryWeight n < p a} := fun s ↦
    ⟨(r s).1, ⟨(r s).2, hvalid s.val (r s) (hr s)⟩⟩
  have hf : Function.Injective f := by
    intro s t hst
    have heq : r s = r t := Prod.ext
      (congrArg Sigma.fst hst) (congrArg (fun p ↦ p.2.val) hst)
    exact Subtype.ext (hinj s.val t.val (r s) (hr s)
      ((hr t).trans (congrArg some heq.symm)))
  have hmass : oracleRequestMass (fun s ↦ (e s).map fun j ↦ (code j.1,j.2+b)) =
      ∑' s : S, binaryWeight ((r s).2+b) := by
    unfold oracleRequestMass
    rw [← tsum_subtype_eq_of_support_subset (s := {s | (e s).isSome})]
    · apply tsum_congr
      intro s
      dsimp only
      rw [hr s]
      rfl
    · intro s hs
      change ((e s).map fun j ↦ (code j.1,j.2+b)).elim 0
        (fun j ↦ (2 : ℝ≥0∞)⁻¹ ^ j.2) ≠ 0 at hs
      cases he : e s with
      | none => simp [he] at hs
      | some r => simp [he]
  rw [hmass, ← ENNReal.tsum_sigma]
  simp_rw [show ∀ j, binaryWeight (j+b) = binaryWeight j * binaryWeight b from
    fun j ↦ pow_add _ j b, ENNReal.tsum_mul_right]
  exact mul_le_mul_left
    (ENNReal.tsum_comp_le_tsum_of_injective hf (fun j ↦ binaryWeight j.2.val)) _

private theorem binaryWeight_finite_scale (M : ℝ≥0∞) (hM : M ≠ ⊤) :
    ∃ b : ℕ, 2 * M * binaryWeight b ≤ 1 := by
  have ht : 2 * M ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hM
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (2*M).toReal (by norm_num : (1 : ℝ) < 2)
  have hle : 2 * M ≤ (2 : ℝ≥0∞) ^ b := by
    have hh := ENNReal.ofReal_le_ofReal hb.le
    rwa [ENNReal.ofReal_toReal ht, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at hh
  refine ⟨b, (mul_le_mul_left hle _).trans ?_⟩
  unfold binaryWeight
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

private theorem binaryWeight_le_apriori (A : Set ℕ) (x : BitString) :
    binaryWeight (oracleComplexity A x) ≤ aprioriMeasure (optimalOraclePrefix A) x [] := by
  have h := complexityWeight_KP_le_aprioriMeasure (optimalOraclePrefix A) x []
  have hh : KP (optimalOraclePrefix A) x [] = (oracleComplexity A x : ℕ∞) :=
    (oraclePrefixComplexity_coe A x []).symm
  rw [hh] at h
  exact h

/-- Any pointwise-bounded finite mass whose rational lower cuts are enumerable
in A is dominated by the actual optimal A-oracle program-sum mass after any
computable output coding. The multiplicative constant precedes all outputs. -/
theorem oracle_apriori_dominates_finite_mass {α : Type*} [Primcodable α] (A : Set ℕ)
    (code : α → BitString) (hcode : Computable code) (p : α → ℝ≥0∞)
    (hp1 : ∀ a, p a ≤ 1) (hfin : (∑' a, p a) < ⊤)
    (hp : IsLowerSemicomputableIn A (fun a ↦ (p a).toReal)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ a, c * p a ≤ aprioriMeasure (optimalOraclePrefix A) (code a) [] := by
  have hf : ∀ a, p a ≠ ⊤ := fun a ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hp1 a)
  obtain ⟨e, henum, hinj⟩ := relative_enumeration_injective A _ (threshold_isRE A p hf hp)
  obtain ⟨b,hb⟩ := binaryWeight_finite_scale _ hfin.ne
  let req (s : ℕ) := (e s).map fun j ↦ (code j.1,j.2+b)
  have hmap : Computable (fun j : α × ℕ ↦ (code j.1,j.2+b)) :=
    (hcode.comp Computable.fst).pair
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const b))
  have hmap' : Computable (fun o : Option (α × ℕ) ↦ o.map fun j ↦ (code j.1,j.2+b)) :=
    Computable.option_map Computable.id (hmap.comp Computable.snd).to₂
  have hreq : ComputableIn {charOracle A} req := hmap'.computableIn.comp henum.1
  have hvalid (s : ℕ) (j : α × ℕ) (hj : e s = some j) : binaryWeight j.2 < p j.1 :=
    (henum.2 j).mpr ⟨s,hj⟩
  have hmass : oracleRequestMass req ≤ 1 := by
    apply (shiftedRequestMass_le code p b e hvalid hinj).trans
    have hsum := ENNReal.tsum_le_tsum (fun a ↦ binaryWeight_tail (p a) (hf a))
    rw [ENNReal.tsum_mul_left] at hsum
    exact (mul_le_mul_left hsum _).trans hb
  obtain ⟨c, hc⟩ := oracle_kraftChaitin_bound A req hreq hmass
  refine ⟨binaryWeight (b+c+1), by exact bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (by norm_num)), fun a ↦ ?_⟩
  by_cases hz : p a = 0
  · simp [hz]
  obtain ⟨k,hk,hnear⟩ := binaryWeight_close (bot_lt_iff_ne_bot.mpr hz) (hp1 a)
  obtain ⟨s,hs⟩ := (henum.2 (a,k)).mp hk
  have hreqs : req s = some (code a,k+b) := by simp [req,hs]
  calc
    binaryWeight (b+c+1) * p a ≤ binaryWeight (b+c+1) * (2 * binaryWeight k) :=
      mul_le_mul_right hnear _
    _ = binaryWeight (k+b+c) := by
      rw [← mul_assoc, mul_comm (binaryWeight (b+c+1)) 2, binaryWeight_succ]
      unfold binaryWeight
      rw [mul_comm, ← pow_add, ← Nat.add_assoc]
    _ ≤ binaryWeight (oracleComplexity A (code a)) :=
      binaryWeight_anti (hc s (code a) (k+b) hreqs)
    _ ≤ aprioriMeasure (optimalOraclePrefix A) (code a) [] := binaryWeight_le_apriori A _

/-- Stull, Lemma 10, for the positive-scale full-lattice mass of Proposition 9:
every oracle that lower-semicomputes the mass has proportional universal
program-sum mass at every rational output code. -/
theorem oracle_apriori_dominates_dyadicCenterSemimeasure (n : ℕ) (hn : 0 < n)
    (μ : MeasureTheory.OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hμ : borel (EuclideanSpace ℝ (Fin n)) ≤ μ.caratheodory)
    (hne : μ E ≠ 0) (hfin : μ E ≠ ⊤) (A : Set ℕ)
    (hp : IsLowerSemicomputableIn A
      (fun q ↦ (dyadicCenterSemimeasure n μ E q).toReal)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ q, c * dyadicCenterSemimeasure n μ E q ≤
      aprioriMeasure (optimalOraclePrefix A) (rationalEuclideanVectorCode n q) [] := by
  obtain ⟨hp1, hmass, _⟩ := dyadicCenterSemimeasure_finite_and_relative_lsc n hn μ E hμ hne hfin
  exact oracle_apriori_dominates_finite_mass A _ (rationalEuclideanVectorCode_computable n) _
    hp1 hmass hp

end Kolmogorov.PointToSet
