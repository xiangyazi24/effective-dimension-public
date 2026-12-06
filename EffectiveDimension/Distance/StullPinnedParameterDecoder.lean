/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareFibres
import EffectiveDimension.Distance.StullPinnedSquareParameter
import EffectiveDimension.Distance.CholakProjectionRelations
import EffectiveDimension.Distance.CholakProjectionTrueCentre
import EffectiveDimension.Oracle.UniformSelection
import EffectiveDimension.Products.InterleavedBinaryWords

/-!
# Reading reserved digits from a pin

Stull, arXiv:2207.12501v2, Lemma 30. At the interleaved pins, the
first-coordinate binary expansion carries the parameter at the even
zero-based positions. Both bits recur there, so an arbitrarily accurate
point name settles every finite prefix by a strict interval test.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Set
open scoped Computability Topology

noncomputable section

private theorem halfMask_not_mem_even (j : ℕ) : 2 * j ∉ hamelCantorMask (1/2) := by
  have h₀ : ⌊(1/2 : ℝ) * ((2 * j : ℕ) : ℝ)⌋ = (j : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have h₁ : ⌊(1/2 : ℝ) * ((2 * j + 1 : ℕ) : ℝ)⌋ = (j : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  change ¬ ⌊(1/2 : ℝ) * ((2 * j : ℕ) : ℝ)⌋ < ⌊(1/2 : ℝ) * ((2 * j + 1 : ℕ) : ℝ)⌋
  rw [h₀, h₁]
  exact lt_irrefl _

private theorem exists_pin_coordinate_digits {parameter : CantorSeq} {x : PlanePoint}
    (hx : x ∈ pinnedInterleavedPinSet parameter) :
    ∃ w : CantorSeq, x 0 = cantorReal w ∧ ∀ j, w (2*j) = parameter j := by
  classical
  obtain ⟨p, hp, z, hz, rfl⟩ := (euclideanProductSet_mem_iff 1 1 _ _ x).mp hx
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
  obtain ⟨u, _, rfl⟩ := hz
  obtain ⟨v, hv⟩ := (mem_binaryImage_iff (hamelCantorMask (1/2)) t).mp ht
  let w : CantorSeq := fun i => if i ∈ hamelCantorMask (1/2) then v i else parameter (i/2)
  refine ⟨w, ?_, fun j => ?_⟩
  · change lineParameters (t + pinnedInterleavedParameter parameter) u 0 = cantorReal w
    rw [lineParameters_zero, ← hv, binaryReal_eq_cantorReal, pinnedInterleavedParameter]
    simp only [cantorReal_eq_tsum_bitTerm]
    rw [← (summable_bitTerm _).tsum_add (summable_bitTerm _)]
    apply tsum_congr
    intro i
    by_cases hi : i ∈ hamelCantorMask (1/2)
    · simp only [w, bitTerm, ite_eq_left hi, Bool.false_eq_true, ite_false, add_zero]
    · simp only [w, bitTerm, ite_eq_right hi, Bool.false_eq_true, ite_false, zero_add]
  · have h : 2 * j / 2 = j := by omega
    simp only [w, ite_eq_right (halfMask_not_mem_even j), h]

private def pinRadius (r : ℕ) : ℚ := 1 / (2 : ℚ)^r

private theorem pinRadius_computable : Computable pinRadius := by
  refine computable_of_num_den (Computable.const (1 : ℤ)) comp_pow
    (fun r => pow_pos (by decide) r) (fun r => ?_)
  simp only [pinRadius, Int.cast_one, Nat.cast_pow, Nat.cast_ofNat]

private theorem pinRadius_cast (r : ℕ) : (pinRadius r : ℝ) = dyadicRadius r := by
  simp only [pinRadius, one_div, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
    dyadicRadius, inv_pow]

private theorem pinCell_right (w : BitString) :
    (dyLeft w : ℝ) + (pinRadius w.length : ℝ) = (dyRight w : ℝ) := by
  rw [pinRadius_cast, dyadicRadius]
  linarith only [dyRight_sub_dyLeft w]

private theorem cantorReal_strict_prefix_cell (w : CantorSeq)
    (hw : ∀ N b, ∃ j, N ≤ j ∧ w j = b) (r : ℕ) :
    (dyLeft (cantorPrefix w r) : ℝ) < cantorReal w ∧
      cantorReal w < (dyRight (cantorPrefix w r) : ℝ) := by
  constructor
  · obtain ⟨j, hj, hbit⟩ := hw r true
    have hs := (summable_nat_add_iff r).mpr (summable_bitTerm w)
    have hpos : 0 < ∑' i, bitTerm w (i + r) := by
      have hterm : 0 < bitTerm w (j - r + r) := by
        rw [Nat.sub_add_cancel hj, bitTerm, ite_eq_left hbit]
        positivity
      exact hterm.trans_le (hs.le_tsum (j-r) (fun i _ => bitTerm_nonneg w (i+r)))
    have hsplit := (summable_bitTerm w).sum_add_tsum_nat_add r
    rw [cantorReal_eq_tsum_bitTerm, ← hsplit, ← dyLeft_cantorPrefix]
    exact lt_add_of_pos_right _ hpos
  · have hi := binaryReal_prefix_strict_upper w (fun N => hw N false) r
    rw [binaryReal_eq_cantorReal, binaryPrefix_eq_cantorPrefix] at hi
    have hleft : ((bitsValue (cantorPrefix w r) : ℚ) : ℝ) =
        (dyLeft (cantorPrefix w r) : ℝ) := by
      rw [dyLeft_cantorPrefix, bitsValue_cantorPrefix]
      push_cast
      exact Finset.sum_congr rfl (fun i _ => by cases h : w i <;> simp [bitTerm, h])
    rw [hleft] at hi
    rw [← pinCell_right, cantorPrefix_length]
    simpa only [pinRadius, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hi

private def pinCoordinateApprox (x : PlanePoint) (k : ℕ) : ℚ :=
  Cholak.indexVector (euclideanPointIndex x k) 0

private theorem pinCoordinateApprox_computableIn (x : PlanePoint) :
    ComputableIn {charOracle (pointOracle x)} (pinCoordinateApprox x) := by
  exact ((Computable.fin_app.comp Cholak.indexVector_computable
    (Computable.const (0 : Fin 2))).computableIn.comp (euclideanPointIndex_computableIn x))

private theorem pinCoordinateApprox_error (x : PlanePoint) (k : ℕ) :
    |(pinCoordinateApprox x k : ℝ) - x 0| < (pinRadius k : ℝ) := by
  rw [pinRadius_cast, Cholak.dyadicRadius_eq]
  exact Cholak.indexVector_close x k 0

private theorem pin_cantorPrefix_computableIn {x : PlanePoint} {w : CantorSeq}
    (hx : x 0 = cantorReal w) (hw : ∀ N b, ∃ j, N ≤ j ∧ w j = b) :
    ComputableIn {charOracle (pointOracle x)} (cantorPrefix w) := by
  let A := pointOracle x
  let q := pinCoordinateApprox x
  let P (r : ℕ) (z : ℕ × BitString) : Prop :=
    z.2.length = r ∧
      dyLeft z.2 < q z.1 - pinRadius z.1 ∧
      q z.1 + pinRadius z.1 < dyLeft z.2 + pinRadius r
  let Q (r : ℕ) (z : ℕ × BitString) : Bool :=
    decide (z.2.length = r) &&
      (decide (dyLeft z.2 < q z.1 - pinRadius z.1) &&
      decide (q z.1 + pinRadius z.1 < dyLeft z.2 + pinRadius r))
  have hQ : ComputableIn {charOracle A} (fun p : ℕ × (ℕ × BitString) => Q p.1 p.2) := by
    have hr : Computable (fun z : ℕ × (ℕ × BitString) => z.1) := Computable.fst
    have hk : Computable (fun z : ℕ × (ℕ × BitString) => z.2.1) :=
      Computable.fst.comp Computable.snd
    have hs : Computable (fun z : ℕ × (ℕ × BitString) => z.2.2) :=
      Computable.snd.comp Computable.snd
    have hlen := Primrec.eq.decide.to_comp.comp
      (Computable.list_length.comp hs) hr
    have hq := (pinCoordinateApprox_computableIn x).comp hk.computableIn
    have he := (pinRadius_computable.comp hk).computableIn (O := {charOracle A})
    have hLeft := (computable_dyLeft.comp hs).computableIn (O := {charOracle A})
    have hRight := computable₂_ratAdd.computableIn₂.comp hLeft
      (pinRadius_computable.comp hr).computableIn
    have hlo := computable₂_ratLt.computableIn₂.comp hLeft
      (computable₂_ratSub.computableIn₂.comp hq he)
    have hhi := computable₂_ratLt.computableIn₂.comp
      (computable₂_ratAdd.computableIn₂.comp hq he) hRight
    have hAnd : Computable (fun p : Bool × Bool => p.1 && p.2) := Primrec.and.to_comp
    exact hAnd.computableIn.comp (hlen.computableIn.pair (hAnd.computableIn.comp (hlo.pair hhi)))
  have hPQ (r : ℕ) (z : ℕ × BitString) : P r z ↔ Q r z = true := by
    simp only [P, Q, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨f, hf, hvalid⟩ := relative_uniform_selection_decidable A P Q hQ hPQ (by
    intro r
    let s := cantorPrefix w r
    have hs : s.length = r := cantorPrefix_length w r
    obtain ⟨hl, hh⟩ := cantorReal_strict_prefix_cell w hw r
    rw [← hx] at hl hh
    have hδ : 0 < min (x 0 - (dyLeft s : ℝ)) ((dyRight s : ℝ) - x 0) / 2 :=
      half_pos (lt_min (sub_pos.mpr hl) (sub_pos.mpr hh))
    have hrad : Tendsto dyadicRadius atTop (𝓝 0) := by
      unfold dyadicRadius
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := (hrad.eventually (gt_mem_nhds hδ)).exists
    obtain ⟨he₀, he₁⟩ := abs_lt.mp (pinCoordinateApprox_error x k)
    rw [← pinRadius_cast] at hk
    have hleft : (dyLeft s : ℝ) < (q k : ℝ) - (pinRadius k : ℝ) := by
      have := (lt_min_iff.mp (by linarith only [hk] :
        2 * (pinRadius k : ℝ) < min (x 0 - (dyLeft s : ℝ)) ((dyRight s : ℝ) - x 0))).1
      linarith
    have hright : (q k : ℝ) + (pinRadius k : ℝ) < (dyLeft s : ℝ) + (pinRadius r : ℝ) := by
      rw [← hs, pinCell_right]
      have := (lt_min_iff.mp (by linarith only [hk] :
        2 * (pinRadius k : ℝ) < min (x 0 - (dyLeft s : ℝ)) ((dyRight s : ℝ) - x 0))).2
      linarith
    exact ⟨(k, s), hs, by exact_mod_cast hleft, by exact_mod_cast hright⟩)
  refine (ComputableIn.snd.comp hf).of_eq (fun r => ?_)
  obtain ⟨hlen, hlo, hhi⟩ := hvalid r
  obtain ⟨hh₀, hh₁⟩ := abs_lt.mp (pinCoordinateApprox_error x (f r).1)
  have ha : (dyLeft (f r).2 : ℝ) < x 0 := by
    have hlo' : (dyLeft (f r).2 : ℝ) < (q (f r).1 : ℝ) - (pinRadius (f r).1 : ℝ) :=
      by exact_mod_cast hlo
    linarith
  have hb : x 0 < (dyRight (f r).2 : ℝ) := by
    have hhi' : (q (f r).1 : ℝ) + (pinRadius (f r).1 : ℝ) <
        (dyLeft (f r).2 : ℝ) + (pinRadius r : ℝ) := by exact_mod_cast hhi
    have hright := pinCell_right (f r).2
    rw [hlen] at hright
    rw [hright] at hhi'
    linarith
  have hcell₀ : x 0 ∈ dyIco (f r).2 := ⟨ha.le, hb⟩
  obtain ⟨h₀, h₁⟩ := cantorReal_strict_prefix_cell w hw r
  have hcell₁ : x 0 ∈ dyIco (cantorPrefix w r) := by
    rw [hx]
    exact ⟨h₀.le, h₁⟩
  by_contra hne
  exact Set.disjoint_left.mp
    (dyIco_disjoint_of_length_eq (hlen.trans (cantorPrefix_length w r).symm) hne) hcell₀ hcell₁

/-- At an interleaved pin, a fixed point oracle computes all binary
prefixes of the irrational parameter. Any auxiliary oracle may be joined. -/
theorem pinnedInterleavedPin_parameterPrefix_computableIn
    (A : Set ℕ) {parameter : CantorSeq} (hirr : ∀ q : ℚ, cantorReal parameter ≠ (q : ℝ))
    {x : PlanePoint} (hx : x ∈ pinnedInterleavedPinSet parameter) :
    ComputableIn {charOracle (oracleJoin A (pointOracle x))} (cantorPrefix parameter) := by
  obtain ⟨w, hw, heven⟩ := exists_pin_coordinate_digits hx
  have hoften (N : ℕ) (b : Bool) : ∃ j, N ≤ j ∧ w j = b := by
    obtain ⟨k, hk, hbit⟩ := pinnedCantorReal_often_bit hirr N b
    exact ⟨2*k, by omega, (heven k).trans hbit⟩
  have hprefix := pin_cantorPrefix_computableIn hw hoften
  have hscale : Computable (fun n : ℕ => 2*n) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  have hcompute := (deinterleaveCoordinate_computable 2 0).computableIn.comp
    ((hprefix.comp hscale.computableIn).pair ComputableIn.id)
  apply Cholak.computableIn_mono_reducible _ (oracle_joins_right A (pointOracle x))
  refine hcompute.of_eq ?_
  intro n
  change deinterleaveCoordinate 2 n (cantorPrefix w (2*n)) 0 = cantorPrefix parameter n
  apply List.ext_getElem
  · rw [deinterleaveCoordinate_length, cantorPrefix_length]
  · intro j hj hj'
    have hpos : 2 * j < (cantorPrefix w (2*n)).length := by
      rw [cantorPrefix_length]
      have h : j < n := by simpa only [cantorPrefix_length] using hj'
      omega
    simp only [deinterleaveCoordinate, List.getElem_map, List.getElem_range, Fin.val_zero, add_zero]
    rw [List.getD_eq_getElem _ _ hpos]
    simpa only [cantorPrefix_getElem] using heven j

end

end Kolmogorov.PointToSet
