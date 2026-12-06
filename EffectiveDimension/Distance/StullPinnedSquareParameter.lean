/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareDigits
import KolmogorovMathlib.MonotoneComplexity.Omega.Solovay

/-!
# The critical parameter of the compactness example

Stull, arXiv:2207.12501v2, Lemma 30. The complement of a halting probability
is an irrational binary parameter with incompressible prefixes and
computable rational upper approximations.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Set
open scoped ENNReal Computability Topology

noncomputable section

private theorem cantorReal_bitComplement (w : CantorSeq) :
    cantorReal (fun i => !(w i)) = 1 - cantorReal w := by
  apply eq_sub_of_add_eq
  calc
    cantorReal (fun i => !(w i)) + cantorReal w =
        ∑' i, (bitTerm (fun j => !(w j)) i + bitTerm w i) := by
      rw [cantorReal_eq_tsum_bitTerm, cantorReal_eq_tsum_bitTerm,
        (summable_bitTerm _).tsum_add (summable_bitTerm _)]
    _ = ∑' i : ℕ, ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) := by
      apply tsum_congr
      intro i
      have hpow : (1 : ℝ) / 2 ^ (i+1) = ((1 : ℝ) / 2)^i * ((1 : ℝ) / 2) := by
        rw [← pow_succ, div_pow, one_pow]
      cases h : w i <;> simp [bitTerm, h, hpow]
    _ = 1 := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private theorem emptyOracle_KPPlain_le (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ w : BitString, KPPlain U w ≤
      (oracleComplexity (∅ : Set ℕ) w : ENat) + (c : ENat) := by
  have hV := exists_optimalOraclePrefix_spec (∅ : Set ℕ)
  have hVr := (isDecompressorIn_iff_partrecIn _ _).mp hV.1
  have hVc : RecursiveIn {fun _ : ℕ => Part.some (0 : ℕ)}
      (optimalOraclePrefix (∅ : Set ℕ)) := by
    have hchar : charOracle (∅ : Set ℕ) = fun _ : ℕ => Part.some (0 : ℕ) := by
      funext x
      simp [charOracle]
    rw [← hchar]
    exact hVr
  obtain ⟨c, hc⟩ := hU.invariance ⟨hVc.partrec_of_const, hV.2.1⟩
  exact ⟨c, fun w => by simpa only [KPPlain, oracleComplexity, oraclePrefixComplexity_coe,
    oraclePrefixComplexity] using hc w []⟩

/-- An incompressible binary parameter in the open unit interval
that can be approximated by a computable rational sequence from above. -/
theorem exists_pinnedSquareParameter :
    ∃ w : CantorSeq, cantorReal w ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ q : ℚ, cantorReal w ≠ (q : ℝ)) ∧
      (∃ q : ℕ → ℚ, Computable q ∧ Antitone q ∧
        Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (cantorReal w))) ∧
      ∃ c : ℕ, ∀ n : ℕ, n ≤ oracleComplexity (∅ : Set ℕ) (cantorPrefix w n) + c := by
  obtain ⟨m, hm⟩ := exists_isUniversalSemimeasureNat
  obtain ⟨a, ha, _⟩ := exists_cantorReal_eq (omegaReal_pos hm) (omegaReal_le_one hm)
  let w : CantorSeq := fun i => !(a i)
  have hw : cantorReal w = 1 - omegaReal m := by
    rw [show cantorReal w = 1 - cantorReal a from cantorReal_bitComplement a, ha]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hw]
    exact ⟨sub_pos.mpr (omegaReal_lt_one hm), sub_lt_self _ (omegaReal_pos hm)⟩
  · intro q hq
    rw [hw] at hq
    apply ne_ratCast_of_isMartinLofRandomReal (isMartinLofRandomReal_omegaReal hm) (1-q)
    push_cast
    linarith only [hq]
  · obtain ⟨q, hq, hmono, hlim⟩ := isLowerSemicomputableReal_omegaReal hm
    refine ⟨fun n => 1 - q n,
      ComputableReals.computable_ratSub.comp (Computable.const 1) hq,
      fun i j hij => sub_le_sub_left (hmono hij) 1, ?_⟩
    rw [hw]
    simpa only [Rat.cast_sub, Rat.cast_one] using
      (tendsto_const_nhds.sub hlim (a := (1 : ℝ)))
  · obtain ⟨U, hU⟩ := exists_isOptimalPrefixConditional
    obtain ⟨c, hc⟩ := exists_const_le_KPPlain_cantorPrefix_omega hm hU ha
    obtain ⟨d, hd⟩ := emptyOracle_KPPlain_le U hU
    have hnot : Primrec Bool.not :=
      (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq
        (fun b => by cases b <;> rfl)
    let flip (s : BitString) := s.map Bool.not
    have hf : Computable flip :=
      (Primrec.list_map Primrec.id (hnot.comp Primrec.snd).to₂).to_comp
    obtain ⟨e, he⟩ := oracle_output_map_le (∅ : Set ℕ) flip hf
    refine ⟨e + d + c, fun n => ?_⟩
    have hflip : flip (cantorPrefix w n) = cantorPrefix a n := by
      apply List.ext_getElem
      · simp [flip]
      · intro i hi hj
        simp [flip, w]
    have hK : oracleComplexity (∅ : Set ℕ) (cantorPrefix a n) ≤
        oracleComplexity (∅ : Set ℕ) (cantorPrefix w n) + e := by
      simpa only [hflip, oracleComplexity] using he (cantorPrefix w n) []
    have hKE : (n : ENat) ≤
        (oracleComplexity (∅ : Set ℕ) (cantorPrefix w n) : ENat) +
          ((e + d + c : ℕ) : ENat) := by
      calc
        (n : ENat) ≤ KPPlain U (cantorPrefix a n) + (c : ENat) := hc n
        _ ≤ ((oracleComplexity (∅ : Set ℕ) (cantorPrefix a n) : ENat) + d) + c :=
          add_le_add (hd _) le_rfl
        _ ≤ ((oracleComplexity (∅ : Set ℕ) (cantorPrefix w n) : ENat) + (e : ENat)) + d + c :=
          add_le_add (add_le_add (by exact_mod_cast hK) le_rfl) le_rfl
        _ = _ := by simp only [ENat.natCast_add, add_assoc]
    exact_mod_cast hKE

/-- An irrational unit-interval value has a unique binary expansion. -/
theorem pinnedCantorReal_unique {w : CantorSeq}
    (hirr : ∀ q : ℚ, cantorReal w ≠ (q : ℝ))
    (p : CantorSeq) (hp : cantorReal p = cantorReal w) : p = w := by
  have hprefix (n : ℕ) : cantorPrefix p n = cantorPrefix w n := by
    have hw := cantorReal_mem_binaryClosedInterval w n
    have ha := cantorReal_mem_binaryClosedInterval p n
    rw [hp, binaryClosedInterval_eq_Icc_dy] at ha
    rw [binaryClosedInterval_eq_Icc_dy] at hw
    have hw' : cantorReal w ∈ dyIco (cantorPrefix w n) :=
      ⟨hw.1, lt_of_le_of_ne hw.2 (hirr _)⟩
    have ha' : cantorReal w ∈ dyIco (cantorPrefix p n) :=
      ⟨ha.1, lt_of_le_of_ne ha.2 (hirr _)⟩
    by_contra hne
    exact Set.disjoint_left.mp (dyIco_disjoint_of_length_eq (by simp) hne) ha' hw'
  funext i
  have hh := congrArg (fun x : BitString => x[i]?) (hprefix (i+1))
  simpa only [cantorPrefix, List.getElem?_ofFn, Nat.lt_succ_self, dite_eq_left,
    Option.some.injEq] using hh

private theorem pinnedCantorReal_eq_of_constant_tail (w : CantorSeq) (n : ℕ) (b : Bool)
    (ht : ∀ j, n ≤ j → w j = b) :
    cantorReal w = if b then (dyRight (cantorPrefix w n) : ℝ)
      else (dyLeft (cantorPrefix w n) : ℝ) := by
  have hsplit := (summable_bitTerm w).sum_add_tsum_nat_add n
  rw [cantorReal_eq_tsum_bitTerm, ← hsplit, ← dyLeft_cantorPrefix]
  cases b
  · have hzero (j : ℕ) : bitTerm w (j+n) = 0 := by
      simp [bitTerm, ht (j+n) (by omega)]
    simp [hzero]
  · have hterm (j : ℕ) : bitTerm w (j+n) =
        ((1 : ℝ) / 2) ^ (j+1) * ((1 : ℝ) / 2) ^ n := by
      rw [bitTerm, ht (j+n) (by omega), ite_eq_left rfl, ← pow_add]
      have he : j + n + 1 = j + 1 + n := by omega
      rw [he, div_pow, one_pow]
    simp only [hterm, ite_true, tsum_mul_right]
    have hgeom : (∑' j : ℕ, ((1 : ℝ) / 2) ^ (j+1)) = 1 := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hgeom, one_mul, dyLeft_cast, dyRight_cast, cantorPrefix_length, div_pow, one_pow, ← add_div]

/-- Every tail of an irrational binary expansion contains both digits. -/
theorem pinnedCantorReal_often_bit {w : CantorSeq}
    (hirr : ∀ q : ℚ, cantorReal w ≠ (q : ℝ)) (n : ℕ) (b : Bool) :
    ∃ j, n ≤ j ∧ w j = b := by
  by_contra! hn
  have ht : ∀ j, n ≤ j → w j = !b := by
    intro j hj
    have hh := hn j hj
    cases b <;> cases h : w j <;> simp_all
  have hh := pinnedCantorReal_eq_of_constant_tail w n (!b) ht
  cases b
  · exact hirr (dyRight (cantorPrefix w n)) hh
  · exact hirr (dyLeft (cantorPrefix w n)) hh

end

end Kolmogorov.PointToSet
