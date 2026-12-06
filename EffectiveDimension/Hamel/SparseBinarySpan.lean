/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.SparseBinary
import EffectiveDimension.Hamel.HamelBasis
import EffectiveDimension.Metric.DimHZeroOfCovers
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Topology.EMetricSpace.Diam

/-!
# Sparse binary images and their rational span

The two alternating masks split every binary expansion. At endpoints
following blocks of the other parity, the retained digit counts give
subexponential cover cardinalities.

Lutz–Qi–Yu (2024), Theorem 1.
-/

namespace Kolmogorov.PointToSet

open Classical Filter MeasureTheory
open scoped BigOperators Pointwise ENNReal Topology

noncomputable section

private theorem hamelBlockEndpoint_le_of_le {k l : ℕ} (h : k ≤ l) :
    hamelBlockEndpoint k ≤ hamelBlockEndpoint l := by
  have hs : k ^ 2 ≤ l ^ 2 := by nlinarith
  have hp : 2 ^ (k ^ 2) ≤ 2 ^ (l ^ 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hs
  exact Nat.sub_le_sub_right hp 1

private theorem exists_hamelBlock (i : ℕ) :
    ∃ k : ℕ,
      hamelBlockEndpoint k ≤ i ∧
        i < hamelBlockEndpoint (k + 1) := by
  classical
  have hex : ∃ k : ℕ, i < hamelBlockEndpoint k := by
    refine ⟨i + 2, ?_⟩
    have hs : i + 2 ≤ (i + 2) ^ 2 := by nlinarith
    have hp : i + 2 < 2 ^ (i + 2) := Nat.lt_two_pow_self
    have hq : 2 ^ (i + 2) ≤ 2 ^ ((i + 2) ^ 2) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hs
    unfold hamelBlockEndpoint
    omega
  have hhi := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
      have hzero : hamelBlockEndpoint 0 = 0 := by
        simp [hamelBlockEndpoint]
      have hlt0 : i < 0 := by
        simpa only [hfind, hzero] using hhi
      have hlt : i < 1 := lt_trans hlt0 (by decide : (0 : ℕ) < 1)
      have hi : i = 0 := by omega
      refine ⟨0, ?_, ?_⟩
      · simp [hi, hamelBlockEndpoint]
      · simp [hi, hamelBlockEndpoint]
  | succ k =>
      refine ⟨k, ?_, ?_⟩
      · by_contra hk
        have hlt : i < hamelBlockEndpoint k := lt_of_not_ge hk
        have hmin : Nat.find hex ≤ k := Nat.find_min' hex hlt
        omega
      · simpa only [hfind, Nat.succ_eq_add_one] using hhi

private theorem hamelMask_zero_or_one (i : ℕ) :
    i ∈ hamelMask 0 ∨ i ∈ hamelMask 1 := by
  obtain ⟨k, hlo, hhi⟩ := exists_hamelBlock i
  have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hp with hp | hp
  · left
    exact ⟨k, hlo, hhi, by simpa using hp⟩
  · right
    exact ⟨k, hlo, hhi, by simpa using hp⟩

private theorem not_mem_hamelMask_one_of_mem_zero {i : ℕ}
    (hzero : i ∈ hamelMask 0) : i ∉ hamelMask 1 := by
  intro hone
  rcases hzero with ⟨k, hklo, hkhi, hkp⟩
  rcases hone with ⟨l, hllo, hlhi, hlp⟩
  rcases lt_trichotomy k l with hlt | heq | hgt
  · have hkl : k + 1 ≤ l := by omega
    have hb := hamelBlockEndpoint_le_of_le hkl
    omega
  · subst l
    have hpzero : k % 2 = 0 := by simpa using hkp
    have hpone : k % 2 = 1 := by simpa using hlp
    omega
  · have hlk : l + 1 ≤ k := by omega
    have hb := hamelBlockEndpoint_le_of_le hlk
    omega

private theorem binaryReal_eq_ofDigits (w : ℕ → Bool) :
    binaryReal w =
      Real.ofDigits (fun i => if w i then (1 : Fin 2) else 0) := by
  unfold binaryReal Real.ofDigits
  apply tsum_congr
  intro i
  cases h : w i <;> simp [h, Real.ofDigitsTerm, div_eq_mul_inv]

private theorem binaryReal_decide_fin_two (d : ℕ → Fin 2) :
    binaryReal (fun i => decide (d i = 1)) = Real.ofDigits d := by
  unfold binaryReal Real.ofDigits
  apply tsum_congr
  intro i
  have hi : (d i).val < 2 := (d i).isLt
  have hc : (d i).val = 0 ∨ (d i).val = 1 := by omega
  rcases hc with hz | ho
  · have hd : d i = 0 := Fin.ext hz
    simp [hd, Real.ofDigitsTerm]
  · have hd : d i = 1 := Fin.ext ho
    simp [hd, Real.ofDigitsTerm, div_eq_mul_inv]

/-- Every real in the unit interval is the sum of the binary
values of its digits in the two alternating masks.
Lutz–Qi–Yu (2024), Theorem 1. -/
theorem binaryImage_mask_zero_add_one :
    Set.Icc 0 1 ⊆
      binaryImage (hamelMask 0) + binaryImage (hamelMask 1) := by
  classical
  intro x hx
  obtain ⟨d, _, hd⟩ :=
    Real.ofDigits_SurjOn (b := 2) (by norm_num) hx
  let w : ℕ → Bool := fun i => decide (d i = 1)
  let wzero : ℕ → Bool :=
    fun i => if i ∈ hamelMask 0 then w i else false
  let wone : ℕ → Bool :=
    fun i => if i ∈ hamelMask 1 then w i else false
  have hw : binaryReal w = x :=
    (binaryReal_decide_fin_two d).trans hd
  have hsum :
      binaryReal wzero + binaryReal wone = binaryReal w := by
    simp only [binaryReal_eq_cantorReal, Kolmogorov.cantorReal]
    rw [← (Kolmogorov.summable_cantorTerm wzero).tsum_add
      (Kolmogorov.summable_cantorTerm wone)]
    apply tsum_congr
    intro i
    rcases hamelMask_zero_or_one i with hzero | hone
    · have hone : i ∉ hamelMask 1 :=
        not_mem_hamelMask_one_of_mem_zero hzero
      simp [wzero, wone, hzero, hone]
    · have hzero : i ∉ hamelMask 0 := by
        intro h
        exact not_mem_hamelMask_one_of_mem_zero h hone
      simp [wzero, wone, hzero, hone]
  apply Set.mem_add.mpr
  refine ⟨binaryReal wzero, ?_, binaryReal wone, ?_, hsum.trans hw⟩
  · exact (mem_binaryImage_iff (hamelMask 0) _).mpr ⟨w, rfl⟩
  · exact (mem_binaryImage_iff (hamelMask 1) _).mpr ⟨w, rfl⟩

/-- A rational submodule of the reals that contains the unit interval
is the whole real line. This is the spanning step in
Lutz–Qi–Yu (2024), Theorem 1. -/
theorem submodule_eq_top_of_Icc_subset
    (P : Submodule ℚ ℝ)
    (hP : Set.Icc (0 : ℝ) 1 ⊆ (P : Set ℝ)) :
    P = ⊤ := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x ∈ P := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have hnpos : (0 : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt hx hn
    have hunit : x / (n : ℝ) ∈ P := by
      apply hP
      exact ⟨div_nonneg hx hnpos.le,
        (div_le_one hnpos).2 hn.le⟩
    have hmem := P.smul_mem (n : ℚ) hunit
    rw [Rat.smul_def, Rat.cast_natCast,
      mul_div_cancel₀ x (ne_of_gt hnpos)] at hmem
    exact hmem
  apply top_unique
  intro x _
  rcases le_total (0 : ℝ) x with hx | hx
  · exact hnonneg x hx
  · simpa only [neg_neg] using
      P.neg_mem (hnonneg (-x) (neg_nonneg.mpr hx))

/-- The binary images of the two alternating masks span the real
line over the rationals. This is the spanning conclusion used in
Lutz–Qi–Yu (2024), Theorem 1. -/
theorem span_binaryImage_masks_eq_top :
    Submodule.span ℚ
      (binaryImage (hamelMask 0) ∪ binaryImage (hamelMask 1)) = ⊤ := by
  apply submodule_eq_top_of_Icc_subset
  intro x hx
  rcases Set.mem_add.mp (binaryImage_mask_zero_add_one hx) with
    ⟨a, ha, b, hb, rfl⟩
  exact (Submodule.span ℚ
    (binaryImage (hamelMask 0) ∪ binaryImage (hamelMask 1))).add_mem
      (Submodule.subset_span (Or.inl ha))
      (Submodule.subset_span (Or.inr hb))

private theorem binaryReal_abs_sub_le {b c : ℕ → Bool} {m : ℕ}
    (h : ∀ i < m, b i = c i) :
    |binaryReal b - binaryReal c| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  rw [binaryReal_eq_ofDigits b, binaryReal_eq_ofDigits c]
  apply Real.abs_ofDigits_sub_ofDigits_le
  intro i hi
  rw [h i hi]

private theorem mask_level_cover (j : Fin 2) (m : ℕ) :
    ∃ U : Fin (2 ^ ((Finset.range m).filter
      (fun i => i ∈ hamelMask j)).card) → Set ℝ,
      (binaryImage (hamelMask j) ⊆ ⋃ i, U i) ∧
        ∀ i, Metric.ediam (U i) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  classical
  let S := (Finset.range m).filter (fun i => i ∈ hamelMask j)
  let e : (S → Bool) ≃ Fin (2 ^ S.card) :=
    Fintype.equivFinOfCardEq (by simp)
  let V : (S → Bool) → Set ℝ := fun t =>
    {x | ∃ b : ℕ → Bool, (∀ i : S, b i = t i) ∧
      binaryReal (fun i => if i ∈ hamelMask j then b i else false) = x}
  refine ⟨fun q => V (e.symm q), ?_, ?_⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := (mem_binaryImage_iff (hamelMask j) x).mp hx
    let t : S → Bool := fun i => b i
    refine Set.mem_iUnion.mpr ⟨e t, ?_⟩
    refine ⟨b, ?_, rfl⟩
    intro i
    exact congrFun (e.symm_apply_apply t).symm i
  · intro q
    apply Metric.ediam_le_iff.mpr
    rintro x ⟨b, hb, rfl⟩ y ⟨c, hc, rfl⟩
    have hbits : ∀ i < m,
        (if i ∈ hamelMask j then b i else false) =
          (if i ∈ hamelMask j then c i else false) := by
      intro i hi
      by_cases hiM : i ∈ hamelMask j
      · have hiS : i ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hiM⟩
        simp only [ite_eq_left hiM]
        exact (hb ⟨i, hiS⟩).trans (hc ⟨i, hiS⟩).symm
      · simp only [ite_eq_right hiM]
    have hscale :
        ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) =
          (2 : ℝ≥0∞)⁻¹ ^ m := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2) m]
      norm_num [ENNReal.inv_pow]
    rw [edist_dist, Real.dist_eq, ← hscale]
    exact ENNReal.ofReal_le_ofReal (binaryReal_abs_sub_le hbits)

private theorem mask_count_le_endpoint (j : Fin 2) (t : ℕ)
    (ht : t % 2 ≠ j.val) :
    ((Finset.range (hamelBlockEndpoint (t + 1))).filter
      (fun i => i ∈ hamelMask j)).card ≤ hamelBlockEndpoint t := by
  classical
  calc
    _ ≤ (Finset.range (hamelBlockEndpoint t)).card := by
      apply Finset.card_le_card
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, him⟩
      rcases him with ⟨s, hslo, hshi, hspar⟩
      have hiupper : i < hamelBlockEndpoint (t + 1) :=
        Finset.mem_range.mp hir
      have hst : s ≤ t := by
        by_contra h
        have hts : t + 1 ≤ s := by omega
        have hmono := hamelBlockEndpoint_le_of_le hts
        omega
      have hsne : s ≠ t := by
        intro h
        subst s
        exact ht hspar
      have hs : s + 1 ≤ t := by omega
      exact Finset.mem_range.mpr
        (hshi.trans_le (hamelBlockEndpoint_le_of_le hs))
    _ = hamelBlockEndpoint t := Finset.card_range _

private theorem mask_count_mul_pow_le (j : Fin 2) (t : ℕ)
    (ht : t % 2 ≠ j.val) :
    (((Finset.range (hamelBlockEndpoint (t + 1))).filter
      (fun i => i ∈ hamelMask j)).card + 1) * 2 ^ t ≤
        hamelBlockEndpoint (t + 1) := by
  classical
  let a := ((Finset.range (hamelBlockEndpoint (t + 1))).filter
    (fun i => i ∈ hamelMask j)).card
  change (a + 1) * 2 ^ t ≤ hamelBlockEndpoint (t + 1)
  have hcard : a ≤ hamelBlockEndpoint t :=
    mask_count_le_endpoint j t ht
  have hpos : 0 < (2 : ℕ) ^ (t ^ 2) := by positivity
  have hend : hamelBlockEndpoint t + 1 = 2 ^ (t ^ 2) := by
    unfold hamelBlockEndpoint
    omega
  have hmul : (a + 1) * 2 ^ t ≤ 2 ^ (t ^ 2 + t) := by
    calc
      (a + 1) * 2 ^ t ≤
          (hamelBlockEndpoint t + 1) * 2 ^ t :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (t ^ 2 + t) := by rw [hend, pow_add]
  have hexp : t ^ 2 + t < (t + 1) ^ 2 := by nlinarith
  have hpow : (2 : ℕ) ^ (t ^ 2 + t) <
      2 ^ ((t + 1) ^ 2) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2)) hexp
  have hlt := hmul.trans_lt hpow
  change (a + 1) * 2 ^ t ≤ 2 ^ ((t + 1) ^ 2) - 1
  omega

private theorem mask_count_ratio_le (j : Fin 2) (t : ℕ)
    (ht : t % 2 ≠ j.val) :
    ((((Finset.range (hamelBlockEndpoint (t + 1))).filter
      (fun i => i ∈ hamelMask j)).card : ℝ) + 1) /
        (hamelBlockEndpoint (t + 1) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ t := by
  classical
  let a := ((Finset.range (hamelBlockEndpoint (t + 1))).filter
    (fun i => i ∈ hamelMask j)).card
  change ((a : ℝ) + 1) / (hamelBlockEndpoint (t + 1) : ℝ) ≤
    (2 : ℝ)⁻¹ ^ t
  have hnat : (a + 1) * 2 ^ t ≤ hamelBlockEndpoint (t + 1) :=
    mask_count_mul_pow_le j t ht
  have hposnat : 0 < hamelBlockEndpoint (t + 1) :=
    lt_of_lt_of_le (by positivity) hnat
  have hpos : (0 : ℝ) < (hamelBlockEndpoint (t + 1) : ℝ) := by
    exact_mod_cast hposnat
  have hmul : ((a : ℝ) + 1) * (2 : ℝ) ^ t ≤
      (hamelBlockEndpoint (t + 1) : ℝ) := by
    exact_mod_cast hnat
  apply (div_le_iff₀ hpos).2
  have hp : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  simpa only [div_eq_mul_inv, inv_pow, mul_comm] using
    (le_div_iff₀ hp).2 hmul

private theorem log_two_pow_add_one_le (a : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ a + 1) ≤ (a : ℝ) + 1 := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ a :=
    one_le_pow₀ (by norm_num)
  have hbound : (2 : ℝ) ^ a + 1 ≤ (2 : ℝ) ^ (a + 1) := by
    rw [pow_succ]
    linarith
  calc
    Real.logb 2 ((2 : ℝ) ^ a + 1) ≤
        Real.logb 2 ((2 : ℝ) ^ (a + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hbound
    _ = (a : ℝ) + 1 := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      simp

private theorem mask_scale_tendsto (j : Fin 2) :
    Filter.Tendsto
      (fun k : ℕ => hamelBlockEndpoint (2 * k + j.val + 2))
      Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  have hk : k < (2 : ℕ) ^ k := Nat.lt_two_pow_self
  have hq : 1 ≤ 2 * k + j.val + 2 := by omega
  have hqk : k ≤ 2 * k + j.val + 2 := by omega
  have hmul := Nat.mul_le_mul_left (2 * k + j.val + 2) hq
  have hsq : 2 * k + j.val + 2 ≤
      (2 * k + j.val + 2) ^ 2 := by
    simpa only [mul_one, one_mul, pow_two] using hmul
  have hexp : k ≤ (2 * k + j.val + 2) ^ 2 := hqk.trans hsq
  have hpow : (2 : ℕ) ^ k ≤ 2 ^ ((2 * k + j.val + 2) ^ 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  change k ≤ 2 ^ ((2 * k + j.val + 2) ^ 2) - 1
  omega

private theorem mask_log_sparse_limit (j : Fin 2) :
    Filter.Tendsto
      (fun k : ℕ =>
        Real.logb 2
          ((2 : ℝ) ^
            ((Finset.range
              (hamelBlockEndpoint (2 * k + j.val + 2))).filter
                (fun i => i ∈ hamelMask j)).card + 1) /
          (hamelBlockEndpoint (2 * k + j.val + 2) : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  have ht : Filter.Tendsto (fun k : ℕ => 2 * k + j.val + 1)
      Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun k => by
      change k ≤ 2 * k + j.val + 1
      omega) tendsto_id
  have hgeom : Filter.Tendsto
      (fun k : ℕ => (2 : ℝ)⁻¹ ^ (2 * k + j.val + 1))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hgeom ?_ ?_
  · apply Filter.Eventually.of_forall
    intro k
    apply div_nonneg
    · apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^
          ((Finset.range
            (hamelBlockEndpoint (2 * k + j.val + 2))).filter
              (fun i => i ∈ hamelMask j)).card := by positivity
      linarith only [hp]
    · exact Nat.cast_nonneg _
  · apply Filter.Eventually.of_forall
    intro k
    have hpar : (2 * k + j.val + 1) % 2 ≠ j.val := by
      have hj := j.isLt
      omega
    have hratio := mask_count_ratio_le j (2 * k + j.val + 1) hpar
    have hlog := log_two_pow_add_one_le
      ((Finset.range
        (hamelBlockEndpoint (2 * k + j.val + 2))).filter
          (fun i => i ∈ hamelMask j)).card
    refine (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)).trans ?_
    simpa only [Nat.add_assoc] using hratio

/-- Each alternating binary mask has a binary image of Hausdorff
dimension zero. Lutz–Qi–Yu (2024), Theorem 1. The repaired block endpoints are used for the opposite-parity covers. -/
theorem dimH_binaryImage_mask_eq_zero (j : Fin 2) :
    dimH (binaryImage (hamelMask j)) = 0 := by
  classical
  let m : ℕ → ℕ :=
    fun k => hamelBlockEndpoint (2 * k + j.val + 2)
  let N : ℕ → ℕ := fun k =>
    2 ^ ((Finset.range (m k)).filter
      (fun i => i ∈ hamelMask j)).card
  apply dimH_eq_zero_of_sparse_covers
    (binaryImage (hamelMask j)) N m
  · exact mask_scale_tendsto j
  · intro k
    exact mask_level_cover j (m k)
  · simpa [N, m] using mask_log_sparse_limit j

end

end Kolmogorov.PointToSet

