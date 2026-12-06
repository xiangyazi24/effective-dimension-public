/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.FactorialJumpPacking
import EffectiveDimension.Hyperspace.FactorialCovering
import KolmogorovMathlib.PointToSet.Conformal.TheoremE.ActualDiameterBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing jump packing premeasure on the factorial hyperspace

Every depth-n occupancy class contains a second compact set at exactly
the n-th factorial distance. This identifies the actual diameters of
open Hausdorff balls. The resulting packing mass is dominated by a
summable factorial-level series whose tails converge to zero.

Lutz, Lutz and Mayordomo (2023), Theorem 5.2, actual-diameter
packing interpretation.
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal BigOperators

noncomputable section

/-- Every depth-n occupancy class has diameter exactly the nth
factorial scale, witnessed by a compact set differing at the next
occupancy level. Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_occupancy_witness
    (K : FactorialHyperspace) (n : ℕ) :
    ∃ L : FactorialHyperspace,
      factorialOccupancy n L = factorialOccupancy n K ∧
      dist K L = factorialScale n := by
  classical
  let S : Finset (FactorialWord n) := factorialOccupancy n K
  have hS : S.Nonempty := factorialOccupancy_nonempty n K
  let L₀ : FactorialHyperspace := factorialPatternCompact n S hS
  have hL₀ : factorialOccupancy n L₀ = factorialOccupancy n K :=
    factorialOccupancy_patternCompact n S hS
  obtain ⟨w, hw⟩ := hS
  let x : FactorialProduct := factorialWordExtend n w
  have : Nontrivial (Fin (factorialBranching n)) :=
    Fin.nontrivial_iff_two_le.mpr (factorialBranching_two_le n)
  obtain ⟨v, hv⟩ := exists_ne (x n)
  let y : FactorialProduct := Function.update x n v
  have hyn : y n = v := Function.update_self n v x
  have hlow (j : ℕ) (hj : j < n) : y j = x j := by
    exact Function.update_of_ne (Nat.ne_of_lt hj) v x
  have hyword : factorialPrefix n y = w := by
    funext j
    change y j.1 = w j
    rw [hlow j.1 j.isLt]
    exact congrFun (factorialPrefix_extend n w) j
  have hstandard (z : FactorialProduct)
      (hz : z ∈ (L₀ : Set FactorialProduct)) : z n = x n := by
    change z ∈ factorialWordExtend n '' (S : Set (FactorialWord n)) at hz
    obtain ⟨u, _, rfl⟩ := hz
    simp [factorialWordExtend, x]
  have hyNot : y ∉ (L₀ : Set FactorialProduct) := by
    intro hy
    have heq := hstandard y hy
    rw [hyn] at heq
    exact hv heq
  let L₁ : FactorialHyperspace :=
    { carrier := (L₀ : Set FactorialProduct) ∪ {y}
      isCompact' := L₀.isCompact.union isCompact_singleton
      nonempty' := by
        obtain ⟨z, hz⟩ := L₀.nonempty
        exact ⟨z, Or.inl hz⟩ }
  have hL₁ : factorialOccupancy n L₁ = factorialOccupancy n K := by
    ext u
    constructor
    · intro hu
      obtain ⟨z, hz, hzu⟩ :=
        (mem_factorialOccupancy n L₁ u).mp hu
      change z ∈ (L₀ : Set FactorialProduct) ∪ {y} at hz
      rcases hz with hz | hz
      · have hu₀ : u ∈ factorialOccupancy n L₀ :=
          (mem_factorialOccupancy n L₀ u).mpr ⟨z, hz, hzu⟩
        rw [hL₀] at hu₀
        exact hu₀
      · have hzy : z = y := Set.mem_singleton_iff.mp hz
        subst z
        have huw : u = w := hzu.symm.trans hyword
        change u ∈ S
        rw [huw]
        exact hw
    · intro hu
      have hu₀ : u ∈ factorialOccupancy n L₀ := by
        rw [hL₀]
        exact hu
      obtain ⟨z, hz, hzu⟩ :=
        (mem_factorialOccupancy n L₀ u).mp hu₀
      apply (mem_factorialOccupancy n L₁ u).mpr
      exact ⟨z, Or.inl hz, hzu⟩
  have hyL₁ :
      factorialPrefix (n + 1) y ∈ factorialOccupancy (n + 1) L₁ := by
    apply factorialPrefix_mem (n + 1) L₁ y
    exact Or.inr rfl
  have hyL₀ :
      factorialPrefix (n + 1) y ∉ factorialOccupancy (n + 1) L₀ := by
    intro hy
    obtain ⟨z, hz, hzw⟩ :=
      (mem_factorialOccupancy (n + 1) L₀ (factorialPrefix (n + 1) y)).mp hy
    have hzn := hstandard z hz
    have hcoord := congrFun hzw ⟨n, Nat.lt_succ_self n⟩
    change z n = y n at hcoord
    rw [hzn, hyn] at hcoord
    exact hv hcoord.symm
  have hdiff :
      factorialOccupancy (n + 1) L₀ ≠
        factorialOccupancy (n + 1) L₁ := by
    intro h
    apply hyL₀
    rw [h]
    exact hyL₁
  by_cases hK :
      factorialOccupancy (n + 1) K =
        factorialOccupancy (n + 1) L₀
  · refine ⟨L₁, hL₁, ?_⟩
    apply factorialHyperspace_firstDifferentOccupancy n K L₁ hL₁.symm
    intro heq
    exact hdiff (hK.symm.trans heq)
  · exact ⟨L₀, hL₀,
      factorialHyperspace_firstDifferentOccupancy n K L₀ hL₀.symm hK⟩

/-- An open factorial hyperspace ball has the exact diameter of
its least admissible depth's occupancy class.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
private theorem factorialPackingLevel_ediam
    (K : FactorialHyperspace) (R : ℝ) (hR : 0 < R) :
    Metric.ediam (Metric.ball K R) =
      ENNReal.ofReal
        (factorialScale (factorialPackingRadiusLevel R hR)) :=
  factorialHyperspace_ball_pattern_ediam_of_next_level
    (factorialPackingRadiusLevel R hR) R
    (factorialPackingRadiusLevel_spec R hR).1
    (fun U => factorialPacking_ball_eq_level U R hR) K

private theorem factorialWordCount_pow_two (n : ℕ) :
    factorialWordCount n =
      2 ^ (∑ j ∈ Finset.range n,
        (if j = 0 then 1 else j.factorial : ℕ)) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hb : factorialBranching n =
          2 ^ (if n = 0 then 1 else n.factorial : ℕ) := by
        by_cases hn : n = 0 <;> simp [factorialBranching, hn]
      rw [factorialWordCount_succ, ih, Finset.sum_range_succ, hb, pow_add]

private theorem factorialWordCount_ge_nat (n : ℕ) :
    n ≤ factorialWordCount n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hp : 0 < factorialWordCount n := by
        rw [factorialWordCount_pow_two]
        exact pow_pos (by norm_num : 0 < (2 : ℕ)) _
      have hb : 2 ≤ factorialBranching n :=
        factorialBranching_two_le n
      have hmul : factorialWordCount n * 2 ≤
          factorialWordCount n * factorialBranching n :=
        Nat.mul_le_mul_left _ hb
      have hbound : n + 1 ≤ factorialWordCount n * 2 := by omega
      rw [factorialWordCount_succ]
      exact hbound.trans hmul

private theorem factorialWordExponent_sum_le (m : ℕ) :
    (∑ j ∈ Finset.range (m + 2),
      (if j = 0 then 1 else j.factorial : ℕ)) ≤
        2 * (m + 1).factorial := by
  induction m with
  | zero =>
      norm_num [Finset.sum_range_succ]
  | succ m ih =>
      have hrange : m + 1 + 2 = m + 2 + 1 := by omega
      rw [hrange, Finset.sum_range_succ]
      have hif : (if m + 2 = 0 then 1 else (m + 2).factorial : ℕ) =
          (m + 2).factorial := by simp
      have hf : (m + 2).factorial =
          (m + 2) * (m + 1).factorial := rfl
      rw [hif, hf]
      have hpos : 1 ≤ (m + 1).factorial := Nat.factorial_pos _
      nlinarith

/-- For every positive exponent the exponential jump denominator
eventually dominates the number of depth-n cylinders plus n.
The domination is by 2^(s·n!), not merely by s·n!.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2, factorial tail. -/
theorem factorialJumpPacking_exponential_dominates
    (s : ℝ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop,
      (factorialWordCount n : ℝ) + (n : ℝ) ≤
        (2 : ℝ) ^ (s * (n.factorial : ℝ)) := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈4 / s⌉₊ + 2, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 :=
    ⟨n - 2, by omega⟩
  have hm : 4 / s ≤ (m : ℝ) := by
    have hceil : ⌈4 / s⌉₊ ≤ m := by omega
    exact (Nat.le_ceil (4 / s)).trans (by exact_mod_cast hceil)
  have hsm : 4 ≤ s * (m : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hs).mp hm
  have hfacNat : (m + 2).factorial =
      (m + 2) * (m + 1).factorial := rfl
  have hf : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    have hFNat : 1 ≤ (m + 1).factorial := Nat.factorial_pos _
    exact_mod_cast hFNat
  have hsumNat := factorialWordExponent_sum_le m
  have hsum :
      ((∑ j ∈ Finset.range (m + 2),
        (if j = 0 then 1 else j.factorial : ℕ)) : ℝ) ≤
          2 * ((m + 1).factorial : ℝ) := by
    exact_mod_cast hsumNat
  have hmul :
      4 * ((m + 1).factorial : ℝ) ≤
        (s * (m : ℝ)) * ((m + 1).factorial : ℝ) :=
    mul_le_mul_of_nonneg_right hsm (by positivity)
  have hfac :
      ((m + 2).factorial : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
    exact_mod_cast hfacNat
  have hsf : 0 ≤ s * ((m + 1).factorial : ℝ) :=
    mul_nonneg hs.le (by positivity)
  have hfour :
      4 * ((m + 1).factorial : ℝ) ≤
        s * ((m + 2).factorial : ℝ) := by
    have hm2nat : m ≤ m + 2 := by omega
    have hm2 : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast hm2nat
    have hprod : s * (m : ℝ) ≤ s * ((m + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hm2 hs.le
    calc
      4 * ((m + 1).factorial : ℝ) ≤
          (s * (m : ℝ)) * ((m + 1).factorial : ℝ) := hmul
      _ ≤ (s * ((m + 2 : ℕ) : ℝ)) *
            ((m + 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = s * ((m + 2).factorial : ℝ) := by
        rw [hfac]
        ring
  have hexponent :
      ((∑ j ∈ Finset.range (m + 2),
        (if j = 0 then 1 else j.factorial : ℕ)) : ℝ) + 1 ≤
        s * ((m + 2).factorial : ℝ) := by
    nlinarith only [hsum, hf, hfour]
  have hsumCast :
      (((∑ j ∈ Finset.range (m + 2),
          (if j = 0 then 1 else j.factorial : ℕ)) : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (m + 2),
          (((if j = 0 then 1 else j.factorial : ℕ)) : ℝ) :=
    Nat.cast_sum _ _
  have hwordpower :
      (factorialWordCount (m + 2) : ℝ) =
        (2 : ℝ) ^ ((∑ j ∈ Finset.range (m + 2),
          (if j = 0 then 1 else j.factorial : ℕ)) : ℝ) := by
    simp only [factorialWordCount_pow_two, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast]
    exact congrArg (fun t : ℝ => (2 : ℝ) ^ t) hsumCast
  have htwice :
      2 * (factorialWordCount (m + 2) : ℝ) ≤
        (2 : ℝ) ^ (s * ((m + 2).factorial : ℝ)) := by
    calc
      2 * (factorialWordCount (m + 2) : ℝ) =
          (2 : ℝ) ^ ((∑ j ∈ Finset.range (m + 2),
            (if j = 0 then 1 else j.factorial : ℕ)) : ℝ) * 2 := by
              rw [hwordpower]
              ring
      _ = (2 : ℝ) ^ (((∑ j ∈ Finset.range (m + 2),
            (if j = 0 then 1 else j.factorial : ℕ)) : ℝ) + 1) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              norm_num
      _ ≤ (2 : ℝ) ^ (s * ((m + 2).factorial : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) hexponent
  have hge : ((m + 2 : ℕ) : ℝ) ≤
      (factorialWordCount (m + 2) : ℝ) := by
    exact_mod_cast factorialWordCount_ge_nat (m + 2)
  linarith only [htwice, hge]

private theorem factorialJumpPacking_weight_scale
    (s : ℝ) (n : ℕ) (hn : 0 < n) :
    jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) =
      ENNReal.ofReal ((2 : ℝ) ^
        (-((2 : ℝ) ^ (s * (n.factorial : ℝ))))) := by
  have hp : 0 < factorialScale n := factorialScale_pos n
  have hd0 : ENNReal.ofReal (factorialScale n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hp).ne'
  have hdtop : ENNReal.ofReal (factorialScale n) ≠ ⊤ := by simp
  rw [jumpPowerWeight_of_pos_finite s _ hd0 hdtop]
  have hr : (ENNReal.ofReal (factorialScale n)).toReal =
      factorialScale n :=
    ENNReal.toReal_ofReal hp.le
  rw [hr]
  have hscale : factorialScale n =
      (2 : ℝ) ^ (-(n.factorial : ℝ)) := by
    have hn0 : n ≠ 0 := hn.ne'
    simp only [factorialScale, hn0, ↓reduceIte,
      one_div, inv_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  rw [hscale, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -(n.factorial : ℝ) * (-s) =
      s * (n.factorial : ℝ) := by ring
  rw [hexp]

private theorem factorialJumpPacking_term_le_geometric
    (s : ℝ) (n : ℕ) (hn : 0 < n)
    (hdom : (factorialWordCount n : ℝ) + (n : ℝ) ≤
        (2 : ℝ) ^ (s * (n.factorial : ℝ))) :
    (factorialPatternCount n : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) ≤
      (2⁻¹ : ℝ≥0∞) ^ n := by
  have hw := factorialJumpPacking_weight_scale s n hn
  have hcount : (factorialPatternCount n : ℝ) ≤
      (2 : ℝ) ^ (factorialWordCount n : ℝ) := by
    unfold factorialPatternCount
    calc
      ((2 ^ factorialWordCount n - 1 : ℕ) : ℝ) ≤
          ((2 ^ factorialWordCount n : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le (2 ^ factorialWordCount n) 1
      _ = (2 : ℝ) ^ (factorialWordCount n : ℝ) := by
        push_cast
        rw [Real.rpow_natCast]
  have hreal :
      (factorialPatternCount n : ℝ) *
        (2 : ℝ) ^ (-((2 : ℝ) ^ (s * (n.factorial : ℝ)))) ≤
      (2 : ℝ) ^ (-(n : ℝ)) := by
    calc
      (factorialPatternCount n : ℝ) *
          (2 : ℝ) ^ (-((2 : ℝ) ^ (s * (n.factorial : ℝ)))) ≤
        (2 : ℝ) ^ (factorialWordCount n : ℝ) *
          (2 : ℝ) ^ (-((2 : ℝ) ^ (s * (n.factorial : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = (2 : ℝ) ^ ((factorialWordCount n : ℝ) -
          (2 : ℝ) ^ (s * (n.factorial : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
      _ ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hdom])
  have hterm :
      (factorialPatternCount n : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) =
        ENNReal.ofReal ((factorialPatternCount n : ℝ) *
          (2 : ℝ) ^ (-((2 : ℝ) ^ (s * (n.factorial : ℝ))))) := by
    rw [hw]
    simp
  have hgeo :
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) =
        (2⁻¹ : ℝ≥0∞) ^ n := by
    have hrealPow : (2 : ℝ) ^ (-(n : ℝ)) = (1 / 2 : ℝ) ^ n := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast]
      simp [← inv_pow]
    rw [hrealPow, ENNReal.ofReal_pow
      (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat]
  rw [hterm, ← hgeo]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem factorialJumpPacking_term_finite
    (s : ℝ) (n : ℕ) :
    (factorialPatternCount n : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) ≠ ⊤ := by
  have hp : 0 < factorialScale n := factorialScale_pos n
  have hnotzero : ENNReal.ofReal (factorialScale n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hp).ne'
  have hnotop : ENNReal.ofReal (factorialScale n) ≠ ⊤ := by simp
  have hweight :
      jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) ≠ ⊤ := by
    rw [jumpPowerWeight_of_pos_finite s _ hnotzero hnotop]
    simp
  exact (ENNReal.mul_lt_top (by simp) hweight.lt_top).ne

/-- The level-mass series is finite for every positive jump
exponent. The level-n term is eventually at most 2^(-n).
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialJumpPacking_levelSeries_finite
    (s : ℝ) (hs : 0 < s) :
    (∑' n : ℕ,
      (factorialPatternCount n : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n))) ≠ ⊤ := by
  let f : ℕ → ℝ≥0∞ := fun n =>
    (factorialPatternCount n : ℝ≥0∞) *
      jumpPowerWeight s (ENNReal.ofReal (factorialScale n))
  let g : ℕ → ℝ≥0∞ := fun n => (2⁻¹ : ℝ≥0∞) ^ n
  have hbound : ∀ᶠ n : ℕ in atTop, f n ≤ g n := by
    filter_upwards
      [factorialJumpPacking_exponential_dominates s hs,
        eventually_ge_atTop (1 : ℕ)] with n hd hn
    exact factorialJumpPacking_term_le_geometric s n hn hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hfin : ∀ n, f n ≠ ⊤ :=
    factorialJumpPacking_term_finite s
  have hsplit :
      (∑' n, f n) =
        (∑ n ∈ Finset.range N, f n) + ∑' k, f (k + N) :=
    (Summable.sum_add_tsum_nat_add' (k := N) ENNReal.summable).symm
  have hhead : ∑ n ∈ Finset.range N, f n ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr (fun n _ => (hfin n).lt_top)).ne
  have htail : (∑' k, f (k + N)) ≤ (∑' k, g (k + N)) :=
    ENNReal.tsum_le_tsum (fun k => hN _ (Nat.le_add_left N k))
  have hgeom : (∑' n, g n) ≠ ⊤ := by
    simp [g]
  have hshift : (∑' k, g (k + N)) ≤ (∑' n, g n) :=
    ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) g
  change (∑' n, f n) ≠ ⊤
  rw [hsplit]
  exact ENNReal.add_ne_top.mpr
    ⟨hhead, (lt_of_le_of_lt (htail.trans hshift) hgeom.lt_top).ne⟩

private theorem factorialJumpPacking_tsum_ite_eq
    (f : ℕ → ℝ≥0∞) (M : ℕ) :
    (∑' n : ℕ, if M ≤ n then f n else 0) =
      ∑' k : ℕ, f (k + M) := by
  have hindicator :
      (fun n => if M ≤ n then f n else 0) =
        fun n => {n | M ≤ n}.indicator f n := by
    funext n
    simp [Set.indicator_apply]
  rw [hindicator, ← tsum_subtype {n | M ≤ n} f]
  let e : ℕ ≃ {n : ℕ // M ≤ n} :=
    { toFun := fun k => ⟨k + M, Nat.le_add_left M k⟩
      invFun := fun ⟨n, _⟩ => n - M
      left_inv := fun k => Nat.add_sub_cancel k M
      right_inv := fun ⟨n, hn⟩ => Subtype.ext (Nat.sub_add_cancel hn) }
  have hshift :
      (∑' x : {n : ℕ // M ≤ n}, f x.val) =
        ∑' k : ℕ, f (e k).val :=
    (Equiv.tsum_eq e (fun n => f n.val)).symm
  exact hshift

/-- The factorial-level mass tails converge to zero for each
positive jump exponent. The cutoff uses actual ball diameters.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialJumpPackingTail_tendsto_zero
    (s : ℝ) (hs : 0 < s) :
    Tendsto (factorialJumpPackingTail s) atTop (𝓝 0) := by
  let f : ℕ → ℝ≥0∞ := fun n =>
    (factorialPatternCount n : ℝ≥0∞) *
      jumpPowerWeight s (ENNReal.ofReal (factorialScale n))
  have hfin : (∑' n, f n) ≠ ⊤ :=
    factorialJumpPacking_levelSeries_finite s hs
  have htail (M : ℕ) :
      factorialJumpPackingTail s M = ∑' k, f (k + M) := by
    exact factorialJumpPacking_tsum_ite_eq f M
  have hfun :
      factorialJumpPackingTail s =
        (fun M => ∑' k : ℕ, f (k + M)) := funext htail
  rw [hfun]
  exact ENNReal.tendsto_sum_nat_add f hfin

/-- A disjoint packing whose actual diameters are bounded by
the M-th factorial scale has total jump mass bounded by the
level series beginning at M, independently of its ball radii.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialPackingMass_le_tail
    (F : Set (FactorialHyperspace × ℝ))
    (hF : IsDisjointMetricBallFamily
      (Set.univ : Set FactorialHyperspace) F)
    (s : ℝ) (M : ℕ)
    (hcut : ∀ a ∈ F,
      Metric.ediam (Metric.ball a.1 a.2) ≤
        ENNReal.ofReal (factorialScale M)) :
    (∑' a : F, jumpPowerWeight s
      (Metric.ediam (Metric.ball a.val.1 a.val.2))) ≤
      factorialJumpPackingTail s M := by
  let level := factorialPackingLevel F hF
  let weight : F → ℝ≥0∞ := fun a =>
    jumpPowerWeight s
      (Metric.ediam (Metric.ball a.val.1 a.val.2))
  have hlevel (a : F) : M ≤ level a := by
    have hR := (hF.2.1 a.val a.property).2
    have hdiam := factorialPackingLevel_ediam a.val.1 a.val.2 hR
    have hscaleBound :
        ENNReal.ofReal (factorialScale (level a)) ≤
          ENNReal.ofReal (factorialScale M) := by
      change ENNReal.ofReal
        (factorialScale (factorialPackingRadiusLevel a.val.2 hR)) ≤ _
      rw [← hdiam]
      exact hcut a.val a.property
    have hreal :
        factorialScale (level a) ≤ factorialScale M :=
      (ENNReal.ofReal_le_ofReal_iff
        (factorialScale_pos M).le).mp hscaleBound
    by_contra hbad
    have hlt : level a < M := Nat.lt_of_not_ge hbad
    exact (not_le_of_gt (factorialScale_strictAnti hlt)) hreal
  have hfiber (n : ℕ) :
      (∑' a : level ⁻¹' {n}, weight a.val) ≤
        if M ≤ n then
          (factorialPatternCount n : ℝ≥0∞) *
            jumpPowerWeight s (ENNReal.ofReal (factorialScale n))
        else 0 := by
    by_cases hMn : M ≤ n
    · have hconst : ∀ a : level ⁻¹' {n},
          weight a.val =
            jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) := by
        intro a
        have hR := (hF.2.1 a.val.val a.val.property).2
        have hdiam := factorialPackingLevel_ediam
          a.val.val.1 a.val.val.2 hR
        have hn : level a.val = n := a.property
        change factorialPackingRadiusLevel a.val.val.2 hR = n at hn
        rw [hn] at hdiam
        exact congrArg (jumpPowerWeight s) hdiam
      simp only [ite_eq_left hMn]
      simp_rw [hconst]
      rw [ENNReal.tsum_const]
      have hc := (factorialPackingLayer_finite_card F hF n).2
      have hset :
          level ⁻¹' {n} = factorialPackingLayer F hF n := rfl
      rw [← hset] at hc
      exact mul_le_mul' (by exact_mod_cast hc) le_rfl
    · simp only [ite_eq_right hMn]
      apply le_of_eq
      apply ENNReal.tsum_eq_zero.mpr
      intro a
      have hna : level a.val = n := a.property
      exact (hMn (hna ▸ hlevel a.val)).elim
  calc
    (∑' a : F,
      jumpPowerWeight s (Metric.ediam (Metric.ball a.val.1 a.val.2))) =
        ∑' a : F, weight a := rfl
    _ = ∑' n, ∑' a : level ⁻¹' {n}, weight a.val :=
      (ENNReal.tsum_fiberwise weight level).symm
    _ ≤ ∑' n, if M ≤ n then
        (factorialPatternCount n : ℝ≥0∞) *
          jumpPowerWeight s (ENNReal.ofReal (factorialScale n))
        else 0 :=
      ENNReal.tsum_le_tsum hfiber
    _ = factorialJumpPackingTail s M := rfl

/-- Jump actual-diameter packing content at the M-th factorial
scale is controlled by the corresponding mass tail.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_jumpContent_le_tail
    (s : ℝ) (M : ℕ) :
    jumpActualDiameterPackingContent
        (Set.univ : Set FactorialHyperspace) s
        (factorialScale M) ≤ factorialJumpPackingTail s M := by
  unfold jumpActualDiameterPackingContent
  refine iSup_le fun F => iSup_le fun hF => ?_
  exact factorialPackingMass_le_tail F hF.1 s M hF.2

/-- At every strictly positive jump exponent the actual-diameter
packing premeasure of the factorial hyperspace vanishes.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_jumpPremeasure_zero
    (s : ℝ) (hs : 0 < s) :
    jumpActualDiameterPackingPremeasure
      (Set.univ : Set FactorialHyperspace) s = 0 := by
  have htail := factorialJumpPackingTail_tendsto_zero s hs
  have hbound (M : ℕ) :
      jumpActualDiameterPackingPremeasure
        (Set.univ : Set FactorialHyperspace) s ≤
          factorialJumpPackingTail s M := by
    calc
      jumpActualDiameterPackingPremeasure
          (Set.univ : Set FactorialHyperspace) s ≤
        jumpActualDiameterPackingContent
          (Set.univ : Set FactorialHyperspace) s
          (factorialScale M) := by
            unfold jumpActualDiameterPackingPremeasure
            exact iInf_le_of_le (factorialScale M)
              (iInf_le_of_le (factorialScale_pos M) le_rfl)
      _ ≤ factorialJumpPackingTail s M :=
        factorialHyperspace_jumpContent_le_tail s M
  have hzero :
      jumpActualDiameterPackingPremeasure
        (Set.univ : Set FactorialHyperspace) s ≤ 0 :=
    ge_of_tendsto' htail hbound
  exact le_antisymm hzero bot_le

/-- The factorial hyperspace has zero gauged packing dimension
for the actual-diameter jump of the power gauge.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_jumpPackingDimension_eq_zero :
    jumpActualDiameterPackingDimension
      (Set.univ : Set FactorialHyperspace) = 0 :=
  factorialHyperspace_jumpPackingDimension_zero_of_premeasure
    (fun s hs => factorialHyperspace_jumpPremeasure_zero s hs)

end

end Kolmogorov.PointToSet
