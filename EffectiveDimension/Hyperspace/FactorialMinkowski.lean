/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.FactorialJumpPackingZero
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump Minkowski growth on the factorial hyperspace

For Lutz, Lutz and Mayordomo (2023), Theorem 5.2, the exact
open-ball covering numbers of the factorial hyperspace have
jump-weighted lower growth at quarter factorial scales.
Combined with the zero actual-diameter packing dimension,
this gives the published-convention counterexample.

The upper Minkowski bound at exponents greater than one is a
separate all-radii estimate.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

noncomputable section

private theorem factorialMinkowski_wordCount_pos (n : ℕ) :
    0 < factorialWordCount n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [factorialWordCount_succ]
      exact Nat.mul_pos ih (factorialBranching_pos n)

private theorem factorialMinkowski_wordCount_succ_ge_pow
    (n : ℕ) (hn : 0 < n) :
    2 ^ n.factorial ≤ factorialWordCount (n + 1) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hb : factorialBranching n = 2 ^ n.factorial := by
    simp [factorialBranching, hn0]
  have hpositive : 1 ≤ factorialWordCount n := by
    have hp := factorialMinkowski_wordCount_pos n
    omega
  rw [factorialWordCount_succ, hb]
  calc
    2 ^ n.factorial = 1 * 2 ^ n.factorial := by simp
    _ ≤ factorialWordCount n * 2 ^ n.factorial :=
      Nat.mul_le_mul_right _ hpositive

private theorem factorialMinkowski_factorial_ge_twice
    (n : ℕ) (hn : 3 ≤ n) :
    2 * n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base =>
      norm_num
  | succ n hn ih =>
      have htwo : 2 ≤ n.factorial := by omega
      simpa only [Nat.factorial_succ, Nat.mul_comm] using
        (Nat.mul_le_mul_right (n + 1) htwo)

private theorem factorialMinkowski_succ_le_pow (n : ℕ) :
    n + 1 ≤ 2 ^ n := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      calc
        n + 1 + 1 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

private theorem factorialMinkowski_exponent_gap
    (s : ℝ) (hst : s < 1) :
    ∀ᶠ n : ℕ in atTop,
      s * ((n.factorial : ℝ) + 2) + 1 ≤
        (n.factorial : ℝ) := by
  have hdelta : 0 < 1 - s := by linarith
  rw [eventually_atTop]
  refine ⟨⌈(2 * s + 1) / (1 - s)⌉₊ + 3, ?_⟩
  intro n hn
  have hceil : ⌈(2 * s + 1) / (1 - s)⌉₊ ≤ n := by omega
  have hratio :
      (2 * s + 1) / (1 - s) ≤ (n : ℝ) :=
    (Nat.le_ceil ((2 * s + 1) / (1 - s))).trans
      (by exact_mod_cast hceil)
  have hproduct : 2 * s + 1 ≤ (n : ℝ) * (1 - s) :=
    (div_le_iff₀ hdelta).mp hratio
  have hfactorial : (n : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial n
  have hmul :
      (1 - s) * (n : ℝ) ≤
        (1 - s) * (n.factorial : ℝ) :=
    mul_le_mul_of_nonneg_left hfactorial hdelta.le
  linarith only [hproduct, hmul]

private theorem factorialMinkowski_quarter_scale
    (n : ℕ) (hn : 0 < n) :
    factorialScale n / 4 =
      (2 : ℝ) ^ (-((n.factorial : ℝ) + 2)) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hscale :
      factorialScale n = (2 : ℝ) ^ (-(n.factorial : ℝ)) := by
    simp only [factorialScale, hn0, ↓reduceIte,
      one_div, inv_pow, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
  rw [hscale]
  rw [show -((n.factorial : ℝ) + 2) =
      -(n.factorial : ℝ) + (-2) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have htwo : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
  rw [htwo]
  ring

private theorem factorialMinkowski_quarter_weight
    (s : ℝ) (n : ℕ) (hn : 0 < n) :
    jumpPowerWeight s (ENNReal.ofReal (factorialScale n / 4)) =
      ENNReal.ofReal
        ((2 : ℝ) ^ (-((2 : ℝ) ^
          (s * ((n.factorial : ℝ) + 2))))) := by
  have heps : 0 < factorialScale n / 4 :=
    div_pos (factorialScale_pos n) (by norm_num)
  have hnonzero : ENNReal.ofReal (factorialScale n / 4) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr heps).ne'
  have hfinite : ENNReal.ofReal (factorialScale n / 4) ≠ ⊤ := by
    simp
  rw [jumpPowerWeight_of_pos_finite s _ hnonzero hfinite]
  rw [ENNReal.toReal_ofReal heps.le,
    factorialMinkowski_quarter_scale n hn]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp :
      -((n.factorial : ℝ) + 2) * (-s) =
        s * ((n.factorial : ℝ) + 2) := by ring
  rw [hexp]

private theorem factorialMinkowski_power_sub_one
    (d : ℕ) (hd : 0 < d) :
    (2 : ℝ) ^ ((d : ℝ) - 1) ≤
      ((2 ^ d - 1 : ℕ) : ℝ) := by
  cases d with
  | zero =>
      omega
  | succ m =>
      have hp : 0 < (2 : ℕ) ^ m := pow_pos (by norm_num) _
      have hnat : (2 : ℕ) ^ m ≤ (2 : ℕ) ^ (m + 1) - 1 := by
        rw [pow_succ]
        omega
      have hexp : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
      exact_mod_cast hnat

private theorem factorialMinkowski_exponential_mass_lower
    (d n : ℕ) (a : ℝ)
    (hd : 0 < d)
    (hdom : a + (n : ℝ) + 1 ≤ (d : ℝ)) :
    (2 : ℝ) ^ (n : ℝ) ≤
      ((2 ^ d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-a) := by
  have hcount := factorialMinkowski_power_sub_one d hd
  calc
    (2 : ℝ) ^ (n : ℝ) ≤
        (2 : ℝ) ^ (((d : ℝ) - 1) + (-a)) :=
      Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hdom])
    _ = (2 : ℝ) ^ ((d : ℝ) - 1) *
        (2 : ℝ) ^ (-a) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ ((2 ^ d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-a) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)

private theorem factorialMinkowski_quarter_mass_lower
    (s : ℝ) (n : ℕ) (hn : 3 ≤ n)
    (hgap : s * ((n.factorial : ℝ) + 2) + 1 ≤
      (n.factorial : ℝ)) :
    ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ)) ≤
      openBallCoveringNumber
        (Set.univ : Set FactorialHyperspace) (factorialScale n / 4) *
        jumpPowerWeight s
          (ENNReal.ofReal (factorialScale n / 4)) := by
  have hnpos : 0 < n := by omega
  have hcountNat :=
    factorialMinkowski_wordCount_succ_ge_pow n hnpos
  have hcount :
      (2 : ℝ) ^ (n.factorial : ℝ) ≤
        (factorialWordCount (n + 1) : ℝ) := by
    calc
      (2 : ℝ) ^ (n.factorial : ℝ) =
          ((2 ^ n.factorial : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        norm_num
      _ ≤ (factorialWordCount (n + 1) : ℝ) := by
        exact_mod_cast hcountNat
  have hfacNat : n + 1 ≤ n.factorial := by
    have htwo := factorialMinkowski_factorial_ge_twice n hn
    omega
  have hfac : (n : ℝ) ≤ (n.factorial : ℝ) - 1 := by
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast hfacNat
    push_cast at hcast
    linarith only [hcast]
  have hnPower : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n : ℝ) := by
    have hnat := factorialMinkowski_succ_le_pow n
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat, Real.rpow_natCast] using hcast
  have hsmall :
      (n : ℝ) + 1 ≤
        (2 : ℝ) ^ ((n.factorial : ℝ) - 1) :=
    hnPower.trans
      (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) hfac)
  have hbig :
      (2 : ℝ) ^ (s * ((n.factorial : ℝ) + 2)) ≤
        (2 : ℝ) ^ ((n.factorial : ℝ) - 1) :=
    Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hgap])
  have htwice :
      (2 : ℝ) ^ (n.factorial : ℝ) =
        2 * (2 : ℝ) ^ ((n.factorial : ℝ) - 1) := by
    rw [show (n.factorial : ℝ) =
      ((n.factorial : ℝ) - 1) + 1 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
    ring
  have hdom :
      (2 : ℝ) ^ (s * ((n.factorial : ℝ) + 2)) +
          (n : ℝ) + 1 ≤
        (factorialWordCount (n + 1) : ℝ) := by
    calc
      _ ≤ 2 * (2 : ℝ) ^ ((n.factorial : ℝ) - 1) := by
        linarith only [hsmall, hbig]
      _ = (2 : ℝ) ^ (n.factorial : ℝ) := htwice.symm
      _ ≤ (factorialWordCount (n + 1) : ℝ) := hcount
  have hreal :=
    factorialMinkowski_exponential_mass_lower
      (factorialWordCount (n + 1)) n
      ((2 : ℝ) ^ (s * ((n.factorial : ℝ) + 2)))
      (factorialMinkowski_wordCount_pos (n + 1)) hdom
  have hterm :
      openBallCoveringNumber
        (Set.univ : Set FactorialHyperspace) (factorialScale n / 4) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n / 4)) =
      ENNReal.ofReal
        (((2 ^ factorialWordCount (n + 1) - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^
            (-((2 : ℝ) ^ (s * ((n.factorial : ℝ) + 2))))) := by
    rw [factorialHyperspace_openCoveringNumber_at_quarter_scale n
        (by omega),
      factorialMinkowski_quarter_weight s n hnpos]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [hterm]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem factorialMinkowski_quarter_mass_eventually_large
    (s : ℝ) (hst : s < 1) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ)) ≤
        openBallCoveringNumber
          (Set.univ : Set FactorialHyperspace) (factorialScale n / 4) *
        jumpPowerWeight s
          (ENNReal.ofReal (factorialScale n / 4)) := by
  filter_upwards
    [factorialMinkowski_exponent_gap s hst,
      eventually_ge_atTop (3 : ℕ)] with n hgap hn
  exact factorialMinkowski_quarter_mass_lower s n hn hgap

private theorem factorialMinkowski_nat_lt_two_pow (n : ℕ) :
    n < 2 ^ n := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      rw [pow_succ]
      omega

/-- At quarter factorial scales, the exact open-cover number
times the jump weight tends to infinity for every exponent
strictly between zero and one. This is the estimate in
Lutz, Lutz and Mayordomo (2023), Theorem 5.2, equation (2.11). -/
theorem factorialHyperspace_quarter_jumpMass_tendsto_top
    (s : ℝ) (_hs : 0 < s) (hst : s < 1) :
    Tendsto
      (fun n : ℕ =>
        openBallCoveringNumber
          (Set.univ : Set FactorialHyperspace) (factorialScale n / 4) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n / 4)))
      atTop (𝓝 (⊤ : ℝ≥0∞)) := by
  have hbound :=
    factorialMinkowski_quarter_mass_eventually_large s hst
  apply ENNReal.tendsto_nhds_top
  intro m
  filter_upwards [hbound, eventually_ge_atTop m] with n hn hmn
  have hnat : m < (2 : ℕ) ^ n :=
    lt_of_le_of_lt hmn (factorialMinkowski_nat_lt_two_pow n)
  have hreal : (m : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
    have hc : (m : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat,
      Real.rpow_natCast] using hc
  have hextended :
      (m : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ)) := by
    simpa only [ENNReal.ofReal_natCast] using
      ((ENNReal.ofReal_lt_ofReal_iff
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n : ℝ))).mpr hreal)
  exact hextended.trans_le hn

private theorem factorialMinkowski_scale_tendsto_zero :
    Tendsto factorialScale atTop (𝓝 (0 : ℝ)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall
      (fun n => lt_trans ha (factorialScale_pos n))
  · intro a ha
    obtain ⟨N, hN⟩ := factorialScale_eventually_lt a ha
    exact eventually_atTop.2 ⟨N, hN⟩

/-- Quarter factorial scales converge to zero through positive
radii, as required in the limsup argument of
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialScale_quarter_tendsto_zero :
    Tendsto (fun n : ℕ => factorialScale n / 4)
      atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [zero_div] using
      factorialMinkowski_scale_tendsto_zero.div_const 4
  · exact Eventually.of_forall (fun n =>
      Set.mem_Ioi.mpr
        (div_pos (factorialScale_pos n)
          (by norm_num : (0 : ℝ) < 4)))

/-- The factorial hyperspace has jump upper Minkowski
dimension at least one, under the open-ball numerical-radius
convention of Lutz, Lutz and Mayordomo (2023),
Theorem 5.2, equations (2.11)–(2.13). -/
theorem factorialHyperspace_one_le_jumpUpperMinkowskiDimension :
    (1 : ℝ≥0∞) ≤
      jumpUpperMinkowskiDimension
        (Set.univ : Set FactorialHyperspace) := by
  apply factorialHyperspace_one_le_jumpMinkowski_of_growth
    factorialScale_quarter_tendsto_zero
  intro s _ hst N
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp
      (factorialMinkowski_quarter_mass_eventually_large s hst)
  refine ⟨max N K, le_max_left N K, ?_⟩
  have hpower :
      (1 : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((max N K : ℕ) : ℝ)) := by
    have hp : (1 : ℝ) ≤
        (2 : ℝ) ^ ((max N K : ℕ) : ℝ) :=
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.cast_nonneg _)
    simpa using ENNReal.ofReal_le_ofReal hp
  exact hpower.trans (hK (max N K) (le_max_right N K))

/-- The actual-diameter jump packing dimension differs from
the open-radius jump upper Minkowski dimension on the factorial
hyperspace. This contradicts the published actual-diameter
interpretation of Lutz, Lutz and Mayordomo (2023),
Theorem 5.2, equations (2.13) and (2.15). -/
theorem factorialHyperspace_jumpPacking_ne_jumpUpperMinkowski :
    jumpActualDiameterPackingDimension
      (Set.univ : Set FactorialHyperspace) ≠
    jumpUpperMinkowskiDimension
      (Set.univ : Set FactorialHyperspace) := by
  intro h
  have hlower := factorialHyperspace_one_le_jumpUpperMinkowskiDimension
  rw [← h, factorialHyperspace_jumpPackingDimension_eq_zero] at hlower
  exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) hlower

end

end Kolmogorov.PointToSet
