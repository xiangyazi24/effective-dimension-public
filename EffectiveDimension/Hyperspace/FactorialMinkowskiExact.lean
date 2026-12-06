/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.FactorialMinkowski
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact jump upper Minkowski dimension of the factorial hyperspace

The factorial hyperspace has jump upper Minkowski dimension one.
For radii strictly between consecutive factorial scales, the
open-ball cover uses occupancy patterns of depth n+1. Its branching
factor at the last coordinate is 2^(n!), so the exponential
domination estimate at exponent s-1 controls the extra level
whenever s > 1.

The jump weight is monotone with the numerical radius. A geometric
estimate at the upper endpoint of each scale interval therefore
controls all radii, not only a prescribed subsequence.

Reference: Lutz, Lutz and Mayordomo (2023), Theorem 5.2,
equations (2.12)–(2.13).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

noncomputable section

private theorem factorialMinkowski_succ_exponential_dominates
    (s : ℝ) (hs : 1 < s) :
    ∀ᶠ n : ℕ in atTop,
      (factorialWordCount (n + 1) : ℝ) + (n : ℝ) ≤
        (2 : ℝ) ^ (s * (n.factorial : ℝ)) := by
  have ht : 0 < s - 1 := by linarith only [hs]
  filter_upwards
    [factorialJumpPacking_exponential_dominates (s - 1) ht,
      eventually_ge_atTop (1 : ℕ)] with n hdom hn
  have hn0 : n ≠ 0 := by omega
  have hbranch : factorialBranching n = 2 ^ n.factorial := by
    simp [factorialBranching, hn0]
  have hrec :
      (factorialWordCount (n + 1) : ℝ) =
        (factorialWordCount n : ℝ) *
          (2 : ℝ) ^ (n.factorial : ℝ) := by
    simp only [factorialWordCount_succ, hbranch,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hpow : 1 ≤ (2 : ℝ) ^ (n.factorial : ℝ) :=
    Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (by positivity)
  have hnmul :
      (n : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (n.factorial : ℝ) := by
    calc
      (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
  calc
    (factorialWordCount (n + 1) : ℝ) + (n : ℝ) =
        (factorialWordCount n : ℝ) *
          (2 : ℝ) ^ (n.factorial : ℝ) + (n : ℝ) := by
            rw [hrec]
    _ ≤ (factorialWordCount n : ℝ) *
          (2 : ℝ) ^ (n.factorial : ℝ) +
          (n : ℝ) * (2 : ℝ) ^ (n.factorial : ℝ) :=
      add_le_add le_rfl hnmul
    _ = ((factorialWordCount n : ℝ) + (n : ℝ)) *
          (2 : ℝ) ^ (n.factorial : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ ((s - 1) * (n.factorial : ℝ)) *
          (2 : ℝ) ^ (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hdom (by positivity)
    _ = (2 : ℝ) ^ (s * (n.factorial : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

private theorem factorialMinkowski_jumpWeight_mono_radius
    (s : ℝ) (hs : 0 ≤ s) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    jumpPowerWeight s (ENNReal.ofReal ρ) ≤
      jumpPowerWeight s (ENNReal.ofReal R) := by
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hρ0 : ENNReal.ofReal ρ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hρ).ne'
  have hR0 : ENNReal.ofReal R ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hR).ne'
  have hρtop : ENNReal.ofReal ρ ≠ ⊤ := by simp
  have hRtop : ENNReal.ofReal R ≠ ⊤ := by simp
  rw [jumpPowerWeight_of_pos_finite s _ hρ0 hρtop,
    jumpPowerWeight_of_pos_finite s _ hR0 hRtop,
    ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal hR.le]
  have hpow :
      R ^ (-s) ≤ ρ ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hρ hρR (by linarith only [hs])
  have hexp :
      (2 : ℝ) ^ (-(ρ ^ (-s))) ≤
        (2 : ℝ) ^ (-(R ^ (-s))) :=
    Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hpow)
  exact ENNReal.ofReal_le_ofReal hexp

private theorem factorialMinkowski_jumpWeight_scale
    (s : ℝ) (n : ℕ) (hn : 0 < n) :
    jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) =
      ENNReal.ofReal
        ((2 : ℝ) ^ (-((2 : ℝ) ^
          (s * (n.factorial : ℝ))))) := by
  have hp : 0 < factorialScale n := factorialScale_pos n
  have hd0 : ENNReal.ofReal (factorialScale n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hp).ne'
  have hdtop : ENNReal.ofReal (factorialScale n) ≠ ⊤ := by simp
  rw [jumpPowerWeight_of_pos_finite s _ hd0 hdtop]
  have hr :
      (ENNReal.ofReal (factorialScale n)).toReal =
        factorialScale n := ENNReal.toReal_ofReal hp.le
  rw [hr]
  have hscale :
      factorialScale n =
        (2 : ℝ) ^ (-(n.factorial : ℝ)) := by
    have hn0 : n ≠ 0 := hn.ne'
    simp only [factorialScale, hn0, ↓reduceIte,
      one_div, inv_pow, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
  rw [hscale, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp :
      -(n.factorial : ℝ) * (-s) =
        s * (n.factorial : ℝ) := by ring
  rw [hexp]

private theorem factorialMinkowski_next_pattern_mass_le_geometric
    (s : ℝ) (n : ℕ) (hn : 0 < n)
    (hdom :
      (factorialWordCount (n + 1) : ℝ) + (n : ℝ) ≤
        (2 : ℝ) ^ (s * (n.factorial : ℝ))) :
    (factorialPatternCount (n + 1) : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) ≤
      (2⁻¹ : ℝ≥0∞) ^ n := by
  have hw := factorialMinkowski_jumpWeight_scale s n hn
  have hcount :
      (factorialPatternCount (n + 1) : ℝ) ≤
        (2 : ℝ) ^ (factorialWordCount (n + 1) : ℝ) := by
    unfold factorialPatternCount
    calc
      ((2 ^ factorialWordCount (n + 1) - 1 : ℕ) : ℝ) ≤
          ((2 ^ factorialWordCount (n + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le
              (2 ^ factorialWordCount (n + 1)) 1
      _ = (2 : ℝ) ^ (factorialWordCount (n + 1) : ℝ) := by
        push_cast
        rw [Real.rpow_natCast]
  have hreal :
      (factorialPatternCount (n + 1) : ℝ) *
        (2 : ℝ) ^ (-((2 : ℝ) ^ (s * (n.factorial : ℝ)))) ≤
      (2 : ℝ) ^ (-(n : ℝ)) := by
    calc
      (factorialPatternCount (n + 1) : ℝ) *
          (2 : ℝ) ^ (-((2 : ℝ) ^ (s * (n.factorial : ℝ)))) ≤
        (2 : ℝ) ^ (factorialWordCount (n + 1) : ℝ) *
          (2 : ℝ) ^ (-((2 : ℝ) ^ (s * (n.factorial : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = (2 : ℝ) ^ ((factorialWordCount (n + 1) : ℝ) -
          (2 : ℝ) ^ (s * (n.factorial : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
      _ ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith only [hdom])
  have hterm :
      (factorialPatternCount (n + 1) : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) =
        ENNReal.ofReal
          ((factorialPatternCount (n + 1) : ℝ) *
            (2 : ℝ) ^ (-((2 : ℝ) ^
              (s * (n.factorial : ℝ))))) := by
    rw [hw]
    simp
  have hgeo :
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) =
        (2⁻¹ : ℝ≥0∞) ^ n := by
    have hrealPow :
        (2 : ℝ) ^ (-(n : ℝ)) = (1 / 2 : ℝ) ^ n := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast]
      simp [← inv_pow]
    rw [hrealPow, ENNReal.ofReal_pow
      (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
    rw [one_div, ENNReal.ofReal_inv_of_pos
      (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [hterm, ← hgeo]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem factorialMinkowski_gap_mass_le_geometric
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : 0 < n)
    (ρ : ℝ)
    (hlo : factorialScale (n + 1) < ρ)
    (hhi : ρ ≤ factorialScale n)
    (hdom :
      (factorialWordCount (n + 1) : ℝ) + (n : ℝ) ≤
        (2 : ℝ) ^ (s * (n.factorial : ℝ))) :
    openBallCoveringNumber
        (Set.univ : Set FactorialHyperspace) ρ *
      jumpPowerWeight s (ENNReal.ofReal ρ) ≤
        (2⁻¹ : ℝ≥0∞) ^ n := by
  have hρpos : 0 < ρ :=
    lt_trans (factorialScale_pos (n + 1)) hlo
  have hweight :=
    factorialMinkowski_jumpWeight_mono_radius
      s hs hρpos hhi
  have hcover :=
    factorialHyperspace_openCoveringNumber_of_gap n ρ hlo hhi
  calc
    openBallCoveringNumber
        (Set.univ : Set FactorialHyperspace) ρ *
        jumpPowerWeight s (ENNReal.ofReal ρ) =
      (factorialPatternCount (n + 1) : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal ρ) := by
          rw [hcover]
          rfl
    _ ≤ (factorialPatternCount (n + 1) : ℝ≥0∞) *
          jumpPowerWeight s
            (ENNReal.ofReal (factorialScale n)) :=
      mul_le_mul' le_rfl hweight
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ n :=
      factorialMinkowski_next_pattern_mass_le_geometric
        s n hn hdom

private theorem factorialMinkowski_exists_scale_gap
    (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ 1) :
    ∃ n : ℕ,
      factorialScale (n + 1) < ρ ∧ ρ ≤ factorialScale n := by
  obtain ⟨N, hN⟩ := factorialScale_eventually_lt ρ hρ
  have hex : ∃ k : ℕ, factorialScale k < ρ :=
    ⟨N, hN N le_rfl⟩
  cases hidx : Nat.find hex with
  | zero =>
      have hbad : factorialScale 0 < ρ := by
        simpa only [hidx] using (Nat.find_spec hex)
      rw [factorialScale_zero] at hbad
      exact False.elim ((not_lt_of_ge hsmall) hbad)
  | succ n =>
      refine ⟨n, ?_, ?_⟩
      · simpa only [hidx, Nat.succ_eq_add_one] using
          (Nat.find_spec hex)
      · have hminimal : ¬ factorialScale n < ρ :=
          Nat.find_min hex (by rw [hidx]; omega)
        exact le_of_not_gt hminimal

private theorem factorialMinkowski_eventually_mass_le_geometric
    (s : ℝ) (hs : 1 < s) (N : ℕ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      openBallCoveringNumber
          (Set.univ : Set FactorialHyperspace) ρ *
        jumpPowerWeight s (ENNReal.ofReal ρ) ≤
          (2⁻¹ : ℝ≥0∞) ^ N := by
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp
      (factorialMinkowski_succ_exponential_dominates s hs)
  let P : ℕ := max 1 (max N M)
  have hPpos : 0 < P := by
    dsimp [P]
    omega
  have hNP : N ≤ P := by
    dsimp [P]
    omega
  have hMP : M ≤ P := by
    dsimp [P]
    omega
  have hρpos :
      ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), 0 < ρ := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ using hρ
  have hρsmall :
      ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
        ρ < factorialScale P := by
    have h :
        ∀ᶠ ρ : ℝ in 𝓝 (0 : ℝ),
          ρ < factorialScale P :=
      Iio_mem_nhds (factorialScale_pos P)
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hρpos, hρsmall] with ρ hpositive hcut
  have hPone : factorialScale P ≤ 1 := by
    have hscale :=
      factorialScale_strictAnti.antitone (Nat.zero_le P)
    simpa only [factorialScale_zero] using hscale
  have hsmall : ρ ≤ 1 :=
    (le_of_lt hcut).trans hPone
  obtain ⟨n, hlo, hhi⟩ :=
    factorialMinkowski_exists_scale_gap ρ hpositive hsmall
  have hPn : P ≤ n := by
    by_contra hbad
    have hnP : n + 1 ≤ P := by omega
    have hscale :
        factorialScale P ≤ factorialScale (n + 1) :=
      factorialScale_strictAnti.antitone hnP
    linarith only [hscale, hcut, hlo]
  have hnpos : 0 < n := lt_of_lt_of_le hPpos hPn
  have hNn : N ≤ n := hNP.trans hPn
  have hMn : M ≤ n := hMP.trans hPn
  have hdom := hM n hMn
  calc
    openBallCoveringNumber
        (Set.univ : Set FactorialHyperspace) ρ *
      jumpPowerWeight s (ENNReal.ofReal ρ) ≤
        (2⁻¹ : ℝ≥0∞) ^ n :=
      factorialMinkowski_gap_mass_le_geometric
        s (by linarith only [hs]) n hnpos ρ hlo hhi hdom
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ N :=
      pow_le_pow_right_of_le_one'
        (by norm_num : (2⁻¹ : ℝ≥0∞) ≤ 1) hNn

/-- For each exponent s > 1, the factorial hyperspace's
open-ball covering number multiplied by the jump weight at the
same numerical radius converges to zero, and thus has zero
limsup as the positive radius tends to zero.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2,
equations (2.12)–(2.13). -/
theorem factorialHyperspace_jumpMass_limsup_zero
    (s : ℝ) (hs : 1 < s) :
    limsup
      (fun ρ : ℝ =>
        openBallCoveringNumber
          (Set.univ : Set FactorialHyperspace) ρ *
        jumpPowerWeight s (ENNReal.ofReal ρ))
      (𝓝[>] (0 : ℝ)) = 0 := by
  have hgeom :
      Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n)
        atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)
  have hlim :
      Tendsto
        (fun ρ : ℝ =>
          openBallCoveringNumber
            (Set.univ : Set FactorialHyperspace) ρ *
          jumpPowerWeight s (ENNReal.ofReal ρ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp
        ((ENNReal.tendsto_nhds_zero.mp hgeom) ε hε)
    filter_upwards
      [factorialMinkowski_eventually_mass_le_geometric s hs N]
      with ρ hρ
    exact hρ.trans (hN N le_rfl)
  exact hlim.limsup_eq

/-- The open-ball numerical-radius jump upper Minkowski dimension
of the factorial hyperspace is at most one, since all s > 1
give vanishing weighted covering limsup.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2,
equations (2.12)–(2.13). -/
theorem factorialHyperspace_jumpUpperMinkowskiDimension_le_one :
    jumpUpperMinkowskiDimension
      (Set.univ : Set FactorialHyperspace) ≤ 1 := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεpos : (0 : ℝ) < (ε : ℝ) :=
    NNReal.coe_pos.mpr hε
  have hs : 1 < 1 + (ε : ℝ) := by
    linarith only [hεpos]
  have hzero :=
    factorialHyperspace_jumpMass_limsup_zero
      (1 + (ε : ℝ)) hs
  calc
    jumpUpperMinkowskiDimension
        (Set.univ : Set FactorialHyperspace) ≤
      ENNReal.ofReal (1 + (ε : ℝ)) := by
        unfold jumpUpperMinkowskiDimension
        refine iInf_le_of_le (1 + (ε : ℝ))
          (iInf_le_of_le (by linarith only [hs])
            (iInf_le _ hzero))
    _ = (1 : ℝ≥0∞) + ε := by
      rw [ENNReal.ofReal_add
        (by norm_num : (0 : ℝ) ≤ 1)
        (NNReal.coe_nonneg ε)]
      simp only [ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

/-- The jump upper Minkowski dimension of the factorial
hyperspace is exactly one. The lower bound comes from
quarter-scale occupancy growth; the upper bound uses all
positive radii and the correct depth-(n+1) cover.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2,
equations (2.12)–(2.13). -/
theorem factorialHyperspace_jumpUpperMinkowskiDimension_eq_one :
    jumpUpperMinkowskiDimension
      (Set.univ : Set FactorialHyperspace) = 1 :=
  le_antisymm
    factorialHyperspace_jumpUpperMinkowskiDimension_le_one
    factorialHyperspace_one_le_jumpUpperMinkowskiDimension

end

end Kolmogorov.PointToSet
