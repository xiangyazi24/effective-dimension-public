/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyComplexityGale
import EffectiveDimension.Dimension.RelativeKaryCapitalLowerSemicomputable
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.Oracle.Universal.Enumeration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational lower cuts for Billingsley capital

A computable positive cylinder weight has a lower-semicomputable
reciprocal rational power. Finite products preserve this property,
as does multiplication by a nonnegative lower-semicomputable
function. Applied to relative oracle prefix mass, this gives the
Billingsley complexity capital.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3 and Theorem 4.1.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Topology BigOperators

noncomputable section

/-- Rational exponentiation with a natural exponent is computable.
Mayordomo (2002), rational approximations to powers. -/
private theorem billingsleyRatPow_computable :
    Computable (fun p : ℚ × ℕ => p.1 ^ p.2) := by
  let step : ℚ × ℕ → ℕ × ℚ → ℚ := fun z q => q.2 * z.1
  have hstep : Computable
      (fun z : (ℚ × ℕ) × (ℕ × ℚ) => step z.1 z.2) :=
    computable₂_ratMul.comp
      (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)
  have hrec := Computable.nat_rec (h := step) Computable.snd
    (Computable.const 1) hstep.to₂
  exact hrec.of_eq fun p => by
    induction p.2 with
    | zero => simp [step]
    | succ n ih => simp [step, ih, pow_succ, mul_comm]

/-- The cast of a nonnegative rational is its numerator divided by its
positive denominator. Mayordomo (2002), rational arithmetic. -/
private theorem billingsleyRatCast (s : ℚ) (hs : 0 ≤ s) :
    (s : ℝ) =
      ((s.num.toNat : ℕ) : ℝ) / (s.den : ℝ) := by
  have hn : (0 : ℤ) ≤ s.num := Rat.num_nonneg.mpr hs
  have heq : ((s.num.toNat : ℕ) : ℤ) = s.num :=
    Int.toNat_of_nonneg hn
  calc
    (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
    _ = ((s.num.toNat : ℕ) : ℝ) / (s.den : ℝ) := by
      simpa only [Int.cast_natCast] using
        (congrArg
          (fun z : ℤ => (z : ℝ) / (s.den : ℝ)) heq).symm

/-- A rational comparison with a rational reciprocal power is decidable
by clearing the positive rational denominator after raising to the
denominator of the exponent. Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyRpowCut_computable (s : ℚ) :
    Computable (fun z : ℚ × ℚ =>
      decide (z.2 < 0 ∨
        z.2 ^ s.den * z.1 ^ s.num.toNat < 1)) := by
  have hqargs : Computable (fun z : ℚ × ℚ => (z.2, s.den)) :=
    (Computable.snd : Computable (fun z : ℚ × ℚ => z.2)).pair
      (Computable.const s.den)
  have hrargs : Computable (fun z : ℚ × ℚ => (z.1, s.num.toNat)) :=
    (Computable.fst : Computable (fun z : ℚ × ℚ => z.1)).pair
      (Computable.const s.num.toNat)
  have hqpow := billingsleyRatPow_computable.comp hqargs
  have hrpow := billingsleyRatPow_computable.comp hrargs
  have hmul := computable₂_ratMul.comp hqpow hrpow
  have hneg := computable₂_ratLt.comp
    (Computable.snd : Computable (fun z : ℚ × ℚ => z.2))
    (Computable.const (0 : ℚ))
  have hlt := computable₂_ratLt.comp hmul (Computable.const (1 : ℚ))
  have hor : Computable₂ (fun b c : Bool => b || c) :=
    (Primrec.dom_bool₂ (fun b c : Bool => b || c)).to_comp
  have h := Computable₂.comp hor hneg hlt
  exact h.of_eq fun z => by simp

/-- For a positive rational base, the computable rational cut above is
exactly the strict lower cut of its real reciprocal power.
Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyRpowCut_iff (s : ℚ) (hs : 0 ≤ s)
    {r q : ℚ} (hr : 0 < r) :
    (q : ℝ) < (r : ℝ) ^ (-(s : ℝ)) ↔
      q < 0 ∨ q ^ s.den * r ^ s.num.toNat < 1 := by
  by_cases hq : q < 0
  · constructor
    · intro _
      exact Or.inl hq
    · intro _
      exact lt_of_lt_of_le
        (by exact_mod_cast hq)
        (le_of_lt (Real.rpow_pos_of_pos
          (by exact_mod_cast hr) _))
  · have hq0 : 0 ≤ (q : ℝ) := by
      exact_mod_cast (le_of_not_gt hq)
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hdR : 0 < (s.den : ℝ) := by exact_mod_cast s.den_pos
    have hexp :
        (-(s : ℝ)) * (s.den : ℝ) =
          -((s.num.toNat : ℕ) : ℝ) := by
      rw [billingsleyRatCast s hs]
      field_simp
    have hpow :
        ((r : ℝ) ^ (-(s : ℝ))) ^ s.den =
          ((r : ℝ) ^ (s.num.toNat : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrR.le, hexp,
        Real.rpow_neg hrR.le, Real.rpow_natCast]
    have hroot :
        ((q : ℝ) < (r : ℝ) ^ (-(s : ℝ))) ↔
          (q : ℝ) ^ s.den <
            ((r : ℝ) ^ (-(s : ℝ))) ^ s.den := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      exact (Real.rpow_lt_rpow_iff hq0
        (le_of_lt (Real.rpow_pos_of_pos hrR _)) hdR).symm
    have hpoly :
        (q : ℝ) ^ s.den <
            ((r : ℝ) ^ s.num.toNat)⁻¹ ↔
          (q : ℝ) ^ s.den * (r : ℝ) ^ s.num.toNat < 1 := by
      rw [inv_eq_one_div]
      exact lt_div_iff₀ (pow_pos hrR _)
    rw [hroot, hpow, hpoly]
    constructor
    · intro h
      exact Or.inr (by exact_mod_cast h)
    · rintro (hneg | h)
      · exact (hq hneg).elim
      · exact_mod_cast h

/-- A constant rational real is lower semicomputable relative to every
oracle. Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleyLowerSemicomputable_const
    {α : Type*} [Primcodable α] (A : Set ℕ) (c : ℚ) :
    IsLowerSemicomputableIn A (fun _ : α => (c : ℝ)) := by
  change IsREIn A (fun xq : α × ℚ => (xq.2 : ℝ) < (c : ℝ))
  have h := computable₂_ratLt.computableIn₂.comp
    (ComputableIn.snd :
      ComputableIn {charOracle A} (fun xq : α × ℚ => xq.2))
    (ComputableIn.const c)
  have hdec : ComputableIn {charOracle A}
      (fun xq : α × ℚ => decide (xq.2 < c)) :=
    h.of_eq (fun _ => rfl)
  have hre : IsREIn A (fun xq : α × ℚ => xq.2 < c) :=
    isREIn_of_computableIn_decide A _ hdec
  have heq :
      (fun xq : α × ℚ => (xq.2 : ℝ) < (c : ℝ)) =
      (fun xq : α × ℚ => xq.2 < c) := by
    funext xq
    apply propext
    constructor <;> intro hlt <;> exact_mod_cast hlt
  rw [heq]
  exact hre

/-- Multiplication by a positive lower-semicomputable real preserves
lower semicomputability when the other factor is nonnegative and
lower semicomputable. Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyLowerSemicomputable_mul
    {α : Type*} [Primcodable α] (A : Set ℕ)
    {f g : α → ℝ}
    (hf : IsLowerSemicomputableIn A f)
    (hg : IsLowerSemicomputableIn A g)
    (hfpos : ∀ x, 0 < f x)
    (hgnonneg : ∀ x, 0 ≤ g x) :
    IsLowerSemicomputableIn A (fun x => f x * g x) := by
  classical
  let Z := (α × ℚ) × (ℚ × ℚ)
  let cut : Z → Prop := fun z =>
    0 < z.2.1 ∧
      (z.2.1 : ℝ) < f z.1.1 ∧
      (z.2.2 : ℝ) < g z.1.1 ∧
      z.1.2 < z.2.1 * z.2.2
  change IsREIn A (fun xq : α × ℚ => (xq.2 : ℝ) < f xq.1) at hf
  change IsREIn A (fun xq : α × ℚ => (xq.2 : ℝ) < g xq.1) at hg
  have hZfst : ComputableIn {charOracle A} (fun z : Z => z.1) :=
    ComputableIn.fst
  have hZsnd : ComputableIn {charOracle A} (fun z : Z => z.2) :=
    ComputableIn.snd
  have hfstAQ : ComputableIn {charOracle A}
      (fun p : α × ℚ => p.1) := ComputableIn.fst
  have hsndAQ : ComputableIn {charOracle A}
      (fun p : α × ℚ => p.2) := ComputableIn.snd
  have hfstQQ : ComputableIn {charOracle A}
      (fun p : ℚ × ℚ => p.1) := ComputableIn.fst
  have hsndQQ : ComputableIn {charOracle A}
      (fun p : ℚ × ℚ => p.2) := ComputableIn.snd
  have hargsF : ComputableIn {charOracle A}
      (fun z : Z => (z.1.1, z.2.1)) :=
    (hfstAQ.comp hZfst).pair (hfstQQ.comp hZsnd)
  have hargsG : ComputableIn {charOracle A}
      (fun z : Z => (z.1.1, z.2.2)) :=
    (hfstAQ.comp hZfst).pair (hsndQQ.comp hZsnd)
  have hfr : IsREIn A
      (fun z : Z => (z.2.1 : ℝ) < f z.1.1) :=
    IsREIn.comp hf hargsF
  have hgr : IsREIn A
      (fun z : Z => (z.2.2 : ℝ) < g z.1.1) :=
    IsREIn.comp hg hargsG
  have hR : ComputableIn {charOracle A} (fun z : Z => z.2.1) :=
    hfstQQ.comp hZsnd
  have hT : ComputableIn {charOracle A} (fun z : Z => z.2.2) :=
    hsndQQ.comp hZsnd
  have hQ : ComputableIn {charOracle A} (fun z : Z => z.1.2) :=
    hsndAQ.comp hZfst
  have hRpos : ComputableIn {charOracle A}
      (fun z : Z => decide ((0 : ℚ) < z.2.1)) :=
    computable₂_ratLt.computableIn₂.comp
      (ComputableIn.const (0 : ℚ)) hR
  have hRT : ComputableIn {charOracle A}
      (fun z : Z => z.2.1 * z.2.2) :=
    computable₂_ratMul.computableIn₂.comp hR hT
  have hQlt : ComputableIn {charOracle A}
      (fun z : Z => decide (z.1.2 < z.2.1 * z.2.2)) :=
    computable₂_ratLt.computableIn₂.comp hQ hRT
  have hand : ComputableIn₂ {charOracle A}
      (fun b c : Bool => b && c) :=
    (Primrec.dom_bool₂ (fun b c : Bool => b && c)).to_comp.computableIn₂
  have hdec := hand.comp hRpos hQlt
  have hdec' : ComputableIn {charOracle A}
      (fun z : Z => decide
        ((0 : ℚ) < z.2.1 ∧ z.1.2 < z.2.1 * z.2.2)) :=
    hdec.of_eq (fun z => by simp only [Bool.decide_and])
  have hrat : IsREIn A
      (fun z : Z => (0 : ℚ) < z.2.1 ∧ z.1.2 < z.2.1 * z.2.2) :=
    isREIn_of_computableIn_decide A _ hdec'
  have hcut : IsREIn A cut := by
    simpa [cut, and_assoc, and_left_comm, and_comm] using
      (hfr.and hgr).and hrat
  have hprojected : IsREIn A
      (fun xq : α × ℚ => ∃ rt : ℚ × ℚ, cut (xq, rt)) :=
    IsREIn.exists hcut
  have hEq :
      (fun xq : α × ℚ => (xq.2 : ℝ) < f xq.1 * g xq.1) =
        (fun xq : α × ℚ =>
          ∃ rt : ℚ × ℚ, cut (xq, rt)) := by
    funext xq
    apply propext
    constructor
    · intro hq
      by_cases hqneg : (xq.2 : ℝ) < 0
      · obtain ⟨r, hr0, hrf⟩ :=
          exists_rat_btwn (hfpos xq.1)
        have hqdiv : (xq.2 : ℝ) / (r : ℝ) < g xq.1 :=
          (div_neg_of_neg_of_pos hqneg hr0).trans_le
            (hgnonneg xq.1)
        obtain ⟨t, hqt, htg⟩ := exists_rat_btwn hqdiv
        have hqprod : (xq.2 : ℝ) < (r : ℝ) * (t : ℝ) := by
          rw [mul_comm]; exact (div_lt_iff₀ hr0).mp hqt
        exact ⟨(r, t), by
          refine ⟨by exact_mod_cast hr0, hrf, htg, ?_⟩
          exact_mod_cast hqprod⟩
      · have hq0 : 0 ≤ (xq.2 : ℝ) := le_of_not_gt hqneg
        have hgpos : 0 < g xq.1 := by
          by_contra h
          have hg0 : g xq.1 ≤ 0 := le_of_not_gt h
          have hfg : f xq.1 * g xq.1 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (le_of_lt (hfpos xq.1)) hg0
          linarith
        have hqdiv : (xq.2 : ℝ) / g xq.1 < f xq.1 :=
          (div_lt_iff₀ hgpos).2 hq
        obtain ⟨r, hrlo, hrhi⟩ :=
          exists_rat_btwn hqdiv
        have hrpos : 0 < (r : ℝ) :=
          lt_of_le_of_lt (div_nonneg hq0 hgpos.le) hrlo
        have hqrg : (xq.2 : ℝ) < (r : ℝ) * g xq.1 :=
          (div_lt_iff₀ hgpos).mp hrlo
        have hqdiv' : (xq.2 : ℝ) / (r : ℝ) < g xq.1 :=
          (div_lt_iff₀ hrpos).2 (by rw [mul_comm]; exact hqrg)
        obtain ⟨t, hqt, htg⟩ :=
          exists_rat_btwn hqdiv'
        have hqprod : (xq.2 : ℝ) < (r : ℝ) * (t : ℝ) := by
          rw [mul_comm]; exact (div_lt_iff₀ hrpos).mp hqt
        exact ⟨(r, t), by
          refine ⟨by exact_mod_cast hrpos, hrhi, htg, ?_⟩
          exact_mod_cast hqprod⟩
    · rintro ⟨⟨r, t⟩, hrpos, hrf, htg, hqprod⟩
      have hrposR : 0 < (r : ℝ) := by exact_mod_cast hrpos
      have hrt : (r : ℝ) * (t : ℝ) < f xq.1 * g xq.1 := by
        calc
          (r : ℝ) * (t : ℝ) < (r : ℝ) * g xq.1 :=
            mul_lt_mul_of_pos_left htg hrposR
          _ ≤ f xq.1 * g xq.1 :=
            mul_le_mul_of_nonneg_right hrf.le (hgnonneg xq.1)
      exact lt_trans (by exact_mod_cast hqprod) hrt
  change IsREIn A
    (fun xq : α × ℚ => (xq.2 : ℝ) < f xq.1 * g xq.1)
  rw [hEq]
  exact hprojected

/-- A natural power of a positive lower-semicomputable real, with a
computable exponent, is lower semicomputable. Lutz–Mayordomo (2008),
Section 3. -/
theorem billingsleyLowerSemicomputable_natPow
    {α : Type*} [Primcodable α] (A : Set ℕ)
    {f : α → ℝ}
    (hf : IsLowerSemicomputableIn A f)
    (hfpos : ∀ x, 0 < f x)
    (n : α → ℕ) (hn : Computable n) :
    IsLowerSemicomputableIn A (fun x => f x ^ n x) := by
  classical
  let U := (α × ℚ) × ℕ
  let Z := U × ℚ
  let cut : Z → Prop := fun z =>
    0 < z.2 ∧
      (z.2 : ℝ) < f z.1.1.1 ∧
      z.1.1.2 < z.2 ^ z.1.2
  change IsREIn A (fun xq : α × ℚ => (xq.2 : ℝ) < f xq.1) at hf
  have hZfst : ComputableIn {charOracle A}
      (fun z : Z => z.1) := ComputableIn.fst
  have hZsnd : ComputableIn {charOracle A}
      (fun z : Z => z.2) := ComputableIn.snd
  have hUfst : ComputableIn {charOracle A}
      (fun u : U => u.1) := ComputableIn.fst
  have hUsnd : ComputableIn {charOracle A}
      (fun u : U => u.2) := ComputableIn.snd
  have hfstAQ : ComputableIn {charOracle A}
      (fun p : α × ℚ => p.1) := ComputableIn.fst
  have hsndAQ : ComputableIn {charOracle A}
      (fun p : α × ℚ => p.2) := ComputableIn.snd
  have hfr : IsREIn A
      (fun z : Z => (z.2 : ℝ) < f z.1.1.1) :=
    IsREIn.comp hf
      ((hfstAQ.comp (hUfst.comp hZfst)).pair hZsnd)
  have hR : ComputableIn {charOracle A}
      (fun z : Z => z.2) := hZsnd
  have hQ : ComputableIn {charOracle A}
      (fun z : Z => z.1.1.2) :=
    hsndAQ.comp (hUfst.comp hZfst)
  have hM : ComputableIn {charOracle A}
      (fun z : Z => z.1.2) :=
    hUsnd.comp hZfst
  have hpow := billingsleyRatPow_computable.computableIn.comp
    (hR.pair hM)
  have hpow' := hpow.of_eq (fun _ => rfl)
  have hRpos := computable₂_ratLt.computableIn₂.comp
    (ComputableIn.const (0 : ℚ)) hR
  have hQlt := computable₂_ratLt.computableIn₂.comp hQ hpow'
  have hand : ComputableIn₂ {charOracle A}
      (fun b c : Bool => b && c) :=
    (Primrec.dom_bool₂ (fun b c : Bool => b && c)).to_comp.computableIn₂
  have hdec := hand.comp hRpos hQlt
  have hdec' : ComputableIn {charOracle A}
      (fun z : Z => decide ((0 : ℚ) < z.2 ∧ z.1.1.2 < z.2 ^ z.1.2)) :=
    hdec.of_eq (fun z => by simp [Bool.decide_and])
  have hrat : IsREIn A
      (fun z : Z =>
        (0 : ℚ) < z.2 ∧ z.1.1.2 < z.2 ^ z.1.2) :=
    isREIn_of_computableIn_decide A _ hdec'
  have hcut : IsREIn A cut := by
    simpa [cut, and_assoc, and_left_comm, and_comm] using
      hfr.and hrat
  have hprojected : IsREIn A
      (fun u : U => ∃ r : ℚ, cut (u, r)) :=
    IsREIn.exists hcut
  have hEqExpBound :
      (fun u : U => (u.1.2 : ℝ) < f u.1.1 ^ u.2) =
        (fun u : U => ∃ r : ℚ, cut (u, r)) := by
    funext u
    apply propext
    constructor
    · intro hq
      have hpowCont : ContinuousAt
          (fun y : ℝ => y ^ u.2) (f u.1.1) :=
        continuousAt_id.pow u.2
      have hpowEvent :
          {y : ℝ | (u.1.2 : ℝ) < y ^ u.2} ∈
            𝓝 (f u.1.1) :=
        hpowCont.eventually (isOpen_Ioi.mem_nhds hq)
      have hposEvent :
          {y : ℝ | 0 < y} ∈ 𝓝 (f u.1.1) :=
        isOpen_Ioi.mem_nhds (hfpos u.1.1)
      have hset :
          {y : ℝ | 0 < y ∧ (u.1.2 : ℝ) < y ^ u.2} ∈
            𝓝 (f u.1.1) := by
        change
          {y : ℝ | 0 < y} ∩
            {y : ℝ | (u.1.2 : ℝ) < y ^ u.2} ∈
            𝓝 (f u.1.1)
        exact Filter.inter_mem hposEvent hpowEvent
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hset
      have hdense : f u.1.1 - ε / 2 < f u.1.1 := by
        linarith only [hε]
      obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn hdense
      have hdist : dist (r : ℝ) (f u.1.1) < ε := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hrhi.le)]
        linarith
      have hrball : (r : ℝ) ∈ Metric.ball (f u.1.1) ε :=
        Metric.mem_ball.mpr hdist
      rcases hball hrball with ⟨hrpos, hqpow⟩
      exact ⟨r, by exact_mod_cast hrpos, hrhi, by exact_mod_cast hqpow⟩
    · rintro ⟨r, hrpos, hrf, hqpow⟩
      have hrposR : 0 < (r : ℝ) := by exact_mod_cast hrpos
      have hpow : (r : ℝ) ^ u.2 ≤ f u.1.1 ^ u.2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow hrposR.le hrf.le (by positivity)
      exact lt_of_lt_of_le (by exact_mod_cast hqpow) hpow
  have hExpBound : IsREIn A
      (fun u : U => (u.1.2 : ℝ) < f u.1.1 ^ u.2) := by
    rw [hEqExpBound]
    exact hprojected
  have hN := hn.computableIn.comp (hfstAQ.comp hUfst)
  have hEqNat :=
    (PrimrecRel.comp Primrec.eq
      (Primrec.fst : Primrec (fun p : ℕ × ℕ => p.1))
      (Primrec.snd : Primrec (fun p : ℕ × ℕ => p.2))).decide.to_comp
  have hEqDec := hEqNat.computableIn.comp (hN.pair hUsnd)
  have hEqDec' := hEqDec.of_eq (fun _ => rfl)
  have hEqRE : IsREIn A
      (fun u : U => n u.1.1 = u.2) :=
    isREIn_of_computableIn_decide A _ hEqDec'
  have hGraph : IsREIn A
      (fun u : U =>
        n u.1.1 = u.2 ∧
          (u.1.2 : ℝ) < f u.1.1 ^ u.2) :=
    hEqRE.and hExpBound
  have hprojectedN : IsREIn A
      (fun xq : α × ℚ =>
        ∃ m : ℕ, n xq.1 = m ∧
          (xq.2 : ℝ) < f xq.1 ^ m) := by
    simpa [U] using (IsREIn.exists hGraph)
  have hEqPowCut :
      (fun xq : α × ℚ => (xq.2 : ℝ) < f xq.1 ^ n xq.1) =
        (fun xq : α × ℚ =>
          ∃ m : ℕ, n xq.1 = m ∧
            (xq.2 : ℝ) < f xq.1 ^ m) := by
    funext xq
    apply propext
    constructor
    · intro hq
      exact ⟨n xq.1, rfl, hq⟩
    · rintro ⟨m, hnm, hq⟩
      simpa [hnm] using hq
  change IsREIn A
    (fun xq : α × ℚ => (xq.2 : ℝ) < f xq.1 ^ n xq.1)
  rw [hEqPowCut]
  exact hprojectedN

/-- Finite products of positive lower-semicomputable real families are
lower semicomputable. Lutz–Mayordomo (2008), Section 3. -/
theorem billingsleyLowerSemicomputable_finsetProd
    {α β : Type*} [Primcodable α] (A : Set ℕ)
    (S : Finset β) (f : β → α → ℝ)
    (hf : ∀ b ∈ S, IsLowerSemicomputableIn A (f b))
    (hpos : ∀ b ∈ S, ∀ x, 0 < f b x) :
    IsLowerSemicomputableIn A (fun x => ∏ b ∈ S, f b x) := by
  classical
  revert hf hpos
  induction S using Finset.induction_on with
  | empty =>
      intro hf hpos
      simpa using billingsleyLowerSemicomputable_const A (α := α) 1
  | @insert b S hb ih =>
      intro hf hpos
      have htail := ih
        (fun c hc => hf c (Finset.mem_insert_of_mem hc))
        (fun c hc x => hpos c (Finset.mem_insert_of_mem hc) x)
      have hhead := hf b (Finset.mem_insert_self b S)
      have htailNonneg : ∀ x, 0 ≤ ∏ c ∈ S, f c x := by
        intro x
        exact Finset.prod_nonneg fun c hc =>
          le_of_lt (hpos c (Finset.mem_insert_of_mem hc) x)
      have hmul := billingsleyLowerSemicomputable_mul A hhead htail
        (fun x => hpos b (Finset.mem_insert_self b S) x)
        htailNonneg
      simpa [Finset.prod_insert, hb] using hmul

/-- The reciprocal power of each strictly positive letter weight is
lower semicomputable from upper rational approximations to that weight.
Lutz–Mayordomo (2008), Section 3; Mayordomo (2002). -/
theorem billingsleyLetterScale_lowerSemicomputable {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ) (A : Set ℕ)
    (hs : 0 ≤ s)
    (hnegative : IsLowerSemicomputableIn A
      (fun a : Fin k => -π.weight a)) :
    IsLowerSemicomputableIn A
      (fun a : Fin k => π.weight a ^ (-(s : ℝ))) := by
  classical
  let Z := (Fin k × ℚ) × ℚ
  let test : Z → Prop := fun z =>
    ((0 : ℚ) < z.2 ∧
      ((-z.2 : ℚ) : ℝ) < -π.weight z.1.1) ∧
      (z.1.2 < 0 ∨ z.1.2 ^ s.den * z.2 ^ s.num.toNat < 1)
  change IsREIn A
    (fun aq : Fin k × ℚ => (aq.2 : ℝ) < -π.weight aq.1)
    at hnegative
  have hNeg : Computable (fun r : ℚ => -r) := by
    have h := computable₂_ratSub.comp
      (Computable.const (0 : ℚ))
      (Computable.id : Computable (fun r : ℚ => r))
    exact h.of_eq (fun r => by simp)
  have hZfst : ComputableIn {charOracle A}
      (fun z : Z => z.1) := ComputableIn.fst
  have hZsnd : ComputableIn {charOracle A}
      (fun z : Z => z.2) := ComputableIn.snd
  have hAQfst : ComputableIn {charOracle A}
      (fun aq : Fin k × ℚ => aq.1) := ComputableIn.fst
  have hAQsnd : ComputableIn {charOracle A}
      (fun aq : Fin k × ℚ => aq.2) := ComputableIn.snd
  have hNegMap : ComputableIn {charOracle A}
      (fun z : Z => (z.1.1, -z.2)) := by
    have h := (hAQfst.comp hZfst).pair
      (hNeg.computableIn.comp hZsnd)
    exact h.of_eq (fun _ => rfl)
  have hUpper : IsREIn A
      (fun z : Z => ((-z.2 : ℚ) : ℝ) < -π.weight z.1.1) :=
    IsREIn.comp hnegative hNegMap
  have hPositiveDec : ComputableIn {charOracle A}
      (fun z : Z => decide ((0 : ℚ) < z.2)) := by
    have h := computable₂_ratLt.computableIn₂.comp
      (ComputableIn.const (0 : ℚ)) hZsnd
    exact h.of_eq (fun _ => rfl)
  have hPositive : IsREIn A
      (fun z : Z => (0 : ℚ) < z.2) :=
    isREIn_of_computableIn_decide A _ hPositiveDec
  have hPowerDec : ComputableIn {charOracle A}
      (fun z : Z => decide
        (z.1.2 < 0 ∨
          z.1.2 ^ s.den * z.2 ^ s.num.toNat < 1)) := by
    have hargs := hZsnd.pair (hAQsnd.comp hZfst)
    have h := (billingsleyRpowCut_computable s).computableIn.comp hargs
    exact h.of_eq (fun _ => rfl)
  have hPower : IsREIn A
      (fun z : Z =>
        z.1.2 < 0 ∨ z.1.2 ^ s.den * z.2 ^ s.num.toNat < 1) :=
    isREIn_of_computableIn_decide A _ hPowerDec
  have hTest : IsREIn A test := by
    simpa only [test] using (hPositive.and hUpper).and hPower
  have hProjected : IsREIn A
      (fun aq : Fin k × ℚ => ∃ r : ℚ, test (aq, r)) :=
    IsREIn.exists hTest
  have hCut :
      (fun aq : Fin k × ℚ =>
        (aq.2 : ℝ) < π.weight aq.1 ^ (-(s : ℝ))) =
      (fun aq : Fin k × ℚ =>
        ∃ r : ℚ, test (aq, r)) := by
    funext aq
    apply propext
    constructor
    · intro hq
      have hcont : ContinuousAt
          (fun y : ℝ => y ^ (-(s : ℝ))) (π.weight aq.1) :=
        Real.continuousAt_rpow_const (π.weight aq.1)
          (-(s : ℝ)) (Or.inl (ne_of_gt (π.positive aq.1)))
      have hset :
          {y : ℝ | (aq.2 : ℝ) < y ^ (-(s : ℝ))} ∈
            𝓝 (π.weight aq.1) :=
        hcont.eventually (isOpen_Ioi.mem_nhds hq)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hset
      have hNear :
          π.weight aq.1 < π.weight aq.1 + ε / 2 := by
        linarith only [hε]
      obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn hNear
      have hrposR : (0 : ℝ) < (r : ℝ) :=
        (π.positive aq.1).trans hrlo
      have hrpos : (0 : ℚ) < r := by exact_mod_cast hrposR
      have hdist : dist (r : ℝ) (π.weight aq.1) < ε := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrlo.le)]
        linarith only [hrhi, hε]
      have hpow : (aq.2 : ℝ) < (r : ℝ) ^ (-(s : ℝ)) :=
        hball (Metric.mem_ball.mpr hdist)
      refine ⟨r, ⟨⟨hrpos, ?_⟩, ?_⟩⟩
      · simpa using (neg_lt_neg hrlo)
      · exact (billingsleyRpowCut_iff s hs hrpos).mp hpow
    · rintro ⟨r, ⟨hrpos, hrupper⟩, hpoly⟩
      have hrupperR : (-(r : ℝ)) < -π.weight aq.1 := by
        simpa using hrupper
      have hweight : π.weight aq.1 ≤ (r : ℝ) := by
        linarith only [hrupperR]
      have hsR : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hmon :
          (r : ℝ) ^ (-(s : ℝ)) ≤
            π.weight aq.1 ^ (-(s : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos
          (π.positive aq.1) hweight (neg_nonpos.mpr hsR)
      have hpow : (aq.2 : ℝ) < (r : ℝ) ^ (-(s : ℝ)) :=
        (billingsleyRpowCut_iff s hs hrpos).mpr hpoly
      exact hpow.trans_le hmon
  change IsREIn A
    (fun aq : Fin k × ℚ =>
      (aq.2 : ℝ) < π.weight aq.1 ^ (-(s : ℝ)))
  rw [hCut]
  exact hProjected

end

end Kolmogorov.PointToSet
