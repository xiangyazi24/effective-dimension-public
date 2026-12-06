/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.Basic
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

/-- A real is oracle-computable when its singleton family has computable dyadic names.
Lutz–Mayordomo (2008), Theorem 4.6, computability of similarity probabilities. -/
abbrev IsComputableRealIn (A : Set ℕ) (x : ℝ) : Prop :=
  IsComputableRealFamilyIn A (fun _ : Unit => x)

private theorem computableRealIn_iff_dyadic (A : Set ℕ) (x : ℝ) :
    IsComputableRealIn A x ↔
      ∃ q : ℕ → ℚ, ComputableIn {charOracle A} q ∧
        ∀ p, |(q p : ℝ) - x| < (2 : ℝ)⁻¹ ^ p := by
  constructor
  · rintro ⟨q, hq, herr⟩
    refine ⟨fun p => q ((), p), ?_, fun p => herr () p⟩
    have h := hq.comp ((Computable.const ()).pair Computable.id).computableIn
    exact h.of_eq fun p => rfl
  · rintro ⟨q, hq, herr⟩
    refine ⟨fun z => q z.2, ?_, fun i p => herr p⟩
    have h := hq.comp
      (Computable.snd : Computable (fun z : Unit × ℕ => z.2)).computableIn
    exact h.of_eq fun z => rfl

private theorem computableRealIn_mul (A : Set ℕ) {x y : ℝ}
    (hx : IsComputableRealIn A x) (hy : IsComputableRealIn A y) :
    IsComputableRealIn A (x * y) := by
  obtain ⟨u, hu, hue⟩ := (computableRealIn_iff_dyadic A x).mp hx
  obtain ⟨v, hv, hve⟩ := (computableRealIn_iff_dyadic A y).mp hy
  have hC : 0 < |x| + |y| + 1 := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < 1 / (|x| + |y| + 1))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hN' : (|x| + |y| + 1) * (2 : ℝ)⁻¹ ^ N < 1 := by
    nlinarith only [(lt_div_iff₀ hC).mp hN]
  refine (computableRealIn_iff_dyadic A (x * y)).mpr
    ⟨fun p => u (p + N) * v (p + N), ?_, ?_⟩
  · have hs := (Primrec.nat_add.comp Primrec.id (Primrec.const N)).to_comp
    have h := computable₂_ratMul.computableIn₂.comp
      (hu.comp hs.computableIn) (hv.comp hs.computableIn)
    exact h.of_eq fun p => rfl
  · intro p
    push_cast
    have he1 : (2 : ℝ)⁻¹ ^ (p + N) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hub : |(u (p + N) : ℝ)| ≤ |x| + 1 := by
      have h := abs_add_le ((u (p + N) : ℝ) - x) x
      rw [sub_add_cancel] at h
      linarith only [h, hue (p + N), he1]
    calc
      |(u (p + N) : ℝ) * (v (p + N) : ℝ) - x * y| =
          |(u (p + N) : ℝ) * ((v (p + N) : ℝ) - y) +
            ((u (p + N) : ℝ) - x) * y| := by congr 1; ring
      _ ≤ |(u (p + N) : ℝ)| * |(v (p + N) : ℝ) - y| +
          |(u (p + N) : ℝ) - x| * |y| := by
        simpa only [abs_mul] using abs_add_le
          ((u (p + N) : ℝ) * ((v (p + N) : ℝ) - y))
          (((u (p + N) : ℝ) - x) * y)
      _ ≤ (|x| + 1) * (2 : ℝ)⁻¹ ^ (p + N) +
          (2 : ℝ)⁻¹ ^ (p + N) * |y| :=
        add_le_add
          (mul_le_mul hub (hve (p + N)).le (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (hue (p + N)).le (abs_nonneg y))
      _ = (2 : ℝ)⁻¹ ^ p * ((|x| + |y| + 1) * (2 : ℝ)⁻¹ ^ N) := by
        rw [pow_add]; ring
      _ < (2 : ℝ)⁻¹ ^ p * 1 :=
        mul_lt_mul_of_pos_left hN' (by positivity)
      _ = (2 : ℝ)⁻¹ ^ p := mul_one _

/-- Natural powers of an oracle-computable real are oracle-computable.
Lutz–Mayordomo (2008), Theorem 4.6, computability of similarity probabilities. -/
theorem computableRealIn_npow (A : Set ℕ) {x : ℝ}
    (hx : IsComputableRealIn A x) (m : ℕ) :
    IsComputableRealIn A (x ^ m) := by
  induction m with
  | zero =>
      simp only [pow_zero]
      refine (computableRealIn_iff_dyadic A 1).mpr
        ⟨fun _ => 1, (Computable.const (1 : ℚ)).computableIn, ?_⟩
      intro p
      simp
  | succ m ih =>
      rw [pow_succ]
      exact computableRealIn_mul A ih hx

private theorem rationalReciprocal_computable :
    Computable (fun a : ℚ => a⁻¹) := by
  have heq : Computable₂ (fun a b : ℚ => decide (a = b)) :=
    Primrec.eq.decide.to_comp
  have ha := heq.comp
    (Computable.fst : Computable (fun z : ℚ × ℚ => z.1)) (Computable.const 0)
  have hb := heq.comp
    (Computable.snd : Computable (fun z : ℚ × ℚ => z.2)) (Computable.const 0)
  have hm := computable₂_ratMul.comp
    (Computable.fst : Computable (fun z : ℚ × ℚ => z.1))
    (Computable.snd : Computable (fun z : ℚ × ℚ => z.2))
  have hc := heq.comp hm (Computable.const 1)
  have h := (Primrec.dom_finite
    (fun z : Bool × Bool × Bool => cond z.1 z.2.1 z.2.2)).to_comp.comp
      (ha.pair (hb.pair hc))
  have ht : Computable₂ (fun a b : ℚ =>
      cond (decide (a = 0)) (decide (b = 0)) (decide (a * b = 1))) := by
    exact h.of_eq fun z => rfl
  refine ComputableReals.computable_of_verifier ht ?_
  intro a b
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hc : cond (decide (a = 0)) (decide (b = 0))
        (decide (a * b = 1)) = decide (a * b = 1) := by simp [ha0]
    rw [hc, decide_eq_true_eq]
    constructor
    · intro hab
      have h := congrArg (fun t : ℚ => a⁻¹ * t) hab
      simpa only [← mul_assoc, inv_mul_cancel₀ ha0, one_mul, mul_one] using h
    · rintro rfl
      exact mul_inv_cancel₀ ha0

private theorem computableRealIn_inv_pos (A : Set ℕ) {x : ℝ}
    (hx : IsComputableRealIn A x) (hpos : 0 < x) :
    IsComputableRealIn A x⁻¹ := by
  obtain ⟨u, hu, hue⟩ := (computableRealIn_iff_dyadic A x).mp hx
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < min (x / 2) (x * x / 2))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hN₁ : (2 : ℝ)⁻¹ ^ N < x / 2 := (lt_min_iff.mp hN).1
  have hN₂ : (2 : ℝ)⁻¹ ^ N < x * x / 2 := (lt_min_iff.mp hN).2
  refine (computableRealIn_iff_dyadic A x⁻¹).mpr
    ⟨fun p => (u (p + N))⁻¹, ?_, ?_⟩
  · have hs := (Primrec.nat_add.comp Primrec.id (Primrec.const N)).to_comp
    have h := rationalReciprocal_computable.computableIn.comp (hu.comp hs.computableIn)
    exact h.of_eq fun p => rfl
  · intro p
    have he : (2 : ℝ)⁻¹ ^ (p + N) ≤ (2 : ℝ)⁻¹ ^ N := by
      rw [pow_add]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num) : (2 : ℝ)⁻¹ ^ p ≤ 1)
        (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ N)
    have hu0 : x / 2 < (u (p + N) : ℝ) := by
      have h := (abs_lt.mp (hue (p + N))).1
      linarith only [h, he, hN₁]
    have hup : 0 < (u (p + N) : ℝ) := by linarith only [hu0, hpos]
    have hden : x * x / 2 ≤ (u (p + N) : ℝ) * x := by
      have hmul := mul_lt_mul_of_pos_right hu0 hpos
      nlinarith only [hmul]
    have hid : (u (p + N) : ℝ)⁻¹ - x⁻¹ =
        (x - (u (p + N) : ℝ)) / ((u (p + N) : ℝ) * x) := by
      field_simp [ne_of_gt hup, ne_of_gt hpos]
    rw [Rat.cast_inv, hid, abs_div, abs_of_pos (mul_pos hup hpos), abs_sub_comm]
    apply (div_lt_iff₀ (mul_pos hup hpos)).mpr
    calc
      |(u (p + N) : ℝ) - x| < (2 : ℝ)⁻¹ ^ (p + N) := hue (p + N)
      _ = (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ N := pow_add _ _ _
      _ < (2 : ℝ)⁻¹ ^ p * (x * x / 2) :=
        mul_lt_mul_of_pos_left hN₂ (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ p * ((u (p + N) : ℝ) * x) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

private theorem rationalRootPower_computable (b : ℕ) :
    Computable (fun q : ℚ => q ^ b) := by
  induction b with
  | zero =>
      have h := Computable.const (α := ℚ) (1 : ℚ)
      exact h.of_eq fun q => by simp
  | succ b ih =>
      have h := computable₂_ratMul.comp ih Computable.id
      exact h.of_eq fun q => by simp [pow_succ]

private def rationalRootStep (b : ℕ) (c : ℚ) (s : ℚ × ℚ) : ℚ × ℚ :=
  if ((s.1 + s.2) * (2 : ℚ)⁻¹) ^ b ≤ c then
    ((s.1 + s.2) * (2 : ℚ)⁻¹, s.2)
  else
    (s.1, (s.1 + s.2) * (2 : ℚ)⁻¹)

private theorem rationalRootStep_computable (b : ℕ) :
    Computable (fun z : ℚ × (ℚ × ℚ) => rationalRootStep b z.1 z.2) := by
  have hc := (Computable.fst :
    Computable (Prod.fst : ℚ × (ℚ × ℚ) → ℚ))
  have hs := (Computable.snd :
    Computable (Prod.snd : ℚ × (ℚ × ℚ) → ℚ × ℚ))
  have hl := (Computable.fst :
    Computable (Prod.fst : ℚ × ℚ → ℚ)).comp hs
  have hu := (Computable.snd :
    Computable (Prod.snd : ℚ × ℚ → ℚ)).comp hs
  have hm := computable₂_ratMul.comp
    (computable₂_ratAdd.comp hl hu) (Computable.const ((2 : ℚ)⁻¹))
  have hp := (rationalRootPower_computable b).comp hm
  have hle : Computable₂ (fun a d : ℚ => decide (a ≤ d)) :=
    ComputableReals.primrec_ratLe.decide.to_comp
  have hd := hle.comp hp hc
  have h := Computable.cond hd (hm.pair hu) (hl.pair hm)
  exact h.of_eq fun z => by
    simp only [rationalRootStep, cond_eq_ite, decide_eq_true_eq]

private def rationalRootBracket (b : ℕ) (U c : ℚ) (n : ℕ) : ℚ × ℚ :=
  Nat.rec (0, U) (fun _ s => rationalRootStep b c s) n

private theorem rationalRootBracket_computable (b : ℕ) (U : ℚ) :
    Computable (fun z : ℚ × ℕ => rationalRootBracket b U z.1 z.2) := by
  have hc := (Computable.fst :
    Computable (Prod.fst : ℚ × ℕ → ℚ)).comp
      (Computable.fst :
        Computable (Prod.fst : (ℚ × ℕ) × (ℕ × (ℚ × ℚ)) → ℚ × ℕ))
  have hs := (Computable.snd :
    Computable (Prod.snd : ℕ × (ℚ × ℚ) → ℚ × ℚ)).comp
      (Computable.snd :
        Computable (Prod.snd : (ℚ × ℕ) × (ℕ × (ℚ × ℚ)) → ℕ × (ℚ × ℚ)))
  have hstep := (rationalRootStep_computable b).comp (hc.pair hs)
  have h := Computable.nat_rec
    (Computable.snd : Computable (Prod.snd : ℚ × ℕ → ℕ))
    (Computable.const ((0 : ℚ), U)) hstep.to₂
  exact h.of_eq fun z => rfl

private theorem rationalRootStep_enclosure
    (b : ℕ) (hb : 0 < b) {y e : ℝ}
    (hy : 0 ≤ y) (he : 0 < e) (c : ℚ)
    (hc : |(c : ℝ) - y ^ b| < e ^ b)
    (l u : ℚ) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hlo : (l : ℝ) ≤ y + e) (hhi : y ≤ (u : ℝ) + e) :
    0 ≤ (rationalRootStep b c (l, u)).1 ∧
      (rationalRootStep b c (l, u)).1 ≤
        (rationalRootStep b c (l, u)).2 ∧
      ((rationalRootStep b c (l, u)).1 : ℝ) ≤ y + e ∧
      y ≤ ((rationalRootStep b c (l, u)).2 : ℝ) + e ∧
      (rationalRootStep b c (l, u)).2 -
          (rationalRootStep b c (l, u)).1 = (u - l) * (2 : ℚ)⁻¹ := by
  have hml : l ≤ (l + u) * (2 : ℚ)⁻¹ := by linarith only [hlu]
  have hmu : (l + u) * (2 : ℚ)⁻¹ ≤ u := by linarith only [hlu]
  have hm0 : (0 : ℝ) ≤ (((l + u) * (2 : ℚ)⁻¹ : ℚ) : ℝ) := by
    exact_mod_cast hl.trans hml
  by_cases hcmp : ((l + u) * (2 : ℚ)⁻¹) ^ b ≤ c
  · simp only [rationalRootStep, hcmp, ↓reduceIte]
    refine ⟨hl.trans hml, hmu, ?_, hhi, by ring⟩
    by_contra hnot
    have hle : y + e ≤ (((l + u) * (2 : ℚ)⁻¹ : ℚ) : ℝ) :=
      (lt_of_not_ge hnot).le
    have hp := pow_le_pow_left₀ (add_nonneg hy he.le) hle b
    have hs := pow_add_pow_le hy he.le hb.ne'
    have hcast :
        ((((l + u) * (2 : ℚ)⁻¹ : ℚ) : ℝ) ^ b) ≤ (c : ℝ) := by
      exact_mod_cast hcmp
    have herr := (abs_lt.mp hc).2
    linarith only [hp, hs, hcast, herr]
  · simp only [rationalRootStep, hcmp, ↓reduceIte]
    refine ⟨hl, hml, hlo, ?_, by ring⟩
    by_contra hnot
    have hle : (((l + u) * (2 : ℚ)⁻¹ : ℚ) : ℝ) + e ≤ y :=
      (lt_of_not_ge hnot).le
    have hp := pow_le_pow_left₀ (add_nonneg hm0 he.le) hle b
    have hs := pow_add_pow_le hm0 he.le hb.ne'
    have hcast :
        (c : ℝ) < ((((l + u) * (2 : ℚ)⁻¹ : ℚ) : ℝ) ^ b) := by
      exact_mod_cast lt_of_not_ge hcmp
    have herr := (abs_lt.mp hc).1
    linarith only [hp, hs, hcast, herr]

private theorem rationalRootBracket_enclosure
    (b : ℕ) (hb : 0 < b) {y e : ℝ}
    (hy : 0 ≤ y) (he : 0 < e) (c : ℚ)
    (hc : |(c : ℝ) - y ^ b| < e ^ b)
    (U : ℚ) (hU : 0 ≤ U) (hyU : y ≤ (U : ℝ)) (n : ℕ) :
    0 ≤ (rationalRootBracket b U c n).1 ∧
      (rationalRootBracket b U c n).1 ≤ (rationalRootBracket b U c n).2 ∧
      ((rationalRootBracket b U c n).1 : ℝ) ≤ y + e ∧
      y ≤ ((rationalRootBracket b U c n).2 : ℝ) + e ∧
      (rationalRootBracket b U c n).2 - (rationalRootBracket b U c n).1 =
        U * (2 : ℚ)⁻¹ ^ n := by
  induction n with
  | zero =>
      dsimp only [rationalRootBracket]
      refine ⟨le_rfl, hU, ?_, ?_, by simp⟩
      · simpa using add_nonneg hy he.le
      · exact hyU.trans (le_add_of_nonneg_right he.le)
  | succ n ih =>
      rcases ih with ⟨hl, hlu, hlo, hhi, hw⟩
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
        rationalRootStep_enclosure b hb hy he c hc
          (rationalRootBracket b U c n).1 (rationalRootBracket b U c n).2
          hl hlu hlo hhi
      refine ⟨h₁, h₂, h₃, h₄, ?_⟩
      rw [hw] at h₅
      simpa only [rationalRootBracket, pow_succ, mul_assoc] using h₅

private theorem nat_add_one_le_two_pow_real (n : ℕ) :
    (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      simp only [Nat.cast_succ, pow_succ]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith only [ih, hn]

/-- Positive natural roots of oracle-computable positive reals are
oracle-computable by rational interval bisection.
Lutz–Mayordomo (2008), Theorem 4.6, computability of the similarity probability. -/
theorem computableRealIn_rootPos (A : Set ℕ) {x : ℝ}
    (hx : IsComputableRealIn A x) (hpos : 0 < x)
    (b : ℕ) (hb : 0 < b) :
    IsComputableRealIn A (x ^ ((1 : ℝ) / b)) := by
  obtain ⟨q, hq, herror⟩ := (computableRealIn_iff_dyadic A x).1 hx
  have hy : 0 ≤ x ^ ((1 : ℝ) / b) :=
    (Real.rpow_pos_of_pos hpos _).le
  have hyb : (x ^ ((1 : ℝ) / b)) ^ b = x := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow hpos.le hb.ne'
  obtain ⟨M, hM⟩ := exists_nat_gt (x ^ ((1 : ℝ) / b))
  have hyU : x ^ ((1 : ℝ) / b) ≤ (((2 : ℚ) ^ M : ℚ) : ℝ) := by
    have hpow := nat_add_one_le_two_pow_real M
    push_cast
    linarith only [hM, hpow]
  have hp := Primrec.nat_mul.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const b)
  have hi := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const M) Primrec.id) (Primrec.const 2)
  have happrox := hq.comp hp.to_comp.computableIn
  have hbracket := (rationalRootBracket_computable b ((2 : ℚ) ^ M)).computableIn.comp
    (happrox.pair hi.to_comp.computableIn)
  have hout := (Computable.fst :
    Computable (Prod.fst : ℚ × ℚ → ℚ)).computableIn.comp hbracket
  refine (computableRealIn_iff_dyadic A _).2
    ⟨fun p => (rationalRootBracket b ((2 : ℚ) ^ M)
      (q ((p + 2) * b)) (M + p + 2)).1, ?_, ?_⟩
  · exact hout.of_eq fun p => rfl
  · intro p
    have he : 0 < (2 : ℝ)⁻¹ ^ (p + 2) := by positivity
    have hc :
        |(q ((p + 2) * b) : ℝ) - (x ^ ((1 : ℝ) / b)) ^ b| <
          ((2 : ℝ)⁻¹ ^ (p + 2)) ^ b := by
      rw [hyb, ← pow_mul]
      exact herror ((p + 2) * b)
    obtain ⟨_, _, hlo, hhi, hw⟩ :=
      rationalRootBracket_enclosure b hb hy he (q ((p + 2) * b)) hc
        ((2 : ℚ) ^ M) (by positivity) hyU (M + p + 2)
    have hwidth :
        ((rationalRootBracket b ((2 : ℚ) ^ M)
          (q ((p + 2) * b)) (M + p + 2)).2 : ℝ) -
        ((rationalRootBracket b ((2 : ℚ) ^ M)
          (q ((p + 2) * b)) (M + p + 2)).1 : ℝ) =
          (2 : ℝ)⁻¹ ^ (p + 2) := by
      have hw' :
          ((rationalRootBracket b ((2 : ℚ) ^ M)
            (q ((p + 2) * b)) (M + p + 2)).2 : ℝ) -
          ((rationalRootBracket b ((2 : ℚ) ^ M)
            (q ((p + 2) * b)) (M + p + 2)).1 : ℝ) =
            (2 : ℝ) ^ M * (2 : ℝ)⁻¹ ^ (M + p + 2) := by
        have hwcast := congrArg (fun z : ℚ => (z : ℝ)) hw
        push_cast at hwcast
        simpa using hwcast
      rw [hw', show M + p + 2 = M + (p + 2) by omega, pow_add]
      calc
        (2 : ℝ) ^ M * ((2 : ℝ)⁻¹ ^ M * (2 : ℝ)⁻¹ ^ (p + 2)) =
            ((2 : ℝ) ^ M * (2 : ℝ)⁻¹ ^ M) * (2 : ℝ)⁻¹ ^ (p + 2) := by ring
        _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ M * (2 : ℝ)⁻¹ ^ (p + 2) := by
          rw [mul_pow]
        _ = (2 : ℝ)⁻¹ ^ (p + 2) := by norm_num
    have hscale : (2 : ℝ)⁻¹ ^ (p + 2) = (2 : ℝ)⁻¹ ^ p / 4 := by
      norm_num [pow_add]; ring
    have hpositive : 0 < (2 : ℝ)⁻¹ ^ p := by positivity
    apply abs_lt.mpr
    constructor <;> linarith only [hlo, hhi, hwidth, hscale, hpositive]

/-- Positive oracle-computable reals are closed under rational powers.
Lutz–Mayordomo (2008), Lemma 6.5 and Theorem 6.6. -/
theorem computableRealIn_rpow_rat (A : Set ℕ) {x : ℝ}
    (hx : IsComputableRealIn A x) (hpos : 0 < x) (q : ℚ) :
    IsComputableRealIn A (x ^ (q : ℝ)) := by
  have hroot := computableRealIn_rootPos A hx hpos q.den q.pos
  have hp : 0 < x ^ ((1 : ℝ) / q.den) := Real.rpow_pos_of_pos hpos _
  have hz : IsComputableRealIn A
      ((x ^ ((1 : ℝ) / q.den)) ^ q.num) := by
    cases q.num with
    | ofNat n =>
        simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
          computableRealIn_npow A hroot n
    | negSucc n =>
        rw [zpow_negSucc]
        exact computableRealIn_inv_pos A
          (computableRealIn_npow A hroot (n + 1)) (pow_pos hp _)
  have heq :
      x ^ (q : ℝ) = (x ^ ((1 : ℝ) / q.den)) ^ q.num := by
    calc
      x ^ (q : ℝ) =
          x ^ (((1 : ℝ) / q.den) * (q.num : ℝ)) := by
            congr 1
            rw [Rat.cast_def]
            ring
      _ = (x ^ ((1 : ℝ) / q.den)) ^ (q.num : ℝ) :=
        Real.rpow_mul hpos.le _ _
      _ = (x ^ ((1 : ℝ) / q.den)) ^ q.num := Real.rpow_intCast _ _
  rw [heq]
  exact hz

end Kolmogorov.PointToSet
