/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.ComputableRationalPower

/-!
# Rational powers as an oracle-computable family

Uniform rational approximation of positive real powers in the rational exponent.
Lutz–Mayordomo (2008), Lemma 6.5 and Theorem 6.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

private theorem rationalNaturalPower_computable :
    Computable (fun z : ℚ × ℕ => z.1 ^ z.2) := by
  have ha := (Computable.fst :
    Computable (Prod.fst : ℚ × ℕ → ℚ)).comp
      (Computable.fst :
        Computable (Prod.fst : (ℚ × ℕ) × (ℕ × ℚ) → ℚ × ℕ))
  have hs := (Computable.snd :
    Computable (Prod.snd : ℕ × ℚ → ℚ)).comp
      (Computable.snd :
        Computable (Prod.snd : (ℚ × ℕ) × (ℕ × ℚ) → ℕ × ℚ))
  have hstep := computable₂_ratMul.comp hs ha
  have h := Computable.nat_rec
    (Computable.snd : Computable (Prod.snd : ℚ × ℕ → ℕ))
    (Computable.const (1 : ℚ)) hstep.to₂
  exact h.of_eq fun z => by
    induction z.2 with
    | zero => simp
    | succ n ih =>
        simpa only [pow_succ] using
          congrArg (fun a : ℚ => a * z.1) ih

private def naturalRootStep (b : ℕ) (c : ℚ) (s : ℚ × ℚ) : ℚ × ℚ :=
  if ((s.1 + s.2) * (2 : ℚ)⁻¹) ^ b ≤ c then
    ((s.1 + s.2) * (2 : ℚ)⁻¹, s.2)
  else
    (s.1, (s.1 + s.2) * (2 : ℚ)⁻¹)

private theorem naturalRootStep_computable :
    Computable (fun z : ℕ × (ℚ × (ℚ × ℚ)) =>
      naturalRootStep z.1 z.2.1 z.2.2) := by
  have hb := (Computable.fst :
    Computable (Prod.fst : ℕ × (ℚ × (ℚ × ℚ)) → ℕ))
  have ht := (Computable.snd :
    Computable (Prod.snd : ℕ × (ℚ × (ℚ × ℚ)) → ℚ × (ℚ × ℚ)))
  have hc := (Computable.fst :
    Computable (Prod.fst : ℚ × (ℚ × ℚ) → ℚ)).comp ht
  have hs := (Computable.snd :
    Computable (Prod.snd : ℚ × (ℚ × ℚ) → ℚ × ℚ)).comp ht
  have hl := (Computable.fst :
    Computable (Prod.fst : ℚ × ℚ → ℚ)).comp hs
  have hu := (Computable.snd :
    Computable (Prod.snd : ℚ × ℚ → ℚ)).comp hs
  have hm := computable₂_ratMul.comp
    (computable₂_ratAdd.comp hl hu) (Computable.const ((2 : ℚ)⁻¹))
  have hp := rationalNaturalPower_computable.comp (hm.pair hb)
  have hle : Computable₂ (fun a d : ℚ => decide (a ≤ d)) :=
    ComputableReals.primrec_ratLe.decide.to_comp
  have hd := hle.comp hp hc
  have h := Computable.cond hd (hm.pair hu) (hl.pair hm)
  exact h.of_eq fun z => by
    simp only [naturalRootStep, cond_eq_ite, decide_eq_true_eq]

private def naturalRootBracket (b : ℕ) (U c : ℚ) (n : ℕ) : ℚ × ℚ :=
  Nat.rec (0, U) (fun _ s => naturalRootStep b c s) n

private theorem naturalRootBracket_computable {α : Type*} [Primcodable α]
    (O : Set ℕ) {b n : α → ℕ} {U c : α → ℚ}
    (hb : ComputableIn {charOracle O} b)
    (hU : ComputableIn {charOracle O} U)
    (hc : ComputableIn {charOracle O} c)
    (hn : ComputableIn {charOracle O} n) :
    ComputableIn {charOracle O}
      (fun a => naturalRootBracket (b a) (U a) (c a) (n a)) := by
  have ha := (Computable.fst :
    Computable (Prod.fst : α × (ℕ × (ℚ × ℚ)) → α))
  have hs := (Computable.snd :
    Computable (Prod.snd : ℕ × (ℚ × ℚ) → ℚ × ℚ)).comp
      (Computable.snd :
        Computable (Prod.snd : α × (ℕ × (ℚ × ℚ)) → ℕ × (ℚ × ℚ)))
  have hstep := naturalRootStep_computable.computableIn.comp
    ((hb.comp ha.computableIn).pair
      ((hc.comp ha.computableIn).pair hs.computableIn))
  have hzero := (Computable.const (α := α) (0 : ℚ)).computableIn
    (O := {charOracle O})
  have h := ComputableIn.nat_rec hn (hzero.pair hU) hstep.to₂
  exact h.of_eq fun a => rfl

private theorem naturalRootStep_enclosure
    (b : ℕ) (hb : 0 < b) {y e : ℝ}
    (hy : 0 ≤ y) (he : 0 < e) (c : ℚ)
    (hc : |(c : ℝ) - y ^ b| < e ^ b)
    (l u : ℚ) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hlo : (l : ℝ) ≤ y + e) (hhi : y ≤ (u : ℝ) + e) :
    0 ≤ (naturalRootStep b c (l, u)).1 ∧
      (naturalRootStep b c (l, u)).1 ≤
        (naturalRootStep b c (l, u)).2 ∧
      ((naturalRootStep b c (l, u)).1 : ℝ) ≤ y + e ∧
      y ≤ ((naturalRootStep b c (l, u)).2 : ℝ) + e ∧
      (naturalRootStep b c (l, u)).2 -
          (naturalRootStep b c (l, u)).1 = (u - l) * (2 : ℚ)⁻¹ := by
  have hml : l ≤ (l + u) * (2 : ℚ)⁻¹ := by linarith only [hlu]
  have hmu : (l + u) * (2 : ℚ)⁻¹ ≤ u := by linarith only [hlu]
  have hm0 : (0 : ℝ) ≤ (((l + u) * (2 : ℚ)⁻¹ : ℚ) : ℝ) := by
    exact_mod_cast hl.trans hml
  by_cases hcmp : ((l + u) * (2 : ℚ)⁻¹) ^ b ≤ c
  · simp only [naturalRootStep, hcmp, ↓reduceIte]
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
  · simp only [naturalRootStep, hcmp, ↓reduceIte]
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

private theorem naturalRootBracket_enclosure
    (b : ℕ) (hb : 0 < b) {y e : ℝ}
    (hy : 0 ≤ y) (he : 0 < e) (c : ℚ)
    (hc : |(c : ℝ) - y ^ b| < e ^ b)
    (U : ℚ) (hU : 0 ≤ U) (hyU : y ≤ (U : ℝ)) (n : ℕ) :
    0 ≤ (naturalRootBracket b U c n).1 ∧
      (naturalRootBracket b U c n).1 ≤ (naturalRootBracket b U c n).2 ∧
      ((naturalRootBracket b U c n).1 : ℝ) ≤ y + e ∧
      y ≤ ((naturalRootBracket b U c n).2 : ℝ) + e ∧
      (naturalRootBracket b U c n).2 - (naturalRootBracket b U c n).1 =
        U * (2 : ℚ)⁻¹ ^ n := by
  induction n with
  | zero =>
      dsimp only [naturalRootBracket]
      refine ⟨le_rfl, hU, ?_, ?_, by simp⟩
      · simpa using add_nonneg hy he.le
      · exact hyU.trans (le_add_of_nonneg_right he.le)
  | succ n ih =>
      rcases ih with ⟨hl, hlu, hlo, hhi, hw⟩
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
        naturalRootStep_enclosure b hb hy he c hc
          (naturalRootBracket b U c n).1 (naturalRootBracket b U c n).2
          hl hlu hlo hhi
      refine ⟨h₁, h₂, h₃, h₄, ?_⟩
      rw [hw] at h₅
      simpa only [naturalRootBracket, pow_succ, mul_assoc] using h₅

private theorem naturalSuccessor_le_two_pow (n : ℕ) :
    (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      simp only [Nat.cast_succ, pow_succ]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith only [ih, hn]

private theorem positiveRoot_le {x U : ℝ} (hx : 0 ≤ x)
    (hU : 1 ≤ U) (hxU : x ≤ U) (b : ℕ) (hb : 0 < b) :
    x ^ ((1 : ℝ) / b) ≤ U := by
  have hb₁ : 1 ≤ b := by omega
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb₁
  have he : (1 : ℝ) / b ≤ 1 := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hbR)).mpr
    simpa only [one_mul] using hbR
  exact (Real.rpow_le_rpow hx hxU (by positivity)).trans
    (Real.rpow_le_self_of_one_le hU he)

private theorem naturalRootFamily (O : Set ℕ) {x : ℝ}
    (hx : IsComputableRealIn O x) (hpos : 0 < x) :
    ∃ M : ℕ,
      IsComputableRealFamilyIn O
        (fun b : ℕ => x ^ ((1 : ℝ) / (b + 1 : ℕ))) ∧
      ∀ b : ℕ, |x ^ ((1 : ℝ) / (b + 1 : ℕ))| ≤ (2 : ℝ) ^ M := by
  obtain ⟨q, hq, herror⟩ := hx
  obtain ⟨M, hM⟩ := exists_nat_gt x
  have hpow := naturalSuccessor_le_two_pow M
  have hnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hOne : (1 : ℝ) ≤ (2 : ℝ) ^ M := by linarith only [hpow, hnonneg]
  have hxB : x ≤ (2 : ℝ) ^ M := by linarith only [hM, hpow]
  have hbound : ∀ b : ℕ,
      |x ^ ((1 : ℝ) / (b + 1 : ℕ))| ≤ (2 : ℝ) ^ M := by
    intro b
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact positiveRoot_le hpos.le hOne hxB (b + 1) (by omega)
  have hf := (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  have hs := (Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ))
  have hb := (Primrec.nat_add.comp hf (Primrec.const 1)).to_comp
  have hp := (Primrec.nat_mul.comp
    (Primrec.nat_add.comp hs (Primrec.const 2))
    (Primrec.nat_add.comp hf (Primrec.const 1))).to_comp
  have hi := (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const M) hs) (Primrec.const 2)).to_comp
  have hc := hq.comp ((Computable.const ()).pair hp).computableIn
  have hbracket := naturalRootBracket_computable O hb.computableIn
    (Computable.const ((2 : ℚ) ^ M)).computableIn hc hi.computableIn
  have hout := (Computable.fst :
    Computable (Prod.fst : ℚ × ℚ → ℚ)).computableIn.comp hbracket
  refine ⟨M, ⟨fun z => (naturalRootBracket (z.1 + 1) ((2 : ℚ) ^ M)
    (q ((), (z.2 + 2) * (z.1 + 1))) (M + z.2 + 2)).1, ?_, ?_⟩, hbound⟩
  · exact hout.of_eq fun z => rfl
  · intro b p
    have hy : 0 ≤ x ^ ((1 : ℝ) / (b + 1 : ℕ)) :=
      (Real.rpow_pos_of_pos hpos _).le
    have hyb : (x ^ ((1 : ℝ) / (b + 1 : ℕ))) ^ (b + 1) = x := by
      simpa only [one_div] using
        Real.rpow_inv_natCast_pow hpos.le (Nat.succ_ne_zero b)
    have hyU :
        x ^ ((1 : ℝ) / (b + 1 : ℕ)) ≤ (((2 : ℚ) ^ M : ℚ) : ℝ) := by
      simpa using (le_abs_self _).trans (hbound b)
    have he : 0 < (2 : ℝ)⁻¹ ^ (p + 2) := by positivity
    have hc :
        |(q ((), (p + 2) * (b + 1)) : ℝ) -
          (x ^ ((1 : ℝ) / (b + 1 : ℕ))) ^ (b + 1)| <
          ((2 : ℝ)⁻¹ ^ (p + 2)) ^ (b + 1) := by
      rw [hyb, ← pow_mul]
      exact herror () ((p + 2) * (b + 1))
    obtain ⟨_, _, hlo, hhi, hw⟩ :=
      naturalRootBracket_enclosure (b + 1) (by omega) hy he
        (q ((), (p + 2) * (b + 1))) hc
        ((2 : ℚ) ^ M) (by positivity) hyU (M + p + 2)
    have hwidth :
        ((naturalRootBracket (b + 1) ((2 : ℚ) ^ M)
          (q ((), (p + 2) * (b + 1))) (M + p + 2)).2 : ℝ) -
        ((naturalRootBracket (b + 1) ((2 : ℚ) ^ M)
          (q ((), (p + 2) * (b + 1))) (M + p + 2)).1 : ℝ) =
          (2 : ℝ)⁻¹ ^ (p + 2) := by
      have hwcast := congrArg (fun z : ℚ => (z : ℝ)) hw
      push_cast at hwcast
      rw [hwcast, show M + p + 2 = M + (p + 2) by omega, pow_add]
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

private theorem boundedPower_error {a b C : ℝ}
    (hC : 1 ≤ C) (ha : |a| ≤ C) (hb : |b| ≤ C) (n : ℕ) :
    |a ^ n - b ^ n| ≤ (2 * C) ^ n * |a - b| := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  induction n with
  | zero => simp
  | succ n ih =>
      have hpn : |a ^ n| ≤ (2 * C) ^ n * C := by
        rw [abs_pow]
        calc
          |a| ^ n ≤ C ^ n := pow_le_pow_left₀ (abs_nonneg a) ha n
          _ ≤ (2 * C) ^ n :=
            pow_le_pow_left₀ hC0 (by linarith only [hC0]) n
          _ ≤ (2 * C) ^ n * C := by
            have h := mul_le_mul_of_nonneg_left hC
              (pow_nonneg (by positivity : 0 ≤ 2 * C) n)
            simpa only [mul_one] using h
      calc
        |a ^ (n + 1) - b ^ (n + 1)| =
            |a ^ n * (a - b) + (a ^ n - b ^ n) * b| := by
              congr 1; ring
        _ ≤ |a ^ n| * |a - b| + |a ^ n - b ^ n| * |b| := by
          simpa only [abs_mul] using
            abs_add_le (a ^ n * (a - b)) ((a ^ n - b ^ n) * b)
        _ ≤ ((2 * C) ^ n * C) * |a - b| +
            ((2 * C) ^ n * |a - b|) * C :=
          add_le_add (mul_le_mul_of_nonneg_right hpn (abs_nonneg _))
            (mul_le_mul ih hb (abs_nonneg _) (by positivity))
        _ = (2 * C) ^ (n + 1) * |a - b| := by rw [pow_succ]; ring

private theorem boundedFamily_powers {α : Type*} [Primcodable α]
    (O : Set ℕ) {v : α → ℝ} (hv : IsComputableRealFamilyIn O v)
    (M : ℕ) (hbound : ∀ i, |v i| ≤ (2 : ℝ) ^ M) :
    IsComputableRealFamilyIn O (fun z : α × ℕ => v z.1 ^ z.2) := by
  obtain ⟨u, hu, herror⟩ := hv
  have hi := (Primrec.fst : Primrec (Prod.fst : α × ℕ → α)).comp
    (Primrec.fst : Primrec (Prod.fst : (α × ℕ) × ℕ → α × ℕ))
  have hn := (Primrec.snd : Primrec (Prod.snd : α × ℕ → ℕ)).comp
    (Primrec.fst : Primrec (Prod.fst : (α × ℕ) × ℕ → α × ℕ))
  have hp := (Primrec.nat_add.comp
    (Primrec.snd : Primrec (Prod.snd : (α × ℕ) × ℕ → ℕ))
    (Primrec.nat_mul.comp (Primrec.const (M + 2)) hn)).to_comp
  have hvalue := hu.comp (hi.to_comp.pair hp).computableIn
  have hout := rationalNaturalPower_computable.computableIn.comp
    (hvalue.pair hn.to_comp.computableIn)
  refine ⟨fun z => u (z.1.1, z.2 + (M + 2) * z.1.2) ^ z.1.2, ?_, ?_⟩
  · exact hout.of_eq fun z => rfl
  · intro z p
    rw [Rat.cast_pow]
    have hsmall := herror z.1 (p + (M + 2) * z.2)
    have hunit : (2 : ℝ)⁻¹ ^ (p + (M + 2) * z.2) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hpow := naturalSuccessor_le_two_pow M
    have hnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hOne : (1 : ℝ) ≤ (2 : ℝ) ^ M := by linarith only [hpow, hnonneg]
    have ha0 : |(u (z.1, p + (M + 2) * z.2) : ℝ)| ≤ |v z.1| + 1 := by
      have ht := abs_add_le
        ((u (z.1, p + (M + 2) * z.2) : ℝ) - v z.1) (v z.1)
      rw [sub_add_cancel] at ht
      linarith only [ht, hsmall, hunit]
    have ha : |(u (z.1, p + (M + 2) * z.2) : ℝ)| ≤ (2 : ℝ) ^ (M + 1) := by
      rw [pow_succ]
      linarith only [ha0, hbound z.1, hOne]
    have hb : |v z.1| ≤ (2 : ℝ) ^ (M + 1) := by
      rw [pow_succ]
      linarith only [hbound z.1, hOne]
    have hC : (1 : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
      rw [pow_succ]
      linarith only [hOne]
    have hcoef :
        (2 * (2 : ℝ) ^ (M + 1)) ^ z.2 = (2 : ℝ) ^ ((M + 2) * z.2) := by
      have hbase : 2 * (2 : ℝ) ^ (M + 1) = (2 : ℝ) ^ (M + 2) := by
        rw [show M + 2 = (M + 1) + 1 by omega, pow_succ]
        ring
      rw [hbase, ← pow_mul]
    calc
      |(u (z.1, p + (M + 2) * z.2) : ℝ) ^ z.2 - v z.1 ^ z.2| ≤
          (2 * (2 : ℝ) ^ (M + 1)) ^ z.2 *
            |(u (z.1, p + (M + 2) * z.2) : ℝ) - v z.1| :=
        boundedPower_error hC ha hb z.2
      _ < (2 * (2 : ℝ) ^ (M + 1)) ^ z.2 *
          (2 : ℝ)⁻¹ ^ (p + (M + 2) * z.2) :=
        mul_lt_mul_of_pos_left hsmall (by positivity)
      _ = (2 : ℝ)⁻¹ ^ p := by
        rw [hcoef, show p + (M + 2) * z.2 = (M + 2) * z.2 + p by omega, pow_add]
        calc
          (2 : ℝ) ^ ((M + 2) * z.2) *
              ((2 : ℝ)⁻¹ ^ ((M + 2) * z.2) * (2 : ℝ)⁻¹ ^ p) =
              ((2 : ℝ) ^ ((M + 2) * z.2) *
                (2 : ℝ)⁻¹ ^ ((M + 2) * z.2)) * (2 : ℝ)⁻¹ ^ p := by ring
          _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ ((M + 2) * z.2) *
              (2 : ℝ)⁻¹ ^ p := by rw [mul_pow]
          _ = (2 : ℝ)⁻¹ ^ p := by norm_num

private theorem signedRootPower {x : ℝ} (hx : 0 ≤ x) (a : ℤ) (b : ℕ) :
    (if a < 0 then (x⁻¹ ^ ((1 : ℝ) / b)) ^ a.natAbs
      else (x ^ ((1 : ℝ) / b)) ^ a.natAbs) =
      x ^ ((a : ℝ) / b) := by
  cases a with
  | ofNat n =>
      have hn : ¬ (n : ℤ) < 0 := by omega
      simp only [Int.ofNat_eq_natCast, hn, ↓reduceIte,
        Int.natAbs_natCast, Int.cast_natCast]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1
      ring
  | negSucc n =>
      have hn : Int.negSucc n < 0 := by omega
      simp only [hn, ↓reduceIte, Int.natAbs_negSucc, Int.cast_negSucc]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hx),
        ← Real.rpow_neg_eq_inv_rpow]
      congr 1
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      ring

/-- Rational powers of a positive oracle-computable real form an oracle-computable
family, uniformly in the rational exponent and dyadic precision.
Lutz–Mayordomo (2008), Lemma 6.5 and Theorem 6.6. -/
theorem computableRealFamilyIn_rpow_rat (O : Set ℕ) {x : ℝ}
    (hx : IsComputableRealIn O x) (hpos : 0 < x) :
    IsComputableRealFamilyIn O (fun q : ℚ => x ^ (q : ℝ)) := by
  obtain ⟨M, hr, hbound⟩ := naturalRootFamily O hx hpos
  obtain ⟨u, hu, hue⟩ := boundedFamily_powers O hr M hbound
  have hinv : IsComputableRealIn O x⁻¹ := by
    simpa only [Rat.cast_neg, Rat.cast_one, Real.rpow_neg_one] using
      computableRealIn_rpow_rat O hx hpos (-1)
  obtain ⟨N, hs, hboundInv⟩ := naturalRootFamily O hinv (inv_pos.mpr hpos)
  obtain ⟨v, hv, hve⟩ := boundedFamily_powers O hs N hboundInv
  have hq := (Primrec.fst : Primrec (fun z : ℚ × ℕ => z.1))
  have hnum := ComputableReals.primrec_ratNum.comp hq
  have habs := ComputableReals.primrec_intNatAbs.comp hnum
  have hden := Primrec.nat_sub.comp
    (ComputableReals.primrec_ratDen.comp hq) (Primrec.const 1)
  have hidx := ((hden.pair habs).pair
    (Primrec.snd : Primrec (fun z : ℚ × ℕ => z.2))).to_comp
  have hnegative := (ComputableReals.primrec_intLt.comp hnum
    (Primrec.const (0 : ℤ))).decide.to_comp
  have hu' := hu.comp hidx.computableIn
  have hv' := hv.comp hidx.computableIn
  have h := PartrecIn.cond hnegative.computableIn hv'.partrecIn hu'.partrecIn
  refine ⟨fun z : ℚ × ℕ =>
    if z.1.num < 0 then
      v ((z.1.den - 1, z.1.num.natAbs), z.2)
    else
      u ((z.1.den - 1, z.1.num.natAbs), z.2), ?_, ?_⟩
  · exact h.of_eq fun z => by
      by_cases ht : z.1.num < 0 <;> simp [ht]
  · intro q p
    have hd : q.den - 1 + 1 = q.den := by
      have hdenpos := q.pos
      omega
    have hf := signedRootPower hpos.le q.num q.den
    have hcast : x ^ ((q.num : ℝ) / q.den) = x ^ (q : ℝ) := by
      rw [Rat.cast_def]
    have heq := hf.trans hcast
    by_cases ht : q.num < 0
    · rw [ite_eq_left ht] at heq
      simpa only [ht, ↓reduceIte, hd, heq] using
        hve (q.den - 1, q.num.natAbs) p
    · rw [ite_eq_right ht] at heq
      simpa only [ht, ↓reduceIte, hd, heq] using
        hue (q.den - 1, q.num.natAbs) p

end Kolmogorov.PointToSet
