/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.RelativeKaryCapitalSemicomputable
import KolmogorovMathlib.AlgorithmicRandomness.LSCAux
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative lower semicomputability of k-ary complexity capital

An injective A-computable enumeration of word/program pairs yields
finite dyadic masses converging to the oracle-prefix mass. A rational
k-ary length scale admits effective dyadic lower approximations.
Together they enumerate the strict rational lower cut of the capital.

Mayordomo (2002), complexity characterization of constructive
dimension; Lutz and Mayordomo (2008), Section 3.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped Topology ENNReal BigOperators

noncomputable section

private def kAryCapitalScaleNumerator
    (k a d n t : ℕ) : ℕ :=
  Nat.nthRoot d (k ^ (a * n) * 2 ^ (d * t))

private theorem kAryCapital_nthRoot_computable
    (d : ℕ) (hd : d ≠ 0) :
    Computable (fun x : ℕ => Nat.nthRoot d x) := by
  have hpow : Primrec (fun p : ℕ × ℕ => p.2 ^ d) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
      Primrec.snd (Primrec.const d)
  have htest : PrimrecRel (fun x k : ℕ => k ^ d ≤ x) :=
    PrimrecRel.comp Primrec.nat_le hpow Primrec.fst
  have hsearch : Computable
      (fun x : ℕ =>
        Nat.findGreatest (fun j => j ^ d ≤ x) x) :=
    (Primrec.nat_findGreatest Primrec.id htest).to_comp
  apply hsearch.of_eq
  intro x
  have hp : (Nat.nthRoot d x) ^ d ≤ x :=
    Nat.pow_nthRoot_le (Or.inl hd)
  have hx : Nat.nthRoot d x ≤ x :=
    (Nat.le_self_pow hd _).trans hp
  apply le_antisymm
  · have hzero : (0 : ℕ) ^ d ≤ x := by simp [hd]
    have hh :
        (Nat.findGreatest (fun j => j ^ d ≤ x) x) ^ d ≤ x :=
      Nat.findGreatest_spec (P := fun j : ℕ => j ^ d ≤ x)
        (Nat.zero_le x) hzero
    exact (Nat.le_nthRoot_iff hd).mpr hh
  · exact Nat.le_findGreatest hx hp

/-- The dyadic numerator of a rational power of a natural
base is computable uniformly in length and precision.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
theorem kAryCapitalScaleNumerator_computable
    (k a d : ℕ) (hd : d ≠ 0) :
    Computable (fun z : ℕ × ℕ =>
      kAryCapitalScaleNumerator k a d z.1 z.2) := by
  have hmul : Primrec (fun z : ℕ × ℕ => a * z.1) :=
    Primrec.nat_mul.comp (Primrec.const a) Primrec.fst
  have hmul' : Primrec (fun z : ℕ × ℕ => d * z.2) :=
    Primrec.nat_mul.comp (Primrec.const d) Primrec.snd
  have hpowk : Primrec (fun z : ℕ × ℕ => k ^ (a * z.1)) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
      (Primrec.const k) hmul
  have hpow2 : Primrec (fun z : ℕ × ℕ => 2 ^ (d * z.2)) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
      (Primrec.const 2) hmul'
  have hinput : Primrec
      (fun z : ℕ × ℕ => k ^ (a * z.1) * 2 ^ (d * z.2)) :=
    Primrec.nat_mul.comp hpowk hpow2
  exact (kAryCapital_nthRoot_computable d hd).comp hinput.to_comp

private theorem kAryCapitalScaleNumerator_step
    (k a d n t : ℕ) (hd : d ≠ 0) :
    2 * kAryCapitalScaleNumerator k a d n t ≤
      kAryCapitalScaleNumerator k a d n (t + 1) := by
  change
    2 * Nat.nthRoot d (k ^ (a * n) * 2 ^ (d * t)) ≤
      Nat.nthRoot d (k ^ (a * n) * 2 ^ (d * (t + 1)))
  apply (Nat.le_nthRoot_iff hd).mpr
  calc
    (2 * Nat.nthRoot d (k ^ (a * n) * 2 ^ (d * t))) ^ d =
        2 ^ d * (Nat.nthRoot d (k ^ (a * n) * 2 ^ (d * t))) ^ d := by
      rw [mul_pow]
    _ ≤ 2 ^ d * (k ^ (a * n) * 2 ^ (d * t)) :=
      Nat.mul_le_mul_left _
        (Nat.pow_nthRoot_le (Or.inl hd))
    _ = k ^ (a * n) * 2 ^ (d * (t + 1)) := by
      rw [show d * (t + 1) = d * t + d by ring, pow_add]
      ring

/-- Dyadic nth-root approximations have supremum equal to
the nonnegative rational power of the alphabet size.
Mayordomo (2002), effective rational powers. -/
theorem kAryCapitalScaleNumerator_iSup
    (k a d n : ℕ) (hd : d ≠ 0) :
    (⨆ t : ℕ, dyadicValue
        (kAryCapitalScaleNumerator k a d n t) t) =
      (k : ℝ≥0∞) ^ (((a * n : ℕ) : ℝ) / (d : ℝ)) := by
  let x : ℝ≥0∞ :=
    (k : ℝ≥0∞) ^ (((a * n : ℕ) : ℝ) / (d : ℝ))
  have hdReal : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hxpow : x ^ d = (k : ℝ≥0∞) ^ (a * n) := by
    dsimp [x]
    rw [← ENNReal.rpow_mul_natCast]
    rw [div_mul_cancel₀ _ hdReal, ENNReal.rpow_natCast]
  have hscaled (t : ℕ) :
      (x * (2 : ℝ≥0∞) ^ t) ^ d =
        ((k ^ (a * n) * 2 ^ (d * t) : ℕ) : ℝ≥0∞) := by
    calc
      (x * (2 : ℝ≥0∞) ^ t) ^ d =
          x ^ d * ((2 : ℝ≥0∞) ^ t) ^ d := by rw [mul_pow]
      _ = (k : ℝ≥0∞) ^ (a * n) *
            (2 : ℝ≥0∞) ^ (t * d) := by
        simp only [hxpow, pow_mul]
      _ = (k : ℝ≥0∞) ^ (a * n) *
            (2 : ℝ≥0∞) ^ (d * t) := by rw [mul_comm t d]
      _ = ((k ^ (a * n) * 2 ^ (d * t) : ℕ) : ℝ≥0∞) := by
        norm_cast
  have hbelow (t : ℕ) :
      dyadicValue (kAryCapitalScaleNumerator k a d n t) t ≤ x := by
    have hp :
        (kAryCapitalScaleNumerator k a d n t) ^ d ≤
          k ^ (a * n) * 2 ^ (d * t) :=
      Nat.pow_nthRoot_le (Or.inl hd)
    have hb :
        (kAryCapitalScaleNumerator k a d n t : ℝ≥0∞) ≤
          x * (2 : ℝ≥0∞) ^ t := by
      apply (ENNReal.pow_le_pow_left_iff hd).mp
      rw [hscaled]
      exact_mod_cast hp
    simpa only [dyadicValue] using ENNReal.div_le_of_le_mul hb
  have habove (t : ℕ) :
      x ≤ dyadicValue (kAryCapitalScaleNumerator k a d n t) t +
          dyadicValue 1 t := by
    have hp :
        k ^ (a * n) * 2 ^ (d * t) <
          (kAryCapitalScaleNumerator k a d n t + 1) ^ d :=
      Nat.lt_pow_nthRoot_add_one hd _
    have hb :
        x * (2 : ℝ≥0∞) ^ t <
          ((kAryCapitalScaleNumerator k a d n t + 1 : ℕ) : ℝ≥0∞) := by
      apply (ENNReal.pow_lt_pow_left_iff hd).mp
      rw [hscaled]
      exact_mod_cast hp
    have hdiv :
        x < dyadicValue (kAryCapitalScaleNumerator k a d n t + 1) t := by
      change x <
        ((kAryCapitalScaleNumerator k a d n t + 1 : ℕ) : ℝ≥0∞) /
          (2 : ℝ≥0∞) ^ t
      exact (ENNReal.lt_div_iff_mul_lt (by simp) (by simp)).mpr hb
    rw [dyadicValue_add] at hdiv
    exact hdiv.le
  apply le_antisymm
  · exact iSup_le hbelow
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hε' : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) :=
      ENNReal.coe_pos.mpr hε
    obtain ⟨t, ht⟩ := ENNReal.exists_inv_two_pow_lt hε'.ne'
    calc
      x ≤ dyadicValue (kAryCapitalScaleNumerator k a d n t) t +
          dyadicValue 1 t := habove t
      _ ≤ (⨆ j : ℕ, dyadicValue (kAryCapitalScaleNumerator k a d n j) j) +
            dyadicValue 1 t := by
        gcongr
        exact le_iSup
          (fun j : ℕ => dyadicValue (kAryCapitalScaleNumerator k a d n j) j) t
      _ ≤ (⨆ j : ℕ, dyadicValue (kAryCapitalScaleNumerator k a d n j) j) +
            (ε : ℝ≥0∞) := by
        gcongr
        simpa only [dyadicValue_one_eq_inv_two_pow'] using ht.le

private theorem kAryCapitalRat_cast
    (s : ℚ) (hs : 0 ≤ s) :
    (s : ℝ) = ((s.num.toNat : ℕ) : ℝ) / (s.den : ℝ) := by
  have hn : (0 : ℤ) ≤ s.num := Rat.num_nonneg.mpr hs
  have heq : ((s.num.toNat : ℕ) : ℤ) = s.num :=
    Int.toNat_of_nonneg hn
  calc
    (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
    _ = ((s.num.toNat : ℕ) : ℝ) / (s.den : ℝ) := by
      rw [← heq]
      push_cast
      rfl

private theorem kAryCapitalFactor_iSup
    (k : ℕ) (s : ℚ) (hs : 0 ≤ s) (n : ℕ) :
    (⨆ t : ℕ, dyadicValue
        (kAryCapitalScaleNumerator k s.num.toNat s.den n t) t) =
      (kAryGaleFactor k s) ^ n := by
  rw [kAryCapitalScaleNumerator_iSup k s.num.toNat s.den n s.den_nz]
  have hsReal : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hpow :
      kAryGaleFactor k s = (k : ℝ≥0∞) ^ (s : ℝ) := by
    unfold kAryGaleFactor
    rw [← ENNReal.ofReal_rpow_of_nonneg
      (by positivity : (0 : ℝ) ≤ (k : ℝ)) hsReal]
    simp
  rw [hpow, ← ENNReal.rpow_mul_natCast]
  congr 1
  rw [kAryCapitalRat_cast s hs]
  push_cast
  ring

private def kAryCapitalStageTerm
    {k : ℕ} (e : ℕ → Option (List (Fin k) × BitString))
    (w : List (Fin k)) (t : ℕ) : ℝ≥0∞ :=
  (e t).elim 0 fun z =>
    if z.1 = w then progWeight z.2 else 0

private def kAryCapitalStageTermRat
    {k : ℕ} (e : ℕ → Option (List (Fin k) × BitString))
    (w : List (Fin k)) (t : ℕ) : ℚ :=
  (e t).elim 0 fun z =>
    if z.1 = w then ((2 : ℚ)⁻¹) ^ programLength z.2 else 0

private def kAryCapitalStageSumRat
    {k : ℕ} (e : ℕ → Option (List (Fin k) × BitString))
    (w : List (Fin k)) (N : ℕ) : ℚ :=
  ∑ t ∈ Finset.range N, kAryCapitalStageTermRat e w t

private theorem kAryCapitalStageTermRat_nonneg
    {k : ℕ} (e : ℕ → Option (List (Fin k) × BitString))
    (w : List (Fin k)) (t : ℕ) :
    0 ≤ kAryCapitalStageTermRat e w t := by
  classical
  unfold kAryCapitalStageTermRat
  cases h : e t with
  | none => simp
  | some z =>
      by_cases hz : z.1 = w
      · simp only [hz, ite_true, Option.elim_some]
        positivity
      · simp [hz]

private theorem kAryCapitalStageSumRat_nonneg
    {k : ℕ} (e : ℕ → Option (List (Fin k) × BitString))
    (w : List (Fin k)) (N : ℕ) :
    0 ≤ kAryCapitalStageSumRat e w N := by
  unfold kAryCapitalStageSumRat
  exact Finset.sum_nonneg (fun t _ => kAryCapitalStageTermRat_nonneg e w t)

private theorem kAryCapitalStageTerm_ofReal
    {k : ℕ} (e : ℕ → Option (List (Fin k) × BitString))
    (w : List (Fin k)) (t : ℕ) :
    ENNReal.ofReal ((kAryCapitalStageTermRat e w t : ℚ) : ℝ) =
      kAryCapitalStageTerm e w t := by
  classical
  unfold kAryCapitalStageTermRat kAryCapitalStageTerm
  cases h : e t with
  | none => simp
  | some z =>
      by_cases hz : z.1 = w
      · simp only [hz, ite_true, Option.elim_some, Rat.cast_pow,
            Rat.cast_inv, Rat.cast_ofNat, progWeight]
        rw [ENNReal.ofReal_pow
          (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
        rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      · simp [hz]

private theorem kAryCapitalStageSum_ofReal
    {k : ℕ} (e : ℕ → Option (List (Fin k) × BitString))
    (w : List (Fin k)) (N : ℕ) :
    ENNReal.ofReal ((kAryCapitalStageSumRat e w N : ℚ) : ℝ) =
      ∑ t ∈ Finset.range N, kAryCapitalStageTerm e w t := by
  unfold kAryCapitalStageSumRat
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro t _
    exact kAryCapitalStageTerm_ofReal e w t
  · intro t _
    exact_mod_cast kAryCapitalStageTermRat_nonneg e w t

open Classical in
private theorem kAryCapitalStageTerm_tsum
    (k : ℕ) (A : Set ℕ)
    (e : ℕ → Option (List (Fin k) × BitString))
    (henum : ∀ z : List (Fin k) × BitString,
      kAryOracleProgramExtends k A z.1 z.2 ↔
        ∃ t, e t = some z)
    (hinj : ∀ t u z, e t = some z → e u = some z → t = u)
    (w : List (Fin k)) :
    (∑' t, kAryCapitalStageTerm e w t) =
      ∑' p : BitString,
        if kAryOracleProgramExtends k A w p then progWeight p else 0 := by
  classical
  let S : Set ℕ := {t | ∃ p, e t = some (w, p)}
  let T : Set BitString := {p | kAryOracleProgramExtends k A w p}
  let value (t : S) : BitString := Classical.choose t.property
  have hv (t : S) : e t.val = some (w, value t) :=
    Classical.choose_spec t.property
  have hval (t : S) : value t ∈ T :=
    (henum (w, value t)).mpr ⟨t.val, hv t⟩
  let index (p : T) : ℕ :=
    Classical.choose ((henum (w, p.val)).mp p.property)
  have hi (p : T) : e (index p) = some (w, p.val) :=
    Classical.choose_spec ((henum (w, p.val)).mp p.property)
  have hpS (p : T) : index p ∈ S := ⟨p.val, hi p⟩
  let f : S → T := fun t => ⟨value t, hval t⟩
  let g : T → S := fun p => ⟨index p, hpS p⟩
  have hleft (t : S) : g (f t) = t := by
    apply Subtype.ext
    exact hinj (index (f t)) t.val (w, value t) (hi (f t)) (hv t)
  have hright (p : T) : f (g p) = p := by
    apply Subtype.ext
    have hh : e (g p).val = some (w, p.val) := hi p
    have hh' : e (g p).val = some (w, value (g p)) := hv (g p)
    have heq : (w, value (g p)) = (w, p.val) :=
      Option.some.inj (hh'.symm.trans hh)
    exact congrArg Prod.snd heq
  let equiv : S ≃ T :=
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright }
  have hsupport (t : ℕ) :
      kAryCapitalStageTerm e w t =
        S.indicator (kAryCapitalStageTerm e w) t := by
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      unfold kAryCapitalStageTerm
      cases he : e t with
      | none => simp
      | some z =>
          have hz : z.1 ≠ w := by
            intro h
            exact ht ⟨z.2, by simpa only [← h] using he⟩
          simp [hz]
  calc
    (∑' t, kAryCapitalStageTerm e w t) =
        ∑' t, S.indicator (kAryCapitalStageTerm e w) t :=
      tsum_congr hsupport
    _ = ∑' t : S, kAryCapitalStageTerm e w t.val :=
      (tsum_subtype S (kAryCapitalStageTerm e w)).symm
    _ = ∑' t : S, progWeight (value t) := by
      apply tsum_congr
      intro t
      simp [kAryCapitalStageTerm, hv t]
    _ = ∑' p : T, progWeight p.val :=
      Equiv.tsum_eq equiv (fun p : T => progWeight p.val)
    _ = ∑' p : BitString, T.indicator progWeight p :=
      tsum_subtype T progWeight
    _ = ∑' p : BitString,
          if kAryOracleProgramExtends k A w p then progWeight p else 0 := by
      apply tsum_congr
      intro p
      by_cases hp : kAryOracleProgramExtends k A w p
      · simp [T, hp, Set.indicator_of_mem]
      · simp [T, hp, Set.indicator_of_notMem]

private theorem kAryCapitalStageSum_mono
    {k : ℕ} (e : ℕ → Option (List (Fin k) × BitString))
    (w : List (Fin k)) :
    Monotone (fun N : ℕ =>
      ∑ t ∈ Finset.range N, kAryCapitalStageTerm e w t) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right bot_le

/-- Finite stage sums of a repetition-free program enumeration
increase to the oracle a priori mass of a prescribed word.
Mayordomo (2002), oracle-prefix probability. -/
theorem kAryCapitalStageSum_iSup
    (k : ℕ) (A : Set ℕ)
    (e : ℕ → Option (List (Fin k) × BitString))
    (henum : ∀ z : List (Fin k) × BitString,
      kAryOracleProgramExtends k A z.1 z.2 ↔
        ∃ t, e t = some z)
    (hinj : ∀ t u z, e t = some z → e u = some z → t = u)
    (w : List (Fin k)) :
    (⨆ N : ℕ,
      ∑ t ∈ Finset.range N, kAryCapitalStageTerm e w t) =
        kAryOraclePrefixMass k A w := by
  rw [kAryOraclePrefixMass_eq_program_tsum]
  rw [← kAryCapitalStageTerm_tsum k A e henum hinj w]
  exact (ENNReal.tsum_eq_iSup_nat).symm

private theorem kAryCapitalRatPow_computable :
    Computable (fun p : ℚ × ℕ => p.1 ^ p.2) := by
  let step : ℚ × ℕ → ℕ × ℚ → ℚ := fun z q => q.2 * z.1
  have hstep : Computable (fun z : (ℚ × ℕ) × (ℕ × ℚ) =>
      step z.1 z.2) :=
    computable₂_ratMul.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)
  have hrec := Computable.nat_rec (h := step) Computable.snd
    (Computable.const 1) hstep.to₂
  exact hrec.of_eq fun z => by
    induction z.2 with
    | zero => simp
    | succ n ih => simp only [step, ih, pow_succ, mul_comm]


private theorem kAryCapitalStageTermRat_computable
    (k : ℕ) (A : Set ℕ)
    (e : ℕ → Option (List (Fin k) × BitString))
    (he : ComputableIn {charOracle A} e) :
    ComputableIn {charOracle A}
      (fun p : List (Fin k) × ℕ =>
        kAryCapitalStageTermRat e p.1 p.2) := by
  let U := List (Fin k) × ℕ
  let V := List (Fin k) × BitString
  let E := U × V
  let weight : BitString → ℚ :=
    fun x => ((2 : ℚ)⁻¹) ^ programLength x
  have hweight : Computable weight := by
    let args : BitString → ℚ × ℕ :=
      fun x => (((2 : ℚ)⁻¹), programLength x)
    have hargs : Computable args :=
      (Computable.const ((2 : ℚ)⁻¹)).pair
        Primrec.list_length.to_comp
    exact (kAryCapitalRatPow_computable.comp hargs).of_eq
      (fun _ => rfl)
  let compare : E → Bool :=
    fun z => decide (z.2.1 = z.1.1)
  have hcompare : Computable compare := by
    have htest : Primrec
        (fun z : E => decide (z.2.1 = z.1.1)) :=
      (PrimrecRel.comp Primrec.eq
        (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)).decide
    exact htest.to_comp
  let branch : E → ℚ :=
    fun z => if z.2.1 = z.1.1 then weight z.2.2 else 0
  have hbranch : Computable branch := by
    have hyes : Computable
        (fun z : E => weight z.2.2) :=
      hweight.comp (Computable.snd.comp Computable.snd)
    have hconditional :=
      Computable.cond hcompare hyes (Computable.const (0 : ℚ))
    exact hconditional.of_eq (fun z => by
      simp only [compare, branch, Bool.cond_decide])
  let pairArgs : ((U × Option V) × V) → E :=
    fun z => (z.1.1, z.2)
  have hpairArgs : Computable pairArgs :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hbranch₂ : Computable₂
      (fun (z : U × Option V) (u : V) =>
        branch (z.1, u)) := by
    have hcomp : Computable
        (fun z : (U × Option V) × V => branch (pairArgs z)) :=
      hbranch.comp hpairArgs
    exact (hcomp.of_eq (fun _ => rfl)).to₂
  let evaluate : U × Option V → ℚ :=
    fun z => (z.2).elim 0 (fun u => branch (z.1, u))
  have hevaluate : Computable evaluate := by
    have hcases := Computable.option_casesOn
      (Computable.snd : Computable
        (fun z : U × Option V => z.2))
      (Computable.const (0 : ℚ)) hbranch₂
    refine hcases.of_eq ?_
    intro ⟨u, v⟩
    cases v with
    | none => simp [evaluate]
    | some z => simp [evaluate]
  have hidentity : ComputableIn {charOracle A} (fun z : U => z) :=
    ComputableIn.id
  have hindex : ComputableIn {charOracle A} (fun z : U => z.2) :=
    ComputableIn.snd
  let embed : U → U × Option V :=
    fun z => (z, e z.2)
  have hembed := hidentity.pair (he.comp hindex)
  have hcomposed := hevaluate.computableIn.comp hembed
  refine hcomposed.of_eq ?_
  intro ⟨w, t⟩
  cases h : e t with
  | none =>
      simp [evaluate, kAryCapitalStageTermRat, h]
  | some z =>
      simp [evaluate, branch, weight, kAryCapitalStageTermRat, h]


private theorem kAryCapitalStageSumRat_computable
    (k : ℕ) (A : Set ℕ)
    (e : ℕ → Option (List (Fin k) × BitString))
    (he : ComputableIn {charOracle A} e) :
    ComputableIn {charOracle A}
      (fun p : List (Fin k) × ℕ =>
        kAryCapitalStageSumRat e p.1 p.2) := by
  let U := List (Fin k) × ℕ
  let Z := U × (ℕ × ℚ)
  have houterWord : ComputableIn {charOracle A}
      (fun z : Z => z.1) := ComputableIn.fst
  have hinnerWord : ComputableIn {charOracle A}
      (fun z : U => z.1) := ComputableIn.fst
  have hword := hinnerWord.comp houterWord
  have houterTime : ComputableIn {charOracle A}
      (fun z : Z => z.2) := ComputableIn.snd
  have hinnerTime : ComputableIn {charOracle A}
      (fun z : ℕ × ℚ => z.1) := ComputableIn.fst
  have htime := hinnerTime.comp houterTime
  have harguments := hword.pair htime
  have hterm :=
    (kAryCapitalStageTermRat_computable k A e he).comp harguments
  have hinnerValue : ComputableIn {charOracle A}
      (fun z : ℕ × ℚ => z.2) := ComputableIn.snd
  have hvalue := hinnerValue.comp houterTime
  have hstepResult :=
    computable₂_ratAdd.computableIn₂.comp hvalue hterm
  let step : U → ℕ × ℚ → ℚ :=
    fun p j => j.2 + kAryCapitalStageTermRat e p.1 j.1
  have hstep := hstepResult.to₂
  have hcount : ComputableIn {charOracle A}
      (fun p : U => p.2) := ComputableIn.snd
  have hrec := ComputableIn.nat_rec (h := step)
    hcount (ComputableIn.const (0 : ℚ)) hstep
  refine hrec.of_eq ?_
  intro ⟨w, N⟩
  induction N with
  | zero => simp [kAryCapitalStageSumRat]
  | succ N ih =>
      simp [kAryCapitalStageSumRat, Finset.sum_range_succ, step, ih]


private theorem kAryCapitalScaleNumerator_word_computable
    (k : ℕ) (s : ℚ) :
    Computable
      (fun z : (List (Fin k) × ℚ) × (ℕ × ℕ) =>
        kAryCapitalScaleNumerator k s.num.toNat s.den
          z.1.1.length z.2.1) := by
  let Z := (List (Fin k) × ℚ) × (ℕ × ℕ)
  have houterWord : Computable (fun z : Z => z.1) :=
    Computable.fst
  have hinnerWord : Computable
      (fun z : List (Fin k) × ℚ => z.1) := Computable.fst
  have hword := hinnerWord.comp houterWord
  have hlength := Computable.list_length.comp hword
  have houterTime : Computable (fun z : Z => z.2) :=
    Computable.snd
  have hinnerTime : Computable (fun z : ℕ × ℕ => z.1) :=
    Computable.fst
  have htime := hinnerTime.comp houterTime
  have harguments := hlength.pair htime
  have hnumber :=
    (kAryCapitalScaleNumerator_computable k s.num.toNat s.den
      s.den_nz).comp harguments
  exact hnumber.of_eq (fun _ => rfl)

private theorem kAryCapitalStageThreshold_computable
    (k : ℕ) (A : Set ℕ) (s : ℚ)
    (e : ℕ → Option (List (Fin k) × BitString))
    (he : ComputableIn {charOracle A} e) :
    ComputableIn {charOracle A}
      (fun z : ((List (Fin k) × ℚ) × (ℕ × ℕ)) =>
        decide
          (z.1.2 * (2 : ℚ) ^ z.2.1 <
            (kAryCapitalScaleNumerator k s.num.toNat s.den
              z.1.1.length z.2.1 : ℚ) *
              kAryCapitalStageSumRat e z.1.1 z.2.2)) := by
  let Z := (List (Fin k) × ℚ) × (ℕ × ℕ)
  let power : Z → ℚ :=
    fun z => (2 : ℚ) ^ z.2.1
  have hpower : Computable power := by
    let args : Z → ℚ × ℕ := fun z => ((2 : ℚ), z.2.1)
    have hargs : Computable args :=
      (Computable.const (2 : ℚ)).pair
        (Computable.fst.comp Computable.snd)
    exact (kAryCapitalRatPow_computable.comp hargs).of_eq
      (fun _ => rfl)
  let left : Z → ℚ := fun z => z.1.2 * power z
  have hleft : Computable left :=
    (computable₂_ratMul.comp
      (Computable.snd.comp Computable.fst) hpower).of_eq
        (fun _ => rfl)
  let numerator : Z → ℚ :=
    fun z => (kAryCapitalScaleNumerator k s.num.toNat s.den
      z.1.1.length z.2.1 : ℚ)
  have hnumerator : Computable numerator :=
    (computable_nat_to_rat.comp
      (kAryCapitalScaleNumerator_word_computable k s)).of_eq
        (fun _ => rfl)
  let massArgs : Z → List (Fin k) × ℕ :=
    fun z => (z.1.1, z.2.2)
  have hmassArgs : Computable massArgs :=
    (Computable.fst.comp Computable.fst).pair
      (Computable.snd.comp Computable.snd)
  let mass : Z → ℚ :=
    fun z => kAryCapitalStageSumRat e (massArgs z).1 (massArgs z).2
  have hmass : ComputableIn {charOracle A} mass :=
    ((kAryCapitalStageSumRat_computable k A e he).comp
      hmassArgs.computableIn).of_eq (fun _ => rfl)
  let right : Z → ℚ :=
    fun z => numerator z * mass z
  have hright : ComputableIn {charOracle A} right :=
    (computable₂_ratMul.computableIn₂.comp
      hnumerator.computableIn hmass).of_eq (fun _ => rfl)
  let predicate : Z → Bool :=
    fun z => decide (left z < right z)
  have hpredicate : ComputableIn {charOracle A} predicate :=
    (computable₂_ratLt.computableIn₂.comp
      hleft.computableIn hright).of_eq (fun _ => rfl)
  exact hpredicate.of_eq (fun _ => rfl)

private theorem kAryCapitalStageCut_iff
    (k : ℕ) (A : Set ℕ) (s : ℚ) (hs : 0 ≤ s)
    (e : ℕ → Option (List (Fin k) × BitString))
    (henum : ∀ z : List (Fin k) × BitString,
      kAryOracleProgramExtends k A z.1 z.2 ↔
        ∃ t, e t = some z)
    (hinj : ∀ t u z, e t = some z → e u = some z → t = u)
    (w : List (Fin k)) (q : ℚ) :
    (q : ℝ) < (kAryOracleComplexityCapital k A s w).toReal ↔
      ∃ t N : ℕ,
        q * (2 : ℚ) ^ t <
          (kAryCapitalScaleNumerator k s.num.toNat s.den w.length t : ℚ) *
            kAryCapitalStageSumRat e w N := by
  have hfinite := kAryOracleComplexityCapital_finite k A s w
  have hscale := kAryCapitalFactor_iSup k s hs w.length
  have hmass := kAryCapitalStageSum_iSup k A e henum hinj w
  have hcapital :
      kAryOracleComplexityCapital k A s w =
        ⨆ t : ℕ, ⨆ N : ℕ,
          dyadicValue
            (kAryCapitalScaleNumerator k s.num.toNat s.den w.length t) t *
              (∑ u ∈ Finset.range N, kAryCapitalStageTerm e w u) := by
    unfold kAryOracleComplexityCapital
    rw [← hscale, ← hmass, ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
  have hterm (t N : ℕ) :
      dyadicValue
          (kAryCapitalScaleNumerator k s.num.toNat s.den w.length t) t *
          (∑ u ∈ Finset.range N, kAryCapitalStageTerm e w u) =
        ENNReal.ofReal
          (((kAryCapitalScaleNumerator k s.num.toNat s.den
              w.length t : ℚ) *
            kAryCapitalStageSumRat e w N / (2 : ℚ) ^ t : ℚ) : ℝ) := by
    rw [← kAryCapitalStageSum_ofReal e w N]
    rw [lscDyadicValue_eq_ofReal]
    have hbase : (0 : ℝ) ≤
        (((kAryCapitalScaleNumerator k s.num.toNat s.den w.length t : ℚ) /
            (2 : ℚ) ^ t : ℚ) : ℝ) := by
      positivity
    rw [← ENNReal.ofReal_mul hbase]
    congr 1
    push_cast
    ring
  by_cases hq : q < 0
  · constructor
    · intro _
      refine ⟨0, 0, ?_⟩
      simpa [kAryCapitalStageSumRat] using hq
    · intro _
      exact lt_of_lt_of_le (by exact_mod_cast hq) ENNReal.toReal_nonneg
  · have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (le_of_not_gt hq)
    constructor
    · intro h
      have he : ENNReal.ofReal (q : ℝ) <
          kAryOracleComplexityCapital k A s w :=
        (ENNReal.ofReal_lt_iff_lt_toReal hq0 hfinite).mpr h
      rw [hcapital, lt_iSup_iff] at he
      obtain ⟨t, ht⟩ := he
      rw [lt_iSup_iff] at ht
      obtain ⟨N, hN⟩ := ht
      rw [hterm t N, ENNReal.ofReal_lt_ofReal_iff'] at hN
      refine ⟨t, N, ?_⟩
      have hrat : q <
          (kAryCapitalScaleNumerator k s.num.toNat s.den
              w.length t : ℚ) *
            kAryCapitalStageSumRat e w N / (2 : ℚ) ^ t := by
        exact_mod_cast hN.1
      exact (lt_div_iff₀ (by positivity : 0 < (2 : ℚ) ^ t)).mp hrat
    · rintro ⟨t, N, hlt⟩
      have hratio :
          q <
            (kAryCapitalScaleNumerator k s.num.toNat s.den
                w.length t : ℚ) *
              kAryCapitalStageSumRat e w N / (2 : ℚ) ^ t :=
        (lt_div_iff₀ (by positivity : 0 < (2 : ℚ) ^ t)).mpr hlt
      have hr : (q : ℝ) <
          (((kAryCapitalScaleNumerator k s.num.toNat s.den
              w.length t : ℚ) *
            kAryCapitalStageSumRat e w N / (2 : ℚ) ^ t : ℚ) : ℝ) := by
        exact_mod_cast hratio
      have hpos : (0 : ℝ) <
          (((kAryCapitalScaleNumerator k s.num.toNat s.den
              w.length t : ℚ) *
            kAryCapitalStageSumRat e w N / (2 : ℚ) ^ t : ℚ) : ℝ) :=
        lt_of_le_of_lt hq0 hr
      have htermLt :
          ENNReal.ofReal (q : ℝ) <
            dyadicValue
              (kAryCapitalScaleNumerator k s.num.toNat s.den w.length t) t *
              (∑ u ∈ Finset.range N, kAryCapitalStageTerm e w u) := by
        rw [hterm t N]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hr
      have htermLe :
          dyadicValue
              (kAryCapitalScaleNumerator k s.num.toNat s.den w.length t) t *
              (∑ u ∈ Finset.range N, kAryCapitalStageTerm e w u) ≤
            kAryOracleComplexityCapital k A s w := by
        rw [hcapital]
        exact le_iSup_of_le t (le_iSup_of_le N le_rfl)
      exact (ENNReal.ofReal_lt_iff_lt_toReal hq0 hfinite).mp
        (htermLt.trans_le htermLe)

/-- The relative k-ary complexity capital has an A-enumerable
strict rational lower cut, uniformly over all finite words.
Mayordomo (2002), relative complexity characterization;
Lutz–Mayordomo (2008), Section 3. -/
theorem kAryOracleComplexityCapital_lowerSemicomputable
    (k : ℕ) (A : Set ℕ) (s : ℚ) (hs : 0 ≤ s) :
    IsLowerSemicomputableIn A
      (fun w : List (Fin k) =>
        (kAryOracleComplexityCapital k A s w).toReal) := by
  classical
  obtain ⟨e, he, hinj⟩ :=
    relative_enumeration_injective A
      (fun wp : List (Fin k) × BitString =>
        kAryOracleProgramExtends k A wp.1 wp.2)
      (isREIn_kAryOracleProgramExtends k A)
  let test : ((List (Fin k) × ℚ) × (ℕ × ℕ)) → Prop :=
    fun z =>
      z.1.2 * (2 : ℚ) ^ z.2.1 <
        (kAryCapitalScaleNumerator k s.num.toNat s.den
          z.1.1.length z.2.1 : ℚ) *
          kAryCapitalStageSumRat e z.1.1 z.2.2
  have hcomp : ComputableIn {charOracle A}
      (fun z : ((List (Fin k) × ℚ) × (ℕ × ℕ)) =>
        decide (test z)) :=
    (kAryCapitalStageThreshold_computable k A s e he.1).of_eq
      (fun _ => rfl)
  have hre : IsREIn A test :=
    isREIn_of_computableIn_decide A test hcomp
  have hex : IsREIn A
      (fun wq : List (Fin k) × ℚ =>
        ∃ stages : ℕ × ℕ, test (wq, stages)) :=
    IsREIn.exists hre
  have hpred :
      (fun wq : List (Fin k) × ℚ =>
        (wq.2 : ℝ) <
          (kAryOracleComplexityCapital k A s wq.1).toReal) =
      (fun wq : List (Fin k) × ℚ =>
        ∃ stages : ℕ × ℕ, test (wq, stages)) := by
    funext wq
    apply propext
    simpa [test] using
      (kAryCapitalStageCut_iff k A s hs e he.2 hinj wq.1 wq.2)
  change IsREIn A
    (fun wq : List (Fin k) × ℚ =>
      (wq.2 : ℝ) <
        (kAryOracleComplexityCapital k A s wq.1).toReal)
  rw [hpred]
  exact hex

/-- Every alphabet of size at least two admits an A-relative
constructive complexity supergale for each nonnegative rational
exponent, with pointwise domination by complexity weight.
Mayordomo (2002); Lutz–Mayordomo (2008), Section 3. -/
theorem kAryComplexityGaleAvailable
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ) :
    KaryComplexityGaleAvailable k hk A := by
  apply kAryComplexityGaleAvailable_of_massSemicomputable k hk A
  intro s hs
  exact kAryOracleComplexityCapital_lowerSemicomputable k A s hs


/-- Mayordomo's inequality, relative to an oracle: the constructive
k-ary dimension of a sequence is at most its lower complexity rate.
Mayordomo (2002); Lutz and Mayordomo (2008), Section 3. -/
theorem kAryConstructiveDimension_le_rate
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ) (T : KarySequence k) :
    kAryConstructiveDimension k hk A T ≤
      kAryLowerComplexityRate k hk A T :=
  kAryConstructiveDimension_le_rate_of_gales k hk A T
    (kAryComplexityGaleAvailable k hk A)

/-- The strong-dimension form: constructive k-ary strong dimension
is at most the upper complexity rate, relative to an oracle.
Athreya, Hitchcock, Lutz and Mayordomo (2007); Mayordomo (2002). -/
theorem kAryConstructiveStrongDimension_le_rate
    (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ) (T : KarySequence k) :
    kAryConstructiveStrongDimension k hk A T ≤
      kAryUpperComplexityRate k hk A T :=
  kAryConstructiveStrongDimension_le_rate_of_gales k hk A T
    (kAryComplexityGaleAvailable k hk A)

end

end Kolmogorov.PointToSet
