/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryLift
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Size

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

private def stullBudgetBase (a : BitString × ℕ) : ℚ :=
  let v := stullVectorDecode 2 a.1
  (v 1 + v 0 * (1/2)) * (a.2 : ℚ)

/-- Compute a source-program cap from the precision and the finite
rational parameter vector, with explicit binary logarithmic slack. -/
def stullRecoveryCap (C : ℕ) (a : BitString × ℕ) : ℕ :=
  let q := stullBudgetBase a
  q.num.toNat / q.den + 1 + 2 * (a.2 + 2).size + C

private theorem stullBudgetBase_computable : Computable stullBudgetBase := by
  have hq : Computable (fun a : BitString × ℕ => stullVectorDecode 2 a.1) :=
    (stullVectorDecode_computable 2).comp Computable.fst
  have he := Computable.fin_app.comp hq (Computable.const (0 : Fin 2))
  have hn := Computable.fin_app.comp hq (Computable.const (1 : Fin 2))
  have hr : Computable (fun a : BitString × ℕ => (a.2 : ℚ)) :=
    computable_nat_to_rat.comp Computable.snd
  have hhalf := computable₂_ratMul.comp he (Computable.const (1/2 : ℚ))
  have hsum := computable₂_ratAdd.comp hn hhalf
  exact (computable₂_ratMul.comp hsum hr).of_eq (fun _ => rfl)

theorem stullRecoveryCap_computable (C : ℕ) : Computable (stullRecoveryCap C) := by
  have hnum := ComputableReals.primrec_intToNat.to_comp.comp
    (ComputableReals.primrec_ratNum.to_comp.comp stullBudgetBase_computable)
  have hden := ComputableReals.primrec_ratDen.to_comp.comp stullBudgetBase_computable
  have hdiv := Primrec.nat_div.to_comp.comp hnum hden
  have h1 := Primrec.nat_add.to_comp.comp hdiv (Computable.const 1)
  have hr := Primrec.nat_add.to_comp.comp
    (Computable.snd : Computable (fun a : BitString × ℕ => a.2)) (Computable.const 2)
  have hs : Computable (fun a : BitString × ℕ => (a.2 + 2).size) := by
    have hs' := Computable.list_length.comp (natBits_computable.comp hr)
    exact hs'.of_eq (fun a => Nat.size_eq_bits_len _)
  have hc := Primrec.nat_mul.to_comp.comp (Computable.const 2) hs
  have hcap := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp h1 hc)
    (Computable.const C)
  exact hcap.of_eq (fun _ => rfl)

private theorem stullRecoveryCap_base (v : Fin 2 → ℚ) (r : ℕ) :
    stullBudgetBase (stullVectorCode 2 v,r) = (v 1 + v 0/2) * (r : ℚ) := by
  simp only [stullBudgetBase,stullVectorDecode_code]
  ring

private theorem stullBudgetFloor (q : ℚ) (hq : 0 ≤ q) :
    (q : ℝ) < (q.num.toNat / q.den : ℕ) + 1 ∧
    ((q.num.toNat / q.den : ℕ) : ℝ) ≤ q := by
  have hnum := Rat.num_nonneg.mpr hq
  have hq' : ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) = (q : ℝ) := by
    rw [Rat.cast_def, ← Int.toNat_of_nonneg hnum]
    push_cast
    rfl
  have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hnonneg : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hfloor : ⌊(q : ℝ)⌋₊ = q.num.toNat / q.den := by
    rw [← hq']
    apply (Nat.floor_eq_iff (show 0 ≤ ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) by positivity)).mpr
    constructor
    · apply (le_div_iff₀ hd).mpr
      exact_mod_cast Nat.div_mul_le_self q.num.toNat q.den
    · apply (div_lt_iff₀ hd).mpr
      have h := Nat.lt_mul_div_succ q.num.toNat q.pos
      rw [Nat.mul_comm q.den] at h
      exact_mod_cast h
  refine ⟨?_,?_⟩
  · rw [← hfloor]
    exact Nat.lt_floor_add_one _
  · rw [← hfloor]
    exact Nat.floor_le hnonneg

private theorem stullSize_log (r : ℕ) :
    Real.logb 2 ((r : ℝ)+2) ≤ ((r+2).size : ℝ) ∧
    ((r+2).size : ℝ) ≤ Real.logb 2 ((r : ℝ)+2)+1 := by
  have hu : (r:ℝ)+2 ≤ (2:ℝ)^(r+2).size := by
    exact_mod_cast (Nat.lt_size_self (r+2)).le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < (r:ℝ)+2) hu
  rw [Real.logb_pow] at hlog
  have hs : 0 < (r+2).size := Nat.size_pos.mpr (by omega)
  have hn : (2 : ℕ) ^ ((r+2).size-1) ≤ r+2 :=
    Nat.lt_size.mp (by omega)
  have hn' : (2:ℝ)^((r+2).size-1) ≤ (r:ℝ)+2 := by exact_mod_cast hn
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hn'
  rw [Real.logb_pow, Nat.cast_sub (by omega)] at hl
  have htwo : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [htwo,mul_one] at hlog hl
  exact ⟨hlog,by push_cast at hl; linarith⟩

/-- The computable cap has enough room for the refinement cost, and
exceeds the unrounded target by at most a fixed logarithmic allowance. -/
theorem stullRecoveryCap_bounds (C r : ℕ) (v : Fin 2 → ℚ)
    (hv₀ : 0 ≤ v 0) (hv₁ : 0 ≤ v 1) :
    ((v 1 : ℝ) + (v 0 : ℝ)/2) * (r : ℝ) + 2*Real.logb 2 ((r : ℝ)+2) + C ≤
        (stullRecoveryCap C (stullVectorCode 2 v,r) : ℝ) ∧
      (stullRecoveryCap C (stullVectorCode 2 v,r) : ℝ) ≤
        ((v 1 : ℝ) + (v 0 : ℝ)/2) * (r : ℝ) + 2*Real.logb 2 ((r : ℝ)+2) + C + 3 := by
  let q : ℚ := (v 1 + v 0/2)*(r : ℚ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨hf₁,hf₂⟩ := stullBudgetFloor q hq
  obtain ⟨hs₁,hs₂⟩ := stullSize_log r
  have hqcast : (q : ℝ) = ((v 1 : ℝ) + (v 0 : ℝ)/2) * (r : ℝ) := by
    dsimp [q]
    push_cast
    norm_num
  rw [hqcast] at hf₁ hf₂
  unfold stullRecoveryCap
  simp only [stullRecoveryCap_base]
  change _ ≤ ((q.num.toNat / q.den + 1 + 2 * (r+2).size + C : ℕ) : ℝ) ∧
    ((q.num.toNat / q.den + 1 + 2 * (r+2).size + C : ℕ) : ℝ) ≤ _
  push_cast
  constructor <;> linarith

end Kolmogorov.PointToSet
