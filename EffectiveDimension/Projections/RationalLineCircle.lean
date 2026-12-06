/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RationalNormalReconstruction

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped BigOperators

/-- A total rational reciprocal that agrees with inversion on positive inputs. -/
def positiveRatRecip (q : ℚ) : ℚ :=
  (q.den : ℚ) / (max 1 q.num.toNat : ℕ)

/-- The total positive reciprocal is computable. -/
theorem positiveRatRecip_computable : Computable positiveRatRecip := by
  have hden : Computable (fun q : ℚ => max 1 q.num.toNat) :=
    Primrec.nat_max.to_comp.comp (Computable.const 1)
      (ComputableReals.primrec_intToNat.to_comp.comp computable_ratNum)
  have hnum : Computable (fun q : ℚ => (q.den : ℤ)) :=
    ComputableReals.primrec_natCastInt.to_comp.comp computable_ratDen
  refine computable_of_num_den hnum hden (fun q => lt_of_lt_of_le Nat.zero_lt_one
    (le_max_left 1 q.num.toNat)) ?_
  intro q
  simp [positiveRatRecip]

/-- On positive rationals the total reciprocal is the inverse. -/
theorem positiveRatRecip_eq_inv {q : ℚ} (hq : 0 < q) :
    positiveRatRecip q = q⁻¹ := by
  have hp := Rat.num_pos.mpr hq
  have hn : 1 ≤ q.num.toNat := Int.lt_toNat.mpr hp
  have hcast : (q.num.toNat : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  rw [positiveRatRecip, max_eq_right hn, hcast, ← inv_div, Rat.num_div_den]

/-- Coefficients (a,b,c,q) for the two omitted coordinates. No retained entry
at either omitted index is read. -/
def rationalLineCircleCoefficients {n : ℕ} (i j : Fin n) (v e : Fin n → ℚ) :
    ℚ × ℚ × ℚ × ℚ :=
  let K := Finset.univ.erase i |>.erase j
  (v i, v j, 0 - ∑ k ∈ K, v k * e k, 1 - ∑ k ∈ K, e k * e k)

/-- Computability of a finite rational sum over a given finite index set. -/
private theorem computable_rat_finset_sum {α : Type*} [Primcodable α]
    {ι : Type*} (K : Finset ι) (f : ι → α → ℚ)
    (hf : ∀ i, Computable (f i)) : Computable (fun x => ∑ i ∈ K, f i x) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using (Computable.const (0 : ℚ) : Computable (fun _ : α => (0 : ℚ)))
  | insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using computable₂_ratAdd.comp (hf a) ih

/-- The rational line-circle coefficients are computable from the
displacement and direction grid words. Lutz–Stull, Appendix A.1. -/
theorem rationalLineCircleCoefficients_computable {n : ℕ} (i j : Fin n) :
    Computable (fun p : (Fin n → ℚ) × (Fin n → ℚ) =>
      rationalLineCircleCoefficients i j p.1 p.2) := by
  let α := (Fin n → ℚ) × (Fin n → ℚ)
  let K := Finset.univ.erase i |>.erase j
  have hv (k : Fin n) : Computable (fun x : α => x.1 k) :=
    Computable.fin_app.comp Computable.fst (Computable.const k)
  have he (k : Fin n) : Computable (fun x : α => x.2 k) :=
    Computable.fin_app.comp Computable.snd (Computable.const k)
  have hc := computable_rat_finset_sum K (fun k (x : α) => x.1 k * x.2 k)
    (fun k => computable₂_ratMul.comp (hv k) (he k))
  have hq := computable_rat_finset_sum K (fun k (x : α) => x.2 k * x.2 k)
    (fun k => computable₂_ratMul.comp (he k) (he k))
  exact (hv i).pair ((hv j).pair
    ((computable₂_ratSub.comp (Computable.const 0) hc).pair
      (computable₂_ratSub.comp (Computable.const 1) hq)))

/-- Finite rational inverse on one selected branch. A nonpositive denominator
outside the validated region is handled by the total reciprocal. A negative
discriminant is harmless to totality of the natural floor selector; the
geometric estimates apply only to nonnegative discriminants. -/
def rationalLineCirclePair (cfs : ℚ × ℚ × ℚ × ℚ) (positive : Bool) (r : ℕ) : ℚ × ℚ :=
  let (a,b,c,q) := cfs
  let d := a*a + b*b
  let R := rationalDyadicSqrtUpper (q*d - c*c) r
  let s := if positive then R else 0-R
  ((c*a-s*b)*positiveRatRecip d, (c*b+s*a)*positiveRatRecip d)

/-- The rational two-branch line-circle intersection is computable from
its coefficients, the branch bit and the precision. Lutz–Stull, Appendix A.1. -/
theorem rationalLineCirclePair_computable :
    Computable (fun p : (ℚ × ℚ × ℚ × ℚ) × (Bool × ℕ) =>
      rationalLineCirclePair p.1 p.2.1 p.2.2) := by
  let α := (ℚ × ℚ × ℚ × ℚ) × (Bool × ℕ)
  have ha : Computable (fun p : α => p.1.1) := Computable.fst.comp Computable.fst
  have hb : Computable (fun p : α => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hc : Computable (fun p : α => p.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hq : Computable (fun p : α => p.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hbit : Computable (fun p : α => p.2.1) := Computable.fst.comp Computable.snd
  have hr : Computable (fun p : α => p.2.2) := Computable.snd.comp Computable.snd
  have hd := computable₂_ratAdd.comp
    (computable₂_ratMul.comp ha ha) (computable₂_ratMul.comp hb hb)
  have hD := computable₂_ratSub.comp (computable₂_ratMul.comp hq hd)
    (computable₂_ratMul.comp hc hc)
  have hR := rationalDyadicSqrtUpper_computable.comp (hD.pair hr)
  have hs := Computable.cond hbit hR (computable₂_ratSub.comp (Computable.const 0) hR)
  have hi := positiveRatRecip_computable.comp hd
  have hx := computable₂_ratMul.comp
    (computable₂_ratSub.comp (computable₂_ratMul.comp hc ha)
      (computable₂_ratMul.comp hs hb)) hi
  have hy := computable₂_ratMul.comp
    (computable₂_ratAdd.comp (computable₂_ratMul.comp hc hb)
      (computable₂_ratMul.comp hs ha)) hi
  exact (hx.pair hy).of_eq (fun p => by cases p.2.1 <;> rfl)

/-- The omitted pair, computable from the two rational vectors, a branch bit,
and the precision. The two indices are fixed for this typed decoder. -/
theorem rationalOmittedPair_computable {n : ℕ} (i j : Fin n) :
    Computable (fun p : ((Fin n → ℚ) × (Fin n → ℚ)) × (Bool × ℕ) =>
      rationalLineCirclePair (rationalLineCircleCoefficients i j p.1.1 p.1.2) p.2.1 p.2.2) := by
  let α := ((Fin n → ℚ) × (Fin n → ℚ)) × (Bool × ℕ)
  have hf : Computable (fun p : α => rationalLineCircleCoefficients i j p.1.1 p.1.2) :=
    (rationalLineCircleCoefficients_computable i j).comp Computable.fst
  have hg : Computable (fun p : α => p.2) := Computable.snd
  have hp := hf.pair hg
  exact (rationalLineCirclePair_computable.comp hp).of_eq (fun _ => rfl)

end Kolmogorov.PointToSet
