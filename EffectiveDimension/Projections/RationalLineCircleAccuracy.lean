/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RationalLineCircle
import EffectiveDimension.Projections.LineCircleBranch

namespace Kolmogorov.PointToSet

/-- One dyadic radical rounding error transfers to both components of the
actual rational decoder. The branch bit specifies the same sign as the
reference real inverse. -/
theorem rationalLineCirclePair_rounding
    (a b c q : ℚ) (positive : Bool) (r : ℕ) {h B : ℝ}
    (hh : 0 < h) (hd : h ≤ (a : ℝ)^2 + (b : ℝ)^2)
    (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B)
    (hD : 0 ≤ q*(a^2+b^2)-c^2) :
    let d := (a : ℝ)^2+(b : ℝ)^2
    let R := Real.sqrt ((q : ℝ)*d-(c : ℝ)^2)
    let σ : ℝ := if positive then 1 else -1
    let p := rationalLineCirclePair (a,b,c,q) positive r
    |(p.1 : ℝ) - ((c : ℝ)*a-σ*R*b)/d| ≤ B*(2 : ℝ)^(-(r : ℤ))/h ∧
    |(p.2 : ℝ) - ((c : ℝ)*b+σ*R*a)/d| ≤ B*(2 : ℝ)^(-(r : ℤ))/h := by
  let D := q*(a^2+b^2)-c^2
  let ρ := rationalDyadicSqrtUpper D r
  have hp : 0 < a*a+b*b := by
    have h := hh.trans_le hd
    rw [pow_two, pow_two] at h
    exact_mod_cast h
  have haρ := rationalDyadicSqrtUpper_abs_error hD r
  have hρ :
      |Real.sqrt ((q : ℝ)*((a : ℝ)^2+(b : ℝ)^2)-(c : ℝ)^2)-(ρ : ℝ)| ≤
        (2 : ℝ)^(-(r : ℤ)) := by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_pow] using haρ
  have hdis : rationalDyadicSqrtUpper (q*(a*a+b*b)-c*c) r = ρ := by
    simp only [ρ, D, pow_two]
  cases positive
  · have hr := lineCircle_rat_branch_rounding a b c q (-1) ρ (Or.inr rfl) hh hd ha hb hρ
    simpa only [rationalLineCirclePair, Bool.false_eq_true, ite_false, hdis,
      positiveRatRecip_eq_inv hp, pow_two, div_eq_mul_inv, neg_one_mul, zero_sub,
      Rat.cast_neg, Rat.cast_one, Rat.cast_pow, Rat.cast_add, Rat.cast_mul] using hr
  · have hr := lineCircle_rat_branch_rounding a b c q 1 ρ (Or.inl rfl) hh hd ha hb hρ
    simpa only [rationalLineCirclePair, ite_true, hdis, positiveRatRecip_eq_inv hp,
      pow_two, div_eq_mul_inv, one_mul, Rat.cast_one, Rat.cast_pow, Rat.cast_add, Rat.cast_mul] using hr

/-- End-to-end error at the decoder's four finite rational coefficient
inputs. Input perturbation contributes Lε, and dyadic radical rounding
contributes B·2⁻ʳ/h. The theorem supplies one shared correct branch bit
for both outputs; it does not compute that bit from the rounded data. -/
theorem rationalLineCirclePair_accuracy
    {a b c q x y m h B S X ε : ℝ} (a' b' c' q' : ℚ) (r : ℕ)
    (hline : a*x + b*y = c) (hsphere : x^2 + y^2 = q)
    (hm : 0 < m) (htrans : m ≤ |a*y-b*x|)
    (hh : 0 < h) (hd' : h ≤ (a' : ℝ)^2+(b' : ℝ)^2)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (ha' : |(a' : ℝ)| ≤ B) (hb' : |(b' : ℝ)| ≤ B)
    (hc' : |(c' : ℝ)| ≤ B) (hq' : |(q' : ℝ)| ≤ B)
    (hS : Real.sqrt (q*(a^2+b^2)-c^2) ≤ S)
    (hxa : |x| ≤ X) (hya : |y| ≤ X)
    (hea : |a-a'| ≤ ε) (heb : |b-b'| ≤ ε) (hec : |c-c'| ≤ ε) (heq : |q-q'| ≤ ε)
    (hsmall : (6*B^2+2*B)*ε ≤ m^2) :
    let L := (2*B+S+B*((6*B^2+2*B)/m)+X*(4*B))/h
    ∃ positive : Bool,
      let p := rationalLineCirclePair (a',b',c',q') positive r
      |x-(p.1 : ℝ)| ≤ L*ε+B*(2 : ℝ)^(-(r : ℤ))/h ∧
      |y-(p.2 : ℝ)| ≤ L*ε+B*(2 : ℝ)^(-(r : ℤ))/h := by
  dsimp
  obtain ⟨hD, σ, hs, hx, hy⟩ := lineCircle_full_branch_error hline hsphere hm htrans
    hh hd' ha hb hc ha' hb' hc' hq' hS hxa hya hea heb hec heq hsmall
  have hDq : 0 ≤ q'*(a'^2+b'^2)-c'^2 := by exact_mod_cast hD
  rcases hs with rfl | rfl
  · obtain ⟨hrx, hry⟩ := rationalLineCirclePair_rounding
      a' b' c' q' true r hh hd' ha' hb' hDq
    refine ⟨true, ?_, ?_⟩
    · rw [abs_sub_comm] at hrx
      exact (abs_sub_le x _ _).trans (add_le_add hx hrx)
    · rw [abs_sub_comm] at hry
      exact (abs_sub_le y _ _).trans (add_le_add hy hry)
  · obtain ⟨hrx, hry⟩ := rationalLineCirclePair_rounding
      a' b' c' q' false r hh hd' ha' hb' hDq
    refine ⟨false, ?_, ?_⟩
    · rw [abs_sub_comm] at hrx
      exact (abs_sub_le x _ _).trans (add_le_add hx hrx)
    · rw [abs_sub_comm] at hry
      exact (abs_sub_le y _ _).trans (add_le_add hy hry)

end Kolmogorov.PointToSet
