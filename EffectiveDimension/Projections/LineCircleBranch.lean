/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineCircleSqrt

namespace Kolmogorov.PointToSet

private theorem product_error {a a' b b' A B u v : ℝ}
    (ha : |a| ≤ A) (hb : |b'| ≤ B) (hu : |a-a'| ≤ u) (hv : |b-b'| ≤ v) :
    |a*b-a'*b'| ≤ A*v+B*u := by
  rw [show a*b-a'*b' = a*(b-b')+b'*(a-a') by ring]
  exact (abs_add_le ..).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_mul ha hv (abs_nonneg _) ((abs_nonneg _).trans ha))
    (by rw [abs_mul]; exact mul_le_mul hb hu (abs_nonneg _) ((abs_nonneg _).trans hb)))

/-- Stable division on one exact and one perturbed denominator bounded away from
zero. The exact quotient itself bounds the cost of denominator perturbation. -/
theorem quotient_error_of_margin {N N' d d' x h u v X : ℝ}
    (hpos : 0 < h) (hd' : h ≤ d') (hx : N = x*d) (hX : |x| ≤ X)
    (hN : |N-N'| ≤ u) (hd : |d-d'| ≤ v) :
    |x-N'/d'| ≤ (u+X*v)/h := by
  have hp := hpos.trans_le hd'
  have ham : |x*d'-N'| ≤ u + X*v := by
    rw [show x*d'-N' = (N-N') + x*(d'-d) by rw [hx]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_sub_comm d' d]
    exact add_le_add hN (mul_le_mul hX hd (abs_nonneg _) ((abs_nonneg _).trans hX))
  apply (le_div_iff₀ hpos).2
  calc
    _ ≤ |x-N'/d'| * d' := mul_le_mul_of_nonneg_left hd' (abs_nonneg _)
    _ = |x*d'-N'| := by
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
      congr 1
      field_simp
    _ ≤ _ := ham

/-- Same-branch perturbation of both reconstructed coordinates, with separate
errors for the squared coefficient norm and the discriminant. These errors
may include rounding. A lower bound is needed only on the perturbed
denominator, and the discriminant may be zero on the perturbed side. -/
theorem lineCircle_branch_error {a b c q x y a' b' c' d' D' m h ε E F B S X : ℝ}
    (hline : a*x + b*y = c) (hsphere : x^2 + y^2 = q)
    (hm : 0 < m) (htrans : m ≤ |a*y-b*x|)
    (hh : 0 < h) (hd' : h ≤ d') (hD' : 0 ≤ D')
    (ha : |a'| ≤ B) (hb : |b'| ≤ B) (hc : |c| ≤ B)
    (hS : Real.sqrt (q*(a^2+b^2)-c^2) ≤ S)
    (hxa : |x| ≤ X) (hya : |y| ≤ X)
    (hea : |a-a'| ≤ ε) (heb : |b-b'| ≤ ε) (hec : |c-c'| ≤ ε)
    (hed : |a^2+b^2-d'| ≤ E) (heD : |q*(a^2+b^2)-c^2-D'| ≤ F) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      |x-(c'*a'-σ*Real.sqrt D'*b')/d'| ≤
        (2*B*ε+S*ε+B*(F/m)+X*E)/h ∧
      |y-(c'*b'+σ*Real.sqrt D'*a')/d'| ≤
        (2*B*ε+S*ε+B*(F/m)+X*E)/h := by
  have hden : 0 < a^2+b^2 := by
    by_contra! hn
    have ha0 : a = 0 := by nlinarith [sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a]
    simp [ha0, hb0] at htrans
    exact (not_le_of_gt hm) htrans
  obtain ⟨σ, hσ, hx, hy⟩ := lineCircle_coordinates hden hline hsphere
  have hs₁ : |σ| = 1 := by rcases hσ with hσ | hσ <;> simp [hσ]
  let R := Real.sqrt (q*(a^2+b^2)-c^2)
  have hr : |σ*R| ≤ S := by rw [abs_mul, hs₁, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hS
  have hr' : |σ*R-σ*Real.sqrt D'| ≤ F/m := by
    rw [← mul_sub, abs_mul, hs₁, one_mul]
    exact (lineCircle_radical_difference_le hline hsphere hm htrans hD').trans
      (div_le_div_of_nonneg_right heD hm.le)
  have hxa' := product_error hc ha hec hea
  have hya' := product_error hc hb hec heb
  have hxb' := product_error hr hb hr' heb
  have hyb' := product_error hr ha hr' hea
  refine ⟨σ, hσ, ?_, ?_⟩
  · apply quotient_error_of_margin hh hd' ((eq_div_iff hden.ne').1 hx).symm hxa _ hed
    change |(c*a-σ*R*b)-(c'*a'-σ*Real.sqrt D'*b')| ≤ _
    rw [show (c*a-σ*R*b)-(c'*a'-σ*Real.sqrt D'*b') =
      (c*a-c'*a')-(σ*R*b-σ*Real.sqrt D'*b') by ring]
    exact (abs_sub _ _).trans (by linarith)
  · apply quotient_error_of_margin hh hd' ((eq_div_iff hden.ne').1 hy).symm hya _ hed
    change |(c*b+σ*R*a)-(c'*b'+σ*Real.sqrt D'*a')| ≤ _
    rw [show (c*b+σ*R*a)-(c'*b'+σ*Real.sqrt D'*a') =
      (c*b-c'*b')+(σ*R*a-σ*Real.sqrt D'*a') by ring]
    exact (abs_add_le ..).trans (by linarith)

/-- Polynomial intermediate errors are controlled by the common input error.
The perturbed discriminant is nonnegative when the perturbation budget
does not exhaust the original determinant margin. -/
theorem lineCircle_intermediates_error
    {a b c q x y a' b' c' q' m ε B : ℝ}
    (hline : a*x + b*y = c) (hsphere : x^2 + y^2 = q)
    (hm : 0 < m) (htrans : m ≤ |a*y-b*x|)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (ha' : |a'| ≤ B) (hb' : |b'| ≤ B) (hc' : |c'| ≤ B) (hq' : |q'| ≤ B)
    (hea : |a-a'| ≤ ε) (heb : |b-b'| ≤ ε) (hec : |c-c'| ≤ ε) (heq : |q-q'| ≤ ε)
    (hsmall : (6*B^2+2*B)*ε ≤ m^2) :
    let d := a^2+b^2
    let d' := a'^2+b'^2
    let D := q*d-c^2
    let D' := q'*d'-c'^2
    |d-d'| ≤ 4*B*ε ∧ |D-D'| ≤ (6*B^2+2*B)*ε ∧ 0 ≤ D' := by
  dsimp
  have hA := product_error ha ha' hea hea
  have hB := product_error hb hb' heb heb
  have hC := product_error hc hc' hec hec
  simp only [← pow_two] at hA hB hC
  have hd : |a^2+b^2-(a'^2+b'^2)| ≤ 4*B*ε := by
    rw [show a^2+b^2-(a'^2+b'^2) = (a^2-a'^2)+(b^2-b'^2) by ring]
    exact (abs_add_le ..).trans (by linarith)
  have hdB : |a^2+b^2| ≤ 2*B^2 := by
    rw [abs_of_nonneg (by positivity)]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h₁ h₂
    linarith
  have hD : |q*(a^2+b^2)-c^2-(q'*(a'^2+b'^2)-c'^2)| ≤ (6*B^2+2*B)*ε := by
    have h := product_error hdB hq' hd heq
    rw [show q*(a^2+b^2)-c^2-(q'*(a'^2+b'^2)-c'^2) =
      ((a^2+b^2)*q-(a'^2+b'^2)*q')-(c^2-c'^2) by ring]
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨hd, hD, ?_⟩
  have hexact := lineCircle_discriminant_margin hline hsphere hm.le htrans
  have hdiff := (le_abs_self _).trans (hD.trans hsmall)
  linarith

/-- End-to-end real perturbation of all four line-circle inputs at a common
error radius. The right-hand side is linear in the input error. -/
theorem lineCircle_full_branch_error
    {a b c q x y a' b' c' q' m h ε B S X : ℝ}
    (hline : a*x + b*y = c) (hsphere : x^2 + y^2 = q)
    (hm : 0 < m) (htrans : m ≤ |a*y-b*x|)
    (hh : 0 < h) (hd' : h ≤ a'^2+b'^2)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (ha' : |a'| ≤ B) (hb' : |b'| ≤ B) (hc' : |c'| ≤ B) (hq' : |q'| ≤ B)
    (hS : Real.sqrt (q*(a^2+b^2)-c^2) ≤ S)
    (hxa : |x| ≤ X) (hya : |y| ≤ X)
    (hea : |a-a'| ≤ ε) (heb : |b-b'| ≤ ε) (hec : |c-c'| ≤ ε) (heq : |q-q'| ≤ ε)
    (hsmall : (6*B^2+2*B)*ε ≤ m^2) :
    let d' := a'^2+b'^2
    let D' := q'*d'-c'^2
    let L := (2*B+S+B*((6*B^2+2*B)/m)+X*(4*B))/h
    0 ≤ D' ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      |x-(c'*a'-σ*Real.sqrt D'*b')/d'| ≤ L*ε ∧
      |y-(c'*b'+σ*Real.sqrt D'*a')/d'| ≤ L*ε := by
  dsimp
  obtain ⟨hed, heD, hD⟩ := lineCircle_intermediates_error hline hsphere hm htrans
    ha hb hc ha' hb' hc' hq' hea heb hec heq hsmall
  obtain ⟨σ, hσ, hx, hy⟩ := lineCircle_branch_error hline hsphere hm htrans hh hd'
    hD ha' hb' hc hS hxa hya hea heb hec hed heD
  refine ⟨hD, σ, hσ, ?_, ?_⟩
  · convert hx using 1; ring
  · convert hy using 1; ring

/-- Rational evaluation of the branch numerator and denominator adds only the
error of the supplied rational square-root approximant. This is a numerical
interface; it does not choose an approximant or encode a decoding program. -/
theorem lineCircle_rat_branch_rounding
    (a b c q σ ρ : ℚ) {h B ε : ℝ}
    (hs : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hd : h ≤ (a : ℝ)^2+(b : ℝ)^2)
    (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B)
    (hr : |Real.sqrt ((q : ℝ)*((a : ℝ)^2+(b : ℝ)^2)-(c : ℝ)^2)-(ρ : ℝ)| ≤ ε) :
    let d := a^2+b^2
    let R := Real.sqrt ((q : ℝ)*(d : ℝ)-(c : ℝ)^2)
    |((c*a-σ*ρ*b)/d : ℚ) - ((c : ℝ)*a-σ*R*b)/(d : ℝ)| ≤ B*ε/h ∧
    |((c*b+σ*ρ*a)/d : ℚ) - ((c : ℝ)*b+σ*R*a)/(d : ℝ)| ≤ B*ε/h := by
  push_cast
  let d := (a : ℝ)^2+(b : ℝ)^2
  let R := Real.sqrt ((q : ℝ)*d-(c : ℝ)^2)
  have hp : 0 < d := hh.trans_le hd
  have hs₁ : |(σ : ℝ)| = 1 := by rcases hs with hs | hs <;> simp [hs]
  have he : |(ρ : ℝ)-R| ≤ ε := by rw [abs_sub_comm]; exact hr
  have aux (k : ℝ) (hk : |k| ≤ B) : |(σ : ℝ)*((ρ : ℝ)-R)*k| / d ≤ B*ε/h := by
    rw [abs_mul, abs_mul, hs₁, one_mul, mul_comm _ |k|]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul hk he (abs_nonneg _) ((abs_nonneg _).trans hk)) hp.le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg ((abs_nonneg _).trans hk) ((abs_nonneg _).trans he)) hh hd)
  constructor
  · change |((c : ℝ)*a-σ*ρ*b)/d - ((c : ℝ)*a-σ*R*b)/d| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hp,
      show ((c : ℝ)*a-σ*ρ*b)-((c : ℝ)*a-σ*R*b) =
        -((σ : ℝ)*((ρ : ℝ)-R)*b) by ring, abs_neg]
    exact aux b hb
  · change |((c : ℝ)*b+σ*ρ*a)/d - ((c : ℝ)*b+σ*R*a)/d| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hp,
      show ((c : ℝ)*b+σ*ρ*a)-((c : ℝ)*b+σ*R*a) =
        (σ : ℝ)*((ρ : ℝ)-R)*a by ring]
    exact aux a ha

end Kolmogorov.PointToSet
