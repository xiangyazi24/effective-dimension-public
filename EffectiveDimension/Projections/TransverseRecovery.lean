/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineCircleCoefficientAccuracy
import EffectiveDimension.Projections.RationalLineCircleAccuracy

namespace Kolmogorov.PointToSet

open scoped BigOperators

private theorem unit_coordinate_bound {n : ℕ} (v : Fin n → ℝ)
    (hu : ∑ k, (v k)^2 = 1) (k : Fin n) : |v k| ≤ 1 := by
  have hh := Finset.single_le_sum (f := fun l => (v l)^2)
    (fun l _ => sq_nonneg (v l)) (Finset.mem_univ k)
  rw [hu, ← sq_abs] at hh
  nlinarith [abs_nonneg (v k)]

private theorem sum_products_abs_le {n : ℕ} (K : Finset (Fin n))
    (v e : Fin n → ℝ) (hv : ∀ k ∈ K, |v k| ≤ 1) (he : ∀ k ∈ K, |e k| ≤ 1) :
    |∑ k ∈ K, v k*e k| ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ k ∈ K, |v k*e k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ K, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact (mul_le_mul (hv k hk) (he k hk) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = K.card := by simp
    _ ≤ n := by
      exact_mod_cast (Finset.card_le_card (Finset.subset_univ K)).trans_eq (Fintype.card_fin n)

private theorem transverse_denominator {a a' b' α δ : ℝ}
    (hα : 0 < α) (ha : α ≤ |a|) (herr : |a-a'| ≤ δ) (hδ : δ ≤ α/2) :
    (α/2)^2 ≤ a'^2+b'^2 := by
  have ht : |a| ≤ |a-a'| + |a'| := by
    simpa only [sub_add_cancel] using abs_add_le (a-a') a'
  have hlow : α/2 ≤ |a'| := by linarith
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ α/2) hlow 2
  rw [sq_abs] at hh
  linarith [sq_nonneg b']

private theorem transverse_radical_bound {a b c q x y : ℝ}
    (hline : a*x+b*y=c) (hcircle : x^2+y^2=q)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Real.sqrt (q*(a^2+b^2)-c^2) ≤ 2 := by
  rw [show q*(a^2+b^2)-c^2 = (a*y-b*x)^2 by rw [← hline, ← hcircle]; ring,
    Real.sqrt_sq_eq_abs]
  have h₁ : |a*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h₂ : |b*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hb hx (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (abs_sub _ _).trans (by linarith)

/-- A nonzero-coordinate unit direction admits uniform finite reconstruction
from every orthogonal unit displacement, up to finitely many choices of
indices and the branch bit. The positive tolerance and error multiplier
are chosen before the competing direction and the precision. -/
theorem transverse_recovery_uniform {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ)
    (he : ∀ k, e k ≠ 0) (heu : ∑ k, (e k)^2 = 1) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
      ∀ (v : Fin n → ℝ), (∑ k, (v k)^2) = 1 → (∑ k, v k*e k) = 0 →
      ∃ i j : Fin n, i ≠ j ∧
        ∀ (v' e' : Fin n → ℚ) (δ : ℝ) (r : ℕ), 0 ≤ δ → δ ≤ δ₀ →
          (∀ k, |v k-(v' k : ℝ)| ≤ δ) →
          (∀ k, k ≠ i → k ≠ j → |(e' k : ℝ)| ≤ 1) →
          (∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ δ) →
          ∃ positive : Bool,
            let p := rationalLineCirclePair (rationalLineCircleCoefficients i j v' e') positive r
            |e i-(p.1 : ℝ)| ≤ C*(δ+(2 : ℝ)^(-(r : ℤ))) ∧
            |e j-(p.2 : ℝ)| ≤ C*(δ+(2 : ℝ)^(-(r : ℤ))) := by
  obtain ⟨μ, hμ, _, hchoice⟩ := transverseCoordinates_margin hn e he
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let α := 1 / Real.sqrt (n : ℝ)
  let m := μ / Real.sqrt (n : ℝ)
  let h := (α/2)^2
  let B : ℝ := 2*(n : ℝ)+2
  let F : ℝ := 2*(n : ℝ)+1
  let L := (2*B+2+B*((6*B^2+2*B)/m)+1*(4*B))/h
  let δ₀ := min 1 (min (α/2) (m^2/((6*B^2+2*B)*F)))
  let C := L*F+B/h
  have hα : 0 < α := by dsimp [α]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hδ₀ : 0 < δ₀ := by
    dsimp only [δ₀]
    exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ₀, C, hδ₀, by dsimp only [C]; positivity, ?_⟩
  intro v hvu horth
  obtain ⟨i,j,hij,_,_,hvi,ht⟩ := hchoice v hvu horth
  refine ⟨i,j,hij,?_⟩
  intro v' e' δ r hδ hsmall hv' he' hee
  have hv := unit_coordinate_bound v hvu
  have hE := unit_coordinate_bound e heu
  have hδ1 : δ ≤ 1 := hsmall.trans (min_le_left ..)
  have hδα : δ ≤ α/2 := hsmall.trans ((min_le_right ..).trans (min_le_left ..))
  have hδm : δ ≤ m^2/((6*B^2+2*B)*F) :=
    hsmall.trans ((min_le_right ..).trans (min_le_right ..))
  have hδε : (6*B^2+2*B)*(F*δ) ≤ m^2 := by
    have hp : 0 < (6*B^2+2*B)*F := by positivity
    have H := (le_div_iff₀ hp).1 hδm
    convert H using 1
    ring
  let K := Finset.univ.erase i |>.erase j
  let P := rationalLineCircleCoefficients i j v' e'
  let c := 0-∑ k ∈ K, v k*e k
  let q := 1-∑ k ∈ K, e k*e k
  have key (k : Fin n) (hk : k ∈ K) : k ≠ i ∧ k ≠ j := by
    simpa [K, and_comm] using hk
  have hv'B (k : Fin n) : |(v' k : ℝ)| ≤ 2 := by
    have H := abs_add_le ((v' k : ℝ)-v k) (v k)
    rw [sub_add_cancel, abs_sub_comm] at H
    linarith [hv' k, hv k]
  have hc : |c| ≤ B := by
    dsimp only [c, B]
    rw [zero_sub, abs_neg]
    exact (sum_products_abs_le K v e (fun k _ => hv k) (fun k _ => hE k)).trans
      (by linarith [hnR.le])
  have hvhalf (k : Fin n) : |(v' k : ℝ)/2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hv'B k]
  have hc' : |(P.2.2.1 : ℝ)| ≤ B := by
    have H := sum_products_abs_le K (fun k => (v' k : ℝ)/2) (fun k => (e' k : ℝ))
      (fun k _ => hvhalf k) (fun k hk => he' k (key k hk).1 (key k hk).2)
    have hsum : (∑ k ∈ K, ((v' k : ℝ)/2)*(e' k : ℝ)) =
        (∑ k ∈ K, (v' k : ℝ)*(e' k : ℝ))/2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsum, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at H
    simp only [P, rationalLineCircleCoefficients, zero_sub, Rat.cast_neg,
      Rat.cast_sum, Rat.cast_mul, abs_neg]
    dsimp only [B]
    linarith
  have hq' : |(P.2.2.2 : ℝ)| ≤ B := by
    simp only [P, rationalLineCircleCoefficients, Rat.cast_sub, Rat.cast_one,
      Rat.cast_sum, Rat.cast_mul]
    have H := sum_products_abs_le K (fun k => (e' k : ℝ)) (fun k => (e' k : ℝ))
      (fun k hk => he' k (key k hk).1 (key k hk).2)
      (fun k hk => he' k (key k hk).1 (key k hk).2)
    exact (abs_sub _ _).trans (by rw [abs_one]; dsimp only [B]; linarith)
  obtain ⟨hline,hcircle⟩ := lineCircle_retained_equations i j hij v e horth
    (by simpa only [pow_two] using heu)
  have hr := transverse_radical_bound hline hcircle (hv i) (hv j) (hE i) (hE j)
  have hd := transverse_denominator (b' := (P.2.1 : ℝ)) hα hvi (hv' i) hδα
  have h1B : 1 ≤ B := by dsimp only [B]; linarith
  have h2B : 2 ≤ B := by dsimp only [B]; linarith
  obtain ⟨hae,hbe,hce,hqe⟩ := rationalLineCircleCoefficients_error i j v e v' e'
    hδ hv hv' (fun k _ _ => hE k) he' hee
  obtain ⟨branch,hx,hy⟩ := rationalLineCirclePair_accuracy
    P.1 P.2.1 P.2.2.1 P.2.2.2 r
    hline hcircle hm ht hh hd ((hv i).trans h1B) ((hv j).trans h1B) hc
    ((hv'B i).trans h2B) ((hv'B j).trans h2B) hc' hq' hr (hE i) (hE j)
    hae hbe hce hqe hδε
  have bound : L*(F*δ)+B*(2 : ℝ)^(-(r : ℤ))/h ≤ C*(δ+(2 : ℝ)^(-(r : ℤ))) := by
    dsimp only [C]
    have A : 0 ≤ (B/h)*δ := by positivity
    have B' : 0 ≤ (L*F)*(2 : ℝ)^(-(r : ℤ)) := by positivity
    rw [show B*(2 : ℝ)^(-(r : ℤ))/h = (B/h)*(2 : ℝ)^(-(r : ℤ)) by ring]
    nlinarith only [A,B']
  exact ⟨branch, hx.trans bound, hy.trans bound⟩

/-- `transverse_recovery_uniform` with no hypothesis on the coordinates of
the direction: the tolerance and the error multiplier depend only on `n`
(transverse margin `1/n`), uniformly over the direction and the
displacement. -/
theorem transverse_recovery_uniform_general {n : ℕ} (hn : 0 < n) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
      ∀ (e : Fin n → ℝ), (∑ k, (e k)^2) = 1 → ∀ (v : Fin n → ℝ), (∑ k, (v k)^2) = 1 → (∑ k, v k*e k) = 0 →
      ∃ i j : Fin n, i ≠ j ∧
        ∀ (v' e' : Fin n → ℚ) (δ : ℝ) (r : ℕ), 0 ≤ δ → δ ≤ δ₀ →
          (∀ k, |v k-(v' k : ℝ)| ≤ δ) →
          (∀ k, k ≠ i → k ≠ j → |(e' k : ℝ)| ≤ 1) →
          (∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ δ) →
          ∃ positive : Bool,
            let p := rationalLineCirclePair (rationalLineCircleCoefficients i j v' e') positive r
            |e i-(p.1 : ℝ)| ≤ C*(δ+(2 : ℝ)^(-(r : ℤ))) ∧
            |e j-(p.2 : ℝ)| ≤ C*(δ+(2 : ℝ)^(-(r : ℤ))) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let α := 1 / Real.sqrt (n : ℝ)
  let m := 1 / (n : ℝ)
  let h := (α/2)^2
  let B : ℝ := 2*(n : ℝ)+2
  let F : ℝ := 2*(n : ℝ)+1
  let L := (2*B+2+B*((6*B^2+2*B)/m)+1*(4*B))/h
  let δ₀ := min 1 (min (α/2) (m^2/((6*B^2+2*B)*F)))
  let C := L*F+B/h
  have hα : 0 < α := by dsimp [α]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hδ₀ : 0 < δ₀ := by
    dsimp only [δ₀]
    exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ₀, C, hδ₀, by dsimp only [C]; positivity, ?_⟩
  intro e heu v hvu horth
  obtain ⟨i,j,hij,hvi,ht⟩ :=
    transverseCoordinates_margin_general hn e v heu hvu horth
  refine ⟨i,j,hij,?_⟩
  intro v' e' δ r hδ hsmall hv' he' hee
  have hv := unit_coordinate_bound v hvu
  have hE := unit_coordinate_bound e heu
  have hδ1 : δ ≤ 1 := hsmall.trans (min_le_left ..)
  have hδα : δ ≤ α/2 := hsmall.trans ((min_le_right ..).trans (min_le_left ..))
  have hδm : δ ≤ m^2/((6*B^2+2*B)*F) :=
    hsmall.trans ((min_le_right ..).trans (min_le_right ..))
  have hδε : (6*B^2+2*B)*(F*δ) ≤ m^2 := by
    have hp : 0 < (6*B^2+2*B)*F := by positivity
    have H := (le_div_iff₀ hp).1 hδm
    convert H using 1
    ring
  let K := Finset.univ.erase i |>.erase j
  let P := rationalLineCircleCoefficients i j v' e'
  let c := 0-∑ k ∈ K, v k*e k
  let q := 1-∑ k ∈ K, e k*e k
  have key (k : Fin n) (hk : k ∈ K) : k ≠ i ∧ k ≠ j := by
    simpa [K, and_comm] using hk
  have hv'B (k : Fin n) : |(v' k : ℝ)| ≤ 2 := by
    have H := abs_add_le ((v' k : ℝ)-v k) (v k)
    rw [sub_add_cancel, abs_sub_comm] at H
    linarith [hv' k, hv k]
  have hc : |c| ≤ B := by
    dsimp only [c, B]
    rw [zero_sub, abs_neg]
    exact (sum_products_abs_le K v e (fun k _ => hv k) (fun k _ => hE k)).trans
      (by linarith [hnR.le])
  have hvhalf (k : Fin n) : |(v' k : ℝ)/2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hv'B k]
  have hc' : |(P.2.2.1 : ℝ)| ≤ B := by
    have H := sum_products_abs_le K (fun k => (v' k : ℝ)/2) (fun k => (e' k : ℝ))
      (fun k _ => hvhalf k) (fun k hk => he' k (key k hk).1 (key k hk).2)
    have hsum : (∑ k ∈ K, ((v' k : ℝ)/2)*(e' k : ℝ)) =
        (∑ k ∈ K, (v' k : ℝ)*(e' k : ℝ))/2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsum, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at H
    simp only [P, rationalLineCircleCoefficients, zero_sub, Rat.cast_neg,
      Rat.cast_sum, Rat.cast_mul, abs_neg]
    dsimp only [B]
    linarith
  have hq' : |(P.2.2.2 : ℝ)| ≤ B := by
    simp only [P, rationalLineCircleCoefficients, Rat.cast_sub, Rat.cast_one,
      Rat.cast_sum, Rat.cast_mul]
    have H := sum_products_abs_le K (fun k => (e' k : ℝ)) (fun k => (e' k : ℝ))
      (fun k hk => he' k (key k hk).1 (key k hk).2)
      (fun k hk => he' k (key k hk).1 (key k hk).2)
    exact (abs_sub _ _).trans (by rw [abs_one]; dsimp only [B]; linarith)
  obtain ⟨hline,hcircle⟩ := lineCircle_retained_equations i j hij v e horth
    (by simpa only [pow_two] using heu)
  have hr := transverse_radical_bound hline hcircle (hv i) (hv j) (hE i) (hE j)
  have hd := transverse_denominator (b' := (P.2.1 : ℝ)) hα hvi (hv' i) hδα
  have h1B : 1 ≤ B := by dsimp only [B]; linarith
  have h2B : 2 ≤ B := by dsimp only [B]; linarith
  obtain ⟨hae,hbe,hce,hqe⟩ := rationalLineCircleCoefficients_error i j v e v' e'
    hδ hv hv' (fun k _ _ => hE k) he' hee
  obtain ⟨branch,hx,hy⟩ := rationalLineCirclePair_accuracy
    P.1 P.2.1 P.2.2.1 P.2.2.2 r
    hline hcircle hm ht hh hd ((hv i).trans h1B) ((hv j).trans h1B) hc
    ((hv'B i).trans h2B) ((hv'B j).trans h2B) hc' hq' hr (hE i) (hE j)
    hae hbe hce hqe hδε
  have bound : L*(F*δ)+B*(2 : ℝ)^(-(r : ℤ))/h ≤ C*(δ+(2 : ℝ)^(-(r : ℤ))) := by
    dsimp only [C]
    have A : 0 ≤ (B/h)*δ := by positivity
    have B' : 0 ≤ (L*F)*(2 : ℝ)^(-(r : ℤ)) := by positivity
    rw [show B*(2 : ℝ)^(-(r : ℤ))/h = (B/h)*(2 : ℝ)^(-(r : ℤ)) by ring]
    nlinarith only [A,B']
  exact ⟨branch, hx.trans bound, hy.trans bound⟩


end Kolmogorov.PointToSet
