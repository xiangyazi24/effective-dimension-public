/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryKraftCounting
import EffectiveDimension.Line.Basic

/-!
# A grid point avoiding every low-complexity rational point

Fix a scale `U`, an offset `c0` and a grid exponent `J`, and put `H = U + c0 + J`.
The square grid `Q + 2^(-H) (i, j)` with `i, j < 2^J` has `4^J` points. A rational plane
point with index `q` of conditional complexity `ℓ = K(q | z)` can only be close to few grid
points: if a grid point lies within `2^(-u) + 2^(-H)` of it, with `2 (u - U)` and `2 J` both
larger than `ℓ + C`, then the grid point lies in a square of side about `2^(-U - ℓ/2)`, which
contains at most about `4^(c0 + J) 2^(-ℓ)` grid points. Summing over all indices with the
conditional Kraft inequality shows that, for a constant `C` depending only on `c0`, fewer
than `4^J` grid points are close to such a rational point. Hence some grid point satisfies
the complexity lower bound `min (2 (u - U)) (2 J) ≤ K(q | z) + C` for every rational point
`q` within `2^(-u) + 2^(-H)` of it and every `u ≥ U`.

This is the grid-point selection used for the Fiedler–Stull distance arguments.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped BigOperators

noncomputable section

/-- The grid point `Q + 2^(-H) (i, j)` of the plane. -/
def gridPoint (Q0 Q1 : ℝ) (H i j : ℕ) : PlanePoint :=
  !₂[Q0 + (i : ℝ) * dyadicRadius H, Q1 + (j : ℝ) * dyadicRadius H]

/-- The first coordinate of a grid point. -/
@[simp] theorem gridPoint_zero (Q0 Q1 : ℝ) (H i j : ℕ) :
    gridPoint Q0 Q1 H i j 0 = Q0 + (i : ℝ) * dyadicRadius H := by
  simp [gridPoint]

/-- The second coordinate of a grid point. -/
@[simp] theorem gridPoint_one (Q0 Q1 : ℝ) (H i j : ℕ) :
    gridPoint Q0 Q1 H i j 1 = Q1 + (j : ℝ) * dyadicRadius H := by
  simp [gridPoint]

/-- A coordinate difference of two plane points is at most their distance. -/
theorem abs_planeCoord_sub_le_dist (x y : PlanePoint) (k : Fin 2) :
    |x k - y k| ≤ dist x y := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm]
    using PiLp.norm_apply_le (x - y) k

/-- A finite set of naturals `i` whose points `a + i h` all lie within `r` of `c`, where
`2 r ≤ (D + 2) h`, has at most `D + 2` elements: it fits in an interval of `D + 2`
consecutive naturals. -/
theorem card_le_of_abs_sub_lt (S : Finset ℕ) (a c r h : ℝ) (D : ℕ) (hh : 0 < h)
    (hr : 2 * r ≤ ((D : ℝ) + 2) * h)
    (hS : ∀ i ∈ S, |a + (i : ℝ) * h - c| < r) : S.card ≤ D + 2 := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · simp [hE]
  have hsub : S ⊆ Finset.Icc (S.min' hne) (S.min' hne + (D + 1)) := by
    intro i hi
    have hmi : S.min' hne ≤ i := S.min'_le i hi
    have h1 := abs_lt.mp (hS i hi)
    have h2 := abs_lt.mp (hS _ (S.min'_mem hne))
    have hlt : ((i : ℝ) - (S.min' hne : ℕ)) * h < ((D : ℝ) + 2) * h := by
      have e : ((i : ℝ) - (S.min' hne : ℕ)) * h =
          (a + (i : ℝ) * h - c) - (a + ((S.min' hne : ℕ) : ℝ) * h - c) := by ring
      rw [e]
      linarith [h1.2, h2.1]
    have hlt' : (i : ℝ) - (S.min' hne : ℕ) < (D : ℝ) + 2 :=
      lt_of_mul_lt_mul_right hlt hh.le
    have hlt'' : (i : ℝ) < ((S.min' hne : ℕ) : ℝ) + (D : ℝ) + 2 := by linarith
    have hnat : i < S.min' hne + D + 2 := by exact_mod_cast hlt''
    exact Finset.mem_Icc.mpr ⟨hmi, by omega⟩
  calc S.card ≤ (Finset.Icc (S.min' hne) (S.min' hne + (D + 1))).card :=
        Finset.card_le_card hsub
    _ = D + 2 := by rw [Nat.card_Icc]; omega

open Classical in
/-- The grid pairs `(i, j)` with `i, j < 2^J` at which the rational point with index `q`
violates the complexity bound: some `u ≥ U` has the grid point within
`2^(-u) + 2^(-(U + c0 + J))` of the rational point while
`K(q | z) + C < min (2 (u - U)) (2 J)`. -/
def gridViolations (A : Set ℕ) (z : BitString) (c0 C U J : ℕ) (Q0 Q1 : ℝ) (q : ℕ) :
    Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ J) ×ˢ Finset.range (2 ^ J)).filter fun p =>
    ∃ u : ℕ, U ≤ u ∧
      dist ((euclideanPresentation 2).ι q) (gridPoint Q0 Q1 (U + c0 + J) p.1 p.2) <
          dyadicRadius u + dyadicRadius (U + c0 + J) ∧
      oraclePrefixComplexityNat A (natBits q) z + C < min (2 * (u - U)) (2 * J)

/-- Two dyadic radii at nearby scales: `2^(-U-s) = 2^(c0+J-s) 2^(-(U+c0+J))` when `s ≤ J`. -/
theorem dyadicRadius_eq_pow_mul (U c0 J s : ℕ) (hs : s ≤ J) :
    dyadicRadius (U + s) = (2 : ℝ) ^ (c0 + J - s) * dyadicRadius (U + c0 + J) := by
  have hH : U + c0 + J = (U + s) + (c0 + J - s) := by omega
  have h22 : (2 : ℝ) ^ (c0 + J - s) * (2⁻¹ : ℝ) ^ (c0 + J - s) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hH, dyadicRadius, dyadicRadius, pow_add (2⁻¹ : ℝ) (U + s) (c0 + J - s)]
  linear_combination (-(2⁻¹ : ℝ) ^ (U + s)) * h22

/-- The number of violating grid pairs for one index `q`, weighted by `2^(K(q | z) + C)`,
is at most `18 · 4^(c0 + J)`. -/
theorem card_gridViolations_mul_le (A : Set ℕ) (z : BitString) (c0 C U J : ℕ)
    (Q0 Q1 : ℝ) (q : ℕ) :
    (gridViolations A z c0 C U J Q0 Q1 q).card *
        2 ^ (oraclePrefixComplexityNat A (natBits q) z + C) ≤ 18 * 4 ^ (c0 + J) := by
  classical
  by_cases hJ : oraclePrefixComplexityNat A (natBits q) z + C < 2 * J
  swap
  · have hempty : gridViolations A z c0 C U J Q0 Q1 q = ∅ := by
      rw [gridViolations, Finset.filter_eq_empty_iff]
      rintro p - ⟨u, -, -, hu⟩
      exact hJ (lt_of_lt_of_le hu (min_le_right _ _))
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ,
      oraclePrefixComplexityNat A (natBits q) z + C ≤ 2 * s + 1 ∧
        2 * s ≤ oraclePrefixComplexityNat A (natBits q) z + C :=
    ⟨(oraclePrefixComplexityNat A (natBits q) z + C) / 2, by omega, by omega⟩
  have hsJ : s ≤ J := by omega
  have hr : 2 * (dyadicRadius (U + s + 1) + dyadicRadius (U + c0 + J)) ≤
      (((2 ^ (c0 + J - s) : ℕ) : ℝ) + 2) * dyadicRadius (U + c0 + J) := by
    have e1 : 2 * dyadicRadius (U + s + 1) = dyadicRadius (U + s) := by
      simp only [dyadicRadius]
      rw [pow_succ]
      ring
    have e : 2 * (dyadicRadius (U + s + 1) + dyadicRadius (U + c0 + J)) =
        ((2 : ℝ) ^ (c0 + J - s) + 2) * dyadicRadius (U + c0 + J) := by
      rw [mul_add, e1, dyadicRadius_eq_pow_mul U c0 J s hsJ]
      ring
    push_cast
    exact e.le
  let Sx : Finset ℕ := (Finset.range (2 ^ J)).filter fun i =>
    |Q0 + (i : ℝ) * dyadicRadius (U + c0 + J) - (euclideanPresentation 2).ι q 0| <
      dyadicRadius (U + s + 1) + dyadicRadius (U + c0 + J)
  let Sy : Finset ℕ := (Finset.range (2 ^ J)).filter fun j =>
    |Q1 + (j : ℝ) * dyadicRadius (U + c0 + J) - (euclideanPresentation 2).ι q 1| <
      dyadicRadius (U + s + 1) + dyadicRadius (U + c0 + J)
  have hx : Sx.card ≤ 2 ^ (c0 + J - s) + 2 :=
    card_le_of_abs_sub_lt Sx Q0 _ _ _ _ (dyadicRadius_pos _) hr
      (fun i hi => (Finset.mem_filter.mp hi).2)
  have hy : Sy.card ≤ 2 ^ (c0 + J - s) + 2 :=
    card_le_of_abs_sub_lt Sy Q1 _ _ _ _ (dyadicRadius_pos _) hr
      (fun i hi => (Finset.mem_filter.mp hi).2)
  have hsub : gridViolations A z c0 C U J Q0 Q1 q ⊆ Sx ×ˢ Sy := by
    intro p hp
    rw [gridViolations, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range] at hp
    obtain ⟨⟨hi, hj⟩, u, hu, hd, hlt⟩ := hp
    have hl : oraclePrefixComplexityNat A (natBits q) z + C < 2 * (u - U) :=
      lt_of_lt_of_le hlt (min_le_left _ _)
    have hus : U + s + 1 ≤ u := by omega
    have hrad : dist ((euclideanPresentation 2).ι q) (gridPoint Q0 Q1 (U + c0 + J) p.1 p.2) <
        dyadicRadius (U + s + 1) + dyadicRadius (U + c0 + J) := by
      linarith [dyadicRadius_antitone hus]
    have h0 := abs_planeCoord_sub_le_dist (gridPoint Q0 Q1 (U + c0 + J) p.1 p.2)
      ((euclideanPresentation 2).ι q) 0
    have h1 := abs_planeCoord_sub_le_dist (gridPoint Q0 Q1 (U + c0 + J) p.1 p.2)
      ((euclideanPresentation 2).ι q) 1
    rw [gridPoint_zero, dist_comm] at h0
    rw [gridPoint_one, dist_comm] at h1
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h0.trans_lt hrad⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1.trans_lt hrad⟩⟩
  have hc : (gridViolations A z c0 C U J Q0 Q1 q).card ≤
      (2 ^ (c0 + J - s) + 2) * (2 ^ (c0 + J - s) + 2) :=
    calc (gridViolations A z c0 C U J Q0 Q1 q).card ≤ (Sx ×ˢ Sy).card :=
          Finset.card_le_card hsub
      _ = Sx.card * Sy.card := Finset.card_product _ _
      _ ≤ _ := Nat.mul_le_mul hx hy
  have hD1 : 1 ≤ 2 ^ (c0 + J - s) := Nat.one_le_two_pow
  have h3 : (2 ^ (c0 + J - s) + 2) * (2 ^ (c0 + J - s) + 2) ≤
      9 * (2 ^ (c0 + J - s) * 2 ^ (c0 + J - s)) := by nlinarith
  have h2l : 2 ^ (oraclePrefixComplexityNat A (natBits q) z + C) ≤ 2 * 4 ^ s :=
    calc 2 ^ (oraclePrefixComplexityNat A (natBits q) z + C) ≤ 2 ^ (2 * s + 1) :=
          Nat.pow_le_pow_right (by norm_num) hs1
      _ = 2 * 4 ^ s := by rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl, mul_comm]
  have hsq : 2 ^ (c0 + J - s) * 2 ^ (c0 + J - s) * 4 ^ s = 4 ^ (c0 + J) := by
    rw [← mul_pow, show (2 : ℕ) * 2 = 4 from rfl, ← pow_add,
      Nat.sub_add_cancel (by omega : s ≤ c0 + J)]
  calc (gridViolations A z c0 C U J Q0 Q1 q).card *
        2 ^ (oraclePrefixComplexityNat A (natBits q) z + C)
      ≤ 9 * (2 ^ (c0 + J - s) * 2 ^ (c0 + J - s)) * (2 * 4 ^ s) :=
        Nat.mul_le_mul (hc.trans h3) h2l
    _ = 18 * (2 ^ (c0 + J - s) * 2 ^ (c0 + J - s) * 4 ^ s) := by ring
    _ = 18 * 4 ^ (c0 + J) := by rw [hsq]

/-- The real form of `card_gridViolations_mul_le`: the number of violating grid pairs for
the index `q` is at most `18 · 4^(c0 + J) / 2^C · (1/2)^K(q | z)`. -/
theorem card_gridViolations_le (A : Set ℕ) (z : BitString) (c0 C U J : ℕ)
    (Q0 Q1 : ℝ) (q : ℕ) :
    ((gridViolations A z c0 C U J Q0 Q1 q).card : ℝ) ≤
      18 * (4 : ℝ) ^ (c0 + J) / 2 ^ C *
        ((1 : ℝ) / 2) ^ oraclePrefixComplexityNat A (natBits q) z := by
  have h := card_gridViolations_mul_le A z c0 C U J Q0 Q1 q
  have hR : ((gridViolations A z c0 C U J Q0 Q1 q).card : ℝ) *
      (2 : ℝ) ^ (oraclePrefixComplexityNat A (natBits q) z + C) ≤
        18 * (4 : ℝ) ^ (c0 + J) := by
    exact_mod_cast h
  rw [one_div_pow, div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
  calc ((gridViolations A z c0 C U J Q0 Q1 q).card : ℝ) *
        ((2 : ℝ) ^ C * 2 ^ oraclePrefixComplexityNat A (natBits q) z)
      = ((gridViolations A z c0 C U J Q0 Q1 q).card : ℝ) *
          (2 : ℝ) ^ (oraclePrefixComplexityNat A (natBits q) z + C) := by ring
    _ ≤ 18 * (4 : ℝ) ^ (c0 + J) := hR

/-- Kraft's inequality over a finite set of indices: the weights `(1/2)^K(q | z)` of the
binary codes of distinct naturals sum to at most one. -/
theorem sum_half_pow_natBits_le_one (A : Set ℕ) (z : BitString) (T : Finset ℕ) :
    ∑ q ∈ T, ((1 : ℝ) / 2) ^ oraclePrefixComplexityNat A (natBits q) z ≤ 1 := by
  classical
  have h := oracleConditionalKraft_finset A z (T.image natBits)
  rwa [Finset.sum_image (by intro a _ b _ hab; exact natBits_injective hab)] at h

/-- Some grid point at scale `U + c0 + J` among the `4^J` points `Q + 2^(-(U+c0+J)) (i, j)`,
`i, j < 2^J`, satisfies `min (2 (u - U)) (2 J) ≤ K(q | z) + C` for every rational plane
point with index `q` within `2^(-u) + 2^(-(U+c0+J))` of it and every `u ≥ U`. The constant
`C` depends only on `c0`. -/
theorem exists_kraft_good_grid_point (c0 : ℕ) :
    ∃ C : ℕ, ∀ (A : Set ℕ) (z : BitString) (U J : ℕ) (Q0 Q1 : ℝ),
      ∃ i j : ℕ, i < 2 ^ J ∧ j < 2 ^ J ∧
        ∀ u : ℕ, U ≤ u → ∀ q : ℕ,
          dist ((euclideanPresentation 2).ι q) (gridPoint Q0 Q1 (U + c0 + J) i j) <
              dyadicRadius u + dyadicRadius (U + c0 + J) →
          min (2 * (u - U)) (2 * J) ≤ oraclePrefixComplexityNat A (natBits q) z + C := by
  classical
  refine ⟨2 * c0 + 6, ?_⟩
  intro A z U J Q0 Q1
  by_contra hcon
  push Not at hcon
  have hbad : ∀ p ∈ Finset.range (2 ^ J) ×ˢ Finset.range (2 ^ J),
      ∃ q, p ∈ gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    obtain ⟨u, hu, q, hd, hlt⟩ :=
      hcon p.1 p.2 (Finset.mem_range.mp hp'.1) (Finset.mem_range.mp hp'.2)
    refine ⟨q, ?_⟩
    rw [gridViolations, Finset.mem_filter]
    exact ⟨hp, u, hu, hd, hlt⟩
  choose! f hf using hbad
  let T : Finset ℕ := (Finset.range (2 ^ J) ×ˢ Finset.range (2 ^ J)).image f
  have hcover : Finset.range (2 ^ J) ×ˢ Finset.range (2 ^ J) ⊆
      T.biUnion fun q => gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q := fun p hp =>
    Finset.mem_biUnion.mpr ⟨f p, Finset.mem_image_of_mem f hp, hf p hp⟩
  have h4 : (2 : ℕ) ^ J * 2 ^ J = 4 ^ J := by
    rw [← mul_pow]; norm_num
  have hcard : 4 ^ J ≤ ∑ q ∈ T, (gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q).card :=
    calc 4 ^ J = (Finset.range (2 ^ J) ×ˢ Finset.range (2 ^ J)).card := by
          rw [Finset.card_product, Finset.card_range, h4]
      _ ≤ (T.biUnion fun q => gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q).card :=
          Finset.card_le_card hcover
      _ ≤ _ := Finset.card_biUnion_le
  have hsum : (4 : ℝ) ^ J ≤ 18 * (4 : ℝ) ^ (c0 + J) / 2 ^ (2 * c0 + 6) *
      ∑ q ∈ T, ((1 : ℝ) / 2) ^ oraclePrefixComplexityNat A (natBits q) z :=
    calc (4 : ℝ) ^ J
        ≤ ∑ q ∈ T, ((gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ ∑ q ∈ T, 18 * (4 : ℝ) ^ (c0 + J) / 2 ^ (2 * c0 + 6) *
            ((1 : ℝ) / 2) ^ oraclePrefixComplexityNat A (natBits q) z :=
          Finset.sum_le_sum fun q _ => card_gridViolations_le A z c0 _ U J Q0 Q1 q
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hkraft := sum_half_pow_natBits_le_one A z T
  have hnat : 18 * 4 ^ (c0 + J) < 4 ^ J * 2 ^ (2 * c0 + 6) := by
    have h1 : (2 : ℕ) ^ (2 * c0 + 6) = 64 * 4 ^ c0 := by
      rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl, show (2 : ℕ) ^ 6 = 64 from rfl,
        mul_comm]
    rw [h1, pow_add]
    have hpos : 0 < 4 ^ c0 * 4 ^ J := by positivity
    nlinarith
  have hX : 18 * (4 : ℝ) ^ (c0 + J) / 2 ^ (2 * c0 + 6) < 4 ^ J := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hnat
  have hXnn : 0 ≤ 18 * (4 : ℝ) ^ (c0 + J) / 2 ^ (2 * c0 + 6) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hkraft hXnn
  rw [mul_one] at hmul
  linarith

end

end Kolmogorov.PointToSet
