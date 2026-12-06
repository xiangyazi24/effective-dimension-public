/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullGridKraft

/-!
# Counting the grid points that avoid every low-complexity rational point

Fiedler–Stull (2309.11701), Lemma 28, strict saturation, counting form of
`exists_kraft_good_grid_point`. Among the `4^J` points `Q + 2^(-(U+c0+J)) (i, j)` of the grid, a
point is *good* when every rational plane point `q` close to it satisfies
`min (2 (u - U)) (2 J) ≤ K(q | z) + C`. With `C = 2 c0 + 6` at most `18/64` of the grid points are
bad, so at least `46/64` of them are good. This is the cardinality statement already contained in
the proof of the existence theorem.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov

noncomputable section

/-- A grid pair `(i, j)` is good: it lies in the `2^J × 2^J` grid and every rational plane point
within `2^(-u) + 2^(-(U+c0+J))` of its grid point satisfies the complexity lower bound. -/
def GridGood (A : Set ℕ) (z : BitString) (c0 C U J : ℕ) (Q0 Q1 : ℝ) (p : ℕ × ℕ) : Prop :=
  p.1 < 2 ^ J ∧ p.2 < 2 ^ J ∧
    ∀ u : ℕ, U ≤ u → ∀ q : ℕ,
      dist ((euclideanPresentation 2).ι q) (gridPoint Q0 Q1 (U + c0 + J) p.1 p.2) <
          dyadicRadius u + dyadicRadius (U + c0 + J) →
        min (2 * (u - U)) (2 * J) ≤ oraclePrefixComplexityNat A (natBits q) z + C

open Classical in
/-- The set of good grid pairs. -/
def gridGoodSet (A : Set ℕ) (z : BitString) (c0 C U J : ℕ) (Q0 Q1 : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ J) ×ˢ Finset.range (2 ^ J)).filter (GridGood A z c0 C U J Q0 Q1)

/-- Membership in the set of good grid pairs. -/
theorem mem_gridGoodSet {A : Set ℕ} {z : BitString} {c0 C U J : ℕ} {Q0 Q1 : ℝ} {p : ℕ × ℕ} :
    p ∈ gridGoodSet A z c0 C U J Q0 Q1 ↔ GridGood A z c0 C U J Q0 Q1 p := by
  classical
  unfold gridGoodSet
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨h.1, h.2.1⟩, h⟩

/-- Fiedler–Stull (2309.11701), Lemma 28: at least `46/64` of the `4^J` grid points are good for
the constant `C = 2 c0 + 6`. -/
theorem card_gridGoodSet_ge (A : Set ℕ) (z : BitString) (c0 U J : ℕ) (Q0 Q1 : ℝ) :
    46 * 4 ^ J ≤ 64 * (gridGoodSet A z c0 (2 * c0 + 6) U J Q0 Q1).card := by
  classical
  let G := Finset.range (2 ^ J) ×ˢ Finset.range (2 ^ J)
  let Bad : Finset (ℕ × ℕ) := G.filter fun p => ¬ GridGood A z c0 (2 * c0 + 6) U J Q0 Q1 p
  have hG : G.card = 4 ^ J := by
    have h4 : (2 : ℕ) ^ J * 2 ^ J = 4 ^ J := by
      rw [← mul_pow]; norm_num
    rw [Finset.card_product, Finset.card_range, h4]
  have hsplit : (gridGoodSet A z c0 (2 * c0 + 6) U J Q0 Q1).card + Bad.card = G.card := by
    unfold gridGoodSet
    exact Finset.card_filter_add_card_filter_not (s := G) (fun p =>
      GridGood A z c0 (2 * c0 + 6) U J Q0 Q1 p)
  have hbad : ∀ p ∈ Bad, ∃ q, p ∈ gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpG, hng⟩ := hp
    have hp' := Finset.mem_product.mp hpG
    have hi := Finset.mem_range.mp hp'.1
    have hj := Finset.mem_range.mp hp'.2
    have hex : ∃ u, U ≤ u ∧ ∃ q : ℕ,
        dist ((euclideanPresentation 2).ι q) (gridPoint Q0 Q1 (U + c0 + J) p.1 p.2) <
            dyadicRadius u + dyadicRadius (U + c0 + J) ∧
          oraclePrefixComplexityNat A (natBits q) z + (2 * c0 + 6) <
            min (2 * (u - U)) (2 * J) := by
      by_contra hcon
      apply hng
      refine ⟨hi, hj, fun u hu q hq => ?_⟩
      by_contra hlt
      exact hcon ⟨u, hu, q, hq, Nat.lt_of_not_ge hlt⟩
    obtain ⟨u, hu, q, hq, hlt⟩ := hex
    refine ⟨q, ?_⟩
    rw [gridViolations, Finset.mem_filter]
    exact ⟨hpG, u, hu, hq, hlt⟩
  choose! f hf using hbad
  let T : Finset ℕ := Bad.image f
  have hcover : Bad ⊆ T.biUnion fun q => gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q :=
    fun p hp => Finset.mem_biUnion.mpr ⟨f p, Finset.mem_image_of_mem f hp, hf p hp⟩
  have hcard : Bad.card ≤ ∑ q ∈ T, (gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsum : (Bad.card : ℝ) ≤ 18 * (4 : ℝ) ^ (c0 + J) / 2 ^ (2 * c0 + 6) *
      ∑ q ∈ T, ((1 : ℝ) / 2) ^ oraclePrefixComplexityNat A (natBits q) z :=
    calc (Bad.card : ℝ)
        ≤ ∑ q ∈ T, ((gridViolations A z c0 (2 * c0 + 6) U J Q0 Q1 q).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ ∑ q ∈ T, 18 * (4 : ℝ) ^ (c0 + J) / 2 ^ (2 * c0 + 6) *
            ((1 : ℝ) / 2) ^ oraclePrefixComplexityNat A (natBits q) z :=
          Finset.sum_le_sum fun q _ => card_gridViolations_le A z c0 _ U J Q0 Q1 q
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hkraft := sum_half_pow_natBits_le_one A z T
  have hXnn : 0 ≤ 18 * (4 : ℝ) ^ (c0 + J) / 2 ^ (2 * c0 + 6) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hkraft hXnn
  rw [mul_one] at hmul
  have hX : 18 * (4 : ℝ) ^ (c0 + J) / 2 ^ (2 * c0 + 6) = 18 / 64 * 4 ^ J := by
    have h1 : (2 : ℝ) ^ (2 * c0 + 6) = 64 * 4 ^ c0 := by
      rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
        show (2 : ℝ) ^ 6 = 64 by norm_num, mul_comm]
    rw [h1, pow_add]
    field_simp
  have hreal : (Bad.card : ℝ) ≤ 18 / 64 * 4 ^ J := by
    rw [← hX]; exact hsum.trans hmul
  have hnat : 64 * Bad.card ≤ 18 * 4 ^ J := by
    have : (64 : ℝ) * Bad.card ≤ 18 * 4 ^ J := by linarith
    exact_mod_cast this
  omega

end

end Kolmogorov.PointToSet
