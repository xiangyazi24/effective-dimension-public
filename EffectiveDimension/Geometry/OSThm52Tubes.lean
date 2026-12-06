/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSInductionScalesU
import EffectiveDimension.Geometry.OSThmA1SlopeFibreEnergy
import EffectiveDimension.Geometry.OSThmA1Heavy
import EffectiveDimension.Distance.OSSlopeUniform
import EffectiveDimension.Distance.OSKCells

/-!
# Orponen–Shmerkin 2301.10199, proof of Theorem 5.2: tube families and their slope sets

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Theorem 5.2 (text l. 2270–2290 and
l. 2435–2531), and Remark 2.8 / Lemma 2.18 there.

For a family `X` of level-`N` tubes through one square and a coarser level `a ≤ N`:
* `card_image_anc_le_slopes`: `|X|_{2^{-a}} ≤ 7 |σ(X)|_{2^{-a}}` (tubes through one square are
  determined by their slope up to `7` choices of intercept);
* `card_image_anc_le_of_unif`, the upgrade (5.13): if the fibres of `X` over its level-`a`
  ancestors have one size, then `|X| ≤ c |Y|` for `Y ⊆ X` gives `|X|_{2^{-a}} ≤ c |Y|_{2^{-a}}`;
* `slopes_isDeltaSetZ` (Remark 2.8): the slope set of a `(2^{-a}, s, C)`-family of level-`a` tubes
  through one square is a `(2^{-a}, s, 2688 C)`-set;
* `card_bins_le_tubes`: the `π_θ`-bins of squares that all meet tubes of slope index `θ` from a
  family `T` number at most `8 |T_θ|` (last paragraph of the proof).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Ancestors of a family of tubes through one square, against their slope indices. -/
theorem card_image_anc_le_slopes {a N : ℕ} (haN : a ≤ N) {p : ℤ × ℤ} (hp : OSUnitCell N p)
    {X : Finset (ℤ × ℤ)} (hX : ∀ T ∈ X, OSSlopeOK N T ∧ osMeets N p T) :
    (X.image (osAnc a N)).card ≤ 7 * (X.image fun T => T.1 / 2 ^ (N - a)).card := by
  classical
  set Y := X.image (osAnc a N)
  have hY : ∀ U ∈ Y, OSSlopeOK a U ∧ osMeets a (osAnc a N p) U := by
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
    exact ⟨OSSlopeOK_ancestor haN (hX T hT).1, osMeets_ancestor haN (hX T hT).2⟩
  have h7 := card_le_mul_card_image Y 7 fun u _ =>
    card_slopeFibre_le (OSUnitCell_ancestor haN hp) Y hY u
  have him : Y.image Prod.fst = X.image fun T => T.1 / 2 ^ (N - a) := by
    rw [image_image]; refine image_congr fun T _ => ?_
    simp [osAnc_eq]
  rwa [him] at h7

/-- **(5.13)**: with constant fibres, a dense subfamily has comparably many ancestors. -/
theorem card_image_anc_le_of_unif {a N k : ℕ} {X Y : Finset (ℤ × ℤ)}
    (hunif : ∀ V ∈ X.image (osAnc a N), osFib a N X V = 2 ^ k) (hYX : Y ⊆ X) {c : ℝ}
    (hc : (X.card : ℝ) ≤ c * Y.card) :
    ((X.image (osAnc a N)).card : ℝ) ≤ c * (Y.image (osAnc a N)).card := by
  classical
  have hX : X.card = (X.image (osAnc a N)).card * 2 ^ k := card_eq_image_mul_of_constFibre hunif
  have hY : Y.card ≤ (Y.image (osAnc a N)).card * 2 ^ k := by
    rw [card_eq_sum_card_image (osAnc a N) Y]
    calc ∑ V ∈ Y.image (osAnc a N), (Y.filter fun T => osAnc a N T = V).card
        ≤ ∑ _V ∈ Y.image (osAnc a N), 2 ^ k := sum_le_sum fun V hV => by
          rw [← hunif V (image_subset_image hYX hV)]
          exact card_le_card (filter_subset_filter _ hYX)
      _ = _ := by rw [sum_const, smul_eq_mul]
  rcases X.eq_empty_or_nonempty with hX0 | hXne
  · subst hX0; rw [subset_empty.mp hYX]; simp
  have hc0 : 0 ≤ c := by
    by_contra h; push Not at h
    have : c * Y.card ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
    have : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
    linarith
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : ((X.image (osAnc a N)).card : ℝ) * 2 ^ k ≤ c * ((Y.image (osAnc a N)).card * 2 ^ k) := by
    have e : (X.card : ℝ) = (X.image (osAnc a N)).card * 2 ^ k := by rw [hX]; push_cast; ring
    have f : (Y.card : ℝ) ≤ (Y.image (osAnc a N)).card * 2 ^ k := by exact_mod_cast hY
    rw [← e]; exact hc.trans (mul_le_mul_of_nonneg_left f hc0)
  rw [← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 hk

/-- **Remark 2.8**: the slope set of a nonconcentrated family of tubes through one square. -/
theorem slopes_isDeltaSetZ {a : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell a p) {Y : Finset (ℤ × ℤ)}
    (hY : ∀ T ∈ Y, OSSlopeOK a T ∧ osMeets a p T) {s C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hC : 1 ≤ C) (hnc : IsDyadicNonconcentrated a s C Y) :
    IsDeltaSetZ ((2 : ℝ) ^ (-(a : ℝ))) s (6 * (448 * C)) (Y.image Prod.fst) := by
  classical
  refine IsDyadicNonconcentrated.deltaSetZ hs1 ⟨(hnc.1.image _).image _, hs0, by positivity,
    fun m hm Q => ?_⟩
  rw [card_image_of_injective _ osEmb_injective]
  have h7 : Y.card ≤ 7 * (Y.image Prod.fst).card :=
    card_le_mul_card_image Y 7 fun u _ => card_slopeFibre_le hp Y hY u
  have hside : 0 ≤ FrostmanDyadic.side m ^ s :=
    Real.rpow_nonneg (FrostmanDyadic.side_pos m).le _
  by_cases hQ : Q.2 = 0
  · obtain ⟨u, rfl⟩ : ∃ u, Q = osEmb u := ⟨Q.1, by ext <;> simp [osEmb, hQ]⟩
    rw [card_desc_image_osEmb]
    have hsub : (Y.image Prod.fst).filter (fun k => k / 2 ^ (a - m) = u) ⊆
        (Y.filter fun T => T.1 / 2 ^ (a - m) = u).image Prod.fst := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hk1
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hT, hk2⟩)
    have h1 := card_slope_block_le hp hY hs0 hs1 hC hnc hm u
    have h2 : (((Y.image Prod.fst).filter (fun k => k / 2 ^ (a - m) = u)).card : ℝ) ≤
        (Y.filter fun T => T.1 / 2 ^ (a - m) = u).card := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    have h3 : (Y.card : ℝ) ≤ 7 * (Y.image Prod.fst).card := by exact_mod_cast h7
    calc _ ≤ _ := h2
      _ ≤ 64 * C * FrostmanDyadic.side m ^ s * Y.card := h1
      _ ≤ 64 * C * FrostmanDyadic.side m ^ s * (7 * (Y.image Prod.fst).card) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 448 * C * FrostmanDyadic.side m ^ s * (Y.image Prod.fst).card := by ring
  · rw [dyadicDescendants_image_osEmb_eq_empty m a _ hQ, card_empty, Nat.cast_zero]
    positivity

/-- A square meeting a tube of slope index `θ`: `p₂ - θ 2^{-n} p₁` is within `3` of the intercept. -/
theorem osMeets_intercept {n : ℕ} {p U : ℤ × ℤ} (hp : OSUnitCell n p) (hU : OSSlopeOK n U)
    (h : osMeets n p U) :
    (U.2 : ℝ) - 2 < p.2 - U.1 * FrostmanDyadic.side n * p.1 ∧
      (p.2 : ℝ) - U.1 * FrostmanDyadic.side n * p.1 < U.2 + 3 := by
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hY1, hY2⟩ := h
  have hδ := osSide_mul_two_pow n
  have hs := FrostmanDyadic.side_pos n
  obtain ⟨hp0, hp1⟩ := unitCell_real hp
  have haa : |a| ≤ 1 := abs_slope_le_one hU ha1 ha2
  have e1 : |a * (X - p.1)| < 1 := by
    rw [abs_mul]
    have : |X - p.1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |a| * |X - p.1| ≤ 1 * |X - p.1| := mul_le_mul_of_nonneg_right haa (abs_nonneg _)
      _ < 1 := by linarith
  have e2 : 0 ≤ (a - U.1 * FrostmanDyadic.side n) * p.1 := mul_nonneg (by linarith) hp0
  have e3 : (a - U.1 * FrostmanDyadic.side n) * p.1 < 1 := by
    calc (a - U.1 * FrostmanDyadic.side n) * p.1 ≤ FrostmanDyadic.side n * p.1 :=
          mul_le_mul_of_nonneg_right (by linarith) hp0
      _ < FrostmanDyadic.side n * 2 ^ n := mul_lt_mul_of_pos_left (by linarith) hs
      _ = 1 := hδ
  rw [abs_lt] at e1
  have hid : (p.2 : ℝ) - U.1 * FrostmanDyadic.side n * p.1 =
      (p.2 - (a * X + B)) + B + a * (X - p.1) + (a - U.1 * FrostmanDyadic.side n) * p.1 := by ring
  constructor <;> rw [hid] <;> linarith

/-- **The bins of squares meeting tubes of one slope.** If every square of `G` meets a tube of `T`
with slope index `θ`, and `φ` turns `p₂ - θ 2^{-n} p₁` into the `π_l`-coordinate up to a constant
`c`, then the `π_l`-bins of `φ(G)` number at most `8 |T_θ|`. -/
theorem card_bins_le_tubes {n : ℕ} {θ : ℤ} (hθ : OSSlopeOK n (θ, 0)) {G T : Finset (ℤ × ℤ)}
    (hG : ∀ p ∈ G, OSUnitCell n p ∧ ∃ U ∈ T, U.1 = θ ∧ osMeets n p U)
    (φ : ℤ × ℤ → ℤ × ℤ) (l c : ℝ)
    (hφ : ∀ p ∈ G, osPi l ((φ p).1, (φ p).2) = (p.2 : ℝ) - θ * FrostmanDyadic.side n * p.1 + c) :
    (osBins l (G.image φ)).card ≤ 8 * (T.filter fun U => U.1 = θ).card := by
  classical
  have hsub : osBins l (G.image φ) ⊆ (T.filter fun U => U.1 = θ).biUnion
      fun U => Icc (U.2 + ⌊c⌋ - 3) (U.2 + ⌊c⌋ + 4) := by
    intro b hb
    rw [osBins, image_image] at hb
    obtain ⟨p, hpG, rfl⟩ := mem_image.mp hb
    obtain ⟨hpu, U, hUT, hUθ, hm⟩ := hG p hpG
    have hU : OSSlopeOK n U := by rw [show U = (θ, U.2) by ext <;> simp [hUθ]]; exact hθ
    obtain ⟨h1, h2⟩ := osMeets_intercept hpu hU hm
    rw [hUθ] at h1 h2
    have hv := hφ p hpG
    refine mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨hUT, hUθ⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have f1 := Int.floor_le c
      have : ((U.2 + ⌊c⌋ - 3 : ℤ) : ℝ) ≤ osPi l (φ p) := by
        have e : osPi l (φ p) = osPi l ((φ p).1, (φ p).2) := rfl
        rw [e, hv]; push_cast; linarith
      simp only [Function.comp_apply]
      exact Int.le_floor.mpr this
    · have f2 := Int.lt_floor_add_one c
      have : osPi l (φ p) < ((U.2 + ⌊c⌋ + 4 + 1 : ℤ) : ℝ) := by
        have e : osPi l (φ p) = osPi l ((φ p).1, (φ p).2) := rfl
        rw [e, hv]; push_cast; linarith
      simp only [Function.comp_apply]
      have := Int.floor_lt.mpr this
      omega
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  calc ∑ U ∈ T.filter (fun U => U.1 = θ), (Icc (U.2 + ⌊c⌋ - 3) (U.2 + ⌊c⌋ + 4)).card
      = ∑ _U ∈ T.filter (fun U => U.1 = θ), 8 := sum_congr rfl fun U _ => by
        rw [Int.card_Icc]; omega
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

end

end Kolmogorov.PointToSet
