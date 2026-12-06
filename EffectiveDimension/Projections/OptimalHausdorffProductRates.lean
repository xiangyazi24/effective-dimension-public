/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalHausdorffClosure

/-!
# Dyadic slopes for optimal Hausdorff oracles of products

Stull, arXiv:2101.11152v2, Lemma 21. Work with strict slack before passing
from lower dimension to dyadic slopes, including when the target dimension
is zero.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal

/-- Dyadic lower slopes on a tail bound the lower effective dimension. -/
theorem lowerDimension_of_precisionDyadic_eventually_ge
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X) (b : ℝ)
    (h : ∀ᶠ r : ℕ in atTop,
      b * (r : ℝ) ≤ (precisionComplexityNat P A x (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal b ≤ (staticPointDimensions P A x).1 := by
  by_contra! hb
  let d := (staticPointDimensions P A x).1
  change d < ENNReal.ofReal b at hb
  have hfin : d ≠ ⊤ := ne_top_of_lt hb
  have hd : ENNReal.ofReal d.toReal = d := ENNReal.ofReal_toReal hfin
  have hbpos : 0 < b := by
    by_contra! hnb
    simp [ENNReal.ofReal_eq_zero.mpr hnb] at hb
  have hdb : d.toReal < b := by
    rw [← hd] at hb
    exact (ENNReal.ofReal_lt_ofReal_iff hbpos).mp hb
  let t := (d.toReal + b) / 2
  have ht0 : 0 < t := by dsimp [t]; linarith [ENNReal.toReal_nonneg (a := d)]
  have hdt : d < ENNReal.ofReal t := by
    rw [← hd]
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr (by dsimp [t]; linarith)
  have htb : t < b := by dsimp [t]; linarith
  have hex := ((precisionDyadic_frequently_le_of_lowerDimension_lt P A x hdt
    ).and_eventually (h.and (eventually_ge_atTop (1 : ℕ)))).exists
  obtain ⟨r, ht, hb', hr⟩ := hex
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.succ_le_iff.mp hr
  exact (not_le_of_gt (mul_lt_mul_of_pos_right htb hr')) (hb'.trans ht)

/-- A dimension witness within positive slack gives a lower slope with twice
that slack, even if this slope is negative. -/
theorem precisionDyadic_eventually_ge_of_lowerDimension_add
    {X : Type*} [MetricSpace X] (P : Presentation X) (A : Set ℕ) (x : X)
    (d e : ℝ) (he : 0 < e)
    (h : ENNReal.ofReal d ≤ (staticPointDimensions P A x).1 + ENNReal.ofReal e) :
    ∀ᶠ r : ℕ in atTop,
      (d - 2 * e) * (r : ℝ) ≤ (precisionComplexityNat P A x (dyadicRadius r) : ℝ) := by
  by_cases hcut : d - 2 * e ≤ 0
  · exact Eventually.of_forall fun r =>
      (mul_nonpos_of_nonpos_of_nonneg hcut (Nat.cast_nonneg r)).trans (Nat.cast_nonneg _)
  have hcut' : 0 ≤ d - 2 * e := (lt_of_not_ge hcut).le
  have hlt : ENNReal.ofReal (d - 2 * e) < (staticPointDimensions P A x).1 := by
    by_contra! hcontra
    have hb := h.trans (add_le_add_left hcontra (ENNReal.ofReal e))
    rw [← ENNReal.ofReal_add hcut' he.le] at hb
    have hstrict : ENNReal.ofReal (d - 2 * e + e) < ENNReal.ofReal d :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact (not_le_of_gt hstrict) hb
  exact eventually_atTop.mpr (pinnedDyadicEventually_of_dimension_gt P A x hlt)

/-- The point-to-set lower bound supplies an approximate Hausdorff witness
under an arbitrary oracle. A nonempty set is needed at zero dimension. -/
theorem exists_hausdorffPoint_with_slack
    {X : Type*} [MetricSpace X] (P : Presentation X) (E : Set X)
    (hne : E.Nonempty) (hfin : dimH E ≠ ⊤) (A : Set ℕ) (e : ℝ) (he : 0 < e) :
    ∃ x ∈ E, dimH E ≤ (staticPointDimensions P A x).1 + ENNReal.ofReal e := by
  let d := (dimH E).toReal
  have hd : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hfin
  by_cases h : d ≤ e
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, (hd ▸ ENNReal.ofReal_le_ofReal h).trans (le_add_left le_rfl)⟩
  have hde : 0 ≤ d - e := by linarith
  have hlt : ENNReal.ofReal (d - e) < dimH E := by
    rw [← hd]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hsup := hlt.trans_le (hausdorffLeSupPointDimension P E A)
  obtain ⟨x, hx'⟩ := lt_iSup_iff.mp hsup
  obtain ⟨hx, hdx⟩ := lt_iSup_iff.mp hx'
  refine ⟨x, hx, ?_⟩
  calc
    dimH E = ENNReal.ofReal (d - e) + ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_add hde he.le, ← hd]
      congr 1
      ring
    _ ≤ _ := add_le_add_left hdx.le _


private theorem ofReal_le_add_of_slack {d t e : ℝ} {z : ℝ≥0∞}
    (he : 0 ≤ e) (hd : d ≤ t + e) (hz : ENNReal.ofReal t ≤ z) :
    ENNReal.ofReal d ≤ z + ENNReal.ofReal e := by
  by_cases ht : 0 ≤ t
  · exact (ENNReal.ofReal_le_ofReal hd).trans (by
      rw [ENNReal.ofReal_add ht he]
      exact add_le_add_left hz _)
  · exact (ENNReal.ofReal_le_ofReal (by linarith : d ≤ e)).trans (le_add_left le_rfl)

open scoped Computability

/-- The point-to-set transfer for Stull's product lemma. Its three dyadic
hypotheses isolate the presentation-specific chain rules: a joint upper bound,
a lower bound using the full second-point oracle, and control of marginal loss
by joint loss. The only regularity hypothesis on the first set is equality
of packing and Hausdorff dimension. -/
theorem exists_optimalHausdorffOracle_product_iff_of_precision
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (PX : Presentation X) (PY : Presentation Y) (PZ : Presentation Z)
    (join : X → Y → Z) (nameY : Y → Set ℕ) (F : Set X) (G : Set Y)
    (hF : F.Nonempty) (hfinF : dimH F ≠ ⊤) (hfinG : dimH G ≠ ⊤)
    (hpack : dimH F = metricPackingDimension F)
    (hH : G.Nonempty → dimH (Set.image2 join F G) = dimH F + dimH G)
    (hupper : ∀ (A : Set ℕ) (x : X) (y : Y) (d : ℝ), 0 < d →
      ∀ᶠ r : ℕ in atTop,
        (precisionComplexityNat PZ A (join x y) (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat PX A x (dyadicRadius r) : ℝ) +
          (precisionComplexityNat PY A y (dyadicRadius r) : ℝ) + d * (r : ℝ))
    (hlower : ∀ (A : Set ℕ) (x : X) (y : Y) (d : ℝ), 0 < d →
      ∀ᶠ r : ℕ in atTop,
        (precisionComplexityNat PY A y (dyadicRadius r) : ℝ) +
          (precisionComplexityNat PX (oracleJoin A (nameY y)) x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat PZ A (join x y) (dyadicRadius r) : ℝ) + d * (r : ℝ))
    (hloss : ∀ (A B : Set ℕ) (x : X) (y : Y) (d : ℝ), 0 < d →
      ∀ᶠ r : ℕ in atTop,
        (precisionComplexityNat PY A y (dyadicRadius r) : ℝ) -
          (precisionComplexityNat PY (oracleJoin A B) y (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat PZ A (join x y) (dyadicRadius r) : ℝ) -
          (precisionComplexityNat PZ (oracleJoin A B) (join x y) (dyadicRadius r) : ℝ) +
          d * (r : ℝ)) :
    (∃ A, OptimalHausdorffOracle PZ (Set.image2 join F G) A) ↔
      ∃ A, OptimalHausdorffOracle PY G A := by
  by_cases hG : G.Nonempty
  swap
  · have hempty : G = ∅ := Set.not_nonempty_iff_eq_empty.mp hG
    subst G
    simp only [Set.image2_empty_right]
    constructor <;> rintro ⟨A,hA⟩ <;> exact
      (not_optimalHausdorffOracle_empty _ A hA).elim
  let E := Set.image2 join F G
  let f := (dimH F).toReal
  let g := (dimH G).toReal
  have hf : ENNReal.ofReal f = dimH F := ENNReal.ofReal_toReal hfinF
  have hg : ENNReal.ofReal g = dimH G := ENNReal.ofReal_toReal hfinG
  have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
  have hg0 : 0 ≤ g := ENNReal.toReal_nonneg
  have he : ENNReal.ofReal (f + g) = dimH E := by
    rw [ENNReal.ofReal_add hf0 hg0, hf, hg, hH hG]
  obtain ⟨AP, hAP⟩ := packingAchievingOracle PX F
  have hbound (A : Set ℕ) (hred : charOracle AP ≤ᵀ charOracle A)
      (x : X) (hx : x ∈ F) (d : ℝ) (hd : 0 < d) :
      ∀ᶠ r : ℕ in atTop, (precisionComplexityNat PX A x (dyadicRadius r) : ℝ) ≤
        (f + d) * (r : ℝ) := by
    apply precisionDyadic_eventually_le_of_upperDimension_lt PX A x
    have hp := packingAchievingOracle_stable PX F AP A hAP hred
    have hi : (staticPointDimensions PX A x).2 ≤
        ⨆ x ∈ F, (staticPointDimensions PX A x).2 :=
      le_iSup_of_le x (le_iSup_of_le (f := fun _ : x ∈ F =>
        (staticPointDimensions PX A x).2) hx le_rfl)
    apply (hi.trans hp).trans_lt
    rw [← hpack, ← hf]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  change (∃ A, OptimalHausdorffOracle PZ E A) ↔ ∃ A, OptimalHausdorffOracle PY G A
  constructor
  · rintro ⟨AE, hAE⟩
    obtain ⟨AG, hAG⟩ := hausdorffAchievingOracle PY G
    let J := oracleJoin AE (oracleJoin AP AG)
    have hPJ : charOracle AP ≤ᵀ charOracle J :=
      (oracle_joins AP AG).trans (oracle_joins_right AE (oracleJoin AP AG))
    have hGJ : charOracle AG ≤ᵀ charOracle J :=
      (oracle_joins_right AP AG).trans (oracle_joins_right AE (oracleJoin AP AG))
    have hJE : OptimalHausdorffOracle PZ E J :=
      optimalHausdorffOracle_join PZ E hAE _
    refine ⟨J, ⟨le_antisymm (hausdorffAchievingOracle_stable PY G AG J hAG hGJ)
      (hausdorffLeSupPointDimension PY G J), ?_⟩⟩
    intro B ε hε
    let d := ε / 10
    have hd : 0 < d := by dsimp [d]; positivity
    let O := oracleJoin J B
    have hPO : charOracle AP ≤ᵀ charOracle O := hPJ.trans (oracle_joins J B)
    obtain ⟨w, hw, hdim, hkeep⟩ := hJE.2 B d hd
    change w ∈ Set.image2 join F G at hw
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    rw [← he] at hdim
    have hs := precisionDyadic_eventually_ge_of_lowerDimension_add PZ O (join x y)
      (f + g) d hd hdim
    have hySlope : ∀ᶠ r : ℕ in atTop,
        (g - 4*d) * (r : ℝ) ≤
          (precisionComplexityNat PY O y (dyadicRadius r) : ℝ) := by
      filter_upwards [hs, hbound O hPO x hx d hd, hupper O x y d hd] with r hr hx' hu
      linarith only [hr, hx', hu]
    refine ⟨y, hy, ?_, ?_⟩
    · rw [← hg]
      exact ofReal_le_add_of_slack hε.le (by dsimp [d]; linarith)
        (lowerDimension_of_precisionDyadic_eventually_ge PY O y (g - 4*d) hySlope)
    · filter_upwards [hkeep, hloss J B x y d hd] with r hr hl
      change (precisionComplexityNat PY J y (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat PY O y (dyadicRadius r) : ℝ) + ε * (r : ℝ)
      have hlin : 2*d*(r : ℝ) ≤ ε * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) (Nat.cast_nonneg _)
      linarith only [hr,hl,hlin]
  · rintro ⟨AG, hAG⟩
    obtain ⟨AE, hAE⟩ := hausdorffAchievingOracle PZ E
    let J := oracleJoin AG (oracleJoin AP AE)
    have hPJ : charOracle AP ≤ᵀ charOracle J :=
      (oracle_joins AP AE).trans (oracle_joins_right AG (oracleJoin AP AE))
    have hEJ : charOracle AE ≤ᵀ charOracle J :=
      (oracle_joins_right AP AE).trans (oracle_joins_right AG (oracleJoin AP AE))
    have hJG : OptimalHausdorffOracle PY G J :=
      optimalHausdorffOracle_join PY G hAG _
    refine ⟨J, ⟨le_antisymm (hausdorffAchievingOracle_stable PZ E AE J hAE hEJ)
      (hausdorffLeSupPointDimension PZ E J), ?_⟩⟩
    intro B ε hε
    let d := ε / 10
    have hd : 0 < d := by dsimp [d]; positivity
    let O := oracleJoin J B
    obtain ⟨y, hy, hdimY, hkeepY⟩ := hJG.2 B d hd
    obtain ⟨x, hx, hdimX⟩ := exists_hausdorffPoint_with_slack PX F hF hfinF
      (oracleJoin O (nameY y)) d hd
    rw [← hf] at hdimX
    rw [← hg] at hdimY
    have hxSlope := precisionDyadic_eventually_ge_of_lowerDimension_add PX
      (oracleJoin O (nameY y)) x f d hd hdimX
    have hySlope := precisionDyadic_eventually_ge_of_lowerDimension_add PY O y g d hd hdimY
    have heSlope : ∀ᶠ r : ℕ in atTop,
        (f + g - 5*d) * (r : ℝ) ≤
          (precisionComplexityNat PZ O (join x y) (dyadicRadius r) : ℝ) := by
      filter_upwards [hxSlope, hySlope, hlower O x y d hd] with r hr hs hl
      linarith only [hr,hs,hl]
    refine ⟨join x y, Set.mem_image2_of_mem hx hy, ?_, ?_⟩
    · rw [← he]
      exact ofReal_le_add_of_slack hε.le (by dsimp [d]; linarith)
        (lowerDimension_of_precisionDyadic_eventually_ge PZ O (join x y) (f+g-5*d) heSlope)
    · filter_upwards [hkeepY, hxSlope, hbound J hPJ x hx d hd,
          hupper J x y d hd, hlower O x y d hd] with r hr hs hx' hu hl
      change (precisionComplexityNat PZ J (join x y) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat PZ O (join x y) (dyadicRadius r) : ℝ) + ε * (r : ℝ)
      have hlin : 6*d*(r : ℝ) ≤ ε * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) (Nat.cast_nonneg _)
      linarith only [hr,hs,hx',hu,hl,hlin]

end Kolmogorov.PointToSet
