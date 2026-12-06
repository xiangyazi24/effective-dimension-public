/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.CsornyeiStullIncidence
import EffectiveDimension.Projections.DyadicChartTransport
import EffectiveDimension.Projections.IncidenceBoundedCoordinates

/-!
# Incidences in a bounded chart

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 2.1. A rational coordinate
change transports incidence witnesses to the unit chart. Uniform bounds
on cell occupancy control both the loss of distinct cells and the change
in normalized nonconcentration when choosing the new fibres.
-/

namespace Kolmogorov.PointToSet

open Finset FrostmanDyadic
open scoped BigOperators

noncomputable section

private theorem label_slopeOK (k : ℕ) {z : PlanePoint} (hz₀ : -1 ≤ z 0) (hz₁ : z 0 < 1) :
    OSSlopeOK k (label k z) := by
  have hδ := side_pos k
  have hN := osSide_mul_two_pow k
  have he : z 0 / side k = z 0 * 2 ^ k := by
    rw [div_eq_iff hδ.ne', mul_assoc, mul_comm ((2 : ℝ) ^ k), hN, mul_one]
  change -(2 : ℤ)^k ≤ ⌊z 0 / side k⌋ ∧ ⌊z 0 / side k⌋ < (2 : ℤ)^k
  rw [Int.le_floor, Int.floor_lt, he]
  push_cast
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  exact ⟨by simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hz₀ hk.le,
    by simpa only [one_mul] using mul_lt_mul_of_pos_right hz₁ hk⟩

private theorem card_le_image_of_chart_cells {F : PlanePoint → PlanePoint} {k B : ℕ}
    (hback : ∀ q, ∃ U : Finset Index, U.card ≤ B ∧ ∀ p, ChartCellMeets F k p q → p ∈ U)
    (S : Finset Index) (f : Index → Index)
    (hf : ∀ p ∈ S, ChartCellMeets F k p (f p)) :
    S.card ≤ B * (S.image f).card := by
  refine chart_card_le_image S f fun q => ?_
  obtain ⟨U, hU, hcover⟩ := hback q
  refine (card_le_card ?_).trans hU
  intro p hp
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  exact hcover p (he ▸ hf p hp)

private theorem exists_large_cell_fibre (S : Finset Index) (f : Index → Index) {B : ℕ}
    (hS : S.Nonempty) (hB : (S.image f).card ≤ B) :
    ∃ q ∈ S.image f, S.card ≤ B * (S.filter fun p => f p = q).card := by
  let count (q : Index) := (S.filter fun p => f p = q).card
  obtain ⟨q, hq, hmax⟩ := (S.image f).exists_max_image count (hS.image _)
  refine ⟨q, hq, ?_⟩
  calc
    S.card = ∑ z ∈ S.image f, count z := card_eq_sum_card_image f S
    _ ≤ ∑ _z ∈ S.image f, count q := sum_le_sum hmax
    _ = (S.image f).card * count q := by simp
    _ ≤ B * count q := Nat.mul_le_mul_right _ hB

private theorem lineParameters_coordinates (p : PlanePoint) :
    lineParameters (p 0) (p 1) = p := by
  apply WithLp.ofLp_injective
  funext j
  fin_cases j
  · exact lineParameters_zero _ _
  · exact lineParameters_one _ _

private theorem bounded_chart_rebin {u : ℚ} (hu : 0 < u) {R : ℝ}
    (hbox : ∀ p : PlanePoint, (∀ j, |p j| ≤ R) → ∀ j,
      0 ≤ incidencePhysical u p j ∧ incidencePhysical u p j < 1)
    (hslope : ∀ l : PlanePoint, (∀ j, |l j| ≤ R) →
      -1 ≤ incidenceDual u l 0 ∧ incidenceDual u l 0 < 1)
    {B k M : ℕ} (hB : 0 < B)
    (hFwdP : ∀ n p, ∃ U : Finset Index, U.card ≤ B ∧
      ∀ q, ChartCellMeets (incidencePhysical u) n p q → q ∈ U)
    (hInvP : ∀ n q, ∃ U : Finset Index, U.card ≤ B ∧
      ∀ p, ChartCellMeets (incidencePhysical u) n p q → p ∈ U)
    (hFwdT : ∀ n l, ∃ U : Finset Index, U.card ≤ B ∧
      ∀ a, ChartCellMeets (incidenceDual u) n l a → a ∈ U)
    (hInvT : ∀ n a, ∃ U : Finset Index, U.card ≤ B ∧
      ∀ l, ChartCellMeets (incidenceDual u) n l a → l ∈ U)
    {s t C cmin cmax : ℝ} {P : Finset Index} {T : Index → Finset Index}
    (hPbox : IsBoundedDyadicPointFamily k R P)
    (hTbox : ∀ Q ∈ P, IsBoundedDyadicTubeFamily k R (T Q))
    (hPnc : IsDyadicNonconcentrated k t C P)
    (hT : ∀ Q ∈ P, IsDyadicNonconcentrated k s C (T Q) ∧
      cmin * (M : ℝ) ≤ (T Q).card ∧ (T Q).card ≤ cmax * (M : ℝ) ∧
      ∀ L ∈ T Q, DyadicTubeMeetsPointCell k Q L) :
    ∃ P' : Finset Index, ∃ T' : Index → Finset Index,
      IsUnitDyadicIncidence k P' T' ∧
      IsDyadicNonconcentrated k t ((B : ℝ) * C * (B : ℝ)^2) P' ∧
      (∀ q ∈ P', IsDyadicNonconcentrated k s ((B : ℝ) * C * (B : ℝ)^2) (T' q) ∧
        (cmin / (B : ℝ)^2) * (M : ℝ) ≤ (T' q).card ∧
        (T' q).card ≤ cmax * (M : ℝ) ∧
        ∀ a ∈ T' q, DyadicTubeMeetsPointCell k q a) ∧
      (activeDyadicTubes P' T').card ≤ B * (activeDyadicTubes P T).card := by
  classical
  let F := incidencePhysical u
  let G := incidenceDual u
  have hw : ∀ Q ∈ P, ∀ L ∈ T Q, ∃ p l : PlanePoint,
      label k p = Q ∧ label k l = L ∧ p 1 = l 0 * p 0 + l 1 := by
    intro Q hQ L hL
    obtain ⟨a, b, hab, p, hp, hi⟩ := (hT Q hQ).2.2.2 L hL
    exact ⟨p, lineParameters a b, hp, hab, by simpa only [lineParameters_zero, lineParameters_one] using hi⟩
  choose! p l hp hl hinc using hw
  let f (Q L : Index) := label k (F (p Q L))
  let g (Q L : Index) := label k (G (l Q L))
  have hf (Q) (hQ : Q ∈ P) (L) (hL : L ∈ T Q) : ChartCellMeets F k Q (f Q L) :=
    ⟨p Q L, hp Q hQ L hL, rfl⟩
  have hg (Q) (hQ : Q ∈ P) (L) (hL : L ∈ T Q) : ChartCellMeets G k L (g Q L) :=
    ⟨l Q L, hl Q hQ L hL, rfl⟩
  have hbest : ∀ Q ∈ P, ∃ q ∈ (T Q).image (f Q),
      (T Q).card ≤ B * ((T Q).filter fun L => f Q L = q).card := by
    intro Q hQ
    obtain ⟨U, hU, hcover⟩ := hFwdP k Q
    apply exists_large_cell_fibre (T Q) (f Q) (hT Q hQ).1.nonempty
    refine (card_le_card ?_).trans hU
    intro q hq
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hq
    exact hcover _ (hf Q hQ L hL)
  choose! q hq hlarge using hbest
  let S (Q : Index) := (T Q).filter fun L => f Q L = q Q
  have hsub (Q) : S Q ⊆ T Q := filter_subset _ _
  have hS (Q) (hQ : Q ∈ P) : (S Q).Nonempty := by
    obtain ⟨L, hL, hLq⟩ := mem_image.mp (hq Q hQ)
    exact ⟨L, mem_filter.mpr ⟨hL, hLq⟩⟩
  have hqCell (Q) (hQ : Q ∈ P) : ChartCellMeets F k Q (q Q) := by
    obtain ⟨L, hL, hLq⟩ := mem_image.mp (hq Q hQ)
    rw [← hLq]
    exact hf Q hQ L hL
  let P' := P.image q
  have hrep : ∀ z ∈ P', ∃ Q ∈ P, q Q = z := fun _ hz => mem_image.mp hz
  choose! rep hrepP hrepq using hrep
  let T' (z : Index) := (S (rep z)).image (g (rep z))
  have hBreal : 0 < (B : ℝ) := by exact_mod_cast hB
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B from hB)
  have hBratio : (B : ℝ) ≤ (B : ℝ)^2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hB₁ hBreal.le
  have hPsize : (P.card : ℝ) ≤ (B : ℝ)^2 * P'.card := by
    have hnat := card_le_image_of_chart_cells (hInvP k) P q hqCell
    have hc : (P.card : ℝ) ≤ (B : ℝ) * P'.card := by exact_mod_cast hnat
    exact hc.trans (mul_le_mul_of_nonneg_right hBratio (Nat.cast_nonneg _))
  have hTsize (Q) (hQ : Q ∈ P) :
      ((T Q).card : ℝ) ≤ (B : ℝ)^2 * ((S Q).image (g Q)).card := by
    have hnat : (T Q).card ≤ B^2 * ((S Q).image (g Q)).card := by
      calc
        _ ≤ B * (S Q).card := hlarge Q hQ
        _ ≤ B * (B * ((S Q).image (g Q)).card) := Nat.mul_le_mul_left _
          (card_le_image_of_chart_cells (hInvT k) (S Q) (g Q)
            (fun L hL => hg Q hQ L (hsub Q hL)))
        _ = _ := by rw [pow_two, mul_assoc]
    exact_mod_cast hnat
  refine ⟨P', T', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hz
    obtain ⟨w, hw, hqw⟩ := hqCell Q hQ
    rw [← hqw]
    have hb := hPbox Q hQ w hw
    have hb' : ∀ j : Fin 2, |w j| ≤ R := by
      intro j
      fin_cases j
      · exact hb.1
      · exact hb.2
    have h₀ := hbox w hb' 0
    have h₁ := hbox w hb' 1
    exact label_unitCell k ⟨h₀.1, h₀.2, h₁.1, h₁.2⟩
  · intro z hz a ha
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ha
    have hQ := hrepP z hz
    have hL' := hsub _ hL
    have hb := hTbox _ hQ L hL' _ (hl _ hQ L hL')
    have hb' : ∀ j : Fin 2, |l (rep z) L j| ≤ R := by
      intro j
      fin_cases j
      · exact hb.1
      · exact hb.2
    have hbounds := hslope _ hb'
    exact label_slopeOK k hbounds.1 hbounds.2
  · exact chart_nonconcentration_image hInvP hPnc (fun _ h => h) hPnc.nonempty q hqCell
      (sq_nonneg _) hPsize
  · intro z hz
    have hQ := hrepP z hz
    obtain ⟨hnc, hlo, hhi, _⟩ := hT _ hQ
    have hsize := hTsize _ hQ
    refine ⟨chart_nonconcentration_image hInvT hnc (hsub _) (hS _ hQ) (g _)
      (fun L hL => hg _ hQ L (hsub _ hL)) (sq_nonneg _) hsize, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (sq_pos_of_pos hBreal)).mpr (by
        rw [mul_comm _ ((B : ℝ)^2)]
        exact hlo.trans hsize)
    · have hupper : ((T' z).card : ℝ) ≤ ((T (rep z)).card : ℝ) :=
        Nat.cast_le.mpr (card_image_le.trans (card_le_card (hsub _)))
      exact hupper.trans hhi
    · intro a ha
      obtain ⟨L, hL, rfl⟩ := mem_image.mp ha
      obtain ⟨hL', hLq⟩ := mem_filter.mp hL
      have hi := (incidencePhysical_dual_incidence hu.ne' (p (rep z) L) (l (rep z) L)).mpr
        (hinc _ hQ L hL')
      refine ⟨G (l (rep z) L) 0, G (l (rep z) L) 1, ?_, F (p (rep z) L), ?_, hi⟩
      · change label k (lineParameters (G (l (rep z) L) 0) (G (l (rep z) L) 1)) =
          label k (G (l (rep z) L))
        rw [lineParameters_coordinates]
      · change f (rep z) L = z
        exact hLq.trans (hrepq z hz)
  · choose U hcard hcover using hFwdT k
    have hsub' : activeDyadicTubes P' T' ⊆ (activeDyadicTubes P T).biUnion U := by
      intro a ha
      obtain ⟨z, hz, haz⟩ := mem_biUnion.mp ha
      obtain ⟨L, hL, rfl⟩ := mem_image.mp haz
      have hQ := hrepP z hz
      have hL' := hsub _ hL
      exact mem_biUnion.mpr ⟨L, mem_biUnion.mpr ⟨rep z, hQ, hL'⟩, hcover L _ (hg _ hQ L hL')⟩
    calc
      _ ≤ ((activeDyadicTubes P T).biUnion U).card := card_le_card hsub'
      _ ≤ ∑ L ∈ activeDyadicTubes P T, (U L).card := card_biUnion_le
      _ ≤ ∑ _L ∈ activeDyadicTubes P T, B := sum_le_sum fun _ _ => hcard _
      _ = _ := by simp [mul_comm]

/-- The same exponent as in the unit incidence estimate works in every
fixed bounded slope-intercept chart. The resolution threshold may depend
on the coordinate bound and on the fixed comparison constants. -/
theorem csornyeiStull_theorem2_1_bounded (ε s t : ℝ) (hε : 0 < ε)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht₀ : 0 < t) (ht₂ : t ≤ 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ (R cmin cmax D : ℝ), 0 < R → 0 < cmin → cmin ≤ cmax →
      ∃ N : ℕ, ∀ k ≥ N, ∀ (M : ℕ) (P : Finset Index) (T : Index → Finset Index),
      IsBoundedDyadicPointFamily k R P →
      IsDyadicCellNonconcentrated k t (side k ^ (-η)) P →
      (∀ Q ∈ P, IsBoundedDyadicTubeFamily k R (T Q) ∧
        IsDyadicCellNonconcentrated k s (side k ^ (-η)) (T Q) ∧
        cmin * (M : ℝ) ≤ (T Q).card ∧ (T Q).card ≤ cmax * (M : ℝ) ∧
        ∀ L ∈ T Q, DyadicTubeMeetsPointCell k Q L) →
      D * side k ^ (-renWangExponent s t + ε) * (M : ℝ) ≤
        (activeDyadicTubes P T).card := by
  obtain ⟨η, hη, H⟩ := csornyeiStull_incidence_ancestors ε s t hε hs₀ hs₁ ht₀
  refine ⟨η, hη, fun R cmin cmax D hR hcmin hcc => ?_⟩
  obtain ⟨u, hu, Lf, Lfi, Lg, Lgi, hLf, hLfi, hLg, hLgi, hbox, hslope⟩ :=
    incidenceBoundedCoordinates R hR
  obtain ⟨Bp, hBp, hFp, hIp⟩ := chartCellMeets_finite_neighborhoods hLf hLfi
  obtain ⟨Bt, _, hFt, hIt⟩ := chartCellMeets_finite_neighborhoods hLg hLgi
  let B := max Bp Bt
  have hB : 0 < B := hBp.trans_le (le_max_left _ _)
  have hBreal : 0 < (B : ℝ) := by exact_mod_cast hB
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B from hB)
  let C := 9 * (B : ℝ)^3
  have hC : 1 ≤ C := by
    have hb := one_le_pow₀ hB₁ (n := 3)
    dsimp only [C]
    linarith
  have hcmin' : 0 < cmin / (B : ℝ)^2 := div_pos hcmin (sq_pos_of_pos hBreal)
  have hcc' : cmin / (B : ℝ)^2 ≤ cmax :=
    (div_le_self hcmin.le (one_le_pow₀ hB₁)).trans hcc
  obtain ⟨N, hN⟩ := H C (cmin / (B : ℝ)^2) cmax (D * B) hC hcmin' hcc'
  refine ⟨N, fun k hk M P T hPb hP hT => ?_⟩
  have hC₀ : 1 ≤ side k ^ (-η) := by
    rw [side_neg_rpow_eq]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hTa (Q) (hQ : Q ∈ P) :
      IsDyadicNonconcentrated k s (9 * side k ^ (-η)) (T Q) ∧
        cmin * (M : ℝ) ≤ (T Q).card ∧ (T Q).card ≤ cmax * (M : ℝ) ∧
        ∀ L ∈ T Q, DyadicTubeMeetsPointCell k Q L := by
    obtain ⟨_, hball, hrest⟩ := hT Q hQ
    exact ⟨hball.to_ancestor hs₀.le (hs₁.trans (by norm_num)) hC₀, hrest⟩
  obtain ⟨P', T', hunit, hPnc, hTnc, hcard⟩ := bounded_chart_rebin hu hbox hslope hB
    (fun n p => by obtain ⟨U, hU, h⟩ := hFp n p; exact ⟨U, hU.trans (le_max_left _ _), h⟩)
    (fun n q => by obtain ⟨U, hU, h⟩ := hIp n q; exact ⟨U, hU.trans (le_max_left _ _), h⟩)
    (fun n l => by obtain ⟨U, hU, h⟩ := hFt n l; exact ⟨U, hU.trans (le_max_right _ _), h⟩)
    (fun n a => by obtain ⟨U, hU, h⟩ := hIt n a; exact ⟨U, hU.trans (le_max_right _ _), h⟩)
    hPb (fun Q hQ => (hT Q hQ).1) (hP.to_ancestor ht₀.le ht₂ hC₀) hTa
  have hconst : (B : ℝ) * (9 * side k ^ (-η)) * (B : ℝ)^2 = C * side k ^ (-η) := by
    dsimp only [C]
    ring
  rw [hconst] at hPnc hTnc
  have hlarge := hN k hk M P' T' hunit hPnc hTnc
  have hupper : ((activeDyadicTubes P' T').card : ℝ) ≤ B * (activeDyadicTubes P T).card := by
    exact_mod_cast hcard
  apply le_of_mul_le_mul_left _ hBreal
  calc
    _ = (D * B) * side k ^ (-renWangExponent s t + ε) * (M : ℝ) := by ring
    _ ≤ _ := hlarge.trans hupper

end

end Kolmogorov.PointToSet
