/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialRichFibres

/-!
# One-scale weighted transposition

Csörnyei–Stull, *Improved bounds for radial projections in the plane*
(arXiv:2508.18228), Theorem 5.3. Two finite weight-class selections turn
excess mass in rich reverse fibres into a configuration for the Ren–Wang
incidence estimate.
-/

namespace Kolmogorov.PointToSet

open Finset

/-- At a threshold at least one, a reverse fibre of a subprobability pin
weight carries no bad pairs. -/
theorem radialBadFibreMass_eq_zero_of_one_le {X Y I : Type*} [DecidableEq I]
    (Xs : Finset X) (Ys : Finset Y) (μ : X → ℝ) (ν : Y → ℝ)
    (f : X → Y → ℝ) (label : X → Y → I) {H : ℝ} (hH : 1 ≤ H)
    (hμ : ∀ x ∈ Xs, 0 ≤ μ x) (hμtotal : (∑ x ∈ Xs, μ x) ≤ 1)
    (hf : ∀ x ∈ Xs, ∀ y ∈ Ys, f x y ≤ 1) :
    radialBadFibreMass Xs Ys μ ν f label H = 0 := by
  have hrev (y : Y) (hy : y ∈ Ys) (L : I) : radialReverseFibreMass Xs μ f label y L ≤ 1 := by
    refine le_trans ?_ hμtotal
    unfold radialReverseFibreMass radialLineFibreMass
    refine sum_le_sum fun x hx => ?_
    split_ifs
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf x hx y hy) (hμ x hx)
    · exact hμ x hx
  unfold radialBadFibreMass radialRelationMass
  refine sum_eq_zero fun x _ => sum_eq_zero fun y hy => ?_
  have hn := not_lt_of_ge ((hrev y hy (label x y)).trans hH)
  simp only [hn, ite_false, mul_zero]

/-- The sum of the fine fibre masses inside an ancestor is bounded by the
coarse fibre mass when coarsening agrees on all nonzero entries. -/
theorem radial_line_fibre_sum_le_coarse {X Y : Type*} (Ys : Finset Y)
    (ν : Y → ℝ) (f : X → Y → ℝ) (fine coarse : X → Y → DyadicCellAddress)
    (x : X) (U : Finset DyadicCellAddress) (m k : ℕ) (Q : DyadicCellAddress)
    (hν : ∀ y ∈ Ys, 0 ≤ ν y) (hf : ∀ y ∈ Ys, 0 ≤ f x y)
    (hanc : ∀ y ∈ Ys, f x y ≠ 0 → dyadicAncestor m k (fine x y) = coarse x y) :
    (∑ L ∈ dyadicDescendants m k U Q, radialLineFibreMass Ys ν f fine x L) ≤
      radialLineFibreMass Ys ν f coarse x Q := by
  unfold radialLineFibreMass
  rw [sum_comm]
  refine sum_le_sum fun y hy => ?_
  rw [Finset.sum_ite_eq]
  by_cases hmem : fine x y ∈ dyadicDescendants m k U Q
  · by_cases hzero : f x y = 0
    · simp only [hzero, mul_zero, ite_self, le_refl]
    · have hcoarse : coarse x y = Q := (hanc y hy hzero).symm.trans (mem_filter.mp hmem).2
      simp only [hmem, hcoarse, ite_true, le_refl]
  · simp only [hmem, ite_false]
    split_ifs
    · exact mul_nonneg (hν y hy) (hf y hy)
    · exact le_rfl

/-- The original bad-pair mass at one scale is the sum of the rich line masses
whenever every nonzero entry uses a label in the selected range. -/
theorem radialBadFibreMass_eq_sum_rich_lines {X Y I : Type*} [DecidableEq I]
    (Xs : Finset X) (Ys : Finset Y) (U : Finset I) (μ : X → ℝ) (ν : Y → ℝ)
    (f : X → Y → ℝ) (label : X → Y → I) (H : ℝ)
    (hlabel : ∀ x ∈ Xs, ∀ y ∈ Ys, f x y ≠ 0 → label x y ∈ U) :
    let targets := radialRichLineTargets Xs Ys μ f label H
    radialBadFibreMass Xs Ys μ ν f label H =
      ∑ L ∈ U, ∑ y ∈ targets L, ν y * radialReverseFibreMass Xs μ f label y L := by
  intro targets
  let R := radialReverseFibreMass Xs μ f label
  let g (y : Y) (L : I) (x : X) :=
    if H < R y L then ν y * (if label x y = L then μ x * f x y else 0) else 0
  have hcol (y : Y) (L : I) :
      (∑ x ∈ Xs, g y L x) = if H < R y L then ν y * R y L else 0 := by
    by_cases h : H < R y L
    · simp only [g, h, ite_true]
      unfold R radialReverseFibreMass radialLineFibreMass
      rw [mul_sum]
    · simp only [g, h, ite_false, sum_const_zero]
  have hrow (x : X) (hx : x ∈ Xs) (y : Y) (hy : y ∈ Ys) :
      (∑ L ∈ U, g y L x) =
        (μ x * ν y) * (if H < R y (label x y) then f x y else 0) := by
    calc
      _ = ∑ L ∈ U, if label x y = L then
          (μ x * ν y) * (if H < R y L then f x y else 0) else 0 := by
        refine sum_congr rfl fun L _ => ?_
        by_cases hL : label x y = L <;> by_cases h : H < R y L
        · simp only [g, hL, h, ite_true]; ring
        · simp only [g, hL, h, ite_true, ite_false, mul_zero]
        · simp only [g, hL, h, ite_false, ite_true, mul_zero]
        · simp only [g, hL, h, ite_false]
      _ = if label x y ∈ U then
          (μ x * ν y) * (if H < R y (label x y) then f x y else 0) else 0 :=
        Finset.sum_ite_eq U _ _
      _ = _ := by
        by_cases hL : label x y ∈ U
        · simp only [hL, ite_true]
        · have hz : f x y = 0 := by
            by_contra h
            exact hL (hlabel x hx y hy h)
          simp only [hL, hz, ite_self, mul_zero]
  calc
    radialBadFibreMass Xs Ys μ ν f label H = ∑ x ∈ Xs, ∑ y ∈ Ys, ∑ L ∈ U, g y L x := by
      unfold radialBadFibreMass radialRelationMass
      exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => (hrow x hx y hy).symm
    _ = ∑ L ∈ U, ∑ y ∈ Ys, ∑ x ∈ Xs, g y L x := by
      rw [sum_comm]
      calc
        (∑ y ∈ Ys, ∑ x ∈ Xs, ∑ L ∈ U, g y L x) =
            ∑ y ∈ Ys, ∑ L ∈ U, ∑ x ∈ Xs, g y L x :=
          sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = ∑ L ∈ U, ∑ y ∈ targets L, ν y * R y L := by
      refine sum_congr rfl fun L _ => ?_
      have hcol' := sum_congr rfl (fun y (_ : y ∈ Ys) => hcol y L)
      refine hcol'.trans ?_
      change _ = ∑ y ∈ Ys.filter (fun y => H < R y L), ν y * R y L
      rw [sum_filter]

/-- One-scale bound on the original rich reverse-fibre mass. The two weight-class
selections contribute a factor `N` each. The geometric inputs are the weak-incidence
loss, incidence of positive entries, and the ancestor mass bounds. -/
theorem radial_rich_fibre_mass_le {s t ε : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ (Xs : Finset PlanePoint) (pos : PlanePoint → DyadicCellAddress)
        (U : Finset DyadicCellAddress) (μ : PlanePoint → ℝ)
        (weight lineMass : DyadicCellAddress → ℝ) (F : PlanePoint → DyadicCellAddress → ℝ)
        (N : ℕ) (v relative a A B H loss : ℝ),
      0 < N → 0 < v → 0 < relative → 0 < a → 0 ≤ H → 1 < (2 : ℝ) ^ N * v →
      (∀ x ∈ Xs, 0 ≤ μ x ∧ OSUnitCell k (pos x)) → (∑ x ∈ Xs, μ x) ≤ 1 →
      (∀ L ∈ U, H * weight L ≤ lineMass L ∧ lineMass L ≤ weight L ∧ weight L ≤ 1 ∧
        lineMass L = ∑ x ∈ Xs, μ x * F x L) → (∑ L ∈ U, lineMass L) ≤ 1 →
      (∀ x ∈ Xs, ∀ L ∈ U, 0 ≤ F x L ∧ F x L ≤ weight L) →
      (∀ x ∈ Xs, ∑ L ∈ U, F x L ≤ 1) →
      (∀ x ∈ Xs, ∀ L ∈ U, 0 < F x L → OSSlopeOK k L ∧ osMeets k (pos x) L) →
      (∀ m ≤ k, ∀ Q : DyadicCellAddress,
        (∑ x ∈ Xs.filter (fun x => dyadicAncestor m k (pos x) = Q), μ x) ≤
          A * (FrostmanDyadic.side m) ^ t) →
      (∀ x ∈ Xs, ∀ m ≤ k, ∀ L : DyadicCellAddress,
        (∑ l ∈ dyadicDescendants m k U L, F x l) ≤ B * (FrostmanDyadic.side m) ^ s) →
      (∑ L ∈ U, ∑ x ∈ Xs.filter (fun x => F x L < relative * weight L), μ x * F x L) ≤ loss →
      2 * A ≤ (2 : ℝ) ^ (η * k) * a → 2 * B ≤ (2 : ℝ) ^ (η * k) * relative ^ 2 →
      2 < H * relative * (2 : ℝ) ^ ((renWangExponent s t - ε) * k) →
      (∑ L ∈ U, lineMass L) ≤ (U.card : ℝ) * v + loss +
        (N : ℝ) * (relative + ((Xs.image pos).card : ℝ) * v + (N : ℝ) * a) := by
  obtain ⟨η, hη, k₀, hRW⟩ := radial_rich_fibre_threshold hs hs₁ ht hε
  refine ⟨η, hη, k₀, ?_⟩
  intro k hk Xs pos U μ weight lineMass F N v relative a A B H loss hN hv hrelative ha hH hmax
    hpin hprob hline hlinetotal hF hrow hinc hpoint hFanc hloss hA hB hgain
  classical
  let D : ℝ := ((Xs.image pos).card : ℝ)
  let heavy := U.filter (fun L => v ≤ weight L)
  let col (L : DyadicCellAddress) := ∑ x ∈ Xs.filter (fun x => relative * weight L ≤ F x L), μ x * F x L
  by_contra! hmass
  have hret := radial_retained_rich_line_mass Xs U μ weight lineMass F hv.le
    (fun x hx => (hpin x hx).1) (fun x hx L hL => (hF x hx L hL).1)
    (fun L hL => (hline L hL).2.2.2) (fun L hL => (hline L hL).2.1) hloss
  change (∑ L ∈ U, lineMass L) - (U.card : ℝ) * v - loss ≤ ∑ L ∈ heavy, col L at hret
  have hretgt : (N : ℝ) * (relative + D * v + (N : ℝ) * a) < ∑ L ∈ heavy, col L := by
    linarith only [hmass, hret]
  obtain ⟨C, hC, w, hw, hwbin, hCmass⟩ := exists_radial_dyadic_weight_class heavy weight col hv hN
    (fun L hL => ⟨(mem_filter.mp hL).2, ((hline L (mem_filter.mp hL).1).2.2.1).trans_lt hmax⟩)
  have hCU : C ⊆ U := hC.trans (filter_subset _ _)
  let tubes (x : PlanePoint) := C.filter fun L => relative * weight L ≤ F x L
  let row (x : PlanePoint) := ∑ L ∈ tubes x, F x L
  have hrowmass : (∑ L ∈ C, col L) = ∑ x ∈ Xs, μ x * row x := by
    simp only [col, row, tubes, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun L _ => ?_
    rw [mul_ite, mul_zero]
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hrowgt : relative + D * v + (N : ℝ) * a < ∑ x ∈ Xs, μ x * row x := by
    refine lt_of_mul_lt_mul_left ?_ hNreal.le
    rw [← hrowmass]
    exact hretgt.trans_le hCmass
  let good := Xs.filter fun x => relative ≤ row x
  have hgoodSub : good ⊆ Xs := filter_subset _ _
  have hrow_le (x : PlanePoint) (hx : x ∈ Xs) : row x ≤ 1 := by
    have hsub : tubes x ⊆ U := (filter_subset _ _).trans hCU
    exact (sum_le_sum_of_subset_of_nonneg hsub fun L hL _ => (hF x hx L hL).1).trans (hrow x hx)
  have hgood := radial_good_pin_weight Xs μ row (fun x hx => (hpin x hx).1) hrow_le hprob hrelative.le
  change (∑ x ∈ Xs, μ x * row x) - relative ≤ ∑ x ∈ good, μ x at hgood
  have hgoodTotal : ∑ x ∈ good, μ x ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hgoodSub fun x hx _ => (hpin x hx).1).trans hprob
  obtain ⟨P, hP, p, hp, hpbin, hPmass⟩ := exists_radial_pin_cell_weight_class good μ pos
    (fun x hx => (hpin x (hgoodSub hx)).1) hgoodTotal hv hN hmax
  let pm := radialPinCellWeight good μ pos
  have hgoodCount : ((good.image pos).card : ℝ) ≤ D := by
    change ((good.image pos).card : ℝ) ≤ ((Xs.image pos).card : ℝ)
    exact_mod_cast card_le_card (image_subset_image hgoodSub)
  have hPtotal : a ≤ ∑ q ∈ P, pm q := by
    have hb : (N : ℝ) * a ≤ (N : ℝ) * ∑ q ∈ P, pm q := by
      have hcount := mul_le_mul_of_nonneg_right hgoodCount hv.le
      linarith only [hrowgt, hgood, hPmass, hcount]
    exact le_of_mul_le_mul_left hb hNreal
  have hrep (q : DyadicCellAddress) (hq : q ∈ P) : ∃ x ∈ good, pos x = q :=
    mem_image.mp (hP hq)
  choose! rep hrepG hrepQ using hrep
  have hrepX (q : DyadicCellAddress) (hq : q ∈ P) : rep q ∈ Xs := hgoodSub (hrepG q hq)
  have hline_nonneg (L : DyadicCellAddress) (hL : L ∈ U) : 0 ≤ lineMass L := by
    rw [(hline L hL).2.2.2]
    exact sum_nonneg fun x hx => mul_nonneg (hpin x hx).1 (hF x hx L hL).1
  have hthreshold : H * relative * (2 : ℝ) ^ ((renWangExponent s t - ε) * k) ≤ 2 := by
    refine hRW k hk P C (fun q => tubes (rep q)) pm lineMass (fun q => F (rep q))
      p w a relative A B H hp hw ha hrelative hH ?_ hPtotal ?_ hA ?_ ?_ ?_ hB ?_ ?_
    · intro q hq
      have hunit := (hpin (rep q) (hrepX q hq)).2
      rw [hrepQ q hq] at hunit
      exact ⟨hunit, (hpbin q hq).1, (hpbin q hq).2⟩
    · intro m hm Q
      refine (radial_pin_cell_weight_ancestor_le good μ pos
        (fun x hx => (hpin x (hgoodSub hx)).1) hP m k Q).trans ?_
      refine (sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ => (hpin x (mem_filter.mp hx).1).1).trans
        (hpoint m hm Q)
      intro x hx
      obtain ⟨hxG, hxQ⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hgoodSub hxG, hxQ⟩
    · intro q hq
      exact (mem_filter.mp (hrepG q hq)).2
    · intro q hq L hL
      obtain ⟨hLC, hLmass⟩ := mem_filter.mp hL
      have hLU : L ∈ U := hCU hLC
      have hLower : relative * w ≤ F (rep q) L :=
        (mul_le_mul_of_nonneg_left (hwbin L hLC).1 hrelative.le).trans hLmass
      obtain ⟨hSlope, hMeets⟩ :=
        hinc (rep q) (hrepX q hq) L hLU ((mul_pos hrelative hw).trans_le hLower)
      rw [hrepQ q hq] at hMeets
      exact ⟨hLC, hSlope, hMeets, hLower, ((hF (rep q) (hrepX q hq) L hLU).2).trans (hwbin L hLC).2⟩
    · intro q hq m hm L
      refine (sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ =>
        (hF (rep q) (hrepX q hq) l (mem_filter.mp hl).1).1).trans (hFanc (rep q) (hrepX q hq) m hm L)
      intro l hl
      obtain ⟨hlT, hlL⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hCU (mem_filter.mp hlT).1, hlL⟩
    · intro L hL
      exact (mul_le_mul_of_nonneg_left (hwbin L hL).1 hH).trans (hline L (hCU hL)).1
    · exact (sum_le_sum_of_subset_of_nonneg hCU fun L hL _ => hline_nonneg L hL).trans hlinetotal
  exact (not_lt_of_ge hthreshold) hgain

/-- A weighted relation on normalized pins and targets has small original mass in
reverse fibres above `H` once the point and forward-fibre bounds, the strip-overlap
bound, and the scale inequalities hold. The fibre classes and the common-size
incidence configuration are constructed from the relation. -/
theorem radial_rich_reverse_mass_le {s t ε : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ (Xs Ys : Finset PlanePoint) (U : Finset DyadicCellAddress)
        (μ ν : PlanePoint → ℝ) (f : PlanePoint → PlanePoint → ℝ)
        (label : PlanePoint → PlanePoint → DyadicCellAddress)
        (inside : DyadicCellAddress → Finset PlanePoint) (N : ℕ) (v relative a A B H O : ℝ),
      0 < N → 0 < v → 0 < relative → 0 < a → 0 ≤ H → 1 < (2 : ℝ) ^ N * v →
      (∀ x ∈ Xs, 0 ≤ μ x ∧ OSUnitCell k (dyadicPointLabel k x)) → (∑ x ∈ Xs, μ x) ≤ 1 →
      (∀ y ∈ Ys, 0 ≤ ν y) → (∑ y ∈ Ys, ν y) ≤ 1 →
      (∀ x ∈ Xs, ∀ y ∈ Ys, 0 ≤ f x y ∧ f x y ≤ 1) →
      (∀ L ∈ U, inside L ⊆ Xs) →
      (∀ x ∈ Xs, ∀ y ∈ Ys, 0 < f x y →
        x ∈ inside (label x y) ∧ OSSlopeOK k (label x y) ∧
          osMeets k (dyadicPointLabel k x) (label x y)) →
      (∀ m ≤ k, ∀ Q : DyadicCellAddress,
        (∑ x ∈ Xs.filter (fun x => dyadicAncestor m k (dyadicPointLabel k x) = Q), μ x) ≤
          A * (FrostmanDyadic.side m) ^ t) →
      (∀ x ∈ Xs, ∀ m ≤ k, ∀ L : DyadicCellAddress,
        (∑ l ∈ dyadicDescendants m k U L, radialLineFibreMass Ys ν f label x l) ≤
          B * (FrostmanDyadic.side m) ^ s) →
      2 * A ≤ (2 : ℝ) ^ (η * k) * a → 2 * B ≤ (2 : ℝ) ^ (η * k) * relative ^ 2 →
      2 < H * relative * (2 : ℝ) ^ ((renWangExponent s t - ε) * k) →
      let targets := radialRichLineTargets Xs Ys μ f label H
      (∑ L ∈ U, (∑ x ∈ inside L, μ x) * ∑ y ∈ targets L, ν y) ≤ O →
      (∑ L ∈ U, ∑ y ∈ targets L, ν y * radialLineFibreMass Xs μ
        (fun y x => f x y) (fun y x => label x y) y L) ≤
        (U.card : ℝ) * v + relative * O +
          (N : ℝ) * (relative + ((Xs.image (dyadicPointLabel k)).card : ℝ) * v + (N : ℝ) * a) := by
  obtain ⟨η, hη, k₀, hRW⟩ := radial_rich_fibre_mass_le hs hs₁ ht hε
  refine ⟨η, hη, k₀, ?_⟩
  intro k hk Xs Ys U μ ν f label inside N v relative a A B H O hN hv hrelative ha hH hmax
    hpin hμtotal hν hνtotal hf hinside hinc hpoint hforward hA hB hgain targets hoverlap
  let weight (L : DyadicCellAddress) := ∑ y ∈ targets L, ν y
  let F (x : PlanePoint) (L : DyadicCellAddress) := radialLineFibreMass (targets L) ν f label x L
  let W (L : DyadicCellAddress) := ∑ y ∈ targets L, ν y * radialLineFibreMass Xs μ
    (fun y x => f x y) (fun y x => label x y) y L
  have hμ (x : PlanePoint) (hx : x ∈ Xs) : 0 ≤ μ x := (hpin x hx).1
  have htargets (L : DyadicCellAddress) : targets L ⊆ Ys := filter_subset _ _
  obtain ⟨hline, hrow, htotal⟩ := radial_rich_line_mass_balance Xs Ys U μ ν f label H hμ hν
    hμtotal hνtotal (fun x hx y hy => (hf x hx y hy).2)
  have hweight₀ (L : DyadicCellAddress) : 0 ≤ weight L :=
    sum_nonneg fun y hy => hν y (htargets L hy)
  have hweight₁ (L : DyadicCellAddress) : weight L ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (htargets L) fun y hy _ => hν y hy).trans hνtotal
  have hF₀ (x : PlanePoint) (hx : x ∈ Xs) (L : DyadicCellAddress) : 0 ≤ F x L := by
    unfold F radialLineFibreMass
    refine sum_nonneg fun y hy => ?_
    split_ifs
    · exact mul_nonneg (hν y (htargets L hy)) (hf x hx y (htargets L hy)).1
    · exact le_rfl
  have hFW (x : PlanePoint) (hx : x ∈ Xs) (L : DyadicCellAddress) : F x L ≤ weight L := by
    unfold F weight radialLineFibreMass
    refine sum_le_sum fun y hy => ?_
    have hyY := htargets L hy
    split_ifs
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf x hx y hyY).2 (hν y hyY)
    · exact hν y hyY
  have hFfull (x : PlanePoint) (hx : x ∈ Xs) (L : DyadicCellAddress) :
      F x L ≤ radialLineFibreMass Ys ν f label x L := by
    unfold F radialLineFibreMass
    refine sum_le_sum_of_subset_of_nonneg (htargets L) fun y hy _ => ?_
    split_ifs
    · exact mul_nonneg (hν y hy) (hf x hx y hy).1
    · exact le_rfl
  have hFpos (x : PlanePoint) (hx : x ∈ Xs) (L : DyadicCellAddress) (h : 0 < F x L) :
      ∃ y ∈ targets L, label x y = L ∧ 0 < f x y := by
    by_contra hout
    have hzero : F x L ≤ 0 := by
      unfold F radialLineFibreMass
      calc
        _ ≤ ∑ _y ∈ targets L, (0 : ℝ) := by
          refine sum_le_sum fun y hy => ?_
          split_ifs with hlabel
          · have hfy : f x y ≤ 0 := le_of_not_gt fun hyf => hout ⟨y, hy, hlabel, hyf⟩
            simpa only [mul_zero] using mul_le_mul_of_nonneg_left hfy (hν y (htargets L hy))
          · exact le_rfl
        _ = 0 := sum_const_zero
    exact (not_le_of_gt h) hzero
  have hFinc (x : PlanePoint) (hx : x ∈ Xs) (L : DyadicCellAddress) (h : 0 < F x L) :
      x ∈ inside L ∧ OSSlopeOK k L ∧ osMeets k (dyadicPointLabel k x) L := by
    obtain ⟨y, hy, hlabel, hyf⟩ := hFpos x hx L h
    simpa only [hlabel] using hinc x hx y (htargets L hy) hyf
  have hFzero (L : DyadicCellAddress) (_ : L ∈ U) (x : PlanePoint) (hx : x ∈ Xs)
      (hout : x ∉ inside L) : F x L = 0 :=
    le_antisymm (le_of_not_gt fun h => hout (hFinc x hx L h).1) (hF₀ x hx L)
  have hloss := radial_low_fibre_mass_le Xs U inside μ weight F hrelative.le hμ
    (fun L _ => hweight₀ L) hinside hFzero hoverlap
  refine hRW k hk Xs (dyadicPointLabel k) U μ weight W F N v relative a A B H (relative * O)
    hN hv hrelative ha hH hmax hpin hμtotal ?_ htotal ?_ hrow ?_ hpoint ?_ hloss hA hB hgain
  · intro L _
    exact ⟨(hline L).1, (hline L).2.1, hweight₁ L, (hline L).2.2⟩
  · intro x hx L _
    exact ⟨hF₀ x hx L, hFW x hx L⟩
  · intro x hx L _ hpos
    exact (hFinc x hx L hpos).2
  · intro x hx m hm L
    exact (sum_le_sum fun l _ => hFfull x hx l).trans (hforward x hx m hm L)

end Kolmogorov.PointToSet
