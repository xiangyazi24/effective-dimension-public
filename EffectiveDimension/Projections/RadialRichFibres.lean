/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialFibreDeletion
import EffectiveDimension.Projections.RenWangFromThm61
import EffectiveDimension.Distance.RWThm61OS
import EffectiveDimension.Geometry.OSSmallSubset
import EffectiveDimension.Projections.CsornyeiStullEndpoints

/-!
# Rich line fibres at a fixed dyadic scale

Csörnyei–Stull, *Improved bounds for radial projections in the plane*
(arXiv:2508.18228), Theorem 5.3. Pin weights in one weight class and
retained incidences in one rich line class give a dyadic configuration for
Ren–Wang's Theorem 4.1. The original line masses bound the union of the
selected tube families.
-/

namespace Kolmogorov.PointToSet

open Finset

/-- Targets whose reverse fibre at a line label exceeds a fixed threshold. -/
noncomputable def radialRichLineTargets {X Y I : Type*} [DecidableEq I]
    (Xs : Finset X) (Ys : Finset Y) (μ : X → ℝ) (f : X → Y → ℝ)
    (label : X → Y → I) (H : ℝ) (L : I) : Finset Y :=
  Ys.filter fun y => H < radialLineFibreMass Xs μ (fun y x => f x y)
    (fun y x => label x y) y L

/-- Original reverse-fibre masses and retained forward-fibre masses count the same
weighted pairs. Each rich line pays its target weight times the richness threshold,
and the line labels partition the pairs. Csörnyei–Stull, Theorem 5.3. -/
theorem radial_rich_line_mass_balance {X Y I : Type*} [DecidableEq I]
    (Xs : Finset X) (Ys : Finset Y) (U : Finset I) (μ : X → ℝ) (ν : Y → ℝ)
    (f : X → Y → ℝ) (label : X → Y → I) (H : ℝ)
    (hμ : ∀ x ∈ Xs, 0 ≤ μ x) (hν : ∀ y ∈ Ys, 0 ≤ ν y)
    (hμtotal : ∑ x ∈ Xs, μ x ≤ 1) (hνtotal : ∑ y ∈ Ys, ν y ≤ 1)
    (hf : ∀ x ∈ Xs, ∀ y ∈ Ys, f x y ≤ 1) :
    let reverse (y : Y) (L : I) := radialLineFibreMass Xs μ
      (fun y x => f x y) (fun y x => label x y) y L
    let targets := radialRichLineTargets Xs Ys μ f label H
    let weight (L : I) := ∑ y ∈ targets L, ν y
    let forward (x : X) (L : I) := radialLineFibreMass (targets L) ν f label x L
    let lineMass (L : I) := ∑ y ∈ targets L, ν y * reverse y L
    (∀ L, H * weight L ≤ lineMass L ∧ lineMass L ≤ weight L ∧
      lineMass L = ∑ x ∈ Xs, μ x * forward x L) ∧
      (∀ x ∈ Xs, ∑ L ∈ U, forward x L ≤ 1) ∧ (∑ L ∈ U, lineMass L) ≤ 1 := by
  intro reverse targets weight forward lineMass
  have htargets (L : I) : targets L ⊆ Ys := Finset.filter_subset _ _
  have hrev (y : Y) (hy : y ∈ Ys) (L : I) : reverse y L ≤ 1 := by
    refine le_trans ?_ hμtotal
    unfold reverse radialLineFibreMass
    refine sum_le_sum fun x hx => ?_
    split_ifs
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf x hx y hy) (hμ x hx)
    · exact hμ x hx
  have hswap (L : I) : lineMass L = ∑ x ∈ Xs, μ x * forward x L := by
    simp only [lineMass, reverse, forward, radialLineFibreMass, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have hforward (x : X) (hx : x ∈ Xs) (L : I) :
      forward x L ≤ ∑ y ∈ Ys, if label x y = L then ν y else 0 := by
    calc
      _ ≤ ∑ y ∈ targets L, if label x y = L then ν y else 0 := by
        unfold forward radialLineFibreMass
        refine sum_le_sum fun y hy => ?_
        split_ifs
        · simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hf x hx y (htargets L hy)) (hν y (htargets L hy))
        · exact le_rfl
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (htargets L) fun y hy _ => ?_
        split_ifs
        · exact hν y hy
        · exact le_rfl
  have hrow (x : X) (hx : x ∈ Xs) : ∑ L ∈ U, forward x L ≤ 1 := by
    calc
      _ ≤ ∑ L ∈ U, ∑ y ∈ Ys, if label x y = L then ν y else 0 :=
        sum_le_sum fun L _ => hforward x hx L
      _ = ∑ y ∈ Ys, ∑ L ∈ U, if label x y = L then ν y else 0 := sum_comm
      _ ≤ ∑ y ∈ Ys, ν y := by
        refine sum_le_sum fun y hy => ?_
        rw [Finset.sum_ite_eq]
        split_ifs
        · exact le_rfl
        · exact hν y hy
      _ ≤ 1 := hνtotal
  refine ⟨?_, hrow, ?_⟩
  · intro L
    refine ⟨?_, ?_, hswap L⟩
    · calc
        H * weight L = ∑ y ∈ targets L, ν y * H := by
          unfold weight
          rw [← sum_mul, mul_comm H]
        _ ≤ lineMass L := by
          refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hν y (htargets L hy))
          have hry : H < reverse y L := (Finset.mem_filter.mp hy).2
          exact hry.le
    · refine sum_le_sum fun y hy => ?_
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hrev y (htargets L hy) L) (hν y (htargets L hy))
  · calc
      (∑ L ∈ U, lineMass L) = ∑ L ∈ U, ∑ x ∈ Xs, μ x * forward x L :=
        sum_congr rfl fun L _ => hswap L
      _ = ∑ x ∈ Xs, ∑ L ∈ U, μ x * forward x L := sum_comm
      _ = ∑ x ∈ Xs, μ x * (∑ L ∈ U, forward x L) := by simp only [mul_sum]
      _ ≤ ∑ x ∈ Xs, μ x := by
        refine sum_le_sum fun x hx => ?_
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrow x hx) (hμ x hx)
      _ ≤ 1 := hμtotal

/-- The mass of incidences below a relative fibre threshold is bounded by the
weighted overlap of the supporting strips. Csörnyei–Stull, Theorem 5.3. -/
theorem radial_low_fibre_mass_le {X I : Type*} (Xs : Finset X) (U : Finset I)
    (inside : I → Finset X) (μ : X → ℝ) (weight : I → ℝ) (fibre : X → I → ℝ)
    {relative O : ℝ} (hrelative : 0 ≤ relative) (hμ : ∀ x ∈ Xs, 0 ≤ μ x)
    (hw : ∀ L ∈ U, 0 ≤ weight L) (hsub : ∀ L ∈ U, inside L ⊆ Xs)
    (hzero : ∀ L ∈ U, ∀ x ∈ Xs, x ∉ inside L → fibre x L = 0)
    (hoverlap : (∑ L ∈ U, (∑ x ∈ inside L, μ x) * weight L) ≤ O) :
    (∑ L ∈ U, ∑ x ∈ Xs.filter (fun x => fibre x L < relative * weight L), μ x * fibre x L) ≤
      relative * O := by
  classical
  let low (L : I) := Xs.filter fun x => fibre x L < relative * weight L
  have hline (L : I) (hL : L ∈ U) :
      (∑ x ∈ low L, μ x * fibre x L) ≤ relative * ((∑ x ∈ inside L, μ x) * weight L) := by
    have hrestricted : (∑ x ∈ low L ∩ inside L, μ x * fibre x L) =
        ∑ x ∈ low L, μ x * fibre x L := by
      refine sum_subset inter_subset_left ?_
      intro x hx hxnot
      have hout : x ∉ inside L := fun hi => hxnot (mem_inter.mpr ⟨hx, hi⟩)
      rw [hzero L hL x (mem_filter.mp hx).1 hout, mul_zero]
    calc
      _ = ∑ x ∈ low L ∩ inside L, μ x * fibre x L := hrestricted.symm
      _ ≤ ∑ x ∈ low L ∩ inside L, μ x * (relative * weight L) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hxS, hxlow⟩ := mem_filter.mp (mem_inter.mp hx).1
        exact mul_le_mul_of_nonneg_left hxlow.le (hμ x hxS)
      _ ≤ ∑ x ∈ inside L, μ x * (relative * weight L) :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun x hx _ =>
          mul_nonneg (hμ x (hsub L hL hx)) (mul_nonneg hrelative (hw L hL))
      _ = _ := by rw [← sum_mul]; ring
  calc
    _ ≤ ∑ L ∈ U, relative * ((∑ x ∈ inside L, μ x) * weight L) := sum_le_sum hline
    _ = relative * ∑ L ∈ U, (∑ x ∈ inside L, μ x) * weight L := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hoverlap hrelative

/-- Discard light line columns and weak incidences in the remaining columns. The
loss is bounded by the number of candidate lines times the column threshold,
plus the total mass of weak incidences. Csörnyei–Stull, Theorem 5.3. -/
theorem radial_retained_rich_line_mass {X I : Type*} (Xs : Finset X) (U : Finset I)
    (μ : X → ℝ) (weight lineMass : I → ℝ) (fibre : X → I → ℝ)
    {relative v loss : ℝ} (hv : 0 ≤ v)
    (hμ : ∀ x ∈ Xs, 0 ≤ μ x) (hfibre : ∀ x ∈ Xs, ∀ L ∈ U, 0 ≤ fibre x L)
    (hline : ∀ L ∈ U, lineMass L = ∑ x ∈ Xs, μ x * fibre x L)
    (hweight : ∀ L ∈ U, lineMass L ≤ weight L)
    (hlow : (∑ L ∈ U, ∑ x ∈ Xs.filter (fun x => fibre x L < relative * weight L), μ x * fibre x L) ≤
      loss) :
    (∑ L ∈ U, lineMass L) - (U.card : ℝ) * v - loss ≤
      ∑ L ∈ U.filter (fun L => v ≤ weight L),
        ∑ x ∈ Xs.filter (fun x => relative * weight L ≤ fibre x L), μ x * fibre x L := by
  classical
  let heavy : I → Prop := fun L => v ≤ weight L
  let strong (L : I) : X → Prop := fun x => relative * weight L ≤ fibre x L
  let bad (L : I) : ℝ := ∑ x ∈ Xs.filter (fun x => ¬ strong L x), μ x * fibre x L
  have hsplit := sum_filter_add_sum_filter_not U heavy lineMass
  have hlight : (∑ L ∈ U.filter (fun L => ¬ heavy L), lineMass L) ≤ (U.card : ℝ) * v := by
    calc
      _ ≤ ∑ _L ∈ U.filter (fun L => ¬ heavy L), v := by
        refine sum_le_sum fun L hL => ?_
        obtain ⟨hLU, hLv⟩ := mem_filter.mp hL
        exact (hweight L hLU).trans (not_le.mp hLv).le
      _ = ((U.filter (fun L => ¬ heavy L)).card : ℝ) * v := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card (filter_subset (fun L => ¬ heavy L) U)) hv
  have hbad : (∑ L ∈ U.filter heavy, bad L) ≤ loss := by
    have hmono : (∑ L ∈ U.filter heavy, bad L) ≤ ∑ L ∈ U, bad L := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun L hL _ => ?_
      exact sum_nonneg fun x hx =>
        mul_nonneg (hμ x (mem_filter.mp hx).1) (hfibre x (mem_filter.mp hx).1 L hL)
    refine hmono.trans ?_
    simpa only [bad, strong, not_le] using hlow
  have hstrong :
      (∑ L ∈ U.filter heavy, ∑ x ∈ Xs.filter (strong L), μ x * fibre x L) +
          (∑ L ∈ U.filter heavy, bad L) = ∑ L ∈ U.filter heavy, lineMass L := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun L hL => ?_
    exact (sum_filter_add_sum_filter_not Xs (strong L) (fun x => μ x * fibre x L)).trans
      (hline L (mem_filter.mp hL).1).symm
  change _ ≤ ∑ L ∈ U.filter heavy, ∑ x ∈ Xs.filter (strong L), μ x * fibre x L
  linarith only [hsplit, hlight, hbad, hstrong]

private theorem exists_dyadic_weight_index {x w : ℝ} (hlo : w ≤ x) {N : ℕ}
    (hhi : x < (2 : ℝ) ^ N * w) :
    ∃ j < N, (2 : ℝ) ^ j * w ≤ x ∧ x < (2 : ℝ) ^ (j + 1) * w := by
  induction N with
  | zero =>
    simp only [pow_zero, one_mul] at hhi
    exact ((not_lt_of_ge hlo) hhi).elim
  | succ N ih =>
    by_cases h : x < (2 : ℝ) ^ N * w
    · obtain ⟨j, hj, hjlo, hjhi⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hjlo, hjhi⟩
    · exact ⟨N, Nat.lt_succ_self N, le_of_not_gt h, hhi⟩

/-- Some weight class retains at least a `1/N` share of the contribution. The function used
to measure contributions can differ from the function used to assign classes, as it does
for the rich line masses in Csörnyei–Stull, Theorem 5.3. -/
theorem exists_radial_dyadic_weight_class {ι : Type*} (S : Finset ι)
    (weight contribution : ι → ℝ) {w : ℝ} (hw : 0 < w) {N : ℕ} (hN : 0 < N)
    (hrange : ∀ x ∈ S, w ≤ weight x ∧ weight x < (2 : ℝ) ^ N * w) :
    ∃ C ⊆ S, ∃ v : ℝ, 0 < v ∧ (∀ x ∈ C, v ≤ weight x ∧ weight x ≤ 2 * v) ∧
      (∑ x ∈ S, contribution x) ≤ (N : ℝ) * ∑ x ∈ C, contribution x := by
  classical
  have hbetween (x : ι) (hx : x ∈ S) :
      ∃ j < N, (2 : ℝ) ^ j * w ≤ weight x ∧ weight x < (2 : ℝ) ^ (j + 1) * w :=
    exists_dyadic_weight_index (hrange x hx).1 (hrange x hx).2
  choose! bin hbin using hbetween
  let classes (j : ℕ) := S.filter fun x => bin x = j
  have hmaps : ∀ x ∈ S, bin x ∈ range N := fun x hx => mem_range.mpr (hbin x hx).1
  have hsum : ∑ j ∈ range N, ∑ x ∈ classes j, contribution x = ∑ x ∈ S, contribution x :=
    sum_fiberwise_of_maps_to hmaps contribution
  let total : ℝ := ∑ x ∈ S, contribution x
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hconst : (∑ _j ∈ range N, total / (N : ℝ)) = total := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hN.ne')
    (f := fun _ => total / (N : ℝ)) (g := fun j => ∑ x ∈ classes j, contribution x)
    (hconst.trans hsum.symm).le
  refine ⟨classes j, filter_subset _ _, (2 : ℝ) ^ j * w, by positivity, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxS, hxj⟩ := mem_filter.mp hx
    have h := (hbin x hxS).2
    rw [hxj, pow_succ] at h
    refine ⟨h.1, h.2.le.trans_eq ?_⟩
    ring
  · exact ((div_le_iff₀ hNreal).mp hj).trans_eq (mul_comm _ _)

/-- Under a subprobability pin weight, the pins whose row mass is at least `relative` carry
pin weight at least the total retained incidence mass minus `relative`. -/
theorem radial_good_pin_weight {ι : Type*} (S : Finset ι) (pinMass rowMass : ι → ℝ)
    (hpin : ∀ x ∈ S, 0 ≤ pinMass x) (hrow : ∀ x ∈ S, rowMass x ≤ 1)
    (hprob : (∑ x ∈ S, pinMass x) ≤ 1) {relative : ℝ} (hrelative : 0 ≤ relative) :
    (∑ x ∈ S, pinMass x * rowMass x) - relative ≤
      ∑ x ∈ S.filter (fun x => relative ≤ rowMass x), pinMass x := by
  classical
  let good : ι → Prop := fun x => relative ≤ rowMass x
  have hgood : (∑ x ∈ S.filter good, pinMass x * rowMass x) ≤
      ∑ x ∈ S.filter good, pinMass x := by
    apply sum_le_sum
    intro x hx
    have hxS := (mem_filter.mp hx).1
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrow x hxS) (hpin x hxS)
  have hbad : (∑ x ∈ S.filter (fun x => ¬ good x), pinMass x * rowMass x) ≤ relative := by
    calc
      _ ≤ ∑ x ∈ S.filter (fun x => ¬ good x), pinMass x * relative := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxS, hxrelative⟩ := mem_filter.mp hx
        exact mul_le_mul_of_nonneg_left (not_le.mp hxrelative).le (hpin x hxS)
      _ = (∑ x ∈ S.filter (fun x => ¬ good x), pinMass x) * relative := by rw [sum_mul]
      _ ≤ 1 * relative := mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hpin x hx).trans hprob) hrelative
      _ = relative := one_mul _
  have hsplit := sum_filter_add_sum_filter_not S good (fun x => pinMass x * rowMass x)
  change (∑ x ∈ S, pinMass x * rowMass x) - relative ≤ ∑ x ∈ S.filter good, pinMass x
  linarith only [hgood, hbad, hsplit]

/-- Aggregate the weights of good pins in a single point cell. -/
noncomputable def radialPinCellWeight {X : Type*} (Xs : Finset X) (μ : X → ℝ)
    (pos : X → DyadicCellAddress) (Q : DyadicCellAddress) : ℝ :=
  ∑ x ∈ Xs.filter (fun x => pos x = Q), μ x

/-- One class of occupied point cells retains the total pin weight, minus the light-cell
loss, divided by the number of classes. Each selected cell has a pin in `Xs`. -/
theorem exists_radial_pin_cell_weight_class {X : Type*} (Xs : Finset X) (μ : X → ℝ)
    (pos : X → DyadicCellAddress) (hμ : ∀ x ∈ Xs, 0 ≤ μ x) (hprob : ∑ x ∈ Xs, μ x ≤ 1)
    {v : ℝ} (hv : 0 < v) {N : ℕ} (hN : 0 < N) (hmax : 1 < (2 : ℝ) ^ N * v) :
    ∃ P ⊆ Xs.image pos, ∃ p : ℝ, 0 < p ∧
      (∀ Q ∈ P, p ≤ radialPinCellWeight Xs μ pos Q ∧ radialPinCellWeight Xs μ pos Q ≤ 2 * p) ∧
      (∑ x ∈ Xs, μ x) - ((Xs.image pos).card : ℝ) * v ≤
        (N : ℝ) * ∑ Q ∈ P, radialPinCellWeight Xs μ pos Q := by
  let W := radialPinCellWeight Xs μ pos
  let occupied := Xs.image pos
  let above : DyadicCellAddress → Prop := fun Q => v ≤ W Q
  let heavy := occupied.filter above
  have htotal : (∑ Q ∈ occupied, W Q) = ∑ x ∈ Xs, μ x :=
    sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem pos hx) μ
  have hsplit := sum_filter_add_sum_filter_not occupied above W
  have hlight : (∑ Q ∈ occupied.filter (fun Q => ¬ above Q), W Q) ≤ (occupied.card : ℝ) * v := by
    calc
      _ ≤ ∑ _Q ∈ occupied.filter (fun Q => ¬ above Q), v :=
        sum_le_sum fun Q hQ => (not_le.mp (mem_filter.mp hQ).2).le
      _ = ((occupied.filter (fun Q => ¬ above Q)).card : ℝ) * v := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card (filter_subset (fun Q => ¬ above Q) occupied)) hv.le
  have hW (Q : DyadicCellAddress) : W Q ≤ 1 := by
    unfold W radialPinCellWeight
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hμ x hx).trans hprob
  obtain ⟨P, hP, p, hp, hpbin, hmass⟩ := exists_radial_dyadic_weight_class heavy W W hv hN
    (fun Q hQ => ⟨(mem_filter.mp hQ).2, (hW Q).trans_lt hmax⟩)
  refine ⟨P, hP.trans (filter_subset _ _), p, hp, hpbin, ?_⟩
  change (∑ x ∈ Xs, μ x) - (occupied.card : ℝ) * v ≤ (N : ℝ) * ∑ Q ∈ P, W Q
  linarith only [htotal, hsplit, hlight, hmass]

/-- The aggregate pin weights on selected descendants are bounded by the weight of all
good pins with point label in their common ancestor. -/
theorem radial_pin_cell_weight_ancestor_le {X : Type*} (Xs : Finset X) (μ : X → ℝ)
    (pos : X → DyadicCellAddress) (hμ : ∀ x ∈ Xs, 0 ≤ μ x)
    {P : Finset DyadicCellAddress} (hP : P ⊆ Xs.image pos)
    (m k : ℕ) (Q : DyadicCellAddress) :
    (∑ q ∈ dyadicDescendants m k P Q, radialPinCellWeight Xs μ pos q) ≤
      ∑ x ∈ Xs.filter (fun x => dyadicAncestor m k (pos x) = Q), μ x := by
  let W := radialPinCellWeight Xs μ pos
  let points := Xs.filter (fun x => dyadicAncestor m k (pos x) = Q)
  let cells := dyadicDescendants m k (Xs.image pos) Q
  have hsub : dyadicDescendants m k P Q ⊆ cells := by
    intro q hq
    obtain ⟨hqP, hqQ⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hP hqP, hqQ⟩
  have hmaps : ∀ x ∈ points, pos x ∈ cells := by
    intro x hx
    obtain ⟨hxS, hxQ⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem pos hxS, hxQ⟩
  have hcover : (∑ q ∈ cells, W q) = ∑ x ∈ points, μ x := by
    rw [← sum_fiberwise_of_maps_to hmaps μ]
    refine sum_congr rfl fun q hq => ?_
    have hqQ := (mem_filter.mp hq).2
    have heq : Xs.filter (fun x => pos x = q) = points.filter (fun x => pos x = q) := by
      ext x
      simp only [points, mem_filter]
      constructor
      · rintro ⟨hx, hpos⟩
        exact ⟨⟨hx, by rwa [hpos]⟩, hpos⟩
      · exact fun h => ⟨h.1.1, h.2⟩
    unfold W radialPinCellWeight
    rw [heq]
  have hmono : (∑ q ∈ dyadicDescendants m k P Q, W q) ≤ ∑ q ∈ cells, W q := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_
    exact sum_nonneg fun x hx => hμ x (mem_filter.mp hx).1
  exact hmono.trans hcover.le

private theorem card_mul_le_sum_of_weight_lower_bound {ι : Type*} (S : Finset ι)
    (weight : ι → ℝ) {a : ℝ} (h : ∀ i ∈ S, a ≤ weight i) :
    (S.card : ℝ) * a ≤ ∑ i ∈ S, weight i := by
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum h : (∑ _i ∈ S, a) ≤ ∑ i ∈ S, weight i)

private theorem sum_le_card_mul_of_weight_upper_bound {ι : Type*} (S : Finset ι)
    (weight : ι → ℝ) {a : ℝ} (h : ∀ i ∈ S, weight i ≤ a) :
    (∑ i ∈ S, weight i) ≤ (S.card : ℝ) * a := by
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum h : (∑ i ∈ S, weight i) ≤ ∑ _i ∈ S, a)

private theorem dyadicNonconcentrated_of_weight {k : ℕ} {s C A lo : ℝ}
    {S : Finset DyadicCellAddress} (hS : S.Nonempty) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hlo : 0 < lo) (weight : DyadicCellAddress → ℝ)
    (hlower : ∀ i ∈ S, lo ≤ weight i)
    (hanc : ∀ m ≤ k, ∀ Q : DyadicCellAddress,
      (∑ i ∈ dyadicDescendants m k S Q, weight i) ≤ A * (FrostmanDyadic.side m) ^ s)
    (hcomp : A ≤ C * lo * (S.card : ℝ)) :
    IsDyadicNonconcentrated k s C S := by
  refine ⟨hS, hs, hC, fun m hm Q => le_of_mul_le_mul_right ?_ hlo⟩
  calc
    ((dyadicDescendants m k S Q).card : ℝ) * lo ≤
        ∑ i ∈ dyadicDescendants m k S Q, weight i :=
      card_mul_le_sum_of_weight_lower_bound _ _ fun i hi =>
        hlower i (Finset.mem_filter.mp hi).1
    _ ≤ A * (FrostmanDyadic.side m) ^ s := hanc m hm Q
    _ ≤ (C * lo * (S.card : ℝ)) * (FrostmanDyadic.side m) ^ s :=
      mul_le_mul_of_nonneg_right hcomp (Real.rpow_nonneg (FrostmanDyadic.side_pos m).le _)
    _ = (C * (FrostmanDyadic.side m) ^ s * (S.card : ℝ)) * lo := by ring

/-- In a fixed rich line class, trim the admissible line cells of each selected pin to a
common cardinality. The Ren–Wang lower bound and the original rich line masses bound
the reverse-fibre threshold `H`. Csörnyei–Stull, Theorem 5.3. -/
theorem radial_rich_fibre_threshold {s t ε : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ (P U : Finset DyadicCellAddress)
        (T : DyadicCellAddress → Finset DyadicCellAddress)
        (pinMass lineMass : DyadicCellAddress → ℝ)
        (fibreMass : DyadicCellAddress → DyadicCellAddress → ℝ)
        (p w a relative A B H : ℝ),
      0 < p → 0 < w → 0 < a → 0 < relative → 0 ≤ H →
      (∀ q ∈ P, OSUnitCell k q ∧ p ≤ pinMass q ∧ pinMass q ≤ 2 * p) →
      a ≤ (∑ q ∈ P, pinMass q) →
      (∀ m ≤ k, ∀ Q : DyadicCellAddress,
        (∑ q ∈ dyadicDescendants m k P Q, pinMass q) ≤ A * (FrostmanDyadic.side m) ^ t) →
      2 * A ≤ (2 : ℝ) ^ (η * k) * a →
      (∀ q ∈ P, relative ≤ (∑ L ∈ T q, fibreMass q L)) →
      (∀ q ∈ P, ∀ L ∈ T q,
        L ∈ U ∧ OSSlopeOK k L ∧ osMeets k q L ∧
          relative * w ≤ fibreMass q L ∧ fibreMass q L ≤ 2 * w) →
      (∀ q ∈ P, ∀ m ≤ k, ∀ L : DyadicCellAddress,
        (∑ l ∈ dyadicDescendants m k (T q) L, fibreMass q l) ≤
          B * (FrostmanDyadic.side m) ^ s) →
      2 * B ≤ (2 : ℝ) ^ (η * k) * relative ^ 2 →
      (∀ L ∈ U, H * w ≤ lineMass L) → (∑ L ∈ U, lineMass L) ≤ 1 →
      H * relative * (2 : ℝ) ^ ((renWangExponent s t - ε) * k) ≤ 2 := by
  obtain ⟨η, hη, k₀, hRW⟩ := rw_thm_41_os hs.le hs₁ ht
    (fun e he => rw_thm_61 hs hs₁ he) hε
  refine ⟨η, hη, k₀, ?_⟩
  intro k hk P U T pinMass lineMass fibreMass p w a relative A B H hp hw ha hrelative hH
    hPmass hPtotal hPanc hAscale hFtotal hFmass hFanc hBscale hUrich hUtotal
  let C : ℝ := (2 : ℝ) ^ (η * k)
  have hC : 0 < C := by unfold C; positivity
  have hP : P.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, sum_empty] at hPtotal
    exact (not_le.mpr ha) hPtotal
  have hPcount : a ≤ (P.card : ℝ) * (2 * p) := hPtotal.trans
    (sum_le_card_mul_of_weight_upper_bound P pinMass fun q hq => (hPmass q hq).2.2)
  have hA : A ≤ C * p * (P.card : ℝ) := by
    have h : 2 * A ≤ 2 * (C * p * (P.card : ℝ)) := calc
      _ ≤ C * a := hAscale
      _ ≤ C * ((P.card : ℝ) * (2 * p)) := mul_le_mul_of_nonneg_left hPcount hC.le
      _ = _ := by ring
    linarith only [h]
  have hPnc : IsDyadicNonconcentrated k t C P :=
    dyadicNonconcentrated_of_weight hP ht hC.le hp pinMass
      (fun q hq => (hPmass q hq).2.1) hPanc hA
  let M : ℕ := ⌈relative / (2 * w)⌉₊
  have hw₂ : 0 < 2 * w := by positivity
  have hrelativediv : 0 < relative / (2 * w) := div_pos hrelative hw₂
  have hM : 0 < M := Nat.ceil_pos.mpr hrelativediv
  have hMbound : relative ≤ (M : ℝ) * (2 * w) := (div_le_iff₀ hw₂).mp (Nat.le_ceil _)
  have hB : B ≤ C * (relative * w) * (M : ℝ) := by
    have h : 2 * B ≤ 2 * (C * (relative * w) * (M : ℝ)) := calc
      _ ≤ C * relative ^ 2 := hBscale
      _ = (C * relative) * relative := by ring
      _ ≤ (C * relative) * ((M : ℝ) * (2 * w)) :=
        mul_le_mul_of_nonneg_left hMbound (mul_nonneg hC.le hrelative.le)
      _ = _ := by ring
    linarith only [h]
  let Tf (q : DyadicCellAddress) := trimTo (T q) M
  have hsub (q : DyadicCellAddress) : Tf q ⊆ T q := trimTo_subset _ _
  have hcard (q : DyadicCellAddress) (hq : q ∈ P) : (Tf q).card = M := by
    have hcount : relative ≤ ((T q).card : ℝ) * (2 * w) := (hFtotal q hq).trans
      (sum_le_card_mul_of_weight_upper_bound (T q) (fibreMass q) fun L hL =>
        (hFmass q hq L hL).2.2.2.2)
    have hM' : M ≤ (T q).card := Nat.ceil_le.mpr ((div_le_iff₀ hw₂).mpr hcount)
    exact (card_trimTo _ _).trans (min_eq_left hM')
  have hTnc (q : DyadicCellAddress) (hq : q ∈ P) :
      IsDyadicNonconcentrated k s C (Tf q) := by
    have hne : (Tf q).Nonempty := Finset.card_pos.mp (by rwa [hcard q hq])
    refine dyadicNonconcentrated_of_weight (A := B) hne hs.le hC.le (mul_pos hrelative hw)
      (fibreMass q) (fun L hL => (hFmass q hq L (hsub q hL)).2.2.2.1) ?_ ?_
    · intro m hm L
      have hdesc : dyadicDescendants m k (Tf q) L ⊆ dyadicDescendants m k (T q) L := by
        intro l hl
        obtain ⟨hlT, hlL⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨hsub q hlT, hlL⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hdesc fun l hl _ => ?_).trans
        (hFanc q hq m hm L)
      exact (mul_pos hrelative hw).le.trans (hFmass q hq l (Finset.mem_filter.mp hl).1).2.2.2.1
    · rwa [hcard q hq]
  have hUnion : (M : ℝ) * (2 : ℝ) ^ ((renWangExponent s t - ε) * k) ≤
      ((P.biUnion Tf).card : ℝ) :=
    hRW k hk P Tf M (fun q hq => (hPmass q hq).1) hPnc fun q hq =>
      ⟨hTnc q hq, hcard q hq, fun L hL =>
        ⟨(hFmass q hq L (hsub q hL)).2.1, (hFmass q hq L (hsub q hL)).2.2.1⟩⟩
  have hUnionU : ((P.biUnion Tf).card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr fun q hq L hL =>
      (hFmass q hq L (hsub q hL)).1)
  have hRich : (U.card : ℝ) * (H * w) ≤ 1 :=
    (card_mul_le_sum_of_weight_lower_bound U lineMass hUrich).trans hUtotal
  let g : ℝ := (2 : ℝ) ^ ((renWangExponent s t - ε) * k)
  have hg : 0 ≤ g := by unfold g; positivity
  have hbound : (M : ℝ) * g * (H * w) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hUnion.trans hUnionU) (mul_nonneg hH hw.le)).trans hRich
  calc
    H * relative * g ≤ H * ((M : ℝ) * (2 * w)) * g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMbound hH) hg
    _ = 2 * ((M : ℝ) * g * (H * w)) := by ring
    _ ≤ 2 := by linarith only [hbound]

end Kolmogorov.PointToSet
