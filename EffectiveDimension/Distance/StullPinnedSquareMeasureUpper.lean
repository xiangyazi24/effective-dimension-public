/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareFibres
import Mathlib.Data.Fintype.Prod

/-!
# Hausdorff covers of the binary parameter fibers

Stull, arXiv:2207.12501v2, Lemma 30. Counting free digits gives
the critical finite Hausdorff mass bound and nullity of all lower
parameter cuts.
-/

namespace Kolmogorov.PointToSet

open Classical Filter Kolmogorov MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private def freePositions (z : CantorSeq) (r : ℕ) : Finset ℕ :=
  pinnedSquareFreePositions (pinnedSquareTarget z) r

private abbrev squarePrefixCoverIndex {ι : Type} (Z : ι → CantorSeq) (r : ℕ) :=
  Σ q : ι, (Fin r → Bool) × (↥(freePositions (Z q) r) → Bool)

private def squarePrefixCoverCenter {ι : Type} (Z : ι → CantorSeq) (r : ℕ)
    (a : squarePrefixCoverIndex Z r) : PlanePoint :=
  pinnedSquareFibrePoint (Z a.1)
    (fun i => if hi : i < r then a.2.1 ⟨i, hi⟩ else false)
    (fun i => if hi : i ∈ freePositions (Z a.1) r then a.2.2 ⟨i, hi⟩ else false)

private theorem squarePrefixCoverCenter_near {ι : Type} (Z : ι → CantorSeq) (r : ℕ)
    {p u v : CantorSeq} (q : ι) (hq : ∀ i < Nat.sqrt r, p i = Z q i) :
    ∃ a : squarePrefixCoverIndex Z r,
      dist (pinnedSquareFibrePoint p u v) (squarePrefixCoverCenter Z r a) ≤
        2 * dyadicRadius r := by
  let a : squarePrefixCoverIndex Z r :=
    ⟨q, fun i => u i, fun i => v i⟩
  refine ⟨a, pinnedSquareFibrePoint_dist_le_of_coordinate_prefix r ?_ ?_⟩
  · intro i hi
    simp [a, hi]
  · intro i hi
    have hz := pinnedSquareFibreDigits_eq_of_prefix hq
      (u := v) (v := v) (fun _ _ => rfl) i hi
    rw [hz]
    by_cases hs : pinnedSquareDigit (i+1)
    · simp [pinnedSquareFibreDigits, a, hs]
    · by_cases ht : pinnedSquareFreeCount (pinnedSquareTarget (Z q)) i <
          pinnedSquareTarget (Z q) (i+1)
      · have hm : i ∈ freePositions (Z q) r := by
          simp [freePositions, pinnedSquareFreePositions, hi, hs, ht]
        simp [pinnedSquareFibreDigits, a, hs, ht, hm]
      · simp [pinnedSquareFibreDigits, a, hs, ht]

private theorem squarePrefixCoverIndex_card_le {ι : Type} [Fintype ι]
    (Z : ι → CantorSeq) (r m : ℕ)
    (hZ : ∀ j, pinnedSquareFreeCount (pinnedSquareTarget (Z j)) r ≤ m) :
    Fintype.card (squarePrefixCoverIndex Z r) ≤ Fintype.card ι * 2 ^ (r+m) := by
  classical
  have hc (j : ι) :
      Fintype.card ((Fin r → Bool) × (↥(freePositions (Z j) r) → Bool)) =
        2 ^ r * 2 ^ pinnedSquareFreeCount (pinnedSquareTarget (Z j)) r := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_coe, freePositions, pinnedSquareFreePositions_card]
  calc
    Fintype.card (squarePrefixCoverIndex Z r) = ∑ j : ι,
        2 ^ r * 2 ^ pinnedSquareFreeCount (pinnedSquareTarget (Z j)) r := by
      unfold squarePrefixCoverIndex
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl (fun j _ => hc j)
    _ ≤ ∑ _ : ι, 2 ^ r * 2 ^ m := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left (2 ^ r) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (hZ j))
    _ = _ := by simp [pow_add]

/-- A finite family of parameter prefixes gives a cover whose logarithmic
size is the parameter-prefix cost plus the free-digit counts. -/
theorem exists_pinnedSquareFibreCover
    {ι : Type} [Fintype ι] (Z : ι → CantorSeq) (r m : ℕ)
    (hZ : ∀ j, pinnedSquareFreeCount (pinnedSquareTarget (Z j)) r ≤ m) :
    ∃ (N : ℕ) (center : Fin N → PlanePoint),
      N ≤ Fintype.card ι * 2 ^ (r+m) ∧
      ∀ (p u v : CantorSeq), (∃ j, ∀ i < Nat.sqrt r, p i = Z j i) →
        ∃ a, dist (pinnedSquareFibrePoint p u v) (center a) ≤ 2 * dyadicRadius r := by
  classical
  let e := Fintype.equivFin (squarePrefixCoverIndex Z r)
  refine ⟨_, squarePrefixCoverCenter Z r ∘ e.symm, squarePrefixCoverIndex_card_le Z r m hZ, ?_⟩
  rintro p u v ⟨j, hj⟩
  obtain ⟨a, ha⟩ := squarePrefixCoverCenter_near Z r (u := u) (v := v) j hj
  exact ⟨e a, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using ha⟩

private theorem squareMeasure_le_liminf_cover
    (E : Set PlanePoint) {s : ℝ} (hs : 0 ≤ s)
    (N : ℕ → ℕ) (center : ∀ r, Fin (N r) → PlanePoint)
    (hcover : ∀ r, ∀ x ∈ E, ∃ i, dist x (center r i) ≤ 2 * dyadicRadius r) :
    Measure.hausdorffMeasure s E ≤ liminf (fun r : ℕ =>
      (N r : ℝ≥0∞) * ((ENNReal.ofReal (4 * dyadicRadius r)) ^ s)) atTop := by
  let U (r : ℕ) (a : Fin (N r)) := Metric.closedBall (center r a) (2 * dyadicRadius r)
  have hlim : Tendsto (fun r => ENNReal.ofReal (4 * dyadicRadius r)) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℕ => dyadicRadius r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (h.const_mul 4)
  have hdiam (r : ℕ) (i : Fin (N r)) :
      Metric.ediam (U r i) ≤ ENNReal.ofReal (4 * dyadicRadius r) := by
    apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    have hx' := Metric.mem_closedBall.mp hx
    have hy' := Metric.mem_closedBall.mp hy
    have ht := dist_triangle x (center r i) y
    rw [dist_comm (center r i) y] at ht
    linarith only [hx', hy', ht]
  have hh := Measure.hausdorffMeasure_le_liminf_sum s E
    (fun r => ENNReal.ofReal (4 * dyadicRadius r)) hlim U
    (Eventually.of_forall hdiam) (Eventually.of_forall (fun r x hx => by
      obtain ⟨i, hi⟩ := hcover r x hx
      exact Set.mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr hi⟩))
  refine hh.trans (Filter.liminf_le_liminf (Eventually.of_forall fun r => ?_))
  calc
    _ ≤ ∑ _i : Fin (N r), (ENNReal.ofReal (4 * dyadicRadius r)) ^ s :=
      Finset.sum_le_sum (fun i _ => ENNReal.rpow_le_rpow (hdiam r i) hs)
    _ = _ := by simp [nsmul_eq_mul]

private theorem squareCoverCost_le
    {N r : ℕ} {s e : ℝ}
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (s * r + e)) :
    (N : ℝ≥0∞) * (ENNReal.ofReal (4 * dyadicRadius r)) ^ s ≤
      ENNReal.ofReal ((4 : ℝ)^s * (2 : ℝ)^e) := by
  have hr : 0 < 4 * dyadicRadius r := mul_pos (by norm_num) (dyadicRadius_pos r)
  rw [ENNReal.ofReal_rpow_of_pos hr,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2 : ℝ) ^ (s * r + e) * (4 * dyadicRadius r)^s :=
      mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [Real.rpow_add (by norm_num), Real.mul_rpow (by norm_num) (dyadicRadius_pos r).le,
        dyadicRadius, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num)]
      rw [mul_comm s (r : ℝ)]
      field_simp

/-- A fixed fibre has finite Hausdorff measure at one plus the
free-digit density of its parameter. -/
theorem pinnedSquareParameterFibre_hausdorffMeasure_lt_top (w : CantorSeq) :
    Measure.hausdorffMeasure (1 + pinnedSquareDensity w) (pinnedSquareParameterFibre w) < ⊤ := by
  let s := 1 + pinnedSquareDensity w
  have hs : 0 ≤ s := by
    dsimp [s, pinnedSquareDensity]
    linarith only [(cantorReal_mem_Icc w).1]
  have hc (r : ℕ) :
      ∃ (N : ℕ) (center : Fin N → PlanePoint),
        N ≤ 2 ^ (r + pinnedSquareFreeCount (pinnedSquareTarget w) r) ∧
        ∀ x ∈ pinnedSquareParameterFibre w,
          ∃ a, dist x (center a) ≤ 2 * dyadicRadius r := by
    obtain ⟨N, c, hN, hcover⟩ := exists_pinnedSquareFibreCover
      (fun _ : Unit => w) r (pinnedSquareFreeCount (pinnedSquareTarget w) r) (fun _ => le_rfl)
    refine ⟨N, c, by simpa using hN, ?_⟩
    rintro x ⟨⟨u,v⟩, rfl⟩
    exact hcover w u v ⟨(), fun _ _ => rfl⟩
  choose N center hN hcover using hc
  have hm := squareMeasure_le_liminf_cover (pinnedSquareParameterFibre w) hs N center hcover
  have hcost (r : ℕ) :
      (N r : ℝ≥0∞) * (ENNReal.ofReal (4 * dyadicRadius r))^s ≤
        ENNReal.ofReal ((4 : ℝ)^s * (2 : ℝ)^(0 : ℝ)) := by
    apply squareCoverCost_le
    have hcap : ((r + pinnedSquareFreeCount (pinnedSquareTarget w) r : ℕ) : ℝ) ≤ s * r + 0 := by
      push_cast
      dsimp [s]
      linarith only [(pinnedSquareTarget_discrepancy w r).1]
    calc
      (N r : ℝ) ≤ (2 : ℝ) ^ (r+pinnedSquareFreeCount (pinnedSquareTarget w) r) := by
        exact_mod_cast hN r
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcap
  have hlim := Filter.liminf_le_liminf (f := (atTop : Filter ℕ)) (Eventually.of_forall hcost)
  rw [tendsto_const_nhds.liminf_eq] at hlim
  exact (hm.trans hlim).trans_lt ENNReal.ofReal_lt_top

private theorem pinnedSquareFibreSet_has_small_cover (q : ℝ) (r : ℕ) :
    ∃ (N : ℕ) (c : Fin N → PlanePoint),
      N ≤ 2 ^ (Nat.sqrt r + r + ⌊(1/4 + q/4) * (r : ℝ)⌋₊) ∧
      ∀ y ∈ pinnedSquareFibreSet q, ∃ a, dist y (c a) ≤ 2 * dyadicRadius r := by
  classical
  let W := {a : Fin (Nat.sqrt r) → Bool //
    ∃ p : CantorSeq, cantorReal p ≤ q ∧ ∀ i : Fin (Nat.sqrt r), p i = a i}
  let Z (a : W) : CantorSeq := Classical.choose a.2
  have hspec (a : W) : cantorReal (Z a) ≤ q ∧ ∀ i : Fin (Nat.sqrt r), Z a i = a.val i :=
    Classical.choose_spec a.2
  let m := ⌊(1/4 + q/4) * (r : ℝ)⌋₊
  have hm (a : W) : pinnedSquareFreeCount (pinnedSquareTarget (Z a)) r ≤ m := by
    have hbound := (pinnedSquareTarget_discrepancy (Z a) r).1
    have hmul := mul_le_mul_of_nonneg_right (hspec a).1 (Nat.cast_nonneg (α := ℝ) r)
    apply Nat.le_floor
    dsimp [pinnedSquareDensity] at hbound
    nlinarith only [hbound, hmul]
  have hW : Fintype.card W ≤ 2 ^ Nat.sqrt r := by
    have := Fintype.card_le_of_injective (fun a : W => a.val) Subtype.val_injective
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using this
  obtain ⟨N, c, hN, hc⟩ := exists_pinnedSquareFibreCover Z r m hm
  refine ⟨N, c, hN.trans ?_, ?_⟩
  · calc
      _ ≤ 2 ^ Nat.sqrt r * 2 ^ (r + m) := Nat.mul_le_mul_right _ hW
      _ = _ := by rw [← pow_add, add_assoc]
  · rintro y ⟨⟨p,u,v⟩, hp, rfl⟩
    let a : W := ⟨fun i => p i, p, hp, fun _ => rfl⟩
    exact hc p u v ⟨a, fun i hi => ((hspec a).2 ⟨i, hi⟩).symm⟩

private theorem sqrt_le_linear_eventually {g : ℝ} (hg : 0 < g) :
    ∀ᶠ r : ℕ in atTop, (Nat.sqrt r : ℝ) ≤ g * r := by
  let C : ℝ := g⁻¹
  have hC : 0 < C := inv_pos.mpr hg
  have hrT : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hrT.eventually_ge_atTop (C^2)] with r hr
  have hsq : C ≤ Real.sqrt (r : ℝ) :=
    (Real.le_sqrt hC.le (Nat.cast_nonneg _)).mpr hr
  have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (r : ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hmul
  have hg' : g * C = 1 := mul_inv_cancel₀ hg.ne'
  have hsqrt_le : Real.sqrt (r : ℝ) ≤ g * r := by
    simpa only [← mul_assoc, hg', one_mul] using mul_le_mul_of_nonneg_left hmul hg.le
  have hcast : (Nat.sqrt r : ℝ) ≤ Real.sqrt (r : ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    exact_mod_cast Nat.sqrt_le' r
  exact hcast.trans hsqrt_le

/-- A cutoff with strictly smaller density than the target exponent
has zero Hausdorff measure at that target exponent. -/
theorem pinnedSquareFibreSet_hausdorffMeasure_zero_of_cutoff
    {q s : ℝ} (hq : 0 ≤ q) (hs : 1 + (1/4 + q/4) < s) :
    Measure.hausdorffMeasure s (pinnedSquareFibreSet q) = 0 := by
  let g : ℝ := s - (1 + (1/4 + q/4))
  have hg : 0 < g := sub_pos.mpr hs
  have hs₀ : 0 ≤ s := by linarith only [hq, hs]
  choose N center hN hcover using fun r => pinnedSquareFibreSet_has_small_cover q r
  have hM := squareMeasure_le_liminf_cover (pinnedSquareFibreSet q) hs₀ N center hcover
  let f : ℕ → ℝ := fun r => (4 : ℝ)^s * (2 : ℝ)^(- (g/2) * r)
  have hf : Tendsto (fun r => ENNReal.ofReal (f r)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun r : ℕ => ((2 : ℝ)^(- (g/2))) ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hg]))
    have hpow (r : ℕ) : ((2 : ℝ)^(-(g/2))) ^ r = (2 : ℝ)^(-(g/2) * (r : ℝ)) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hfr : Tendsto f atTop (𝓝 0) := by
      simpa only [f, hpow, mul_zero] using hbase.const_mul ((4 : ℝ)^s)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hfr
  have hbound : ∀ᶠ r : ℕ in atTop,
      (N r : ℝ≥0∞) * (ENNReal.ofReal (4 * dyadicRadius r))^s ≤ ENNReal.ofReal (f r) := by
    filter_upwards [sqrt_le_linear_eventually (g := g/2) (by positivity)] with r hr
    apply squareCoverCost_le
    let m := ⌊(1/4 + q/4) * (r : ℝ)⌋₊
    have hm : (m : ℝ) ≤ (1/4 + q/4) * (r : ℝ) := Nat.floor_le (by positivity)
    calc
      (N r : ℝ) ≤ (2 : ℝ) ^ (Nat.sqrt r + r + m) := by exact_mod_cast hN r
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        dsimp [g] at hr ⊢
        nlinarith only [hr, hm]
  have hlim := Filter.liminf_le_liminf hbound
  rw [hf.liminf_eq] at hlim
  exact le_antisymm (hM.trans hlim) bot_le

/-- At its critical exponent the upper cutoff set has finite
Hausdorff measure if the top parameter has a unique binary expansion. -/
theorem pinnedSquareFibreSet_hausdorffMeasure_lt_top (w : CantorSeq)
    (huniq : ∀ p : CantorSeq, cantorReal p = cantorReal w → p = w) :
    Measure.hausdorffMeasure (1 + pinnedSquareDensity w) (pinnedSquareFibreSet (cantorReal w)) < ⊤ := by
  let s := 1 + pinnedSquareDensity w
  let M : Measure PlanePoint := Measure.hausdorffMeasure s
  let cuts (q : ℚ) := if (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < cantorReal w then
    pinnedSquareFibreSet (q : ℝ) else ∅
  have hn (q : ℚ) : M (cuts q) = 0 := by
    by_cases hq : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < cantorReal w
    · rw [show cuts q = pinnedSquareFibreSet (q : ℝ) from ite_eq_left hq]
      apply pinnedSquareFibreSet_hausdorffMeasure_zero_of_cutoff hq.1
      dsimp [s, pinnedSquareDensity]
      linarith only [hq.2]
    · rw [show cuts q = ∅ from ite_eq_right hq, measure_empty]
  have hnull : M (⋃ q : ℚ, cuts q) = 0 := measure_iUnion_null hn
  have hsub : pinnedSquareFibreSet (cantorReal w) ⊆
      pinnedSquareParameterFibre w ∪ ⋃ q : ℚ, cuts q := by
    rintro x ⟨⟨p,u,v⟩, hp, rfl⟩
    change cantorReal p ≤ cantorReal w at hp
    rcases hp.lt_or_eq with hlt | heq
    · obtain ⟨q, hpq, hqw⟩ := exists_rat_btwn hlt
      have hq0 := (cantorReal_mem_Icc p).1.trans hpq.le
      right
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [show cuts q = pinnedSquareFibreSet (q : ℝ) from ite_eq_left ⟨hq0, hqw⟩]
      exact ⟨(p,u,v), hpq.le, rfl⟩
    · have hpw := huniq p heq
      subst p
      exact Or.inl ⟨(u,v), rfl⟩
  have hfinal := (measure_mono hsub : M _ ≤ M _).trans (measure_union_le _ _)
  rw [hnull, add_zero] at hfinal
  exact hfinal.trans_lt (pinnedSquareParameterFibre_hausdorffMeasure_lt_top w)

end

end Kolmogorov.PointToSet
