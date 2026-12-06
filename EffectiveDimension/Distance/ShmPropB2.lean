/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmLemmaB3

/-! # Shmerkin, Proposition B.2 in the plane

Shmerkin, arXiv:2003.01636v2, Appendix B, Proposition B.2 with `k = 1`, `d = 2`. Let `μ, ν` be probability
measures on the closed unit disc with `μ(B(x,r)) ≤ C_μ r^α` and `ν(B(x,r)) ≤ C_ν r^κ`, `0 < α, κ ≤ 1`. For
`0 < η ≤ κα/20` and all small `δ` there are a set of pins `E` with `μ(Eᶜ) ≤ δ^{κα/2}` and, for each pin `x`, an
exceptional set `P(x)` inside one tube through `x` of width `δ^{η/2}`, such that every `δ`-tube through a pin
`x ∈ E` either has `ν`-mass at most `δ^η` or is `ν`-null outside `P(x)`.

As in the source, the tubes of Lemma B.3 (`a = δ^η`) are the candidates and `BadBad` is the union of the pairwise
intersections of candidates crossing at angle `≥ δ^η`. Here `P(x)` is the union of the `δ^{η/2}/3`-tubes through `x`
parallel to the candidates containing `x`, which makes `{(x,y) : x ∈ E, y ∉ P(x)}` a Borel set directly; the source chooses the first candidate and passes to compact subsets. -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

theorem exists_mul_rpow_le_one (K : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ t : ℝ, 0 < t → t ≤ δ₁ → K * t ^ p ≤ 1 := by
  rcases le_or_gt K 0 with hK | hK
  · refine ⟨1, one_pos, fun t ht _ => ?_⟩
    nlinarith [Real.rpow_nonneg ht.le p]
  · refine ⟨(1 / K) ^ (1 / p), by positivity, fun t ht hle => ?_⟩
    have h1 : t ^ p ≤ ((1 / K) ^ (1 / p)) ^ p := Real.rpow_le_rpow ht.le hle hp.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h1
    calc
      K * t ^ p ≤ K * (1 / K) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = 1 := by field_simp

/-- The numerical side conditions of Proposition B.2 hold at all small scales. -/
theorem shm_B2_numeric {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hηs : η ≤ κ * α / 20) {Cμ Cν : ℝ} (hCμ : 0 < Cμ) (hCν : 0 < Cν) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      δ ≤ 1 ∧
      2 * (3 * δ + 88 * (Cν * (3 * δ) ^ κ) / (δ ^ η) ^ 2) ≤ δ ^ (η / 2) / 3 ∧
      2 * δ ^ η + δ ^ (η / 2) / 3 ≤ δ ^ (η / 2) ∧
      (2 / δ ^ η) ^ 2 * ((8 / δ ^ η + 3) *
        (Cμ * (3 * (3 * δ + 88 * (Cν * (3 * δ) ^ κ) / (δ ^ η) ^ 2)) ^ α)) ≤ δ ^ (κ * α / 2) := by
  set W₀ := 3 + 264 * Cν with hW₀
  have hW₀0 : 0 < W₀ := by positivity
  set m := κ * α / 2 - 2 * η * α - 3 * η with hmdef
  have hηα : η * α ≤ η := by nlinarith
  have hκα : κ * α ≤ κ := by nlinarith
  have hm : 0 < m := by nlinarith
  have hL : 0 < κ - 5 * η / 2 := by nlinarith
  obtain ⟨δa, hδa, ha⟩ := exists_mul_rpow_le_one 3 (by positivity : 0 < η / 2)
  obtain ⟨δb, hδb, hb⟩ := exists_mul_rpow_le_one (6 * W₀) hL
  obtain ⟨δc, hδc, hc⟩ := exists_mul_rpow_le_one (44 * Cμ * (3 * W₀) ^ α) hm
  refine ⟨min 1 (min δa (min δb δc)), by positivity, fun t ht hle => ?_⟩
  have ht1 : t ≤ 1 := hle.trans (min_le_left _ _)
  have hta : t ≤ δa := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htb : t ≤ δb := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htc : t ≤ δc :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu3 := ha t ht hta
  have hbb := hb t ht htb
  have hcc := hc t ht htc
  set u := t ^ (η / 2) with hudef
  set a := t ^ η with hadef
  have hu0 : 0 < u := Real.rpow_pos_of_pos ht _
  have hua : a = u * u := by rw [hudef, hadef, ← Real.rpow_add ht]; congr 1; ring
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht _
  have ha1 : a ≤ 1 := Real.rpow_le_one ht.le ht1 hη.le
  set v := t ^ (κ - 2 * η) with hvdef
  have hv0 : 0 < v := Real.rpow_pos_of_pos ht _
  have hva : v * a ^ 2 = t ^ κ := by
    rw [hvdef, hadef, sq, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have h3k : (3 * t) ^ κ ≤ 3 * t ^ κ := by
    rw [Real.mul_rpow (by norm_num) ht.le]
    have : (3 : ℝ) ^ κ ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hκ1
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ht.le _)
  have htv : t ≤ v := by
    have := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith : κ - 2 * η ≤ 1)
    rwa [Real.rpow_one] at this
  set w := 3 * t + 88 * (Cν * (3 * t) ^ κ) / a ^ 2 with hwdef
  have hw0 : 0 < w := by positivity
  have hw : w ≤ W₀ * v := by
    have h1 : 88 * (Cν * (3 * t) ^ κ) / a ^ 2 ≤ 264 * Cν * v := by
      rw [div_le_iff₀ (by positivity)]
      calc
        88 * (Cν * (3 * t) ^ κ) ≤ 88 * (Cν * (3 * t ^ κ)) := by gcongr
        _ = 264 * Cν * (v * a ^ 2) := by rw [hva]; ring
        _ = 264 * Cν * v * a ^ 2 := by ring
    rw [hwdef, hW₀]
    nlinarith
  have hvsplit : v = t ^ (κ - 5 * η / 2) * u := by
    rw [hvdef, hudef, ← Real.rpow_add ht]; congr 1; ring
  refine ⟨ht1, ?_, ?_, ?_⟩
  · have : 2 * (W₀ * v) ≤ u / 3 := by
      rw [hvsplit]
      have h := mul_le_mul_of_nonneg_right hbb hu0.le
      nlinarith
    linarith
  · rw [hua]
    nlinarith
  · have hK1 : 8 / a + 3 ≤ 11 / a := by
      rw [div_add' _ _ _ ha0.ne', div_le_div_iff_of_pos_right ha0]
      linarith
    have hw3 : (3 * w) ^ α ≤ (3 * W₀) ^ α * t ^ ((κ - 2 * η) * α) := by
      calc
        (3 * w) ^ α ≤ (3 * W₀ * v) ^ α := Real.rpow_le_rpow (by positivity) (by nlinarith) hα0.le
        _ = (3 * W₀) ^ α * v ^ α := Real.mul_rpow (by positivity) hv0.le
        _ = _ := by rw [hvdef, ← Real.rpow_mul ht.le]
    have ha3 : a ^ 3 = t ^ (3 * η) := by
      rw [hadef, ← Real.rpow_mul_natCast ht.le]; congr 1; push_cast; ring
    have hsplit : t ^ ((κ - 2 * η) * α) = t ^ (κ * α / 2) * t ^ m * a ^ 3 := by
      rw [ha3, ← Real.rpow_add ht, ← Real.rpow_add ht, hmdef]; congr 1; ring
    have hCw : 0 ≤ Cμ * (3 * w) ^ α := by positivity
    calc
      _ ≤ (2 / a) ^ 2 * (11 / a * (Cμ * ((3 * W₀) ^ α * t ^ ((κ - 2 * η) * α)))) := by
        gcongr
      _ = (44 * Cμ * (3 * W₀) ^ α * t ^ m) * t ^ (κ * α / 2) := by
        rw [hsplit]; field_simp; ring
      _ ≤ 1 * t ^ (κ * α / 2) := mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg ht.le _)
      _ = _ := one_mul _

/-- **Shmerkin, Proposition B.2** at one scale `δ`, given the numerical side conditions. -/
theorem shm_prop_B2_at {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α κ : ℝ≥0} {Cμ Cν : ℝ} (hμ : FrostmanBallBound μ α Cμ) (hν : FrostmanBallBound ν κ Cν)
    (hμB : μ (closedBall (0 : PlanePoint) 1)ᶜ = 0) (hνB : ν (closedBall (0 : PlanePoint) 1)ᶜ = 0)
    {δ η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (hρ : 2 * (3 * δ + 88 * (Cν * (3 * δ) ^ (κ : ℝ)) / (δ ^ η) ^ 2) ≤ δ ^ (η / 2) / 3)
    (hρ' : 2 * δ ^ η + δ ^ (η / 2) / 3 ≤ δ ^ (η / 2))
    (hbad : (2 / δ ^ η) ^ 2 * ((8 / δ ^ η + 3) *
      (Cμ * (3 * (3 * δ + 88 * (Cν * (3 * δ) ^ (κ : ℝ)) / (δ ^ η) ^ 2)) ^ (α : ℝ))) ≤
        δ ^ ((κ : ℝ) * α / 2)) :
    ∃ (E : Set PlanePoint) (P : PlanePoint → Set PlanePoint),
      MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧ μ Eᶜ ≤ ENNReal.ofReal (δ ^ ((κ : ℝ) * α / 2)) ∧
      MeasurableSet {z : PlanePoint × PlanePoint | z.1 ∈ E ∧ z.2 ∉ P z.1} ∧
      (∀ x ∈ E, ∃ e : PlanePoint, ‖e‖ = 1 ∧ P x ∩ closedBall 0 1 ⊆ pinLineTube x e (δ ^ (η / 2))) ∧
      ∀ x ∈ E, ∀ e : PlanePoint, ‖e‖ = 1 →
        ν (pinLineTube x e δ) ≤ ENNReal.ofReal (δ ^ η) ∨ ν (pinLineTube x e δ \ P x) = 0 := by
  classical
  set a := δ ^ η with hadef
  have ha0 : 0 < a := Real.rpow_pos_of_pos hδ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hδ.le hδ1 hη.le
  set w := 3 * δ + 88 * (Cν * (3 * δ) ^ (κ : ℝ)) / a ^ 2 with hwdef
  have hw : 0 < w := by
    have : 0 ≤ 88 * (Cν * (3 * δ) ^ (κ : ℝ)) / a ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hν.constant_pos.le
        (Real.rpow_nonneg (by positivity) _))) (by positivity)
    rw [hwdef]; linarith
  set ρ := δ ^ (η / 2) / 3 with hρdef
  obtain ⟨F, hFcard, hFunit, hcover⟩ := shm_lemma_B3 hν hνB hδ ha0 ha1
  let T : PlanePoint × PlanePoint → Set PlanePoint := fun τ => pinLineTube τ.1 τ.2 w
  let Bad : Set PlanePoint :=
    ⋃ τ ∈ F, ⋃ τ' ∈ F.filter (fun τ' => a ≤ |planeCross τ.2 τ'.2|), T τ ∩ T τ'
  let E : Set PlanePoint := closedBall 0 1 \ Bad
  let P : PlanePoint → Set PlanePoint := fun x => ⋃ τ ∈ F, ⋃ (_ : x ∈ T τ), pinLineTube x τ.2 ρ
  have hTm : ∀ τ, MeasurableSet (T τ) := fun τ => measurableSet_pinLineTube _ _ _
  have hBadm : MeasurableSet Bad :=
    Finset.measurableSet_biUnion _ fun τ _ =>
      Finset.measurableSet_biUnion _ fun τ' _ => (hTm τ).inter (hTm τ')
  have hEm : MeasurableSet E := isClosed_closedBall.measurableSet.diff hBadm
  refine ⟨E, P, hEm, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · -- the mass of `BadBad`
    set K := (8 / a + 3) * (Cμ * (3 * w) ^ (α : ℝ)) with hKdef
    have hK0 : 0 ≤ K := by
      have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 3 * w) (α : ℝ)
      have := hμ.constant_pos
      positivity
    have hpair : ∀ τ ∈ F, ∀ τ' ∈ F.filter (fun τ' => a ≤ |planeCross τ.2 τ'.2|),
        μ (T τ ∩ T τ') ≤ ENNReal.ofReal K := by
      intro τ hτ τ' hτ'
      obtain ⟨hτ'F, hc⟩ := Finset.mem_filter.1 hτ'
      refine (measure_pinLineTube_inter_le hμ (hFunit τ hτ) (hFunit τ' hτ'F) τ.1 τ'.1 hw
        (ha0.trans_le hc)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hX : 0 ≤ Cμ * (3 * w) ^ (α : ℝ) :=
        mul_nonneg hμ.constant_pos.le (Real.rpow_nonneg (by positivity) _)
      have : 8 / |planeCross τ.2 τ'.2| ≤ 8 / a := div_le_div_of_nonneg_left (by norm_num) ha0 hc
      exact mul_le_mul_of_nonneg_right (by linarith) hX
    have hcard : (F.card : ℝ) ≤ 2 / a := (le_div_iff₀ ha0).2 hFcard
    have hBad : μ Bad ≤ ENNReal.ofReal (δ ^ ((κ : ℝ) * α / 2)) := by
      calc
        μ Bad ≤ ∑ τ ∈ F, μ (⋃ τ' ∈ F.filter (fun τ' => a ≤ |planeCross τ.2 τ'.2|), T τ ∩ T τ') :=
          measure_biUnion_finset_le _ _
        _ ≤ ∑ τ ∈ F, ∑ τ' ∈ F.filter (fun τ' => a ≤ |planeCross τ.2 τ'.2|), μ (T τ ∩ T τ') :=
          Finset.sum_le_sum fun τ _ => measure_biUnion_finset_le _ _
        _ ≤ ∑ _τ ∈ F, ∑ _τ' ∈ F, ENNReal.ofReal K := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          exact (Finset.sum_le_sum (hpair τ hτ)).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ = ENNReal.ofReal ((F.card : ℝ) * ((F.card : ℝ) * K)) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((2 / a) ^ 2 * K) := by
          apply ENNReal.ofReal_le_ofReal
          have hc0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
          have : (F.card : ℝ) * F.card ≤ (2 / a) * (2 / a) := mul_le_mul hcard hcard hc0 (by positivity)
          nlinarith
        _ ≤ _ := ENNReal.ofReal_le_ofReal hbad
    have hsub : Eᶜ ⊆ (closedBall (0 : PlanePoint) 1)ᶜ ∪ Bad := by
      intro z hz
      by_cases hzB : z ∈ closedBall (0 : PlanePoint) 1
      · right; by_contra hzBad; exact hz ⟨hzB, hzBad⟩
      · left; exact hzB
    calc
      μ Eᶜ ≤ μ ((closedBall (0 : PlanePoint) 1)ᶜ ∪ Bad) := measure_mono hsub
      _ ≤ μ (closedBall (0 : PlanePoint) 1)ᶜ + μ Bad := measure_union_le _ _
      _ ≤ _ := by rw [hμB, zero_add]; exact hBad
  · -- measurability of the relation
    have hrel : {z : PlanePoint × PlanePoint | z.1 ∈ E ∧ z.2 ∉ P z.1} =
        (E ×ˢ univ) ∩ ⋂ τ ∈ F, ((Prod.fst ⁻¹' (T τ)ᶜ) ∪
          {z : PlanePoint × PlanePoint | ρ ≤ |planeCross (z.2 - z.1) τ.2|}) := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter, mem_union,
        mem_preimage, mem_compl_iff]
      constructor
      · rintro ⟨hE, h⟩
        refine ⟨hE, fun τ hτ => ?_⟩
        by_cases hT : z.1 ∈ T τ
        · right
          have hn : z.2 ∉ pinLineTube z.1 τ.2 ρ := fun hm =>
            h (mem_iUnion₂.2 ⟨τ, hτ, mem_iUnion.2 ⟨hT, hm⟩⟩)
          rw [mem_pinLineTube_iff (hFunit τ hτ)] at hn
          exact not_lt.1 hn
        · left; exact hT
      · rintro ⟨hE, h⟩
        refine ⟨hE, fun hm => ?_⟩
        obtain ⟨τ, hτ, hm⟩ := mem_iUnion₂.1 hm
        obtain ⟨hT, hm⟩ := mem_iUnion.1 hm
        rw [mem_pinLineTube_iff (hFunit τ hτ)] at hm
        rcases h τ hτ with h | h
        · exact h hT
        · linarith
    rw [hrel]
    refine (hEm.prod MeasurableSet.univ).inter (Finset.measurableSet_biInter _ fun τ _ => ?_)
    refine (measurable_fst (hTm τ).compl).union ?_
    exact (isClosed_le continuous_const (by unfold planeCross; fun_prop)).measurableSet
  · -- `P(x)` lies in one tube through `x`
    intro x hxE
    by_cases hx : ∃ τ ∈ F, x ∈ T τ
    · obtain ⟨τ₀, hτ₀, hxT₀⟩ := hx
      refine ⟨τ₀.2, hFunit τ₀ hτ₀, ?_⟩
      rintro z ⟨hzP, hzB⟩
      obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 hzP
      obtain ⟨hxT, hzτ⟩ := mem_iUnion.1 hzτ
      have hang : |planeCross τ.2 τ₀.2| < a := by
        by_contra hge
        push Not at hge
        apply hxE.2
        refine mem_iUnion₂.2 ⟨τ₀, hτ₀, mem_iUnion₂.2 ⟨τ, Finset.mem_filter.2 ⟨hτ, ?_⟩, hxT₀, hxT⟩⟩
        rwa [planeCross_comm_abs]
      rw [mem_pinLineTube_iff (hFunit τ₀ hτ₀)]
      rw [mem_pinLineTube_iff (hFunit τ hτ)] at hzτ
      have hD : ‖z - x‖ ≤ 2 := by
        have h1 := hxE.1
        rw [mem_closedBall_zero_iff] at hzB h1
        linarith [norm_sub_le z x]
      have htr := abs_planeCross_transfer (hFunit τ hτ) (hFunit τ₀ hτ₀) x x x z hD
      have h0 : ∀ f : PlanePoint, planeCross (x - x) f = 0 := fun f => by
        simp [planeCross]
      rw [h0, h0, abs_zero, add_zero, zero_add] at htr
      linarith
    · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
      rintro z ⟨hzP, -⟩
      obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 hzP
      obtain ⟨hxT, -⟩ := mem_iUnion.1 hzτ
      exact absurd ⟨τ, hτ, hxT⟩ hx
  · -- the dichotomy for `δ`-tubes through pins of `E`
    intro x hxE e he
    by_cases hlight : ν (pinLineTube x e δ) ≤ ENNReal.ofReal a
    · exact Or.inl hlight
    right
    push Not at hlight
    obtain ⟨τ, hτF, hsub⟩ := hcover x e he hlight.le
    have hxT : x ∈ T τ := hsub ⟨self_mem_pinLineTube x e hδ, hxE.1⟩
    have hf := hFunit τ hτF
    refine measure_mono_null (fun z hz => ?_) hνB
    intro hzB
    apply hz.2
    have hzT : z ∈ T τ := hsub ⟨hz.1, hzB⟩
    refine mem_iUnion₂.2 ⟨τ, hτF, mem_iUnion.2 ⟨hxT, ?_⟩⟩
    have hxT' := (mem_pinLineTube_iff hf _ _ _).1 hxT
    have hzT' := (mem_pinLineTube_iff hf _ _ _).1 hzT
    rw [mem_pinLineTube_iff hf]
    have : planeCross (z - x) τ.2 = planeCross (z - τ.1) τ.2 - planeCross (x - τ.1) τ.2 := by
      simp only [planeCross, PiLp.sub_apply]; ring
    rw [this]
    have := abs_sub (planeCross (z - τ.1) τ.2) (planeCross (x - τ.1) τ.2)
    have hρw : 2 * w ≤ ρ := hρ
    linarith

/-- **Shmerkin, Proposition B.2** (plane, `k = 1`). -/
theorem shm_prop_B2 {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α κ : ℝ≥0} {Cμ Cν : ℝ} (hμ : FrostmanBallBound μ α Cμ) (hν : FrostmanBallBound ν κ Cν)
    (hα1 : (α : ℝ) ≤ 1) (hκ1 : (κ : ℝ) ≤ 1)
    (hμB : μ (closedBall (0 : PlanePoint) 1)ᶜ = 0) (hνB : ν (closedBall (0 : PlanePoint) 1)ᶜ = 0)
    {η : ℝ} (hη : 0 < η) (hηs : η ≤ (κ : ℝ) * α / 20) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∃ (E : Set PlanePoint) (P : PlanePoint → Set PlanePoint),
        MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧ μ Eᶜ ≤ ENNReal.ofReal (δ ^ ((κ : ℝ) * α / 2)) ∧
        MeasurableSet {z : PlanePoint × PlanePoint | z.1 ∈ E ∧ z.2 ∉ P z.1} ∧
        (∀ x ∈ E, ∃ e : PlanePoint, ‖e‖ = 1 ∧
          P x ∩ closedBall 0 1 ⊆ pinLineTube x e (δ ^ (η / 2))) ∧
        ∀ x ∈ E, ∀ e : PlanePoint, ‖e‖ = 1 →
          ν (pinLineTube x e δ) ≤ ENNReal.ofReal (δ ^ η) ∨ ν (pinLineTube x e δ \ P x) = 0 := by
  obtain ⟨δ₁, hδ₁, hnum⟩ := shm_B2_numeric (by exact_mod_cast hμ.exponent_pos) hα1
    (by exact_mod_cast hν.exponent_pos) hκ1 hη hηs hμ.constant_pos hν.constant_pos
  refine ⟨δ₁, hδ₁, fun δ hδ hle => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hnum δ hδ hle
  exact shm_prop_B2_at hμ hν hμB hνB hδ h1 hη h2 h3 h4

end Kolmogorov.PointToSet
