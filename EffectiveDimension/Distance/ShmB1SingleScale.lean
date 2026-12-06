/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmB1PlateFamilies
import EffectiveDimension.Distance.ShmThmB1

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Shmerkin, Appendix B: decay of the measure of all affine
plates of dimension `k` at radii at most one. -/
def ShmPlateBound {d : ℕ} (μ : Measure V[d]) (k : ℕ) (κ C : ℝ) : Prop :=
  ∀ p : V[d], ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
    ∀ r : ℝ, 0 < r → r ≤ 1 → μ (shmPlaneTube p U r) ≤ ENNReal.ofReal (C * r ^ κ)

/-- Shmerkin, Proposition B.2: all small-scale numerical conditions,
using the fixed powers 1/2, 1/3 and 1/6 for the geometric scales. -/
theorem shm_plate_numeric {α κ η Cμ Cν : ℝ}
    (hη : 0 < η)
    (hηα : η ≤ α / 100) (hηκ : η ≤ κ / 100) (hη1 : η ≤ 1 / 100) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      δ ≤ 1 ∧
      3 * δ / δ ^ (1 / 2 : ℝ) ≤ 1 ∧
      Cν * (3 * δ / δ ^ (1 / 2 : ℝ)) ^ α ≤ (δ ^ η) ^ 2 / 4 ∧
      3 * δ + 4 * δ ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 3 : ℝ) ∧
      3 * δ ^ (1 / 3 : ℝ) / δ ^ (1 / 6 : ℝ) ≤ 1 ∧
      (2 / δ ^ η) ^ 2 * (Cμ * (3 * δ ^ (1 / 3 : ℝ) / δ ^ (1 / 6 : ℝ)) ^ κ) ≤ δ ^ (κ / 12) ∧
      2 * δ ^ (1 / 3 : ℝ) + 2 * δ ^ (1 / 6 : ℝ) ≤ δ ^ (η / 2) := by
  obtain ⟨a, ha, haa⟩ := exists_mul_rpow_le_one 3 (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨b, hb, hbb⟩ := exists_mul_rpow_le_one (4 * Cν * 3 ^ α)
    (show 0 < α / 2 - 2 * η by linarith)
  obtain ⟨c, hc, hcc⟩ := exists_mul_rpow_le_one 7 (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨e, he, hee⟩ := exists_mul_rpow_le_one (4 * Cμ * 3 ^ κ)
    (show 0 < κ / 12 - 2 * η by linarith)
  obtain ⟨f, hf, hff⟩ := exists_mul_rpow_le_one 4
    (show 0 < 1 / 6 - η / 2 by linarith)
  refine ⟨min 1 (min a (min b (min c (min e f)))), by positivity, ?_⟩
  intro δ hδ hδle
  have hδ1 := hδle.trans (min_le_left _ _)
  have hda := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdb := ((hδle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdc := (((hδle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have hde := ((((hδle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdf := ((((hδle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsplit : 3 * δ / δ ^ (1 / 2 : ℝ) = 3 * δ ^ (1 / 2 : ℝ) := by
    calc
      3 * δ / δ ^ (1 / 2 : ℝ) =
          3 * (δ ^ (1 : ℝ) / δ ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one, mul_div_assoc]
      _ = _ := by rw [← Real.rpow_sub hδ]; norm_num
  have hsplit' : 3 * δ ^ (1 / 3 : ℝ) / δ ^ (1 / 6 : ℝ) = 3 * δ ^ (1 / 6 : ℝ) := by
    rw [mul_div_assoc, ← Real.rpow_sub hδ]
    norm_num
  have h13 : δ ^ (1 / 3 : ℝ) ≤ δ ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have h12 : δ ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have hδ12 : δ ≤ δ ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have hs3 : δ ^ (1 / 2 : ℝ) = δ ^ (1 / 3 : ℝ) * δ ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hδ]; congr 1; ring
  have hνα : (δ ^ η) ^ 2 * δ ^ (α / 2 - 2 * η) = δ ^ (α / 2) := by
    rw [sq, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    ring
  have hμκ : (δ ^ η) ^ 2 * δ ^ (κ / 12 - 2 * η) * δ ^ (κ / 12) = δ ^ (κ / 6) := by
    rw [sq, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    ring
  refine ⟨hδ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsplit]
    exact (mul_le_mul_of_nonneg_left (h12.trans h13) (by norm_num)).trans (haa δ hδ hda)
  · rw [hsplit, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hδ.le,
      show (1 / 2 : ℝ) * α = α / 2 by ring, ← hνα]
    have h := hbb δ hδ hdb
    have hp : 0 ≤ (δ ^ η) ^ 2 := by positivity
    calc
      Cν * (3 ^ α * ((δ ^ η) ^ 2 * δ ^ (α / 2 - 2 * η)))
          = (δ ^ η) ^ 2 * (4 * Cν * 3 ^ α * δ ^ (α / 2 - 2 * η)) / 4 := by ring
      _ ≤ (δ ^ η) ^ 2 / 4 := by
        exact div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h hp).trans_eq (mul_one _)) (by norm_num)
  · calc
      3 * δ + 4 * δ ^ (1 / 2 : ℝ) ≤ 7 * δ ^ (1 / 2 : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hδ1 (Real.rpow_nonneg hδ.le (1/2 : ℝ))]
      _ = δ ^ (1 / 3 : ℝ) * (7 * δ ^ (1 / 6 : ℝ)) := by rw [hs3]; ring
      _ ≤ δ ^ (1 / 3 : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left (hcc δ hδ hdc)
          (Real.rpow_nonneg hδ.le (1/3 : ℝ))
  · rw [hsplit']
    exact haa δ hδ hda
  · rw [hsplit', Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hδ.le,
      show (1 / 6 : ℝ) * κ = κ / 6 by ring, ← hμκ, div_pow]
    rw [div_mul_eq_mul_div]
    have h := hee δ hδ hde
    apply (div_le_iff₀ (show 0 < (δ ^ η) ^ 2 by positivity)).2
    calc
      2 ^ 2 * (Cμ * (3 ^ κ * ((δ ^ η) ^ 2 * δ ^ (κ / 12 - 2 * η) * δ ^ (κ / 12))))
          = ((δ ^ η) ^ 2 * δ ^ (κ / 12)) *
            (4 * Cμ * 3 ^ κ * δ ^ (κ / 12 - 2 * η)) := by ring
      _ ≤ δ ^ (κ / 12) * (δ ^ η) ^ 2 := by
        rw [mul_comm (δ ^ (κ / 12))]
        simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (δ ^ η) ^ 2 * δ ^ (κ / 12))
  · have hs : δ ^ (1 / 6 : ℝ) = δ ^ (η / 2) * δ ^ (1 / 6 - η / 2) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    calc
      2 * δ ^ (1 / 3 : ℝ) + 2 * δ ^ (1 / 6 : ℝ) ≤ 4 * δ ^ (1 / 6 : ℝ) := by linarith
      _ = δ ^ (η / 2) * (4 * δ ^ (1 / 6 - η / 2)) := by rw [hs]; ring
      _ ≤ δ ^ (η / 2) := by
        simpa using mul_le_mul_of_nonneg_left (hff δ hδ hdf) (Real.rpow_nonneg hδ.le _)


/-- Shmerkin, Appendix B: a direction of each allowed dimension exists. -/
theorem shm_exists_direction {d k : ℕ} (hk : k ≤ d) :
    ∃ U : Submodule ℝ V[d], Module.finrank ℝ U = k := by
  have h : Module.finrank ℝ V[k] ≤ Module.finrank ℝ V[d] := by
    simpa only [finrank_euclideanSpace_fin] using hk
  obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap).1 h
  refine ⟨LinearMap.range f, ?_⟩
  exact (LinearEquiv.ofInjective f hf).finrank_eq.symm.trans (finrank_euclideanSpace_fin)

/-- Shmerkin, Proposition B.2 in arbitrary dimension, in the pinned-plate form. -/
theorem shm_prop_B2_plates {d k : ℕ} (hkd : k ≤ d)
    {α κ η Cμ Cν : ℝ}
    (hη : 0 < η)
    (hηα : η ≤ α / 100) (hηκ : η ≤ κ / 100) (hη1 : η ≤ 1 / 100)
    (hCμ : 0 < Cμ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ (μ ν : Measure V[d]) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ShmPlateBound μ (k - 1) κ Cμ → ShmPlateBound ν (k - 1) α Cν →
      μ (closedBall 0 1)ᶜ = 0 → ν (closedBall 0 1)ᶜ = 0 →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
        ∃ (E : Set V[d]) (P : V[d] → Set V[d]),
          MeasurableSet E ∧ E ⊆ closedBall 0 1 ∧
          μ Eᶜ ≤ ENNReal.ofReal (δ ^ (κ / 12)) ∧
          MeasurableSet {z : V[d] × V[d] | z.1 ∈ E ∧ z.2 ∉ P z.1} ∧
          (∀ x ∈ E, ∃ U : Submodule ℝ V[d], Module.finrank ℝ U = k ∧
            P x ∩ closedBall 0 1 ⊆ shmPlaneTube x U (δ ^ (η / 2))) ∧
          ∀ x ∈ E, ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
            ν (shmPlaneTube x U δ) ≤ ENNReal.ofReal (δ ^ η) ∨
              ν (shmPlaneTube x U δ \ P x) = 0 := by
  classical
  obtain ⟨δ₁, hδ₁, hn⟩ := shm_plate_numeric (Cμ := Cμ) (Cν := Cν) hη hηα hηκ hη1
  refine ⟨δ₁, hδ₁, ?_⟩
  intro μ ν _ _ hμ hν hμB hνB δ hδ hδle
  obtain ⟨hδ1, hsmall, hmass, hwidth, hsmall', hbad, hPwidth⟩ := hn δ hδ hδle
  set a := δ ^ η with ha
  set w := δ ^ (1 / 3 : ℝ) with hw
  set s := δ ^ (1 / 6 : ℝ) with hs
  set t := δ ^ (1 / 2 : ℝ) with ht
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := Real.rpow_le_one hδ.le hδ1 hη.le
  have hw0 : 0 < w := by positivity
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  have hs1 : s ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num)
  have ht1 : t ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num)
  let I := V[d] × Submodule ℝ V[d]
  let A : I → Set V[d] := fun i => shmPlaneTube i.1 i.2 δ
  let Q : I → Prop := fun i => Module.finrank ℝ i.2 = k
  obtain ⟨F, hFcard, hF, hmax⟩ := shm_maximal_heavy_family (ν := ν) A
    (fun i => shmPlaneTube_measurable _ _ _) Q ha0 ha1
  let T : I → Set V[d] := fun i => shmPlaneTube i.1 i.2 w
  have hcover : ∀ p : V[d], ∀ U : Submodule ℝ V[d], Module.finrank ℝ U = k →
      ENNReal.ofReal a ≤ ν (shmPlaneTube p U δ) →
        ∃ i ∈ F, shmPlaneTube p U δ ∩ closedBall 0 1 ⊆ T i := by
    intro p U hU hheavy
    obtain ⟨i, hi, hbig⟩ := hmax (p, U) hU hheavy
    change ENNReal.ofReal (a ^ 2 / 4) < ν (shmPlaneTube p U δ ∩ shmPlaneTube i.1 i.2 δ) at hbig
    have hg : shmGapLE U i.2 t := by
      by_contra hc
      obtain ⟨q, L, hL, hsub⟩ := shmPlaneTube_transverse_intersection hU ht0 ht1 hδ hc
      have hlow := (measure_mono hsub).trans (hν q L hL _ (by positivity) hsmall)
      exact (not_lt_of_ge (hlow.trans (ENNReal.ofReal_le_ofReal hmass))) hbig
    have hpos : 0 < ν ((shmPlaneTube p U δ ∩ shmPlaneTube i.1 i.2 δ) ∩ closedBall 0 1) := by
      rw [measure_inter_conull hνB]
      exact (show 0 ≤ ENNReal.ofReal (a ^ 2 / 4) from bot_le).trans_lt hbig
    obtain ⟨z, hz⟩ : ((shmPlaneTube p U δ ∩ shmPlaneTube i.1 i.2 δ) ∩ closedBall 0 1).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hpos
      exact (lt_irrefl 0) hpos
    exact ⟨i, hi, (shmPlaneTube_transfer hδ hδ1 ht0.le hg hz.1 (by simpa using hz.2)).trans
      (shmPlaneTube_mono _ _ hwidth)⟩
  let Bad : Set V[d] :=
    ⋃ i ∈ F, ⋃ j ∈ F.filter (fun j => ¬ shmGapLE i.2 j.2 s), T i ∩ T j
  let E : Set V[d] := closedBall 0 1 \ Bad
  let P : V[d] → Set V[d] := fun x => ⋃ i ∈ F, ⋃ (_ : x ∈ T i), shmPlaneTube x i.2 (2 * w)
  have hTm : ∀ i, MeasurableSet (T i) := fun i => shmPlaneTube_measurable _ _ _
  have hBadm : MeasurableSet Bad :=
    Finset.measurableSet_biUnion _ fun i _ =>
      Finset.measurableSet_biUnion _ fun j _ => (hTm i).inter (hTm j)
  have hEm : MeasurableSet E := isClosed_closedBall.measurableSet.diff hBadm
  refine ⟨E, P, hEm, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · set K := Cμ * (3 * w / s) ^ κ with hK
    have hK0 : 0 ≤ K := mul_nonneg hCμ.le (Real.rpow_nonneg (by positivity) _)
    have hpair : ∀ i ∈ F, ∀ j ∈ F.filter (fun j => ¬ shmGapLE i.2 j.2 s),
        μ (T i ∩ T j) ≤ ENNReal.ofReal K := by
      intro i hi j hj
      obtain ⟨q, L, hL, hsub⟩ := shmPlaneTube_transverse_intersection (hF i hi).1 hs0 hs1 hw0
        (Finset.mem_filter.1 hj).2
      exact (measure_mono hsub).trans (hμ q L hL _ (by positivity) hsmall')
    have hcard : (F.card : ℝ) ≤ 2 / a := (le_div_iff₀ ha0).2 hFcard
    have hBad : μ Bad ≤ ENNReal.ofReal (δ ^ (κ / 12)) := by
      calc
        μ Bad ≤ ∑ i ∈ F, μ (⋃ j ∈ F.filter (fun j => ¬ shmGapLE i.2 j.2 s), T i ∩ T j) :=
          measure_biUnion_finset_le _ _
        _ ≤ ∑ i ∈ F, ∑ j ∈ F.filter (fun j => ¬ shmGapLE i.2 j.2 s), μ (T i ∩ T j) :=
          Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
        _ ≤ ∑ _i ∈ F, ∑ _j ∈ F, ENNReal.ofReal K := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (Finset.sum_le_sum (hpair i hi)).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ = ENNReal.ofReal ((F.card : ℝ) * ((F.card : ℝ) * K)) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((2 / a) ^ 2 * K) := by
          apply ENNReal.ofReal_le_ofReal
          have hh : (F.card : ℝ) * F.card ≤ (2 / a) * (2 / a) :=
            mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hh hK0]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hbad
    have hsub : Eᶜ ⊆ (closedBall (0 : V[d]) 1)ᶜ ∪ Bad := by
      intro z hz
      by_cases hzB : z ∈ closedBall (0 : V[d]) 1
      · right; by_contra hzBad; exact hz ⟨hzB, hzBad⟩
      · left; exact hzB
    calc
      μ Eᶜ ≤ μ ((closedBall (0 : V[d]) 1)ᶜ ∪ Bad) := measure_mono hsub
      _ ≤ μ (closedBall (0 : V[d]) 1)ᶜ + μ Bad := measure_union_le _ _
      _ ≤ _ := by rw [hμB, zero_add]; exact hBad
  · have hrel : {z : V[d] × V[d] | z.1 ∈ E ∧ z.2 ∉ P z.1} =
        (E ×ˢ univ) ∩ ⋂ i ∈ F, ((Prod.fst ⁻¹' (T i)ᶜ) ∪
          {z : V[d] × V[d] | 2 * w ≤ ‖i.2ᗮ.starProjection (z.2 - z.1)‖}) := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter, mem_union,
        mem_preimage, mem_compl_iff]
      constructor
      · rintro ⟨hzE, h⟩
        refine ⟨hzE, fun i hi => ?_⟩
        by_cases hT : z.1 ∈ T i
        · right
          have hh : z.2 ∉ shmPlaneTube z.1 i.2 (2 * w) := fun hm =>
            h (mem_iUnion₂.2 ⟨i, hi, mem_iUnion.2 ⟨hT, hm⟩⟩)
          exact not_lt.1 (fun hlt => hh ((shmPlaneTube_iff _ _ _ _).2 hlt))
        · left; exact hT
      · rintro ⟨hzE, h⟩
        refine ⟨hzE, fun hm => ?_⟩
        obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 hm
        obtain ⟨hT, hm⟩ := mem_iUnion.1 hm
        rcases h i hi with h | h
        · exact h hT
        · exact (not_lt_of_ge h) ((shmPlaneTube_iff _ _ _ _).1 hm)
    rw [hrel]
    refine (hEm.prod MeasurableSet.univ).inter (Finset.measurableSet_biInter _ fun i _ => ?_)
    refine (measurable_fst (hTm i).compl).union ?_
    exact measurableSet_le measurable_const
      (i.2ᗮ.starProjection.continuous.measurable.comp (measurable_snd.sub measurable_fst)).norm
  · intro x hxE
    by_cases hx : ∃ i ∈ F, x ∈ T i
    · obtain ⟨j, hj, hxj⟩ := hx
      refine ⟨j.2, (hF j hj).1, ?_⟩
      rintro y ⟨hyP, hyB⟩
      obtain ⟨i, hi, hP⟩ := mem_iUnion₂.1 hyP
      obtain ⟨hxi, hyi⟩ := mem_iUnion.1 hP
      have hg : shmGapLE i.2 j.2 s := by
        by_contra h
        exact hxE.2 (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2
          ⟨j, Finset.mem_filter.2 ⟨hj, h⟩, hxi, hxj⟩⟩)
      have hnorm : ‖y - x‖ ≤ 2 := by
        have hxB : ‖x‖ ≤ 1 := by simpa using hxE.1
        have hyB' : ‖y‖ ≤ 1 := by simpa using hyB
        linarith [norm_sub_le y x]
      have heq : y - x = i.2.starProjection (y - x) + i.2ᗮ.starProjection (y - x) := by
        rw [Submodule.starProjection_orthogonal_val]
        abel
      have h1 := (shmGapLE_iff_projection hs0.le).1 hg _ (i.2.starProjection_apply_mem (y - x))
      have h2 := i.2.norm_starProjection_apply_le (y - x)
      have h3 := mul_le_mul_of_nonneg_left (h2.trans hnorm) hs0.le
      have h4 := j.2ᗮ.norm_starProjection_apply_le (i.2ᗮ.starProjection (y - x))
      have h5 : ‖i.2ᗮ.starProjection (y - x)‖ < 2 * w := (shmPlaneTube_iff _ _ _ _).1 hyi
      apply (shmPlaneTube_iff _ _ _ _).2
      calc
        _ = ‖j.2ᗮ.starProjection (i.2.starProjection (y - x)) +
              j.2ᗮ.starProjection (i.2ᗮ.starProjection (y - x))‖ := by
          rw [← map_add, ← heq]
        _ ≤ _ := norm_add_le _ _
        _ < 2 * w + 2 * s := by linarith
        _ ≤ _ := hPwidth
    · obtain ⟨U, hU⟩ := shm_exists_direction hkd
      refine ⟨U, hU, ?_⟩
      rintro y ⟨hyP, -⟩
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hyP
      obtain ⟨hxi, -⟩ := mem_iUnion.1 hyi
      exact False.elim (hx ⟨i, hi, hxi⟩)
  · intro x hx U hU
    by_cases hlight : ν (shmPlaneTube x U δ) ≤ ENNReal.ofReal a
    · exact Or.inl hlight
    right
    obtain ⟨i, hi, hsub⟩ := hcover x U hU (lt_of_not_ge hlight).le
    have hxT : x ∈ T i := hsub ⟨by rw [shmPlaneTube_iff]; simp [hδ], hx.1⟩
    refine measure_mono_null (fun y hy => ?_) hνB
    intro hyB
    apply hy.2
    have hyT := hsub ⟨hy.1, hyB⟩
    refine mem_iUnion₂.2 ⟨i, hi, mem_iUnion.2 ⟨hxT, ?_⟩⟩
    have hxT' : ‖i.2ᗮ.starProjection (x - i.1)‖ < w := (shmPlaneTube_iff _ _ _ _).1 hxT
    have hyT' : ‖i.2ᗮ.starProjection (y - i.1)‖ < w := (shmPlaneTube_iff _ _ _ _).1 hyT
    apply (shmPlaneTube_iff _ _ _ _).2
    rw [show y - x = (y - i.1) - (x - i.1) by abel, map_sub]
    linarith [norm_sub_le (i.2ᗮ.starProjection (y - i.1)) (i.2ᗮ.starProjection (x - i.1))]

end Kolmogorov.PointToSet
