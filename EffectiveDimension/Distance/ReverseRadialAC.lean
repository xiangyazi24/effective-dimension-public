/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OrponenRadialTheorem
import EffectiveDimension.Distance.RadialSeedTube
import EffectiveDimension.Distance.RadialArcLengthFinite
import EffectiveDimension.Distance.RadialArcLengthBallBound
import EffectiveDimension.Distance.FiedlerStullTubeRadial
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Joint absolute continuity for reverse radial projections. -/

namespace Kolmogorov.PointToSet

open Set MeasureTheory Filter
open scoped ENNReal NNReal

/-- Record a centre and the direction from the centre to the other point. -/
noncomputable def reverseRadialPair (p : PlanePoint × PlanePoint) :
    PlanePoint × PlanePoint := (p.1, pinnedRadialDirection p.1 p.2)

/-- The reverse radial pair map is measurable, including at coincident points. -/
theorem reverseRadialPair_measurable : Measurable reverseRadialPair := by
  have h : Measurable (fun p : PlanePoint × PlanePoint => p.2 - p.1) :=
    (continuous_snd.sub continuous_fst).measurable
  exact measurable_fst.prodMk (h.norm.inv.smul h)

/-- Fibrewise absolute continuity yields joint absolute continuity with
respect to the product of centre measure and the reference direction measure. -/
theorem reverseRadialPair_map_ac (μ ν τ : Measure PlanePoint)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite τ]
    (h : ∀ᵐ y ∂ν, radialPushforward μ y ≪ τ) :
    (ν.prod μ).map reverseRadialPair ≪ ν.prod τ := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
  rw [Measure.map_apply reverseRadialPair_measurable hS,
    Measure.prod_apply (reverseRadialPair_measurable hS)]
  rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)] at hz
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [h, hz] with y hy hyz
  have hs := measurable_prodMk_left hS (x := y)
  change μ (pinnedRadialDirection y ⁻¹' (Prod.mk y ⁻¹' S)) = 0
  rw [← radialPushforward_apply hs]
  exact hy hyz


/-- An absolutely continuous finite pushforward admits a measurable
source restriction of arbitrarily high mass with bounded density. -/
theorem exists_boundedDensity_source_restriction
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) [IsFiniteMeasure ρ] (τ : Measure Y) [IsFiniteMeasure τ]
    (f : X → Y) (hf : Measurable f) (hac : ρ.map f ≪ τ)
    {m : ℝ≥0∞} (hm : m < ρ univ) :
    ∃ N : ℕ, ∃ R : Set X, MeasurableSet R ∧ m < ρ R ∧
      (ρ.restrict R).map f ≤ (N : ℝ≥0∞) • τ := by
  let P := ρ.map f
  have : IsFiniteMeasure P := Measure.isFiniteMeasure_map ρ f
  let w := P.rnDeriv τ
  let T (n : ℕ) : Set Y := {y | w y ≤ n}
  have hT (n : ℕ) : MeasurableSet (T n) :=
    measurableSet_le (Measure.measurable_rnDeriv P τ) measurable_const
  have hmon : Monotone T := by
    intro i j hij y hy
    change w y ≤ (j : ℝ≥0∞)
    exact le_trans (show w y ≤ (i : ℝ≥0∞) from hy) (by exact_mod_cast hij)
  have hc : P (⋃ n, T n) = ρ univ := by
    have hh : ∀ᵐ y ∂P, w y < ⊤ :=
      hac.ae_le (Measure.rnDeriv_lt_top P τ)
    have ha : ∀ᵐ y ∂P, y ∈ ⋃ n, T n := by
      filter_upwards [hh] with y hy
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hy.ne
      exact mem_iUnion.mpr ⟨n, hn.le⟩
    have he : (⋃ n, T n) =ᵐ[P] (univ : Set Y) := ae_eq_univ.mpr ha
    rw [measure_congr he]
    exact Measure.map_apply hf MeasurableSet.univ
  rw [hmon.measure_iUnion] at hc
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp (hc ▸ hm)
  refine ⟨N, f ⁻¹' T N, hf (hT N), ?_, ?_⟩
  · rw [← Measure.map_apply hf (hT N)]
    exact hN
  · refine Measure.le_intro fun S hS _ => ?_
    rw [Measure.map_apply hf hS, Measure.restrict_apply (hf hS)]
    have he : f ⁻¹' S ∩ f ⁻¹' T N = f ⁻¹' (S ∩ T N) := rfl
    rw [he, ← Measure.map_apply hf (hS.inter (hT N))]
    change P (S ∩ T N) ≤ _
    rw [← Measure.withDensity_rnDeriv_eq P τ hac, withDensity_apply _ (hS.inter (hT N))]
    calc
      _ ≤ ∫⁻ _ in S ∩ T N, (N : ℝ≥0∞) ∂τ :=
        lintegral_mono_ae (ae_restrict_of_forall_mem (hS.inter (hT N)) fun _ hz => hz.2)
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]
        exact mul_le_mul' le_rfl (measure_mono inter_subset_left)


/-- A joint product domination implies the corresponding fibre estimate
almost everywhere for each measurable direction test set. -/
theorem reverseRadialPair_fibre_le_ae (μ ν τ : Measure PlanePoint)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (R : Set (PlanePoint × PlanePoint)) (hR : MeasurableSet R)
    (c : ℝ≥0∞)
    (hdom : ((ν.prod μ).restrict R).map reverseRadialPair ≤ c • ν.prod τ)
    {S : Set PlanePoint} (hS : MeasurableSet S) :
    ∀ᵐ y ∂ν, μ (Prod.mk y ⁻¹' R ∩ pinnedRadialDirection y ⁻¹' S) ≤ c * τ S := by
  let T : Set (PlanePoint × PlanePoint) := R ∩ reverseRadialPair ⁻¹' (univ ×ˢ S)
  have hT : MeasurableSet T :=
    hR.inter (reverseRadialPair_measurable (MeasurableSet.univ.prod hS))
  have ht (y : PlanePoint) :
      Prod.mk y ⁻¹' T = Prod.mk y ⁻¹' R ∩ pinnedRadialDirection y ⁻¹' S := by
    ext x
    simp [T, reverseRadialPair]
  simp_rw [← ht]
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (measurable_measure_prodMk_left hT)
  intro U hU _
  let V := U ×ˢ S
  have hV : MeasurableSet V := hU.prod hS
  have h := Measure.le_iff'.mp hdom V
  rw [Measure.map_apply reverseRadialPair_measurable hV,
    Measure.restrict_apply (reverseRadialPair_measurable hV),
    Measure.smul_apply, smul_eq_mul, Measure.prod_prod] at h
  have he : reverseRadialPair ⁻¹' V ∩ R = (U ×ˢ univ) ∩ T := by
    ext p
    simp [V, T, reverseRadialPair]
    tauto
  rw [he, Measure.prod_apply ((hU.prod MeasurableSet.univ).inter hT)] at h
  have hp (y : PlanePoint) : μ (Prod.mk y ⁻¹' ((U ×ˢ univ) ∩ T)) =
      U.indicator (fun y => μ (Prod.mk y ⁻¹' T)) y := by
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      congr 1
      ext x
      simp [hy]
    · rw [indicator_of_notMem hy]
      have he' : Prod.mk y ⁻¹' ((U ×ˢ univ) ∩ T) = ∅ := by
        ext x
        simp [hy]
      rw [he', measure_empty]
  simp_rw [hp] at h
  rw [lintegral_indicator hU] at h
  rw [lintegral_const, Measure.restrict_apply_univ]
  simpa only [mul_left_comm c (ν U) (τ S), mul_comm (ν U) (c * τ S)] using h


/-- Reverse Orponen absolute continuity supplies a single measurable
relation of arbitrarily high mass with all countably many prescribed
fibre tests bounded simultaneously, including at exceptional centres
where the selected fibre is empty. The pair order is centre then pin. -/
theorem reverseRadial_countable_tests_of_orponen
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) (hXY : Disjoint Y μ.support)
    (hcompact : IsCompact μ.support) {a b : ℝ≥0} {C D : ℝ}
    (hμ : FrostmanBallBound μ a C) (hν : FrostmanBallBound ν b D)
    (ha₁ : 1 < (a : ℝ)) (ha₂ : (a : ℝ) ≤ 2)
    (hab : 2 - (a : ℝ) < (b : ℝ))
    {ι : Type*} [Countable ι] (S : ι → Set PlanePoint)
    (hS : ∀ i, MeasurableSet (S i)) {m : ℝ≥0∞} (hm : m < (ν.prod μ) univ) :
    ∃ N : ℕ, ∃ R : Set (PlanePoint × PlanePoint), MeasurableSet R ∧
      R ⊆ Y ×ˢ X ∧ m < (ν.prod μ) R ∧
      ∀ y i, μ (Prod.mk y ⁻¹' R ∩ pinnedRadialDirection y ⁻¹' S i) ≤
        (N : ℝ≥0∞) * planarArcLength (S i) := by
  obtain ⟨E, _hE, hdim, hAC⟩ :=
    orponen_radial_exceptional_frostman μ hcompact hμ ha₁ ha₂
  have hdim' : ENNReal.ofReal (2 - (a : ℝ)) < (b : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hν.exponent_pos)).mpr hab
  have hnE : ν E = 0 := hν.measure_zero_of_dimH_lt (hdim.trans_lt hdim')
  have haY : ∀ᵐ y ∂ν, y ∈ Y := by rwa [ae_iff]
  have hνac : ∀ᵐ y ∂ν, radialPushforward μ y ≪ planarArcLength := by
    have hbad : ∀ᵐ y ∂ν, y ∉ E := by simpa [ae_iff] using hnE
    filter_upwards [haY, hbad] with y hy hye
    exact hAC y (by
      rw [Set.mem_union]
      exact not_or.mpr ⟨hye, fun hyμ => Set.disjoint_left.mp hXY hy hyμ⟩)
  obtain ⟨N, R, hR, hmR, hdom⟩ :=
    exists_boundedDensity_source_restriction (ν.prod μ) (ν.prod planarArcLength)
      reverseRadialPair reverseRadialPair_measurable
      (reverseRadialPair_map_ac μ ν planarArcLength hνac) hm
  let G : Set PlanePoint := {y | ∀ i, μ (Prod.mk y ⁻¹' R ∩
    pinnedRadialDirection y ⁻¹' S i) ≤ (N : ℝ≥0∞) * planarArcLength (S i)}
  have hG : MeasurableSet G := by
    have H (i : ι) : Measurable (fun y => μ (Prod.mk y ⁻¹' R ∩
        pinnedRadialDirection y ⁻¹' S i)) := by
      let T : Set (PlanePoint × PlanePoint) := R ∩ reverseRadialPair ⁻¹' (univ ×ˢ S i)
      have hT : MeasurableSet T :=
        hR.inter (reverseRadialPair_measurable (MeasurableSet.univ.prod (hS i)))
      have he (y : PlanePoint) :
          Prod.mk y ⁻¹' T = Prod.mk y ⁻¹' R ∩ pinnedRadialDirection y ⁻¹' S i := by
        ext x
        simp [T, reverseRadialPair]
      simpa only [he] using (measurable_measure_prodMk_left (ν := μ) hT)
    have he : G = ⋂ i, {y | μ (Prod.mk y ⁻¹' R ∩ pinnedRadialDirection y ⁻¹' S i) ≤
        (N : ℝ≥0∞) * planarArcLength (S i)} := by ext y; simp [G]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le (H i) measurable_const
  have haG : ∀ᵐ y ∂ν, y ∈ G := by
    apply ae_all_iff.mpr
    intro i
    exact reverseRadialPair_fibre_le_ae μ ν planarArcLength R hR N hdom (hS i)
  have haX : ∀ᵐ x ∂μ, x ∈ X := by rwa [ae_iff]
  have hpair : ∀ᵐ p ∂ν.prod μ, p ∈ (G ∩ Y) ×ˢ X := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae (haG.and haY),
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae haX] with p hp hpx
    exact ⟨hp, hpx⟩
  let R' := R ∩ ((G ∩ Y) ×ˢ X)
  refine ⟨N, R', hR.inter ((hG.inter hY).prod hX), ?_, ?_, ?_⟩
  · exact fun _ hp => ⟨hp.2.1.2, hp.2.2⟩
  · have he : R' =ᵐ[ν.prod μ] R := hpair.mono fun _ hp => by simp [R', hp]
    rwa [measure_congr he]
  · intro y i
    by_cases hy : y ∈ G
    · have hs : Prod.mk y ⁻¹' R' ∩ pinnedRadialDirection y ⁻¹' S i ⊆
          Prod.mk y ⁻¹' R ∩ pinnedRadialDirection y ⁻¹' S i :=
        fun _ hp => ⟨hp.1.1, hp.2⟩
      exact (measure_mono hs).trans (hy i)
    · have he : Prod.mk y ⁻¹' R' = ∅ := by
        ext x
        simp [R', hy]
      rw [he, empty_inter, measure_empty]
      exact bot_le


/-- The reverse relation can be tested against all angular balls, with
one uniform linear bound and arbitrarily small loss of product mass. -/
theorem reverseRadial_ball_of_orponen
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) (hXY : Disjoint Y μ.support)
    (hcompact : IsCompact μ.support) {a b : ℝ≥0} {C D : ℝ}
    (hμ : FrostmanBallBound μ a C) (hν : FrostmanBallBound ν b D)
    (ha₁ : 1 < (a : ℝ)) (ha₂ : (a : ℝ) ≤ 2)
    (hab : 2 - (a : ℝ) < (b : ℝ))
    {m : ℝ≥0∞} (hm : m < (ν.prod μ) univ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∃ R : Set (PlanePoint × PlanePoint), MeasurableSet R ∧
      R ⊆ Y ×ˢ X ∧ m < (ν.prod μ) R ∧
      ∀ y e : PlanePoint, ∀ r > 0,
        μ (Prod.mk y ⁻¹' R ∩ pinnedRadialDirection y ⁻¹' Metric.ball e r) ≤
          K * ENNReal.ofReal r := by
  obtain ⟨L, hL, hdense⟩ := TopologicalSpace.exists_countable_dense PlanePoint
  have : Countable L := hL.to_subtype
  let S (i : L × ℚ) : Set PlanePoint := Metric.ball i.1.val (i.2 : ℝ)
  obtain ⟨N, R, hR, hsub, hmass, htests⟩ :=
    reverseRadial_countable_tests_of_orponen μ ν hX hY hμX hνY hXY hcompact
      hμ hν ha₁ ha₂ hab S (fun _ => Metric.isOpen_ball.measurableSet) hm
  let K := (N : ℝ≥0∞) * ENNReal.ofReal (8 * Real.pi)
  refine ⟨K, ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, R, hR, hsub, hmass, ?_⟩
  intro y e r hr
  obtain ⟨z, hz, hzz⟩ := Metric.mem_closure_iff.mp (hdense e) (r / 2) (by positivity)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show r + r / 2 < 2 * r by linarith)
  let i : L × ℚ := (⟨z, hz⟩, q)
  have hrq : 0 < (q : ℝ) := by linarith
  have hs : Metric.ball e r ⊆ S i := by
    intro w hw
    have hw' := Metric.mem_ball.mp hw
    have ht := dist_triangle w e z
    exact Metric.mem_ball.mpr (show dist w z < (q : ℝ) by linarith)
  calc
    _ ≤ μ (Prod.mk y ⁻¹' R ∩ pinnedRadialDirection y ⁻¹' S i) :=
      measure_mono (inter_subset_inter_right _ (preimage_mono hs))
    _ ≤ (N : ℝ≥0∞) * planarArcLength (S i) := htests y i
    _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal ((8 * Real.pi) * r) := by
      apply mul_le_mul' le_rfl
      exact (planarArcLength_ball_le z hrq).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos]))
    _ = K * ENNReal.ofReal r := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * Real.pi), ← mul_assoc]


/-- With uniformly separated supports, reverse Orponen AC gives a
centre-first line-tube relation of arbitrarily high product mass.
The power is exactly one. The cut and its constant precede all centres,
directions and widths. -/
theorem reverseRadial_lineTube_of_orponen
    (μ ν : Measure PlanePoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X Y : Set PlanePoint} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) (hXY : Disjoint Y μ.support)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ y ∈ Y, ∀ x ∈ X, δ ≤ dist x y)
    (hcompact : IsCompact μ.support) {a b : ℝ≥0} {C D : ℝ}
    (hμ : FrostmanBallBound μ a C) (hν : FrostmanBallBound ν b D)
    (ha₁ : 1 < (a : ℝ)) (ha₂ : (a : ℝ) ≤ 2)
    (hab : 2 - (a : ℝ) < (b : ℝ))
    {m : ℝ≥0∞} (hm : m < (ν.prod μ) univ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∃ R : Set (PlanePoint × PlanePoint), MeasurableSet R ∧
      R ⊆ Y ×ˢ X ∧ m < (ν.prod μ) R ∧
      ∀ y ∈ Y, ∀ e : PlanePoint, ‖e‖ = 1 → ∀ r > 0,
        (μ.restrict (Prod.mk y ⁻¹' R)) (pinLineTube y e r) ≤
          K * ENNReal.ofReal r := by
  obtain ⟨K, hK, R, hR, hsub, hmass, hball⟩ :=
    reverseRadial_ball_of_orponen μ ν hX hY hμX hνY hXY hcompact
      hμ hν ha₁ ha₂ hab hm
  refine ⟨2*K*ENNReal.ofReal (4/δ), by finiteness,
    R, hR, hsub, hmass, ?_⟩
  intro y hy e he r hr
  let A := Prod.mk y ⁻¹' R
  have hA : MeasurableSet A := measurable_prodMk_left hR
  have hgap : ∀ᵐ x ∂μ.restrict A, δ ≤ dist x y := by
    filter_upwards [ae_restrict_mem hA] with x hx
    exact hsep y hy x (hsub hx).2
  have hb (z : PlanePoint) (s : ℝ) (hs : 0 < s) :
      radialPushforward (μ.restrict A) y (Metric.ball z s) ≤
        K * (ENNReal.ofReal (2*s))^(1 : ℝ) := by
    rw [radialPushforward_apply Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply (pinnedRadialDirection_measurable y Metric.isOpen_ball.measurableSet),
      inter_comm, ENNReal.rpow_one]
    exact (hball y z s hs).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))
  have hf := pinLineTube_measure_le_of_radialBall (μ.restrict A) y e he hr hδ hgap hb
  rw [ENNReal.rpow_one, show 4*(r/δ) = (4/δ)*r by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4/δ), ← mul_assoc] at hf
  exact hf

end Kolmogorov.PointToSet
