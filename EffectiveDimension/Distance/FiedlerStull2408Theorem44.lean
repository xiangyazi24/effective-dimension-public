/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Theorem40
import EffectiveDimension.Distance.FiedlerStull2408ADRegular

/-!
# Fiedler–Stull (2408.00889), Theorems 43 and 44: AD-regular universal pin sets

**Theorem 43** (pointwise, with the dimension hypotheses of the formalized Theorem 39).
For distinct points `x, y`, let `σ ∈ ℚ` with `0 < σ ≤ 1`. Assume
`σ ≤ dim^A x = Dim^A x`, `dim^A y > σ`, and conditions (C2)–(C4)
at `σ`. Then `dim^{A,x} |x - y| ≥ σ`. The paper's logarithmic
regularity condition (C5) supplies the equality of the pin's lower and upper
dimensions; its assumption `dim^A x > 1` supplies the pin-dimension
inequality required by Theorem 39. The formalized result uses those two
consequences directly and lets the error in Theorem 39 tend to zero.
Compared with the printed Theorem 43 (v2, p. 34), this permits `σ = 1`
and `d = σ`, where `d = dim^A x = Dim^A x`, and does not require
`dim^A y ≤ 1`. Condition (C4) at the requested slope is independently
assumed. Lemma 34 supplies it in the applications only by using radial
information at a strictly larger slope, not by a same-slope upgrade.

**Common pins.** If a compact `X` carries an `α`-Frostman probability measure
`μ` supported on `X` with `α > 1` and `dim_P X ≤ α`, then for every analytic
`Y` some `x ∈ X` has `dim_H Δ_x Y ≥ min(dim_H Y, 1)`.
This is an alternative proof and generalization of Theorem 44, using the
paper's pointwise ingredients but a different common-pin selection argument.
The printed proof uses thin-tube witnesses with summably small exceptional
mass (Corollary 2.18 of the paper's reference [24]). Here the oracle is fixed
first: it bounds the packing dimensions of points in `X`, makes all the
countably many compact pieces `K_q` effectively compact, and supplies
retention for a positive summable mixture of their probability measures.
For active rational levels `0 < q < min(dim_H Y, 1)`, the pieces `K_q ⊆ Y`
carry Frostman probabilities with exponent greater than `q` and at most one.
Inactive levels may use a dummy singleton outside `Y`.
At each active level, the positive-fibre thin-tube estimate applied to the
normalized restriction of `μ` to the current compact set gives a further
positive-measure compact subset of good pins. Nested compactness then
selects one pin good at every active level. The original measure and each
normalized restriction charge no affine line because `α > 1`, so the
no-common-full-mass-line hypothesis suffices without the printed proof's
separate reduction to `ν_i(ℓ) = 0`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Set
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-- A plane affine line has Hausdorff dimension at most one, as used in
Fiedler–Stull (2408.00889), Theorem 44. -/
theorem dimH_le_one_of_isPlaneAffineLine {L : Set PlanePoint} (hL : IsPlaneAffineLine L) :
    dimH L ≤ 1 := by
  obtain ⟨p, e, -, rfl⟩ := hL
  have hrange : lineCarrier p e = Set.range (fun t : ℝ => p + t • e) := by
    ext z; simp [lineCarrier, eq_comm]
  have hlip : LipschitzWith ‖e‖₊ (fun t : ℝ => p + t • e) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
    simp
  rw [hrange]
  calc dimH (Set.range fun t : ℝ => p + t • e) ≤ dimH (Set.univ : Set ℝ) := by
        rw [← Set.image_univ]; exact hlip.dimH_image_le _
    _ = 1 := by rw [Real.dimH_univ_eq_finrank]; simp

/-- A Frostman measure of exponent above one charges no affine line, supplying
the no-common-full-mass-line condition in Fiedler–Stull (2408.00889), Theorem 44. -/
theorem FrostmanBallBound.measure_line_eq_zero {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) (ht : 1 < t) {L : Set PlanePoint} (hL : IsPlaneAffineLine L) :
    μ L = 0 :=
  h.measure_zero_of_dimH_lt ((dimH_le_one_of_isPlaneAffineLine hL).trans_lt (by exact_mod_cast ht))

/-- Fiedler–Stull (2408.00889), Lemma 33, in the fixed-oracle form needed in
Theorem 44: if `B` supplies retention for `ν` at each pin, a measurable set
of pins of positive `μ`-measure has, at every pin, a distinct target `y ∈ Y`
with lower `B`-dimension at least `s`, radial information (C2) at `σ < s`,
and retention (C3). The lower and upper dimensions of the pins themselves
are supplied separately when applying this result. -/
theorem fiedlerStull2408_goodPins_fixedOracle {X Y : Set PlanePoint} (hX : IsCompact X)
    (hY : IsCompact Y) (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμX : μ Xᶜ = 0) (hνY : ν Yᶜ = 0) {s : ℝ≥0} {Cμ Cν : ℝ}
    (hs1 : s ≤ 1) (hμ : FrostmanBallBound μ s Cμ) (hν : FrostmanBallBound ν s Cν)
    (hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μ L * ν L < 1)
    (B : Set ℕ) (hret : ∀ x : PlanePoint, ∀ᵐ y ∂ν, PinnedConditionC4 B x y)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσs : σ < s) :
    ∃ F : Set PlanePoint, MeasurableSet F ∧ 0 < μ F ∧ ∀ x ∈ F, ∃ y ∈ Y, x ≠ y ∧
      (s : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B y).1 ∧
      FiedlerStull2408C2 B σ x y ∧ PinnedConditionC4 B x y := by
  set τr : ℝ := (σ + s) / 2 with hτrdef
  have hτr0 : 0 < τr := by
    have : (0 : ℝ) < s := hμ.exponent_pos
    rw [hτrdef]; linarith
  have hστ : σ < τr := by rw [hτrdef]; linarith
  have hτs : τr < s := by rw [hτrdef]; linarith
  obtain ⟨E, hEm, hEpos, C, hC, htube⟩ := osw_thin_tubes_estimate s μ ν Cμ Cν hs1 inferInstance
    inferInstance ⟨X, hX, hμX⟩ ⟨Y, hY, hνY⟩ hμ hν hline τr hτr0.le hτs
  refine ⟨{x | 0 < ν (Prod.mk x ⁻¹' E)}, measurableSet_lt measurable_const
    (measurable_measure_prodMk_left hEm), pin_fibreMass_pos_of_prod_pos μ ν E hEm hEpos, ?_⟩
  intro x hxF
  let G : Set PlanePoint := Prod.mk x ⁻¹' E
  have hGpos : 0 < ν G := hxF
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hY.isBounded
  have hMpos : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hYae : ∀ᵐ y ∂ν, y ∈ Y := ae_iff.mpr (by simpa only [Set.compl_def] using hνY)
  have hneq : ∀ᵐ y ∂ν, x ≠ y := by
    apply ae_iff.mpr
    simpa [eq_comm] using hν.measure_singleton_eq_zero x
  have hbound : ∀ᵐ y ∂ν.restrict G, x ≠ y ∧ dist y x ≤ max 1 M := by
    apply ae_restrict_of_ae
    filter_upwards [hYae, hneq] with y hy hne
    exact ⟨hne, (Metric.mem_closedBall.mp (hM hy)).trans (le_max_right _ _)⟩
  let τ : ℝ≥0 := Real.toNNReal τr
  have hτ : ((τ : ℝ≥0) : ℝ) = τr := Real.coe_toNNReal _ hτr0.le
  have hτpos : 0 < τ := Real.toNNReal_pos.mpr hτr0
  have htube' : ∀ e : PlanePoint, ‖e‖ = 1 → ∀ q : ℝ, 0 < q →
      (ν.restrict G) (pinLineTube x e q) ≤ ENNReal.ofReal (C * q ^ (τ : ℝ)) := by
    intro e he q hq
    rw [Measure.restrict_apply (measurableSet_pinLineTube x e q), hτ, inter_comm]
    exact htube x e he q hq
  have hf := radialPushforward_frostman_of_pinLineTube (ν.restrict G) x hτpos hC hMpos hbound htube'
  have hστ' : ENNReal.ofReal σ < ((τ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hτ]
    exact (ENNReal.ofReal_lt_ofReal_iff hτr0).mpr hστ
  have hae := (ae_restrict_of_ae (μ := ν) (s := G)
      (hYae.and (hneq.and ((frostman_point_dimension_ae_of_ball_bound hν B).and (hret x))))).and
    (ae_pinnedRadialDirection_dimension_gt (oracleJoin B (pointOracle x)) x hστ' hf)
  obtain ⟨y, -, ⟨hyY, hyx, hyd, hyret⟩, hdir⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hGpos.ne' hae
  exact ⟨y, hyY, hyx, hyd, fiedlerStull2408C2_of_dimension_gt hσ hdir, hyret⟩

/-- **Fiedler–Stull (2408.00889), Theorem 43**, with the dimension hypotheses
of the formalized Theorem 39: for distinct `x, y`, a rational `σ ∈ (0, 1]`,
`σ ≤ dim^A x = Dim^A x`, `dim^A y > σ`, and (C2)–(C4) at `σ`, one has
`dim^{A,x} |x - y| ≥ σ`. The paper's (C5) implies equality of the pin
dimensions, while its `dim^A x > 1` implies the required lower bound on
the pin dimension. Compared with the printed Theorem 43 (v2, p. 34),
this admits `σ = 1` and `d = σ`, where `d = dim^A x = Dim^A x`, and drops
the printed upper bound `dim^A y ≤ 1`. Condition (C4) is a separate
hypothesis at `σ`; Lemma 34 can furnish it from radial information at a
strictly larger slope under its own hypotheses, not at the same slope. -/
theorem fiedlerStull2408Theorem43 (q : ℚ) (hq : 0 < q) (hq1 : (q : ℝ) ≤ 1)
    (A : Set ℕ) (x y : PlanePoint) (d : ℝ) (hxy : x ≠ y)
    (hc2 : FiedlerStull2408C2 A q x y) (hc3 : PinnedConditionC4 A x y)
    (hc4 : FiedlerStull2408C4 A q x y) (hqd : (q : ℝ) ≤ d)
    (hlow : (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d)
    (hup : (staticPointDimensions (euclideanPresentation 2) A x).2 = ENNReal.ofReal d)
    (hy : ENNReal.ofReal q < (staticPointDimensions (euclideanPresentation 2) A y).1) :
    ENNReal.ofReal q ≤ (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))).1 := by
  refine ENNReal.le_of_forall_pos_le_add fun ξ hξ _ => ?_
  have hξ' : (0 : ℝ) < ξ := by exact_mod_cast hξ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨γ, hγ, h39⟩ := fiedlerStull2408Theorem39 q hq hq1 hξ'
  obtain ⟨R, hR⟩ := h39 A x y d hxy hc2 hc3 hc4 hqd hlow
    (by rw [hup]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hy
  have hdist := pinnedDyadicLowerDimension_of_eventual (euclideanPresentation 1)
    (oracleJoin A (pointOracle x)) (euclideanOne (dist x y)) ((q : ℝ) - ξ) (fun ε hε =>
      ⟨R, fun r hr => by
        have := hR r hr
        have : ((q : ℝ) - ξ - ε) * (r : ℝ) ≤ ((q : ℝ) - ξ) * r :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg r)
        linarith⟩)
  calc ENNReal.ofReal q ≤ ENNReal.ofReal ((q : ℝ) - ξ) + ξ := by
        rw [← ENNReal.ofReal_coe_nnreal]
        refine (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr

/-- Nested-compact selection used in the formalization of Fiedler–Stull
(2408.00889), Theorem 44, in place of the printed summable-exceptional-mass step:
if every compact `S ⊆ S₀` of positive measure contains, for each
`k`, a compact subset of positive measure inside `G k`, then some point of `S₀` lies in every
`G k`. -/
theorem exists_mem_iInter_of_compact_refinement {μ : Measure PlanePoint} {S₀ : Set PlanePoint}
    (hS₀ : IsCompact S₀) (hpos : 0 < μ S₀) (G : ℕ → Set PlanePoint)
    (hstep : ∀ (k : ℕ) (S : Set PlanePoint), IsCompact S → S ⊆ S₀ → 0 < μ S →
      ∃ S' ⊆ S, IsCompact S' ∧ 0 < μ S' ∧ S' ⊆ G k) :
    ∃ x ∈ S₀, ∀ k, x ∈ G k := by
  let T := {S : Set PlanePoint // IsCompact S ∧ S ⊆ S₀ ∧ 0 < μ S}
  have hnext : ∀ (k : ℕ) (S : T), ∃ S' : T, S'.1 ⊆ S.1 ∧ S'.1 ⊆ G k := by
    intro k S
    obtain ⟨S', hS'S, hS'c, hS'p, hS'G⟩ := hstep k S.1 S.2.1 S.2.2.1 S.2.2.2
    exact ⟨⟨S', hS'c, hS'S.trans S.2.2.1, hS'p⟩, hS'S, hS'G⟩
  choose f hf using hnext
  let seq : ℕ → T := fun n => Nat.rec ⟨S₀, hS₀, subset_rfl, hpos⟩ (fun k S => f k S) n
  have hsucc : ∀ k, seq (k + 1) = f k (seq k) := fun k => rfl
  have hdec : ∀ k, (seq (k + 1)).1 ⊆ (seq k).1 := fun k => by rw [hsucc]; exact (hf k _).1
  have hne : ∀ k, ((seq k).1).Nonempty := fun k =>
    nonempty_of_measure_ne_zero (seq k).2.2.2.ne'
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => (seq k).1) hdec hne (seq 0).2.1 (fun k => (seq k).2.1.isClosed)
  rw [Set.mem_iInter] at hx
  refine ⟨x, (seq 0).2.2.1 (hx 0), fun k => ?_⟩
  have := hx (k + 1)
  rw [hsucc] at this
  exact (hf k _).2 this

/-- Normalized restriction of a Frostman measure to a set of positive finite
measure, retaining the exponent and dividing the constant by its mass.
This is the restriction specialization of `FrostmanBallBound.normalized`,
used in Fiedler–Stull (2408.00889), Theorem 44. -/
theorem FrostmanBallBound.normalizedRestrict {μ : Measure PlanePoint} {t : ℝ≥0} {C : ℝ}
    (h : FrostmanBallBound μ t C) {S : Set PlanePoint} (hpos : 0 < μ S) (hfin : μ S ≠ ⊤) :
    IsProbabilityMeasure ((μ S)⁻¹ • μ.restrict S) ∧
      FrostmanBallBound ((μ S)⁻¹ • μ.restrict S) t (C / (μ S).toReal) := by
  have hr : FrostmanBallBound (μ.restrict S) t C :=
    ⟨h.exponent_pos, h.constant_pos, fun x r hr =>
      (Measure.restrict_le_self _).trans (h.bound x r hr)⟩
  have hm : (μ.restrict S) univ = μ S := Measure.restrict_apply_univ _
  have hpos' : 0 < (μ.restrict S) univ := by rw [hm]; exact hpos
  have hfin' : (μ.restrict S) univ ≠ ⊤ := by rw [hm]; exact hfin
  simpa only [hm] using hr.normalized hpos' hfin'

/-- Choose a compact target piece and its probability at a prescribed rational
level. Levels outside the strict positive range are not used in the dimension
argument and can be represented by a singleton. -/
private theorem common_pin_frostman_piece {Y : Set PlanePoint} (hY : AnalyticSet Y)
    (q : ℚ) :
    ∃ (K : Set PlanePoint) (ν : Measure PlanePoint) (s : ℝ≥0) (Cν : ℝ),
      IsCompact K ∧ IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
      (0 < q → ENNReal.ofReal q < min (dimH Y) 1 →
        K ⊆ Y ∧ (q : ℝ) < s ∧ s ≤ 1 ∧ FrostmanBallBound ν s Cν) := by
  classical
  by_cases hq : 0 < q ∧ ENNReal.ofReal q < min (dimH Y) 1
  · obtain ⟨s, hqs, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.2
    have hqs' : (q : ℝ) < s := by
      rw [← ENNReal.ofReal_coe_nnreal] at hqs
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hqs).1
    have hspos : 0 < s := by
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq.1
      exact_mod_cast hqR.trans hqs'
    have hsY : (s : ℝ≥0∞) < dimH Y := hs.trans_le (min_le_left _ _)
    have hs1 : s ≤ 1 := by
      have := (hs.trans_le (min_le_right _ _)).le
      exact_mod_cast this
    obtain ⟨K, hKY, hKc, -, ⟨w⟩⟩ := exists_compact_frostman_of_analytic hY hspos hsY
    obtain ⟨ν, hνp, hνK, Cν, hν⟩ := w.exists_probability
    exact ⟨K, ν, s, Cν, hKc, hνp, hνK, fun _ _ => ⟨hKY, hqs', hs1, hν⟩⟩
  · exact ⟨{0}, Measure.dirac 0, 0, 1, isCompact_singleton, inferInstance, by simp,
      fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩

/-- A summable positive mixture gives a retention oracle for every probability
in the rationally indexed family, with a single oracle extension. -/
private theorem common_pin_retaining_oracle (ν : ℚ → Measure PlanePoint)
    (hνp : ∀ q, IsProbabilityMeasure (ν q)) (A : Set ℕ) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∀ q (x : PlanePoint), ∀ᵐ y ∂(ν q), PinnedConditionC4 B x y := by
  classical
  set νmix : Measure PlanePoint :=
    Measure.sum fun j : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) • ν ((Denumerable.eqv ℚ).symm j)
    with hνmix
  have hmix1 : νmix univ ≤ 1 := by
    have hone : ∀ j : ℕ, (ν ((Denumerable.eqv ℚ).symm j)) univ = 1 := fun j => by
      let := hνp ((Denumerable.eqv ℚ).symm j)
      exact measure_univ
    rw [hνmix, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [Measure.smul_apply, hone, smul_eq_mul, mul_one, pow_succ, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).le
  have hac : ∀ q, ν q ≪ νmix := fun q => by
    refine Measure.AbsolutelyContinuous.mk fun U hU h0 => ?_
    rw [hνmix, Measure.sum_apply _ hU] at h0
    have := (ENNReal.tsum_eq_zero.mp h0) (Denumerable.eqv ℚ q)
    rw [Equiv.symm_apply_apply, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left (by simp)
  obtain ⟨B, hAB, hret⟩ := pinnedProbabilityMeasureRetention νmix hmix1 A
  exact ⟨B, hAB, fun q x => (hac q).ae_le (hret x)⟩

/-- Fix the packing, effective-compactness and retention oracle before choosing
any pin or restricting its probability measure. -/
private theorem common_pin_piece_oracle (X : Set PlanePoint) (K : ℚ → Set PlanePoint)
    (ν : ℚ → Measure PlanePoint) (hKc : ∀ q, IsCompact (K q))
    (hνp : ∀ q, IsProbabilityMeasure (ν q)) :
    ∃ B : Set ℕ,
      (∀ x ∈ X, (staticPointDimensions (euclideanPresentation 2) B x).2 ≤
        metricPackingDimension X) ∧
      (∀ q, EffectivelyCompactIn 2 B (K q)) ∧
      (∀ q (x : PlanePoint), ∀ᵐ y ∂(ν q), PinnedConditionC4 B x y) := by
  classical
  obtain ⟨PX, hPX⟩ := packingAchievingOracle (euclideanPresentation 2) X
  choose Q hQ using fun q => isCompact_exists_effectivelyCompactIn (hKc q)
  set Qall : Set ℕ := oracleCountableJoin fun j => Q ((Denumerable.eqv ℚ).symm j) with hQalldef
  have hQall : ∀ q, charOracle (Q q) ≤ᵀ charOracle Qall := fun q => by
    have := oracle_joins_countable (fun j => Q ((Denumerable.eqv ℚ).symm j)) (Denumerable.eqv ℚ q)
    rwa [Equiv.symm_apply_apply] at this
  obtain ⟨B, hAB, hretq⟩ := common_pin_retaining_oracle ν hνp (oracleJoin PX Qall)
  have hpackB := packingAchievingOracle_stable (euclideanPresentation 2) X PX B hPX
    ((oracle_joins PX Qall).trans hAB)
  have hBK : ∀ q, EffectivelyCompactIn 2 B (K q) := fun q =>
    (hQ q).monoOracle ((hQall q).trans ((oracle_joins_right PX Qall).trans hAB))
  refine ⟨B, ?_, hBK, hretq⟩
  intro x hx
  exact (le_iSup₂ (f := fun x (_ : x ∈ X) =>
    (staticPointDimensions (euclideanPresentation 2) B x).2) x hx).trans hpackB

/-- A probability with an α-Frostman bound and a pointwise upper dimension
bound α on its compact support has a positive-measure compact set of pins
with equal lower and upper dimensions α. -/
private theorem common_pin_regular_compact {X : Set PlanePoint} (hX : IsCompact X)
    (μ : Measure PlanePoint) [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0)
    {α : ℝ≥0} {Cμ : ℝ} (hμ : FrostmanBallBound μ α Cμ) (B : Set ℕ)
    (hupper : ∀ x ∈ X, (staticPointDimensions (euclideanPresentation 2) B x).2 ≤ α) :
    ∃ S₀ ⊆ X, IsCompact S₀ ∧ 0 < μ S₀ ∧ ∀ x ∈ S₀,
      (staticPointDimensions (euclideanPresentation 2) B x).1 = ENNReal.ofReal α ∧
      (staticPointDimensions (euclideanPresentation 2) B x).2 = ENNReal.ofReal α := by
  classical
  have hreg : ∀ᵐ x ∂μ, (α : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 :=
    frostman_point_dimension_ae_of_ball_bound hμ B
  set N := toMeasurable μ
    {x | ¬ (α : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1} with hNdef
  have hN0 : μ N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.mp hreg
  have hXm : MeasurableSet X := hX.isClosed.measurableSet
  have hG0m : MeasurableSet (X ∩ Nᶜ) := hXm.inter (measurableSet_toMeasurable _ _).compl
  have hG0 : μ (X ∩ Nᶜ) = 1 := by
    rw [measure_inter_conull (by rwa [compl_compl]), (prob_compl_eq_zero_iff hXm).mp hμX]
  obtain ⟨S₀, hS₀G, hS₀c, hS₀p⟩ :=
    hG0m.exists_lt_isCompact_of_ne_top (measure_ne_top _ _)
      (show (0 : ℝ≥0∞) < μ (X ∩ Nᶜ) by rw [hG0]; norm_num)
  refine ⟨S₀, hS₀G.trans inter_subset_left, hS₀c, hS₀p, ?_⟩
  intro x hx
  have hxX : x ∈ X := (hS₀G hx).1
  have hlo : (α : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) B x).1 := by
    by_contra hbad
    exact (hS₀G hx).2 (subset_toMeasurable _ _ hbad)
  have hup := hupper x hxX
  have hle : (staticPointDimensions (euclideanPresentation 2) B x).1 ≤
      (staticPointDimensions (euclideanPresentation 2) B x).2 := Filter.liminf_le_limsup
  rw [ENNReal.ofReal_coe_nnreal]
  exact ⟨le_antisymm (hle.trans hup) hlo, le_antisymm hup (hlo.trans hle)⟩

/-- At a regular pin, radial information at an intermediate slope supplies
the mixed radial condition at the smaller rational slope via Lemma 34, and
Theorem 43 then gives the distance dimension bound. -/
private theorem regular_pin_distance_lower (q : ℚ) (hq : 0 < q)
    {σ' d : ℝ} (hqσ' : (q : ℝ) < σ') (hσ'1 : σ' ≤ 1) (hσ'd : σ' < d)
    (B : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hlow : (staticPointDimensions (euclideanPresentation 2) B x).1 = ENNReal.ofReal d)
    (hup : (staticPointDimensions (euclideanPresentation 2) B x).2 = ENNReal.ofReal d)
    (hdimy : ENNReal.ofReal q < (staticPointDimensions (euclideanPresentation 2) B y).1)
    (hc2 : FiedlerStull2408C2 B σ' x y) (hc3 : PinnedConditionC4 B x y) :
    ENNReal.ofReal q ≤ (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin B (pointOracle x)) (euclideanOne (dist x y))).1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hdpos : 0 < d := hq0.trans (hqσ'.trans hσ'd)
  have hdimx : ENNReal.ofReal σ' < (staticPointDimensions (euclideanPresentation 2) B x).1 := by
    rw [hlow]
    exact (ENNReal.ofReal_lt_ofReal_iff hdpos).mpr hσ'd
  have hC4 := fiedlerStull2408_lemma34 B x y hxy hq0 hqσ' hσ'1 hdimx hup.le hc2 hc3
  exact fiedlerStull2408Theorem43 q hq (hqσ'.le.trans hσ'1) B x y d hxy
    (fiedlerStull2408C2_mono hc2 hqσ'.le) hc3 hC4 (hqσ'.le.trans hσ'd.le) hlow hup hdimy

/-- Refine a positive-measure compact set of regular pins to one on which
all pins attain the required rational lower bound for a single effectively
compact Frostman target piece. The oracle stays fixed during refinement. -/
private theorem common_pin_compact_refinement {S K : Set PlanePoint}
    (hSc : IsCompact S) (hKc : IsCompact K)
    (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α s : ℝ≥0} {Cμ Cν : ℝ} (hμ : FrostmanBallBound μ α Cμ) (hα : 1 < α)
    (hSpos : 0 < μ S) (hνK : ν Kᶜ = 0) (hs1 : s ≤ 1) (hν : FrostmanBallBound ν s Cν)
    (q : ℚ) (hq : 0 < q) (hqs : (q : ℝ) < s)
    (B : Set ℕ) (hBK : EffectivelyCompactIn 2 B K)
    (hret : ∀ x : PlanePoint, ∀ᵐ y ∂ν, PinnedConditionC4 B x y)
    (hpin : ∀ x ∈ S,
      (staticPointDimensions (euclideanPresentation 2) B x).1 = ENNReal.ofReal α ∧
      (staticPointDimensions (euclideanPresentation 2) B x).2 = ENNReal.ofReal α) :
    ∃ S' ⊆ S, IsCompact S' ∧ 0 < μ S' ∧
      ∀ x ∈ S', ENNReal.ofReal q ≤ dimH (pinnedDistanceSet x K) := by
  classical
  have hα1 : (1 : ℝ) < α := by exact_mod_cast hα
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : (0 : ℝ≥0) < s := by exact_mod_cast hq0.trans hqs
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  obtain ⟨hprob, hμS⟩ := hμ.normalizedRestrict hSpos (measure_ne_top _ _)
  set μS : Measure PlanePoint := (μ S)⁻¹ • μ.restrict S with hμSdef
  let : IsProbabilityMeasure μS := hprob
  have hμSc : μS Sᶜ = 0 := by
    rw [hμSdef, Measure.smul_apply, Measure.restrict_apply hSc.isClosed.measurableSet.compl,
      compl_inter_self, measure_empty, smul_zero]
  have hline : ∀ L : Set PlanePoint, IsPlaneAffineLine L → μS L * ν L < 1 := by
    intro L hL
    rw [hμS.measure_line_eq_zero hα hL, zero_mul]
    exact one_pos
  have hsα : s ≤ α := hs1.trans hα.le
  set σ' : ℝ := ((q : ℝ) + s) / 2 with hσ'def
  have hqσ' : (q : ℝ) < σ' := by rw [hσ'def]; linarith only [hqs]
  have hσ's : σ' < s := by rw [hσ'def]; linarith only [hqs]
  have hσ'0 : 0 ≤ σ' := (hq0.trans hqσ').le
  obtain ⟨F, hFm, hFpos, hF⟩ := fiedlerStull2408_goodPins_fixedOracle hSc hKc μS ν
    hμSc hνK hs1 (hμS.of_exponent_le hs0 hsα) hν hline B hret hσ'0 hσ's
  have hSF : 0 < μ (S ∩ F) := by
    rw [hμSdef, Measure.smul_apply, Measure.restrict_apply hFm, smul_eq_mul] at hFpos
    rw [inter_comm]
    exact pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hFpos; exact lt_irrefl _ hFpos
  obtain ⟨S', hS'SF, hS'c, hS'p⟩ := (hSc.isClosed.measurableSet.inter hFm).exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) hSF
  refine ⟨S', hS'SF.trans inter_subset_left, hS'c, hS'p, ?_⟩
  intro x hx
  obtain ⟨hxS, hxF⟩ := hS'SF hx
  obtain ⟨hlow, hup⟩ := hpin x hxS
  obtain ⟨y, hyK, hxy, hyd, hc2, hc3⟩ := hF x hxF
  have hdimy : ENNReal.ofReal q < (staticPointDimensions (euclideanPresentation 2) B y).1 := by
    refine lt_of_lt_of_le ?_ hyd
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hqs
  have hσ'1 : σ' ≤ 1 := hσ's.le.trans hs1'
  have hσ'α : σ' < (α : ℝ) := hσ's.trans (hs1'.trans_lt hα1)
  have h43 := regular_pin_distance_lower q hq hqσ' hσ'1 hσ'α B x y hxy
    hlow hup hdimy hc2 hc3
  calc ENNReal.ofReal q ≤ _ := h43
    _ ≤ dimH (pinnedDistanceSet x K) := by
      rw [pinnedDistanceSet_pointToSet B x K hBK]
      exact le_iSup_of_le y (le_iSup_of_le hyK le_rfl)

/-- Rational lower bounds below the minimum of the target dimension and one
imply the full lower bound, by density of nonnegative rational levels. -/
private theorem common_pin_dimension_of_rational_levels (Y : Set PlanePoint) (x : PlanePoint)
    (h : ∀ q : ℚ, 0 < q → ENNReal.ofReal q < min (dimH Y) 1 →
      ENNReal.ofReal q ≤ dimH (pinnedDistanceSet x Y)) :
    min (dimH Y) 1 ≤ dimH (pinnedDistanceSet x Y) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq0, hDq, hqs₀⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
  have hqpos : 0 < q := by
    rcases hq0.lt_or_eq with hpos | hzero
    · exact hpos
    · rw [← hzero] at hDq
      simp at hDq
  exact absurd (h q hqpos hqs₀) (not_le.mpr hDq)

/-- **Common pins**, a generalization of Fiedler–Stull (2408.00889), Theorem 44.
Let `X` be compact, `μ` an `α`-Frostman probability supported on `X` with
`α > 1`, and `dim_P X ≤ α`. Then for every analytic `Y` some `x ∈ X` has
`dim_H Δ_x Y ≥ min(dim_H Y, 1)`. The proof fixes one oracle and uses
positive fibres on normalized restrictions followed by nested compactness,
rather than the printed proof's summable-exceptional-mass selection. -/
theorem fiedlerStull2408_commonPin {X Y : Set PlanePoint} (hX : IsCompact X)
    (hY : AnalyticSet Y) (μ : Measure PlanePoint) [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0)
    {α : ℝ≥0} {Cμ : ℝ} (hμ : FrostmanBallBound μ α Cμ) (hα : 1 < α)
    (hpack : metricPackingDimension X ≤ α) :
    ∃ x ∈ X, min (dimH Y) 1 ≤ dimH (pinnedDistanceSet x Y) := by
  classical
  choose K ν s Cν hKc hνp hνK hgood using fun q : ℚ => common_pin_frostman_piece hY q
  obtain ⟨B, hupper, hBK, hretq⟩ := common_pin_piece_oracle X K ν hKc hνp
  obtain ⟨S₀, hS₀X, hS₀c, hS₀p, hpin⟩ := common_pin_regular_compact hX μ hμX hμ B
    (fun x hx => (hupper x hx).trans hpack)
  let G : ℕ → Set PlanePoint := fun k => {x | 0 < (Denumerable.eqv ℚ).symm k →
    ENNReal.ofReal ((Denumerable.eqv ℚ).symm k) < min (dimH Y) 1 →
    ENNReal.ofReal ((Denumerable.eqv ℚ).symm k) ≤ dimH (pinnedDistanceSet x Y)}
  have hstep : ∀ (k : ℕ) (S : Set PlanePoint), IsCompact S → S ⊆ S₀ → 0 < μ S →
      ∃ S' ⊆ S, IsCompact S' ∧ 0 < μ S' ∧ S' ⊆ G k := by
    intro k S hSc hSS₀ hSpos
    set q : ℚ := (Denumerable.eqv ℚ).symm k with hqdef
    by_cases hq : 0 < q ∧ ENNReal.ofReal q < min (dimH Y) 1
    swap
    · exact ⟨S, subset_rfl, hSc, hSpos, fun x _ h1 h2 => absurd ⟨h1, h2⟩ hq⟩
    obtain ⟨hKY, hqs, hs1, hν⟩ := hgood q hq.1 hq.2
    let : IsProbabilityMeasure (ν q) := hνp q
    obtain ⟨S', hS'S, hS'c, hS'p, hS'dist⟩ :=
      common_pin_compact_refinement hSc (hKc q) μ (ν q) hμ hα hSpos
        (hνK q) hs1 hν q hq.1 hqs B (hBK q) (hretq q)
        (fun x hx => hpin x (hSS₀ hx))
    refine ⟨S', hS'S, hS'c, hS'p, ?_⟩
    intro x hx _ _
    exact (hS'dist x hx).trans (dimH_mono (pinnedDistanceSet_mono x hKY))
  obtain ⟨x, hxS₀, hxG⟩ := exists_mem_iInter_of_compact_refinement hS₀c hS₀p G hstep
  refine ⟨x, hS₀X hxS₀, common_pin_dimension_of_rational_levels Y x ?_⟩
  intro q hq hqs₀
  have h := hxG (Denumerable.eqv ℚ q)
  simp only [G, Set.mem_ofPred_eq] at h
  rw [Equiv.symm_apply_apply] at h
  exact h hq hqs₀

/-- **Fiedler–Stull (2408.00889), Theorem 44**: a compact AD-regular `X ⊆ ℝ²` with
`dim_H X > 1` is universal for pinned distances for analytic (in particular Borel) sets: for every
analytic `Y` some `x ∈ X` has `dim_H Δ_x Y = min(dim_H Y, 1)`. -/
theorem fiedlerStull2408Theorem44 {X : Set PlanePoint} {α : ℝ≥0} {C : ℝ}
    (hX : IsAhlforsDavidRegular X α C) (hdim : 1 < dimH X) {Y : Set PlanePoint}
    (hY : AnalyticSet Y) :
    ∃ x ∈ X, dimH (pinnedDistanceSet x Y) = min (dimH Y) 1 := by
  -- `X` has positive diameter
  have hd : 0 < Metric.diam X := by
    by_contra h0
    have hsub : X.Subsingleton := by
      intro a ha b hb
      have h1 := Metric.dist_le_diam_of_mem hX.1.isBounded ha hb
      exact dist_le_zero.mp (h1.trans (not_lt.mp h0))
    rw [hsub.dimH_zero] at hdim
    exact absurd hdim (by norm_num)
  obtain ⟨hpos, hfin⟩ := hX.hausdorff_pos_finite hd
  -- the exponent exceeds one
  have hα : 1 < α := by
    have := hdim.trans_le (dimH_le_of_hausdorffMeasure_ne_top hfin.ne)
    exact_mod_cast this
  have hα0 : 0 < α := one_pos.trans hα
  obtain ⟨C', hfr⟩ := hX.frostman hd hα0
  have hνu : (μH[(α : ℝ)].restrict X) univ = μH[(α : ℝ)] X := Measure.restrict_apply_univ _
  obtain ⟨hprob, hμ⟩ := hfr.normalized (by rwa [hνu]) (by rw [hνu]; exact hfin.ne)
  have hμX : (((μH[(α : ℝ)].restrict X) univ)⁻¹ • (μH[(α : ℝ)].restrict X)) Xᶜ = 0 := by
    rw [Measure.smul_apply, Measure.restrict_apply hX.1.isClosed.measurableSet.compl,
      compl_inter_self, measure_empty, smul_zero]
  obtain ⟨x, hx, hlow⟩ := fiedlerStull2408_commonPin hX.1 hY _ hμX hμ hα (hX.packing_le hd hα0)
  exact ⟨x, hx, le_antisymm (dimH_pinnedDistanceSet_le x Y) hlow⟩

/-- **Fiedler–Stull (2408.00889), Theorem 4** (introduction): an analytic `X` with
`dim_H X = dim_P X` is weakly universal for analytic `Y` with `dim_H Y < dim_H X`. -/
theorem fiedlerStull2408Theorem4 {X Y : Set PlanePoint} (hX : AnalyticSet X)
    (hY : AnalyticSet Y) (hreg : dimH X = metricPackingDimension X) (hYX : dimH Y < dimH X) :
    (⨆ x ∈ X, dimH (pinnedDistanceSet x Y)) = min (dimH Y) 1 :=
  fiedlerStull2408Theorem40 hX hY hreg.ge hYX

/-- **Fiedler–Stull (2408.00889), Corollary 5** (introduction): an analytic `X` with
`dim_H X = dim_P X > 1` is weakly universal for analytic sets. -/
theorem fiedlerStull2408Corollary5 {X Y : Set PlanePoint} (hX : AnalyticSet X)
    (hY : AnalyticSet Y) (hreg : dimH X = metricPackingDimension X) (hX1 : 1 < dimH X) :
    (⨆ x ∈ X, dimH (pinnedDistanceSet x Y)) = min (dimH Y) 1 :=
  fiedlerStull2408Corollary41 hX hY hreg.ge hX1.le

/-- **Fiedler–Stull (2408.00889), Theorem 6** (introduction): a compact AD-regular `X` with
`dim_H X > 1` is universal for pinned distances for analytic sets. -/
theorem fiedlerStull2408Theorem6 {X : Set PlanePoint} {α : ℝ≥0} {C : ℝ}
    (hX : IsAhlforsDavidRegular X α C) (hdim : 1 < dimH X) {Y : Set PlanePoint}
    (hY : AnalyticSet Y) :
    ∃ x ∈ X, dimH (pinnedDistanceSet x Y) = min (dimH Y) 1 :=
  fiedlerStull2408Theorem44 hX hdim hY

end

end Kolmogorov.PointToSet
