/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedTreePacking
import EffectiveDimension.Gauge.GaugedTricotPart1
import EffectiveDimension.Hyperspace.GaugedMinkowskiDimension
import EffectiveDimension.Hyperspace.FactorialTheorem54
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# Lutz–Lutz–Mayordomo, Lemma 2.3(1): gauged Tricot lower inequality

Lutz, Lutz and Mayordomo, "Extending the reach of the point-to-set principle"
(arXiv:2004.07798v3), Lemma 2.3(1): if `φ_t(2δ) = O(φ_s(δ))` for all `s < t`, then
for every `E` in any metric space,

  `inf { sup_i dim̄_M^φ(E_i) : E ⊆ ⋃ E_i countable } ≤ dim_P^φ(E)`.

The conventions are the paper's: packing balls are weighted by their actual
diameter (`actualGaugePackingDimension`), Minkowski covers use open balls of radius
`δ` and the factor `φ_s(δ)` (`gaugedUpperMinkowskiDimension`).

* `coverUpperMinkowskiIndex_le_actualGaugePackingDimension`: the inequality holds in
  every nontrivial real normed space, for every gauge family (the doubling hypothesis
  is not needed there).
* `discreteReal_lemma23_counterexample`, `lutzLutzMayordomo_lemma23_part1_printed_false`: the
  printed statement for arbitrary metric spaces is false. On the reals with the
  discrete metric every admissible packing ball is a singleton, so the packing
  dimension of the whole space is `0`, while every countable cover has an uncountable
  piece, whose Minkowski dimension is `∞`. This holds for every gauge family,
  including the power family, which satisfies the printed doubling hypothesis.
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal

section General

variable {X : Type*} [MetricSpace X]

/-- The right-hand side of Lutz–Lutz–Mayordomo, Lemma 2.3: the infimum, over
countable covers, of the supremum of the upper gauged Minkowski dimensions of
the pieces. -/
noncomputable def coverUpperMinkowskiIndex (φ : GaugeFamily) (E : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ n, U n), ⨆ n, gaugedUpperMinkowskiDimension φ (U n)

/-- Unfolded form of the upper gauged Minkowski dimension. -/
theorem gaugedUpperMinkowskiDimension_eq (φ : GaugeFamily) (E : Set X) :
    gaugedUpperMinkowskiDimension φ E =
      ⨅ s : PositiveGaugeIndex,
        ⨅ (_ : limsup (fun r : ℝ => openBallCoveringNumber E r *
            (φ.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] 0) = 0),
          ENNReal.ofReal s.1 := rfl

/-- The actual-diameter packing content is monotone in the cut-off. -/
theorem actualGaugePackingContent_mono (g : Gauge) (E : Set X) {δ δ' : ℝ≥0∞}
    (h : δ ≤ δ') :
    actualGaugePackingContent g E δ ≤ actualGaugePackingContent g E δ' := by
  unfold actualGaugePackingContent
  refine iSup₂_le fun F hF => ?_
  have hF' : ActualGaugePackingFamily E δ' F :=
    ⟨hF.1, fun p hp => ⟨(hF.2.1 p hp).1, (hF.2.1 p hp).2.1, (hF.2.1 p hp).2.2.trans h⟩,
      hF.2.2⟩
  exact le_iSup₂_of_le (f := fun (F : Set (X × ℝ)) (_ : ActualGaugePackingFamily E δ' F) =>
    ∑' p : F, g.weight (ediam (ball p.1.1 p.1.2))) F hF' le_rfl

/-- Greedy separation: for every `m` there is either a `δ`-separated subset of `F` with
`m` points, or a `δ`-separated subset whose open `δ`-balls cover `F`. -/
theorem exists_separated_or_cover (F : Set X) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    (∃ S : Finset X, (S : Set X) ⊆ F ∧ S.card = m ∧
        (S : Set X).Pairwise (fun a b => δ ≤ dist a b)) ∨
    (∃ S : Finset X, (S : Set X) ⊆ F ∧
        (S : Set X).Pairwise (fun a b => δ ≤ dist a b) ∧
        F ⊆ ⋃ c ∈ (S : Set X), ball c δ) := by
  classical
  induction m with
  | zero => exact Or.inl ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    rcases ih with ⟨S, hSF, hcard, hsep⟩ | h
    · by_cases hcov : F ⊆ ⋃ c ∈ (S : Set X), ball c δ
      · exact Or.inr ⟨S, hSF, hsep, hcov⟩
      · left
        obtain ⟨y, hyF, hy⟩ := Set.not_subset.mp hcov
        simp only [Set.mem_iUnion, mem_ball, not_exists, not_lt] at hy
        have hyS : y ∉ S := by
          intro hmem
          have := hy y hmem
          simp at this
          linarith
        refine ⟨insert y S, ?_, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact Set.insert_subset hyF hSF
        · rw [Finset.card_insert_of_notMem hyS, hcard]
        · rw [Finset.coe_insert]
          refine hsep.insert fun b hb _ => ⟨hy b hb, ?_⟩
          rw [dist_comm]
          exact hy b hb
    · exact Or.inr h

/-- If every cut-off `δ > 0` content is finite then the covering numbers times the
gauge are eventually controlled. A packing-content bound in the parameter `s`
gives vanishing of the covering-number mass at every larger parameter `t`. -/
theorem limsup_coveringMass_eq_zero_of_content_bound (φ : GaugeFamily) (F : Set X)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ᶠ r : ℝ in 𝓝[>] 0,
      openBallCoveringNumber F r * (φ.gaugeAt s).weight (ENNReal.ofReal r) ≤ B) :
    limsup (fun r : ℝ => openBallCoveringNumber F r *
      (φ.gaugeAt t).weight (ENNReal.ofReal r)) (𝓝[>] 0) = 0 := by
  have htend : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using this
  have hle : ∀ c : NNReal, 0 < c →
      limsup (fun r : ℝ => openBallCoveringNumber F r *
        (φ.gaugeAt t).weight (ENNReal.ofReal r)) (𝓝[>] 0) ≤ (c : ℝ≥0∞) * B := by
    intro c hc
    have hlo := htend.eventually (φ.little_o s t hst c hc)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hlo, hbound] with r hr hrB
    calc openBallCoveringNumber F r * (φ.gaugeAt t).weight (ENNReal.ofReal r)
        ≤ openBallCoveringNumber F r *
            ((c : ℝ≥0∞) * (φ.gaugeAt s).weight (ENNReal.ofReal r)) :=
          mul_le_mul_of_nonneg_left hr bot_le
      _ = (c : ℝ≥0∞) *
            (openBallCoveringNumber F r * (φ.gaugeAt s).weight (ENNReal.ofReal r)) := by
          ring
      _ ≤ (c : ℝ≥0∞) * B := mul_le_mul_of_nonneg_left hrB bot_le
  have hlim : Tendsto (fun c : NNReal => (c : ℝ≥0∞) * B) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun c : NNReal => (c : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_coe.tendsto (0 : NNReal)).mono_left
        (show 𝓝[>] (0 : NNReal) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hB)
  refine le_antisymm ?_ bot_le
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun c hc => hle c hc)

/-- A finite packing premeasure at parameter `s`, together with the covering-to-content
comparison, bounds the upper Minkowski dimension by every larger parameter. -/
theorem gaugedUpperMinkowskiDimension_le_of_content_bound (φ : GaugeFamily) (F : Set X)
    (s : PositiveGaugeIndex)
    (hcomp : ∀ r : ℝ, 0 < r → openBallCoveringNumber F r *
      (φ.gaugeAt s).weight (ENNReal.ofReal r) ≤
        actualGaugePackingContent (φ.gaugeAt s) F (ENNReal.ofReal r))
    (hP : actualGaugePackingPremeasure (φ.gaugeAt s) F ≠ ⊤) :
    gaugedUpperMinkowskiDimension φ F ≤ ENNReal.ofReal s.1 := by
  -- a finite content at some positive cut-off
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℝ≥0∞, 0 < δ₀ ∧
      actualGaugePackingContent (φ.gaugeAt s) F δ₀ < ⊤ := by
    have h := lt_top_iff_ne_top.mpr hP
    unfold actualGaugePackingPremeasure at h
    obtain ⟨δ₀, hδ⟩ := iInf_lt_iff.mp h
    obtain ⟨hpos, hlt⟩ := iInf_lt_iff.mp hδ
    exact ⟨δ₀, hpos, hlt⟩
  have htend : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using this
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r < δ₀ :=
    htend.eventually (gt_mem_nhds hδ₀.1)
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0,
      openBallCoveringNumber F r * (φ.gaugeAt s).weight (ENNReal.ofReal r) ≤
        actualGaugePackingContent (φ.gaugeAt s) F δ₀ := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hrpos
    exact (hcomp r hrpos).trans (actualGaugePackingContent_mono _ _ hr.le)
  rw [gaugedUpperMinkowskiDimension_eq]
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha0, hsa, haD⟩ := ENNReal.lt_iff_exists_real_btwn.mp hcon
  have hs_lt : s.1 < a := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg s.2.le).mp hsa
  let t : PositiveGaugeIndex := ⟨a, s.2.trans hs_lt⟩
  have hzero := limsup_coveringMass_eq_zero_of_content_bound φ F (t := t) hs_lt _
    hδ₀.2.ne hbound
  exact (not_le_of_gt haD) (iInf_le_of_le t (iInf_le_of_le hzero le_rfl))

/-- The covering-to-content comparison turns vanishing packing measure into the
Lemma 2.3 lower inequality. -/
theorem coverUpperMinkowskiIndex_le_actualGaugePackingDimension_of_comparison
    (φ : GaugeFamily) (E : Set X)
    (hcomp : ∀ (s : PositiveGaugeIndex) (F : Set X) (r : ℝ), 0 < r →
      openBallCoveringNumber F r * (φ.gaugeAt s).weight (ENNReal.ofReal r) ≤
        actualGaugePackingContent (φ.gaugeAt s) F (ENNReal.ofReal r)) :
    coverUpperMinkowskiIndex φ E ≤ actualGaugePackingDimension φ E := by
  unfold actualGaugePackingDimension
  refine le_iInf fun s => le_iInf fun hs => ?_
  have hlt : actualGaugePackingOuterMeasure (φ.gaugeAt s) E < 1 := by
    rw [hs]; exact one_pos
  unfold actualGaugePackingOuterMeasure at hlt
  obtain ⟨U, hU⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hcov, hsum⟩ := iInf_lt_iff.mp hU
  have hfin : ∀ n, actualGaugePackingPremeasure (φ.gaugeAt s) (U n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (hsum.trans ENNReal.one_lt_top).ne
      (ENNReal.le_tsum (f := fun n => actualGaugePackingPremeasure (φ.gaugeAt s) (U n)) n)
  refine iInf_le_of_le U (iInf_le_of_le hcov (iSup_le fun n => ?_))
  exact gaugedUpperMinkowskiDimension_le_of_content_bound φ (U n) s
    (fun r hr => hcomp s (U n) r hr) (hfin n)

end General

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- In a nontrivial real normed space an open ball of radius `r ≥ 0` has actual
diameter `2r`. -/
theorem ediam_ball_normed (x : X) {r : ℝ} (hr : 0 ≤ r) :
    ediam (ball x r) = ENNReal.ofReal (2 * r) := by
  have htop : ediam (ball x r) ≠ ⊤ := isBounded_ball.ediam_ne_top
  rw [← ENNReal.ofReal_toReal htop, ← Metric.diam, diam_ball_eq x hr]

/-- A `δ`-separated finite subset of `F` gives a packing by balls of radius `δ/2`. -/
theorem card_mul_weight_le_actualGaugePackingContent (g : Gauge) (F : Set X) {δ : ℝ}
    (hδ : 0 < δ) (S : Finset X) (hSF : (S : Set X) ⊆ F)
    (hsep : (S : Set X).Pairwise (fun a b => δ ≤ dist a b)) :
    (S.card : ℝ≥0∞) * g.weight (ENNReal.ofReal δ) ≤
      actualGaugePackingContent g F (ENNReal.ofReal δ) := by
  classical
  let P : Set (X × ℝ) := (fun a => (a, δ / 2)) '' (S : Set X)
  have hdiam : ∀ a : X, ediam (ball a (δ / 2)) = ENNReal.ofReal δ := by
    intro a
    rw [ediam_ball_normed a (by positivity)]
    congr 1; ring
  have hP : ActualGaugePackingFamily F (ENNReal.ofReal δ) P := by
    refine ⟨(S.finite_toSet.image _).countable, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨hSF ha, by positivity, (hdiam a).le⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have hab : a ≠ b := fun h => hne (by rw [h])
      exact ball_disjoint_ball (by have := hsep ha hb hab; linarith)
  have hinj : Set.InjOn (fun a : X => (a, δ / 2)) (S : Set X) := by
    intro a _ b _ h
    simpa using congrArg Prod.fst h
  have hsum : ∑' p : P, g.weight (ediam (ball p.1.1 p.1.2)) =
      (S.card : ℝ≥0∞) * g.weight (ENNReal.ofReal δ) := by
    have hcongr : ∀ p : P, g.weight (ediam (ball p.1.1 p.1.2)) =
        g.weight (ENNReal.ofReal δ) := by
      rintro ⟨_, ⟨a, _, rfl⟩⟩
      simp only
      rw [hdiam a]
    rw [tsum_congr hcongr, ENNReal.tsum_const]
    congr 1
    change ((P.encard : ℕ∞) : ℝ≥0∞) = _
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
    rfl
  rw [← hsum]
  unfold actualGaugePackingContent
  exact le_iSup₂_of_le (f := fun (F' : Set (X × ℝ))
    (_ : ActualGaugePackingFamily F (ENNReal.ofReal δ) F') =>
      ∑' p : F', g.weight (ediam (ball p.1.1 p.1.2))) P hP le_rfl

/-- Covering number times gauge is at most the actual-diameter packing content at the
same scale, in a nontrivial real normed space. -/
theorem openBallCoveringNumber_mul_weight_le_actualGaugePackingContent (g : Gauge)
    (F : Set X) {δ : ℝ} (hδ : 0 < δ) :
    openBallCoveringNumber F δ * g.weight (ENNReal.ofReal δ) ≤
      actualGaugePackingContent g F (ENNReal.ofReal δ) := by
  classical
  have hw0 : g.weight (ENNReal.ofReal δ) ≠ 0 :=
    (g.pos_finite _ (by simpa using hδ) ENNReal.ofReal_lt_top).1.ne'
  by_cases hall : ∀ m : ℕ, ∃ S : Finset X, (S : Set X) ⊆ F ∧ S.card = m ∧
      (S : Set X).Pairwise (fun a b => δ ≤ dist a b)
  · have htop : actualGaugePackingContent g F (ENNReal.ofReal δ) = ⊤ := by
      refine top_le_iff.mp ?_
      calc (⊤ : ℝ≥0∞) = (⊤ : ℝ≥0∞) * g.weight (ENNReal.ofReal δ) :=
            (ENNReal.top_mul hw0).symm
        _ = (⨆ m : ℕ, (m : ℝ≥0∞)) * g.weight (ENNReal.ofReal δ) := by
            rw [ENNReal.iSup_natCast]
        _ = ⨆ m : ℕ, (m : ℝ≥0∞) * g.weight (ENNReal.ofReal δ) := ENNReal.iSup_mul _ _
        _ ≤ _ := iSup_le fun m => by
            obtain ⟨S, hSF, hcard, hsep⟩ := hall m
            have := card_mul_weight_le_actualGaugePackingContent g F hδ S hSF hsep
            rwa [hcard] at this
    rw [htop]; exact le_top
  · push Not at hall
    obtain ⟨m, hm⟩ := hall
    rcases exists_separated_or_cover F hδ m with ⟨S, hSF, hcard, hsep⟩ | ⟨S, hSF, hsep, hcov⟩
    · exact absurd hsep (hm S hSF hcard)
    · have hN : openBallCoveringNumber F δ ≤ (S.card : ℝ≥0∞) := by
        unfold openBallCoveringNumber
        refine iInf_le_of_le (S : Set X) (iInf_le_of_le hcov ?_)
        rw [Set.encard_coe_eq_coe_finsetCard]
        rfl
      exact (mul_le_mul_of_nonneg_right hN bot_le).trans
        (card_mul_weight_le_actualGaugePackingContent g F hδ S hSF hsep)

/-- **Lutz–Lutz–Mayordomo, Lemma 2.3(1)** in every nontrivial real normed space, for every
gauge family: the infimum over countable covers of the largest upper gauged Minkowski
dimension of a piece is at most the actual-diameter gauged packing dimension. The printed
doubling hypothesis is not needed here. -/
theorem coverUpperMinkowskiIndex_le_actualGaugePackingDimension (φ : GaugeFamily)
    (E : Set X) :
    coverUpperMinkowskiIndex φ E ≤ actualGaugePackingDimension φ E :=
  coverUpperMinkowskiIndex_le_actualGaugePackingDimension_of_comparison φ E
    (fun _s F _ hr => openBallCoveringNumber_mul_weight_le_actualGaugePackingContent _ F hr)

/-- The printed form, with its doubling hypothesis, in every nontrivial real normed space. -/
theorem lutzLutzMayordomo_lemma23_part1_normed (φ : GaugeFamily) (_hφ : GaugeScaleDoubling φ)
    (E : Set X) :
    coverUpperMinkowskiIndex φ E ≤ actualGaugePackingDimension φ E :=
  coverUpperMinkowskiIndex_le_actualGaugePackingDimension φ E

end Normed

section Counterexample

/-- The reals with the discrete metric (distance `1` between distinct points). -/
def DiscreteReal : Type := ℝ

open Classical in
noncomputable instance : MetricSpace DiscreteReal where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · simp only [hxz, ite_true]
      by_cases hzy : z = y
      · simp [hzy]
      · simp [hzy, Ne.symm hzy]
    · simp only [hxz, ite_false]
      by_cases hxy : x = y
      · simp [hxy, show ¬ y = z from hxy ▸ hxz]
      · simp only [hxy, ite_false]
        split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hxy
    simp [hxy] at h

open Classical in
theorem discreteReal_dist_of_ne {x y : DiscreteReal} (h : x ≠ y) : dist x y = 1 := by
  change (if x = y then (0 : ℝ) else 1) = 1
  simp [h]

/-- In the discrete reals, a set of actual diameter below `1` is a subsingleton. -/
theorem discreteReal_ediam_eq_zero {S : Set DiscreteReal} (h : ediam S < 1) :
    ediam S = 0 := by
  apply Set.Subsingleton.ediam_eq
  intro x hx y hy
  by_contra hxy
  have h1 : edist x y = 1 := by
    rw [edist_dist, discreteReal_dist_of_ne hxy]; simp
  have := edist_le_ediam_of_mem hx hy
  rw [h1] at this
  exact (not_le_of_gt h) this

/-- Small open balls in the discrete reals are contained in their centre. -/
theorem discreteReal_ball_subset {c : DiscreteReal} {r : ℝ} (hr : r ≤ 1) :
    ball c r ⊆ {c} := by
  intro y hy
  by_contra hyc
  rw [mem_ball, discreteReal_dist_of_ne hyc] at hy
  linarith

/-- Every gauge has zero actual-diameter packing premeasure on the discrete reals. -/
theorem discreteReal_actualGaugePackingPremeasure_eq_zero (g : Gauge)
    (E : Set DiscreteReal) : actualGaugePackingPremeasure g E = 0 := by
  refine le_antisymm ?_ bot_le
  unfold actualGaugePackingPremeasure
  refine iInf_le_of_le (1 / 2) (iInf_le_of_le (by norm_num) ?_)
  unfold actualGaugePackingContent
  refine iSup₂_le fun F hF => ?_
  refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun p => ?_)
  have hd : ediam (ball p.1.1 p.1.2) ≤ 1 / 2 := (hF.2.1 p.1 p.2).2.2
  have hz := discreteReal_ediam_eq_zero (hd.trans_lt (by norm_num))
  rw [hz, g.zero]

/-- On the discrete reals the actual-diameter packing dimension of every set is zero, for
every gauge family. -/
theorem discreteReal_actualGaugePackingDimension_eq_zero (φ : GaugeFamily)
    (E : Set DiscreteReal) : actualGaugePackingDimension φ E = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  have hzero : actualGaugePackingOuterMeasure (φ.gaugeAt ⟨ε, hε⟩) E = 0 := by
    refine le_antisymm ?_ bot_le
    unfold actualGaugePackingOuterMeasure
    refine iInf_le_of_le (fun _ => Set.univ) (iInf_le_of_le ?_ ?_)
    · intro x _; exact Set.mem_iUnion.mpr ⟨0, Set.mem_univ x⟩
    · simp [discreteReal_actualGaugePackingPremeasure_eq_zero]
  unfold actualGaugePackingDimension
  refine iInf_le_of_le ⟨ε, hε⟩ (iInf_le_of_le hzero ?_)
  simp

/-- An uncountable subset of the discrete reals has infinite upper gauged Minkowski
dimension, for every gauge family. -/
theorem discreteReal_gaugedUpperMinkowskiDimension_eq_top (φ : GaugeFamily)
    {V : Set DiscreteReal} (hV : ¬ V.Countable) :
    gaugedUpperMinkowskiDimension φ V = ⊤ := by
  have hN : ∀ r : ℝ, 0 < r → r ≤ 1 → openBallCoveringNumber V r = ⊤ := by
    intro r _ hr1
    unfold openBallCoveringNumber
    refine le_antisymm le_top (le_iInf fun C => le_iInf fun hC => ?_)
    have hVC : V ⊆ C := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ : ∃ c ∈ C, x ∈ ball c r := by
        have := hC hx
        simp only [Set.mem_iUnion] at this
        obtain ⟨c, hc, h⟩ := this
        exact ⟨c, hc, h⟩
      have := discreteReal_ball_subset hr1 hxc
      rw [Set.mem_singleton_iff] at this
      rw [this]; exact hc
    have hinf : C.Infinite := fun hfin => hV ((hfin.subset hVC).countable)
    rw [hinf.encard_eq]; simp
  have hlim : ∀ s : PositiveGaugeIndex,
      limsup (fun r : ℝ => openBallCoveringNumber V r *
        (φ.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] 0) = ⊤ := by
    intro s
    have hev : (fun r : ℝ => openBallCoveringNumber V r *
        (φ.gaugeAt s).weight (ENNReal.ofReal r)) =ᶠ[𝓝[>] 0] fun _ => ⊤ := by
      have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [h1, self_mem_nhdsWithin] with r hr1 hr0
      have hw : (φ.gaugeAt s).weight (ENNReal.ofReal r) ≠ 0 :=
        ((φ.gaugeAt s).pos_finite _ (by simpa using hr0) ENNReal.ofReal_lt_top).1.ne'
      simp only [hN r hr0 hr1.le]
      exact ENNReal.top_mul hw
    rw [limsup_congr hev, limsup_const]
  rw [gaugedUpperMinkowskiDimension_eq]
  simp [hlim]

/-- **Counterexample to Lutz–Lutz–Mayordomo, Lemma 2.3(1) for arbitrary metric spaces.**
On the reals with the discrete metric, for every gauge family, the packing dimension of the
whole space is `0` while the countable-cover Minkowski index is `∞`. -/
theorem discreteReal_lemma23_counterexample (φ : GaugeFamily) :
    actualGaugePackingDimension φ (Set.univ : Set DiscreteReal) = 0 ∧
      coverUpperMinkowskiIndex φ (Set.univ : Set DiscreteReal) = ⊤ := by
  refine ⟨discreteReal_actualGaugePackingDimension_eq_zero φ _, ?_⟩
  unfold coverUpperMinkowskiIndex
  refine le_antisymm le_top (le_iInf fun U => le_iInf fun hU => ?_)
  have hex : ∃ n, ¬ (U n).Countable := by
    by_contra hall
    push Not at hall
    have hc : (Set.univ : Set DiscreteReal).Countable :=
      (Set.countable_iUnion hall).mono hU
    exact Cardinal.not_countable_real hc
  obtain ⟨n, hn⟩ := hex
  exact le_iSup_of_le n (discreteReal_gaugedUpperMinkowskiDimension_eq_top φ hn).ge

/-- The power gauge family satisfies the printed doubling hypothesis of Lemma 2.3(1). -/
theorem powerGauge_gaugeScaleDoubling : GaugeScaleDoubling powerGauge := by
  intro s t hst
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (powerGauge_cross_parameter_scale_eventually s t hst)
  exact ⟨ENNReal.ofReal (2 ^ t.1), ENNReal.ofReal_ne_top, u, hu,
    fun δ hδ hδu => hsub ⟨hδ, hδu⟩⟩

/-- **Lutz–Lutz–Mayordomo, Lemma 2.3(1), as printed for arbitrary metric spaces, is false.** -/
theorem lutzLutzMayordomo_lemma23_part1_printed_false :
    ¬ (∀ (X : Type) [MetricSpace X] (φ : GaugeFamily), GaugeScaleDoubling φ →
        ∀ E : Set X, coverUpperMinkowskiIndex φ E ≤ actualGaugePackingDimension φ E) := by
  intro h
  have h1 := h DiscreteReal powerGauge powerGauge_gaugeScaleDoubling Set.univ
  obtain ⟨hP, hM⟩ := discreteReal_lemma23_counterexample powerGauge
  rw [hP, hM] at h1
  exact absurd h1 (by simp)

end Counterexample

end Kolmogorov.PointToSet
