/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.HyperspaceFiniteCovers
import EffectiveDimension.Hyperspace.GaugedMinkowskiDimension
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Local upper gauged Minkowski dimension of compact sets

Finite stability and a compact open cover establish the upper clause
of Lutz–Lutz–Mayordomo, Lemma D.6, for nonempty compact sets.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- Combining two finite covers also proves the inequality when either
covering number is infinite. -/
theorem lutzLutzMayordomo_openBallCoveringNumber_union_le (E F : Set X) (r : ℝ) :
    openBallCoveringNumber (E ∪ F) r ≤
      openBallCoveringNumber E r + openBallCoveringNumber F r := by
  classical
  by_cases hE : openBallCoveringNumber E r = ⊤
  · simp [hE]
  by_cases hF : openBallCoveringNumber F r = ⊤
  · simp [hF]
  obtain ⟨P, hP, hcP⟩ := openBallCoveringNumber_finset_attained E r hE
  obtain ⟨Q, hQ, hcQ⟩ := openBallCoveringNumber_finset_attained F r hF
  have hcover : ∀ x ∈ E ∪ F, ∃ c ∈ P ∪ Q, dist x c < r := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨c, hc, hd⟩ := hP x hx
      exact ⟨c, Finset.mem_union.mpr (Or.inl hc), hd⟩
    · obtain ⟨c, hc, hd⟩ := hQ x hx
      exact ⟨c, Finset.mem_union.mpr (Or.inr hc), hd⟩
  rw [hcP, hcQ]
  refine (openBallCoveringNumber_le_finset_card (E ∪ F) r
    (P ∪ Q) hcover).trans ?_
  exact_mod_cast (Finset.card_union_le P Q)

private abbrev lutzLutzMayordomoRadiusFilter : Filter ℝ := 𝓝[>] (0 : ℝ)

private noncomputable def lutzLutzMayordomoUpperMass (φ : GaugeFamily) (E : Set X)
    (s : PositiveGaugeIndex) (r : ℝ) : ℝ≥0∞ :=
  openBallCoveringNumber E r * (φ.gaugeAt s).weight (ENNReal.ofReal r)

private def lutzLutzMayordomoUpperZero (φ : GaugeFamily) (E : Set X)
    (s : PositiveGaugeIndex) : Prop :=
  limsup (lutzLutzMayordomoUpperMass φ E s) lutzLutzMayordomoRadiusFilter = 0

private theorem lutzLutzMayordomoUpperMinkowski_eq_inf (φ : GaugeFamily) (E : Set X) :
    gaugedUpperMinkowskiDimension φ E =
      ⨅ s : PositiveGaugeIndex, ⨅ (_ : lutzLutzMayordomoUpperZero φ E s),
        ENNReal.ofReal s.1 := rfl

private theorem lutzLutzMayordomoUpperZero_monoSet (φ : GaugeFamily)
    {E F : Set X} (hEF : E ⊆ F) (s : PositiveGaugeIndex)
    (hF : lutzLutzMayordomoUpperZero φ F s) : lutzLutzMayordomoUpperZero φ E s := by
  have hlim : limsup (lutzLutzMayordomoUpperMass φ E s) lutzLutzMayordomoRadiusFilter ≤
      limsup (lutzLutzMayordomoUpperMass φ F s) lutzLutzMayordomoRadiusFilter :=
    limsup_le_limsup (Eventually.of_forall fun r =>
      mul_le_mul' (openBallCoveringNumber_mono hEF r) le_rfl)
  change limsup (lutzLutzMayordomoUpperMass φ F s) lutzLutzMayordomoRadiusFilter = 0 at hF
  exact le_antisymm (hlim.trans_eq hF) bot_le

private theorem lutzLutzMayordomoOfRealRadius_tendsto :
    Tendsto ENNReal.ofReal lutzLutzMayordomoRadiusFilter (𝓝 (0 : ℝ≥0∞)) := by
  simpa using ENNReal.tendsto_ofReal (tendsto_id.mono_left
    (show lutzLutzMayordomoRadiusFilter ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds))

private theorem lutzLutzMayordomoUpperZero_monoParameter (φ : GaugeFamily)
    (E : Set X) {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (hs : lutzLutzMayordomoUpperZero φ E s) : lutzLutzMayordomoUpperZero φ E t := by
  have hsmall := lutzLutzMayordomoOfRealRadius_tendsto.eventually
    (φ.little_o s t hst (1 : ℝ≥0) (by norm_num))
  have hmass : ∀ᶠ r : ℝ in lutzLutzMayordomoRadiusFilter,
      lutzLutzMayordomoUpperMass φ E t r ≤ lutzLutzMayordomoUpperMass φ E s r := by
    filter_upwards [hsmall] with r hr
    have hw : (φ.gaugeAt t).weight (ENNReal.ofReal r) ≤
        (φ.gaugeAt s).weight (ENNReal.ofReal r) := by
      simpa only [ENNReal.coe_one, one_mul] using hr
    exact mul_le_mul' le_rfl hw
  have hlim := limsup_le_limsup hmass
  change limsup (lutzLutzMayordomoUpperMass φ E s) lutzLutzMayordomoRadiusFilter = 0 at hs
  exact le_antisymm (hlim.trans_eq hs) bot_le

private theorem lutzLutzMayordomoUpperZero_tendsto (φ : GaugeFamily)
    (E : Set X) (s : PositiveGaugeIndex) (h : lutzLutzMayordomoUpperZero φ E s) :
    Tendsto (lutzLutzMayordomoUpperMass φ E s) lutzLutzMayordomoRadiusFilter (𝓝 0) := by
  change limsup (lutzLutzMayordomoUpperMass φ E s) lutzLutzMayordomoRadiusFilter = 0 at h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (not_lt_zero ha).elim
  · intro a ha
    refine eventually_lt_of_limsup_lt ?_ (by isBoundedDefault)
    rw [h]
    exact ha

private theorem lutzLutzMayordomoUpperZero_union (φ : GaugeFamily) (E F : Set X)
    (s : PositiveGaugeIndex)
    (hE : lutzLutzMayordomoUpperZero φ E s) (hF : lutzLutzMayordomoUpperZero φ F s) :
    lutzLutzMayordomoUpperZero φ (E ∪ F) s := by
  have he : ∀ r : ℝ, lutzLutzMayordomoUpperMass φ (E ∪ F) s r ≤
      lutzLutzMayordomoUpperMass φ E s r + lutzLutzMayordomoUpperMass φ F s r := by
    intro r
    unfold lutzLutzMayordomoUpperMass
    calc
      _ ≤ (openBallCoveringNumber E r + openBallCoveringNumber F r) *
          (φ.gaugeAt s).weight (ENNReal.ofReal r) :=
        mul_le_mul' (lutzLutzMayordomo_openBallCoveringNumber_union_le E F r) le_rfl
      _ = _ := add_mul _ _ _
  have hlim : limsup (lutzLutzMayordomoUpperMass φ (E ∪ F) s) lutzLutzMayordomoRadiusFilter ≤
      limsup (lutzLutzMayordomoUpperMass φ E s + lutzLutzMayordomoUpperMass φ F s) lutzLutzMayordomoRadiusFilter :=
    limsup_le_limsup (Eventually.of_forall he)
  have hzero : limsup (lutzLutzMayordomoUpperMass φ E s + lutzLutzMayordomoUpperMass φ F s)
      lutzLutzMayordomoRadiusFilter = 0 := by
    rw [ENNReal.limsup_add_of_left_tendsto_zero
      (lutzLutzMayordomoUpperZero_tendsto φ E s hE)]
    exact hF
  exact le_antisymm (hlim.trans_eq hzero) bot_le

private theorem lutzLutzMayordomoUpperMinkowski_le_of_zero (φ : GaugeFamily)
    (E : Set X) (s : PositiveGaugeIndex) (hs : lutzLutzMayordomoUpperZero φ E s) :
    gaugedUpperMinkowskiDimension φ E ≤ ENNReal.ofReal s.1 := by
  rw [lutzLutzMayordomoUpperMinkowski_eq_inf]
  exact iInf_le_of_le s (iInf_le _ hs)

private theorem lutzLutzMayordomoUpperZero_of_dimension_lt (φ : GaugeFamily)
    (E : Set X) (s : PositiveGaugeIndex)
    (hs : gaugedUpperMinkowskiDimension φ E < ENNReal.ofReal s.1) :
    lutzLutzMayordomoUpperZero φ E s := by
  by_contra hzero
  have hge : ENNReal.ofReal s.1 ≤ gaugedUpperMinkowskiDimension φ E := by
    rw [lutzLutzMayordomoUpperMinkowski_eq_inf]
    refine le_iInf fun t => le_iInf fun ht => ?_
    by_cases hst : s.1 ≤ t.1
    · exact ENNReal.ofReal_le_ofReal hst
    · exact (hzero (lutzLutzMayordomoUpperZero_monoParameter φ E
        (lt_of_not_ge hst) ht)).elim
  exact (not_le_of_gt hs) hge

/-- Monotonicity does not require boundedness or a scale condition. -/
theorem lutzLutzMayordomo_gaugedUpperMinkowski_mono (φ : GaugeFamily)
    {E F : Set X} (hEF : E ⊆ F) :
    gaugedUpperMinkowskiDimension φ E ≤ gaugedUpperMinkowskiDimension φ F := by
  rw [lutzLutzMayordomoUpperMinkowski_eq_inf φ F]
  refine le_iInf fun s => le_iInf fun hs => ?_
  exact lutzLutzMayordomoUpperMinkowski_le_of_zero φ E s
    (lutzLutzMayordomoUpperZero_monoSet φ hEF s hs)

/-- The empty set has zero upper gauged Minkowski dimension. -/
theorem lutzLutzMayordomo_gaugedUpperMinkowski_empty (φ : GaugeFamily) :
    gaugedUpperMinkowskiDimension φ (∅ : Set X) = 0 := by
  apply le_antisymm ?_ bot_le
  refine le_of_forall_gt_imp_ge_of_dense fun u hu => ?_
  by_cases htop : u = ⊤
  · rw [htop]
    exact le_top
  let s : PositiveGaugeIndex := ⟨u.toReal, ENNReal.toReal_pos (ne_of_gt hu) htop⟩
  have hs : lutzLutzMayordomoUpperZero φ (∅ : Set X) s := by
    have h0 : lutzLutzMayordomoUpperMass φ (∅ : Set X) s = fun _ => 0 := by
      funext r
      unfold lutzLutzMayordomoUpperMass
      rw [openBallCoveringNumber_empty, zero_mul]
    change limsup (lutzLutzMayordomoUpperMass φ (∅ : Set X) s) lutzLutzMayordomoRadiusFilter = 0
    rw [h0]
    exact limsup_const 0
  calc
    _ ≤ ENNReal.ofReal s.1 := lutzLutzMayordomoUpperMinkowski_le_of_zero φ _ s hs
    _ = u := ENNReal.ofReal_toReal htop

/-- Upper gauged Minkowski dimension is finitely stable for every gauge
family, with no doubling or finiteness assumption. -/
theorem lutzLutzMayordomo_gaugedUpperMinkowski_union (φ : GaugeFamily) (E F : Set X) :
    gaugedUpperMinkowskiDimension φ (E ∪ F) =
      max (gaugedUpperMinkowskiDimension φ E)
        (gaugedUpperMinkowskiDimension φ F) := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun u hu => ?_
    by_cases htop : u = ⊤
    · rw [htop]
      exact le_top
    have hu0 : 0 < u := lt_of_le_of_lt bot_le hu
    let s : PositiveGaugeIndex :=
      ⟨u.toReal, ENNReal.toReal_pos (ne_of_gt hu0) htop⟩
    have hs : ENNReal.ofReal s.1 = u := ENNReal.ofReal_toReal htop
    have hE : gaugedUpperMinkowskiDimension φ E < ENNReal.ofReal s.1 := by
      rw [hs]
      exact (le_max_left _ _).trans_lt hu
    have hF : gaugedUpperMinkowskiDimension φ F < ENNReal.ofReal s.1 := by
      rw [hs]
      exact (le_max_right _ _).trans_lt hu
    calc
      _ ≤ ENNReal.ofReal s.1 := lutzLutzMayordomoUpperMinkowski_le_of_zero φ _ s
        (lutzLutzMayordomoUpperZero_union φ E F s
          (lutzLutzMayordomoUpperZero_of_dimension_lt φ E s hE)
          (lutzLutzMayordomoUpperZero_of_dimension_lt φ F s hF))
      _ = u := hs
  · exact max_le (lutzLutzMayordomo_gaugedUpperMinkowski_mono φ Set.subset_union_left)
      (lutzLutzMayordomo_gaugedUpperMinkowski_mono φ Set.subset_union_right)

private theorem lutzLutzMayordomo_gaugedUpperMinkowski_finset_union_lt
    {ι : Type*} (φ : GaugeFamily) (S : ι → Set X) (D : ℝ≥0∞)
    (hD : 0 < D) (hS : ∀ i, gaugedUpperMinkowskiDimension φ (S i) < D)
    (I : Finset ι) :
    gaugedUpperMinkowskiDimension φ (⋃ i ∈ I, S i) < D := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have he : (⋃ i ∈ (∅ : Finset ι), S i) = ∅ := by simp
    rw [he, lutzLutzMayordomo_gaugedUpperMinkowski_empty]
    exact hD
  | @insert i I _ ih =>
    have he : (⋃ j ∈ insert i I, S j) = S i ∪ (⋃ j ∈ I, S j) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.mp hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl hmem
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, hmem⟩)
      · intro hx
        rcases hx with hx | hx
        · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hx⟩
        · obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hmem⟩
    rw [he, lutzLutzMayordomo_gaugedUpperMinkowski_union]
    exact max_lt_iff.mpr ⟨hS i, ih⟩

/-- Lemma D.6(2) for a nonempty compact set, also when the upper
gauged Minkowski dimension is infinite. -/
theorem lutzLutzMayordomo_exists_local_full_upperMinkowski (φ : GaugeFamily)
    (E : Set X) (hcompact : IsCompact E) (hne : E.Nonempty) :
    ∃ x ∈ E, ∀ r : ℝ, 0 < r →
      gaugedUpperMinkowskiDimension φ (E ∩ Metric.ball x r) =
        gaugedUpperMinkowskiDimension φ E := by
  classical
  by_contra hnone
  have hbad (x : E) : ∃ r : ℝ, 0 < r ∧
      gaugedUpperMinkowskiDimension φ (E ∩ Metric.ball (x : X) r) <
        gaugedUpperMinkowskiDimension φ E := by
    by_contra h
    apply hnone
    refine ⟨x.val, x.property, ?_⟩
    intro r hr
    apply le_antisymm
    · exact lutzLutzMayordomo_gaugedUpperMinkowski_mono φ Set.inter_subset_left
    · exact le_of_not_gt (fun hh => h ⟨r, hr, hh⟩)
  choose rad hrad hlow using hbad
  have hD : 0 < gaugedUpperMinkowskiDimension φ E := by
    obtain ⟨x, hx⟩ := hne
    exact lt_of_le_of_lt bot_le (hlow ⟨x, hx⟩)
  have hcover : E ⊆ ⋃ x : E, Metric.ball (x : X) (rad x) := by
    intro x hx
    exact Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad ⟨x, hx⟩)⟩
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover
    (fun x : E => Metric.ball (x : X) (rad x))
    (fun _ => Metric.isOpen_ball) hcover
  have hcov : E ⊆ ⋃ x ∈ I, E ∩ Metric.ball (x : X) (rad x) := by
    intro x hx
    obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.mp (hI hx)
    exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨hx, hmem⟩⟩
  have hstrict := lutzLutzMayordomo_gaugedUpperMinkowski_finset_union_lt φ
    (fun x : E => E ∩ Metric.ball (x : X) (rad x))
    (gaugedUpperMinkowskiDimension φ E) hD hlow I
  exact (not_lt_of_ge (lutzLutzMayordomo_gaugedUpperMinkowski_mono φ hcov)) hstrict

/-- The literal existential clauses of Lemma D.6 already fail on the
empty compact set. The nonempty lower-dimensional failure is separate. -/
theorem lutzLutzMayordomo_localMinkowski_empty_counterexample (φ : GaugeFamily) :
    IsCompact (∅ : Set ℝ) ∧
      (¬ ∃ x ∈ (∅ : Set ℝ), ∀ r : ℝ, 0 < r →
        gaugedLowerMinkowskiDimension φ ((∅ : Set ℝ) ∩ Metric.ball x r) =
          gaugedLowerMinkowskiDimension φ (∅ : Set ℝ)) ∧
      (¬ ∃ x ∈ (∅ : Set ℝ), ∀ r : ℝ, 0 < r →
        gaugedUpperMinkowskiDimension φ ((∅ : Set ℝ) ∩ Metric.ball x r) =
          gaugedUpperMinkowskiDimension φ (∅ : Set ℝ)) := by
  simp

end Kolmogorov.PointToSet
