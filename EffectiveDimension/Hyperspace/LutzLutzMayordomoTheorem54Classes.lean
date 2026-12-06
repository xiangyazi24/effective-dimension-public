/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedTreePacking

/-!
# Lutz–Lutz–Mayordomo, Theorem 5.4: scale classes of packings

Preparatory facts for the direct proof of Theorem 5.4 of Lutz–Lutz–Mayordomo,
*Extending the Reach of the Point-to-Set Principle* (arXiv:2004.07798v3).

* The actual-diameter packing outer measure is `OuterMeasure.ofFunction` of the
  premeasure, so it is countably subadditive and bounded by the premeasure.
* `exists_fatPack` (Lemma A): positive premeasure at gauge `g_t` gives, at
  arbitrarily fine scale classes `r`, finite disjoint ball families centred in the set,
  with diameters at most `a r`, each ball holding a point farther than `a (r+1) / 2`
  from its centre, and at least `1 / g_u (a (r+1))` balls.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

namespace LutzLutzMayordomoTheorem54

variable {X : Type*} [MetricSpace X]

/-! ## The outer measure -/

theorem content_empty (g : Gauge) (δ : ℝ≥0∞) :
    actualGaugePackingContent g (∅ : Set X) δ = 0 := by
  refine le_antisymm (iSup₂_le fun F hF => ?_) zero_le
  have hF0 : F = ∅ := Set.eq_empty_of_forall_notMem fun p hp => (hF.2.1 p hp).1
  subst hF0
  simp

theorem premeasure_empty (g : Gauge) :
    actualGaugePackingPremeasure g (∅ : Set X) = 0 :=
  le_antisymm ((iInf₂_le 1 one_pos).trans (content_empty g 1).le) zero_le

/-- The actual-diameter packing outer measure as a Mathlib outer measure. -/
def packOM (g : Gauge) : OuterMeasure X :=
  OuterMeasure.ofFunction (actualGaugePackingPremeasure g) (premeasure_empty g)

theorem packOM_apply (g : Gauge) (E : Set X) :
    packOM g E = actualGaugePackingOuterMeasure g E := rfl

theorem om_le_premeasure (g : Gauge) (E : Set X) :
    actualGaugePackingOuterMeasure g E ≤ actualGaugePackingPremeasure g E :=
  OuterMeasure.ofFunction_le (m_empty := premeasure_empty g) E

theorem om_mono (g : Gauge) {A B : Set X} (h : A ⊆ B) :
    actualGaugePackingOuterMeasure g A ≤ actualGaugePackingOuterMeasure g B :=
  measure_mono (μ := packOM g) h

theorem om_iUnion_le (g : Gauge) (A : ℕ → Set X) :
    actualGaugePackingOuterMeasure g (⋃ i, A i) ≤
      ∑' i, actualGaugePackingOuterMeasure g (A i) :=
  measure_iUnion_le (μ := packOM g) A

theorem om_union_le (g : Gauge) (A B : Set X) :
    actualGaugePackingOuterMeasure g (A ∪ B) ≤
      actualGaugePackingOuterMeasure g A + actualGaugePackingOuterMeasure g B :=
  measure_union_le (μ := packOM g) A B

theorem premeasure_pos_of_om_pos (g : Gauge) {A : Set X}
    (h : 0 < actualGaugePackingOuterMeasure g A) : 0 < actualGaugePackingPremeasure g A :=
  lt_of_lt_of_le h (om_le_premeasure g A)

/-! ## Fat packings in a scale class -/

/-- A finite disjoint family of balls centred in `A` at scale class `r` for the
radii `a`: radii at most `2 a r`, diameters at most `a r`, and each ball holding a
point at distance at least `c * a (r+1)` from its centre. -/
structure FatPack (a : ℕ → ℝ) (A : Set X) (r n : ℕ) (c : ℝ) where
  z : Fin n → X
  ρ : Fin n → ℝ
  y : Fin n → X
  mem : ∀ i, z i ∈ A
  pos : ∀ i, 0 < ρ i
  rad_le : ∀ i, ρ i ≤ 2 * a r
  diam_le : ∀ i, ediam (ball (z i) (ρ i)) ≤ ENNReal.ofReal (a r)
  y_mem : ∀ i, dist (y i) (z i) < ρ i
  y_far : ∀ i, c * a (r + 1) ≤ dist (y i) (z i)
  disj : ∀ i j, i ≠ j → Disjoint (ball (z i) (ρ i)) (ball (z j) (ρ j))

theorem ball_min_eq {z : X} {ρ c : ℝ} (hc : 0 < c)
    (hd : ediam (ball z ρ) ≤ ENNReal.ofReal c) (hρ : 0 < ρ) :
    ball z (min ρ (2 * c)) = ball z ρ := by
  refine Subset.antisymm (ball_subset_ball (min_le_left _ _)) fun w hw => ?_
  have hz : z ∈ ball z ρ := mem_ball_self hρ
  have h1 : edist w z ≤ ENNReal.ofReal c := (edist_le_ediam_of_mem hw hz).trans hd
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hc.le] at h1
  rw [mem_ball] at hw ⊢
  exact lt_min hw (by linarith)

theorem exists_far_of_lt_ediam {z : X} {ρ c : ℝ}
    (h : ENNReal.ofReal c < ediam (ball z ρ)) :
    ∃ y ∈ ball z ρ, c / 2 < dist y z := by
  by_contra hne
  push Not at hne
  refine (not_le.mpr h) (ediam_le fun p hp q hq => ?_)
  have h1 := hne p hp
  have h2 := hne q hq
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have := dist_triangle p z q
  rw [dist_comm z q] at this
  linarith

/-- **Lemma A.** If the premeasure of `A` at gauge `gt` is positive and the weights
`gt (a r) / gu (a (r+1))` are summable, then at arbitrarily fine scale classes there
are fat packings of `A` with at least `1 / gu (a (r+1))` balls. -/
theorem exists_fatPack (gt gu : Gauge) (a : ℕ → ℝ) (ha : ∀ r, 0 < a r)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hsum : ∑' r, gt.weight (ENNReal.ofReal (a r)) /
      gu.weight (ENNReal.ofReal (a (r + 1))) ≠ ⊤)
    {A : Set X} (hA : 0 < actualGaugePackingPremeasure gt A) (r₀ : ℕ) :
    ∃ r ≥ r₀, ∃ n, Nonempty (FatPack a A r n (1 / 2)) ∧
      1 ≤ (n : ℝ≥0∞) * gu.weight (ENNReal.ofReal (a (r + 1))) := by
  classical
  set b : ℕ → ℝ≥0∞ := fun r => gt.weight (ENNReal.ofReal (a r)) /
      gu.weight (ENNReal.ofReal (a (r + 1))) with hb
  have htail := ENNReal.tendsto_sum_nat_add b hsum
  obtain ⟨N, hNlt, hNr⟩ :=
    ((htail.eventually (gt_mem_nhds hA)).and (eventually_ge_atTop r₀)).exists
  set T := ∑' k, b (k + N) with hT
  set δ := ENNReal.ofReal (a N) with hδ
  have hδpos : 0 < δ := ENNReal.ofReal_pos.mpr (ha N)
  have hcont : T < actualGaugePackingContent gt A δ :=
    lt_of_lt_of_le hNlt (iInf₂_le δ hδpos)
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp hcont
  obtain ⟨hF, hFs⟩ := lt_iSup_iff.mp hF
  rw [ENNReal.tsum_eq_iSup_sum] at hFs
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hFs
  set d : F → ℝ≥0∞ := fun p => ediam (ball p.1.1 p.1.2) with hd
  have hdδ : ∀ p : F, d p ≤ δ := fun p => (hF.2.1 p.1 p.2).2.2
  have hex : ∀ p : F, d p ≠ 0 → ∃ k, ENNReal.ofReal (a (N + k + 1)) < d p := by
    intro p hp
    have hlim : Tendsto (fun k => ENNReal.ofReal (a (N + k + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => a (N + k + 1)) atTop (𝓝 0) :=
        ha0.comp (tendsto_atTop_mono (fun k => show k ≤ N + k + 1 by omega) tendsto_id)
      simpa using (ENNReal.tendsto_ofReal h1)
    exact (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hp))).exists
  let cls : F → ℕ := fun p => if h : d p ≠ 0 then Nat.find (hex p h) else 0
  have hcls_lt : ∀ p : F, d p ≠ 0 → ENNReal.ofReal (a (N + cls p + 1)) < d p := by
    intro p hp
    simp only [cls, dite_eq_left hp]
    exact Nat.find_spec (hex p hp)
  have hcls_le : ∀ p : F, d p ≠ 0 → d p ≤ ENNReal.ofReal (a (N + cls p)) := by
    intro p hp
    have hc : cls p = Nat.find (hex p hp) := by simp only [cls, dite_eq_left hp]
    rcases hk : cls p with _ | k
    · simpa using hdδ p
    · have hmin := Nat.find_min (hex p hp) (show k < Nat.find (hex p hp) by omega)
      push Not at hmin
      rw [show N + (k + 1) = N + k + 1 by omega]
      exact hmin
  set s' := s.filter (fun p => d p ≠ 0) with hs'
  have hsum' : ∑ p ∈ s, gt.weight (d p) = ∑ p ∈ s', gt.weight (d p) := by
    rw [hs', Finset.sum_filter_of_ne]
    intro p _ hne hp0
    exact hne (by rw [hp0, gt.zero])
  have hexists : ∃ k, 1 ≤ ((s'.filter fun p => cls p = k).card : ℝ≥0∞) *
      gu.weight (ENNReal.ofReal (a (N + k + 1))) := by
    by_contra hno
    push Not at hno
    have hbound : ∀ k, ∑ p ∈ s'.filter (fun p => cls p = k), gt.weight (d p) ≤
        b (k + N) := by
      intro k
      have h1 : ∑ p ∈ s'.filter (fun p => cls p = k), gt.weight (d p) ≤
          ((s'.filter fun p => cls p = k).card : ℝ≥0∞) *
            gt.weight (ENNReal.ofReal (a (N + k))) := by
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        refine gt.mono ?_
        have := hcls_le p hp.1.2
        rwa [hp.2] at this
      have hpos := gu.pos_finite (ENNReal.ofReal (a (N + k + 1)))
        (ENNReal.ofReal_pos.mpr (ha _)) ENNReal.ofReal_lt_top
      have h2 : gt.weight (ENNReal.ofReal (a (N + k))) =
          b (N + k) * gu.weight (ENNReal.ofReal (a (N + k + 1))) := by
        rw [hb, ENNReal.div_mul_cancel hpos.1.ne' hpos.2.ne]
      refine h1.trans ?_
      rw [h2, ← mul_assoc, mul_comm _ (b (N + k)), mul_assoc, add_comm k N]
      exact mul_le_of_le_one_right zero_le (hno k).le
    have hfib : ∑ p ∈ s', gt.weight (d p) =
        ∑ k ∈ s'.image cls, ∑ p ∈ s'.filter (fun p => cls p = k), gt.weight (d p) :=
      (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem cls hp) _).symm
    have : ∑ p ∈ s, gt.weight (d p) ≤ T := by
      rw [hsum', hfib]
      exact (Finset.sum_le_sum fun k _ => hbound k).trans
        (ENNReal.sum_le_tsum (f := fun k => b (k + N)) _)
    exact (not_le.mpr hs) this
  obtain ⟨k, hk⟩ := hexists
  set sk := s'.filter fun p => cls p = k with hsk
  have hmem : ∀ p ∈ sk, d p ≠ 0 ∧ cls p = k := fun p hp => by
    rw [hsk, Finset.mem_filter, hs', Finset.mem_filter] at hp
    exact ⟨hp.1.2, hp.2⟩
  set r := N + k with hr
  have hlo : ∀ p ∈ sk, ENNReal.ofReal (a (r + 1)) < d p := fun p hp => by
    have := hcls_lt p (hmem p hp).1
    rwa [(hmem p hp).2] at this
  have hhi : ∀ p ∈ sk, d p ≤ ENNReal.ofReal (a r) := fun p hp => by
    have := hcls_le p (hmem p hp).1
    rwa [(hmem p hp).2] at this
  have hy : ∀ p : F, p ∈ sk → ∃ y ∈ ball p.1.1 p.1.2, a (r + 1) / 2 < dist y p.1.1 :=
    fun p hp => exists_far_of_lt_ediam (hlo p hp)
  choose yf hyf_mem hyf_far using hy
  let e : Fin sk.card ≃ sk := sk.equivFin.symm
  have hball : ∀ i, ball (e i).1.1.1 (min (e i).1.1.2 (2 * a r)) = ball (e i).1.1.1 (e i).1.1.2 :=
    fun i => ball_min_eq (ha r) (hhi _ (e i).2) (hF.2.1 _ (e i).1.2).2.1
  refine ⟨r, by omega, sk.card, ⟨{
    z := fun i => (e i).1.1.1
    ρ := fun i => min (e i).1.1.2 (2 * a r)
    y := fun i => yf (e i).1 (e i).2
    mem := fun i => (hF.2.1 _ (e i).1.2).1
    pos := fun i => lt_min (hF.2.1 _ (e i).1.2).2.1 (by linarith [ha r])
    rad_le := fun i => min_le_right _ _
    diam_le := fun i => by rw [hball i]; exact hhi _ (e i).2
    y_mem := fun i => by
      have := hyf_mem _ (e i).2
      rw [← hball i, mem_ball] at this
      exact this
    y_far := fun i => by
      have := (hyf_far _ (e i).2).le
      linarith
    disj := fun i j hij => by
      rw [hball i, hball j]
      have hne : (e i).1.1 ≠ (e j).1.1 := by
        intro h
        exact hij (e.injective (Subtype.ext (Subtype.ext h)))
      exact hF.2.2 (e i).1.2 (e j).1.2 hne }⟩, hk⟩

/-! ## The summability hypothesis from a precision family -/

theorem precision_tail_ne_top (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    {u t : PositiveGaugeIndex} (hut : u.1 < t.1) :
    ∑' r, (φ.gaugeAt t).weight (ENNReal.ofReal (α.alpha u r : ℝ)) /
      (φ.gaugeAt u).weight (ENNReal.ofReal (α.alpha u (r + 1) : ℝ)) ≠ ⊤ := by
  set wt := (φ.gaugeAt t).weight
  set wu := (φ.gaugeAt u).weight
  set a : ℕ → ℝ := fun r => (α.alpha u r : ℝ)
  have ha : ∀ r, 0 < a r := fun r => by
    show (0:ℝ) < (α.alpha u r : ℝ); exact_mod_cast α.alpha_pos u r
  have hfin : ∀ (g : Gauge) r, g.weight (ENNReal.ofReal (a r)) ≠ ⊤ := fun g r =>
    (g.pos_finite _ (ENNReal.ofReal_pos.mpr (ha r)) ENNReal.ofReal_lt_top).2.ne
  have hposu : ∀ r, 0 < (wu (ENNReal.ofReal (a r))).toReal := fun r =>
    ENNReal.toReal_pos ((φ.gaugeAt u).pos_finite _ (ENNReal.ofReal_pos.mpr (ha r))
      ENNReal.ofReal_lt_top).1.ne' (hfin _ r)
  set br : ℕ → ℝ := fun r => (wt (ENNReal.ofReal (a r))).toReal /
    (wu (ENNReal.ofReal (a (r + 1)))).toReal
  have hbr0 : ∀ r, 0 ≤ br r := fun r => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  obtain ⟨M, hM, hnext⟩ := α.next_cost u
  have hcross := α.cross_summable u t hut
  have hsumm : Summable br := by
    refine Summable.of_norm_bounded_eventually (hcross.mul_left M) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hnext] with r hr
    rw [Real.norm_of_nonneg (hbr0 r)]
    have hr' : (wu (ENNReal.ofReal (a r))).toReal ≤
        M * (wu (ENNReal.ofReal (a (r + 1)))).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _ _)) hr
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le] at this
    have hA := hposu r
    have hB := hposu (r + 1)
    have hwt : 0 ≤ (wt (ENNReal.ofReal (a r))).toReal := ENNReal.toReal_nonneg
    show (wt (ENNReal.ofReal (a r))).toReal / (wu (ENNReal.ofReal (a (r + 1)))).toReal ≤
      M * ((wt (ENNReal.ofReal (a r))).toReal / (wu (ENNReal.ofReal (a r))).toReal)
    rw [div_le_iff₀ hB, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hA]
    calc (wt (ENNReal.ofReal (a r))).toReal * (wu (ENNReal.ofReal (a r))).toReal
        ≤ (wt (ENNReal.ofReal (a r))).toReal * (M * (wu (ENNReal.ofReal (a (r + 1)))).toReal) :=
          mul_le_mul_of_nonneg_left hr' hwt
      _ = _ := by ring
  have heq : ∀ r, wt (ENNReal.ofReal (a r)) / wu (ENNReal.ofReal (a (r + 1))) =
      ENNReal.ofReal (br r) := by
    intro r
    have hne : wu (ENNReal.ofReal (a (r + 1))) ≠ 0 :=
      ((φ.gaugeAt u).pos_finite _ (ENNReal.ofReal_pos.mpr (ha _)) ENNReal.ofReal_lt_top).1.ne'
    rw [ENNReal.ofReal_div_of_pos (hposu (r + 1)), ENNReal.ofReal_toReal (hfin _ _),
      ENNReal.ofReal_toReal (hfin _ _)]
  simp only [a] at heq
  rw [tsum_congr heq, ← ENNReal.ofReal_tsum_of_nonneg hbr0 hsumm]
  exact ENNReal.ofReal_ne_top

end LutzLutzMayordomoTheorem54

end

end Kolmogorov.PointToSet
