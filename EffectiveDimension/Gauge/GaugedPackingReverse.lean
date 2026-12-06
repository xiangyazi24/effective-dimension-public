/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedPackingTail
import EffectiveDimension.Gauge.GaugedPackingBins
import EffectiveDimension.Gauge.GaugedStrongCover

/-! # Corrected actual-diameter gauged packing reverse -/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- A packing with a diameter cutoff at the initial sample is bounded by
the sum of adjacent gauge ratios, using each ball's actual diameter to bin it. -/
theorem actualGaugePackingContent_le_adjacent_ratios
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (A : Set ℕ) (E : Set X) (s t : PositiveGaugeIndex) (N : ℕ)
    (h : ∀ x ∈ E, ∀ k ≥ N, gaugedPointMass P φ A x s (α.alpha s k : ℝ) ≤ 1) :
    actualGaugePackingContent (φ.gaugeAt t) E
        (ENNReal.ofReal (2*(α.alpha s N : ℝ))) ≤
      ∑' k : ℕ, (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s (k+N) : ℝ))) /
        (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s ((k+N)+1) : ℝ)) := by
  classical
  refine iSup₂_le (fun F hF => ?_)
  let a (j : ℕ) : ℝ := α.alpha s j
  let D (p : X × ℝ) : ℝ≥0∞ := ediam (ball p.1 p.2)
  let cost (p : F) := (φ.gaugeAt t).weight (D p.1)
  let S : Set F := {p | 0 < D p.1}
  have hsupport : Function.support cost ⊆ S := by
    intro p hp
    by_contra hn
    have hz : D p.1 = 0 := le_antisymm (le_of_not_gt hn) bot_le
    exact hp (by simp [cost, hz, (φ.gaugeAt t).zero])
  have hex (p : S) : ∃ k : ℕ,
      ENNReal.ofReal (2 * a ((k+N)+1)) ≤ D p.1.1 ∧
      D p.1.1 ≤ ENNReal.ofReal (2 * a (k+N)) := by
    have hdt : D p.1.1 ≠ ⊤ := ((hF.2.1 _ p.1.2).2.2.trans_lt ENNReal.ofReal_lt_top).ne
    have hd : 0 < (D p.1.1).toReal := ENNReal.toReal_pos (ne_of_gt p.2) hdt
    have heq := ENNReal.ofReal_toReal hdt
    have ha (j : ℕ) : 0 < a j := Rat.cast_pos.mpr (α.alpha_pos s j)
    obtain ⟨j,hj,hl,hu⟩ := gaugedPackingBin_exists a (α.alpha_zero s) N hd
      ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (ha N).le)).mp (heq.trans_le (hF.2.1 _ p.1.2).2.2))
    refine ⟨j-N, ?_⟩
    rw [Nat.sub_add_cancel hj, ← heq]
    exact ⟨ENNReal.ofReal_le_ofReal hl.le, ENNReal.ofReal_le_ofReal hu⟩
  choose idx hidx using hex
  let bin (k : ℕ) : Set (X × ℝ) := {p | ∃ q : S, q.1.1 = p ∧ idx q = k}
  have hpiece (k : ℕ) :
      (∑' p : idx ⁻¹' {k}, cost p.1.1) ≤
        (φ.gaugeAt t).weight (ENNReal.ofReal (2*a (k+N))) /
        (φ.gaugeAt s).weight (ENNReal.ofReal (a ((k+N)+1))) := by
    let e : (idx ⁻¹' {k} : Set S) ≃ bin k :=
      Equiv.ofBijective
        (fun p => ⟨p.1.1.1, ⟨p.1, rfl, p.2⟩⟩)
        ⟨fun p q he => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun u : bin k => u.val) he))),
          fun p => by
            obtain ⟨q,heq,hq⟩ := p.2
            exact ⟨⟨q,hq⟩, Subtype.ext heq⟩⟩
    change (∑' p : idx ⁻¹' {k}, (φ.gaugeAt t).weight (D (e p).1)) ≤ _
    rw [e.tsum_eq (fun p : bin k => (φ.gaugeAt t).weight (D p.1))]
    apply gaugedPackingBin_tsum_le P φ A s t _ _ (Rat.cast_pos.mpr (α.alpha_pos s _)) (bin k)
    · intro p hp q hq hne
      exact hF.2.2 (by obtain ⟨u,rfl,_⟩ := hp; exact u.1.2)
        (by obtain ⟨u,rfl,_⟩ := hq; exact u.1.2) hne
    · intro p hp
      obtain ⟨q,rfl,hq⟩ := hp
      have hkin := hidx q
      rw [hq] at hkin
      have hpF := hF.2.1 _ q.1.2
      exact ⟨hpF.2.1, hkin.1, hkin.2, h _ hpF.1 _ (by omega)⟩
  change (∑' p : F, cost p) ≤ _
  rw [← tsum_subtype_eq_of_support_subset hsupport,
    ← ENNReal.tsum_fiberwise (fun p : S => cost p.1) idx]
  exact ENNReal.tsum_le_tsum hpiece


/-- A set with small information mass at every sample beyond a common
cutoff has zero packing premeasure at any larger gauge parameter. -/
theorem actualGaugePackingPremeasure_zero_of_eventual_sample_mass
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (A : Set ℕ) (E : Set X)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1) (N₀ : ℕ)
    (h : ∀ x ∈ E, ∀ k ≥ N₀, gaugedPointMass P φ A x s (α.alpha s k : ℝ) ≤ 1) :
    actualGaugePackingPremeasure (φ.gaugeAt t) E = 0 := by
  obtain ⟨m, _, hm⟩ := α.next_cost s
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hm
  let d (n : ℕ) := ENNReal.ofReal (2*(α.alpha s n : ℝ))
  have hpos (j : ℕ) : 0 < (α.alpha s j : ℝ) := Rat.cast_pos.mpr (α.alpha_pos s j)
  have hd (n : ℕ) : 0 < d n := ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (hpos n))
  have hw (j : ℕ) := (φ.gaugeAt s).pos_finite (ENNReal.ofReal (α.alpha s j : ℝ))
    (ENNReal.ofReal_pos.mpr (hpos j)) ENNReal.ofReal_lt_top
  apply actualGaugePackingPremeasure_zero_of_radius_ratio_tails φ α hα hst E d hd
    (ENNReal.ofReal m) ENNReal.ofReal_ne_top
  filter_upwards [eventually_ge_atTop (max J N₀)] with n hn
  have hj : J ≤ n := (le_max_left _ _).trans hn
  have hn₀ : N₀ ≤ n := (le_max_right _ _).trans hn
  refine (actualGaugePackingContent_le_adjacent_ratios P φ α A E s t n
    (fun x hx k hk => h x hx k (hn₀.trans hk))).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  have h₁ := hw (k+n)
  have h₂ := hw (k+n+1)
  exact gaugedPackingBin_ratio_le h₁.1.ne' h₁.2.ne h₂.1.ne' h₂.2.ne
    (hJ (k+n) (hj.trans (Nat.le_add_left _ _)))

/-- If the effective strong dimension of every point is strictly below
an index, its classical packing outer measure is zero at any larger index.
This uses actual ball diameters and a radius-compatible precision family. -/
theorem actualGaugePackingOuterMeasure_zero_of_gaugedStrongPointDimension_lt
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (A : Set ℕ) (E : Set X)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (h : ∀ x ∈ E, gaugedStrongPointDimension P φ A x < ENNReal.ofReal s.1) :
    actualGaugePackingOuterMeasure (φ.gaugeAt t) E = 0 := by
  let U (N : ℕ) : Set X :=
    {x | x ∈ E ∧ ∀ k ≥ N, gaugedPointMass P φ A x s (α.alpha s k : ℝ) ≤ 1}
  apply actualGaugePackingOuterMeasure_zero_of_cover _ E U
  · intro x hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (gaugedStrongPointMass_eventually_le_one P φ α A x s (h x hx))
    exact Set.mem_iUnion.mpr ⟨N, hx, hN⟩
  · intro N
    exact actualGaugePackingPremeasure_zero_of_eventual_sample_mass P φ α hα A
      (U N) hst N (fun _ hx => hx.2)

/-- The actual-diameter packing dimension is bounded by the supremum of
oracle strong point dimensions for each oracle, if the precision family
is radius-compatible. This is the diameter-aware reverse in Theorem 4.2(ii). -/
theorem actualGaugePackingDimension_le_sup_gaugedStrongPointDimension_of_radiusCompatible
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (A : Set ℕ) (E : Set X) :
    actualGaugePackingDimension φ E ≤ ⨆ x ∈ E, gaugedStrongPointDimension P φ A x := by
  apply le_of_not_gt
  intro h
  obtain ⟨t, ht₀, ht, htd⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨s, hs₀, hs, hst⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
  have hspos : 0 < s := ENNReal.ofReal_pos.mp (bot_lt_of_lt hs)
  have htpos : 0 < t := ENNReal.ofReal_pos.mp (bot_lt_of_lt hst)
  let S : PositiveGaugeIndex := ⟨s, hspos⟩
  let T : PositiveGaugeIndex := ⟨t, htpos⟩
  have hST : S.1 < T.1 := (ENNReal.ofReal_lt_ofReal_iff htpos).mp hst
  have hz := actualGaugePackingOuterMeasure_zero_of_gaugedStrongPointDimension_lt
    P φ α hα A E hST (fun x hx => (le_iSup₂_of_le x hx le_rfl).trans_lt hs)
  exact not_lt_of_ge (iInf_le_of_le T (iInf_le_of_le hz le_rfl)) htd

end Kolmogorov.PointToSet
