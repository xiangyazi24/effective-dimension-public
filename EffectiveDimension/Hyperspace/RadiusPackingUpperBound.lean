/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.RadiusPackingMeasure
import EffectiveDimension.Hyperspace.GaugedMinkowskiCriticalIndex
import EffectiveDimension.Gauge.GaugedPackingBins

/-!
# Specified-radius packing dimension is at most the upper Minkowski dimension

Lutz, Lutz and Mayordomo (2023), Theorem 5.2, repaired proof, upper bound. Let `Ψ` be a gauge
family with a precision family satisfying the cross-parameter scale condition
`Ψ_t(2r) = O(Ψ_s(r))` for `s < t`. Then for every set `Z` of a metric space
`dim_P^{Ψ,SR} Z ≤ dim_M^Ψ Z`, where packings are by specified centre/radius pairs.

The packing balls are sorted into shells by their specified radius, using the precision
radii without any monotonicity assumption. The balls of one shell have centres at distance
at least the shell's lower radius, so there are at most `N(Z, α_{k+1}/2)` of them; the
precision-family summability makes the tails of the shell costs tend to zero uniformly over
all packings.
-/

namespace Kolmogorov.PointToSet

open Filter Metric
open scoped Topology ENNReal NNReal

variable {Y : Type*} [MetricSpace Y]

/-- Members of a disjoint ball family with radius above `2ε` have centres in distinct
`ε`-balls of any cover, so there are at most `N(Z, ε)` of them.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem encard_le_openBallCoveringNumber_of_large_radii {Z : Set Y} {F : Set (Y × ℝ)}
    (hF : IsDisjointMetricBallFamily Z F) {ε : ℝ} (T : Set F)
    (hT : ∀ a ∈ T, 2 * ε < a.1.2) :
    (T.encard : ℝ≥0∞) ≤ openBallCoveringNumber Z ε := by
  refine le_iInf₂ fun C hC => ?_
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hT0 : T = ∅ := Set.eq_empty_of_forall_notMem fun a _ => hY.false a.1.1
    simp [hT0]
  have hex : ∀ a : F, a ∈ T → ∃ c ∈ C, a.1.1 ∈ ball c ε := by
    intro a _
    have h := hC (hF.2.1 a.1 a.2).1
    simpa only [Set.mem_iUnion, exists_prop] using h
  choose! c hcC hca using hex
  have hmaps : Set.MapsTo c T C := fun a ha => hcC a ha
  have hinj : Set.InjOn c T := by
    intro a ha b hb hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have hdisj := hF.2.2 a.2 b.2 hne'
    have h1 : dist a.1.1 (c a) < ε := mem_ball.mp (hca a ha)
    have h2 : dist b.1.1 (c b) < ε := mem_ball.mp (hca b hb)
    have h3 : dist a.1.1 b.1.1 < 2 * ε := by
      have h4 := dist_triangle4 a.1.1 (c a) (c b) b.1.1
      have hcc : dist (c a) (c b) = 0 := by rw [hab, dist_self]
      rw [dist_comm (c b) b.1.1] at h4
      linarith
    have hb2 := hT b hb
    have hmem : a.1.1 ∈ ball b.1.1 b.1.2 := mem_ball.mpr (by linarith)
    have hmem' : a.1.1 ∈ ball a.1.1 a.1.2 := mem_ball_self (hF.2.1 a.1 a.2).2
    exact Set.disjoint_left.mp hdisj hmem' hmem
  exact ENat.toENNReal_le.mpr (Set.encard_le_encard_of_injOn hmaps hinj)

/-- Division of finite positive extended reals as the extended real of the quotient of the
real parts. Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem mul_inv_eq_ofReal_toReal_div {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hb0 : b ≠ 0) :
    a * b⁻¹ = ENNReal.ofReal (a.toReal / b.toReal) := by
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hb0 hb), ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]
  exact (div_eq_mul_inv _ _).symm

/-- The cost of one shell, in extended-real arithmetic: the number of balls times the weight
at the top of the shell is at most a constant times the ratio of adjacent gauge indices.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention), equation (4.9). -/
theorem shell_cost_le {n wu wv1 wv ww wt M M₁ M₂ : ℝ≥0∞} (hwv0 : wv ≠ 0) (hwvt : wv ≠ ⊤)
    (h1 : n * wu ≤ 1) (h2 : wv1 ≤ M₂ * wu) (h3 : wv ≤ M * wv1) (h4 : wt ≤ M₁ * ww) :
    n * wt ≤ M₁ * (M * M₂) * (ww * wv⁻¹) := by
  have hnv : n * wv ≤ M * M₂ :=
    calc n * wv ≤ n * (M * wv1) := by gcongr
      _ ≤ n * (M * (M₂ * wu)) := by gcongr
      _ = (M * M₂) * (n * wu) := by ring
      _ ≤ (M * M₂) * 1 := by gcongr
      _ = M * M₂ := mul_one _
  have hww : ww = wv * (ww * wv⁻¹) := by
    calc ww = (wv * wv⁻¹) * ww := by rw [ENNReal.mul_inv_cancel hwv0 hwvt, one_mul]
      _ = wv * (ww * wv⁻¹) := by ring
  calc n * wt ≤ n * (M₁ * ww) := by gcongr
    _ = M₁ * (n * (wv * (ww * wv⁻¹))) := by rw [← hww]; ring
    _ = M₁ * ((n * wv) * (ww * wv⁻¹)) := by ring
    _ ≤ M₁ * ((M * M₂) * (ww * wv⁻¹)) := by gcongr
    _ = M₁ * (M * M₂) * (ww * wv⁻¹) := by ring

/-- Sorting the balls of a specified-radius packing into precision shells bounds its total
cost by the sum of the shell bounds. Lutz–Lutz–Mayordomo (2023), Theorem 5.2
(specified-radius convention), equation (4.8). -/
theorem radiusPacking_tsum_le_shellSum (g : Gauge) {Z : Set Y} (a : ℕ → ℝ)
    (hat : Tendsto a atTop (𝓝 0)) (N : ℕ) {F : Set (Y × ℝ)} (hF : IsMetricPacking Z (a N) F)
    (B : ℕ → ℝ≥0∞)
    (hB : ∀ k, N ≤ k →
      openBallCoveringNumber Z (a (k + 1) / 2) * g.weight (ENNReal.ofReal (2 * a k)) ≤ B k) :
    ∑' p : F, g.weight (ENNReal.ofReal (2 * p.1.2)) ≤ ∑' j : ℕ, B (j + N) := by
  classical
  have hbin : ∀ p : Y × ℝ, p ∈ F →
      ∃ k : ℕ, N ≤ k ∧ 2 * a (k + 1) < 2 * p.2 ∧ 2 * p.2 ≤ 2 * a k := by
    intro p hp
    have hp2 : 0 < p.2 := (hF.1.2.1 p hp).2
    have hle : 2 * p.2 ≤ 2 * a N := by linarith [hF.2 p hp]
    exact gaugedPackingBin_exists a hat N (by linarith) hle
  choose! f hfN hf1 hf2 using hbin
  obtain ⟨G, hG⟩ : ∃ G : F → ℕ, ∀ p, G p = f p.1 := ⟨fun p => f p.1, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ≥0∞, ∀ k, h k =
      ((G ⁻¹' {k} : Set F).encard : ℝ≥0∞) * g.weight (ENNReal.ofReal (2 * a k)) :=
    ⟨_, fun _ => rfl⟩
  have hterm : ∀ p : F, g.weight (ENNReal.ofReal (2 * p.1.2)) ≤
      g.weight (ENNReal.ofReal (2 * a (G p))) := fun p => by
    rw [hG p]
    exact g.mono (ENNReal.ofReal_le_ofReal (hf2 p.1 p.2))
  have hfib : ∀ k : ℕ, ∑' p : (G ⁻¹' {k} : Set F), g.weight (ENNReal.ofReal (2 * a (G p.1))) =
      h k := by
    intro k
    have hc : ∀ p : (G ⁻¹' {k} : Set F), g.weight (ENNReal.ofReal (2 * a (G p.1))) =
        g.weight (ENNReal.ofReal (2 * a k)) := fun p => by
      rw [show G p.1 = k from p.2]
    rw [tsum_congr hc, hh k]
    exact ENNReal.tsum_set_const _ _
  have hfiber : ∑' p : F, g.weight (ENNReal.ofReal (2 * a (G p))) = ∑' k : ℕ, h k := by
    rw [← ENNReal.tsum_fiberwise (fun p : F => g.weight (ENNReal.ofReal (2 * a (G p)))) G]
    exact tsum_congr hfib
  have hzero : ∀ k, k < N → h k = 0 := by
    intro k hk
    have hempty : (G ⁻¹' {k} : Set F) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      have hpk : G p = k := hp
      have h1 := hfN p.1 p.2
      rw [← hG p, hpk] at h1
      omega
    rw [hh k, hempty]
    simp
  have hbound : ∀ k, N ≤ k → h k ≤ B k := by
    intro k hk
    refine le_trans ?_ (hB k hk)
    rw [hh k]
    refine mul_le_mul' ?_ le_rfl
    refine encard_le_openBallCoveringNumber_of_large_radii hF.1 _ ?_
    intro p hp
    have hpk : G p = k := hp
    have h1 := hf1 p.1 p.2
    rw [← hG p, hpk] at h1
    linarith
  have hsplit := Summable.sum_add_tsum_nat_add' (f := h) (k := N) ENNReal.summable
  have hhead : ∑ i ∈ Finset.range N, h i = 0 :=
    Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_range.mp hi)
  rw [hhead, zero_add] at hsplit
  calc ∑' p : F, g.weight (ENNReal.ofReal (2 * p.1.2))
      ≤ ∑' p : F, g.weight (ENNReal.ofReal (2 * a (G p))) := ENNReal.tsum_le_tsum hterm
    _ = ∑' k : ℕ, h k := hfiber
    _ = ∑' j : ℕ, h (j + N) := hsplit.symm
    _ ≤ ∑' j : ℕ, B (j + N) :=
      ENNReal.tsum_le_tsum fun j => hbound (j + N) (Nat.le_add_left N j)

end Kolmogorov.PointToSet
