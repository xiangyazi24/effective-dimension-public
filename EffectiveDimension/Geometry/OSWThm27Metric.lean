/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWMetricNonconcentration
import EffectiveDimension.Geometry.OSWThm27Unif

/-!
# Orponen–Shmerkin–Wang, Theorem 2.7, for points and lines of the plane

Orponen–Shmerkin–Wang, arXiv:2209.00348, Theorem 2.7. The printed statement is false for the empty
configuration (`osw_thm_27_printed_false`). Requiring `X` and every `T_x` nonempty, the theorem holds
for actual points of the closed unit ball, actual affine lines with the metric of Definition 2.6 and
the covering numbers of Section 1.6, at every small real scale `δ`. The deduction discretizes at the
dyadic scale `2^{-N}` with `δ / 512 ≤ 2^{-N} < δ / 256` and applies the dyadic theorem `osw_thm_27`;
all losses are fixed multiplicative constants, absorbed by halving the gain.

* `OSWThm27NonemptyEstimate`, `OSWTheorem27Nonempty`: the printed statement with nonempty `X` and
  nonempty `T_x`;
* `osw_thm_27_metric_of_dyadic`: the dyadic estimate with constant `260` for near-incidence implies
  the metric estimate with half the gain;
* `osw_thm_27_metric_nonempty`: Theorem 2.7 for every admissible pair of exponents.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset
open scoped ENNReal

/-- The estimate in Orponen–Shmerkin–Wang, Theorem 2.7, for the nonempty configurations: `X` and
every `T_x` are nonempty. Otherwise it is the estimate `OSWThm27Estimate`. -/
def OSWThm27NonemptyEstimate (T : ℝ → Set OSWAffineLine) (s t ε δ₀ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (X : Set PlanePoint) (Tx : PlanePoint → Set OSWAffineLine),
      X.Nonempty → (∀ x ∈ X, (Tx x).Nonempty) →
      X ⊆ Metric.closedBall 0 1 →
      OSWMetricDeltaSet dist δ t (δ ^ (-ε)) X →
      (∀ x ∈ X, Tx x ⊆ T δ ∧
        OSWMetricDeltaSet oswLineDist δ s (δ ^ (-ε)) (Tx x) ∧
        ∀ L ∈ Tx x, x ∈ oswMetricTube δ L) →
      ENNReal.ofReal (δ ^ (-(2 * s + ε))) ≤
        oswClosedCoveringNumber oswLineDist δ (⋃ x ∈ X, Tx x)

/-- Orponen–Shmerkin–Wang, Theorem 2.7, for nonempty configurations, including uniformity of `ε`
on every compact subset of the admissible exponent region. -/
def OSWTheorem27Nonempty (T : ℝ → Set OSWAffineLine) : Prop :=
  (∀ s t : ℝ, 0 < s → s < 1 → s < t → t < 2 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ OSWThm27NonemptyEstimate T s t ε δ₀) ∧
  (∀ K : Set (ℝ × ℝ), IsCompact K →
    K ⊆ {q | 0 < q.1 ∧ q.1 < 1 ∧ q.1 < q.2 ∧ q.2 < 2} →
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K,
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ OSWThm27NonemptyEstimate T q.1 q.2 ε δ₀)

/-- The dyadic estimate of `osw_thm_27` at the exponents `(s, t)`, gain `ε₀`, level cutoff `N₀` and
near-incidence constant `260`. -/
def OSWDyadicEstimate (s t ε₀ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (Bool × (ℤ × ℤ))),
    (∀ p ∈ P, OSUnitCell N p) →
    IsDyadicNonconcentrated N t (FrostmanDyadic.side N ^ (-ε₀)) P →
    (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK N T.2 ∧ osNear N 260 (osChartPt T.1 p) T.2) →
    (∀ p ∈ P, OSChartNonconc N s (FrostmanDyadic.side N ^ (-ε₀)) (Tf p)) →
    FrostmanDyadic.side N ^ (-(2 * s + ε₀)) ≤ ((P.biUnion Tf).card : ℝ)

theorem osw_thm_27_dyadic_estimate {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t)
    (ht2 : t ≤ 2) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ, OSWDyadicEstimate s t ε₀ N₀ := by
  obtain ⟨ε, hε, h⟩ := osw_thm_27 hs0 hs1 hst ht2
  obtain ⟨N₀, hN⟩ := h 260
  exact ⟨ε, hε, N₀, hN⟩

/-- The metric estimate from the dyadic estimate: with the gain halved, and for all real
`δ ≤ 2^{-N₀}` below a threshold depending only on the gain. -/
theorem osw_thm_27_metric_of_dyadic (T : ℝ → Set OSWAffineLine) {s t ε₀ : ℝ} {N₀ : ℕ}
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (ht2 : t ≤ 2) (hε : 0 < ε₀)
    (hD : OSWDyadicEstimate s t ε₀ N₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ OSWThm27NonemptyEstimate T s t (ε₀ / 2) δ₀ := by
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_delta_le_rpow_neg (10 ^ 15 : ℝ) (κ := ε₀ / 2) (by positivity)
  refine ⟨min δ₁ (FrostmanDyadic.side N₀), lt_min hδ₁ (FrostmanDyadic.side_pos N₀), ?_⟩
  intro δ hδ0 hδle X Tx hXne hTne hXb hXnc hTx
  have hδ₁le : δ ≤ δ₁ := hδle.trans (min_le_left _ _)
  have hδN₀ : δ ≤ FrostmanDyadic.side N₀ := hδle.trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := hδN₀.trans (by
    unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨N, hN₀, hW, hs⟩ := exists_dyadic_level_of_scale hδ0 hδN₀
  have hsN := FrostmanDyadic.side_pos N
  have hsδ : FrostmanDyadic.side N ≤ δ := by linarith
  have hnorm : ∀ x ∈ X, ‖x‖ ≤ 1 := fun x hx => by simpa using hXb hx
  -- the constant of the dyadic hypotheses
  have hA : 10 ^ 15 * δ ^ (-(ε₀ / 2)) ≤ FrostmanDyadic.side N ^ (-ε₀) := by
    have h1 := hδ₁' δ hδ0 hδ₁le
    have h2 : δ ^ (-(ε₀ / 2)) * δ ^ (-(ε₀ / 2)) = δ ^ (-ε₀) := by
      rw [← Real.rpow_add hδ0]; congr 1; ring
    have h3 : δ ^ (-ε₀) ≤ FrostmanDyadic.side N ^ (-ε₀) :=
      Real.rpow_le_rpow_of_nonpos hsN hsδ (by linarith)
    have h4 : 0 < δ ^ (-(ε₀ / 2)) := Real.rpow_pos_of_pos hδ0 _
    calc 10 ^ 15 * δ ^ (-(ε₀ / 2)) ≤ δ ^ (-(ε₀ / 2)) * δ ^ (-(ε₀ / 2)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 h4.le
      _ = δ ^ (-ε₀) := h2
      _ ≤ _ := h3
  -- the cells of the points
  obtain ⟨P, hP⟩ := exists_cell_finset X (oswPtCell N)
    (Finset.Icc (0 : ℤ) (2 ^ N - 1) ×ˢ Finset.Icc (0 : ℤ) (2 ^ N - 1))
    (fun a ha => oswPtCell_mem_box (hnorm a ha))
  have hPnc := (oswPointCells_nonconc hW hs ht2 hXb hXne hXnc hP).mono_const hA
  -- representatives and the cells of their lines
  have hrep : ∀ p ∈ P, ∃ x ∈ X, oswPtCell N x = p := fun p hp => (hP p).mp hp
  choose! rep hrepX hrepc using hrep
  have hnear : ∀ p ∈ P, ∀ L ∈ Tx (rep p), L ∈ OSWNearBall δ := fun p hp L hL =>
    ⟨rep p, hnorm _ (hrepX p hp), (hTx _ (hrepX p hp)).2.2 L hL⟩
  have hTf0 : ∀ p ∈ P, ∃ F : Finset (Bool × (ℤ × ℤ)),
      ∀ i, i ∈ F ↔ ∃ L ∈ Tx (rep p), oswLineCell N L = i := fun p hp =>
    exists_cell_finset (Tx (rep p)) (oswLineCell N) _ (fun L hL => oswLineCell_mem_box hδ1
      (hnear p hp L hL))
  choose! Tf hTf using hTf0
  have hunit : ∀ p ∈ P, OSUnitCell N p := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := (hP p).mp hp
    exact oswPtCell_unit (hnorm a ha)
  have hinc : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK N T.2 ∧ osNear N 260 (osChartPt T.1 p) T.2 := by
    intro p hp T hT
    obtain ⟨L, hL, rfl⟩ := (hTf p hp T).mp hT
    have := oswLineCell_osNear (N := N) ((hTx _ (hrepX p hp)).2.2 L hL) (hnorm _ (hrepX p hp)) hW
    rw [hrepc p hp] at this
    exact this
  have hchart : ∀ p ∈ P, OSChartNonconc N s (FrostmanDyadic.side N ^ (-ε₀)) (Tf p) := by
    intro p hp
    exact (oswLineCells_nonconc hδ1 hW hs hs2 (fun L hL => hnear p hp L hL)
      (hTne _ (hrepX p hp)) (hTx _ (hrepX p hp)).2.1 (hTf p hp)).mono_const hA
  have key := hD N hN₀ P Tf hunit hPnc hinc hchart
  -- the lower bound for the covering number of the union
  have hcard : ((P.biUnion Tf).card : ℝ≥0∞) ≤
      ((2 * (2 * 10240 + 1) ^ 2 : ℕ) : ℝ≥0∞) *
        oswClosedCoveringNumber oswLineDist δ (⋃ x ∈ X, Tx x) := by
    refine card_le_mul_oswClosedCoveringNumber oswLineDist δ _ (OSWNearBall δ) ?_ (oswLineCell N)
      _ (by norm_num) (fun z F' h => oswLineCell_card_le hδ1 hW z F' h) (P.biUnion Tf) ?_
    · intro L hL
      obtain ⟨x, hx, hLx⟩ := Set.mem_iUnion₂.mp hL
      exact ⟨x, hnorm x hx, (hTx x hx).2.2 L hLx⟩
    · intro i hi
      obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨L, hL, rfl⟩ := (hTf p hp i).mp hip
      exact ⟨L, Set.mem_iUnion₂.mpr ⟨rep p, hrepX p hp, hL⟩, rfl⟩
  -- the real inequality
  have hM : ((2 * (2 * 10240 + 1) ^ 2 : ℕ) : ℝ) ≤ 10 ^ 15 := by norm_num
  have hreal : ((2 * (2 * 10240 + 1) ^ 2 : ℕ) : ℝ) * δ ^ (-(2 * s + ε₀ / 2)) ≤
      FrostmanDyadic.side N ^ (-(2 * s + ε₀)) := by
    have h1 := hδ₁' δ hδ0 hδ₁le
    have h2 : δ ^ (-(ε₀ / 2)) * δ ^ (-(2 * s + ε₀ / 2)) = δ ^ (-(2 * s + ε₀)) := by
      rw [← Real.rpow_add hδ0]; congr 1; ring
    have h3 : δ ^ (-(2 * s + ε₀)) ≤ FrostmanDyadic.side N ^ (-(2 * s + ε₀)) :=
      Real.rpow_le_rpow_of_nonpos hsN hsδ (by linarith)
    have h4 : 0 < δ ^ (-(2 * s + ε₀ / 2)) := Real.rpow_pos_of_pos hδ0 _
    calc ((2 * (2 * 10240 + 1) ^ 2 : ℕ) : ℝ) * δ ^ (-(2 * s + ε₀ / 2))
        ≤ δ ^ (-(ε₀ / 2)) * δ ^ (-(2 * s + ε₀ / 2)) :=
          mul_le_mul_of_nonneg_right (hM.trans h1) h4.le
      _ = δ ^ (-(2 * s + ε₀)) := h2
      _ ≤ _ := h3
  have hM0 : ((2 * (2 * 10240 + 1) ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by norm_num : (2 * (2 * 10240 + 1) ^ 2 : ℕ) ≠ 0)
  have hMt : ((2 * (2 * 10240 + 1) ^ 2 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (ENNReal.mul_le_mul_iff_left hM0 hMt).mp ?_
  calc ENNReal.ofReal (δ ^ (-(2 * s + ε₀ / 2))) * ((2 * (2 * 10240 + 1) ^ 2 : ℕ) : ℝ≥0∞)
      = ENNReal.ofReal (((2 * (2 * 10240 + 1) ^ 2 : ℕ) : ℝ) * δ ^ (-(2 * s + ε₀ / 2))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact mul_comm _ _
    _ ≤ ENNReal.ofReal (FrostmanDyadic.side N ^ (-(2 * s + ε₀))) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal ((P.biUnion Tf).card : ℝ) := ENNReal.ofReal_le_ofReal key
    _ = ((P.biUnion Tf).card : ℝ≥0∞) := ENNReal.ofReal_natCast _
    _ ≤ _ := by rw [mul_comm]; exact hcard

/-- **Orponen–Shmerkin–Wang, Theorem 2.7**, for nonempty configurations of actual points of the unit
ball and actual affine lines, at every small real scale. -/
theorem osw_thm_27_metric_nonempty (T : ℝ → Set OSWAffineLine) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hst : s < t) (ht2 : t < 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ OSWThm27NonemptyEstimate T s t ε δ₀ := by
  obtain ⟨ε₀, hε, N₀, hD⟩ := osw_thm_27_dyadic_estimate hs0 hs1 hst ht2.le
  obtain ⟨δ₀, hδ₀, h⟩ := osw_thm_27_metric_of_dyadic T hs0.le (by linarith) ht2.le hε hD
  exact ⟨ε₀ / 2, by positivity, δ₀, hδ₀, h⟩

end

end Kolmogorov.PointToSet
