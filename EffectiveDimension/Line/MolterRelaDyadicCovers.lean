/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffCovers
import Mathlib.Tactic.Finiteness

/-!
# Dyadic covers and content pieces for generalized Furstenberg sets

Molter and Rela, *Furstenberg sets for a fractal set of directions*,
arXiv:1009.0481, Lemma 2.6 and Theorem 4.3. Finite cost makes each
same-precision part of a dyadic cover finite. Countable subadditivity
selects the directions whose sections have detectable content at a scale.
These estimates support Lutz–Stull, arXiv:1612.00143v3, Theorem 11.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- An ideal dyadic cover below a given total cost can be arranged into
finite levels without changing its cost. Molter–Rela, arXiv:1009.0481,
Theorem 4.3, organization of the ball cover. -/
theorem molterRela_small_dyadic_cover_by_scale
    (E : Set PlanePoint) (q : ℝ) (hd : dimH E < ENNReal.ofReal q)
    (M : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℕ → Finset ℕ, (∀ r < M, C r = ∅) ∧
      E ⊆ ⋃ r, ⋃ i ∈ C r, Metric.ball ((euclideanPresentation 2).ι i) (dyadicRadius r) ∧
      (∑' r : ℕ, ((C r).card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (-q * r)) < ENNReal.ofReal η := by
  classical
  obtain ⟨G, hG, hcost⟩ := hausdorffDyadicIdealCover (euclideanPresentation 2) E q hd M η hη
  let level (a : G) : ℕ := a.val.2
  let weight (a : G) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-q * a.val.2)
  let B (r : ℕ) : Set ℕ := {i | (i, r) ∈ G}
  let w (r : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-q * r)
  have hBfinite (r : ℕ) : (B r).Finite := by
    let f (i : B r) : G := ⟨(i.val, r), i.property⟩
    have hInjective : Function.Injective f := fun i j hij =>
      Subtype.ext (congrArg (fun u : G => u.val.1) hij)
    have hPartial : (∑' _ : B r, w r) ≤ idealDyadicCoverCost q G :=
      ENNReal.tsum_comp_le_tsum_of_injective hInjective weight
    rw [ENNReal.tsum_const] at hPartial
    by_contra hinfinite
    have hTop : (B r).encard = ⊤ := by
      by_contra hFin
      exact hinfinite (Set.encard_ne_top_iff.mp hFin)
    have hpos : 0 < w r := ENNReal.rpow_pos (by norm_num) (by norm_num)
    have hh : ((B r).encard : ℝ≥0∞) * w r = ⊤ := by
      rw [hTop]
      simp [ENNReal.top_mul hpos.ne']
    change ((B r).encard : ℝ≥0∞) * w r ≤ idealDyadicCoverCost q G at hPartial
    rw [hh] at hPartial
    exact (not_lt_of_ge hPartial) (hcost.trans ENNReal.ofReal_lt_top)
  let C (r : ℕ) : Finset ℕ := (hBfinite r).toFinset
  have hMem (r i : ℕ) : i ∈ C r ↔ (i, r) ∈ G := (hBfinite r).mem_toFinset
  have hweighted (r : ℕ) :
      (∑' a : level ⁻¹' {r}, weight a.val) = ((C r).card : ℝ≥0∞) * w r := by
    let e : (level ⁻¹' {r} : Set G) ≃ B r :=
      Equiv.ofBijective (fun a => ⟨a.val.val.1, by
          have hr : a.val.val.2 = r := a.property
          change (a.val.val.1, r) ∈ G
          have hp : (a.val.val.1, a.val.val.2) = (a.val.val.1, r) :=
            congrArg (fun v : ℕ => (a.val.val.1, v)) hr
          exact Eq.mp (congrArg (fun p : ℕ × ℕ => p ∈ G) hp) a.val.property⟩) (by
        constructor
        · intro a a' hEq
          have h₁ := congrArg (fun x : B r => x.val) hEq
          have h₂ : a.val.val.2 = a'.val.val.2 :=
            (show a.val.val.2 = r from a.property).trans
              (show a'.val.val.2 = r from a'.property).symm
          exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))
        · intro i
          exact ⟨⟨⟨(i.val, r), i.property⟩, rfl⟩, rfl⟩)
    have hConst (a : level ⁻¹' {r}) : weight a.val = w r := by
      have hr : a.val.val.2 = r := a.property
      dsimp only [weight, w]
      rw [hr]
    calc
      _ = ∑' _ : level ⁻¹' {r}, w r := tsum_congr hConst
      _ = ∑' _ : B r, w r := e.tsum_eq (fun _ : B r => w r)
      _ = _ := by
        rw [ENNReal.tsum_const]
        change ((B r).encard : ℝ≥0∞) * w r = ((C r).card : ℝ≥0∞) * w r
        rw [Set.Finite.encard_eq_coe_toFinset_card (hBfinite r), ENat.toENNReal_coe]
  refine ⟨C, ?_, ?_, ?_⟩
  · intro r hr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (not_le_of_gt hr) (hG.1 (i, r) ((hMem r i).mp hi))
  · intro x hx
    obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp (hG.2 hx)
    exact Set.mem_iUnion.mpr ⟨a.2, Set.mem_iUnion₂.mpr ⟨a.1, (hMem a.2 a.1).mpr ha, hax⟩⟩
  · change (∑' r, ((C r).card : ℝ≥0∞) * w r) < ENNReal.ofReal η
    simp_rw [← hweighted]
    rw [ENNReal.tsum_fiberwise weight level]
    exact hcost

/-- Positive content on every fiber yields a fixed positive lower bound on
all fibers over a set of directions of positive outer measure. The fibers
and the direction set may be arbitrary subsets. Molter–Rela, arXiv:1009.0481,
Lemma 2.6, uniform mass before the cover is chosen. -/
theorem molterRela_uniform_fiber_content
    (μ ν : OuterMeasure PlanePoint) (J : Set PlanePoint) (X : PlanePoint → Set PlanePoint)
    (hJ : 0 < ν J) (hX : ∀ e ∈ J, 0 < μ (X e)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      ∃ J' ⊆ J, 0 < ν J' ∧ ∀ e ∈ J', c ≤ μ (X e) := by
  let Jsub (n : ℕ) : Set PlanePoint := {e ∈ J | (2⁻¹ : ℝ≥0∞) ^ n ≤ μ (X e)}
  have hcover : J ⊆ ⋃ n, Jsub n := by
    intro e he
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (hX e he).ne'
    exact Set.mem_iUnion.mpr ⟨n, he, hn.le⟩
  have hpos : 0 < ν (⋃ n, Jsub n) := hJ.trans_le (measure_mono hcover)
  obtain ⟨n, hn⟩ : ∃ n, 0 < ν (Jsub n) := by
    by_contra hn
    have hnull : ν (⋃ n, Jsub n) = 0 :=
      measure_iUnion_null fun n => le_antisymm (le_of_not_gt (fun h => hn ⟨n, h⟩)) bot_le
    exact hpos.ne' hnull
  have hBase : 0 < (2⁻¹ : ℝ≥0∞) := ENNReal.inv_pos.mpr (by norm_num)
  refine ⟨(2⁻¹ : ℝ≥0∞) ^ n, ENNReal.pow_pos hBase n, by finiteness, Jsub n, ?_, hn, ?_⟩
  · exact fun _ h => h.1
  · exact fun _ h => h.2

end Kolmogorov.PointToSet
