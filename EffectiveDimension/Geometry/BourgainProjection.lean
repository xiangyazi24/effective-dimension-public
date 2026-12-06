/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.VolumeAdditive
import Mathlib.MeasureTheory.Group.Prod

/-!
# O'Regan–Shmerkin–Wang, Lemma 5.1 (Bourgain's projection lemma)

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, Lemma 5.1 (after Bourgain). For
`π(a,b) = a + xb`, compact `A, B ⊆ ℝ` and compact `G ⊆ A × B`,

`|G| |A + xA| ≤ |A − A| |B − A| |π(G)|`.

Proof: for `t = a + xa' ∈ A + xA`, every `y` with `(a,a') + y ∈ G` lies in `(A − A) × (B − A)` and
has `t + π(y) ∈ π(G)`; the set of such `y` has measure `|G|`. Integrate over `t` and swap the order
(Tonelli). The source's display writes `1_{A×A}` for `1_{A+xA}` and omits the integration.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-- The projection `π_x(a,b) = a + x b`. -/
def bourgainProj (x : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + x * p.2

theorem continuous_bourgainProj (x : ℝ) : Continuous (bourgainProj x) := by
  unfold bourgainProj; fun_prop

/-- **Lemma 5.1** (Bourgain), Lebesgue form. -/
theorem volume_mul_le_bourgainProj {A B : Set ℝ} {G : Set (ℝ × ℝ)} (x : ℝ) (hA : IsCompact A)
    (hB : IsCompact B) (hG : IsCompact G) (hGAB : G ⊆ A ×ˢ B) :
    volume G * volume (A + x • A) ≤
      volume (A - A) * volume (B - A) * volume (bourgainProj x '' G) := by
  set π := bourgainProj x
  have hπ : Continuous π := continuous_bourgainProj x
  set S : Set (ℝ × ℝ) := (A - A) ×ˢ (B - A)
  set P := π '' G
  have hS : IsClosed S := ((isCompact_sub' hA hA).prod (isCompact_sub' hB hA)).isClosed
  have hP : IsClosed P := (hG.image hπ).isClosed
  set W : Set (ℝ × (ℝ × ℝ)) := {q | q.2 ∈ S ∧ q.1 + π q.2 ∈ P}
  have hW : MeasurableSet W := by
    refine (hS.preimage continuous_snd).measurableSet.inter ?_
    exact (hP.preimage (continuous_fst.add (hπ.comp continuous_snd))).measurableSet
  -- slices in `t`
  have hslice : ∀ t : ℝ, Prod.mk t ⁻¹' W = S ∩ (fun y => t + π y) ⁻¹' P := fun t => rfl
  have hlow : ∀ t ∈ A + x • A, volume G ≤ volume (Prod.mk t ⁻¹' W) := by
    rintro _ ⟨a, ha, _, ⟨a', ha', rfl⟩, rfl⟩
    rw [hslice]
    calc volume G = volume ((fun y => (a, a') + y) ⁻¹' G) := by
          rw [Measure.volume_eq_prod]; exact (measure_preimage_add _ _ _).symm
      _ ≤ volume (S ∩ (fun y => a + x • a' + π y) ⁻¹' P) := by
        apply measure_mono
        intro y hy
        simp only [mem_preimage] at hy
        obtain ⟨h1, h2⟩ := hGAB hy
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        refine ⟨⟨⟨a + y.1, h1, a, ha, by ring⟩, ⟨a' + y.2, h2, a', ha', by ring⟩⟩, ?_⟩
        refine ⟨(a, a') + y, hy, ?_⟩
        simp only [π, bourgainProj, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
  -- slices in `y`
  have hint : ∫⁻ t, volume (Prod.mk t ⁻¹' W) = volume S * volume P := by
    rw [← Measure.prod_apply hW, Measure.prod_apply_symm hW]
    calc ∫⁻ y, volume ((fun t => (t, y)) ⁻¹' W)
        = ∫⁻ y, S.indicator (fun _ => volume P) y := by
          congr 1; ext y
          by_cases hy : y ∈ S
          · rw [indicator_of_mem hy]
            have : (fun t => (t, y)) ⁻¹' W = (fun t => t + π y) ⁻¹' P := by
              ext t; simp [W, hy]
            rw [this]; exact measure_preimage_add_right _ _ _
          · rw [indicator_of_notMem hy]
            have : (fun t => (t, y)) ⁻¹' W = ∅ := by
              ext t; simp [W, hy]
            rw [this, measure_empty]
      _ = volume P * volume S := lintegral_indicator_const hS.measurableSet _
      _ = volume S * volume P := mul_comm _ _
  have hvS : volume S = volume (A - A) * volume (B - A) := by
    simp only [S]; rw [Measure.volume_eq_prod, Measure.prod_prod]
  rw [← hvS, ← hint, mul_comm]
  calc volume (A + x • A) * volume G = ∫⁻ t, (A + x • A).indicator (fun _ => volume G) t := by
        rw [lintegral_indicator_const ((hA.add (hA.smul x)).isClosed.measurableSet), mul_comm]
    _ ≤ ∫⁻ t, volume (Prod.mk t ⁻¹' W) := by
        apply lintegral_mono
        intro t
        by_cases ht : t ∈ A + x • A
        · rw [indicator_of_mem ht]; exact hlow t ht
        · rw [indicator_of_notMem ht]; exact zero_le

end Kolmogorov.PointToSet
