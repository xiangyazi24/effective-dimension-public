/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.PlaneCells

/-!
# Continuity of `t ↦ |p_t(E)|` for cell sets

For a cell set `E ⊆ ℝ²` (a finite union of closed squares) the Lebesgue measure of the projection
`p_t(E) = {x + ty : (x,y) ∈ E}` is a Lipschitz function of `t`: each square projects to an interval, and
moving `t` by `h` moves every point of `E` by at most `|h| R` (`R` bounds `|y|` on `E`), so every interval
grows by at most `|h| R` at each end. Consequently the bad set of the repaired Proposition 5.2 of
O'Regan–Shmerkin–Wang is closed.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

/-- A nonempty compact connected subset of `ℝ` is the interval between its infimum and supremum. -/
theorem eq_Icc_of_isCompact_isConnected {K : Set ℝ} (hK : IsCompact K) (hc : IsConnected K) :
    K = Icc (sInf K) (sSup K) := by
  apply Subset.antisymm
  · intro z hz; exact ⟨csInf_le hK.bddBelow hz, le_csSup hK.bddAbove hz⟩
  · exact hc.isPreconnected.Icc_subset (hK.sInf_mem hc.nonempty) (hK.sSup_mem hc.nonempty)

theorem isCompact_cell2 (δ : ℝ) (a : ℤ × ℤ) : IsCompact (cell2 δ a) :=
  isCompact_Icc.prod isCompact_Icc

theorem isConnected_cell2 (hδ : 0 ≤ δ) (a : ℤ × ℤ) : IsConnected (cell2 δ a) := by
  refine (isConnected_Icc ?_).prod (isConnected_Icc ?_) <;> nlinarith

/-- One step of the Lipschitz estimate. -/
theorem volume_proj_le_add (hδ : 0 ≤ δ) (G : Finset (ℤ × ℤ)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z ∈ cellUnion2 δ G, |z.2| ≤ R) (s t : ℝ) :
    volume (bourgainProj s '' cellUnion2 δ G) ≤
      volume (bourgainProj t '' cellUnion2 δ G) + ENNReal.ofReal (2 * |s - t| * R * G.card) := by
  set r := |s - t| * R
  set m : ℤ × ℤ → ℝ := fun a => sInf (bourgainProj t '' cell2 δ a)
  set M : ℤ × ℤ → ℝ := fun a => sSup (bourgainProj t '' cell2 δ a)
  have hIcc : ∀ a, bourgainProj t '' cell2 δ a = Icc (m a) (M a) := fun a =>
    eq_Icc_of_isCompact_isConnected ((isCompact_cell2 δ a).image (continuous_bourgainProj t))
      ((isConnected_cell2 hδ a).image _ (continuous_bourgainProj t).continuousOn)
  have hsub : bourgainProj s '' cellUnion2 δ G ⊆
      bourgainProj t '' cellUnion2 δ G ∪ ⋃ a ∈ G, (Icc (m a - r) (m a) ∪ Icc (M a) (M a + r)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, hza⟩ := mem_cellUnion2.1 hz
    have hmem : bourgainProj t z ∈ Icc (m a) (M a) := hIcc a ▸ mem_image_of_mem _ hza
    have hd : |bourgainProj s z - bourgainProj t z| ≤ r := by
      have : bourgainProj s z - bourgainProj t z = (s - t) * z.2 := by
        simp only [bourgainProj]; ring
      rw [this, abs_mul]
      exact mul_le_mul_of_nonneg_left (hR z hz) (abs_nonneg _)
    rw [abs_le] at hd
    by_cases h1 : bourgainProj s z < m a
    · refine Or.inr (mem_biUnion ha (Or.inl ⟨by linarith [hmem.1], h1.le⟩))
    by_cases h2 : M a < bourgainProj s z
    · refine Or.inr (mem_biUnion ha (Or.inr ⟨h2.le, by linarith [hmem.2]⟩))
    push Not at h1 h2
    refine Or.inl ?_
    have : bourgainProj s z ∈ bourgainProj t '' cell2 δ a := by rw [hIcc a]; exact ⟨h1, h2⟩
    obtain ⟨w, hw, hwz⟩ := this
    exact ⟨w, mem_cellUnion2.2 ⟨a, ha, hw⟩, hwz⟩
  have hr : 0 ≤ r := mul_nonneg (abs_nonneg _) hR0
  calc volume (bourgainProj s '' cellUnion2 δ G)
      ≤ volume (bourgainProj t '' cellUnion2 δ G) +
          volume (⋃ a ∈ G, (Icc (m a - r) (m a) ∪ Icc (M a) (M a + r))) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ volume (bourgainProj t '' cellUnion2 δ G) + ∑ a ∈ G, ENNReal.ofReal (2 * r) := by
        gcongr
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (measure_union_le _ _).trans (le_of_eq ?_)
        rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
    _ = volume (bourgainProj t '' cellUnion2 δ G) + ENNReal.ofReal (2 * |s - t| * R * G.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2; simp only [r]; ring

/-- The projected measure of a cell set, as a real number. -/
noncomputable def projVol (δ : ℝ) (G : Finset (ℤ × ℤ)) (t : ℝ) : ℝ :=
  (volume (bourgainProj t '' cellUnion2 δ G)).toReal

theorem volume_proj_lt_top (δ : ℝ) (G : Finset (ℤ × ℤ)) (t : ℝ) :
    volume (bourgainProj t '' cellUnion2 δ G) < ⊤ :=
  ((isCompact_cellUnion2 δ G).image (continuous_bourgainProj t)).measure_lt_top

theorem ofReal_projVol (δ : ℝ) (G : Finset (ℤ × ℤ)) (t : ℝ) :
    ENNReal.ofReal (projVol δ G t) = volume (bourgainProj t '' cellUnion2 δ G) :=
  ENNReal.ofReal_toReal (volume_proj_lt_top δ G t).ne

/-- `t ↦ |p_t(E)|` is Lipschitz, hence continuous, for a cell set `E`. -/
theorem continuous_projVol (hδ : 0 ≤ δ) (G : Finset (ℤ × ℤ)) : Continuous (projVol δ G) := by
  obtain ⟨R, hR⟩ := (isCompact_cellUnion2 δ G).exists_bound_of_continuousOn
    continuous_snd.continuousOn
  have hR' : ∀ z ∈ cellUnion2 δ G, |z.2| ≤ R := fun z hz => by
    simpa [Real.norm_eq_abs] using hR z hz
  set L := 2 * max R 0 * G.card
  have hstep : ∀ s t, projVol δ G s ≤ projVol δ G t + L * |s - t| := fun s t => by
    have h := volume_proj_le_add hδ G (le_max_right R 0) (fun z hz => (hR' z hz).trans (le_max_left R 0)) s t
    have hL : 0 ≤ 2 * |s - t| * max R 0 * G.card := by positivity
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(volume_proj_lt_top δ G t).ne,
      ENNReal.ofReal_ne_top⟩) h
    rw [ENNReal.toReal_add (volume_proj_lt_top δ G t).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hL] at this
    simp only [projVol, L]; linarith
  refine LipschitzWith.continuous (K := ⟨max L 0, le_max_right _ _⟩) ?_
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |_| ≤ max L 0 * _
  rw [abs_le]
  have h1 := hstep s t
  have h2 := hstep t s
  rw [abs_sub_comm] at h2
  have hL0 : L * |s - t| ≤ max L 0 * |s - t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  constructor <;> linarith

theorem isClosed_projVol_le (hδ : 0 ≤ δ) (G : Finset (ℤ × ℤ)) (T : ℝ) :
    IsClosed {t | projVol δ G t ≤ T} :=
  isClosed_le (continuous_projVol hδ G) continuous_const

/-- The bad set of the repaired Proposition 5.2: directions `t` for which some large cell subset
`G ⊆ F` (`|G| > θ |F|` in cell counts) has small projection `|p_t(G)| ≤ T`. -/
def robustBad (δ : ℝ) (F : Finset (ℤ × ℤ)) (θ T : ℝ) : Set ℝ :=
  {t | ∃ G ⊆ F, θ * F.card < G.card ∧ projVol δ G t ≤ T}

theorem robustBad_eq (δ : ℝ) (F : Finset (ℤ × ℤ)) (θ T : ℝ) :
    robustBad δ F θ T =
      ⋃ G ∈ F.powerset.filter (fun G => θ * F.card < G.card), {t | projVol δ G t ≤ T} := by
  ext t; simp [robustBad, and_assoc]

theorem isClosed_robustBad (hδ : 0 ≤ δ) (F : Finset (ℤ × ℤ)) (θ T : ℝ) :
    IsClosed (robustBad δ F θ T) := by
  rw [robustBad_eq]
  exact isClosed_biUnion_finset fun G _ => isClosed_projVol_le hδ G T

end Kolmogorov.PointToSet
