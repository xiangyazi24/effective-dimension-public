/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedCertificate
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform margins for rational pinned-distance certificates

The compact-cover construction in Stull, "Pinned distance sets using effective dimension",
Proposition 7, uses three elementary facts: a finite interval cover has a uniform margin on a
compact pinned-distance image; rational square roots admit arbitrarily narrow rational brackets;
and compact planar sets admit finite covers by rational-centered balls.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology

noncomputable section

/-- The distance from a real number to the nearer endpoint of a rational interval.
This is the local margin in the finite-cover argument of Stull, Proposition 7. -/
private def pinnedIntervalMargin (b : CompactRationalBall 1) (d : ℝ) : ℝ :=
  min (d - ((b.1 0 : ℝ) - (b.2 : ℝ)))
    (((b.1 0 : ℝ) + (b.2 : ℝ)) - d)

/-- The maximum interval margin over a finite list, with value zero for the empty list.
This is the continuous margin function used in Stull, Proposition 7. -/
private def pinnedUniformMarginFunction :
    List (CompactRationalBall 1) → ℝ → ℝ
  | [], _ => 0
  | b :: bs, d =>
      max (pinnedIntervalMargin b d) (pinnedUniformMarginFunction bs d)

/-- A strict left-endpoint margin remains strict after subtracting the perturbation.
Stull, Proposition 7. -/
private theorem pinnedMargin_left_perturbation
    {a d ε : ℝ} (h : ε < d - a) : a < d - ε := by
  have hadd : a + ε < d := by linarith
  calc
    a = (a + ε) - ε := by ring
    _ < d - ε := sub_lt_sub_right hadd ε

/-- A strict right-endpoint margin gives the perturbed upper-endpoint inequality.
Stull, Proposition 7. -/
private theorem pinnedMargin_right_perturbation
    {d b ε : ℝ} (h : ε < b - d) : d + ε < b := by
  linarith

/-- Every interval margin is bounded above by the maximum margin of a list containing
that interval. Stull, Proposition 7. -/
private theorem pinnedIntervalMargin_le
    (I : List (CompactRationalBall 1)) {b : CompactRationalBall 1}
    (hb : b ∈ I) (d : ℝ) :
    pinnedIntervalMargin b d ≤ pinnedUniformMarginFunction I d := by
  induction I with
  | nil =>
      simp at hb
  | cons c cs ih =>
      simp only [List.mem_cons] at hb
      rcases hb with hbc | hb
      · subst b
        exact le_max_left _ _
      · exact (ih hb).trans (le_max_right _ _)

/-- The maximum interval-margin function is continuous because the list is finite.
Stull, Proposition 7. -/
private theorem pinnedUniformMarginFunction_continuous
    (I : List (CompactRationalBall 1)) :
    Continuous (fun d : ℝ => pinnedUniformMarginFunction I d) := by
  induction I with
  | nil =>
      simpa [pinnedUniformMarginFunction] using
        (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | cons b bs ih =>
      change Continuous (fun d : ℝ =>
        max (pinnedIntervalMargin b d) (pinnedUniformMarginFunction bs d))
      have hmargin : Continuous (fun d : ℝ => pinnedIntervalMargin b d) := by
        change Continuous (fun d : ℝ =>
          min (d - ((b.1 0 : ℝ) - (b.2 : ℝ)))
            (((b.1 0 : ℝ) + (b.2 : ℝ)) - d))
        exact (continuous_id.sub continuous_const).min
          (continuous_const.sub continuous_id)
      exact continuous_max.comp (hmargin.prodMk ih)

/-- A nonnegative threshold below the finite maximum margin is witnessed by one interval
in the list. Stull, Proposition 7. -/
private theorem pinnedUniformMargin_exists
    (I : List (CompactRationalBall 1)) (d z : ℝ)
    (hz : 0 ≤ z)
    (h : z < pinnedUniformMarginFunction I d) :
    ∃ b ∈ I, z < pinnedIntervalMargin b d := by
  induction I with
  | nil =>
      change z < 0 at h
      exact ((not_lt_of_ge hz) h).elim
  | cons c cs ih =>
      change z < max (pinnedIntervalMargin c d)
        (pinnedUniformMarginFunction cs d) at h
      by_cases hc : z < pinnedIntervalMargin c d
      · exact ⟨c, by simp, hc⟩
      · have htail : z < pinnedUniformMarginFunction cs d := by
          by_contra hnot
          have hleft : pinnedIntervalMargin c d ≤ z := le_of_not_gt hc
          have hright : pinnedUniformMarginFunction cs d ≤ z :=
            le_of_not_gt hnot
          exact (not_lt_of_ge (max_le_iff.mpr ⟨hleft, hright⟩)) h
        obtain ⟨b, hb, hbm⟩ := ih htail
        exact ⟨b, by simp [hb], hbm⟩

/-- Membership of a one-dimensional rational ball is exactly the corresponding open
interval inequality. Stull, Proposition 7. -/
private theorem euclideanOne_mem_pinnedBall_iff
    (b : CompactRationalBall 1) (d : ℝ) :
    euclideanOne d ∈ pinnedBall 1 b ↔
      (b.1 0 : ℝ) - (b.2 : ℝ) < d ∧
        d < (b.1 0 : ℝ) + (b.2 : ℝ) := by
  rw [pinnedBall, Metric.mem_ball]
  have hcenter :
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun i : Fin 1 => (b.1 i : ℝ)) =
          euclideanOne (b.1 0 : ℝ) := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [euclideanOne]
  rw [hcenter, pinnedEuclideanOne_dist, Real.dist_eq, abs_lt]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

/-- A finite rational interval cover of the pinned distances of a compact set has a
strictly positive uniform margin: every point belongs to an interval even after its
distance is perturbed by that margin. This is the compactness step in Stull,
" Pinned distance sets using effective dimension", Proposition 7. -/
theorem pinned_uniform_margin
    (x : PlanePoint) (I : List (CompactRationalBall 1))
    {E : Set PlanePoint} (hE : IsCompact E)
    (hcover : E ⊆
      (fun y : PlanePoint => euclideanOne (dist x y)) ⁻¹' pinnedUnion 1 I) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ E, ∃ b ∈ I,
        (b.1 0 : ℝ) - (b.2 : ℝ) < dist x y - ε ∧
        dist x y + ε < (b.1 0 : ℝ) + (b.2 : ℝ) := by
  have hcontinuous : Continuous (fun y : PlanePoint =>
      pinnedUniformMarginFunction I (dist x y)) :=
    (pinnedUniformMarginFunction_continuous I).comp
      (continuous_const.dist continuous_id)
  by_cases hne : E.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ :=
      hE.exists_isMinOn hne hcontinuous.continuousOn
    have hpositive :
        0 < pinnedUniformMarginFunction I (dist x y₀) := by
      have hmem :
          euclideanOne (dist x y₀) ∈ pinnedUnion 1 I :=
        hcover hy₀
      change ∃ b ∈ I,
        euclideanOne (dist x y₀) ∈ pinnedBall 1 b at hmem
      obtain ⟨b, hb, hbmem⟩ := hmem
      have hinterval :=
        (euclideanOne_mem_pinnedBall_iff b (dist x y₀)).mp hbmem
      have hmargin : 0 < pinnedIntervalMargin b (dist x y₀) := by
        unfold pinnedIntervalMargin
        exact lt_min
          (sub_pos.mpr hinterval.1)
          (sub_pos.mpr hinterval.2)
      exact hmargin.trans_le (pinnedIntervalMargin_le I hb (dist x y₀))
    have hminimum :
        ∀ y ∈ E,
          pinnedUniformMarginFunction I (dist x y₀) ≤
            pinnedUniformMarginFunction I (dist x y) :=
      isMinOn_iff.mp hmin
    refine ⟨pinnedUniformMarginFunction I (dist x y₀) / 2,
      half_pos hpositive, ?_⟩
    intro y hy
    have hstrict :
        pinnedUniformMarginFunction I (dist x y₀) / 2 <
          pinnedUniformMarginFunction I (dist x y) :=
      lt_of_lt_of_le (half_lt_self hpositive) (hminimum y hy)
    obtain ⟨b, hb, hbm⟩ :=
      pinnedUniformMargin_exists I (dist x y)
        (pinnedUniformMarginFunction I (dist x y₀) / 2)
        (le_of_lt (half_pos hpositive)) hstrict
    change
      pinnedUniformMarginFunction I (dist x y₀) / 2 <
        min (dist x y - ((b.1 0 : ℝ) - (b.2 : ℝ)))
          (((b.1 0 : ℝ) + (b.2 : ℝ)) - dist x y) at hbm
    refine ⟨b, hb, ?_, ?_⟩
    · exact pinnedMargin_left_perturbation
        (hbm.trans_le (min_le_left _ _))
    · exact pinnedMargin_right_perturbation
        (hbm.trans_le (min_le_right _ _))
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy
    exact (hne ⟨y, hy⟩).elim

/-- Every nonnegative real square root of a rational number has rational lower and upper
brackets of arbitrarily small width, with the square inequalities preserved.
This is the rational approximation step in Stull, Proposition 7. -/
theorem rational_sqrt_bracket
    {s : ℝ} {S : ℚ} (hs : 0 ≤ s)
    {γ : ℝ} (hγ : 0 < γ)
    (hS : (S : ℝ) = s ^ 2) :
    ∃ l u : ℚ, 0 ≤ l ∧ l ≤ u ∧
      l ^ 2 ≤ S ∧ S ≤ u ^ 2 ∧
      (u : ℝ) - (l : ℝ) < γ := by
  by_cases hs0 : s = 0
  · subst s
    have hS0 : S = 0 := by
      exact_mod_cast (by simpa using hS)
    obtain ⟨u, hu0, huγ⟩ := exists_rat_btwn hγ
    refine ⟨0, u, by norm_num, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast hu0.le
    · norm_num [hS0]
    · rw [hS0]
      positivity
    · simpa using huγ
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hlo : max 0 (s - γ / 2) < s := by
      apply max_lt
      · exact hspos
      · exact sub_lt_self _ (half_pos hγ)
    obtain ⟨l, hl₁, hl₂⟩ := exists_rat_btwn hlo
    have hu : s < s + γ / 2 := by
      simpa using add_lt_add_left (half_pos hγ) s
    obtain ⟨u, hu₁, hu₂⟩ := exists_rat_btwn hu
    have hl0 : (0 : ℝ) ≤ (l : ℝ) :=
      (le_max_left _ _).trans hl₁.le
    have hu0 : (0 : ℝ) ≤ (u : ℝ) :=
      hs.trans hu₁.le
    have hls : (l : ℝ) ≤ s := hl₂.le
    have hsu : s ≤ (u : ℝ) := hu₁.le
    have hsqlo : (l : ℝ) ^ 2 ≤ s ^ 2 :=
      (sq_le_sq₀ hl0 hs).2 hls
    have hsqhi : s ^ 2 ≤ (u : ℝ) ^ 2 :=
      (sq_le_sq₀ hs hu0).2 hsu
    have hsqloReal : ((l ^ 2 : ℚ) : ℝ) ≤ (S : ℝ) := by
      rw [hS]
      exact_mod_cast hsqlo
    have hsqhiReal : (S : ℝ) ≤ ((u ^ 2 : ℚ) : ℝ) := by
      rw [hS]
      exact_mod_cast hsqhi
    have hsqloRat : l ^ 2 ≤ S := by
      exact_mod_cast hsqloReal
    have hsqhiRat : S ≤ u ^ 2 := by
      exact_mod_cast hsqhiReal
    have hlower : s - γ / 2 < (l : ℝ) :=
      (lt_of_le_of_lt (le_max_right _ _) hl₁)
    have hgap : (u : ℝ) - (l : ℝ) < γ := by
      calc
        (u : ℝ) - (l : ℝ) <
            (s + γ / 2) - (s - γ / 2) :=
          sub_lt_sub hu₂ hlower
        _ = γ := by ring
    have hlu : l ≤ u := by
      exact_mod_cast (show (l : ℝ) ≤ (u : ℝ) from le_trans hl₂.le hu₁.le)
    exact ⟨l, u, by exact_mod_cast hl0, hlu,
      hsqloRat, hsqhiRat, hgap⟩

/-- The rational vector decoded at an index of the Euclidean presentation. -/
private def rationalVectorAtIndex (i : ℕ) : Fin 2 → ℚ :=
  (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0

/-- A decoded rational vector is the corresponding Euclidean presentation center. -/
private theorem rationalTranslationVector_rationalVectorAtIndex (i : ℕ) :
    rationalTranslationVector (rationalVectorAtIndex i) =
      (euclideanPresentation 2).ι i := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext j
  simp [rationalVectorAtIndex, rationalTranslationVector, euclideanPresentation]

/-- Every compact planar set has a finite cover by balls of a prescribed positive radius
whose centers are rational vectors. The centers can also be chosen within that radius of
the set. This is the finite-cover step in Stull, Proposition 7. -/
theorem pinned_finite_rational_cover
    {E : Set PlanePoint} (hE : IsCompact E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S : Finset (Fin 2 → ℚ),
      (∀ c ∈ S, ∃ y ∈ E,
        dist (rationalTranslationVector c) y < ρ) ∧
      E ⊆ ⋃ c ∈ S, Metric.ball (rationalTranslationVector c) ρ := by
  have hhalf : ρ / 2 < ρ := half_lt_self hρ
  let J : Set (Fin 2 → ℚ) :=
    {c | ∃ y ∈ E,
      dist (rationalTranslationVector c) y < ρ / 2}
  have hcover : E ⊆
      ⋃ c : J, Metric.ball (rationalTranslationVector c.1) ρ := by
    intro y hy
    obtain ⟨i, hi⟩ :=
      Metric.denseRange_iff.mp (euclideanPresentation 2).dense
        y (ρ / 2) (half_pos hρ)
    let c := rationalVectorAtIndex i
    have hdist : dist (rationalTranslationVector c) y < ρ / 2 := by
      rw [rationalTranslationVector_rationalVectorAtIndex]
      simpa only [dist_comm] using hi
    have hc : c ∈ J := ⟨y, hy, hdist⟩
    have hball : dist y (rationalTranslationVector c) < ρ := by
      simpa only [dist_comm] using hdist.trans hhalf
    exact Set.mem_iUnion.mpr
      ⟨⟨c, hc⟩, Metric.mem_ball.mpr hball⟩
  obtain ⟨S, hS⟩ :=
    hE.elim_finite_subcover
      (fun c : J => Metric.ball (rationalTranslationVector c.1) ρ)
      (fun _ => Metric.isOpen_ball) hcover
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, hdist⟩ := c'.property
    exact ⟨y, hy, hdist.trans hhalf⟩
  · intro y hy
    obtain ⟨c, hc, hball⟩ := Set.mem_iUnion₂.mp (hS hy)
    exact Set.mem_iUnion₂.mpr
      ⟨c.1, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hball⟩

end

end Kolmogorov.PointToSet
