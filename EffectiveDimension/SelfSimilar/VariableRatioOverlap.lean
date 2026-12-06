/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioComputable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Kolmogorov.PointToSet

open Metric Set
open scoped Topology

/-- Scaling a difference about a common center multiplies
Euclidean distances by the positive scaling factor.
Lutz–Mayordomo (2008), Euclidean packing argument in Theorem 4.6. -/
private theorem variableRatio_normalized_distance {n : ℕ}
    (p v q : VariableRatioSpace n) (R : ℝ) (hR : 0 < R) :
    dist (R⁻¹ • (p - q)) (R⁻¹ • (v - q)) =
      R⁻¹ * dist p v := by
  have hsub : (p - q) - (v - q) = p - v := by abel
  rw [dist_eq_norm, ← smul_sub, hsub]
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hR.le)]
  rw [dist_eq_norm]

/-- A finite family of points separated at scale (a2^{-r})
inside a ball of radius (c2^{-r}) has uniformly bounded
cardinality. Lutz–Mayordomo (2008), Euclidean packing argument
in the proof of Theorem 4.6. -/
theorem variableRatio_finite_euclidean_packing_bound
    (n : ℕ) (a c : ℝ) (ha : 0 < a) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ {α : Type*} [DecidableEq α]
        (F : Finset α) (p : α → VariableRatioSpace n)
        (r : ℕ) (q : VariableRatioSpace n),
        (∀ u ∈ F,
          dist (p u) q ≤ c * dyadicRadius r) →
        (∀ u ∈ F, ∀ v ∈ F, u ≠ v →
          a * dyadicRadius r ≤ dist (p u) (p v)) →
        F.card < Γ := by
  classical
  have hcover :
      Metric.closedBall (0 : VariableRatioSpace n) c ⊆
        ⋃ z : VariableRatioSpace n, Metric.ball z (a / 3) := by
    intro z hz
    exact Set.mem_iUnion.mpr
      ⟨z, by simp only [Metric.mem_ball, dist_self]; positivity⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : VariableRatioSpace n) c).elim_finite_subcover
      (fun z : VariableRatioSpace n => Metric.ball z (a / 3))
      (fun _ => Metric.isOpen_ball) hcover
  refine ⟨C.card + 1, by omega, ?_⟩
  intro α _ F p r q hbound hsep
  let R : ℝ := dyadicRadius r
  let scaled : α → VariableRatioSpace n :=
    fun u => R⁻¹ • (p u - q)
  have hR : 0 < R := by
    dsimp [R]
    exact dyadicRadius_pos r
  have hnorm (u : α) :
      dist (scaled u) (0 : VariableRatioSpace n) =
        R⁻¹ * dist (p u) q := by
    dsimp [scaled]
    rw [dist_eq_norm, sub_zero,
      norm_smul_of_nonneg (inv_nonneg.mpr hR.le), dist_eq_norm]
  have hclosed :
      ∀ u ∈ F, scaled u ∈
        Metric.closedBall (0 : VariableRatioSpace n) c := by
    intro u hu
    rw [Metric.mem_closedBall, hnorm]
    have hm := mul_le_mul_of_nonneg_left
      (hbound u hu) (inv_pos.mpr hR).le
    have hcancel : R⁻¹ * (c * R) = c := by
      field_simp [hR.ne']
    rw [hcancel] at hm
    exact hm
  have hseparated :
      ∀ u ∈ F, ∀ v ∈ F, u ≠ v →
        a ≤ dist (scaled u) (scaled v) := by
    intro u hu v hv huv
    rw [variableRatio_normalized_distance (p u) (p v) q R hR]
    have hm := mul_le_mul_of_nonneg_left
      (hsep u hu v hv huv) (inv_nonneg.mpr hR.le)
    have hcancel : R⁻¹ * (a * R) = a := by
      field_simp [hR.ne']
    rw [hcancel] at hm
    exact hm
  have hchoose (u : F) :
      ∃ z : C, dist (scaled u.val) z.val < a / 3 := by
    have hu := hC (hclosed u.val u.property)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hu
    obtain ⟨z, hz, hdist⟩ := hu
    exact ⟨⟨z, hz⟩, hdist⟩
  let choosePoint : F → C :=
    fun u => Classical.choose (hchoose u)
  have hdist (u : F) :
      dist (scaled u.val) (choosePoint u).val < a / 3 :=
    Classical.choose_spec (hchoose u)
  have hinjective : Function.Injective choosePoint := by
    intro u v huv
    by_contra hne
    have hneval : u.val ≠ v.val := by
      intro h
      exact hne (Subtype.ext h)
    have hsep' := hseparated u.val u.property v.val v.property hneval
    have ht := dist_triangle
      (scaled u.val) (choosePoint u).val (scaled v.val)
    rw [huv] at ht
    have hu' := hdist u
    have hv' := hdist v
    have hupper :
        dist (scaled u.val) (scaled v.val) < a / 3 + a / 3 := by
      calc
        dist (scaled u.val) (scaled v.val) ≤
            dist (scaled u.val) (choosePoint v).val +
              dist (choosePoint v).val (scaled v.val) := by
                simpa only [huv] using ht
        _ < a / 3 + a / 3 :=
          add_lt_add (by simpa only [huv] using hu')
            (by simpa only [dist_comm] using hv')
    have htwo : a / 3 + a / 3 < a := by linarith
    exact (not_lt_of_ge hsep') (hupper.trans htwo)
  have hcard : F.card ≤ C.card := by
    simpa using Fintype.card_le_of_injective choosePoint hinjective
  omega

/-- Two words crossing the same approximate stopping threshold
cannot be distinct and prefix-comparable.
Lutz–Mayordomo (2008), Lemma 4.5(i). -/
theorem variableStoppingCrossing_eq_of_prefix {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ r : ℕ) (u v : List (Fin k))
    (hu : VariableStoppingCrossing S A m₀ r u)
    (hv : VariableStoppingCrossing S A m₀ r v)
    (hpre : u <+: v) : u = v := by
  have htake : u = v.take u.length :=
    (List.prefix_iff_eq_take).mp hpre
  have hle : u.length ≤ v.length := by
    have heq := congrArg List.length htake
    simp only [List.length_take] at heq
    omega
  by_cases hlen : u.length = v.length
  · calc
      u = v.take u.length := htake
      _ = v := by rw [hlen, List.take_length]
  · have hlt : u.length < v.length := Nat.lt_of_le_of_ne hle hlen
    have hminimal := hv.2 u.length hlt
    rw [← htake] at hminimal
    exact False.elim ((not_lt_of_ge hu.1) hminimal)

/-- An accurate rational hub lies inside its word cylinder:
the half-radius approximation fits inside the full OSC ball.
Lutz–Mayordomo (2008), Lemma 4.4. -/
theorem variableRatioHub_mem_cylinder {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub)
    (w : List (Fin k)) :
    rationalEuclideanPoint (hub w) ∈ variableCylinder S G w := by
  let gLarge : VariableRatioOSCGeometry S G :=
    ⟨g.q₀, scale.l, scale.inner_ball⟩
  have hratio : 0 < variableWordRatio S.ratios w :=
    variableWordRatio_pos S.ratios w
  have hscaled :
      (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
          variableWordRatio S.ratios w <
        ((2 : ℝ)⁻¹ ^ scale.l) *
          variableWordRatio S.ratios w := by
    have hhalf :
        ((2 : ℝ)⁻¹ ^ scale.l) / 2 <
          (2 : ℝ)⁻¹ ^ scale.l := by
      have hpower : 0 < (2 : ℝ)⁻¹ ^ scale.l :=
        pow_pos (by norm_num) _
      linarith
    exact mul_lt_mul_of_pos_right hhalf hratio
  apply gLarge.cylinder_inner_ball w
  apply Metric.mem_ball.mpr
  have hdist := hhub w
  have hdist' :
      dist (variableRatioWordMap S w (rationalEuclideanPoint g.q₀))
          (rationalEuclideanPoint (hub w)) <
        (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
          variableWordRatio S.ratios w := by
    simpa only [dist_comm] using hdist
  rw [dist_comm]
  exact hdist'.trans hscaled

/-- The ball centered at an accurate rational hub with half
the OSC radius is contained in its word cylinder.
Lutz–Mayordomo (2008), Lemma 4.4, interior balls. -/
theorem variableRatioHub_ball_subset_cylinder {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub)
    (w : List (Fin k)) :
    Metric.ball (rationalEuclideanPoint (hub w))
        ((((2 : ℝ)⁻¹ ^ scale.l) / 2) *
          variableWordRatio S.ratios w) ⊆
      variableCylinder S G w := by
  let gLarge : VariableRatioOSCGeometry S G :=
    ⟨g.q₀, scale.l, scale.inner_ball⟩
  intro z hz
  have htoHub :
      dist (rationalEuclideanPoint (hub w)) z <
        ((((2 : ℝ)⁻¹ ^ scale.l) / 2) *
          variableWordRatio S.ratios w) := by
    simpa only [dist_comm] using (Metric.mem_ball.mp hz)
  have hfromHub :
      dist (variableRatioWordMap S w (rationalEuclideanPoint g.q₀))
        (rationalEuclideanPoint (hub w)) <
        ((((2 : ℝ)⁻¹ ^ scale.l) / 2) *
          variableWordRatio S.ratios w) := by
    simpa only [dist_comm] using hhub w
  have htriangle :=
    dist_triangle
      (variableRatioWordMap S w (rationalEuclideanPoint g.q₀))
      (rationalEuclideanPoint (hub w)) z
  have hdouble :
      ((((2 : ℝ)⁻¹ ^ scale.l) / 2) *
        variableWordRatio S.ratios w) +
      ((((2 : ℝ)⁻¹ ^ scale.l) / 2) *
        variableWordRatio S.ratios w) =
      ((2 : ℝ)⁻¹ ^ scale.l) *
        variableWordRatio S.ratios w := by ring
  apply gLarge.cylinder_inner_ball w
  apply Metric.mem_ball.mpr
  show dist z (variableRatioWordMap S w (rationalEuclideanPoint g.q₀)) <
    ((2 : ℝ)⁻¹ ^ scale.l) * variableWordRatio S.ratios w
  rw [dist_comm]
  linarith only [htoHub, hfromHub, htriangle, hdouble]

/-- At a fixed stopping precision the smaller hub-centered OSC
radius has a positive, word-independent dyadic lower bound.
Lutz–Mayordomo (2008), Theorem 4.6, packing scale. -/
theorem variableRatioStopping_hub_radius_lower {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (r : ℕ) (w : List (Fin k))
    (hw : VariableStoppingCrossing S.ratios A m₀
      (r + scale.l) w) :
    (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
        (((2 : ℝ)⁻¹ ^ scale.l) *
          (2 : ℝ) ^ (-(α / d))) * dyadicRadius r <
      (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
        variableWordRatio S.ratios w := by
  have hband :=
    (variableStoppingCrossing_ratio_band
      S.ratios A d α m₀ hm₀ (r + scale.l) w hw).1
  have hscalePos :
      0 < ((2 : ℝ)⁻¹ ^ scale.l) / 2 := by positivity
  have hmul :=
    mul_lt_mul_of_pos_left hband hscalePos
  have heq :
      (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
        (((2 : ℝ)⁻¹ ^ scale.l) *
          (2 : ℝ) ^ (-(α / d))) * dyadicRadius r =
      (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
        ((2 : ℝ)⁻¹ ^ (r + scale.l) *
          (2 : ℝ) ^ (-(α / d))) := by
    simp only [dyadicRadius, pow_add]
    ring
  exact heq.trans_lt hmul

/-- Every family of precision-r stopping cylinders meeting a
common dyadic neighborhood has uniformly bounded overlap,
with one finite bound chosen independently of precision and
the center. Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioStoppingCylinder_packing
    {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ (r : ℕ) (q : VariableRatioSpace n)
        (F : Finset (List (Fin k))),
        (∀ w ∈ F, VariableStoppingCrossing
          S.ratios A m₀ (r + scale.l) w) →
        (∀ w ∈ F, ∃ x : VariableRatioSpace n,
          x ∈ closure (variableCylinder S G w) ∧
          dist x q ≤ 2 * dyadicRadius r) →
        F.card < Γ := by
  classical
  let a : ℝ :=
    (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
      (((2 : ℝ)⁻¹ ^ scale.l) * (2 : ℝ) ^ (-(α / d)))
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  obtain ⟨Γ, hΓ, hpacking⟩ :=
    variableRatio_finite_euclidean_packing_bound
      n a 3 ha
  refine ⟨Γ, hΓ, ?_⟩
  intro r q F hcross hmeet
  have hanchor (w : List (Fin k)) (hw : w ∈ F) :
      rationalEuclideanPoint (hub w) ∈
        variableCylinder S G w :=
    variableRatioHub_mem_cylinder g scale hub hhub w
  have hdiam (w : List (Fin k)) (hw : w ∈ F) :
      variableWordRatio S.ratios w * Metric.diam G ≤
        dyadicRadius r := by
    have hu :=
      variableStoppingCrossing_ratio_lt S.ratios A
        m₀ (r + scale.l) w (hcross w hw)
    have hhalf :
        (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + scale.l) :=
      pow_nonneg (by norm_num) _
    have hcancel :
        ((2 : ℝ)⁻¹ ^ scale.l) * (2 : ℝ) ^ scale.l = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      variableWordRatio S.ratios w * Metric.diam G ≤
          ((2 : ℝ)⁻¹ ^ (r + scale.l)) * Metric.diam G :=
        mul_le_mul_of_nonneg_right hu.le Metric.diam_nonneg
      _ ≤ ((2 : ℝ)⁻¹ ^ (r + scale.l)) * scale.D :=
        mul_le_mul_of_nonneg_left scale.diameter_bound hhalf
      _ ≤ ((2 : ℝ)⁻¹ ^ (r + scale.l)) *
          (2 : ℝ) ^ scale.l :=
        mul_le_mul_of_nonneg_left scale.D_le_two_pow hhalf
      _ = dyadicRadius r := by
        rw [pow_add]
        simp only [dyadicRadius]
        calc
          (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ scale.l *
              (2 : ℝ) ^ scale.l =
            (2 : ℝ)⁻¹ ^ r *
              ((2 : ℝ)⁻¹ ^ scale.l * (2 : ℝ) ^ scale.l) := by ring
          _ = (2 : ℝ)⁻¹ ^ r := by rw [hcancel]; ring
  have hlocal (w : List (Fin k)) (hw : w ∈ F) :
      dist (rationalEuclideanPoint (hub w)) q ≤
        3 * dyadicRadius r := by
    obtain ⟨x, hx, hxq⟩ := hmeet w hw
    have hclosure :
        closure (variableCylinder S G w) ⊆
          Metric.closedBall (rationalEuclideanPoint (hub w))
            (variableWordRatio S.ratios w * Metric.diam G) := by
      apply closure_minimal
      · intro z hz
        exact Metric.mem_closedBall.mpr
          (hOSC.cylinder_distance w z
            (rationalEuclideanPoint (hub w)) hz
            (hanchor w hw))
      · exact Metric.isClosed_closedBall
    have hxBall := Metric.mem_closedBall.mp (hclosure hx)
    have hdist :
        dist (rationalEuclideanPoint (hub w)) x ≤
          dyadicRadius r := by
      have h := (by
        simpa only [dist_comm] using hxBall :
          dist (rationalEuclideanPoint (hub w)) x ≤
            variableWordRatio S.ratios w * Metric.diam G)
      exact h.trans (hdiam w hw)
    have htri :=
      dist_triangle (rationalEuclideanPoint (hub w)) x q
    linarith only [htri, hdist, hxq]
  have hsep (u : List (Fin k)) (hu : u ∈ F)
      (v : List (Fin k)) (hv : v ∈ F) (huv : u ≠ v) :
      a * dyadicRadius r ≤
        dist (rationalEuclideanPoint (hub u))
          (rationalEuclideanPoint (hub v)) := by
    by_contra hlt
    have hnear :
        dist (rationalEuclideanPoint (hub u))
          (rationalEuclideanPoint (hub v)) < a * dyadicRadius r :=
      lt_of_not_ge hlt
    have hrad :
        a * dyadicRadius r <
          (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
            variableWordRatio S.ratios u :=
      variableRatioStopping_hub_radius_lower S A d α m₀ hm₀
        g scale r u (hcross u hu)
    have hinside :
        rationalEuclideanPoint (hub v) ∈
          variableCylinder S G u :=
      variableRatioHub_ball_subset_cylinder
        g scale hub hhub u
        (Metric.mem_ball.mpr (by rw [dist_comm]; exact hnear.trans hrad))
    have hnotuv : ¬ u <+: v := by
      intro hpre
      exact huv (variableStoppingCrossing_eq_of_prefix
        S.ratios A m₀ (r + scale.l) u v
        (hcross u hu) (hcross v hv) hpre)
    have hnotvu : ¬ v <+: u := by
      intro hpre
      exact huv (variableStoppingCrossing_eq_of_prefix
        S.ratios A m₀ (r + scale.l) v u
        (hcross v hv) (hcross u hu) hpre).symm
    exact (Set.disjoint_left.mp
      (hOSC.cylinder_disjoint_of_incomparable
        u v hnotuv hnotvu))
      hinside (hanchor v hv)
  exact hpacking F
    (fun w => rationalEuclideanPoint (hub w)) r q
    (fun w hw => hlocal w hw)
    (fun u hu v hv huv => hsep u hu v hv huv)

end Kolmogorov.PointToSet
