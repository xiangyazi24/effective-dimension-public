/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.FactorialOccupancy
import EffectiveDimension.Hyperspace.JumpGaugeDefinitions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup

/-!
# Actual-diameter jump packing on the factorial hyperspace

The actual-diameter packing sum is grouped by factorial levels,
with every fiber proved finite before using its cardinality.
The jump weight is evaluated at the actual diameter, not
at the specified radius of an open Hausdorff ball.

Reference: Lutz, Lutz and Mayordomo (2023), Theorem 5.2.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

noncomputable section

/-- The least level whose factorial distance scale is less
than a prescribed positive radius.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
def factorialPackingRadiusLevel (R : ℝ) (hR : 0 < R) : ℕ :=
  Nat.find (show ∃ n : ℕ, factorialScale n < R from
    let ⟨N, hN⟩ := factorialScale_eventually_lt R hR
    ⟨N, hN N le_rfl⟩)

/-- The least admissible level has scale strictly below the
radius; no earlier level does.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialPackingRadiusLevel_spec (R : ℝ) (hR : 0 < R) :
    factorialScale (factorialPackingRadiusLevel R hR) < R ∧
    ∀ j < factorialPackingRadiusLevel R hR,
      R ≤ factorialScale j := by
  let h : ∃ n : ℕ, factorialScale n < R :=
    let ⟨N, hN⟩ := factorialScale_eventually_lt R hR
    ⟨N, hN N le_rfl⟩
  change factorialScale (Nat.find h) < R ∧
    ∀ j < Nat.find h, R ≤ factorialScale j
  exact ⟨Nat.find_spec h, fun j hj =>
    not_lt.mp (Nat.find_min h hj)⟩

/-- A positive-radius hyperspace ball is the class of one
depth-n occupancy pattern whenever the radius falls strictly
above the nth factorial scale and below every earlier scale.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialPacking_ball_eq_occupancy
    (K : FactorialHyperspace) (n : ℕ) (R : ℝ)
    (hlo : factorialScale n < R)
    (hhi : ∀ j < n, R ≤ factorialScale j) :
    Metric.ball K R =
      {L : FactorialHyperspace |
        factorialOccupancy n L = factorialOccupancy n K} := by
  ext L
  simp only [Metric.mem_ball, Set.mem_ofPred_eq]
  constructor
  · intro hLK
    by_contra hneq
    have hn : 0 < n := by
      by_contra hnot
      have hzero : n = 0 := Nat.eq_zero_of_not_pos hnot
      subst n
      exact hneq (by
        rw [factorialOccupancy_zero_eq_univ,
          factorialOccupancy_zero_eq_univ])
    have hpred : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hlt : n - 1 < n := Nat.sub_lt hn Nat.zero_lt_one
    have hdiff : factorialOccupancy (n - 1 + 1) K ≠
        factorialOccupancy (n - 1 + 1) L := by
      rw [hpred]
      exact Ne.symm hneq
    have hsep :=
      factorialHyperspace_scale_le_of_diff_pattern (n - 1) K L hdiff
    have hR := hhi (n - 1) hlt
    have hbad : R ≤ dist L K := by
      simpa only [dist_comm] using hR.trans hsep
    exact (not_lt_of_ge hbad) hLK
  · intro hsame
    have hbound :=
      factorialHyperspace_dist_le_of_same_pattern
        n K L hsame.symm
    exact lt_of_le_of_lt (by simpa only [dist_comm] using hbound) hlo

/-- The ball at a positive radius is the occupancy class
at its least admissible factorial level.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialPacking_ball_eq_level
    (K : FactorialHyperspace) (R : ℝ) (hR : 0 < R) :
    Metric.ball K R =
      {L : FactorialHyperspace |
        factorialOccupancy (factorialPackingRadiusLevel R hR) L =
          factorialOccupancy (factorialPackingRadiusLevel R hR) K} :=
  factorialPacking_ball_eq_occupancy K (factorialPackingRadiusLevel R hR)
    R (factorialPackingRadiusLevel_spec R hR).1
      (factorialPackingRadiusLevel_spec R hR).2

/-- A second compact set in the same occupancy class, at
Hausdorff distance exactly rho_n, supplies the actual
diameter of that class. The second set is required explicitly
rather than identifying diameter with radius.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialPacking_ball_ediam_of_witness
    (K : FactorialHyperspace) (n : ℕ) (R : ℝ)
    (hlo : factorialScale n < R)
    (hhi : ∀ j < n, R ≤ factorialScale j)
    (hwitness : ∃ L : FactorialHyperspace,
      factorialOccupancy n L = factorialOccupancy n K ∧
      dist K L = factorialScale n) :
    Metric.ediam (Metric.ball K R) =
      ENNReal.ofReal (factorialScale n) := by
  have hball := factorialPacking_ball_eq_occupancy K n R hlo hhi
  apply le_antisymm
  · apply Metric.ediam_le
    intro U hU V hV
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hUK : factorialOccupancy n U = factorialOccupancy n K := by
      simpa only [hball, Set.mem_ofPred_eq] using hU
    have hVK : factorialOccupancy n V = factorialOccupancy n K := by
      simpa only [hball, Set.mem_ofPred_eq] using hV
    exact factorialHyperspace_dist_le_of_same_pattern n U V
      (hUK.trans hVK.symm)
  · obtain ⟨L, hsame, hd⟩ := hwitness
    have hK : K ∈ Metric.ball K R :=
      Metric.mem_ball_self ((factorialScale_pos n).trans hlo)
    have hL : L ∈ Metric.ball K R := by
      rw [hball]
      exact hsame
    calc
      ENNReal.ofReal (factorialScale n) = edist K L := by
        rw [edist_dist, hd]
      _ ≤ Metric.ediam (Metric.ball K R) :=
        Metric.edist_le_ediam_of_mem hK hL

/-- The chosen factorial level of a positive-radius packing
ball; the positivity proof is part of the disjoint-family
hypothesis. Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
def factorialPackingLevel
    (F : Set (FactorialHyperspace × ℝ))
    (hF : IsDisjointMetricBallFamily
      (Set.univ : Set FactorialHyperspace) F) :
    F → ℕ :=
  fun a => factorialPackingRadiusLevel a.val.2
    (hF.2.1 a.val a.property).2

/-- The fiber of an arbitrary disjoint ball packing at
the nth factorial level.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
def factorialPackingLayer
    (F : Set (FactorialHyperspace × ℝ))
    (hF : IsDisjointMetricBallFamily
      (Set.univ : Set FactorialHyperspace) F) (n : ℕ) : Set F :=
  {a | factorialPackingLevel F hF a = n}

/-- The level-n fiber is finite and contains at most
2^(D_n)-1 disjoint balls. The proof first constructs an
injection into the finite type of nonempty occupancy patterns.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialPackingLayer_finite_card
    (F : Set (FactorialHyperspace × ℝ))
    (hF : IsDisjointMetricBallFamily
      (Set.univ : Set FactorialHyperspace) F) (n : ℕ) :
    (factorialPackingLayer F hF n).Finite ∧
      (factorialPackingLayer F hF n).encard ≤
        (factorialPatternCount n : ℕ∞) := by
  classical
  let p : F → FactorialPattern n :=
    fun a => ⟨factorialOccupancy n a.val.1,
      factorialOccupancy_nonempty n a.val.1⟩
  have hinj : Set.InjOn p (factorialPackingLayer F hF n) := by
    intro a ha b hb heq
    have hRa := (hF.2.1 a.val a.property).2
    have hRb := (hF.2.1 b.val b.property).2
    have hna : factorialPackingRadiusLevel a.val.2 hRa = n := ha
    have hnb : factorialPackingRadiusLevel b.val.2 hRb = n := hb
    have hballa := factorialPacking_ball_eq_level a.val.1 a.val.2 hRa
    have hballb := factorialPacking_ball_eq_level b.val.1 b.val.2 hRb
    rw [hna] at hballa
    rw [hnb] at hballb
    have hp : factorialOccupancy n a.val.1 =
        factorialOccupancy n b.val.1 := congrArg Subtype.val heq
    have hequal : Metric.ball a.val.1 a.val.2 =
        Metric.ball b.val.1 b.val.2 := by
      rw [hballa, hballb, hp]
    by_contra hne
    have hneval : a.val ≠ b.val := by
      intro h
      exact hne (Subtype.ext h)
    have hdisjoint := hF.2.2 a.property b.property hneval
    have hself : a.val.1 ∈ Metric.ball a.val.1 a.val.2 :=
      Metric.mem_ball_self hRa
    have hother : a.val.1 ∈ Metric.ball b.val.1 b.val.2 := by
      rw [← hequal]
      exact hself
    exact (Set.disjoint_left.mp hdisjoint hself) hother
  have hfinite : (factorialPackingLayer F hF n).Finite :=
    Set.Finite.of_injOn (fun _ _ => Set.mem_univ _)
      hinj (Set.finite_univ : (Set.univ : Set (FactorialPattern n)).Finite)
  refine ⟨hfinite, ?_⟩
  have hc := Set.encard_le_encard_of_injOn
    (fun _ _ => Set.mem_univ _) hinj
  simpa only [Set.encard_univ, ENat.card_eq_coe_fintype_card,
    factorialPattern_card] using hc

/-- The actual ball diameter at the level selected by
its positive radius, assuming the explicit next-level
occupancy witness. Lutz, Lutz and Mayordomo (2023),
Theorem 5.2. -/
theorem factorialPackingLevel_ediam_of_witness
    (K : FactorialHyperspace) (R : ℝ) (hR : 0 < R)
    (hwitness : ∀ n : ℕ, ∃ L : FactorialHyperspace,
      factorialOccupancy n L = factorialOccupancy n K ∧
      dist K L = factorialScale n) :
    Metric.ediam (Metric.ball K R) =
      ENNReal.ofReal
        (factorialScale (factorialPackingRadiusLevel R hR)) :=
  factorialPacking_ball_ediam_of_witness
    K (factorialPackingRadiusLevel R hR) R
    (factorialPackingRadiusLevel_spec R hR).1
    (factorialPackingRadiusLevel_spec R hR).2
    (hwitness (factorialPackingRadiusLevel R hR))

/-- The ENNReal fiberwise sum identity, paired with a finite
upper bound for every diameter fiber, bounds the mass of
a countable packing by the series of level masses.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialPackingMass_le_levelSeries
    (F : Set (FactorialHyperspace × ℝ))
    (hF : IsDisjointMetricBallFamily
      (Set.univ : Set FactorialHyperspace) F)
    (s : ℝ)
    (hwitness : ∀ K : FactorialHyperspace, ∀ n : ℕ,
      ∃ L : FactorialHyperspace,
        factorialOccupancy n L = factorialOccupancy n K ∧
        dist K L = factorialScale n) :
    (∑' a : F, jumpPowerWeight s
      (Metric.ediam (Metric.ball a.val.1 a.val.2))) ≤
    ∑' n : ℕ,
      (factorialPatternCount n : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) := by
  let level := factorialPackingLevel F hF
  let weight : F → ℝ≥0∞ :=
    fun a => jumpPowerWeight s
      (Metric.ediam (Metric.ball a.val.1 a.val.2))
  have hfiber (n : ℕ) :
      (∑' a : level ⁻¹' {n}, weight a.val) ≤
        (factorialPatternCount n : ℝ≥0∞) *
          jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) := by
    have hconst : ∀ a : level ⁻¹' {n},
        weight a.val =
          jumpPowerWeight s (ENNReal.ofReal (factorialScale n)) := by
      intro a
      have hR := (hF.2.1 a.val.val a.val.property).2
      have hdiam :=
        factorialPackingLevel_ediam_of_witness
          a.val.val.1 a.val.val.2 hR
          (hwitness a.val.val.1)
      have hn : level a.val = n := a.property
      change factorialPackingRadiusLevel a.val.val.2 hR = n at hn
      rw [hn] at hdiam
      exact congrArg (jumpPowerWeight s) hdiam
    simp_rw [hconst]
    rw [ENNReal.tsum_const]
    have hc := (factorialPackingLayer_finite_card F hF n).2
    have hfiberEq :
        level ⁻¹' {n} = factorialPackingLayer F hF n := rfl
    rw [← hfiberEq] at hc
    exact mul_le_mul' (by exact_mod_cast hc) le_rfl
  calc
    (∑' a : F, jumpPowerWeight s
      (Metric.ediam (Metric.ball a.val.1 a.val.2))) =
        ∑' a : F, weight a := rfl
    _ = ∑' n, ∑' a : level ⁻¹' {n}, weight a.val :=
      (ENNReal.tsum_fiberwise weight level).symm
    _ ≤ _ := ENNReal.tsum_le_tsum hfiber

/-- The weighted factorial diameter tail beginning at level M.
The counts are exactly 2^(D_n)-1, not the base-space D_n.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
def factorialJumpPackingTail (s : ℝ) (M : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ,
    if M ≤ n then
      (factorialPatternCount n : ℝ≥0∞) *
        jumpPowerWeight s (ENNReal.ofReal (factorialScale n))
    else 0

/-- The zero-premeasure conclusion implies the zero-outer-measure
conclusion using the one-piece countable cover.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_jumpOuterMeasure_zero_of_premeasure
    (s : ℝ)
    (hpre : jumpActualDiameterPackingPremeasure
      (Set.univ : Set FactorialHyperspace) s = 0) :
    jumpActualDiameterPackingOuterMeasure
      (Set.univ : Set FactorialHyperspace) s = 0 := by
  apply le_antisymm ?_ bot_le
  calc
    jumpActualDiameterPackingOuterMeasure
      (Set.univ : Set FactorialHyperspace) s ≤
      jumpActualDiameterPackingPremeasure
        (Set.univ : Set FactorialHyperspace) s :=
      jumpActualDiameterPackingOuterMeasure_le_premeasure _ _
    _ = 0 := hpre

/-- Vanishing of the actual-diameter premeasure for every
positive jump exponent implies packing dimension zero.
Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_jumpPackingDimension_zero_of_premeasure
    (hpre : ∀ s : ℝ, 0 < s →
      jumpActualDiameterPackingPremeasure
        (Set.univ : Set FactorialHyperspace) s = 0) :
    jumpActualDiameterPackingDimension
      (Set.univ : Set FactorialHyperspace) = 0 := by
  have hout : ∀ s : ℝ, 0 < s →
      jumpActualDiameterPackingOuterMeasure
        (Set.univ : Set FactorialHyperspace) s = 0 := by
    intro s hs
    exact factorialHyperspace_jumpOuterMeasure_zero_of_premeasure
      s (hpre s hs)
  unfold jumpActualDiameterPackingDimension
  refine le_antisymm
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  rw [zero_add]
  calc
    (⨅ s : ℝ, ⨅ (_ : 0 < s),
      ⨅ (_ : jumpActualDiameterPackingOuterMeasure
          (Set.univ : Set FactorialHyperspace) s = 0),
      ENNReal.ofReal s) ≤ ENNReal.ofReal (ε : ℝ) :=
        iInf_le_of_le (ε : ℝ)
          (iInf_le_of_le hεpos
            (iInf_le_of_le (hout _ hεpos) le_rfl))
    _ = ε := ENNReal.ofReal_coe_nnreal

end

end Kolmogorov.PointToSet
