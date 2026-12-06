/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionRetention
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Projections.OptimalOracleProjection
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Euclidean.OneDimensionalPresentation

/-!
# Exceptional directions and optimal Hausdorff oracles

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 13.
The directional complexity is measured at the optimal oracle,
not at an extension containing a projection-achieving oracle.
The scalar information inequality from Theorem 4 is the
remaining premise of the reduction.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov Filter
open scoped ENNReal Computability Topology RealInnerProductSpace

noncomputable section

private theorem precision_mono_oracle
    {n : ℕ} (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation n) B x (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ)+c := by
  obtain ⟨c,hc⟩ := oracle_monotonicity A B hAB
  refine ⟨c,?_⟩
  intro x r
  exact_mod_cast precisionComplexityNat_le_of_oracleNatComplexity_le
    (euclideanPresentation n) A B c (fun j => hc (natBits j))
    x (dyadicRadius r) (dyadicRadius_pos r)

/-- The subset of exceptional directions at which the scalar
mixed-information inequality holds for every target and admissible
rational budget has zero Hausdorff dimension. This isolates the
geometric-information premise of Theorem 13 without strengthening
its optimal-oracle assumption or changing the oracle order. -/
theorem exceptionalProjection_dimH_zero_on_half_information
    (E : Set PlanePoint) (A : Set ℕ)
    (hopt : OptimalHausdorffOracle (euclideanPresentation 2) E A) :
    dimH {e : PlanePoint | ‖e‖ = 1 ∧
      dimH ((fun x : PlanePoint => inner ℝ e x) '' E) < dimH E / 2 ∧
      (∀ (x : PlanePoint) (δ ε : ℚ), Theorem4 A x e δ ε)} = 0 := by
  let Z : Set PlanePoint := {e : PlanePoint | ‖e‖ = 1 ∧
      dimH ((fun x : PlanePoint => inner ℝ e x) '' E) < dimH E / 2 ∧
      (∀ (x : PlanePoint) (δ ε : ℚ), Theorem4 A x e δ ε)}
  change dimH Z = 0
  by_contra hz
  have hexis : ∃ e ∈ Z,
      0 < (staticPointDimensions (euclideanPresentation 2) A e).1 := by
    by_contra h
    have hb : (⨆ e ∈ Z, (staticPointDimensions (euclideanPresentation 2) A e).1) ≤ 0 := by
      refine iSup₂_le ?_
      intro e he
      exact le_of_not_gt (fun hp => h ⟨e,he,hp⟩)
    exact hz (le_antisymm
      ((hausdorffLeSupPointDimension (euclideanPresentation 2) Z A).trans hb)
      bot_le)
  obtain ⟨e,heZ,hepos⟩ := hexis
  obtain ⟨he,hbad,h4⟩ := heZ
  obtain ⟨η,_,hη,hηdim⟩ := ENNReal.lt_iff_exists_real_btwn.mp hepos
  have hηpos : 0 < η := ENNReal.ofReal_pos.mp hη
  let F : Set ℝ := (fun x : PlanePoint => inner ℝ e x) '' E
  let d := (dimH E).toReal
  let b := (dimH F).toReal
  have hdfin : dimH E ≠ ⊤ := Real.dimH_ne_top E
  have hbfin : dimH F ≠ ⊤ := Real.dimH_ne_top F
  have hd : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hdfin
  have hb : ENNReal.ofReal b = dimH F := ENNReal.ofReal_toReal hbfin
  have hbnonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hbad' : b < d/2 := by
    have hfin : dimH E / (2:ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top hdfin (by norm_num)
    have hh := (ENNReal.toReal_lt_toReal hbfin hfin).2
      (show dimH F < dimH E / 2 from hbad)
    rw [ENNReal.toReal_div] at hh
    change b < d / (2:ℝ≥0∞).toReal at hh
    simpa using hh
  let g := d/2-b
  have hg : 0 < g := by dsimp [g]; linarith
  obtain ⟨ε,hε0,hε1⟩ := exists_rat_btwn
    (show (0:ℝ) < min 1 (g/8) by positivity)
  obtain ⟨δ,hδ0,hδ1⟩ := exists_rat_btwn
    (show (0:ℝ) < min 1 (min (g/8) ((ε:ℝ)*η/4)) by positivity)
  have hεlt : (ε:ℝ) < 1 := hε1.trans_le (min_le_left _ _)
  have hδlt : (δ:ℝ) < 1 := hδ1.trans_le (min_le_left _ _)
  have hεg : (ε:ℝ) < g/8 := hε1.trans_le (min_le_right _ _)
  have hδg : (δ:ℝ) < g/8 :=
    (hδ1.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hδη : (δ:ℝ) < (ε:ℝ)*η/4 :=
    (hδ1.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hbudget : ENNReal.ofReal (4*(δ:ℝ)/(ε:ℝ)) <
      (staticPointDimensions (euclideanPresentation 2) A e).1 := by
    apply lt_of_le_of_lt _ hηdim
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hε0).2
    linarith only [hδη]
  obtain ⟨B,hB⟩ := hausdorffAchievingOracle realPresentation F
  let C := oracleJoin A (pointOracle e)
  let D := oracleJoin A (oracleJoin (pointOracle e) B)
  have hAC : charOracle A ≤ᵀ charOracle C := oracle_joins A (pointOracle e)
  have heC : charOracle (pointOracle e) ≤ᵀ charOracle C :=
    oracle_joins_right A (pointOracle e)
  have hAD : charOracle A ≤ᵀ charOracle D :=
    oracle_joins A (oracleJoin (pointOracle e) B)
  have heD : charOracle (pointOracle e) ≤ᵀ charOracle D :=
    (oracle_joins (pointOracle e) B).trans
      (oracle_joins_right A (oracleJoin (pointOracle e) B))
  have hBD : charOracle B ≤ᵀ charOracle D :=
    (oracle_joins_right (pointOracle e) B).trans
      (oracle_joins_right A (oracleJoin (pointOracle e) B))
  have hCD : charOracle C ≤ᵀ charOracle D :=
    oracle_joins_least A (pointOracle e) D hAD heD
  obtain ⟨x,hx,hdim,hretain⟩ := hopt.2
    (oracleJoin (pointOracle e) B) ((δ:ℝ)/2) (by positivity)
  have hdim' : dimH E ≤
      (staticPointDimensions (euclideanPresentation 2) D x).1+
        ENNReal.ofReal ((δ:ℝ)/2) := hdim
  have hratepos : 0 ≤ d-(δ:ℝ) := by
    dsimp only [g] at hδg
    linarith only [hδg,hδ0,hbnonneg]
  have hrate : ENNReal.ofReal (d-(δ:ℝ)) <
      (staticPointDimensions (euclideanPresentation 2) D x).1 := by
    by_contra! hle
    have h := hdim'.trans (add_le_add hle le_rfl)
    rw [← ENNReal.ofReal_add hratepos (by positivity),← hd] at h
    have hstrict : ENNReal.ofReal (d-(δ:ℝ)+(δ:ℝ)/2) < ENNReal.ofReal d := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hratepos,hδ0])).2
      linarith only [hδ0]
    exact (not_le_of_gt hstrict) h
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) D x hrate
  obtain ⟨a,ha⟩ := precision_mono_oracle (n:=2) A C hAC
  obtain ⟨c,hc⟩ := precision_mono_oracle (n:=2) C D hCD
  obtain ⟨j,hj⟩ := precision_mono_oracle (n:=1) B D hBD
  obtain ⟨R,hR⟩ := h4 x δ ε he (by exact_mod_cast hδ0)
    (by exact_mod_cast hδlt) (by exact_mod_cast hε0)
    (by exact_mod_cast hεlt) hbudget
  obtain ⟨k,hk⟩ := precisionComplexity_le_coarse_add_conditional
    2 (by decide) A
  obtain ⟨l,hl⟩ := conditionalPrecisionComplexityNat_le_precisionComplexity
    1 (by decide) C
  obtain ⟨T,_,hT⟩ :=
    projection_precision_saving_le_source_saving C D hCD e x he heC
  let p := euclideanOne (inner ℝ e x)
  let L := (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius 0):ℝ)
  let Q := ((a:ℝ)+(c:ℝ)+L+k)/2+(l:ℝ)+(a:ℝ)+T+(j:ℝ)
  let β := b+g/2
  have hβ : β < d/2-(ε:ℝ)-(δ:ℝ) := by
    dsimp only [β,g]
    dsimp only [g] at hεg hδg
    linarith only [hεg,hδg,hbad']
  have hsmall := projectionScale_log_error_eventually 0 (c:ℝ)
    (show 0 < (δ:ℝ)/2 by positivity)
  have htail : ∀ᶠ r : ℕ in atTop,
      (d/2-(ε:ℝ)-(δ:ℝ))*(r:ℝ)-
        (T*Real.logb 2 ((r:ℝ)+2)+Q) ≤
      (precisionComplexityNat (euclideanPresentation 1) B p (dyadicRadius r):ℝ) := by
    filter_upwards [hretain,eventually_ge_atTop N,eventually_ge_atTop R,hsmall]
      with r hret hrN hrR hsm
    change (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r):ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) D x (dyadicRadius r):ℝ)+
        ((δ:ℝ)/2)*(r:ℝ) at hret
    have hretC : RetainsPointAt A e x δ r := by
      unfold RetainsPointAt
      change (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r):ℝ)-
        (δ:ℝ)*(r:ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) C x (dyadicRadius r):ℝ)
      rw [zero_mul,zero_add] at hsm
      linarith only [hret,hc x r,hsm]
    have hh := hR r hrR hretC 0
    unfold MixedHalfAt at hh
    change (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x r 0:ℝ)/2-
      (ε:ℝ)*(r:ℝ) ≤
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) C p p r 0:ℝ) at hh
    have hcond : (conditionalPrecisionComplexityNat 1 1
        (by decide) (by decide) C p p r 0:ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) C p (dyadicRadius r):ℝ)+(l:ℝ) := by
      exact_mod_cast hl p r 0
    have hchain := hk x r 0
    change _ ≤ L+_+k at hchain
    have hsave := hT r
    change (precisionComplexityNat (euclideanPresentation 1) C p (dyadicRadius r):ℝ)-
      (precisionComplexityNat (euclideanPresentation 1) D p (dyadicRadius r):ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) C x (dyadicRadius r):ℝ)-
      (precisionComplexityNat (euclideanPresentation 2) D x (dyadicRadius r):ℝ)+
        T*Real.logb 2 ((r:ℝ)+2)+T at hsave
    have hlow := hN r hrN
    dsimp only [Q]
    linarith only [hh,hcond,hchain,hsave,hlow,hret,ha x r,hc x r,hj p r]
  have hdimP := projectionScale_lower_dimension (euclideanPresentation 1) B p hβ htail
  have hBpoint : (staticPointDimensions realPresentation B (inner ℝ e x)).1 ≤ dimH F := by
    exact (le_iSup₂_of_le (inner ℝ e x) (show inner ℝ e x ∈ F from ⟨x,hx,rfl⟩) le_rfl).trans hB
  change ENNReal.ofReal β ≤ (staticPointDimensions (euclideanPresentation 1) B
    (euclideanOne (inner ℝ e x))).1 at hdimP
  rw [staticPointDimensions_real_euclideanOne] at hdimP
  have hstrict : ENNReal.ofReal b < ENNReal.ofReal β := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by dsimp [β]; linarith only [hbnonneg,hg])).2
    dsimp [β]
    linarith only [hg]
  exact (not_le_of_gt hstrict) (hdimP.trans (hBpoint.trans_eq hb.symm))

/-- Theorem 13 follows from the scalar half-information theorem
at the original oracle, even though the projection-achieving oracle
can compute the direction. This is an implication, not a proof of
the outstanding scalar theorem. -/
theorem theorem13_of_theorem4
    (h4 : ∀ (A : Set ℕ) (x e : PlanePoint) (δ ε : ℚ), Theorem4 A x e δ ε)
    (E : Set PlanePoint) : Theorem13 E := by
  intro hex
  obtain ⟨A,hA⟩ := hex
  have hh := exceptionalProjection_dimH_zero_on_half_information E A hA
  have heq :
      {e : PlanePoint | ‖e‖=1 ∧
        dimH ((fun x : PlanePoint => inner ℝ e x) '' E) < dimH E/2 ∧
        (∀ (x : PlanePoint) (δ ε : ℚ), Theorem4 A x e δ ε)} =
      {e : PlanePoint | ‖e‖=1 ∧
        dimH ((fun x : PlanePoint => inner ℝ e x) '' E) < dimH E/2} := by
    ext e
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,fun x δ ε => h4 A x e δ ε⟩⟩
  rw [heq] at hh
  exact hh

end

end Kolmogorov.PointToSet.Cholak
