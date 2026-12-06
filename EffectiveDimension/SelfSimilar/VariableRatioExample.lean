/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioPointDimensionComputableIFS
import EffectiveDimension.Euclidean.Presentation
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Dyadic similarities and the open set condition
The two rational similarities of the unit interval satisfy the OSC
and have similarity dimension one. Their induced symbolic probability
is fair Bernoulli measure.
Lutz–Mayordomo (2008), Sections 3–4 and Theorem 4.6.
-/
namespace Kolmogorov.PointToSet
open Metric
open scoped Computability ENNReal
noncomputable section
private def onePoint (t : ℝ) : VariableRatioSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => t)
private theorem oneDist (x y : VariableRatioSpace 1) :
    dist x y = dist (x 0) (y 0) := by
  rw [EuclideanSpace.dist_eq]
  simp
private def halfShift (a : ℚ) (x : VariableRatioSpace 1) :
    VariableRatioSpace 1 :=
  onePoint ((x 0 + (a : ℝ)) / 2)
private theorem halfShift_dist (a : ℚ) (x y : VariableRatioSpace 1) :
    dist (halfShift a x) (halfShift a y) =
      (1 / 2 : ℝ) * dist x y := by
  calc
    dist (halfShift a x) (halfShift a y) =
        dist ((halfShift a x) 0) ((halfShift a y) 0) := oneDist _ _
    _ = (1 / 2 : ℝ) * dist (x 0) (y 0) := by
      change dist ((x 0 + (a : ℝ)) / 2)
        ((y 0 + (a : ℝ)) / 2) =
          (1 / 2 : ℝ) * dist (x 0) (y 0)
      rw [Real.dist_eq, Real.dist_eq]
      calc
        |(x 0 + (a : ℝ)) / 2 - (y 0 + (a : ℝ)) / 2| =
            |(x 0 - y 0) / 2| := by congr 1; ring
        _ = (1 / 2 : ℝ) * |x 0 - y 0| := by
          rw [abs_div]
          norm_num [div_eq_mul_inv]
          rw [mul_comm]
    _ = (1 / 2 : ℝ) * dist x y := by rw [oneDist]
private theorem halfShift_surjective (a : ℚ) :
    Function.Surjective (halfShift a) := by
  intro y
  refine ⟨onePoint (2 * y 0 - (a : ℝ)), ?_⟩
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  change (2 * y 0 - (a : ℝ) + (a : ℝ)) / 2 = y 0
  ring
/-- Both contraction ratios equal one half.
Lutz–Mayordomo (2008), Section 3, similarity systems. -/
def dyadicHalfRatios : VariableRatioSystem 2 where
  card_ge_two := le_rfl
  ratio := fun _ => (1 / 2 : ℝ)
  ratio_pos := by intro i; norm_num
  ratio_lt_one := by intro i; norm_num
/-- Onto similarities x ↦ x/2 and x ↦ (x+1)/2.
Lutz–Mayordomo (2008), Sections 3–4. -/
def dyadicHalfIFS : VariableRatioIFS 1 2 where
  ratios := dyadicHalfRatios
  step := fun i => halfShift (i.val : ℚ)
  step_dist := by
    intro i x y
    exact halfShift_dist (i.val : ℚ) x y
  step_surjective := by
    intro i
    exact halfShift_surjective (i.val : ℚ)
/-- The interval (0,1) in the sole Euclidean coordinate.
Lutz–Mayordomo (2008), Section 3, open set condition. -/
def dyadicOpenInterval : Set (VariableRatioSpace 1) :=
  {x | 0 < x 0 ∧ x 0 < 1}
private def oneRatCenter (i : ℕ) : ℚ :=
  ((@Encodable.decode (Fin 1 → ℚ)
    (@Primcodable.toEncodable _ _) i).getD 0) 0
private theorem oneRatCenter_computable : Computable oneRatCenter := by
  have hd : Computable (fun i : ℕ =>
      (@Encodable.decode (Fin 1 → ℚ)
        (@Primcodable.toEncodable _ _) i).getD 0) :=
    Computable.option_getD Computable.decode (Computable.const 0)
  have h0 : Computable (fun q : Fin 1 → ℚ => q 0) :=
    Computable.fin_app.comp Computable.id (Computable.const 0)
  exact h0.comp hd
private theorem oneRatCenter_coord (i : ℕ) :
    ((euclideanPresentation 1).ι i) 0 = (oneRatCenter i : ℝ) := by
  rfl
private theorem ratAbs_computable : Computable (fun q : ℚ => |q|) := by
  have hle : Computable₂ (fun q r : ℚ => decide (q ≤ r)) :=
    ComputableReals.primrec_ratLe.decide.to_comp
  have htest := hle.comp (Computable.const (0 : ℚ)) Computable.id
  have h := Computable.cond htest Computable.id
    ComputableReals.computable_ratNeg
  exact h.of_eq (fun q => by
    by_cases hq : (0 : ℚ) ≤ q
    · simp [hq, abs_of_nonneg hq]
    · simp [hq, abs_of_neg (lt_of_not_ge hq)])
private theorem onePresentation_computable :
    ComputablePresentationIn (euclideanPresentation 1)
      (∅ : Set ℕ) := by
  let D := (ℕ × ℕ) × ℕ
  have hpair : Computable (fun z : D => z.1) :=
    (Computable.fst : Computable (Prod.fst : D → ℕ × ℕ))
  have hl : Computable (fun z : D => z.1.1) :=
    (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ)).comp hpair
  have hr : Computable (fun z : D => z.1.2) :=
    (Computable.snd : Computable (Prod.snd : ℕ × ℕ → ℕ)).comp hpair
  have hsub := computable₂_ratSub.comp
    (oneRatCenter_computable.comp hl)
    (oneRatCenter_computable.comp hr)
  have hq := ratAbs_computable.comp hsub
  refine ⟨fun z : D => |oneRatCenter z.1.1 - oneRatCenter z.1.2|,
    hq.computableIn, ?_⟩
  intro ij p
  have heq :
      ((|oneRatCenter ij.1 - oneRatCenter ij.2| : ℚ) : ℝ) =
      dist ((euclideanPresentation 1).ι ij.1)
        ((euclideanPresentation 1).ι ij.2) := by
    rw [oneDist, oneRatCenter_coord, oneRatCenter_coord,
      Real.dist_eq, Rat.cast_abs, Rat.cast_sub]
  rw [heq, sub_self, abs_zero]
  exact dyadicRadius_pos p
private def rationalInverseCenter (a : ℚ)
    (q : Fin 1 → ℚ) : Fin 1 → ℚ :=
  fun _ => 2 * q 0 - a
private theorem rationalInverseCenter_computable (a : ℚ) :
    Computable (rationalInverseCenter a) := by
  have h0 : Computable (fun q : Fin 1 → ℚ => q 0) :=
    Computable.fin_app.comp Computable.id (Computable.const 0)
  have htwo := computable₂_ratMul.comp
    (Computable.const (2 : ℚ)) h0
  have hsub := computable₂_ratSub.comp htwo (Computable.const a)
  exact computable_rational_coordinates
    (rationalInverseCenter a) (fun _ => hsub)
private def rationalInverseIndex (a : ℚ) (i : ℕ) : ℕ :=
  @Encodable.encode (Fin 1 → ℚ) (@Primcodable.toEncodable _ _)
    (rationalInverseCenter a
      ((@Encodable.decode (Fin 1 → ℚ)
        (@Primcodable.toEncodable _ _) i).getD 0))
private theorem rationalInverseIndex_computable (a : ℚ) :
    Computable (rationalInverseIndex a) :=
  euclideanPresentation_ratVectorIndex_computable
    (rationalInverseCenter a) (rationalInverseCenter_computable a)
private theorem rationalInverseIndex_coord (a : ℚ) (i : ℕ) :
    ((euclideanPresentation 1).ι (rationalInverseIndex a i)) 0 =
      2 * ((euclideanPresentation 1).ι i) 0 - (a : ℝ) := by
  unfold rationalInverseIndex
  rw [euclideanPresentation_ratVectorIndex_center
    (rationalInverseCenter a) i]
  simp [rationalInverseCenter, euclideanPresentation]
private theorem halfShift_rationalInverseIndex (a : ℚ) (i : ℕ) :
    halfShift a
      ((euclideanPresentation 1).ι (rationalInverseIndex a i)) =
      (euclideanPresentation 1).ι i := by
  apply PiLp.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  change
    (((euclideanPresentation 1).ι (rationalInverseIndex a i)) 0 +
      (a : ℝ)) / 2 = ((euclideanPresentation 1).ι i) 0
  rw [rationalInverseIndex_coord]
  ring
private def dyadicBallTest (a : ℚ)
    (z : (ℕ × ℚ) × (ℕ × ℚ)) : Bool :=
  (decide ((0 : ℚ) < z.2.2) &&
    decide (z.1.1 = rationalInverseIndex a z.2.1)) &&
    decide (z.1.2 = 2 * z.2.2)
private def dyadicBallRelation (a : ℚ)
    (z : (ℕ × ℚ) × (ℕ × ℚ)) : Prop :=
  dyadicBallTest a z = true
private instance dyadicBallRelation_decidable (a : ℚ) :
    DecidablePred (dyadicBallRelation a) := by
  intro z
  dsimp only [dyadicBallRelation]
  infer_instance
private theorem dyadicBallTest_computable (a : ℚ) :
    Computable (dyadicBallTest a) := by
  let D := (ℕ × ℚ) × (ℕ × ℚ)
  have hl : Computable (fun z : D => z.1) :=
    (Computable.fst : Computable (Prod.fst : D → ℕ × ℚ))
  have hr : Computable (fun z : D => z.2) :=
    (Computable.snd : Computable (Prod.snd : D → ℕ × ℚ))
  have hli : Computable (fun z : D => z.1.1) :=
    (Computable.fst : Computable (Prod.fst : ℕ × ℚ → ℕ)).comp hl
  have hlr : Computable (fun z : D => z.1.2) :=
    (Computable.snd : Computable (Prod.snd : ℕ × ℚ → ℚ)).comp hl
  have hri : Computable (fun z : D => z.2.1) :=
    (Computable.fst : Computable (Prod.fst : ℕ × ℚ → ℕ)).comp hr
  have hrr : Computable (fun z : D => z.2.2) :=
    (Computable.snd : Computable (Prod.snd : ℕ × ℚ → ℚ)).comp hr
  have hlt : Computable₂ (fun q r : ℚ => decide (q < r)) :=
    ComputableReals.primrec_ratLt.decide.to_comp
  have hpos := hlt.comp (Computable.const (0 : ℚ)) hrr
  have hNatEq : Computable₂ (fun m n : ℕ => decide (m = n)) :=
    Primrec.eq.decide.to_comp
  have hidx := hNatEq.comp hli
    ((rationalInverseIndex_computable a).comp hri)
  have hmul := computable₂_ratMul.comp
    (Computable.const (2 : ℚ)) hrr
  have hRatEq : Computable₂ (fun q r : ℚ => decide (q = r)) :=
    Primrec.eq.decide.to_comp
  have heq := hRatEq.comp hlr hmul
  have h := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp hpos hidx) heq
  exact h.of_eq (fun z => rfl)
private theorem dyadicBallRelation_decide_computable (a : ℚ) :
    Computable (fun z : (ℕ × ℚ) × (ℕ × ℚ) =>
      decide (dyadicBallRelation a z)) := by
  have h := dyadicBallTest_computable a
  exact h.of_eq (fun z => by
    cases ht : dyadicBallTest a z <;>
      simp [dyadicBallRelation, ht])
private theorem halfShift_represented (a : ℚ) :
    IsRepresentedMapIn (euclideanPresentation 1)
      (euclideanPresentation 1) (∅ : Set ℕ) (halfShift a) := by
  refine ⟨dyadicBallRelation a,
    isREIn_of_computable_decide
      (A := (∅ : Set ℕ)) (dyadicBallRelation_decide_computable a),
    ?_, ?_⟩
  · intro b c h
    change dyadicBallTest a (b, c) = true at h
    simp only [dyadicBallTest, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨hcpos, hindex⟩, hrad⟩
    refine ⟨?_, hcpos, ?_⟩
    · rw [hrad]
      positivity
    · rintro z ⟨x, hx, rfl⟩
      change halfShift a x ∈
        Metric.ball ((euclideanPresentation 1).ι c.1) (c.2 : ℝ)
      rw [Metric.mem_ball]
      have hcenter :
          halfShift a ((euclideanPresentation 1).ι b.1) =
            (euclideanPresentation 1).ι c.1 := by
        rw [hindex]
        exact halfShift_rationalInverseIndex a c.1
      have hdist :=
        halfShift_dist a x ((euclideanPresentation 1).ι b.1)
      rw [hcenter] at hdist
      have hnear :
          dist x ((euclideanPresentation 1).ι b.1) < (b.2 : ℝ) := by
        simpa only [basicBall, Metric.mem_ball, dist_comm] using hx
      have hr : (b.2 : ℝ) = 2 * (c.2 : ℝ) := by
        exact_mod_cast hrad
      rw [hdist]
      nlinarith only [hnear, hr]
  · intro x c hc
    have hcnear :
        dist ((euclideanPresentation 1).ι c.1) (halfShift a x) <
          (c.2 : ℝ) := by
      rw [dist_comm]
      simpa only [basicBall, Metric.mem_ball] using hc
    have hcpos : (0 : ℚ) < c.2 := by
      have hpos : (0 : ℝ) < (c.2 : ℝ) :=
        lt_of_le_of_lt dist_nonneg hcnear
      exact_mod_cast hpos
    let b : ℕ × ℚ := (rationalInverseIndex a c.1, 2 * c.2)
    refine ⟨b, ?_, ?_⟩
    · change dyadicBallTest a (b, c) = true
      simp [dyadicBallTest, b, hcpos]
    · change x ∈ Metric.ball ((euclideanPresentation 1).ι b.1) (b.2 : ℝ)
      rw [Metric.mem_ball]
      have hcenter :
          halfShift a ((euclideanPresentation 1).ι b.1) =
            (euclideanPresentation 1).ι c.1 := by
        simpa only [b] using halfShift_rationalInverseIndex a c.1
      have hdist :=
        halfShift_dist a x ((euclideanPresentation 1).ι b.1)
      rw [hcenter] at hdist
      have hcnear' :
          dist (halfShift a x) ((euclideanPresentation 1).ι c.1) <
            (c.2 : ℝ) := by
        simpa only [dist_comm] using hcnear
      have hrad : (b.2 : ℝ) = 2 * (c.2 : ℝ) := by
        simp [b]
      have hscaled :
          (1 / 2 : ℝ) * dist x ((euclideanPresentation 1).ι b.1) <
            (c.2 : ℝ) := by
        rw [← hdist]
        exact hcnear'
      have hfull :
          dist x ((euclideanPresentation 1).ι b.1) <
            2 * (c.2 : ℝ) := by
        linarith only [hscaled]
      rw [hrad]
      exact hfull
private theorem dyadicHalfIFS_represented :
    VariableRatioRepresentedIFSIn (∅ : Set ℕ) dyadicHalfIFS := by
  refine ⟨onePresentation_computable, ?_⟩
  intro i
  exact halfShift_represented (i.val : ℚ)
private theorem dyadicHalfIFS_OSC :
    VariableRatioOSC dyadicHalfIFS dyadicOpenInterval := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨onePoint (1 / 2), ?_⟩
    norm_num [dyadicOpenInterval, onePoint]
  · change IsOpen
      ((fun x : VariableRatioSpace 1 => x 0) ⁻¹' Set.Ioo (0 : ℝ) 1)
    have hcoord : Continuous
        (fun x : VariableRatioSpace 1 => x (0 : Fin 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    exact (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) 1)).preimage hcoord
  · have hsub :
        dyadicOpenInterval ⊆
          Metric.closedBall (0 : VariableRatioSpace 1) 1 := by
      intro x hx
      change 0 < x 0 ∧ x 0 < 1 at hx
      rw [Metric.mem_closedBall, oneDist]
      simpa [Real.dist_eq, abs_of_nonneg hx.1.le] using hx.2.le
    exact Metric.isBounded_closedBall.subset hsub
  · intro i z hz
    rcases hz with ⟨x, hx, rfl⟩
    change 0 < (x 0 + (i.val : ℝ)) / 2 ∧
      (x 0 + (i.val : ℝ)) / 2 < 1
    have hi : i.val = 0 ∨ i.val = 1 := by
      have h := i.isLt
      omega
    rcases hi with hi | hi
    · rw [hi]
      constructor <;> norm_num <;> linarith [hx.1, hx.2]
    · rw [hi]
      constructor <;> norm_num <;> linarith [hx.1, hx.2]
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq :
        (x 0 + (i.val : ℝ)) / 2 =
          (y 0 + (j.val : ℝ)) / 2 := by
      have h := congrArg (fun v : VariableRatioSpace 1 => v 0) hxy
      simpa [dyadicHalfIFS, halfShift, onePoint] using h.symm
    have hi : i.val = 0 ∨ i.val = 1 := by
      have h := i.isLt
      omega
    have hj : j.val = 0 ∨ j.val = 1 := by
      have h := j.isLt
      omega
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hij (Fin.ext (by omega))
    · rw [hi, hj] at heq
      norm_num at heq
      linarith [hx.2, hy.1]
    · rw [hi, hj] at heq
      norm_num at heq
      linarith [hx.1, hy.2]
    · exact hij (Fin.ext (by omega))
private theorem dyadicHalfIFS_similarityDimension :
    IsSimilarityDimension dyadicHalfIFS.ratios 1 := by
  constructor
  · norm_num
  · change (∑ i : Fin 2, (1 / 2 : ℝ) ^ (1 : ℝ)) = 1
    simp
/-- The dyadic half-interval IFS witnesses every paper-form premise.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioExample_premises :
    ∃ (S : VariableRatioIFS 1 2)
      (G : Set (VariableRatioSpace 1)),
      VariableRatioRepresentedIFSIn (∅ : Set ℕ) S ∧
      VariableRatioOSC S G ∧
      IsSimilarityDimension S.ratios 1 := by
  exact ⟨dyadicHalfIFS, dyadicOpenInterval,
    dyadicHalfIFS_represented, dyadicHalfIFS_OSC,
    dyadicHalfIFS_similarityDimension⟩
/-- Both symbolic probabilities equal one half.
Lutz–Mayordomo (2008), equation (1.8). -/
theorem dyadicHalfIFS_probability (i : Fin 2) :
    (similarityBillingsleyProbability dyadicHalfIFS.ratios 1
      dyadicHalfIFS_similarityDimension).weight i = (1 / 2 : ℝ) := by
  change (1 / 2 : ℝ) ^ (1 : ℝ) = 1 / 2
  simp
private theorem billingsleyProbability_eq_of_weight_eq {k : ℕ}
    (p q : BillingsleyProbability k) (h : p.weight = q.weight) :
    p = q := by
  cases p with
  | mk wp hp hs =>
    cases q with
    | mk wq hq ht =>
      cases h
      rfl
private theorem dyadicHalfIFS_probability_eq_uniform :
    similarityBillingsleyProbability dyadicHalfIFS.ratios 1
      dyadicHalfIFS_similarityDimension =
    billingsleyUniformProbability 2 (by decide) := by
  apply billingsleyProbability_eq_of_weight_eq
  funext i
  calc
    (similarityBillingsleyProbability dyadicHalfIFS.ratios 1
        dyadicHalfIFS_similarityDimension).weight i = 1 / 2 :=
      dyadicHalfIFS_probability i
    _ = (billingsleyUniformProbability 2 (by decide)).weight i := by
      change (1 / 2 : ℝ) = (2 : ℝ)⁻¹
      norm_num
/-- Every dyadic coding has point dimension equal to its Billingsley
dimension for the uniform (1/2,1/2) Bernoulli measure.
Lutz–Mayordomo (2008), Theorem 4.6, equation (4.3). -/
theorem dyadicHalfIFS_pointDimension (T : KarySequence 2) :
    (staticPointDimensions (euclideanPresentation 1) (∅ : Set ℕ)
      (variableCodingMap dyadicHalfIFS T)).1 =
    billingsleyDimension (billingsleyUniformProbability 2 (by decide))
      (∅ : Set ℕ) T := by
  have h := variableRatioCoding_pointDimension_eq_computableIFS
    (by decide : 0 < 1) dyadicHalfIFS
    dyadicHalfIFS_represented dyadicHalfIFS_OSC
    1 dyadicHalfIFS_similarityDimension T
  rw [dyadicHalfIFS_probability_eq_uniform] at h
  simpa only [ENNReal.ofReal_one, one_mul] using h
end
end Kolmogorov.PointToSet
