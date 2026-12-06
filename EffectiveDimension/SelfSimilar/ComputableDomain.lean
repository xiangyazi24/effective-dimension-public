/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ComputableDomainSequence
import EffectiveDimension.SelfSimilar.EuclideanComputableDomain

/-!
# Computable presentations of closed Euclidean domains

A nonempty located Euclidean closed set has a computable dense sequence,
an internally computable subtype presentation, and a represented inclusion
in ambient Euclidean space. The chosen point is the first ideal point of
that presentation and need not coincide with a classical-choice point.
Lutz--Mayordomo, Observation 2.1, Section 5, and Theorem 6.1.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped Topology Computability BigOperators

noncomputable section

/-- The rational certificate for inclusion of a domain ball in an
ambient Euclidean ball. Lutz--Mayordomo, Theorem 6.1. -/
private def inclusionBallTest {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D)
    (M : EuclideanMetricName n)
    (z : ((ℕ × ℚ) × (ℕ × ℚ)) × ℕ) : Bool :=
  (decide ((0 : ℚ) < z.1.1.2) &&
    decide ((0 : ℚ) < z.1.2.2)) &&
    decide
      (M.approx
          ((H.name z.1.1.1 (z.2 + 2), z.1.2.1), z.2 + 2) +
        halfPowQ (z.2 + 2) + halfPowQ (z.2 + 2) + z.1.1.2 <
        z.1.2.2)

private theorem inclusionBallTest_computable {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D)
    (M : EuclideanMetricName n) :
    Computable (inclusionBallTest H M) := by
  have hproj : Computable
      (fun z : ((ℕ × ℚ) × (ℕ × ℚ)) × ℕ => z.1) :=
    Computable.fst
  have hst := (Computable.snd : Computable
    (fun z : ((ℕ × ℚ) × (ℕ × ℚ)) × ℕ => z.2))
  have hbc := Computable.fst.comp (Computable.fst.comp hproj)
  have hbr := Computable.snd.comp (Computable.fst.comp hproj)
  have hcc := Computable.fst.comp (Computable.snd.comp hproj)
  have hcr := Computable.snd.comp (Computable.snd.comp hproj)
  have hp := Computable₂.comp Primrec.nat_add.to_comp
    hst (Computable.const 2)
  have hname := H.name_computable.comp (hbc.pair hp)
  have hmetric := M.approx_computable.comp
    ((hname.pair hcc).pair hp)
  have hδ := halfPowQ_computable.comp hp
  have hsum := computable₂_ratAdd.comp hmetric hδ
  have hsum := computable₂_ratAdd.comp hsum hδ
  have hsum := computable₂_ratAdd.comp hsum hbr
  have hlt := ComputableReals.primrec_ratLt.decide.to_comp
  have hp1 := hlt.comp (Computable.const (0 : ℚ)) hbr
  have hp2 := hlt.comp (Computable.const (0 : ℚ)) hcr
  have hc := hlt.comp hsum hcr
  have hand := (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp
  have h := hand.comp (hand.comp hp1 hp2) hc
  exact h.of_eq fun _ => rfl

/-- Euclidean inclusion of the dense domain presentation has a
recursively enumerable sound and complete rational-ball relation.
Lutz--Mayordomo, Theorem 6.1, subspace representation. -/
theorem ComputableClosedDomainSequence.inclusion_represented
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (H : ComputableClosedDomainSequence n D) :
    IsRepresentedMapIn H.presentation (euclideanPresentation n)
      (∅ : Set ℕ) (fun x : D => (x : EuclideanSpace ℝ (Fin n))) := by
  let M := euclideanMetricName n
  let R : ((ℕ × ℚ) × (ℕ × ℚ)) → Prop := fun bc =>
    ∃ p : ℕ, inclusionBallTest H M (bc, p) = true
  have hdec : Computable (fun z :
      ((ℕ × ℚ) × (ℕ × ℚ)) × ℕ =>
      decide (inclusionBallTest H M z = true)) := by
    have h := inclusionBallTest_computable H M
    exact h.of_eq fun z => by cases hval : inclusionBallTest H M z <;>
      simp
  have hre : IsREIn (∅ : Set ℕ)
      (fun z : ((ℕ × ℚ) × (ℕ × ℚ)) × ℕ =>
        inclusionBallTest H M z = true) :=
    isREIn_of_computable_decide hdec
  refine ⟨R, IsREIn.exists hre, ?_, ?_⟩
  · intro b c hbc
    obtain ⟨p, hp⟩ := hbc
    have hparts : ((decide ((0 : ℚ) < b.2) = true ∧
          decide ((0 : ℚ) < c.2) = true) ∧
          decide (M.approx
            ((H.name b.1 (p+2),c.1),p+2) +
            halfPowQ (p+2) + halfPowQ (p+2) + b.2 < c.2) = true) := by
      simpa only [inclusionBallTest, Bool.and_eq_true] using hp
    have hb : (0 : ℚ) < b.2 := of_decide_eq_true hparts.1.1
    have hc : (0 : ℚ) < c.2 := of_decide_eq_true hparts.1.2
    have hcert : M.approx ((H.name b.1 (p+2),c.1),p+2) +
        halfPowQ (p+2) + halfPowQ (p+2) + b.2 < c.2 :=
      of_decide_eq_true hparts.2
    refine ⟨hb,hc,?_⟩
    rintro y ⟨x,hx,rfl⟩
    have hname := H.name_spec b.1 (p+2)
    have hm := M.approx_spec (H.name b.1 (p+2),c.1) (p+2)
    have hcenter : dist (H.point b.1).1
        ((euclideanPresentation n).ι c.1) <
        (M.approx ((H.name b.1 (p+2),c.1),p+2) : ℝ) +
          2 * dyadicRadius (p+2) := by
      have ht := dist_triangle (H.point b.1).1
        ((euclideanPresentation n).ι (H.name b.1 (p+2)))
        ((euclideanPresentation n).ι c.1)
      have hh : dist (H.point b.1).1
        ((euclideanPresentation n).ι (H.name b.1 (p+2))) <
          dyadicRadius (p+2) := by
        simpa only [dist_comm] using hname
      linarith [(abs_lt.mp hm).1]
    have hball : dist x (H.point b.1) < (b.2 : ℝ) := by
      simpa only [basicBall, Metric.mem_ball,
        ComputableClosedDomainSequence.presentation] using hx
    have hball' : dist (x : EuclideanSpace ℝ (Fin n)) (H.point b.1).1 <
        (b.2 : ℝ) := by
      simpa only [Subtype.dist_eq] using hball
    have hfinal := dist_triangle (x : EuclideanSpace ℝ (Fin n))
      (H.point b.1).1 ((euclideanPresentation n).ι c.1)
    have hr : (M.approx ((H.name b.1 (p+2),c.1),p+2) : ℝ) +
        2 * dyadicRadius (p+2) + (b.2 : ℝ) < (c.2 : ℝ) := by
      have hcast : (((M.approx ((H.name b.1 (p+2),c.1),p+2) +
          halfPowQ (p+2) + halfPowQ (p+2) + b.2 : ℚ)) : ℝ) <
          (c.2 : ℝ) := by exact_mod_cast hcert
      simp only [Rat.cast_add, halfPowQ_cast] at hcast
      linarith only [hcast]
    change dist (x : EuclideanSpace ℝ (Fin n))
        ((euclideanPresentation n).ι c.1) < (c.2 : ℝ)
    linarith only [hball', hcenter, hfinal, hr]
  · intro x c hx
    have hx' : dist (x : EuclideanSpace ℝ (Fin n))
        ((euclideanPresentation n).ι c.1) < (c.2 : ℝ) := by
      simpa only [basicBall, Metric.mem_ball] using hx
    have hroom : 0 < (c.2 : ℝ) -
        dist (x : EuclideanSpace ℝ (Fin n))
          ((euclideanPresentation n).ι c.1) := by linarith
    obtain ⟨p,hp⟩ := exists_dyadicRadius_lt
      (show 0 < ((c.2 : ℝ) -
        dist (x : EuclideanSpace ℝ (Fin n))
          ((euclideanPresentation n).ι c.1)) / 8 by linarith)
    obtain ⟨j,hj⟩ := (Metric.denseRange_iff.mp H.dense)
      x (dyadicRadius p / 2)
        (div_pos (dyadicRadius_pos p) (by norm_num))
    let b : ℕ × ℚ := (j, halfPowQ p)
    have hb : (0 : ℚ) < b.2 := by
      have hpos : (0 : ℝ) < ((halfPowQ p : ℚ) : ℝ) := by
        rw [halfPowQ_cast]
        exact dyadicRadius_pos p
      change (0 : ℚ) < halfPowQ p
      exact Rat.cast_pos.mp hpos
    have hc : (0 : ℚ) < c.2 := by
      have hdist : (0 : ℝ) ≤
          dist (x : EuclideanSpace ℝ (Fin n))
            ((euclideanPresentation n).ι c.1) := dist_nonneg
      have hh : (0 : ℝ) < (c.2 : ℝ) := by
        linarith only [hx', hdist]
      exact_mod_cast hh
    have hδ : dyadicRadius (p+2) = dyadicRadius p / 4 := by
      simp [dyadicRadius,pow_add]
      ring
    have hname := H.name_spec j (p+2)
    have hmetric := M.approx_spec (H.name j (p+2),c.1) (p+2)
    have hcenter : (M.approx ((H.name j (p+2),c.1),p+2) : ℝ) <
      dist (x : EuclideanSpace ℝ (Fin n))
        ((euclideanPresentation n).ι c.1) +
        dyadicRadius p / 2 + 2 * dyadicRadius (p+2) := by
      have ht := dist_triangle
        ((euclideanPresentation n).ι (H.name j (p+2)))
        (H.point j).1 ((euclideanPresentation n).ι c.1)
      have hxj : dist ((euclideanPresentation n).ι (H.name j (p+2)))
        (H.point j).1 < dyadicRadius (p+2) := hname
      have hjx : dist (H.point j).1
        (x : EuclideanSpace ℝ (Fin n)) < dyadicRadius p / 2 := by
        simpa only [Subtype.dist_eq,dist_comm] using hj
      have htri := dist_triangle (H.point j).1
        (x : EuclideanSpace ℝ (Fin n))
        ((euclideanPresentation n).ι c.1)
      linarith [(abs_lt.mp hmetric).2]
    have hcertR : (M.approx ((H.name j (p+2),c.1),p+2) : ℝ) +
        2 * dyadicRadius (p+2) + dyadicRadius p < (c.2 : ℝ) := by
      rw [hδ] at hcenter ⊢
      linarith only [hcenter, hp, dyadicRadius_pos p]
    have hcertQ : M.approx ((H.name j (p+2),c.1),p+2) +
        halfPowQ (p+2) + halfPowQ (p+2) + b.2 < c.2 := by
      apply (Rat.cast_lt (K := ℝ)).mp
      simp only [Rat.cast_add, halfPowQ_cast, b]
      linarith only [hcertR]
    have hcertQ' : M.approx ((H.name b.1 (p+2),c.1),p+2) +
        halfPowQ (p+2) + halfPowQ (p+2) + b.2 < c.2 := hcertQ
    have htest : inclusionBallTest H M ((b,c),p) = true := by
      simp [inclusionBallTest,hb,hc,hcertQ']
    refine ⟨b, ⟨p, htest⟩, ?_⟩
    have hmem : dist x (H.point j) < ((halfPowQ p : ℚ) : ℝ) := by
      rw [halfPowQ_cast]
      linarith only [hj, dyadicRadius_pos p]
    simpa only [basicBall, Metric.mem_ball,
      ComputableClosedDomainSequence.presentation, b] using hmem

/-- A computable presentation of a closed-domain subtype together with
one computable named point. Lutz--Mayordomo, Section 5. -/
structure ComputableDomainPresentation (n : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The computable sequence inducing the presentation. -/
  sequence : ComputableClosedDomainSequence n D
  /-- The subtype presentation. -/
  presentation : Presentation D
  /-- Computability of the intrinsic metric table. -/
  presentation_computable : ComputablePresentationIn presentation ∅
  /-- The first point in the sequence. -/
  basePoint : D
  /-- A name for the distinguished point. -/
  baseName : ℕ → ℕ
  /-- Computability of the distinguished name. -/
  baseName_computable : Computable baseName
  /-- The distinguished name denotes the selected point. -/
  baseName_spec : IsCauchyName presentation basePoint baseName

/-- Nonempty computable Euclidean closed sets have computable domain
presentations. Lutz--Mayordomo, Observation 2.1 and Section 5. -/
theorem computableEuclideanClosedSet_domainPresentation
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : ComputableEuclideanClosedSet n D) (hne : D.Nonempty) :
    Nonempty (ComputableDomainPresentation n D) := by
  obtain ⟨H⟩ := computableEuclideanClosedSet_denseSequence hD hne
  exact ⟨{
    sequence := H
    presentation := H.presentation
    presentation_computable := H.presentation_computable
    basePoint := H.basePoint
    baseName := H.baseName
    baseName_computable := H.baseName_computable
    baseName_spec := H.baseName_spec
  }⟩

/-- A closed-domain iterated-function system whose domain is located
admits a computable subtype presentation.
Lutz--Mayordomo, Section 5 and Theorem 6.1. -/
theorem ClosedDomainIFS.computableDomainPresentation_exists
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (hD : ComputableEuclideanClosedSet n S.domain) :
    Nonempty (ComputableDomainPresentation n S.domain) :=
  computableEuclideanClosedSet_domainPresentation hD S.domain_nonempty

/-- The domain has a Euclidean-compatible presentation and the
represented inclusion into ambient space, with the first ideal point
as the distinguished point. Lutz--Mayordomo, Theorem 6.1. -/
theorem computableEuclideanClosedSet_euclideanNamedDomain
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (hD : ComputableEuclideanClosedSet n S.domain) :
    Nonempty (EuclideanNamedDomain S) := by
  obtain ⟨H⟩ := computableEuclideanClosedSet_denseSequence hD S.domain_nonempty
  refine ⟨{
    presentation := H.presentation
    presentation_computable := H.presentation_computable
    point := H.basePoint
    pointName := H.baseName
    pointName_computable := H.baseName_computable
    pointName_spec := H.baseName_spec
    inclusion_represented := H.inclusion_represented
  }⟩

/-- The finite-prefix iterations from the chosen computable point
converge to the coding map, independently of the base-point choice.
Lutz--Mayordomo, Section 5 and Theorem 6.1. -/
theorem ClosedDomainIFS.tendsto_codingMap_of_computableDomainPoint
    {n k : ℕ} (S : ClosedDomainIFS n k)
    (H : ComputableDomainPresentation n S.domain)
    (T : ClosedDomainAddress k) :
    Tendsto (fun m => S.wordMap (kAryPrefix T m) H.basePoint)
      atTop (𝓝 (S.codingMap T)) :=
  S.tendsto_codingMap_of_base T H.basePoint

/-- The unit interval inside one-dimensional Euclidean space.
Lutz--Mayordomo, Observation 2.1, example. -/
def closedUnitInterval : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

private def closedUnitIntervalClamp
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => max 0 (min 1 (x 0)))

private theorem dist_fin_one (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

private theorem closedUnitInterval_nonempty : closedUnitInterval.Nonempty := by
  refine ⟨0, ?_⟩
  simp [closedUnitInterval]

private theorem closedUnitInterval_closed : IsClosed closedUnitInterval := by
  have hcoord : Continuous
      (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    PiLp.continuous_apply 2 _ 0
  have hleft : IsClosed {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} :=
    isClosed_Ici.preimage hcoord
  have hright : IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 1} :=
    isClosed_Iic.preimage hcoord
  change IsClosed
    ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} ∩
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 1})
  exact hleft.inter hright

private theorem closedUnitInterval_infDist
    (x : EuclideanSpace ℝ (Fin 1)) :
    Metric.infDist x closedUnitInterval =
      max 0 (max (-x 0) (x 0 - 1)) := by
  have hclamp : closedUnitIntervalClamp x ∈ closedUnitInterval := by
    change 0 ≤ max (0:ℝ) (min 1 (x 0)) ∧
      max (0:ℝ) (min 1 (x 0)) ≤ 1
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  have hdist : dist x (closedUnitIntervalClamp x) =
      max 0 (max (-x 0) (x 0 - 1)) := by
    rw [dist_fin_one]
    simp only [closedUnitIntervalClamp, PiLp.toLp_apply]
    by_cases hlo : x 0 < 0
    · have hmax : max (0:ℝ) (min 1 (x 0)) = 0 := by
        rw [min_eq_right (by linarith : x 0 ≤ 1)]
        exact max_eq_left (le_of_lt hlo)
      rw [hmax, sub_zero, abs_of_neg hlo]
      have h1 : x 0 - 1 ≤ -x 0 := by linarith
      have h2 : (0:ℝ) ≤ -x 0 := by linarith
      simp [max_eq_left h1, max_eq_right h2]
    · by_cases hhi : 1 < x 0
      · have hmax : max (0:ℝ) (min 1 (x 0)) = 1 := by
          rw [min_eq_left (le_of_lt hhi)]
          norm_num
        rw [hmax, abs_of_nonneg (by linarith : 0 ≤ x 0 - 1)]
        have h1 : -x 0 ≤ x 0 - 1 := by linarith
        have h2 : (0:ℝ) ≤ x 0 - 1 := by linarith
        simp [max_eq_right h1,max_eq_right h2]
      · have hx0 : 0 ≤ x 0 := le_of_not_gt hlo
        have hx1 : x 0 ≤ 1 := le_of_not_gt hhi
        have hmax : max (0:ℝ) (min 1 (x 0)) = x 0 := by
          rw [min_eq_right hx1]
          exact max_eq_right hx0
        rw [hmax, sub_self, abs_zero]
        have h1 : -x 0 ≤ 0 := by linarith
        have h2 : x 0 - 1 ≤ 0 := by linarith
        have hinner : max (-x 0) (x 0 - 1) ≤ (0 : ℝ) :=
          max_le h1 h2
        rw [max_eq_left hinner]
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hclamp).trans_eq hdist
  · apply (Metric.le_infDist closedUnitInterval_nonempty).2
    intro y hy
    rw [dist_fin_one]
    rcases hy with ⟨hy0,hy1⟩
    by_cases hlo : x 0 < 0
    · have habs : |x 0 - y 0| = y 0 - x 0 := by
        rw [abs_of_nonpos (by linarith : x 0 - y 0 ≤ 0)]
        ring
      rw [habs]
      have h1 : x 0 - 1 ≤ -x 0 := by linarith
      have h2 : (0:ℝ) ≤ -x 0 := by linarith
      simp only [max_eq_left h1,max_eq_right h2]
      linarith
    · by_cases hhi : 1 < x 0
      · have habs : |x 0 - y 0| = x 0 - y 0 :=
          abs_of_nonneg (by linarith)
        rw [habs]
        have h1 : -x 0 ≤ x 0 - 1 := by linarith
        have h2 : (0:ℝ) ≤ x 0 - 1 := by linarith
        simp only [max_eq_right h1,max_eq_right h2]
        linarith
      · have hx0 : 0 ≤ x 0 := le_of_not_gt hlo
        have hx1 : x 0 ≤ 1 := le_of_not_gt hhi
        have h1 : -x 0 ≤ 0 := by linarith
        have h2 : x 0 - 1 ≤ 0 := by linarith
        have hinner : max (-x 0) (x 0 - 1) ≤ (0 : ℝ) :=
          max_le h1 h2
        rw [max_eq_left hinner]
        exact abs_nonneg _

/-- The closed unit interval has a computable Euclidean distance
function on ideal points. Lutz--Mayordomo, Observation 2.1. -/
theorem closedUnitInterval_computable :
    ComputableEuclideanClosedSet 1 closedUnitInterval := by
  refine ⟨closedUnitInterval_closed, ?_⟩
  let coordinate : ℕ → ℚ := fun i => euclideanIdealVector 1 i 0
  have hcoordinate : Computable coordinate := by
    have hv := euclideanIdealVector_computable 1
    have happ : Computable₂
        (fun (v : Fin 1 → ℚ) (i : Fin 1) => v i) :=
      Primrec.fin_app.to_comp
    have h := happ.comp hv (Computable.const (0 : Fin 1))
    exact h.of_eq fun _ => rfl
  let q : ℕ × ℕ → ℚ := fun z =>
    max 0 (max (-(coordinate z.1)) (coordinate z.1 - 1))
  have hq : Computable q := by
    have hfst : Computable (fun z : ℕ × ℕ => z.1) :=
      Computable.fst
    have hc := hcoordinate.comp hfst
    have hneg := ComputableReals.computable_ratNeg.comp hc
    have hsub := computable₂_ratSub.comp hc (Computable.const 1)
    have hmax := ComputableReals.primrec_ratMax.to_comp.comp hneg hsub
    have h := ComputableReals.primrec_ratMax.to_comp.comp
      (Computable.const (0:ℚ)) hmax
    exact h.of_eq fun _ => rfl
  refine ⟨q,hq.computableIn,?_⟩
  intro i p
  have heq : (q (i,p) : ℝ) =
      Metric.infDist ((euclideanPresentation 1).ι i)
        closedUnitInterval := by
    rw [closedUnitInterval_infDist]
    simp only [q,coordinate,euclideanIdealVector_center,
      rationalEuclideanPoint_apply,Rat.cast_max,Rat.cast_neg,
      Rat.cast_sub,Rat.cast_one,Rat.cast_zero]
  rw [heq,sub_self,abs_zero]
  exact dyadicRadius_pos p

/-- The closed unit interval has a computable dense presentation,
uniform coordinates and a computable distinguished point.
Lutz--Mayordomo, Observation 2.1. -/
theorem closedUnitInterval_domainPresentation :
    Nonempty (ComputableDomainPresentation 1 closedUnitInterval) :=
  computableEuclideanClosedSet_domainPresentation
    closedUnitInterval_computable closedUnitInterval_nonempty

end
end Kolmogorov.PointToSet
