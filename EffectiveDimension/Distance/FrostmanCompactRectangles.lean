/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CompactPointToSetTheorem
import EffectiveDimension.Distance.FrostmanDyadic
import EffectiveDimension.SelfSimilar.ComputableFiniteApproximation
import KolmogorovMathlib.AlgorithmicRandomness.OracleComputability

/-!
# Negative information about dyadic cells from a compactness oracle

For the symbolic tree in Fiedler–Stull, arXiv:2309.11701, Lemma 39, the
prescribed oracle enumerates all closed rational rectangles missing the
compact set. A finite rational-ball cover certifies this when each ball is
strictly separated from the rectangle in at least one coordinate.
-/

namespace Kolmogorov.PointToSet

open Set Kolmogorov
open scoped Computability

/-- The rational lower and upper corners of a closed rectangle. -/
abbrev RationalRectangle := (Fin 2 → ℚ) × (Fin 2 → ℚ)

/-- The closed planar rectangle with the specified rational bounds. -/
def RationalRectangle.carrier (R : RationalRectangle) : Set PlanePoint :=
  {x | ∀ i, x i ∈ Icc (R.1 i : ℝ) (R.2 i : ℝ)}

private def rectangleSeparates (R : RationalRectangle) (b : CompactRationalBall 2) : Prop :=
  ∃ i, b.1 i + b.2 < R.1 i ∨ R.2 i < b.1 i - b.2

private theorem rectangleSeparates_sound {R : RationalRectangle} {b : CompactRationalBall 2}
    (h : rectangleSeparates R b) {x : PlanePoint} (hx : x ∈ compactRationalOpenBall 2 b) :
    x ∉ R.carrier := by
  intro hxR
  obtain ⟨i, hi⟩ := h
  let c : PlanePoint := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j => (b.1 j : ℝ))
  have hball : dist x c < (b.2 : ℝ) := hx
  have hc : c i = (b.1 i : ℝ) := rfl
  have hcoord := abs_lt.mp ((FrostmanDyadic.coord_distance_le x c i).trans_lt hball)
  rw [hc] at hcoord
  rcases hi with h | h
  · have h' : (b.1 i : ℝ) + (b.2 : ℝ) < (R.1 i : ℝ) := by exact_mod_cast h
    linarith [(hxR i).1]
  · have h' : (R.2 i : ℝ) < (b.1 i : ℝ) - (b.2 : ℝ) := by exact_mod_cast h
    linarith [(hxR i).2]

private theorem exists_rectangleSeparatingBall {R : RationalRectangle} {x : PlanePoint}
    (hx : x ∉ R.carrier) :
    ∃ b : CompactRationalBall 2, 0 < b.2 ∧ rectangleSeparates R b ∧
      x ∈ compactRationalOpenBall 2 b := by
  classical
  change ¬ ∀ i, (R.1 i : ℝ) ≤ x i ∧ x i ≤ (R.2 i : ℝ) at hx
  obtain ⟨i, hi⟩ := Classical.not_forall.mp hx
  have hgap : x i < (R.1 i : ℝ) ∨ (R.2 i : ℝ) < x i := by
    by_contra! h
    exact hi h
  let g := max ((R.1 i : ℝ) - x i) (x i - (R.2 i : ℝ))
  have hg : 0 < g := by
    rcases hgap with hl | hr
    · exact (sub_pos.mpr hl).trans_le (le_max_left _ _)
    · exact (sub_pos.mpr hr).trans_le (le_max_right _ _)
  obtain ⟨r, hr, hrg⟩ := exists_rat_btwn (show (0 : ℝ) < g / 3 by positivity)
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (euclideanPresentation 2).dense x (r : ℝ) hr
  let c := (euclideanPresentation 2).ι k
  let v := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) k).getD 0
  have hci : c i = (v i : ℝ) := rfl
  have hxc : dist x c < (r : ℝ) := hk
  have hz := abs_lt.mp ((FrostmanDyadic.coord_distance_le x c i).trans_lt hxc)
  rw [hci] at hz
  refine ⟨(v, r), by exact_mod_cast hr, ⟨i, ?_⟩, hxc⟩
  rcases le_total (x i - (R.2 i : ℝ)) ((R.1 i : ℝ) - x i) with h | h
  · rw [show g = (R.1 i : ℝ) - x i from max_eq_left h] at hrg
    left
    change v i + r < R.1 i
    exact_mod_cast (show (v i : ℝ) + (r : ℝ) < (R.1 i : ℝ) by linarith)
  · rw [show g = x i - (R.2 i : ℝ) from max_eq_right h] at hrg
    right
    change R.2 i < v i - r
    exact_mod_cast (show (R.2 i : ℝ) < (v i : ℝ) - (r : ℝ) by linarith)

private theorem rectangle_disjoint_iff_cover {K : Set PlanePoint} (hK : IsCompact K)
    (R : RationalRectangle) :
    Disjoint K R.carrier ↔ ∃ bs : List (CompactRationalBall 2),
      Encodable.encode bs ∈ compactRationalCoverCodes 2 K ∧ ∀ b ∈ bs, rectangleSeparates R b := by
  classical
  constructor
  · intro h
    let I := {b : CompactRationalBall 2 // 0 < b.2 ∧ rectangleSeparates R b}
    let U (b : I) := compactRationalOpenBall 2 b.val
    have hc : K ⊆ ⋃ b : I, U b := by
      intro x hx
      obtain ⟨b, hb, hs, hxb⟩ := exists_rectangleSeparatingBall (Set.disjoint_left.mp h hx)
      exact mem_iUnion.mpr ⟨⟨b, hb, hs⟩, hxb⟩
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hc
    let bs := S.toList.map Subtype.val
    have hbs (b : CompactRationalBall 2) (hb : b ∈ bs) :
        0 < b.2 ∧ rectangleSeparates R b := by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
      exact a.property
    refine ⟨bs, ⟨bs, rfl, fun b hb => (hbs b hb).1, ?_⟩, fun b hb => (hbs b hb).2⟩
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion₂.mpr ⟨a.val, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩, hxa⟩
  · rintro ⟨bs, ⟨cs, hc, _, hcov⟩, hsep⟩
    obtain rfl := Encodable.encode_injective hc
    refine Set.disjoint_left.mpr fun x hx => ?_
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hcov hx)
    exact rectangleSeparates_sound (hsep b hb) hxb

private theorem rectangleSeparates_computable :
    Computable (fun z : RationalRectangle × CompactRationalBall 2 =>
      decide (∃ i : Fin 2, z.2.1 i + z.2.2 < z.1.1 i ∨ z.1.2 i < z.2.1 i - z.2.2)) := by
  let Z := RationalRectangle × CompactRationalBall 2
  have hr : Computable (fun z : Z => z.2.2) := Computable.snd.comp Computable.snd
  have H (i : Fin 2) : Computable (fun z : Z => decide
      (z.2.1 i + z.2.2 < z.1.1 i ∨ z.1.2 i < z.2.1 i - z.2.2)) := by
    have atI : Computable (fun v : Fin 2 → ℚ => v i) :=
      Computable.fin_app.comp Computable.id (Computable.const i)
    have hv := atI.comp (Computable.fst.comp (Computable.snd : Computable (Prod.snd : Z → _)))
    have hl := atI.comp (Computable.fst.comp (Computable.fst : Computable (Prod.fst : Z → _)))
    have hu := atI.comp (Computable.snd.comp (Computable.fst : Computable (Prod.fst : Z → _)))
    have h₁ := computable₂_ratLt.comp (computable₂_ratAdd.comp hv hr) hl
    have h₂ := computable₂_ratLt.comp hu (computable₂_ratSub.comp hv hr)
    exact (Primrec.or.to_comp.comp h₁ h₂).of_eq (fun _ => by simp)
  exact (Primrec.or.to_comp.comp (H 0) (H 1)).of_eq (fun _ => by simp [Fin.exists_fin_two])

/-- The prescribed cover oracle semidecides disjointness from a closed rational
rectangle, uniformly in its endpoints. -/
theorem EffectivelyCompactIn.isRE_disjoint_rectangle {A : Set ℕ} {K : Set PlanePoint}
    (hK : EffectivelyCompactIn 2 A K) : IsREIn A (fun R : RationalRectangle => Disjoint K R.carrier) := by
  let Z := RationalRectangle × List (CompactRationalBall 2)
  let f (z : Z) (b : CompactRationalBall 2) := decide
    (∃ i, b.1 i + b.2 < z.1.1 i ∨ z.1.2 i < b.1 i - b.2)
  have hf : Computable₂ f :=
    (rectangleSeparates_computable.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  have hc : IsREIn A (fun z : Z => Encodable.encode z.2 ∈ compactRationalCoverCodes 2 K) :=
    hK.2.comp (((finiteNet_balls_encode_computable 2).comp Computable.snd).computableIn)
  have hs : IsREIn A (fun z : Z => ∀ b ∈ z.2, rectangleSeparates z.1 b) := by
    have hall := finiteNet_list_all_computable (Prod.snd : Z → _) f Computable.snd hf
    classical
    apply isREIn_of_computable_decide
    exact hall.of_eq (fun z => by simp [f, rectangleSeparates])
  have he := IsREIn.exists (hc.and hs)
  convert he using 1
  funext R
  exact propext (rectangle_disjoint_iff_cover hK.1 R)

end Kolmogorov.PointToSet
