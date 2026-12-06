/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereGridCounting

/-!
# Computability of integer sphere-grid codes

Computable encodings of integer sphere cells, their admissibility relation,
and the rational lower corners used in the sphere-grid argument.
Lutz--Stull, Projection Theorems Using Effective Dimension, Theorem 4.4.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

@[instance_reducible]
private def sphereGridCellPrimcodable (m : ℕ) :
    Primcodable (SphereGridCell m) :=
  inferInstanceAs (Primcodable (Fin m → ℤ))

/-- Canonical word for an integer sphere-grid cell.
Lutz--Stull, Theorem 4.4, effective enumeration. -/
def sphereGridCellWord {m : ℕ} (Q : SphereGridCell m) : BitString :=
  letI : Encodable (SphereGridCell m) :=
    (sphereGridCellPrimcodable m).toEncodable
  natBits (Encodable.encode Q)

/-- Decode an integer sphere-grid cell from a bit string, using zero
when the decoded natural number is not a cell code.
Lutz--Stull, Theorem 4.4, effective enumeration. -/
def sphereGridDecodedCell (m : ℕ) (w : BitString) :
    SphereGridCell m :=
  letI : Encodable (SphereGridCell m) :=
    (sphereGridCellPrimcodable m).toEncodable
  (Encodable.decode (α := SphereGridCell m) (decodeBits w)).getD 0

/-- The relation enumerated at parameter r consists of canonical words
of admissible scale-r cells.
Lutz--Stull, Theorem 4.4, effective sphere-grid enumeration. -/
def sphereGridCellRelation (m : ℕ) (a w : BitString) : Prop :=
  let Q := sphereGridDecodedCell m w
  w = sphereGridCellWord Q ∧
    SphereGridAdmissible (decodeBits a) Q

/-- Canonical-cell equality and the integer shell test are decidable.
Lutz--Stull, Theorem 4.4, effective enumeration. -/
instance sphereGridCellRelationDecidable (m : ℕ)
    (a w : BitString) : Decidable (sphereGridCellRelation m a w) := by
  unfold sphereGridCellRelation
  infer_instance

private theorem finiteNatSum_computable
    {α : Type*} [Primcodable α] (n : ℕ)
    (f : Fin n → α → ℕ) (hf : ∀ j, Computable (f j)) :
    Computable (fun a : α => ∑ j : Fin n, f j a) := by
  have hlist (l : List (Fin n)) :
      Computable (fun a : α => (l.map (fun j => f j a)).sum) := by
    induction l with
    | nil =>
        simpa using (Computable.const (0 : ℕ) :
          Computable (fun _ : α => (0 : ℕ)))
    | cons j l ih =>
        have h := Primrec.nat_add.to_comp.comp (hf j) ih
        simpa only [List.map_cons, List.sum_cons] using h
  have h := hlist (List.finRange n)
  exact h.of_eq (fun a =>
    (Fin.sum_univ_def (fun j : Fin n => f j a)).symm)

private theorem sphereGridNearAbs_computable :
    Computable sphereGridNearAbs := by
  have hleft := ComputableReals.primrec_intNatAbs.to_comp
  have hplus :=
    (Kolmogorov.primrec_intAdd.comp Primrec.id (Primrec.const 1)).to_comp
  have hright := ComputableReals.primrec_intNatAbs.to_comp.comp hplus
  have h := Primrec.nat_min.to_comp.comp hleft hright
  exact h

private theorem sphereGridMinSquare_computable (m : ℕ) :
    Computable (sphereGridMinSquare : SphereGridCell m → ℕ) := by
  have hterm (j : Fin m) :
      Computable (fun Q : SphereGridCell m =>
        sphereGridNearAbs (Q j) ^ 2) := by
    have heval := Computable.fin_app.comp
      (Computable.id : Computable (fun Q : Fin m → ℤ => Q))
      (Computable.const (α := Fin m → ℤ) j)
    have heval' := heval.of_eq (fun _ => rfl)
    have ha := sphereGridNearAbs_computable.comp heval'
    have h := Primrec.nat_mul.to_comp.comp ha ha
    have hfun : (fun Q : SphereGridCell m =>
          sphereGridNearAbs (Q j) ^ 2) =
        (fun Q : SphereGridCell m =>
          sphereGridNearAbs (Q j) * sphereGridNearAbs (Q j)) := by
      funext Q
      simp only [pow_two]
    rw [hfun]
    exact h
  exact finiteNatSum_computable (α := SphereGridCell m) m
    (fun j Q => sphereGridNearAbs (Q j) ^ 2) hterm

private theorem sphereGridMaxSquare_computable (m : ℕ) :
    Computable (sphereGridMaxSquare : SphereGridCell m → ℕ) := by
  have hterm (j : Fin m) :
      Computable (fun Q : SphereGridCell m =>
        (sphereGridNearAbs (Q j) + 1) ^ 2) := by
    have heval := Computable.fin_app.comp
      (Computable.id : Computable (fun Q : Fin m → ℤ => Q))
      (Computable.const (α := Fin m → ℤ) j)
    have heval' := heval.of_eq (fun _ => rfl)
    have ha := sphereGridNearAbs_computable.comp heval'
    have hs := Primrec.succ.to_comp.comp ha
    have h := Primrec.nat_mul.to_comp.comp hs hs
    have hfun : (fun Q : SphereGridCell m =>
          (sphereGridNearAbs (Q j) + 1) ^ 2) =
        (fun Q : SphereGridCell m =>
          (sphereGridNearAbs (Q j)).succ *
            (sphereGridNearAbs (Q j)).succ) := by
      funext Q
      simp only [pow_two, Nat.succ_eq_add_one]
    rw [hfun]
    exact h
  exact finiteNatSum_computable (α := SphereGridCell m) m
    (fun j Q => (sphereGridNearAbs (Q j) + 1) ^ 2) hterm

private theorem sphereGridScale_computable :
    Computable sphereGridScale := by
  have h := Kolmogorov.comp_pow
  exact h.of_eq (fun r => by simp [sphereGridScale])

private theorem sphereGridAdmissible_decidable_computable (m : ℕ) :
    Computable (fun p : ℕ × SphereGridCell m =>
      decide (SphereGridAdmissible p.1 p.2)) := by
  let : Primcodable (SphereGridCell m) :=
    sphereGridCellPrimcodable m
  have hr := sphereGridScale_computable.comp
    (Computable.fst : Computable (fun p : ℕ × SphereGridCell m => p.1))
  have hr2 := Primrec.nat_mul.to_comp.comp hr hr
  have hmin := (sphereGridMinSquare_computable m).comp
    (Computable.snd : Computable (fun p : ℕ × SphereGridCell m => p.2))
  have hmax := (sphereGridMaxSquare_computable m).comp
    (Computable.snd : Computable (fun p : ℕ × SphereGridCell m => p.2))
  have hle : Computable₂ (fun a b : ℕ => decide (a ≤ b)) :=
    Primrec.nat_le.decide.to_comp
  have hleft := Computable₂.comp hle hmin hr2
  have hright := Computable₂.comp hle hr2 hmax
  have hand :=
    Computable₂.comp
      ((Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp)
      hleft hright
  exact hand.of_eq fun p => by
    simp [SphereGridAdmissible, pow_two, Bool.decide_and]

private theorem sphereGridDecodedCell_computable (m : ℕ) :
    Computable (sphereGridDecodedCell m) := by
  let : Primcodable (SphereGridCell m) :=
    sphereGridCellPrimcodable m
  let : Encodable (SphereGridCell m) :=
    (sphereGridCellPrimcodable m).toEncodable
  have hd := Computable.decode (α := SphereGridCell m)
  have hnat := decodeBits_computable
  have hdecode := hd.comp hnat
  have h := Computable.option_getD hdecode
    (Computable.const (α := BitString) (0 : SphereGridCell m))
  exact h.of_eq (fun w => by
    simp [sphereGridDecodedCell])

private theorem sphereGridCellWord_computable (m : ℕ) :
    Computable (@sphereGridCellWord m) := by
  let : Primcodable (SphereGridCell m) :=
    sphereGridCellPrimcodable m
  let : Encodable (SphereGridCell m) :=
    (sphereGridCellPrimcodable m).toEncodable
  have he := Computable.encode (α := SphereGridCell m)
  have h := natBits_computable.comp he
  exact h.of_eq (fun Q => by
    simp [sphereGridCellWord, natBits])

private theorem sphereGridCellRelation_decidable_computable (m : ℕ) :
    Computable (fun p : BitString × BitString =>
      decide (sphereGridCellRelation m p.1 p.2)) := by
  have hQ := (sphereGridDecodedCell_computable m).comp
    (Computable.snd : Computable (fun p : BitString × BitString => p.2))
  have hword := (sphereGridCellWord_computable m).comp hQ
  have heqTest : Computable₂ (fun a b : BitString => decide (a = b)) :=
    Primrec.eq.decide.to_comp
  have heq := Computable₂.comp heqTest
    (Computable.snd : Computable (fun p : BitString × BitString => p.2))
    hword
  have hr := decodeBits_computable.comp
    (Computable.fst : Computable (fun p : BitString × BitString => p.1))
  have hargs := hr.pair hQ
  have hadm := (sphereGridAdmissible_decidable_computable m).comp hargs
  have hand :=
    Computable₂.comp
      ((Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp)
      heq hadm
  exact hand.of_eq fun p => by
    simp [sphereGridCellRelation, Bool.decide_and]

private def sphereGridCellRelationPart (m : ℕ)
    (p : BitString × BitString) : Part ℕ :=
  if sphereGridCellRelation m p.1 p.2 then Part.some 0 else Part.none

/-- The admissible sphere-grid family is uniformly recursively
enumerable, with one procedure for all scales.
Lutz--Stull, Theorem 4.4, effective sphere-grid enumeration. -/
theorem sphereGridCellRelation_uniformlyRE (m : ℕ) :
    UniformlyREIn (∅ : Set ℕ) (sphereGridCellRelation m) := by
  have htest := sphereGridCellRelation_decidable_computable m
  have htestIn : ComputableIn {charOracle (∅ : Set ℕ)}
      (fun p : BitString × BitString =>
        decide (sphereGridCellRelation m p.1 p.2)) :=
    htest.computableIn
  have hconst : ComputableIn {charOracle (∅ : Set ℕ)}
      (fun _ : BitString × BitString => (0 : ℕ)) :=
    ComputableIn.const 0
  have hnone : PartrecIn {charOracle (∅ : Set ℕ)}
      (fun _ : BitString × BitString => (Part.none : Part ℕ)) :=
    PartrecIn.none
  have hpart : PartrecIn {charOracle (∅ : Set ℕ)}
      (sphereGridCellRelationPart m) := by
    have h := PartrecIn.cond htestIn hconst.partrecIn hnone
    exact h.of_eq fun p => by
      simp [sphereGridCellRelationPart]
  apply uniformlyREIn_of_domain (∅ : Set ℕ)
    (sphereGridCellRelation m) (sphereGridCellRelationPart m) hpart
  intro a w
  by_cases h : sphereGridCellRelation m a w
  · simp [sphereGridCellRelationPart, h]
  · simp [sphereGridCellRelationPart, h]

/-- A canonical cell word decodes back to the cell.
Lutz--Stull, Theorem 4.4, effective sphere-grid enumeration. -/
@[simp] theorem sphereGridDecodedCell_word {m : ℕ}
    (Q : SphereGridCell m) :
    sphereGridDecodedCell m (sphereGridCellWord Q) = Q := by
  let : Primcodable (SphereGridCell m) :=
    sphereGridCellPrimcodable m
  let : Encodable (SphereGridCell m) :=
    (sphereGridCellPrimcodable m).toEncodable
  simp [sphereGridDecodedCell, sphereGridCellWord, natBits,
    decodeBits_natBits, Encodable.encodek]

/-- Every admissible cell occurs in the uniformly enumerable fiber at
its scale.
Lutz--Stull, Theorem 4.4, effective sphere-grid enumeration. -/
theorem sphereGridCellRelation_word {m r : ℕ}
    {Q : SphereGridCell m} (hQ : SphereGridAdmissible r Q) :
    sphereGridCellRelation m (natBits r) (sphereGridCellWord Q) := by
  simp [sphereGridCellRelation, hQ, natBits, decodeBits_natBits]

private def sphereGridRationalVector (m : ℕ)
    (p : BitString × ℕ) : Fin m → ℚ :=
  fun i => ((sphereGridDecodedCell m p.1 i : ℤ) : ℚ) /
    (2 : ℚ) ^ p.2

/-- Encode the rational lower corner associated with a cell word and
its scale.
Lutz--Stull, Theorem 4.4, grid coding reduction. -/
def sphereGridRationalCode (m : ℕ)
    (p : BitString × ℕ) : BitString :=
  rationalEuclideanVectorCode m (sphereGridRationalVector m p)

private theorem sphereGridFinCoordinates_computable
    {α : Type*} [Primcodable α] {n : ℕ}
    (f : α → Fin n → ℚ)
    (hf : ∀ j : Fin n, Computable (fun a => f a j)) :
    Computable f := by
  have hv : Computable (fun a : α =>
      List.Vector.ofFn (fun j : Fin n => f a j)) :=
    Computable.vector_ofFn hf
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun a => by
    funext j
    simp only [List.Vector.get_ofFn])

private theorem intCastRat_computable :
    Computable (fun z : ℤ => (z : ℚ)) := by
  exact Kolmogorov.computable_of_num_den
    (f := fun z : ℤ => (z : ℚ))
    (N := fun z : ℤ => z)
    (D := fun _ : ℤ => 1)
    (Computable.id : Computable (fun z : ℤ => z))
    (Computable.const (α := ℤ) (1 : ℕ))
    (fun _ => by norm_num)
    (fun _ => by simp)

private theorem sphereGridRationalVector_computable (m : ℕ) :
    Computable (sphereGridRationalVector m) := by
  let : Primcodable (SphereGridCell m) :=
    sphereGridCellPrimcodable m
  let : Encodable (SphereGridCell m) :=
    (sphereGridCellPrimcodable m).toEncodable
  have hcoord : ∀ i : Fin m, Computable
      (fun p : BitString × ℕ => sphereGridRationalVector m p i) := by
    intro i
    have hQ := (sphereGridDecodedCell_computable m).comp
      (Computable.fst : Computable (fun p : BitString × ℕ => p.1))
    have hQ' : Computable (fun p : BitString × ℕ =>
        (sphereGridDecodedCell m p.1 : Fin m → ℤ)) := hQ
    have heval := Computable.fin_app.comp hQ'
      (Computable.const (α := BitString × ℕ) i)
    have heval' := heval.of_eq (fun _ => rfl)
    have hden := Kolmogorov.comp_pow.comp
      (Computable.snd : Computable (fun p : BitString × ℕ => p.2))
    have h := Kolmogorov.computable_of_num_den
      (f := fun p : BitString × ℕ => sphereGridRationalVector m p i)
      (N := fun p : BitString × ℕ =>
        (sphereGridDecodedCell m p.1 i : ℤ))
      (D := fun p : BitString × ℕ => (2 : ℕ) ^ p.2)
      heval' hden
      (fun p => Nat.two_pow_pos p.2)
      (fun p => by
        simp only [sphereGridRationalVector, Nat.cast_pow, Nat.cast_ofNat])
    exact h
  exact sphereGridFinCoordinates_computable
    (sphereGridRationalVector m) hcoord

private theorem sphereGridRationalCode_computable (m : ℕ) :
    Computable (sphereGridRationalCode m) := by
  have h := (rationalEuclideanVectorCode_computable m).comp
    (sphereGridRationalVector_computable m)
  exact h.of_eq (fun _ => rfl)

/-- Converting a cell word and its scale to the corresponding rational
lower corner costs only a self-delimiting precision parameter.
Lutz--Stull, Theorem 4.4, grid coding reduction. -/
theorem sphereGridRationalCode_complexity (m : ℕ) :
    ∃ c : ℝ, ∀ (w : BitString) (r : ℕ),
      (oracleComplexity (∅ : Set ℕ)
        (sphereGridRationalCode m (w, r)) : ℝ) ≤
      (oracleComplexity (∅ : Set ℕ) w : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  exact oracle_precision_parameter_cost (∅ : Set ℕ)
    (sphereGridRationalCode m)
    (sphereGridRationalCode_computable m)

end Kolmogorov.PointToSet
