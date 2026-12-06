/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicHalfOpenIncidence
import KolmogorovMathlib.Interface.ComputableReals.Part01
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact integer tests for the overlap of dyadic graph cells -/

namespace Kolmogorov.PointToSet

open ComputableReals

/-- The precision, signed point address, and signed graph-parameter address
in slope/intercept order. -/
abbrev DyadicGraphQuery := ℕ × (ℤ × ℤ) × (ℤ × ℤ)

private def graphCornerBelow (p : DyadicGraphQuery) (da dx : ℤ) : Prop :=
  (p.2.2.1+da)*(p.2.1.1+dx) + p.2.2.2*(2:ℤ)^p.1 <
    (p.2.1.2+1)*(2:ℤ)^p.1

private def graphCornerAbove (p : DyadicGraphQuery) (da dx : ℤ) : Prop :=
  p.2.1.2*(2:ℤ)^p.1 <
    (p.2.2.1+da)*(p.2.1.1+dx) + (p.2.2.2+1)*(2:ℤ)^p.1

/-- The integer strict overlap test, expressed as two four-corner disjunctions. -/
def dyadicGraphIntegerHit (p : DyadicGraphQuery) : Prop :=
  (graphCornerBelow p 0 0 ∨ graphCornerBelow p 0 1 ∨
    graphCornerBelow p 1 0 ∨ graphCornerBelow p 1 1) ∧
  (graphCornerAbove p 0 0 ∨ graphCornerAbove p 0 1 ∨
    graphCornerAbove p 1 0 ∨ graphCornerAbove p 1 1)

instance (p : DyadicGraphQuery) : Decidable (dyadicGraphIntegerHit p) := by
  unfold dyadicGraphIntegerHit graphCornerAbove graphCornerBelow
  infer_instance

/-- Executable test using only signed integer arithmetic. -/
def dyadicGraphIntegerHitBool (p : DyadicGraphQuery) : Bool :=
  decide (dyadicGraphIntegerHit p)

private theorem graphQuery_scale_primrec :
    Primrec (fun p : DyadicGraphQuery => (2:ℤ)^p.1) := by
  have hpow : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hNat : Primrec (fun p : DyadicGraphQuery => (2:ℕ)^p.1) :=
    hpow.comp (Primrec.const 2) Primrec.fst
  exact (primrec_natCastInt.comp hNat).of_eq (fun _ => by push_cast; rfl)

private theorem graphCornerBelow_primrec (da dx : ℤ) :
    PrimrecPred (fun p : DyadicGraphQuery => graphCornerBelow p da dx) := by
  have hy : Primrec (fun p : DyadicGraphQuery => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hx : Primrec (fun p : DyadicGraphQuery => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec (fun p : DyadicGraphQuery => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec (fun p : DyadicGraphQuery => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact PrimrecRel.comp primrec_intLt
    (primrec_intAdd.comp
      (primrec_intMul.comp (primrec_intAdd.comp ha (Primrec.const da))
        (primrec_intAdd.comp hx (Primrec.const dx)))
      (primrec_intMul.comp hb graphQuery_scale_primrec))
    (primrec_intMul.comp (primrec_intAdd.comp hy (Primrec.const 1)) graphQuery_scale_primrec)

private theorem graphCornerAbove_primrec (da dx : ℤ) :
    PrimrecPred (fun p : DyadicGraphQuery => graphCornerAbove p da dx) := by
  have hy : Primrec (fun p : DyadicGraphQuery => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hx : Primrec (fun p : DyadicGraphQuery => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec (fun p : DyadicGraphQuery => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec (fun p : DyadicGraphQuery => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact PrimrecRel.comp primrec_intLt
    (primrec_intMul.comp hy graphQuery_scale_primrec)
    (primrec_intAdd.comp
      (primrec_intMul.comp (primrec_intAdd.comp ha (Primrec.const da))
        (primrec_intAdd.comp hx (Primrec.const dx)))
      (primrec_intMul.comp (primrec_intAdd.comp hb (Primrec.const 1)) graphQuery_scale_primrec))

/-- The integer test is primitive recursive even with variable precision and
arbitrary signed addresses. -/
theorem primrec_dyadicGraphIntegerHitBool : Primrec dyadicGraphIntegerHitBool := by
  have hp : PrimrecPred dyadicGraphIntegerHit :=
    PrimrecPred.and
      ((graphCornerBelow_primrec 0 0).or ((graphCornerBelow_primrec 0 1).or
        ((graphCornerBelow_primrec 1 0).or (graphCornerBelow_primrec 1 1))))
      ((graphCornerAbove_primrec 0 0).or ((graphCornerAbove_primrec 0 1).or
        ((graphCornerAbove_primrec 1 0).or (graphCornerAbove_primrec 1 1))))
  exact hp.decide

private theorem graphCorner_cast (S : ℝ) (hS : 0 < S) (a x b : ℝ) :
    (a/S)*(x/S) + b/S = (a*x+b*S)/S^2 := by
  field_simp

/-- The integer predicate is exactly the pair of strict comparisons between
the real half-open ordinate endpoints and the extremal corner values. -/
theorem dyadicGraphIntegerHit_iff_real_corners (n : ℕ) (x y a b : ℤ) :
    let S : ℝ := 2^n
    let x₀ := (x:ℝ)/S
    let x₁ := ((x:ℝ)+1)/S
    let y₀ := (y:ℝ)/S
    let y₁ := ((y:ℝ)+1)/S
    let a₀ := (a:ℝ)/S
    let a₁ := ((a:ℝ)+1)/S
    let b₀ := (b:ℝ)/S
    let b₁ := ((b:ℝ)+1)/S
    dyadicGraphIntegerHit (n,(x,y),(a,b)) ↔
      b₀ + min (min (a₀*x₀) (a₀*x₁)) (min (a₁*x₀) (a₁*x₁)) < y₁ ∧
      y₀ < b₁ + max (max (a₀*x₀) (a₀*x₁)) (max (a₁*x₀) (a₁*x₁)) := by
  dsimp only
  let S : ℝ := 2^n
  have hS : 0 < S := by dsimp [S]; positivity
  have hS2 : 0 < S^2 := by positivity
  have hLo (da dx : ℤ) :
      graphCornerBelow (n,(x,y),(a,b)) da dx ↔
        (b:ℝ)/S + (((a:ℝ)+(da:ℝ))/S)*(((x:ℝ)+(dx:ℝ))/S) < ((y:ℝ)+1)/S := by
    rw [add_comm, graphCorner_cast S hS,
      show ((y:ℝ)+1)/S = (((y:ℝ)+1)*S)/S^2 by field_simp]
    rw [div_lt_div_iff_of_pos_right hS2]
    unfold graphCornerBelow
    dsimp [S]
    exact_mod_cast Iff.rfl
  have hHi (da dx : ℤ) :
      graphCornerAbove (n,(x,y),(a,b)) da dx ↔
        (y:ℝ)/S < ((b:ℝ)+1)/S + (((a:ℝ)+(da:ℝ))/S)*(((x:ℝ)+(dx:ℝ))/S) := by
    rw [add_comm (((b:ℝ)+1)/S), graphCorner_cast S hS,
      show (y:ℝ)/S = ((y:ℝ)*S)/S^2 by field_simp]
    rw [div_lt_div_iff_of_pos_right hS2]
    unfold graphCornerAbove
    dsimp [S]
    exact_mod_cast Iff.rfl
  unfold dyadicGraphIntegerHit
  simp only [hLo,hHi,Int.cast_zero,Int.cast_one,add_zero]
  change (_ ∧ _) ↔ (b:ℝ)/S + _ < _ ∧ _ < ((b:ℝ)+1)/S+_
  simp only [← min_add_add_left, ← max_add_add_left, min_lt_iff, lt_max_iff]
  tauto

/-- The executable test recognizes the repository's literal half-open
point-cell and graph-dual-cell incidence, including signed boundary cases. -/
theorem dyadicGraphIntegerHitBool_iff_tubeMeets (n : ℕ) (Q L : DyadicCellAddress) :
    dyadicGraphIntegerHitBool (n,Q,L) = true ↔ DyadicTubeMeetsPointCell n Q L := by
  rcases Q with ⟨x,y⟩
  rcases L with ⟨a,b⟩
  rw [dyadicGraphIntegerHitBool, decide_eq_true_eq,
    dyadicTubeMeetsPointCell_iff_graphIncidence, dyadicGraphCellIncidence_iff]
  simpa [dyadicGraphCellLower, dyadicGraphCellUpper, dyadicCornerMin, dyadicCornerMax]
    using dyadicGraphIntegerHit_iff_real_corners n x y a b

end Kolmogorov.PointToSet
