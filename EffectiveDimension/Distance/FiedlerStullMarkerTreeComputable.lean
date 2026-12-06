/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeCoords
import EffectiveDimension.OuterMeasure.ComputableFiniteSearch
import KolmogorovMathlib.StoppingComplexity.CeilLog

/-!
# The candidate weights are computable

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

The integer data of a candidate node is a primitive recursive function of the node, and the
candidate weight of the node restricted to the nodes of depth `nOf r` whose fine centre lies in a
cell within three cells of the cell with index `a` at precision `r` is a computable rational
function of the node, `r` and `a`.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

noncomputable section

namespace MarkerTree

private theorem primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

theorem primrec_stageLog : Primrec stageLog := by
  unfold stageLog
  exact primrec_pow2.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 10))

theorem primrec_stageCeiling : Primrec stageCeiling :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp (Primrec.const 21) Primrec.id) (Primrec.const 10)

theorem primrec_levelOf : Primrec₂ levelOf := by
  unfold levelOf
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_stageScale.comp Primrec.fst)
    (primrec_pow2.comp (Primrec.nat_sub.comp (primrec_stageLog.comp Primrec.fst)
      (Primrec.const 7)))) Primrec.snd

/-- The context of one step: stage number, integer data, move. -/
abbrev CandCtx := ℕ × CandState × RawStage

theorem primrec_candStep : Primrec (fun x : CandCtx => candStep x.1 x.2.1 x.2.2) := by
  have hn : Primrec (fun x : CandCtx => x.1) := Primrec.fst
  have hs : Primrec (fun x : CandCtx => x.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun x : CandCtx => x.2.2) := Primrec.snd.comp Primrec.snd
  have hA0 : Primrec (fun x : CandCtx => x.2.1.1) := Primrec.fst.comp hs
  have hA1 : Primrec (fun x : CandCtx => x.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hs)
  have hH : Primrec (fun x : CandCtx => x.2.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hp : Primrec (fun x : CandCtx => x.2.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs)))
  have hbits : Primrec (fun x : CandCtx => x.2.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))))
  have hok : Primrec (fun x : CandCtx => x.2.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))))
  have ht1 : Primrec (fun x : CandCtx => x.2.2.1) := Primrec.fst.comp ht
  have ht2 : Primrec (fun x : CandCtx => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp ht)
  have htl : Primrec (fun x : CandCtx => x.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hti : Primrec (fun x : CandCtx => x.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht)))
  have htj : Primrec (fun x : CandCtx => x.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht)))
  have hm : Primrec (fun x : CandCtx => stageScale x.1) := primrec_stageScale.comp hn
  have hL : Primrec (fun x : CandCtx => levelOf x.1 x.2.2.2.2.1) := primrec_levelOf.comp hn htl
  have hh : Primrec (fun x : CandCtx => stageGridLevel (levelOf x.1 x.2.2.2.2.1)) :=
    primrec_stageGridLevel.comp hL
  have hJf : Primrec (fun x : CandCtx => stageWidth (levelOf x.1 x.2.2.2.2.1)) :=
    primrec_stageWidth.comp hL
  have hsubH : Primrec (fun x : CandCtx => stageScale x.1 - x.2.1.2.2.1) :=
    Primrec.nat_sub.comp hm hH
  have hsubh : Primrec (fun x : CandCtx =>
      stageGridLevel (levelOf x.1 x.2.2.2.2.1) - stageScale x.1) := Primrec.nat_sub.comp hh hm
  have hP0 : Primrec (fun x : CandCtx => x.2.1.1 * 2 ^ (stageScale x.1 - x.2.1.2.2.1) + x.2.2.1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hA0 (primrec_pow2.comp hsubH)) ht1
  have hP1 : Primrec (fun x : CandCtx =>
      x.2.1.2.1 * 2 ^ (stageScale x.1 - x.2.1.2.2.1) + x.2.2.2.1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hA1 (primrec_pow2.comp hsubH)) ht2
  have hX0 : Primrec (fun x : CandCtx =>
      (x.2.1.1 * 2 ^ (stageScale x.1 - x.2.1.2.2.1) + x.2.2.1) *
        2 ^ (stageGridLevel (levelOf x.1 x.2.2.2.2.1) - stageScale x.1) +
        11 * 2 ^ stageWidth (levelOf x.1 x.2.2.2.2.1) + x.2.2.2.2.2.1) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp hP0 (primrec_pow2.comp hsubh))
      (Primrec.nat_mul.comp (Primrec.const 11) (primrec_pow2.comp hJf))) hti
  have hX1 : Primrec (fun x : CandCtx =>
      (x.2.1.2.1 * 2 ^ (stageScale x.1 - x.2.1.2.2.1) + x.2.2.2.1) *
        2 ^ (stageGridLevel (levelOf x.1 x.2.2.2.2.1) - stageScale x.1) + x.2.2.2.2.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hP1 (primrec_pow2.comp hsubh)) htj
  have hceil : Primrec (fun x : CandCtx => stageCeiling (levelOf x.1 x.2.2.2.2.1)) :=
    primrec_stageCeiling.comp hL
  have hJc : Primrec (fun x : CandCtx => stageScale x.1 - x.2.1.2.2.2.1 - 5) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp hm hp) (Primrec.const 5)
  have hmb : Primrec (fun x : CandCtx => moveBits x.1 x.2.1.2.2.2.1 x.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) hJc)
      (Primrec.nat_sub.comp (primrec_stageLog.comp hn) (Primrec.const 7)))
      (Primrec.nat_mul.comp (Primrec.const 2) hJf)
  have hrange : PrimrecPred (fun x : CandCtx => RangeCond x.1 x.2.1.2.2.2.1 x.2.2) := by
    have e1 : Primrec (fun x : CandCtx => 2 ^ (stageScale x.1 - x.2.1.2.2.2.1 - 5)) :=
      primrec_pow2.comp hJc
    have e2 : Primrec (fun x : CandCtx => 2 ^ (stageLog x.1 - 7)) :=
      primrec_pow2.comp (Primrec.nat_sub.comp (primrec_stageLog.comp hn) (Primrec.const 7))
    have e3 : Primrec (fun x : CandCtx => 2 ^ stageWidth (levelOf x.1 x.2.2.2.2.1)) :=
      primrec_pow2.comp hJf
    exact (Primrec.nat_lt.comp ht1 e1).and ((Primrec.nat_lt.comp ht2 e1).and
      ((Primrec.nat_lt.comp htl e2).and ((Primrec.nat_lt.comp hti e3).and
        (Primrec.nat_lt.comp htj e3))))
  have hok' : Primrec (fun x : CandCtx =>
      x.2.1.2.2.2.2.2 && decide (RangeCond x.1 x.2.1.2.2.2.1 x.2.2)) :=
    Primrec.and.comp hok hrange.decide
  exact hX0.pair (hX1.pair (hh.pair (hceil.pair ((Primrec.nat_add.comp hbits hmb).pair hok'))))

theorem computable_candState : Computable candState := by
  have hrec : Primrec (fun l : List RawStage =>
      @List.recOn RawStage (fun _ => CandState) l ((0, 0, 0, 0, 0, true) : CandState)
        fun t l' ih => candStep (l'.length + 1) ih t) := by
    refine Primrec.list_rec (α := List RawStage) (f := fun l => l)
      (g := fun _ => ((0, 0, 0, 0, 0, true) : CandState))
      (h := fun _ p => candStep (p.2.1.length + 1) p.2.2 p.1) Primrec.id (Primrec.const _) ?_
    have hl : Primrec (fun x : List RawStage × (RawStage × List RawStage × CandState) =>
        x.2.2.1.length + 1) :=
      Primrec.succ.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    exact primrec_candStep.comp (hl.pair ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.fst.comp Primrec.snd)))
  have heq : ∀ l : List RawStage,
      (@List.recOn RawStage (fun _ => CandState) l ((0, 0, 0, 0, 0, true) : CandState)
        fun t l' ih => candStep (l'.length + 1) ih t) = candState l := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih => simp only [candState, ← ih]
  exact hrec.to_comp.of_eq heq

/-- The depth of the tree used at precision `r`. -/
def nOf (r : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 (r + 2)) + 1

theorem primrec_nOf : Primrec nOf :=
  Primrec.nat_add.comp (primrec_clogTwo.comp (primrec_clogTwo.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))) (Primrec.const 1)

/-- The first coordinate of the cell of the fine centre of a node at precision `r`. -/
def cell0 (z : List RawStage) (r : ℕ) : ℕ := (candState z).1 * 2 ^ r / 2 ^ (candState z).2.2.1

/-- The second coordinate of the cell of the fine centre of a node at precision `r`. -/
def cell1 (z : List RawStage) (r : ℕ) : ℕ := (candState z).2.1 * 2 ^ r / 2 ^ (candState z).2.2.1

/-- A node of depth `nOf r`, in range, whose fine centre lies in a cell within three cells of the
cell with index `a` at precision `r`. -/
def candNearB (z : List RawStage) (r : ℕ) (a : Fin 2 → ℤ) : Bool :=
  decide (z.length = nOf r) && candOk z && decide (((a 0 : ℤ) : ℚ) - 3 ≤ (cell0 z r : ℚ)) &&
    decide ((cell0 z r : ℚ) ≤ ((a 0 : ℤ) : ℚ) + 3) &&
    decide (((a 1 : ℤ) : ℚ) - 3 ≤ (cell1 z r : ℚ)) &&
    decide ((cell1 z r : ℚ) ≤ ((a 1 : ℤ) : ℚ) + 3)

/-- The candidate weight of a node near the cell index `a` at precision `r`, zero otherwise. -/
def candF (p : List RawStage × ℕ × (Fin 2 → ℤ)) : ℚ :=
  cond (candNearB p.1 p.2.1 p.2.2) ((2 : ℚ)⁻¹ ^ candBits p.1) 0

private theorem computable_intCastRat : Computable (fun z : ℤ => (z : ℚ)) :=
  computable_of_num_den (N := fun z : ℤ => z) (D := fun _ => 1) Computable.id
    (Computable.const 1) (fun _ => one_pos) (fun z => by simp)

private theorem computable_inv_two_pow : Computable (fun k : ℕ => (2 : ℚ)⁻¹ ^ k) := by
  refine computable_of_num_den (N := fun _ => (1 : ℤ)) (D := fun k => 2 ^ k)
    (Computable.const 1) (primrec_pow2.to_comp) (fun k => by positivity) (fun k => ?_)
  simp [inv_pow]

theorem computable_candF : Computable candF := by
  have hz : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => p.1) := Computable.fst
  have hr : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have ha : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hcs : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => candState p.1) :=
    computable_candState.comp hz
  have hA0 : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => (candState p.1).1) :=
    Computable.fst.comp hcs
  have hA1 : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => (candState p.1).2.1) :=
    Computable.fst.comp (Computable.snd.comp hcs)
  have hH : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => (candState p.1).2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hcs))
  have hbits : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => candBits p.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp hcs))))
  have hok : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => candOk p.1) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp hcs))))
  have hpr : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => 2 ^ p.2.1) :=
    primrec_pow2.to_comp.comp hr
  have hpH : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => 2 ^ (candState p.1).2.2.1) :=
    primrec_pow2.to_comp.comp hH
  have hc0 : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => cell0 p.1 p.2.1) := by
    have h := Computable₂.comp Primrec.nat_div.to_comp
      (Computable₂.comp Primrec.nat_mul.to_comp hA0 hpr) hpH
    exact h
  have hc1 : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => cell1 p.1 p.2.1) := by
    have h := Computable₂.comp Primrec.nat_div.to_comp
      (Computable₂.comp Primrec.nat_mul.to_comp hA1 hpr) hpH
    exact h
  have hq0 : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => ((cell0 p.1 p.2.1 : ℕ) : ℚ)) :=
    computable_nat_to_rat.comp hc0
  have hq1 : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => ((cell1 p.1 p.2.1 : ℕ) : ℚ)) :=
    computable_nat_to_rat.comp hc1
  have haj : ∀ j : Fin 2, Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) =>
      ((p.2.2 j : ℤ) : ℚ)) := fun j =>
    computable_intCastRat.comp (Computable.fin_app.comp ha (Computable.const j))
  have hlo : ∀ j : Fin 2, Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) =>
      ((p.2.2 j : ℤ) : ℚ) - 3) := fun j =>
    Computable₂.comp computable₂_ratSub (haj j) (Computable.const 3)
  have hhi : ∀ j : Fin 2, Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) =>
      ((p.2.2 j : ℤ) : ℚ) + 3) := fun j =>
    Computable₂.comp computable₂_ratAdd (haj j) (Computable.const 3)
  have hlen : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) =>
      decide (p.1.length = nOf p.2.1)) :=
    Computable₂.comp (PrimrecRel.decide Primrec.eq).to_comp
      (Primrec.list_length.to_comp.comp hz) (primrec_nOf.to_comp.comp hr)
  have hand : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp
  have hB : Computable (fun p : List RawStage × ℕ × (Fin 2 → ℤ) => candNearB p.1 p.2.1 p.2.2) := by
    have h := Computable₂.comp hand (Computable₂.comp hand (Computable₂.comp hand
      (Computable₂.comp hand (Computable₂.comp hand hlen hok)
        (Computable₂.comp computable_ratLe (hlo 0) hq0))
      (Computable₂.comp computable_ratLe hq0 (hhi 0)))
      (Computable₂.comp computable_ratLe (hlo 1) hq1))
      (Computable₂.comp computable_ratLe hq1 (hhi 1))
    exact h
  exact Computable.cond hB (computable_inv_two_pow.comp hbits) (Computable.const 0)

end MarkerTree

end

end Kolmogorov.PointToSet
