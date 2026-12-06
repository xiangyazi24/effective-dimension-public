/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Stage decoders for the marker construction

Fiedler–Stull (2309.11701), Lemma 28, strict saturation. A stage `n` has the
scale `m_n = 2^(2^(n+10))`, a marker level `L`, the grid level
`h = L + 3 + ⌊21 L / 40⌋` and the ceiling `⌊21 L / 10⌋`. From the stage number and
any rational vector `q` close to the target, three computable decoders recover
the coarse centre `P` (rounding to the grid of side `2^(-m_n)`), the marker
level `L` (the dyadic magnitude of the first coordinate of `q - P`) and the fine
centre `R` (rounding to the grid of side `2^(-h)`).
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

noncomputable section

/-- The scale `m_n = 2^(2^(n+10))` of stage `n`. -/
@[irreducible] def stageScale (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 10)

/-- The half-width `J = ⌊21 L / 40⌋` of the free block of a stage with marker level `L`. -/
def stageWidth (L : ℕ) : ℕ := 21 * L / 40

/-- The grid level `h = L + 3 + J` of the free block. -/
def stageGridLevel (L : ℕ) : ℕ := L + 3 + stageWidth L

/-- The ceiling precision `⌊21 L / 10⌋` of a stage. -/
def stageCeiling (L : ℕ) : ℕ := 21 * L / 10

/-- Half of the grid side `2^(-k)`. -/
def halfGridSide (k : ℕ) : ℚ := (2 : ℚ)⁻¹ ^ (k + 1)

/-- Rounding of a rational number to the nearest point of the grid `2^(-k) ℤ`,
with ties going up. -/
def roundDyadic (x : ℚ) (k : ℕ) : ℚ :=
  rationalDyadicFloor (x + halfGridSide k) k

/-- One step of the doubling search: stop once the value reaches one. -/
def doublingStep (s : ℚ × ℕ) : ℚ × ℕ :=
  if 1 ≤ s.1 then s else (2 * s.1, s.2 + 1)

/-- The state of the doubling search after `B` steps. -/
def doublingState (B : ℕ) (x : ℚ) : ℚ × ℕ :=
  Nat.rec (x, 0) (fun _ s => doublingStep s) B

/-- The least `e` with `1 ≤ x * 2^e`, provided it is at most `B`. -/
def doublingCount (B : ℕ) (x : ℚ) : ℕ := (doublingState B x).2

/-- The rational vector with index `q`. -/
def stageVec (q : ℕ) : Fin 2 → ℚ :=
  (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) q).getD 0

/-- The coarse centre decoded from the advice `4 n + a` and a rational vector; the stage
number is `n = ⌊α / 4⌋` and `a = α mod 4` is the correction of the marker level. -/
def decodeCoarse (α q : ℕ) : Fin 2 → ℚ :=
  fun t => roundDyadic (stageVec q t) (stageScale (α / 4))

/-- The marker level decoded from the advice and a rational vector: the doubling count of the
first coordinate of `q - P` plus the correction `a` minus two. -/
def decodeLevel (α q : ℕ) : ℕ :=
  doublingCount (2 * stageScale (α / 4)) (stageVec q 0 - decodeCoarse α q 0) + α % 4 - 2

/-- The fine centre decoded from the advice and a rational vector. -/
def decodeFine (α q : ℕ) : Fin 2 → ℚ :=
  fun t => roundDyadic (stageVec q t) (stageGridLevel (decodeLevel α q))

/-- The state of the doubling search after `j` steps, once the value `x` reaches one at step `e`. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem doublingState_eq (x : ℚ) (e : ℕ) (he : 1 ≤ x * 2 ^ e)
    (hlt : ∀ i < e, x * 2 ^ i < 1) (j : ℕ) :
    doublingState j x = (x * 2 ^ min j e, min j e) := by
  induction j with
  | zero => simp [doublingState]
  | succ j ih =>
    have hs : doublingState (j + 1) x = doublingStep (doublingState j x) := rfl
    rw [hs, ih]
    by_cases hje : j < e
    · have h1 : x * 2 ^ j < 1 := hlt j hje
      have hm : min j e = j := min_eq_left hje.le
      have hm' : min (j + 1) e = j + 1 := min_eq_left (by omega)
      simp only [doublingStep, hm, hm', not_le.mpr h1, ite_false]
      refine Prod.ext ?_ rfl
      change 2 * (x * 2 ^ j) = x * 2 ^ (j + 1)
      ring
    · have hm : min j e = e := min_eq_right (by omega)
      have hm' : min (j + 1) e = e := min_eq_right (by omega)
      simp only [doublingStep, hm, hm', he, ite_true]

/-- The doubling count is the least `e` with `1 ≤ x * 2^e`, when it is at most the bound. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem doublingCount_eq (x : ℚ) (e B : ℕ) (he : 1 ≤ x * 2 ^ e)
    (hlt : ∀ i < e, x * 2 ^ i < 1) (hB : e ≤ B) : doublingCount B x = e := by
  unfold doublingCount
  rw [doublingState_eq x e he hlt B, min_eq_right hB]

private theorem primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

/-- Division of the advice by four is primitive recursive. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem primrec_div4 : Primrec (fun α : ℕ => α / 4) :=
  Primrec.nat_div.comp Primrec.id (Primrec.const 4)

/-- The scale of a stage is primitive recursive in the stage number. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem primrec_stageScale : Primrec stageScale := by
  unfold stageScale
  exact primrec_two_pow.comp (primrec_two_pow.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 10)))

/-- The half-width of the free block is primitive recursive in the marker level. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem primrec_stageWidth : Primrec stageWidth :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp (Primrec.const 21) Primrec.id) (Primrec.const 40)

/-- The grid level of the free block is primitive recursive in the marker level. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem primrec_stageGridLevel : Primrec stageGridLevel :=
  Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 3)) primrec_stageWidth

private theorem computable_halfGridSide : Computable halfGridSide := by
  refine computable_of_num_den (N := fun _ => (1 : ℤ)) (D := fun k => 2 ^ (k + 1))
    (Computable.const 1) (primrec_two_pow.comp Primrec.succ).to_comp
    (fun k => by positivity) (fun k => ?_)
  simp [halfGridSide, inv_pow]

/-- Rounding to the nearest dyadic grid point is computable. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem computable_roundDyadic : Computable (fun z : ℚ × ℕ => roundDyadic z.1 z.2) := by
  have h1 : Computable (fun z : ℚ × ℕ => z.1 + halfGridSide z.2) :=
    Computable₂.comp computable₂_ratAdd Computable.fst
      (computable_halfGridSide.comp Computable.snd)
  have h := rationalDyadicFloor_computable.comp (h1.pair Computable.snd)
  exact h

private theorem computable_doublingStep : Computable doublingStep := by
  have hlt : Computable (fun s : ℚ × ℕ => decide (s.1 < 1)) :=
    Computable₂.comp computable₂_ratLt Computable.fst (Computable.const 1)
  have h2 : Computable (fun s : ℚ × ℕ => ((2 * s.1, s.2 + 1) : ℚ × ℕ)) :=
    (Computable₂.comp computable₂_ratMul (Computable.const 2) Computable.fst).pair
      (Computable₂.comp Primrec.nat_add.to_comp Computable.snd (Computable.const 1))
  refine (Computable.cond hlt h2 Computable.id).of_eq (fun s => ?_)
  by_cases h : 1 ≤ s.1
  · have h' : ¬ s.1 < 1 := not_lt.mpr h
    simp [doublingStep, h, h']
  · have h' : s.1 < 1 := not_le.mp h
    simp [doublingStep, h, h']

/-- The doubling count is computable in the bound and the value. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem computable_doublingCount {α : Type*} [Primcodable α] {B : α → ℕ} {x : α → ℚ}
    (hB : Computable B) (hx : Computable x) :
    Computable (fun a => doublingCount (B a) (x a)) := by
  have hstep : Computable₂ (fun (_ : α) (p : ℕ × (ℚ × ℕ)) => doublingStep p.2) :=
    (computable_doublingStep.comp (Computable.snd.comp Computable.snd)).to₂
  have h := Computable.nat_rec hB (hx.pair (Computable.const 0)) hstep
  exact Computable.snd.comp h

/-- The rational vector with a given index is computable from the index. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem computable_stageVec : Computable stageVec :=
  Computable.option_getD Computable.decode (Computable.const 0)

private theorem computable_of_coords {α : Type*} [Primcodable α] {f : α → Fin 2 → ℚ}
    (hf : ∀ j : Fin 2, Computable (fun a => f a j)) : Computable f := by
  have hv : Computable (fun a : α => List.Vector.ofFn (fun j : Fin 2 => f a j)) :=
    Computable.vector_ofFn hf
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun a => by
    funext j
    simp only [List.Vector.get_ofFn])

private theorem computable_stageVec_coord (t : Fin 2) :
    Computable (fun a : ℕ × ℕ => stageVec a.2 t) :=
  Computable.fin_app.comp (computable_stageVec.comp Computable.snd) (Computable.const t)

/-- The coarse decoder is computable in the advice and the vector index. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem computable_decodeCoarse :
    Computable (fun a : ℕ × ℕ => decodeCoarse a.1 a.2) := by
  refine computable_of_coords (fun t => ?_)
  have h := computable_roundDyadic.comp ((computable_stageVec_coord t).pair
    (primrec_stageScale.to_comp.comp (primrec_div4.to_comp.comp Computable.fst)))
  exact h

/-- The level decoder is computable in the advice and the vector index. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem computable_decodeLevel :
    Computable (fun a : ℕ × ℕ => decodeLevel a.1 a.2) := by
  have hB : Computable (fun a : ℕ × ℕ => 2 * stageScale (a.1 / 4)) :=
    (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_stageScale.comp (primrec_div4.comp Primrec.fst))).to_comp
  have hc : Computable (fun a : ℕ × ℕ => decodeCoarse a.1 a.2 0) :=
    Computable.fin_app.comp computable_decodeCoarse (Computable.const 0)
  have hx : Computable (fun a : ℕ × ℕ => stageVec a.2 0 - decodeCoarse a.1 a.2 0) :=
    Computable₂.comp computable₂_ratSub (computable_stageVec_coord 0) hc
  have h := computable_doublingCount hB hx
  have hmod : Computable (fun a : ℕ × ℕ => a.1 % 4) :=
    (Primrec.nat_mod.comp Primrec.fst (Primrec.const 4)).to_comp
  have h2 := Computable₂.comp Primrec.nat_add.to_comp h hmod
  have h3 := Computable₂.comp Primrec.nat_sub.to_comp h2 (Computable.const 2)
  exact h3

/-- The fine decoder is computable in the advice and the vector index. Fiedler–Stull (2309.11701), Lemma 28. -/
theorem computable_decodeFine :
    Computable (fun a : ℕ × ℕ => decodeFine a.1 a.2) := by
  refine computable_of_coords (fun t => ?_)
  have h := computable_roundDyadic.comp ((computable_stageVec_coord t).pair
    (primrec_stageGridLevel.to_comp.comp computable_decodeLevel))
  exact h

end

end Kolmogorov.PointToSet
