/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullGridKraftCount
import EffectiveDimension.Distance.FiedlerStullMarkerWindowCount
import EffectiveDimension.Distance.FiedlerStullStageChain

/-!
# The tree of all good marker stages: moves, states and weights

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

A stage is one move `(i₁, j₁, l, i, j)`: the coarse offsets, the marker offset and the fine
offsets. A node of the tree is the list of moves made so far, newest first. The state of a node
is the pair (fine centre, ceiling) of its newest stage, which is the parent data of the next
stage. A move is good when its coarse offsets, its marker level and its fine offsets all lie in
the sets of good choices, and the weight of a good move is the product of the reciprocals of the
sizes of the three sets. The weights of the good moves at a node add up to one.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal

noncomputable section

namespace MarkerTree

/-- One stage: coarse offsets `(i₁, j₁)`, marker offset `l`, fine offsets `(i, j)`. -/
abbrev RawStage := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The marker level of stage `n` with marker offset `l`. -/
def levelOf (n l : ℕ) : ℕ := stageScale n + 2 ^ (stageLog n - 7) + l

/-- The coarse centre of stage `n` over the parent centre `Rpar` with offsets `(a, b)`. -/
def coarseCentre (n : ℕ) (Rpar : Fin 2 → ℚ) (a b : ℕ) : Fin 2 → ℚ :=
  ![Rpar 0 + (a : ℚ) * (2 : ℚ)⁻¹ ^ stageScale n, Rpar 1 + (b : ℚ) * (2 : ℚ)⁻¹ ^ stageScale n]

/-- The parent data (centre and ceiling) after the move `t` of stage `n` from the parent data
`st`. -/
def stageStep (n : ℕ) (st : (Fin 2 → ℚ) × ℕ) (t : RawStage) : (Fin 2 → ℚ) × ℕ :=
  (fineCentre (coarseCentre n st.1 t.1 t.2.1) (levelOf n t.2.2.1) t.2.2.2.1 t.2.2.2.2,
    stageCeiling (levelOf n t.2.2.1))

/-- The parent data after a list of moves, newest first; the first stage is stage one. -/
def chainState : List RawStage → (Fin 2 → ℚ) × ℕ
  | [] => (fun _ => 0, 0)
  | t :: l => stageStep (l.length + 1) (chainState l) t

/-- The good coarse offsets of stage `n` over the parent data `st`. -/
def coarseGood (A : Set ℕ) (n : ℕ) (st : (Fin 2 → ℚ) × ℕ) : Finset (ℕ × ℕ) :=
  gridGoodSet A (stageContext A (ratVecCode st.1)) 5 (2 * 5 + 6) st.2 (stageScale n - st.2 - 5)
    (st.1 0 : ℝ) (st.1 1 : ℝ)

/-- The good marker offsets of stage `n` over the coarse centre `P`. -/
def markerGood (A : Set ℕ) (n : ℕ) (P : Fin 2 → ℚ) : Finset ℕ :=
  goodMarkerOffsets A (stageContext A (ratVecCode P)) (stageLog n)
    (stageScale n + 2 ^ (stageLog n - 7))

/-- The good fine offsets over the coarse centre `P` and the marker level `L`. -/
def fineGood (A : Set ℕ) (P : Fin 2 → ℚ) (L : ℕ) : Finset (ℕ × ℕ) :=
  gridGoodSet A (stageContext A (Nat.pair (ratVecCode P) L)) 3 (2 * 3 + 6) L (stageWidth L)
    ((P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ L : ℚ) : ℝ) (P 1 : ℝ)

/-- The good moves of stage `n` over the parent data `st`. -/
def goodMoves (A : Set ℕ) (n : ℕ) (st : (Fin 2 → ℚ) × ℕ) : Finset RawStage :=
  ((coarseGood A n st).sigma fun a =>
    (markerGood A n (coarseCentre n st.1 a.1 a.2)).sigma fun b =>
      fineGood A (coarseCentre n st.1 a.1 a.2) (levelOf n b)).image
    fun x => (x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2)

/-- The weight of the move `t` of stage `n` over `st`: one over the product of the sizes of the
three good sets it was chosen from. -/
def moveWeight (A : Set ℕ) (n : ℕ) (st : (Fin 2 → ℚ) × ℕ) (t : RawStage) : ℝ≥0∞ :=
  ((coarseGood A n st).card : ℝ≥0∞)⁻¹ *
    ((markerGood A n (coarseCentre n st.1 t.1 t.2.1)).card : ℝ≥0∞)⁻¹ *
    ((fineGood A (coarseCentre n st.1 t.1 t.2.1) (levelOf n t.2.2.1)).card : ℝ≥0∞)⁻¹

/-- The nodes of the tree at depth `d`: the lists of `d` good moves. -/
def treeNodes (A : Set ℕ) : ℕ → Finset (List RawStage)
  | 0 => {[]}
  | d + 1 => (treeNodes A d).biUnion fun l =>
      (goodMoves A (d + 1) (chainState l)).image fun t => t :: l

/-- The weight of a node: the product of the weights of its moves. -/
def listWeight (A : Set ℕ) : List RawStage → ℝ≥0∞
  | [] => 1
  | t :: l => listWeight A l * moveWeight A (l.length + 1) (chainState l) t

/-- The nodes of depth `d + 1` are the good extensions of the nodes of depth `d`. -/
theorem mem_treeNodes_succ {A : Set ℕ} {d : ℕ} {u : List RawStage} :
    u ∈ treeNodes A (d + 1) ↔
      ∃ t l, u = t :: l ∧ l ∈ treeNodes A d ∧ t ∈ goodMoves A (d + 1) (chainState l) := by
  classical
  rw [show treeNodes A (d + 1) = (treeNodes A d).biUnion fun l =>
    (goodMoves A (d + 1) (chainState l)).image fun t => t :: l from rfl]
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, t, ht, rfl⟩
    exact ⟨t, l, rfl, hl, ht⟩
  · rintro ⟨t, l, rfl, hl, ht⟩
    exact ⟨l, hl, t, ht, rfl⟩

/-- Every node of depth `d` is a list of length `d`. -/
theorem length_of_mem_treeNodes {A : Set ℕ} {d : ℕ} {l : List RawStage}
    (h : l ∈ treeNodes A d) : l.length = d := by
  induction d generalizing l with
  | zero => simpa [treeNodes] using h
  | succ d ih =>
    obtain ⟨t, l', rfl, hl', -⟩ := mem_treeNodes_succ.mp h
    simp [ih hl']

/-- The coarse good set is nonempty. -/
theorem coarseGood_card_pos (A : Set ℕ) (n : ℕ) (st : (Fin 2 → ℚ) × ℕ) :
    0 < (coarseGood A n st).card := by
  have h := card_gridGoodSet_ge A (stageContext A (ratVecCode st.1)) 5 st.2
    (stageScale n - st.2 - 5) (st.1 0 : ℝ) (st.1 1 : ℝ)
  have h4 : 0 < 4 ^ (stageScale n - st.2 - 5) := by positivity
  unfold coarseGood
  omega

/-- The marker good set is nonempty. -/
theorem markerGood_card_pos (A : Set ℕ) (n : ℕ) (P : Fin 2 → ℚ) :
    0 < (markerGood A n P).card := by
  have hM : 9 ≤ stageLog n := by
    unfold stageLog
    calc 9 ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := card_goodMarkerOffsets_ge A (stageContext A (ratVecCode P)) (stageLog n)
    (stageScale n + 2 ^ (stageLog n - 7)) hM
  have h4 : 0 < 2 ^ (stageLog n - 7) := by positivity
  unfold markerGood
  omega

/-- The fine good set is nonempty. -/
theorem fineGood_card_pos (A : Set ℕ) (P : Fin 2 → ℚ) (L : ℕ) :
    0 < (fineGood A P L).card := by
  have h := card_gridGoodSet_ge A (stageContext A (Nat.pair (ratVecCode P) L)) 3 L (stageWidth L)
    ((P 0 + 11 / 8 * (2 : ℚ)⁻¹ ^ L : ℚ) : ℝ) (P 1 : ℝ)
  have h4 : 0 < 4 ^ stageWidth L := by positivity
  unfold fineGood
  omega

private theorem card_inv_mul_card (s : ℕ) (h : 0 < s) :
    (s : ℝ≥0∞) * (s : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by exact_mod_cast h.ne') (by simp)

/-- The weights of the good moves over any parent data add up to one. -/
theorem sum_moveWeight_goodMoves (A : Set ℕ) (n : ℕ) (st : (Fin 2 → ℚ) × ℕ) :
    ∑ t ∈ goodMoves A n st, moveWeight A n st t = 1 := by
  classical
  unfold goodMoves
  rw [Finset.sum_image (by
    rintro ⟨⟨a1, a2⟩, b, c1, c2⟩ - ⟨⟨a1', a2'⟩, b', c1', c2'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    subst h1 h2 h3 h4 h5
    rfl)]
  rw [Finset.sum_sigma]
  have inner : ∀ a ∈ coarseGood A n st,
      ∑ y ∈ (markerGood A n (coarseCentre n st.1 a.1 a.2)).sigma fun b =>
          fineGood A (coarseCentre n st.1 a.1 a.2) (levelOf n b),
        moveWeight A n st (a.1, a.2, y.1, y.2.1, y.2.2) =
      ((coarseGood A n st).card : ℝ≥0∞)⁻¹ := by
    intro a _
    rw [Finset.sum_sigma]
    have hb : ∀ b ∈ markerGood A n (coarseCentre n st.1 a.1 a.2),
        ∑ c ∈ fineGood A (coarseCentre n st.1 a.1 a.2) (levelOf n b),
          moveWeight A n st (a.1, a.2, b, c.1, c.2) =
        ((coarseGood A n st).card : ℝ≥0∞)⁻¹ *
          ((markerGood A n (coarseCentre n st.1 a.1 a.2)).card : ℝ≥0∞)⁻¹ := by
      intro b _
      simp only [moveWeight, Finset.sum_const, nsmul_eq_mul]
      rw [mul_left_comm, card_inv_mul_card _ (fineGood_card_pos _ _ _), mul_one]
    rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, mul_left_comm,
      card_inv_mul_card _ (markerGood_card_pos _ _ _), mul_one]
  rw [Finset.sum_congr rfl inner, Finset.sum_const, nsmul_eq_mul,
    card_inv_mul_card _ (coarseGood_card_pos _ _ _)]

/-- The weight of a list is the weight of its tail times the weight of its first move. -/
theorem listWeight_cons (A : Set ℕ) (t : RawStage) (l : List RawStage) :
    listWeight A (t :: l) = listWeight A l * moveWeight A (l.length + 1) (chainState l) t := rfl

/-- The weights of the children of a node add up to the weight of the node. -/
theorem sum_listWeight_children (A : Set ℕ) (l : List RawStage) (n : ℕ) (hn : n = l.length + 1) :
    ∑ t ∈ goodMoves A n (chainState l), listWeight A (t :: l) = listWeight A l := by
  subst hn
  simp only [listWeight_cons]
  rw [← Finset.mul_sum, sum_moveWeight_goodMoves, mul_one]

end MarkerTree

end

end Kolmogorov.PointToSet
