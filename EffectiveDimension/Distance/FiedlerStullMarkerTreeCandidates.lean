/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullMarkerTreeValid

/-!
# The candidate tree dominating the marker tree

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

Every move whose offsets lie in the ranges of the grids is a candidate. The candidate nodes carry
integer data: the numerators of the fine centre over `2^H`, the ceiling, the number of bits spent,
and a flag recording that every move so far was in range. The candidate weight of a node is
`(1/2)^(bits)`; the weights of the candidate nodes of a fixed depth add up to one. The weight of a
good node is at most `8^d` times its candidate weight, because the good sets of the three levels
of a stage have at least `46/64`, `3/4` and `46/64` of the size of the candidate sets.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal

noncomputable section

namespace MarkerTree

/-- The integer data of a candidate node: the numerators `A₀, A₁` of the fine centre over `2^H`,
the grid level `H`, the ceiling `p`, the number of bits spent, and the in-range flag. -/
abbrev CandState := ℕ × ℕ × ℕ × ℕ × ℕ × Bool

/-- The offsets of a move of stage `n` over a parent of ceiling `p` lie in the grid ranges. -/
def RangeCond (n p : ℕ) (t : RawStage) : Prop :=
  t.1 < 2 ^ (stageScale n - p - 5) ∧ t.2.1 < 2 ^ (stageScale n - p - 5) ∧
    t.2.2.1 < 2 ^ (stageLog n - 7) ∧ t.2.2.2.1 < 2 ^ stageWidth (levelOf n t.2.2.1) ∧
    t.2.2.2.2 < 2 ^ stageWidth (levelOf n t.2.2.1)

instance (n p : ℕ) (t : RawStage) : Decidable (RangeCond n p t) := by
  unfold RangeCond; infer_instance

/-- The number of bits a move of stage `n` over a parent of ceiling `p` spends. -/
def moveBits (n p : ℕ) (t : RawStage) : ℕ :=
  2 * (stageScale n - p - 5) + (stageLog n - 7) + 2 * stageWidth (levelOf n t.2.2.1)

/-- One stage on the integer data of a candidate node. -/
def candStep (n : ℕ) (s : CandState) (t : RawStage) : CandState :=
  ((s.1 * 2 ^ (stageScale n - s.2.2.1) + t.1) *
      2 ^ (stageGridLevel (levelOf n t.2.2.1) - stageScale n) +
      11 * 2 ^ stageWidth (levelOf n t.2.2.1) + t.2.2.2.1,
    (s.2.1 * 2 ^ (stageScale n - s.2.2.1) + t.2.1) *
      2 ^ (stageGridLevel (levelOf n t.2.2.1) - stageScale n) + t.2.2.2.2,
    stageGridLevel (levelOf n t.2.2.1), stageCeiling (levelOf n t.2.2.1),
    s.2.2.2.2.1 + moveBits n s.2.2.2.1 t,
    s.2.2.2.2.2 && decide (RangeCond n s.2.2.2.1 t))

/-- The integer data of a node, newest move first. -/
def candState : List RawStage → CandState
  | [] => (0, 0, 0, 0, 0, true)
  | t :: l => candStep (l.length + 1) (candState l) t

/-- The in-range flag of a node. -/
abbrev candOk (l : List RawStage) : Bool := (candState l).2.2.2.2.2

/-- The bits spent by a node. -/
abbrev candBits (l : List RawStage) : ℕ := (candState l).2.2.2.2.1

/-- The ceiling of a node. -/
abbrev candCeil (l : List RawStage) : ℕ := (candState l).2.2.2.1

/-- All moves of stage `n` in range over a parent of ceiling `p`. -/
def rangeMoves (n p : ℕ) : Finset RawStage :=
  ((Finset.range (2 ^ (stageScale n - p - 5)) ×ˢ Finset.range (2 ^ (stageScale n - p - 5))).sigma
    fun _ => (Finset.range (2 ^ (stageLog n - 7))).sigma fun b =>
      Finset.range (2 ^ stageWidth (levelOf n b)) ×ˢ Finset.range (2 ^ stageWidth (levelOf n b))).image
    fun x => (x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2)

/-- A move is in `rangeMoves` exactly when its offsets are in range. -/
theorem mem_rangeMoves {n p : ℕ} {t : RawStage} : t ∈ rangeMoves n p ↔ RangeCond n p t := by
  classical
  unfold rangeMoves RangeCond
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, b, c1, c2⟩, ⟨⟨h1, h2⟩, hb, hc1, hc2⟩, rfl⟩
    exact ⟨h1, h2, hb, hc1, hc2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨(t.1, t.2.1), t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩, ⟨⟨h1, h2⟩, h3, h4, h5⟩, rfl⟩

/-- The candidate nodes of depth `d`. -/
def candNodes : ℕ → Finset (List RawStage)
  | 0 => {[]}
  | d + 1 => (candNodes d).biUnion fun l => (rangeMoves (d + 1) (candCeil l)).image fun t => t :: l

theorem mem_candNodes_succ {d : ℕ} {u : List RawStage} :
    u ∈ candNodes (d + 1) ↔
      ∃ t l, u = t :: l ∧ l ∈ candNodes d ∧ t ∈ rangeMoves (d + 1) (candCeil l) := by
  classical
  rw [show candNodes (d + 1) = (candNodes d).biUnion fun l =>
    (rangeMoves (d + 1) (candCeil l)).image fun t => t :: l from rfl]
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, t, ht, rfl⟩
    exact ⟨t, l, rfl, hl, ht⟩
  · rintro ⟨t, l, rfl, hl, ht⟩
    exact ⟨l, hl, t, ht, rfl⟩

/-- The nodes of depth `d` are the lists of length `d` all of whose moves are in range. -/
theorem mem_candNodes {d : ℕ} {l : List RawStage} :
    l ∈ candNodes d ↔ l.length = d ∧ candOk l = true := by
  induction d generalizing l with
  | zero =>
    cases l with
    | nil => simp [candNodes, candOk, candState]
    | cons t l => simp [candNodes]
  | succ d ih =>
    cases l with
    | nil => simp [mem_candNodes_succ]
    | cons t l =>
      rw [mem_candNodes_succ]
      constructor
      · rintro ⟨t', l', h, hl', ht'⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        obtain ⟨hlen, hok⟩ := ih.mp hl'
        refine ⟨by simp [hlen], ?_⟩
        have hr := mem_rangeMoves.mp ht'
        simp only [candOk, candState, candStep, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
        rw [hlen]
        exact ⟨hok, hr⟩
      · rintro ⟨hlen, hok⟩
        have hlen' : l.length = d := by simpa using hlen
        simp only [candOk, candState, candStep, Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [hlen'] at hok
        exact ⟨t, l, rfl, ih.mpr ⟨hlen', hok.1⟩, mem_rangeMoves.mpr hok.2⟩

/-- The candidate weight of a node. -/
def candWeight (l : List RawStage) : ℝ := (1 / 2 : ℝ) ^ candBits l

theorem candWeight_cons (t : RawStage) (l : List RawStage) :
    candWeight (t :: l) = candWeight l * (1 / 2 : ℝ) ^ moveBits (l.length + 1) (candCeil l) t := by
  unfold candWeight
  rw [← pow_add]
  rfl

/-- Finite-sum identity behind `sum_rangeMoves`. -/
theorem sum_sigma_dyadic (Jc a : ℕ) (J : ℕ → ℕ) :
    ∑ x ∈ (Finset.range (2 ^ Jc) ×ˢ Finset.range (2 ^ Jc)).sigma
      (fun _ => (Finset.range (2 ^ a)).sigma fun b =>
        Finset.range (2 ^ J b) ×ˢ Finset.range (2 ^ J b)),
      (1 / 2 : ℝ) ^ (2 * Jc + a + 2 * J x.2.1) = 1 := by
  rw [Finset.sum_sigma]
  have hinner : ∀ b ∈ Finset.range (2 ^ a),
      ∑ _c ∈ Finset.range (2 ^ J b) ×ˢ Finset.range (2 ^ J b),
        (1 / 2 : ℝ) ^ (2 * Jc + a + 2 * J b) = (1 / 2 : ℝ) ^ (2 * Jc + a) := by
    intro b _
    rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [show 2 * Jc + a + 2 * J b = (2 * Jc + a) + J b + J b by ring, pow_add, pow_add]
    have h2 : (2 : ℝ) ^ J b * (1 / 2) ^ J b = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ J b * 2 ^ J b * ((1 / 2) ^ (2 * Jc + a) * (1 / 2) ^ J b * (1 / 2) ^ J b)
        = (1 / 2) ^ (2 * Jc + a) * ((2 : ℝ) ^ J b * (1 / 2) ^ J b) *
            ((2 : ℝ) ^ J b * (1 / 2) ^ J b) := by ring
      _ = _ := by rw [h2]; ring
  have hmid : ∀ _x ∈ Finset.range (2 ^ Jc) ×ˢ Finset.range (2 ^ Jc),
      ∑ y ∈ (Finset.range (2 ^ a)).sigma fun b => Finset.range (2 ^ J b) ×ˢ Finset.range (2 ^ J b),
        (1 / 2 : ℝ) ^ (2 * Jc + a + 2 * J y.1) = (1 / 2 : ℝ) ^ (2 * Jc) := by
    intro _ _
    rw [Finset.sum_sigma, Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    rw [pow_add]
    have h2 : (2 : ℝ) ^ a * (1 / 2) ^ a = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ a * ((1 / 2) ^ (2 * Jc) * (1 / 2) ^ a)
        = (1 / 2) ^ (2 * Jc) * ((2 : ℝ) ^ a * (1 / 2) ^ a) := by ring
      _ = _ := by rw [h2]; ring
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_product, Finset.card_range,
    nsmul_eq_mul]
  push_cast
  rw [pow_mul]
  have h2 : (2 : ℝ) ^ Jc * (1 / 2) ^ Jc = 1 := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ Jc * 2 ^ Jc * (((1 / 2) ^ 2) ^ Jc)
      = ((2 : ℝ) ^ Jc * (1 / 2) ^ Jc) * ((2 : ℝ) ^ Jc * (1 / 2) ^ Jc) := by
        rw [← pow_mul, mul_comm 2 Jc, pow_mul]; ring
    _ = 1 := by rw [h2]; ring

/-- The weights of the moves in range add up to one. -/
theorem sum_rangeMoves (n p : ℕ) :
    ∑ t ∈ rangeMoves n p, (1 / 2 : ℝ) ^ moveBits n p t = 1 := by
  classical
  unfold rangeMoves
  rw [Finset.sum_image (by
    rintro ⟨⟨a1, a2⟩, b, c1, c2⟩ - ⟨⟨a1', a2'⟩, b', c1', c2'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    subst h1 h2 h3 h4 h5
    rfl)]
  exact sum_sigma_dyadic (stageScale n - p - 5) (stageLog n - 7)
    (fun b => stageWidth (levelOf n b))

/-- The weights of the candidate nodes of depth `d` add up to one. -/
theorem sum_candNodes (d : ℕ) : ∑ l ∈ candNodes d, candWeight l = 1 := by
  classical
  induction d with
  | zero => simp [candNodes, candWeight, candState, candBits]
  | succ d ih =>
    have hdisj : ((candNodes d : Finset (List RawStage)) : Set (List RawStage)).PairwiseDisjoint
        (fun l => (rangeMoves (d + 1) (candCeil l)).image fun t => t :: l) := by
      intro l _ l' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨t', _, h⟩ := Finset.mem_image.mp hu'
      exact hne (List.cons.inj h).2.symm
    rw [show candNodes (d + 1) = (candNodes d).biUnion fun l =>
      (rangeMoves (d + 1) (candCeil l)).image fun t => t :: l from rfl,
      Finset.sum_biUnion hdisj]
    have : ∀ l ∈ candNodes d,
        ∑ u ∈ (rangeMoves (d + 1) (candCeil l)).image (fun t => t :: l), candWeight u =
          candWeight l := by
      intro l hl
      rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).1)]
      have hlen := (mem_candNodes.mp hl).1
      simp only [candWeight_cons, hlen]
      rw [← Finset.mul_sum, sum_rangeMoves, mul_one]
    rw [Finset.sum_congr rfl this, ih]

end MarkerTree

end

end Kolmogorov.PointToSet
