/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionSigma
import EffectiveDimension.Distance.ProfilePartitionNatChain

/-!
# Floor rounding of a real profile partition

Each real piece `[a, b]` of a chain becomes the natural piece `[⌊a⌋, ⌊b⌋]`,
and pieces inside one unit cell are dropped. For the affine extension `f` of a
monotone sequence `F`, a teal or yellow real piece gives a natural piece that is
teal or yellow up to the unit step of `F` at `⌊a⌋` plus one, and the score
increment over the natural piece exceeds the real excess by at most the same
amount. Used for Fiedler–Stull (2408.00889), Theorem 11.
-/

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

/-- A natural piece `[⌊a⌋, ⌊b⌋]` coming from a real piece `[a, b]`. -/
def FloorPiece (P : ℝ → ℝ → Prop) (i j : ℕ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ P a b ∧ i = ⌊a⌋₊ ∧ j = ⌊b⌋₊

/-- Floor rounding of a chain, transporting a nonnegative weight that bounds
the weight of each rounded piece. -/
theorem Chain.roundFloor_weighted {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (p : Chain P a b n) (ha : 0 ≤ a) (u : ℝ → ℝ → ℝ) (U : ℕ → ℕ → ℝ)
    (hu : ∀ a b, 0 ≤ a → a < b → P a b → 0 ≤ u a b)
    (hU : ∀ a b, 0 ≤ a → a < b → P a b → ⌊a⌋₊ < ⌊b⌋₊ → U ⌊a⌋₊ ⌊b⌋₊ ≤ u a b) :
    ∃ m ≤ n, ∃ q : NatChain (FloorPiece P) ⌊a⌋₊ ⌊b⌋₊ m, q.sum U ≤ p.sum u := by
  induction p with
  | nil a => exact ⟨0, le_rfl, .nil _, by simp [NatChain.sum, Chain.sum]⟩
  | @cons a b c n hab hP tail ih =>
    obtain ⟨m, hm, q, hq⟩ := ih (ha.trans hab.le)
    have hf : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab.le
    by_cases hEq : ⌊a⌋₊ = ⌊b⌋₊
    · let q' : NatChain (FloorPiece P) ⌊a⌋₊ ⌊c⌋₊ m := hEq ▸ q
      have hs : q'.sum U = q.sum U := by
        dsimp only [q']
        generalize ⌊a⌋₊ = i at hEq
        subst i
        rfl
      refine ⟨m, by omega, q', ?_⟩
      rw [hs]
      simp only [Chain.sum]
      linarith [hu a b ha hab hP]
    · have hLt : ⌊a⌋₊ < ⌊b⌋₊ := lt_of_le_of_ne hf hEq
      refine ⟨m + 1, by omega, .cons hLt ⟨a, b, ha, hab, hP, rfl, rfl⟩ q, ?_⟩
      simp only [NatChain.sum, Chain.sum]
      linarith [hU a b ha hab hP hLt]

namespace NatChain

/-- The endpoints of a natural chain as a function on `ℕ`, constant after the
last endpoint. -/
def toFun {P : ℕ → ℕ → Prop} {a b n : ℕ} (p : NatChain P a b n) : ℕ → ℕ :=
  match p with
  | .nil a => fun _ => a
  | .cons (a := a) _ _ tail => fun i => if i = 0 then a else tail.toFun (i - 1)

theorem toFun_zero {P : ℕ → ℕ → Prop} {a b n : ℕ} (p : NatChain P a b n) :
    p.toFun 0 = a := by
  cases p <;> simp [toFun]

theorem toFun_of_le {P : ℕ → ℕ → Prop} {a b n : ℕ} (p : NatChain P a b n) :
    ∀ i, n ≤ i → p.toFun i = b := by
  induction p with
  | nil => intro i _; rfl
  | @cons a b c n hab hp tail ih =>
    intro i hi
    have hi0 : i ≠ 0 := by omega
    simp only [toFun, hi0, ↓reduceIte]
    exact ih (i - 1) (by omega)

theorem toFun_pair {P : ℕ → ℕ → Prop} {a b n : ℕ} (p : NatChain P a b n) :
    ∀ i, i < n → p.toFun i < p.toFun (i + 1) ∧ P (p.toFun i) (p.toFun (i + 1)) := by
  induction p with
  | nil => intro i hi; omega
  | @cons a b c n hab hp tail ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [toFun, ↓reduceIte, Nat.add_one_ne_zero, zero_add, Nat.sub_self, toFun_zero]
      exact ⟨hab, hp⟩
    · have hi0 : i ≠ 0 := by omega
      have h := ih (i - 1) (by omega)
      have e : i - 1 + 1 = i + 1 - 1 := by omega
      rw [e] at h
      simpa only [toFun, hi0, Nat.add_one_ne_zero, ↓reduceIte] using h

theorem le_toFun {P : ℕ → ℕ → Prop} {a b n : ℕ} (p : NatChain P a b n) :
    ∀ i, a ≤ p.toFun i ∧ p.toFun i ≤ b := by
  induction p with
  | nil => intro i; exact ⟨le_rfl, le_rfl⟩
  | @cons a b c n hab hp tail ih =>
    intro i
    have hbc := (ih 0).2
    rw [toFun_zero] at hbc
    by_cases hi : i = 0
    · simp only [toFun, hi, ↓reduceIte]; omega
    · simp only [toFun, hi, ↓reduceIte]
      have := ih (i - 1)
      omega

theorem sum_toFun {P : ℕ → ℕ → Prop} {a b n : ℕ} (p : NatChain P a b n)
    (W : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range n, W (p.toFun i) (p.toFun (i + 1)) = p.sum W := by
  induction p with
  | nil => simp [NatChain.sum]
  | @cons a b c n hab hp tail ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ i ∈ Finset.range n,
        W ((NatChain.cons hab hp tail).toFun (i + 1))
          ((NatChain.cons hab hp tail).toFun (i + 1 + 1)) =
        W (tail.toFun i) (tail.toFun (i + 1)) := by
      intro i _
      simp only [toFun, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hshift, ih]
    simp only [toFun, ↓reduceIte, Nat.add_one_ne_zero, zero_add, Nat.sub_self, toFun_zero,
      NatChain.sum]
    ring

end NatChain

/-! ### Colours and excess under floor rounding -/

section Floor

variable {F : ℕ → ℝ} (hF : Monotone F) {a b κ : ℝ}
include hF

private theorem floor_facts (ha : 0 ≤ a) (hab : a < b) :
    rinterpolate F (⌊b⌋₊ : ℝ) ≤ rinterpolate F b ∧
      rinterpolate F (⌊a⌋₊ : ℝ) ≤ rinterpolate F a ∧
      rinterpolate F a ≤ rinterpolate F ((⌊a⌋₊ + 1 : ℕ) : ℝ) := by
  have hm := rinterpolate_monotoneOn hF
  have hb : 0 ≤ b := ha.trans hab.le
  have h0b : (⌊b⌋₊ : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg _)
  have h0a : (⌊a⌋₊ : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg _)
  have h0a1 : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg _)
  have hbI : b ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr hb
  have haI : a ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr ha
  have ha1 : a ≤ ((⌊a⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one a).le
  exact ⟨hm h0b hbI (Nat.floor_le hb), hm h0a haI (Nat.floor_le ha), hm haI h0a1 ha1⟩

/-- Floor rounding of a teal piece: teal up to `κ + 1`. -/
theorem floor_teal (ha : 0 ≤ a) (hab : a < b) (hT : Teal (rinterpolate F) a b)
    (hstep : F (⌊a⌋₊ + 1) - F ⌊a⌋₊ ≤ κ) :
    ∀ k : ℕ, ⌊a⌋₊ ≤ k → k ≤ ⌊b⌋₊ →
      F ⌊b⌋₊ - (⌊b⌋₊ : ℝ) ≤ F k - (k : ℝ) + κ + 1 := by
  intro k hik hkj
  obtain ⟨h1, -, h3⟩ := floor_facts hF ha hab
  rw [rinterpolate_natCast] at h1 h3
  have hb : 0 ≤ b := ha.trans hab.le
  have hbj : b < (⌊b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one b
  have hkb : (k : ℝ) ≤ b := (Nat.cast_le.mpr hkj).trans (Nat.floor_le hb)
  by_cases hak : a ≤ (k : ℝ)
  · have h := hT ⟨hak, hkb⟩
    rw [rinterpolate_natCast] at h
    have hκ : 0 ≤ κ + 1 ∨ True := Or.inr trivial
    have hstep0 : F ⌊a⌋₊ ≤ F (⌊a⌋₊ + 1) := hF (Nat.le_succ _)
    linarith
  · push Not at hak
    have hk : k = ⌊a⌋₊ := le_antisymm (Nat.le_floor hak.le) hik
    subst hk
    have h := hT ⟨le_rfl, hab.le⟩
    have hai : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
    linarith

/-- Floor rounding of a yellow piece: yellow up to `1`. -/
theorem floor_yellow (ha : 0 ≤ a) (hab : a < b) (hY : Yellow (rinterpolate F) a b) :
    ∀ k : ℕ, ⌊a⌋₊ ≤ k → k ≤ ⌊b⌋₊ →
      F ⌊a⌋₊ - (⌊a⌋₊ : ℝ) ≤ F k - (k : ℝ) + 1 := by
  intro k hik hkj
  obtain ⟨-, h2, -⟩ := floor_facts hF ha hab
  rw [rinterpolate_natCast] at h2
  have hb : 0 ≤ b := ha.trans hab.le
  have hai : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  have hkb : (k : ℝ) ≤ b := (Nat.cast_le.mpr hkj).trans (Nat.floor_le hb)
  by_cases hak : a ≤ (k : ℝ)
  · have h := hY ⟨hak, hkb⟩
    rw [rinterpolate_natCast] at h
    linarith
  · push Not at hak
    have hk : k = ⌊a⌋₊ := le_antisymm (Nat.le_floor hak.le) hik
    subst hk
    linarith

/-- The score increment over the rounded piece is at most the real excess
plus `κ + 1`. -/
theorem floor_excess (ha : 0 ≤ a) (hab : a < b)
    (hstep : F (⌊a⌋₊ + 1) - F ⌊a⌋₊ ≤ κ) :
    (F ⌊b⌋₊ - (⌊b⌋₊ : ℝ)) - (F ⌊a⌋₊ - (⌊a⌋₊ : ℝ)) ≤
      excess (rinterpolate F) a b + κ + 1 := by
  obtain ⟨h1, -, h3⟩ := floor_facts hF ha hab
  rw [rinterpolate_natCast] at h1 h3
  have hb : 0 ≤ b := ha.trans hab.le
  have hbj : b < (⌊b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one b
  have hai : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
  have hex : (rinterpolate F b - b) - (rinterpolate F a - a) ≤ excess (rinterpolate F) a b :=
    le_max_left _ _
  linarith

end Floor

/-- A rounded piece of a piece of length at most `t` has length at most `t`. -/
theorem floor_width {a b : ℝ} {t : ℕ} (ha : 0 ≤ a) (hlen : b - a ≤ (t : ℝ)) :
    ⌊b⌋₊ ≤ ⌊a⌋₊ + t := by
  have hb : b ≤ a + (t : ℝ) := by linarith
  have hf := Nat.floor_mono hb
  rwa [Nat.floor_add_natCast ha] at hf

theorem sigmaCost_nonneg {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} {t a b : ℝ} (hab : a < b) : 0 ≤ sigmaCost σ f t a b := by
  classical
  unfold sigmaCost
  apply le_min (mul_nonneg hσ (le_max_right _ _))
  unfold nonYellow greenLength
  by_cases hy : Yellow f a b
  · simp only [hy, ↓reduceIte]
    split <;> linarith
  · have hg : ¬ Green f t a b := fun h => hy h.1
    simp only [hy, hg, ↓reduceIte]
    linarith

/-- On a yellow piece that is not teal the cost is `min(σ · excess, b - a)`. -/
theorem sigmaCost_of_not_teal {σ : ℝ} {f : ℝ → ℝ} {t a b : ℝ}
    (hP : Admissible f t a b) (hT : ¬ Teal f a b) :
    sigmaCost σ f t a b = min (σ * excess f a b) (b - a) := by
  classical
  have hy : Yellow f a b := hP.2.resolve_right hT
  have hg : ¬ Green f t a b := fun h => hT (green_teal h)
  unfold sigmaCost nonYellow greenLength
  simp only [hy, hg, ↓reduceIte, sub_zero]

/-- A chain whose pieces also record that they end before the chain's end. -/
def Chain.bounded {P : ℝ → ℝ → Prop} {a c : ℝ} {n : ℕ} :
    Chain P a c n → Chain (fun x y => P x y ∧ y ≤ c) a c n
  | .nil a => .nil a
  | .cons h hp tail => .cons h ⟨hp, tail.le_of⟩ tail.bounded

theorem Chain.sum_bounded {P : ℝ → ℝ → Prop} {a c : ℝ} {n : ℕ}
    (p : Chain P a c n) (w : ℝ → ℝ → ℝ) : p.bounded.sum w = p.sum w := by
  induction p with
  | nil => rfl
  | cons h hp tail ih => simp only [Chain.bounded, Chain.sum, ih]

theorem Chain.sum_add_const {P : ℝ → ℝ → Prop} {a c : ℝ} {n : ℕ}
    (p : Chain P a c n) (w : ℝ → ℝ → ℝ) (E : ℝ) :
    p.sum (fun x y => w x y + E) = p.sum w + n * E := by
  induction p with
  | nil => simp [Chain.sum]
  | cons h hp tail ih => simp only [Chain.sum, ih]; push_cast; ring

/-- An affine lower bound at the naturals passes to the affine extension. -/
theorem rinterpolate_affine_le {F : ℕ → ℝ} {m c : ℝ} (h : ∀ n : ℕ, m * n + c ≤ F n)
    {x : ℝ} (hx : 0 ≤ x) : m * x + c ≤ rinterpolate F x := by
  set n := ⌊x⌋₊
  have h1 : (n : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < n + 1 := Nat.lt_floor_add_one x
  rw [rinterpolate_cell_nat F n ⟨h1, h2.le⟩]
  have ha := h n
  have hb := h (n + 1)
  push_cast at hb
  have e1 : 0 ≤ (1 - (x - n)) * (F n - (m * n + c)) := mul_nonneg (by linarith) (by linarith)
  have e2 : 0 ≤ (x - n) * (F (n + 1) - (m * (n + 1) + c)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- An affine upper bound at the naturals passes to the affine extension. -/
theorem rinterpolate_le_affine {F : ℕ → ℝ} {m c : ℝ} (h : ∀ n : ℕ, F n ≤ m * n + c)
    {x : ℝ} (hx : 0 ≤ x) : rinterpolate F x ≤ m * x + c := by
  set n := ⌊x⌋₊
  have h1 : (n : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < n + 1 := Nat.lt_floor_add_one x
  rw [rinterpolate_cell_nat F n ⟨h1, h2.le⟩]
  have ha := h n
  have hb := h (n + 1)
  push_cast at hb
  have e1 : 0 ≤ (1 - (x - n)) * ((m * n + c) - F n) := mul_nonneg (by linarith) (by linarith)
  have e2 : 0 ≤ (x - n) * ((m * (n + 1) + c) - F (n + 1)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

end EffectiveDimension.Distance.ProfilePartitionInteger
