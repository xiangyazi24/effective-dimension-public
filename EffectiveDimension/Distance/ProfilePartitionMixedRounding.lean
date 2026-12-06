/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionNatChain

/-!
# Mixed rounding of a real profile partition

Integer pieces obtained from a real partition piece: a unit step, the
ceiling/floor core of a piece of the first kind, or the floor/floor
rounding of a piece of the second kind. Used to round the Lemma 21 chain
of Stull's Theorem 13 to natural endpoints.
-/

namespace EffectiveDimension.Distance.ProfilePartitionInteger

/-- An integer piece `[i, j]` coming from a real piece `[a, b]`: a unit step,
the core `[⌈a⌉, ⌊b⌋]` of a `P`-piece that is not an `S`-piece, or the
floor rounding `[⌊a⌋, ⌊b⌋]` of a piece satisfying both. -/
def MixedRoundedPiece (P S : ℝ → ℝ → Prop) (i j : ℕ) : Prop :=
  j = i + 1 ∨ (∃ a b : ℝ, P a b ∧ ¬ S a b ∧ i = ⌈a⌉₊ ∧ j = ⌊b⌋₊ ∧
    a ≤ (i : ℝ) ∧ (j : ℝ) ≤ b) ∨ (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      P a b ∧ S a b ∧ i = ⌊a⌋₊ ∧ j = ⌊b⌋₊)

/-- A mixed rounded piece has width at most `t` when every real piece does. -/
theorem MixedRoundedPiece.width_le {P S : ℝ → ℝ → Prop} {i j t : ℕ}
    (h : MixedRoundedPiece P S i j) (ht : 1 ≤ t)
    (hP : ∀ a b, P a b → b - a ≤ (t : ℝ)) : j - i ≤ t := by
  rcases h with hu | hin | ⟨a,b,ha,hab,hreal,_,rfl,rfl⟩
  · omega
  · have hwidth := RoundedPiece.width_le (Or.inr (by obtain ⟨a,b,hp,_,hi,hj,ha,hb⟩ := hin; exact ⟨a,b,hp,hi,hj,ha,hb⟩) : RoundedPiece P i j)
        (by exact_mod_cast ht : (1 : ℝ) ≤ t) hP
    by_cases hle : i ≤ j
    · rw [← Nat.cast_sub hle] at hwidth
      exact_mod_cast hwidth
    · omega
  · have hb : b ≤ a + (t : ℝ) := by linarith only [hP a b hreal]
    have hf := Nat.floor_mono hb
    rw [Nat.floor_add_natCast ha] at hf
    omega

private theorem chain_le {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ} (p : Chain P a b n) :
    a ≤ b := by
  induction p with
  | nil => exact le_rfl
  | cons h _ _ ih => exact h.le.trans ih

/-- Conditional transport of two cost sums. Each positive floor/floor mode edge pays for its single rounded
piece. In the other mode a real edge with nonempty inward core pays
for that core; the optional unit fringe can add at most one. A
discarded core has real width less than two. -/
theorem Chain.roundMixed_weighted {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (p : Chain P a b n) (ha : 0 ≤ a) {R : ℝ} (hR : b ≤ R)
    (S : ℝ → ℝ → Prop) (u v : ℝ → ℝ → ℝ) (U V : ℕ → ℕ → ℝ)
    (hu : ∀ a b, a < b → P a b → 0 ≤ u a b)
    (hv : ∀ a b, a < b → P a b → v a b ≤ b-a)
    (hUnit : ∀ i : ℕ, U i (i+1) ≤ 1 ∧ 0 ≤ V i (i+1))
    (hFloor : ∀ a b, 0 ≤ a → a < b → b ≤ R → P a b → S a b → ⌊a⌋₊ < ⌊b⌋₊ →
      U ⌊a⌋₊ ⌊b⌋₊ ≤ u a b ∧ v a b ≤ V ⌊a⌋₊ ⌊b⌋₊ + 2)
    (hCore : ∀ a b, 0 ≤ a → a < b → P a b → ¬ S a b → ⌈a⌉₊ < ⌊b⌋₊ →
      U ⌈a⌉₊ ⌊b⌋₊ ≤ u a b ∧ v a b ≤ V ⌈a⌉₊ ⌊b⌋₊ + 2) :
    ∃ m ≤ 2 * n, ∃ q : NatChain (MixedRoundedPiece P S) ⌊a⌋₊ ⌊b⌋₊ m,
      q.sum U ≤ p.sum u + (n : ℝ) ∧ p.sum v - 2 * (n : ℝ) ≤ q.sum V := by
  classical
  induction p with
  | nil a =>
    refine ⟨0, by omega, .nil _, ?_⟩
    simp [Chain.sum, NatChain.sum]
  | @cons a b c n hab hP tail ih =>
    obtain ⟨m, hm, q, hqu, hqv⟩ := ih (ha.trans hab.le) hR
    have hb : 0 ≤ b := ha.trans hab.le
    have hf : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab.le
    have hac : ⌊a⌋₊ ≤ ⌈a⌉₊ := Nat.floor_le_of_le (Nat.le_ceil a)
    have hacc : ⌈a⌉₊ ≤ ⌊a⌋₊ + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      exact (Nat.lt_floor_add_one a).le
    have hvsmall (hx : ⌊b⌋₊ ≤ ⌈a⌉₊) : v a b ≤ 2 := by
      have hba := Nat.lt_floor_add_one b
      have haa := Nat.floor_le ha
      have hcast : (⌊b⌋₊ : ℝ) ≤ (⌊a⌋₊ : ℝ) + 1 := by
        exact_mod_cast hx.trans hacc
      linarith only [hba, haa, hcast, hv a b hab hP]
    by_cases hEq : ⌊a⌋₊ = ⌊b⌋₊
    · let q' : NatChain (MixedRoundedPiece P S) ⌊a⌋₊ ⌊c⌋₊ m := hEq ▸ q
      have hs (w : ℕ → ℕ → ℝ) : q'.sum w = q.sum w := by
        dsimp only [q']
        generalize ⌊a⌋₊ = i at hEq
        subst i
        rfl
      refine ⟨m, by omega, q', ?_⟩
      rw [hs U, hs V]
      simp only [Chain.sum, Nat.cast_add, Nat.cast_one]
      have hp := hvsmall (by omega)
      constructor <;> linarith only [hqu, hqv, hu a b hab hP, hp]
    have hLt : ⌊a⌋₊ < ⌊b⌋₊ := lt_of_le_of_ne hf hEq
    by_cases hS : S a b
    · have hc' : MixedRoundedPiece P S ⌊a⌋₊ ⌊b⌋₊ :=
        Or.inr (Or.inr ⟨a, b, ha, hab, hP, hS, rfl, rfl⟩)
      have hcharge := hFloor a b ha hab ((chain_le tail).trans hR) hP hS hLt
      refine ⟨m+1, by omega, .cons hLt hc' q, ?_⟩
      simp only [Chain.sum, NatChain.sum, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hqu, hqv, hcharge.1, hcharge.2]
    have hcb : ⌈a⌉₊ ≤ ⌊b⌋₊ := by omega
    have hlong : MixedRoundedPiece P S ⌈a⌉₊ ⌊b⌋₊ :=
      Or.inr (Or.inl ⟨a, b, hP, hS, rfl, rfl, Nat.le_ceil a, Nat.floor_le hb⟩)
    by_cases hInt : ⌊a⌋₊ = ⌈a⌉₊
    · have hc' : MixedRoundedPiece P S ⌊a⌋₊ ⌊b⌋₊ := by rw [hInt]; exact hlong
      have hcharge := hCore a b ha hab hP hS (by omega)
      rw [← hInt] at hcharge
      refine ⟨m+1, by omega, .cons hLt hc' q, ?_⟩
      simp only [Chain.sum, NatChain.sum, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hqu, hqv, hcharge.1, hcharge.2]
    have hFringeEq : ⌈a⌉₊ = ⌊a⌋₊ + 1 := by omega
    have hFringe : MixedRoundedPiece P S ⌊a⌋₊ ⌈a⌉₊ := Or.inl hFringeEq
    have hFringeLt : ⌊a⌋₊ < ⌈a⌉₊ := by omega
    have hunit := hUnit ⌊a⌋₊
    rw [← hFringeEq] at hunit
    by_cases hCoreEq : ⌈a⌉₊ = ⌊b⌋₊
    · have hF : MixedRoundedPiece P S ⌊a⌋₊ ⌊b⌋₊ := by rw [← hCoreEq]; exact hFringe
      have hsmall := hvsmall (by omega)
      rw [hCoreEq] at hunit
      refine ⟨m+1, by omega, .cons hLt hF q, ?_⟩
      simp only [Chain.sum, NatChain.sum, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hqu, hqv, hunit.1, hunit.2, hu a b hab hP, hsmall]
    · have hCoreLt : ⌈a⌉₊ < ⌊b⌋₊ := by omega
      have hcharge := hCore a b ha hab hP hS hCoreLt
      refine ⟨m+2, by omega, .cons hFringeLt hFringe (.cons hCoreLt hlong q), ?_⟩
      simp only [Chain.sum, NatChain.sum, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hqu, hqv, hcharge.1, hcharge.2, hunit.1, hunit.2]

end EffectiveDimension.Distance.ProfilePartitionInteger
