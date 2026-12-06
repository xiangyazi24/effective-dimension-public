/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionInteger

namespace EffectiveDimension.Distance.ProfilePartitionInteger

open Set

/-- A finite ordered chain on natural scales; each positive piece has
a local certificate. -/
inductive NatChain (P : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Type where
  | nil (a : ℕ) : NatChain P a a 0
  | cons {a b c n : ℕ} (h : a < b) (p : P a b) (tail : NatChain P b c n) :
      NatChain P a c (n + 1)

namespace NatChain

/-- Fold the weights of the consecutive pieces of a natural chain. -/
def sum {P : ℕ → ℕ → Prop} {a b n : ℕ}
    (w : ℕ → ℕ → ℝ) (p : NatChain P a b n) : ℝ :=
  match p with
  | .nil _ => 0
  | .cons (a := a) (b := b) _ _ tail => w a b + tail.sum w

/-- Each piece may be relabelled with a consequence of its certificate. -/
def mapPred {P Q : ℕ → ℕ → Prop} {a b n : ℕ}
    (h : ∀ ⦃i j⦄, i < j → P i j → Q i j) (p : NatChain P a b n) :
    NatChain Q a b n :=
  match p with
  | .nil a => .nil a
  | .cons hij hp tail => .cons hij (h hij hp) (tail.mapPred h)

/-- Endpoint indexed by its position in a natural chain. -/
def endpoint {P : ℕ → ℕ → Prop} {a b n : ℕ}
    (p : NatChain P a b n) : Fin (n + 1) → ℕ :=
  match p with
  | .nil a => fun _ => a
  | .cons (a := a) _ _ tail => Fin.cases a tail.endpoint

/-- The zero endpoint is the chain's left boundary. -/
@[simp] theorem endpoint_zero {P : ℕ → ℕ → Prop} {a b n : ℕ}
    (p : NatChain P a b n) : p.endpoint 0 = a := by
  cases p <;> simp [endpoint]

/-- The last endpoint is the chain's right boundary. -/
@[simp] theorem endpoint_last {P : ℕ → ℕ → Prop} {a b n : ℕ}
    (p : NatChain P a b n) : p.endpoint (Fin.last n) = b := by
  induction p with
  | nil => rfl
  | @cons a b c n hab hp tail ih =>
    rw [← Fin.succ_last n]
    change Fin.cases a tail.endpoint (Fin.last n).succ = c
    simpa only [Fin.cases_succ] using ih

/-- Each adjacent endpoint pair is strictly increasing and has
exactly the local certificate stored by the chain. -/
theorem endpoint_pair {P : ℕ → ℕ → Prop} {a b n : ℕ}
    (p : NatChain P a b n) (i : Fin n) :
    p.endpoint i.castSucc < p.endpoint i.succ ∧ P (p.endpoint i.castSucc) (p.endpoint i.succ) := by
  induction p with
  | nil => exact Fin.elim0 i
  | @cons a b c n hab hp tail ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change a < tail.endpoint 0 ∧ P a (tail.endpoint 0)
      simpa only [endpoint_zero] using And.intro hab hp
    · rw [Fin.castSucc_succ]
      simpa only [endpoint, Fin.cases_succ] using ih j

/-- The consecutive strict inequalities give a strictly increasing
endpoint map without sorting a finite set. -/
theorem endpoint_strictMono {P : ℕ → ℕ → Prop} {a b n : ℕ}
    (p : NatChain P a b n) : StrictMono p.endpoint :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (p.endpoint_pair i).1

end NatChain

/-- A rounded piece is a unit fringe or sits wholly in a certified
real piece. The containment certificate does not assert that a
left- or right-anchored color survives changing the anchor. -/
def RoundedPiece (P : ℝ → ℝ → Prop) (i j : ℕ) : Prop :=
  j = i + 1 ∨ ∃ a b : ℝ, P a b ∧ i = ⌈a⌉₊ ∧ j = ⌊b⌋₊ ∧
    a ≤ (i : ℝ) ∧ (j : ℝ) ≤ b

/-- Round the native real chain recursively. Each original piece
contributes at most two natural pieces, the optional unit fringe
and the optional interior between its ceiling and next floor.
Repeated endpoint values give no pieces. -/
theorem Chain.roundFloorCeil {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (p : Chain P a b n) (ha : 0 ≤ a) :
    ∃ m ≤ 2 * n, Nonempty (NatChain (RoundedPiece P) ⌊a⌋₊ ⌊b⌋₊ m) := by
  induction p with
  | nil a => exact ⟨0, by omega, ⟨.nil _⟩⟩
  | @cons a b c n hab hP tail ih =>
    obtain ⟨m, hm, ⟨q⟩⟩ := ih (ha.trans hab.le)
    have hb : 0 ≤ b := ha.trans hab.le
    have hf : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab.le
    by_cases hEq : ⌊a⌋₊ = ⌊b⌋₊
    · exact ⟨m, by omega, ⟨hEq ▸ q⟩⟩
    have hLt : ⌊a⌋₊ < ⌊b⌋₊ := lt_of_le_of_ne hf hEq
    have hac : ⌊a⌋₊ ≤ ⌈a⌉₊ :=
      Nat.floor_le_of_le (Nat.le_ceil a)
    have hacc : ⌈a⌉₊ ≤ ⌊a⌋₊ + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      exact (Nat.lt_floor_add_one a).le
    have hcb : ⌈a⌉₊ ≤ ⌊b⌋₊ := by omega
    have hlong : RoundedPiece P ⌈a⌉₊ ⌊b⌋₊ :=
      Or.inr ⟨a, b, hP, rfl, rfl, Nat.le_ceil a, Nat.floor_le hb⟩
    by_cases hInt : ⌊a⌋₊ = ⌈a⌉₊
    · have hc' : RoundedPiece P ⌊a⌋₊ ⌊b⌋₊ := by rw [hInt]; exact hlong
      exact ⟨m + 1, by omega, ⟨.cons hLt hc' q⟩⟩
    have hFringe : RoundedPiece P ⌊a⌋₊ ⌈a⌉₊ := Or.inl (by omega)
    have hFringeLt : ⌊a⌋₊ < ⌈a⌉₊ := by omega
    by_cases hCoreEq : ⌈a⌉₊ = ⌊b⌋₊
    · have hF : RoundedPiece P ⌊a⌋₊ ⌊b⌋₊ := by rw [← hCoreEq]; exact hFringe
      exact ⟨m + 1, by omega, ⟨.cons hLt hF q⟩⟩
    · have hCoreLt : ⌈a⌉₊ < ⌊b⌋₊ := by omega
      exact ⟨m + 2, by omega, ⟨.cons hFringeLt hFringe (.cons hCoreLt hlong q)⟩⟩

/-- Rounded pieces respect the real mesh bound whenever it is at
least one. -/
theorem RoundedPiece.width_le {P : ℝ → ℝ → Prop} {i j : ℕ} {t : ℝ}
    (h : RoundedPiece P i j) (ht : 1 ≤ t)
    (hP : ∀ a b, P a b → b - a ≤ t) : (j : ℝ) - (i : ℝ) ≤ t := by
  rcases h with h | ⟨a, b, hp, _, _, ha, hb⟩
  · rw [h, Nat.cast_add, Nat.cast_one]
    linarith only [ht]
  · linarith only [hP a b hp, ha, hb]

/-- The rounded chain connects the same endpoints when the original
endpoints are already natural numbers. -/
theorem Chain.roundFloorCeil_natEndpoints {P : ℝ → ℝ → Prop} {a b n : ℕ}
    (p : Chain P (a : ℝ) (b : ℝ) n) :
    ∃ m ≤ 2 * n, Nonempty (NatChain (RoundedPiece P) a b m) := by
  simpa using p.roundFloorCeil (Nat.cast_nonneg (α := ℝ) a)


/-- Conditional transport of two cost sums. A real edge with a
nonempty inward core pays for that core, and only its optional unit
fringe can contribute an extra unit to the upper sum. A discarded
core has real width less than two. -/
theorem Chain.roundFloorCeil_weighted {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (p : Chain P a b n) (ha : 0 ≤ a)
    (u v : ℝ → ℝ → ℝ) (U V : ℕ → ℕ → ℝ)
    (hu : ∀ a b, a < b → P a b → 0 ≤ u a b)
    (hv : ∀ a b, a < b → P a b → v a b ≤ b-a)
    (hUnit : ∀ i : ℕ, U i (i+1) ≤ 1 ∧ 0 ≤ V i (i+1))
    (hCore : ∀ a b, 0 ≤ a → a < b → P a b → ⌈a⌉₊ < ⌊b⌋₊ →
      U ⌈a⌉₊ ⌊b⌋₊ ≤ u a b ∧ v a b ≤ V ⌈a⌉₊ ⌊b⌋₊ + 2) :
    ∃ m ≤ 2 * n, ∃ q : NatChain (RoundedPiece P) ⌊a⌋₊ ⌊b⌋₊ m,
      q.sum U ≤ p.sum u + (n : ℝ) ∧ p.sum v - 2 * (n : ℝ) ≤ q.sum V := by
  induction p with
  | nil a =>
    refine ⟨0, by omega, .nil _, ?_⟩
    simp [Chain.sum, NatChain.sum]
  | @cons a b c n hab hP tail ih =>
    obtain ⟨m, hm, q, hqu, hqv⟩ := ih (ha.trans hab.le)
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
    · let q' : NatChain (RoundedPiece P) ⌊a⌋₊ ⌊c⌋₊ m := hEq ▸ q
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
    have hcb : ⌈a⌉₊ ≤ ⌊b⌋₊ := by omega
    have hlong : RoundedPiece P ⌈a⌉₊ ⌊b⌋₊ :=
      Or.inr ⟨a, b, hP, rfl, rfl, Nat.le_ceil a, Nat.floor_le hb⟩
    by_cases hInt : ⌊a⌋₊ = ⌈a⌉₊
    · have hc' : RoundedPiece P ⌊a⌋₊ ⌊b⌋₊ := by rw [hInt]; exact hlong
      have hcharge := hCore a b ha hab hP (by omega)
      rw [← hInt] at hcharge
      refine ⟨m+1, by omega, .cons hLt hc' q, ?_⟩
      simp only [Chain.sum, NatChain.sum, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hqu, hqv, hcharge.1, hcharge.2]
    have hFringeEq : ⌈a⌉₊ = ⌊a⌋₊ + 1 := by omega
    have hFringe : RoundedPiece P ⌊a⌋₊ ⌈a⌉₊ := Or.inl hFringeEq
    have hFringeLt : ⌊a⌋₊ < ⌈a⌉₊ := by omega
    have hunit := hUnit ⌊a⌋₊
    rw [← hFringeEq] at hunit
    by_cases hCoreEq : ⌈a⌉₊ = ⌊b⌋₊
    · have hF : RoundedPiece P ⌊a⌋₊ ⌊b⌋₊ := by rw [← hCoreEq]; exact hFringe
      have hsmall := hvsmall (by omega)
      rw [hCoreEq] at hunit
      refine ⟨m+1, by omega, .cons hLt hF q, ?_⟩
      simp only [Chain.sum, NatChain.sum, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hqu, hqv, hunit.1, hunit.2, hu a b hab hP, hsmall]
    · have hCoreLt : ⌈a⌉₊ < ⌊b⌋₊ := by omega
      have hcharge := hCore a b ha hab hP hCoreLt
      refine ⟨m+2, by omega, .cons hFringeLt hFringe (.cons hCoreLt hlong q), ?_⟩
      simp only [Chain.sum, NatChain.sum, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hqu, hqv, hcharge.1, hcharge.2, hunit.1, hunit.2]

end EffectiveDimension.Distance.ProfilePartitionInteger
