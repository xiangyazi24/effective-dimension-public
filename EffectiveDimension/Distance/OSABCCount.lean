/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# A counting lemma for the discretised ABC theorem

Combinatorial core of `os_thm_17` (Orponen–Shmerkin, arXiv:2301.10199, Theorem 1.7). Let `A, B, C ⊆ ℤ` be finite,
`G c ⊆ A × B` for `c ∈ C`, and let `(a, b) ↦ a + g c b` be a cell index. The tuples

  `((c, b), ((p, p'), (c₁, c₂)))`,  `p, p' ∈ G c` in the same cell for `c`, `(p.1, b) ∈ G c₂`, `(p'.1, b) ∈ G c₁`

form the set `abcZ`. If every `G c` meets at most `L` cells, then

  `(∑_c |G c|)⁴ ≤ |A|² |C| |B| L |abcZ|`   (`abc_card_Z_ge`),

by Cauchy–Schwarz three times: over the cells of each `G c` (weights `D(a, b) = #{c' : (a, b) ∈ G c'}`), over
`C × B`, and over `A`. Each tuple is determined by `(c, p.1, b)` once `(p.2, p'.2, c₁, c₂)` is fixed
(`abc_fiber_card_le`), and by `(c, b)` once also `p.1 + g c₂ b` is fixed (`abc_fiber_injOn`).
-/

namespace Kolmogorov.PointToSet

open Finset

/-! ### Cauchy–Schwarz over the fibres of a map -/

/-- `(∑ x)² ≤ #(image f) · ∑_{f p = f p'} x p x p'`. -/
theorem sq_sum_le_card_image_mul_sum_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (x : α → ℝ) :
    (∑ p ∈ s, x p) ^ 2 ≤ (s.image f).card * ∑ p ∈ s, ∑ p' ∈ s, if f p = f p' then x p * x p' else 0 := by
  classical
  have hmap : ∀ p ∈ s, f p ∈ s.image f := fun p hp => mem_image_of_mem f hp
  have h1 : ∑ p ∈ s, x p = ∑ m ∈ s.image f, ∑ p ∈ s with f p = m, x p :=
    (sum_fiberwise_of_maps_to hmap x).symm
  have h2 : ∑ p ∈ s, ∑ p' ∈ s, (if f p = f p' then x p * x p' else 0)
      = ∑ m ∈ s.image f, (∑ p ∈ s with f p = m, x p) ^ 2 := by
    rw [← sum_fiberwise_of_maps_to hmap (fun p => ∑ p' ∈ s, if f p = f p' then x p * x p' else 0)]
    refine sum_congr rfl fun m _ => ?_
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_filter] at hp
    rw [sum_filter]
    refine sum_congr rfl fun p' _ => ?_
    rw [hp.2]
    rcases eq_or_ne (f p') m with h | h
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-! ### The configuration set -/

variable {A B C : Finset ℤ} {G : ℤ → Finset (ℤ × ℤ)} {g : ℤ → ℤ → ℤ}

/-- The cell index `a + g c b` of `(a, b)` for the parameter `c`. -/
def abcCellIdx (g : ℤ → ℤ → ℤ) (c : ℤ) (p : ℤ × ℤ) : ℤ := p.1 + g c p.2

/-- The tuples `((c, b), ((p, p'), (c₁, c₂)))` with `p, p' ∈ G c` in the same cell, `(p.1, b) ∈ G c₂` and
`(p'.1, b) ∈ G c₁`. -/
def abcZ (B C : Finset ℤ) (G : ℤ → Finset (ℤ × ℤ)) (g : ℤ → ℤ → ℤ) :
    Finset (Σ _ : ℤ × ℤ, Σ _ : (ℤ × ℤ) × (ℤ × ℤ), ℤ × ℤ) :=
  (C ×ˢ B).sigma fun cb =>
    ((G cb.1 ×ˢ G cb.1).filter fun pp => abcCellIdx g cb.1 pp.1 = abcCellIdx g cb.1 pp.2).sigma fun pp =>
      (C.filter fun c₁ => (pp.2.1, cb.2) ∈ G c₁) ×ˢ (C.filter fun c₂ => (pp.1.1, cb.2) ∈ G c₂)

/-- The number of `c' ∈ C` with `(a, b) ∈ G c'`. -/
noncomputable def abcDeg (C : Finset ℤ) (G : ℤ → Finset (ℤ × ℤ)) (a b : ℤ) : ℝ :=
  ((C.filter fun c' => (a, b) ∈ G c').card : ℝ)

/-- The indicator of `(a, b) ∈ G c`. -/
noncomputable def abcInd (G : ℤ → Finset (ℤ × ℤ)) (c a b : ℤ) : ℝ := if (a, b) ∈ G c then 1 else 0

theorem abcDeg_eq (a b : ℤ) : abcDeg C G a b = ∑ c ∈ C, abcInd G c a b := by
  rw [abcDeg, Finset.natCast_card_filter]; rfl

theorem sum_G_eq {c : ℤ} (hG : G c ⊆ A ×ˢ B) (h : ℤ × ℤ → ℝ) :
    ∑ p ∈ G c, h p = ∑ a ∈ A, ∑ b ∈ B, abcInd G c a b * h (a, b) := by
  classical
  have : G c = (A ×ˢ B).filter fun p => p ∈ G c := by
    rw [filter_mem_eq_inter, inter_eq_right.2 hG]
  rw [this, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [abcInd]
  split_ifs <;> ring

theorem card_abcZ :
    ((abcZ B C G g).card : ℝ) = ∑ cb ∈ C ×ˢ B, ∑ p ∈ G cb.1, ∑ p' ∈ G cb.1,
      if abcCellIdx g cb.1 p = abcCellIdx g cb.1 p' then abcDeg C G p.1 cb.2 * abcDeg C G p'.1 cb.2 else 0 := by
  classical
  rw [abcZ, card_sigma, Nat.cast_sum]
  refine sum_congr rfl fun cb _ => ?_
  rw [card_sigma, Nat.cast_sum, sum_filter, sum_product]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_
  split_ifs
  · rw [card_product, Nat.cast_mul, abcDeg, abcDeg, mul_comm]
  · rfl

/-! ### The lower bound -/

theorem abc_card_Z_ge (hG : ∀ c ∈ C, G c ⊆ A ×ˢ B) {L : ℝ}
    (hL : ∀ c ∈ C, (((G c).image (abcCellIdx g c)).card : ℝ) ≤ L) :
    (∑ c ∈ C, ((G c).card : ℝ)) ^ 4 ≤ A.card ^ 2 * C.card * B.card * L * (abcZ B C G g).card := by
  classical
  -- `W c b = ∑_{p ∈ G c} D(p.1, b)` and `N a = #{(c, b) : (a, b) ∈ G c}`.
  set D := abcDeg C G
  set W : ℤ × ℤ → ℝ := fun cb => ∑ p ∈ G cb.1, D p.1 cb.2
  set N : ℤ → ℝ := fun a => ∑ c ∈ C, ∑ b ∈ B, abcInd G c a b
  set I := abcInd G
  have hI0 : ∀ c a b, 0 ≤ I c a b := fun c a b => by
    simp only [I, abcInd]; split_ifs <;> norm_num
  have hD0 : ∀ a b, 0 ≤ D a b := fun a b => Nat.cast_nonneg _
  have hL0 : ∀ c ∈ C, 0 ≤ L := fun c hc => (Nat.cast_nonneg _).trans (hL c hc)
  -- Step 1: Cauchy–Schwarz over cells.
  have hin : ∀ cb ∈ C ×ˢ B, W cb ^ 2 ≤ L * ∑ p ∈ G cb.1, ∑ p' ∈ G cb.1,
      if abcCellIdx g cb.1 p = abcCellIdx g cb.1 p' then D p.1 cb.2 * D p'.1 cb.2 else 0 := by
    intro cb hcb
    have hc : cb.1 ∈ C := (mem_product.1 hcb).1
    have hnn : 0 ≤ ∑ p ∈ G cb.1, ∑ p' ∈ G cb.1,
        (if abcCellIdx g cb.1 p = abcCellIdx g cb.1 p' then D p.1 cb.2 * D p'.1 cb.2 else 0) :=
      sum_nonneg fun p _ => sum_nonneg fun p' _ => by
        split_ifs
        · exact mul_nonneg (hD0 _ _) (hD0 _ _)
        · exact le_rfl
    exact (sq_sum_le_card_image_mul_sum_fiber (G cb.1) (abcCellIdx g cb.1) fun p => D p.1 cb.2).trans
      (mul_le_mul_of_nonneg_right (hL cb.1 hc) hnn)
  have hZ : ∑ cb ∈ C ×ˢ B, W cb ^ 2 ≤ L * (abcZ B C G g).card := by
    rw [card_abcZ, mul_sum]
    exact sum_le_sum hin
  -- Step 2: Cauchy–Schwarz over `C × B`.
  have hCB : (∑ cb ∈ C ×ˢ B, W cb) ^ 2 ≤ C.card * B.card * ∑ cb ∈ C ×ˢ B, W cb ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := C ×ˢ B) (f := W)
    rwa [card_product, Nat.cast_mul] at this
  -- Step 3: `∑ W = ∑_a N a²`.
  have hDsum : ∀ a, ∑ b ∈ B, D a b = N a := fun a => by
    simp only [N, D, abcDeg_eq]; rw [sum_comm]
  have hW : ∑ cb ∈ C ×ˢ B, W cb = ∑ a ∈ A, N a ^ 2 := by
    rw [sum_product]
    have e1 : ∀ c ∈ C, ∑ b ∈ B, W (c, b) = ∑ a ∈ A, ∑ b₁ ∈ B, I c a b₁ * N a := by
      intro c hc
      simp only [W]
      rw [sum_comm]
      rw [sum_G_eq (hG c hc) fun p => ∑ b ∈ B, D p.1 b]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b₁ _ => ?_
      rw [hDsum]
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [N]
    rw [sq, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_mul]
  -- Step 4: `∑_a N a = ∑_c |G c|` and Cauchy–Schwarz over `A`.
  have hN : ∑ a ∈ A, N a = ∑ c ∈ C, ((G c).card : ℝ) := by
    simp only [N]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    have := sum_G_eq (hG c hc) fun _ => (1 : ℝ)
    simp only [mul_one] at this
    rw [← this, sum_const, nsmul_eq_mul, mul_one]
  have hA : (∑ c ∈ C, ((G c).card : ℝ)) ^ 2 ≤ A.card * ∑ a ∈ A, N a ^ 2 := by
    rw [← hN]; exact sq_sum_le_card_mul_sum_sq
  have hS0 : 0 ≤ ∑ c ∈ C, ((G c).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hNN : 0 ≤ ∑ a ∈ A, N a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hCBn : (0 : ℝ) ≤ C.card * B.card := by positivity
  calc (∑ c ∈ C, ((G c).card : ℝ)) ^ 4 = ((∑ c ∈ C, ((G c).card : ℝ)) ^ 2) ^ 2 := by ring
    _ ≤ (A.card * ∑ a ∈ A, N a ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hA 2
    _ = A.card ^ 2 * (∑ cb ∈ C ×ˢ B, W cb) ^ 2 := by rw [hW]; ring
    _ ≤ A.card ^ 2 * (C.card * B.card * ∑ cb ∈ C ×ˢ B, W cb ^ 2) := by gcongr
    _ ≤ A.card ^ 2 * (C.card * B.card * (L * (abcZ B C G g).card)) := by gcongr
    _ = A.card ^ 2 * C.card * B.card * L * (abcZ B C G g).card := by ring

/-! ### Fibres -/

/-- The configuration `(b₁, b₂, c₁, c₂) = (p.2, p'.2, c₁, c₂)` of a tuple. -/
def abcQ (z : Σ _ : ℤ × ℤ, Σ _ : (ℤ × ℤ) × (ℤ × ℤ), ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (z.2.1.1.2, z.2.1.2.2, z.2.2.1, z.2.2.2)

/-- The cell `p.1 + g c₂ b` of `(p.1, b)` for `c₂`. -/
def abcM (g : ℤ → ℤ → ℤ) (z : Σ _ : ℤ × ℤ, Σ _ : (ℤ × ℤ) × (ℤ × ℤ), ℤ × ℤ) : ℤ :=
  z.2.1.1.1 + g z.2.2.2 z.1.2

theorem mem_abcZ {z : Σ _ : ℤ × ℤ, Σ _ : (ℤ × ℤ) × (ℤ × ℤ), ℤ × ℤ} :
    z ∈ abcZ B C G g ↔ (z.1.1 ∈ C ∧ z.1.2 ∈ B) ∧ ((z.2.1.1 ∈ G z.1.1 ∧ z.2.1.2 ∈ G z.1.1) ∧
      abcCellIdx g z.1.1 z.2.1.1 = abcCellIdx g z.1.1 z.2.1.2) ∧
      (z.2.2.1 ∈ C ∧ (z.2.1.2.1, z.1.2) ∈ G z.2.2.1) ∧ (z.2.2.2 ∈ C ∧ (z.2.1.1.1, z.1.2) ∈ G z.2.2.2) := by
  simp only [abcZ, mem_sigma, mem_product, mem_filter]

/-- A tuple with a given configuration is determined by `(c, p.1, b)`. -/
theorem abc_fiber_card_le (hG : ∀ c ∈ C, G c ⊆ A ×ˢ B) (q : ℤ × ℤ × ℤ × ℤ) :
    ((abcZ B C G g).filter fun z => abcQ z = q).card ≤ C.card * A.card * B.card := by
  classical
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn (fun z => ((z.1.1, z.2.1.1.1), z.1.2)) ?_ ?_
  · intro z hz
    rw [mem_coe, mem_filter, mem_abcZ] at hz
    obtain ⟨⟨hc, hb⟩, ⟨⟨hp, -⟩, -⟩, -, -⟩ := hz.1
    have := mem_product.1 (hG _ hc hp)
    simp only [mem_coe, mem_product]
    exact ⟨⟨hc, this.1⟩, hb⟩
  · intro z hz z' hz' h
    rw [mem_coe, mem_filter, mem_abcZ] at hz hz'
    rcases z with ⟨⟨c, b⟩, ⟨⟨⟨a, b₁⟩, ⟨a', b₂⟩⟩, ⟨c₁, c₂⟩⟩⟩
    rcases z' with ⟨⟨c', b'⟩, ⟨⟨⟨e, e₁⟩, ⟨e', e₂⟩⟩, ⟨d₁, d₂⟩⟩⟩
    simp only [abcQ, abcCellIdx] at hz hz'
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨hc1, rfl⟩, rfl⟩ := h
    obtain ⟨⟨-, -⟩, ⟨-, hce⟩, -, -⟩ := hz.1
    obtain ⟨⟨-, -⟩, ⟨-, hce'⟩, -, -⟩ := hz'.1
    have hq := hz.2
    have hq' := hz'.2
    rw [← hq'] at hq
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    subst hc1
    have : a' = e' := by omega
    subst this
    rfl

/-- A tuple with a given configuration and a given cell `p.1 + g c₂ b` is determined by `(c, b)`. -/
theorem abc_fiber_injOn (q : ℤ × ℤ × ℤ × ℤ) (m : ℤ) :
    Set.InjOn (fun z : Σ _ : ℤ × ℤ, Σ _ : (ℤ × ℤ) × (ℤ × ℤ), ℤ × ℤ => z.1)
      ↑((abcZ B C G g).filter fun z => abcQ z = q ∧ abcM g z = m) := by
  intro z hz z' hz' h
  rw [mem_coe, mem_filter, mem_abcZ] at hz hz'
  rcases z with ⟨⟨c, b⟩, ⟨⟨⟨a, b₁⟩, ⟨a', b₂⟩⟩, ⟨c₁, c₂⟩⟩⟩
  rcases z' with ⟨⟨c', b'⟩, ⟨⟨⟨e, e₁⟩, ⟨e', e₂⟩⟩, ⟨d₁, d₂⟩⟩⟩
  simp only [abcQ, abcM, abcCellIdx] at hz hz'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨-, -⟩, ⟨-, hce⟩, -, -⟩ := hz.1
  obtain ⟨⟨-, -⟩, ⟨-, hce'⟩, -, -⟩ := hz'.1
  obtain ⟨hq, hm⟩ := hz.2
  obtain ⟨hq', hm'⟩ := hz'.2
  rw [← hq'] at hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
  have : a = e := by omega
  subst this
  have : a' = e' := by omega
  subst this
  rfl

end Kolmogorov.PointToSet
