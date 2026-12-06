/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RenWangProp64IntervalCounting

/-!
# Ren–Wang, Proposition 6.4: decomposition of a branching function

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Proposition 6.4 (text l. 1156–1263).
This is the discrete branching-function version of Proposition 6.4.
Fix `0 ≤ s < t < u ≤ 2` and `0 < ε ≤ 1`. There are `τ > 0` and `m₀ : ℕ`, depending only
on `s, t, u, ε`, such that for every natural `m ≥ m₀`, every `η ≥ 0`, and every branching
function `f` on `{0, …, m}` (`f 0 = 0`, increments in `[0, 2]`) satisfying
`f i ≥ t i - η m` for `i ≤ m` and `f m ≤ (t + η) m`, the interval `[0, m]` contains
finitely many intervals with integer endpoints and disjoint interiors, each of length `≥ τ m`,
each either

* of type (a): `ε`-linear with chord slope in `[s - ε, u + ε]` (`RWLinBlock`), or
* of type (b): a tent (`RWTent`: chord slope in `[s, u]` and condition (27) with no error),

whose total length is at least `(1 - ε - (1/(t - s) + 2/(u - t)) η) m` (`rw_prop_64`).

The proof is ours. RW start from OS 2301.10199, Lemma 2.7 (not used in this proof) and run an algorithm
over its intervals. We take the `ε²/64`-linear pieces of OS 2106.03338, Lemma 8.4 (`os_rademacher`);
a piece `[a, b]` of slope `< s - ε/2` has a leftmost minimizer `d` of `f x - s x` within
`ε/32` of the piece length from its right endpoint. If some `x < d` satisfies
`f x - s x ≤ f d - s d`, an `L`-excursion covers `[a, d]`; otherwise `d < η m / (t - s)`
and the cells in `[a, d)` are charged to the initial interval. Symmetrically, a piece of slope
`> u + ε/2` has a rightmost minimizer `c` of `f x - u x` within `ε/32` of the piece length
from its left endpoint. If some `c < x ≤ m` satisfies `f x - u x ≤ f c - u c`, an `H`-excursion
covers `[c, b]`; otherwise `m - c < 2 η m / (u - t)` and the cells in `[c, b)` are charged to
the terminal interval. The short tails and heads are charged separately.
`rw64_tents` merges the existing excursions into disjoint tents. In a piece of slope in
`[s - ε/2, u + ε/2]`, the uncovered cells form at most one interval, possibly empty; its remainder
is retained as type (a) if its length is at least `ε/4` times the original piece length, and otherwise
is charged as a short remainder. Compared with RW, type (a) allows slopes up to `ε` outside `[s, u]`,
and type (b) has no error term.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Ren–Wang Proposition 6.4, type (a): `ε`-linear with chord slope in `[s - ε, u + ε]`. -/
def RWLinBlock (f : ℕ → ℝ) (s u ε : ℝ) (c d : ℕ) : Prop :=
  c < d ∧ OSEpsLinear f ε c d ∧ (s - ε) * ((d : ℝ) - c) ≤ f d - f c ∧
    f d - f c ≤ (u + ε) * ((d : ℝ) - c)

/-- Ren–Wang Proposition 6.4: a descending piece ends close to its tilted minimum. -/
private theorem rw_low_piece_tail
    (s ε : ℝ) (Q : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Lset : Finset ℕ) (dL : ℕ → ℕ) (hε : 0 < ε)
    (hplt : ∀ i < Q, p i < p (i + 1))
    (hσ : ∀ i < Q, σ i * ((p (i + 1) : ℝ) - p i) = f (p (i + 1)) - f (p i))
    (hdev : ∀ i ∈ S, ∀ x, p i ≤ x → x ≤ p (i + 1) → |f x - f (p i) - σ i * ((x : ℝ) - p i)| ≤ ε ^ 2 / 64 * ((p (i + 1) : ℝ) - p i))
    (hmemL : ∀ i ∈ Lset, i < Q ∧ i ∈ S ∧ σ i < s - ε / 2)
    (hdL : ∀ i, i < Q → p i ≤ dL i ∧ dL i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (dL i) - s * dL i ≤ f y - s * y) ∧ ∀ y, p i ≤ y → y < dL i → f (dL i) - s * dL i < f y - s * y) :
    ∀ i ∈ Lset, ((p (i + 1) : ℝ) - dL i) ≤ ε / 32 * ((p (i + 1) : ℝ) - p i) := by
  classical
  intro i hi
  obtain ⟨hiQ, hiS, hσi⟩ := hmemL i hi
  obtain ⟨h1, h2, h3, -⟩ := hdL i hiQ
  have hd := (abs_le.mp (hdev i hiS (dL i) h1 h2)).1
  have hmin := h3 (p (i + 1)) (hplt i hiQ).le le_rfl
  have hσi' := hσ i hiQ
  have hbd : (0 : ℝ) ≤ (p (i + 1) : ℝ) - dL i := by
    have : (dL i : ℝ) ≤ p (i + 1) := by exact_mod_cast h2
    linarith
  have key : (s - σ i) * ((p (i + 1) : ℝ) - dL i) ≤ ε ^ 2 / 64 * ((p (i + 1) : ℝ) - p i) := by
    nlinarith only [hd, hmin, hσi']
  have h4 : ε / 2 * ((p (i + 1) : ℝ) - dL i) ≤ (s - σ i) * ((p (i + 1) : ℝ) - dL i) :=
    mul_le_mul_of_nonneg_right (by linarith) hbd
  have h5 : ε / 2 * ((p (i + 1) : ℝ) - dL i) ≤ ε / 2 * (ε / 32 * ((p (i + 1) : ℝ) - p i)) := by
    nlinarith only [key, h4]
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- Ren–Wang Proposition 6.4: an ascending piece begins close to its tilted minimum. -/
private theorem rw_high_piece_head
    (u ε : ℝ) (Q : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Hset : Finset ℕ) (cH : ℕ → ℕ) (hε : 0 < ε)
    (hplt : ∀ i < Q, p i < p (i + 1))
    (hdev : ∀ i ∈ S, ∀ x, p i ≤ x → x ≤ p (i + 1) → |f x - f (p i) - σ i * ((x : ℝ) - p i)| ≤ ε ^ 2 / 64 * ((p (i + 1) : ℝ) - p i))
    (hmemH : ∀ i ∈ Hset, i < Q ∧ i ∈ S ∧ u + ε / 2 < σ i)
    (hcH : ∀ i, i < Q → p i ≤ cH i ∧ cH i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (cH i) - u * cH i ≤ f y - u * y) ∧ ∀ y, cH i < y → y ≤ p (i + 1) → f (cH i) - u * cH i < f y - u * y) :
    ∀ i ∈ Hset, ((cH i : ℝ) - p i) ≤ ε / 32 * ((p (i + 1) : ℝ) - p i) := by
  classical
  intro i hi
  obtain ⟨hiQ, hiS, hσi⟩ := hmemH i hi
  obtain ⟨h1, h2, h3, -⟩ := hcH i hiQ
  have hd := (abs_le.mp (hdev i hiS (cH i) h1 h2)).1
  have hmin := h3 (p i) le_rfl (hplt i hiQ).le
  have hbd : (0 : ℝ) ≤ (cH i : ℝ) - p i := by
    have : (p i : ℝ) ≤ cH i := by exact_mod_cast h1
    linarith
  have key : (σ i - u) * ((cH i : ℝ) - p i) ≤ ε ^ 2 / 64 * ((p (i + 1) : ℝ) - p i) := by
    nlinarith only [hd, hmin]
  have h4 : ε / 2 * ((cH i : ℝ) - p i) ≤ (σ i - u) * ((cH i : ℝ) - p i) :=
    mul_le_mul_of_nonneg_right (by linarith) hbd
  have h5 : ε / 2 * ((cH i : ℝ) - p i) ≤ ε / 2 * (ε / 32 * ((p (i + 1) : ℝ) - p i)) := by
    nlinarith only [key, h4]
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- Ren–Wang Proposition 6.4: the steep candidate contains at least half the minimum length. -/
private theorem rw_low_piece_length
    (s ε lam : ℝ) (Q : ℕ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Lset : Finset ℕ) (dL : ℕ → ℕ) (hε1 : ε ≤ 1)
    (hlam : 0 < lam) (hmemL : ∀ i ∈ Lset, i < Q ∧ i ∈ S ∧ σ i < s - ε / 2)
    (hplen : ∀ i < Q, lam ≤ ((p (i + 1) : ℝ) - p i)) (hlenpos : ∀ i < Q, (0 : ℝ) < (p (i + 1) : ℝ) - p i)
    (hLtail : ∀ i ∈ Lset, ((p (i + 1) : ℝ) - dL i) ≤ ε / 32 * ((p (i + 1) : ℝ) - p i)) :
    ∀ i ∈ Lset, p i < dL i ∧ lam / 2 ≤ (dL i : ℝ) - p i := by
  classical
  intro i hi
  have h1 := hLtail i hi
  have hiQ := (hmemL i hi).1
  have h2 := hplen i hiQ
  have h3 := hlenpos i hiQ
  have hsmall := mul_le_mul_of_nonneg_right
    (show ε / 32 ≤ (1 : ℝ) / 2 by linarith only [hε1]) h3.le
  have h4 : lam / 2 ≤ (dL i : ℝ) - p i := by linarith only [h1, h2, hsmall]
  refine ⟨?_, h4⟩
  have : (p i : ℝ) < dL i := by linarith only [h4, hlam]
  exact_mod_cast this

/-- Ren–Wang Proposition 6.4: the steep candidate contains at least half the minimum length. -/
private theorem rw_high_piece_length
    (u ε lam : ℝ) (Q : ℕ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Hset : Finset ℕ) (cH : ℕ → ℕ) (hε1 : ε ≤ 1)
    (hlam : 0 < lam) (hmemH : ∀ i ∈ Hset, i < Q ∧ i ∈ S ∧ u + ε / 2 < σ i)
    (hplen : ∀ i < Q, lam ≤ ((p (i + 1) : ℝ) - p i)) (hlenpos : ∀ i < Q, (0 : ℝ) < (p (i + 1) : ℝ) - p i)
    (hHhead : ∀ i ∈ Hset, ((cH i : ℝ) - p i) ≤ ε / 32 * ((p (i + 1) : ℝ) - p i)) :
    ∀ i ∈ Hset, cH i < p (i + 1) ∧ lam / 2 ≤ (p (i + 1) : ℝ) - cH i := by
  classical
  intro i hi
  have h1 := hHhead i hi
  have hiQ := (hmemH i hi).1
  have h2 := hplen i hiQ
  have h3 := hlenpos i hiQ
  have hsmall := mul_le_mul_of_nonneg_right
    (show ε / 32 ≤ (1 : ℝ) / 2 by linarith only [hε1]) h3.le
  have h4 : lam / 2 ≤ (p (i + 1) : ℝ) - cH i := by linarith only [h1, h2, hsmall]
  refine ⟨?_, h4⟩
  have : (cH i : ℝ) < p (i + 1) := by linarith only [h4, hlam]
  exact_mod_cast this

/-- Ren–Wang Proposition 6.4: extend a descending piece if an earlier crossing exists. -/
private theorem rw_low_excursion_choice
    (s ε : ℝ) (Q : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Lset : Finset ℕ) (dL : ℕ → ℕ)
    (hmemL : ∀ i ∈ Lset, i < Q ∧ i ∈ S ∧ σ i < s - ε / 2)
    (hdL : ∀ i, i < Q → p i ≤ dL i ∧ dL i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (dL i) - s * dL i ≤ f y - s * y) ∧ ∀ y, p i ≤ y → y < dL i → f (dL i) - s * dL i < f y - s * y) :
    ∀ i, ∃ B, (i ∈ Lset → (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) → B < p i ∧ RWLExc f s B (dL i)) := by
  classical
  intro i
  by_cases h : i ∈ Lset ∧ ∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i
  · obtain ⟨hi, x, hx, hxd⟩ := h
    obtain ⟨B, -, hB⟩ := rwLExc_exists hx hxd
    refine ⟨B, fun _ _ => ⟨?_, hB⟩⟩
    obtain ⟨-, -, -, h4⟩ := hdL i (hmemL i hi).1
    by_contra hc
    push Not at hc
    have := h4 B hc hB.1
    linarith [hB.2.1]
  · exact ⟨0, fun hi hx => absurd ⟨hi, hx⟩ h⟩

/-- Ren–Wang Proposition 6.4: extend an ascending piece if a later crossing exists. -/
private theorem rw_high_excursion_choice
    (u ε : ℝ) (m Q : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Hset : Finset ℕ) (cH : ℕ → ℕ)
    (hmemH : ∀ i ∈ Hset, i < Q ∧ i ∈ S ∧ u + ε / 2 < σ i)
    (hcH : ∀ i, i < Q → p i ≤ cH i ∧ cH i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (cH i) - u * cH i ≤ f y - u * y) ∧ ∀ y, cH i < y → y ≤ p (i + 1) → f (cH i) - u * cH i < f y - u * y) :
    ∀ i, ∃ E, (i ∈ Hset → (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) → p (i + 1) < E ∧ E ≤ m ∧ RWHExc f u (cH i) E) := by
  classical
  intro i
  by_cases h : i ∈ Hset ∧ ∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i
  · obtain ⟨hi, x, hx, hxm, hxd⟩ := h
    obtain ⟨E, hEx, hE⟩ := rwHExc_exists hx hxd
    refine ⟨E, fun _ _ => ⟨?_, by omega, hE⟩⟩
    obtain ⟨-, -, -, h4⟩ := hcH i (hmemH i hi).1
    by_contra hc
    push Not at hc
    have := h4 E hE.1 hc
    linarith [hE.2.1]
  · exact ⟨0, fun hi hx => absurd ⟨hi, hx⟩ h⟩

/-- Ren–Wang Proposition 6.4: length and endpoint bounds for left excursions. -/
private theorem rw_low_excursion_bounds
    (s u ε lam : ℝ) (m Q : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Lset : Finset ℕ) (dL Bf : ℕ → ℕ)
    (Ls : Finset (ℕ × ℕ)) (hsu : s ≤ u) (hhalf : 2 ≤ (u - s) * (lam / 2)) (hpm' : ∀ i ≤ Q, p i ≤ m)
    (hmemL : ∀ i ∈ Lset, i < Q ∧ i ∈ S ∧ σ i < s - ε / 2)
    (hdL : ∀ i, i < Q → p i ≤ dL i ∧ dL i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (dL i) - s * dL i ≤ f y - s * y) ∧ ∀ y, p i ≤ y → y < dL i → f (dL i) - s * dL i < f y - s * y)
    (hdLgt : ∀ i ∈ Lset, p i < dL i ∧ lam / 2 ≤ (dL i : ℝ) - p i)
    (hBf : ∀ i, i ∈ Lset → (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) → Bf i < p i ∧ RWLExc f s (Bf i) (dL i))
    (hLsmem : ∀ q ∈ Ls, ∃ i ∈ Lset, (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) ∧ q = (Bf i, dL i)) :
    ∀ q ∈ Ls, RWLExc f s q.1 q.2 ∧ q.2 ≤ m ∧ 2 ≤ (u - s) * ((q.2 : ℝ) - q.1) ∧ lam / 2 ≤ (q.2 : ℝ) - q.1 := by
  classical
  intro q hq
  obtain ⟨i, hi, hx, rfl⟩ := hLsmem q hq
  obtain ⟨hB1, hB2⟩ := hBf i hi hx
  have hiQ := (hmemL i hi).1
  have hdm : dL i ≤ m := ((hdL i hiQ).2.1).trans (hpm' _ (by omega))
  have hl : lam / 2 ≤ (dL i : ℝ) - Bf i := by
    have : (Bf i : ℝ) ≤ p i := by exact_mod_cast hB1.le
    linarith [(hdLgt i hi).2]
  exact ⟨hB2, hdm, hhalf.trans (mul_le_mul_of_nonneg_left hl (by linarith)), hl⟩

/-- Ren–Wang Proposition 6.4: length and endpoint bounds for right excursions. -/
private theorem rw_high_excursion_bounds
    (s u lam : ℝ) (m : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (Hset : Finset ℕ) (cH Ef : ℕ → ℕ)
    (Hs : Finset (ℕ × ℕ)) (hsu : s ≤ u) (hhalf : 2 ≤ (u - s) * (lam / 2))
    (hcHlt : ∀ i ∈ Hset, cH i < p (i + 1) ∧ lam / 2 ≤ (p (i + 1) : ℝ) - cH i)
    (hEf : ∀ i, i ∈ Hset → (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) → p (i + 1) < Ef i ∧ Ef i ≤ m ∧ RWHExc f u (cH i) (Ef i))
    (hHsmem : ∀ q ∈ Hs, ∃ i ∈ Hset, (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) ∧ q = (cH i, Ef i)) :
    ∀ q ∈ Hs, RWHExc f u q.1 q.2 ∧ q.2 ≤ m ∧ 2 ≤ (u - s) * ((q.2 : ℝ) - q.1) ∧ lam / 2 ≤ (q.2 : ℝ) - q.1 := by
  classical
  intro q hq
  obtain ⟨i, hi, hx, rfl⟩ := hHsmem q hq
  obtain ⟨hE1, hE2, hE3⟩ := hEf i hi hx
  have hl : lam / 2 ≤ (Ef i : ℝ) - cH i := by
    have : (p (i + 1) : ℝ) ≤ Ef i := by exact_mod_cast hE1.le
    linarith [(hcHlt i hi).2]
  exact ⟨hE3, hE2, hhalf.trans (mul_le_mul_of_nonneg_left hl (by linarith)), hl⟩

/-- Ren–Wang Proposition 6.4: each tent contains a cell of a nonmiddle piece. -/
private theorem rw_tent_steep_cell
    (s u ε lam : ℝ) (m Q : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Lset Hset Mset : Finset ℕ)
    (dL cH Bf Ef : ℕ → ℕ) (Ls Hs 𝒯 : Finset (ℕ × ℕ))
    (hmemL : ∀ i ∈ Lset, i < Q ∧ i ∈ S ∧ σ i < s - ε / 2)
    (hmemH : ∀ i ∈ Hset, i < Q ∧ i ∈ S ∧ u + ε / 2 < σ i)
    (hmemM : ∀ i ∈ Mset, i < Q ∧ i ∈ S ∧ s - ε / 2 ≤ σ i ∧ σ i ≤ u + ε / 2)
    (hplt : ∀ i < Q, p i < p (i + 1)) (hdLgt : ∀ i ∈ Lset, p i < dL i ∧ lam / 2 ≤ (dL i : ℝ) - p i)
    (hcHlt : ∀ i ∈ Hset, cH i < p (i + 1) ∧ lam / 2 ≤ (p (i + 1) : ℝ) - cH i)
    (hcH : ∀ i, i < Q → p i ≤ cH i ∧ cH i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (cH i) - u * cH i ≤ f y - u * y) ∧ ∀ y, cH i < y → y ≤ p (i + 1) → f (cH i) - u * cH i < f y - u * y)
    (hBf : ∀ i, i ∈ Lset → (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) → Bf i < p i ∧ RWLExc f s (Bf i) (dL i))
    (hEf : ∀ i, i ∈ Hset →
      (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) →
      p (i + 1) < Ef i)
    (hLsmem : ∀ q ∈ Ls, ∃ i ∈ Lset, (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) ∧ q = (Bf i, dL i))
    (hHsmem : ∀ q ∈ Hs, ∃ i ∈ Hset, (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) ∧ q = (cH i, Ef i))
    (h𝒯 : ∀ T ∈ 𝒯, RWTent f s u T.1 T.2 ∧ T.2 ≤ m ∧ ∃ q ∈ Hs ∪ Ls, RWIvSub q T) :
    ∀ T ∈ 𝒯, ∃ j < Q, j ∉ Mset ∧ ∃ y, p j ≤ y ∧ y < p (j + 1) ∧ T.1 ≤ y ∧ y < T.2 := by
  classical
  intro T hT
  obtain ⟨-, -, q, hq, hqT⟩ := h𝒯 T hT
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨i, hi, hx, rfl⟩ := hHsmem q hq
    obtain ⟨hiQ, -, hσi⟩ := hmemH i hi
    have h1 := (hcH i hiQ).1
    have h2 := (hcHlt i hi).1
    refine ⟨i, hiQ, fun hM => by linarith [(hmemM i hM).2.2.2], cH i, h1, h2, hqT.1, ?_⟩
    have hE := hEf i hi hx
    exact (h2.trans hE).trans_le hqT.2
  · obtain ⟨i, hi, hx, rfl⟩ := hLsmem q hq
    obtain ⟨hiQ, -, hσi⟩ := hmemL i hi
    obtain ⟨hB1, -⟩ := hBf i hi hx
    have h2 := (hdLgt i hi).1
    refine ⟨i, hiQ, fun hM => by linarith [(hmemM i hM).2.2.1], p i, le_rfl, hplt i hiQ, ?_, ?_⟩
    · have := hqT.1; simp only at this; omega
    · have := hqT.2; simp only at this; omega

/-- Ren–Wang Proposition 6.4: a retained middle remainder is disjoint from each tent. -/
private theorem rw_middle_remainder_disjoint
    (Q : ℕ) (p : ℕ → ℕ) (Mset Mlong : Finset ℕ) (𝒯 : Finset (ℕ × ℕ)) (supL rightTentDepth a' b' : ℕ → ℕ)
    (ε s u : ℝ) (σ : ℕ → ℝ) (S : Finset ℕ)
    (hpdisj : ∀ i j, i < Q → j < Q → i ≠ j → p (i + 1) ≤ p j ∨ p (j + 1) ≤ p i)
    (hTcell : ∀ T ∈ 𝒯, ∃ j < Q, j ∉ Mset ∧ ∃ y, p j ≤ y ∧ y < p (j + 1) ∧ T.1 ≤ y ∧ y < T.2)
    (hmemM : ∀ i ∈ Mset, i < Q ∧ i ∈ S ∧ s - ε / 2 ≤ σ i ∧ σ i ≤ u + ε / 2)
    (hMlongmem : ∀ i ∈ Mlong, i ∈ Mset ∧ ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i)
    (hMlonglt : ∀ i ∈ Mlong, a' i < b' i) (hab' : ∀ i < Q, p i ≤ a' i ∧ a' i ≤ b' i ∧ b' i ≤ p (i + 1))
    (hsupL : supL = fun i => (𝒯.filter (fun T => T.1 ≤ p i ∧ p i < T.2)).sup Prod.snd)
    (hRightTentDepth : rightTentDepth = fun i => (𝒯.filter (fun T => T.1 < p (i + 1) ∧ p (i + 1) ≤ T.2)).sup (fun T => p (i + 1) - T.1))
    (ha' : a' = fun i => min (p (i + 1)) (max (p i) (supL i)))
    (hb' : b' = fun i => max (a' i) (p (i + 1) - rightTentDepth i)) :
    ∀ i ∈ Mlong, ∀ T ∈ 𝒯, RWIvDisj (a' i, b' i) T := by
  classical
  intro i hi T hT
  obtain ⟨j, hjQ, hjM, y, hy1, hy2, hy3, hy4⟩ := hTcell T hT
  have hiM := (hMlongmem i hi).1
  have hiQ := (hmemM i hiM).1
  have hij : i ≠ j := fun h => hjM (h ▸ hiM)
  have hlt := hMlonglt i hi
  have hb := hab' i hiQ
  by_contra hnd
  simp only [RWIvDisj, not_or, not_le] at hnd
  rcases hpdisj j i hjQ hiQ hij.symm with hji | hji
  · have hTl : T ∈ 𝒯.filter (fun T => T.1 ≤ p i ∧ p i < T.2) :=
      mem_filter.mpr ⟨hT, by omega, by omega⟩
    have h1 : T.2 ≤ supL i := by
      rw [hsupL]
      exact le_sup (f := Prod.snd) hTl
    simp only [ha', hb'] at hnd hlt
    omega
  · have hTr : T ∈ 𝒯.filter (fun T => T.1 < p (i + 1) ∧ p (i + 1) ≤ T.2) :=
      mem_filter.mpr ⟨hT, by omega, by omega⟩
    have h1 : p (i + 1) - T.1 ≤ rightTentDepth i := by
      rw [hRightTentDepth]
      exact le_sup (f := fun T => p (i + 1) - T.1) hTr
    simp only [hb'] at hnd hlt
    omega

/-- Ren–Wang Proposition 6.4: all retained intervals have disjoint interiors. -/
private theorem rw_selected_blocks_disjoint
    (Q : ℕ) (p a' b' : ℕ → ℕ) (ε s u : ℝ) (σ : ℕ → ℝ) (S Mset Mlong : Finset ℕ) (𝒯 Ab : Finset (ℕ × ℕ))
    (hpdisj : ∀ i j, i < Q → j < Q → i ≠ j → p (i + 1) ≤ p j ∨ p (j + 1) ≤ p i)
    (hab' : ∀ i < Q, p i ≤ a' i ∧ a' i ≤ b' i ∧ b' i ≤ p (i + 1))
    (hmemM : ∀ i ∈ Mset, i < Q ∧ i ∈ S ∧ s - ε / 2 ≤ σ i ∧ σ i ≤ u + ε / 2)
    (hMlongmem : ∀ i ∈ Mlong, i ∈ Mset ∧ ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i)
    (hAT : ∀ i ∈ Mlong, ∀ T ∈ 𝒯, RWIvDisj (a' i, b' i) T)
    (hAbmem : ∀ I ∈ Ab, ∃ i ∈ Mlong, I = (a' i, b' i))
    (h𝒯disj : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → RWIvDisj T T') :
    ∀ I ∈ 𝒯 ∪ Ab, ∀ J ∈ 𝒯 ∪ Ab, I ≠ J → RWIvDisj I J := by
  classical
  intro I hI J hJ hIJ
  rcases mem_union.mp hI with hI | hI <;> rcases mem_union.mp hJ with hJ | hJ
  · exact h𝒯disj I hI J hJ hIJ
  · obtain ⟨i, hi, rfl⟩ := hAbmem J hJ
    exact (hAT i hi I hI).symm
  · obtain ⟨i, hi, rfl⟩ := hAbmem I hI
    exact hAT i hi J hJ
  · obtain ⟨i, hi, rfl⟩ := hAbmem I hI
    obtain ⟨i', hi', rfl⟩ := hAbmem J hJ
    have hne : i ≠ i' := fun h => hIJ (h ▸ rfl)
    have hiQ := (hmemM i (hMlongmem i hi).1).1
    have hiQ' := (hmemM i' (hMlongmem i' hi').1).1
    have h1 := hab' i hiQ
    have h2 := hab' i' hiQ'
    rcases hpdisj i i' hiQ hiQ' hne with h | h
    · exact Or.inl (by simp only; omega)
    · exact Or.inr (by simp only; omega)

/-- Ren–Wang Proposition 6.4: each retained block satisfies the required length and type. -/
private theorem rw_selected_block_properties
    (s u ε lam : ℝ) (m Q : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (σ : ℕ → ℝ) (S Mset Mlong : Finset ℕ)
    (a' b' : ℕ → ℕ) (𝒯 Hs Ls Ab : Finset (ℕ × ℕ)) (hε : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 < lam)
    (hplt : ∀ i < Q, p i < p (i + 1)) (hpm' : ∀ i ≤ Q, p i ≤ m)
    (hplen : ∀ i < Q, lam ≤ ((p (i + 1) : ℝ) - p i))
    (hlin : ∀ i ∈ S, OSEpsLinear f (ε ^ 2 / 64) (p i) (p (i + 1)))
    (hdev : ∀ i ∈ S, ∀ x, p i ≤ x → x ≤ p (i + 1) → |f x - f (p i) - σ i * ((x : ℝ) - p i)| ≤ ε ^ 2 / 64 * ((p (i + 1) : ℝ) - p i))
    (hlenpos : ∀ i < Q, (0 : ℝ) < (p (i + 1) : ℝ) - p i)
    (hmemM : ∀ i ∈ Mset, i < Q ∧ i ∈ S ∧ s - ε / 2 ≤ σ i ∧ σ i ≤ u + ε / 2)
    (hab' : ∀ i < Q, p i ≤ a' i ∧ a' i ≤ b' i ∧ b' i ≤ p (i + 1))
    (hMlongmem : ∀ i ∈ Mlong, i ∈ Mset ∧ ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i)
    (hMlonglt : ∀ i ∈ Mlong, a' i < b' i) (hAbmem : ∀ I ∈ Ab, ∃ i ∈ Mlong, I = (a' i, b' i))
    (h𝒯 : ∀ T ∈ 𝒯, RWTent f s u T.1 T.2 ∧ T.2 ≤ m ∧ ∃ q ∈ Hs ∪ Ls, RWIvSub q T)
    (hHprop : ∀ q ∈ Hs, RWHExc f u q.1 q.2 ∧ q.2 ≤ m ∧ 2 ≤ (u - s) * ((q.2 : ℝ) - q.1) ∧ lam / 2 ≤ (q.2 : ℝ) - q.1)
    (hLprop : ∀ q ∈ Ls, RWLExc f s q.1 q.2 ∧ q.2 ≤ m ∧ 2 ≤ (u - s) * ((q.2 : ℝ) - q.1) ∧ lam / 2 ≤ (q.2 : ℝ) - q.1) :
    ∀ I ∈ 𝒯 ∪ Ab, I.2 ≤ m ∧ ε * lam / 4 ≤ (I.2 : ℝ) - I.1 ∧ (RWTent f s u I.1 I.2 ∨ RWLinBlock f s u ε I.1 I.2) := by
  classical
  intro I hI
  rcases mem_union.mp hI with hI | hI
  · obtain ⟨hTent, hIm, q, hq, hqI⟩ := h𝒯 I hI
    have hql : lam / 2 ≤ (q.2 : ℝ) - q.1 := by
      rcases mem_union.mp hq with hq | hq
      · exact (hHprop q hq).2.2.2
      · exact (hLprop q hq).2.2.2
    have h1 : (I.1 : ℝ) ≤ q.1 := by exact_mod_cast hqI.1
    have h2 : (q.2 : ℝ) ≤ I.2 := by exact_mod_cast hqI.2
    refine ⟨hIm, ?_, Or.inl hTent⟩
    have hsmall : ε * lam / 4 ≤ lam / 2 := by
      have hh := mul_le_mul_of_nonneg_right hε1 hlam.le
      linarith only [hh, hlam]
    linarith only [hsmall, hql, h1, h2]
  · obtain ⟨i, hi, rfl⟩ := hAbmem I hI
    obtain ⟨hiM, hlong⟩ := hMlongmem i hi
    obtain ⟨hiQ, hiS, hσ1, hσ2⟩ := hmemM i hiM
    have hb := hab' i hiQ
    have hlt := hMlonglt i hi
    have hlen := hplen i hiQ
    have hlenp := hlenpos i hiQ
    have hlength_mul := mul_le_mul_of_nonneg_left hlen hε.le
    have hscale := mul_le_mul_of_nonneg_left hlong hε.le
    have hnn := mul_nonneg (sq_nonneg ε) hlenp.le
    have herror : 4 * (ε ^ 2 / 64) * ((p (i + 1) : ℝ) - p i) ≤
        ε * ((b' i : ℝ) - a' i) := by nlinarith only [hscale, hnn]
    have herror₂ : 2 * (ε ^ 2 / 64) * ((p (i + 1) : ℝ) - p i) ≤
        ε / 2 * ((b' i : ℝ) - a' i) := by nlinarith only [hscale, hnn]
    refine ⟨hb.2.2.trans (hpm' _ (by omega)), ?_, Or.inr ⟨hlt, ?_, ?_, ?_⟩⟩
    · nlinarith only [hlength_mul, hlong]
    · intro x hx1 hx2
      have := (os_eps_linear_sub (hlin i hiS) (hplt i hiQ) hb.1 hlt hb.2.2).1 x hx1 hx2
      exact this.trans herror
    · have hd1 := hdev i hiS (a' i) hb.1 (by omega)
      have hd2 := hdev i hiS (b' i) (by omega) hb.2.2
      have hd1' := abs_le.mp hd1
      have hd2' := abs_le.mp hd2
      simp only at hlong ⊢
      have hpos : (0 : ℝ) ≤ (b' i : ℝ) - a' i := by
        have : (a' i : ℝ) ≤ b' i := by exact_mod_cast hlt.le
        linarith
      have h3 : (s - ε / 2) * ((b' i : ℝ) - a' i) ≤ σ i * ((b' i : ℝ) - a' i) :=
        mul_le_mul_of_nonneg_right hσ1 hpos
      nlinarith only [hd1'.2, hd2'.1, h3, herror₂]
    · have hd1 := hdev i hiS (a' i) hb.1 (by omega)
      have hd2 := hdev i hiS (b' i) (by omega) hb.2.2
      have hd1' := abs_le.mp hd1
      have hd2' := abs_le.mp hd2
      simp only at hlong ⊢
      have hpos : (0 : ℝ) ≤ (b' i : ℝ) - a' i := by
        have : (a' i : ℝ) ≤ b' i := by exact_mod_cast hlt.le
        linarith
      have h3 : σ i * ((b' i : ℝ) - a' i) ≤ (u + ε / 2) * ((b' i : ℝ) - a' i) :=
        mul_le_mul_of_nonneg_right hσ2 hpos
      nlinarith only [hd1'.1, hd2'.2, h3, herror₂]

/-- Ren–Wang Proposition 6.4: a missing earlier crossing charges an initial interval. -/
private theorem rw_initial_uncovered {s t η z : ℝ} {m d x : ℕ}
    (hst : s < t) (hx : x < d) (hl : t * d - η * m ≤ z)
    (hz : z - s * d < 0) :
    x < ⌈η * m / (t - s)⌉₊ := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have h1 : (d : ℝ) < η * m / (t - s) := by
    rw [lt_div_iff₀ hts]
    nlinarith only [hl, hz]
  have h2 : (x : ℝ) < d := by exact_mod_cast hx
  have h3 := Nat.le_ceil (η * m / (t - s))
  have h4 : (x : ℝ) < (⌈η * m / (t - s)⌉₊ : ℕ) := by linarith only [h1, h2, h3]
  exact_mod_cast h4

/-- Ren–Wang Proposition 6.4: a missing later crossing charges a terminal interval. -/
private theorem rw_terminal_uncovered {t u η z w : ℝ} {m c x : ℕ}
    (htu : t < u) (hx : c ≤ x) (hl : t * c - η * m ≤ z)
    (hup : w ≤ (t + η) * m) (hz : z - u * c < w - u * m) :
    m - ⌈2 * η * m / (u - t)⌉₊ ≤ x := by
  have hut : 0 < u - t := sub_pos.mpr htu
  have h1 : (m : ℝ) - c < 2 * η * m / (u - t) := by
    rw [lt_div_iff₀ hut]
    nlinarith only [hl, hup, hz]
  have h2 : (c : ℝ) ≤ x := by exact_mod_cast hx
  have h3 := Nat.le_ceil (2 * η * m / (u - t))
  have h4 : (m : ℝ) < (x : ℝ) + (⌈2 * η * m / (u - t)⌉₊ : ℕ) := by
    linarith only [h1, h2, h3]
  have h5 : m < x + ⌈2 * η * m / (u - t)⌉₊ := by exact_mod_cast h4
  omega

/-- Ren–Wang Proposition 6.4: every cell is selected or in a charged discarded portion. -/
private theorem rw_partition_cells_cover
    (s t u ε η lam : ℝ) (m Q : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) (σ : ℕ → ℝ)
    (S Lset Hset Mset Mlong Mshort : Finset ℕ) (dL cH Bf Ef : ℕ → ℕ) (Ls Hs 𝒯 Ab : Finset (ℕ × ℕ))
    (supL rightTentDepth a' b' : ℕ → ℕ) (hst : s < t) (htu : t < u) (hf0 : f 0 = 0)
    (hlow : ∀ i ≤ m, t * i - η * m ≤ f i) (hup : f m ≤ (t + η) * m) (hp0 : p 0 = 0) (hpQ : p Q = m)
    (hpm' : ∀ i ≤ Q, p i ≤ m)
    (hdL : ∀ i, i < Q → p i ≤ dL i ∧ dL i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (dL i) - s * dL i ≤ f y - s * y) ∧ ∀ y, p i ≤ y → y < dL i → f (dL i) - s * dL i < f y - s * y)
    (hdLgt : ∀ i ∈ Lset, p i < dL i ∧ lam / 2 ≤ (dL i : ℝ) - p i)
    (hcHlt : ∀ i ∈ Hset, cH i < p (i + 1) ∧ lam / 2 ≤ (p (i + 1) : ℝ) - cH i)
    (hBf : ∀ i, i ∈ Lset → (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) → Bf i < p i ∧ RWLExc f s (Bf i) (dL i))
    (hEf : ∀ i, i ∈ Hset → (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) → p (i + 1) < Ef i ∧ Ef i ≤ m ∧ RWHExc f u (cH i) (Ef i))
    (h𝒯cov : ∀ q ∈ Hs ∪ Ls, ∃ T ∈ 𝒯, RWIvSub q T)
    (hab' : ∀ i < Q, p i ≤ a' i ∧ a' i ≤ b' i ∧ b' i ≤ p (i + 1))
    (hsupL : supL = fun i => (𝒯.filter (fun T => T.1 ≤ p i ∧ p i < T.2)).sup Prod.snd)
    (hRightTentDepth : rightTentDepth = fun i => (𝒯.filter (fun T => T.1 < p (i + 1) ∧ p (i + 1) ≤ T.2)).sup (fun T => p (i + 1) - T.1))
    (ha' : a' = fun i => min (p (i + 1)) (max (p i) (supL i)))
    (hb' : b' = fun i => max (a' i) (p (i + 1) - rightTentDepth i))
    (hAb : Ab = Mlong.image (fun i => (a' i, b' i)))
    (hLclass : ∀ i < Q, i ∈ S → σ i < s - ε / 2 → i ∈ Lset)
    (hHclass : ∀ i < Q, i ∈ S → u + ε / 2 < σ i → i ∈ Hset)
    (hMclass : ∀ i < Q, i ∈ S → s - ε / 2 ≤ σ i → σ i ≤ u + ε / 2 → i ∈ Mset)
    (hLchoice : ∀ i ∈ Lset, (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) → (Bf i, dL i) ∈ Hs ∪ Ls)
    (hHchoice : ∀ i ∈ Hset, (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) → (cH i, Ef i) ∈ Hs ∪ Ls)
    (hLong : ∀ i ∈ Mset, ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i → i ∈ Mlong)
    (hShort : ∀ i ∈ Mset, ¬ (ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i) → i ∈ Mshort) :
    range m ⊆ ((𝒯 ∪ Ab).biUnion (fun I => Ico I.1 I.2)) ∪
      (((range Q \ S).biUnion (fun i => Ico (p i) (p (i + 1)))) ∪
       (Lset.biUnion (fun i => Ico (dL i) (p (i + 1)))) ∪
       (Hset.biUnion (fun i => Ico (p i) (cH i))) ∪
       (Mshort.biUnion (fun i => Ico (a' i) (b' i))) ∪
       range ⌈η * m / (t - s)⌉₊ ∪ Ico (m - ⌈2 * η * m / (u - t)⌉₊) m) := by
  classical
  set Cov := (𝒯 ∪ Ab).biUnion (fun I => Ico I.1 I.2) with hCov
  set KL := ⌈η * m / (t - s)⌉₊ with hKL
  set KH := ⌈2 * η * m / (u - t)⌉₊ with hKH
  set Lbad := (range Q \ S).biUnion (fun i => Ico (p i) (p (i + 1))) with hLbad
  set LtL := Lset.biUnion (fun i => Ico (dL i) (p (i + 1))) with hLtL
  set LtH := Hset.biUnion (fun i => Ico (p i) (cH i)) with hLtH
  set LM := Mshort.biUnion (fun i => Ico (a' i) (b' i)) with hLM
  change range m ⊆ Cov ∪ (Lbad ∪ LtL ∪ LtH ∪ LM ∪ range KL ∪ Ico (m - KH) m)
  intro x hx
  have hxm := mem_range.mp hx
  obtain ⟨i, hiQ, hx1, hx2⟩ := rw_piece_of hp0 hpQ hxm
  have hcovT : ∀ T ∈ 𝒯, T.1 ≤ x → x < T.2 → x ∈ Cov ∪ (Lbad ∪ LtL ∪ LtH ∪ LM ∪ range KL ∪
      Ico (m - KH) m) := fun T hT h1 h2 =>
    mem_union_left _ (mem_biUnion.mpr ⟨T, mem_union_left _ hT, mem_Ico.mpr ⟨h1, h2⟩⟩)
  by_cases hiS : i ∈ S
  · rcases lt_or_ge (σ i) (s - ε / 2) with hσL | hσL
    · have hiL := hLclass i hiQ hiS hσL
      by_cases hxd : dL i ≤ x
      · refine mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_union_right _ ?_)))))
        exact mem_biUnion.mpr ⟨i, hiL, mem_Ico.mpr ⟨hxd, hx2⟩⟩
      push Not at hxd
      by_cases hgen : ∃ y < dL i, f y - s * y ≤ f (dL i) - s * dL i
      · have hq := hLchoice i hiL hgen
        obtain ⟨T, hT, hqT⟩ := h𝒯cov _ hq
        have hB := (hBf i hiL hgen).1
        exact hcovT T hT (by omega) (by omega)
      · refine mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_range.mpr ?_)))
        push Not at hgen
        have h0 := hgen 0 (by have := (hdLgt i hiL).1; omega)
        rw [hf0] at h0
        simp only [CharP.cast_eq_zero, mul_zero, sub_zero] at h0
        have hdm : dL i ≤ m := ((hdL i hiQ).2.1).trans (hpm' _ (by omega))
        have hl := hlow (dL i) hdm
        exact rw_initial_uncovered hst hxd hl h0
    · rcases le_or_gt (σ i) (u + ε / 2) with hσH | hσH
      · -- a flat piece
        have hiM := hMclass i hiQ hiS hσL hσH
        have hb := hab' i hiQ
        by_cases hxa : x < a' i
        · have hxs : x < supL i := by simp only [ha'] at hxa; omega
          rw [hsupL] at hxs
          obtain ⟨T, hT, hxT⟩ := Finset.lt_sup_iff.mp hxs
          rw [mem_filter] at hT
          exact hcovT T hT.1 (by omega) hxT
        by_cases hxb : b' i ≤ x
        · have hxs : p (i + 1) - x ≤ rightTentDepth i := by simp only [hb'] at hxb; omega
          rw [hRightTentDepth] at hxs
          obtain ⟨T, hT, hxT⟩ := (Finset.le_sup_iff (show ⊥ < p (i + 1) - x by
            show 0 < p (i + 1) - x; omega)).mp hxs
          rw [mem_filter] at hT
          exact hcovT T hT.1 (by omega) (by omega)
        push Not at hxa hxb
        by_cases hlong : ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i
        · refine mem_union_left _ (mem_biUnion.mpr ⟨(a' i, b' i), mem_union_right _ ?_,
            mem_Ico.mpr ⟨hxa, hxb⟩⟩)
          rw [hAb, mem_image]
          exact ⟨i, hLong i hiM hlong, rfl⟩
        · refine mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ?_)))
          exact mem_biUnion.mpr ⟨i, hShort i hiM hlong,
            mem_Ico.mpr ⟨hxa, hxb⟩⟩
      · -- a steep increasing piece
        have hiH := hHclass i hiQ hiS hσH
        by_cases hxc : x < cH i
        · refine mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_union_right _ ?_))))
          exact mem_biUnion.mpr ⟨i, hiH, mem_Ico.mpr ⟨hx1, hxc⟩⟩
        push Not at hxc
        by_cases hgen : ∃ y, cH i < y ∧ y ≤ m ∧ f y - u * y ≤ f (cH i) - u * cH i
        · have hq := hHchoice i hiH hgen
          obtain ⟨T, hT, hqT⟩ := h𝒯cov _ hq
          have hE := (hEf i hiH hgen).1
          exact hcovT T hT (by omega) (by omega)
        · refine mem_union_right _ (mem_union_right _ (mem_Ico.mpr ⟨?_, hxm⟩))
          push Not at hgen
          have hcm : cH i < m := lt_of_lt_of_le (hcHlt i hiH).1 (hpm' _ (by omega))
          have h0 := hgen m hcm le_rfl
          have hl := hlow (cH i) hcm.le
          exact rw_terminal_uncovered htu hxc hl hup h0
  · refine mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_left _ ?_)))))
    exact mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_range.mpr hiQ, hiS⟩, mem_Ico.mpr ⟨hx1, hx2⟩⟩

/-- Ren–Wang Proposition 6.4: the discarded lengths are bounded by the prescribed error. -/
private theorem rw_partition_covered_length
    (s t u ε η : ℝ) (m Q : ℕ) (p : ℕ → ℕ) (σ f : ℕ → ℝ) (S Lset Hset Mset Mshort : Finset ℕ)
    (dL cH a' b' : ℕ → ℕ) (𝒯 Ab : Finset (ℕ × ℕ)) (hst : s < t) (htu : t < u) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 ≤ η) (hp0 : p 0 = 0) (hpQ : p Q = m) (hplt : ∀ i < Q, p i < p (i + 1))
    (hbad : ∑ i ∈ range Q \ S, ((p (i + 1) : ℝ) - p i) ≤ ε ^ 2 / 64 * m)
    (hlenpos : ∀ i < Q, (0 : ℝ) < (p (i + 1) : ℝ) - p i)
    (hmemL : ∀ i ∈ Lset, i < Q ∧ i ∈ S ∧ σ i < s - ε / 2)
    (hmemH : ∀ i ∈ Hset, i < Q ∧ i ∈ S ∧ u + ε / 2 < σ i)
    (hmemM : ∀ i ∈ Mset, i < Q ∧ i ∈ S ∧ s - ε / 2 ≤ σ i ∧ σ i ≤ u + ε / 2)
    (hdL : ∀ i, i < Q → p i ≤ dL i ∧ dL i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (dL i) - s * dL i ≤ f y - s * y) ∧ ∀ y, p i ≤ y → y < dL i → f (dL i) - s * dL i < f y - s * y)
    (hcH : ∀ i, i < Q → p i ≤ cH i ∧ cH i ≤ p (i + 1) ∧ (∀ y, p i ≤ y → y ≤ p (i + 1) → f (cH i) - u * cH i ≤ f y - u * y) ∧ ∀ y, cH i < y → y ≤ p (i + 1) → f (cH i) - u * cH i < f y - u * y)
    (hLtail : ∀ i ∈ Lset, ((p (i + 1) : ℝ) - dL i) ≤ ε / 32 * ((p (i + 1) : ℝ) - p i))
    (hHhead : ∀ i ∈ Hset, ((cH i : ℝ) - p i) ≤ ε / 32 * ((p (i + 1) : ℝ) - p i))
    (hab' : ∀ i < Q, p i ≤ a' i ∧ a' i ≤ b' i ∧ b' i ≤ p (i + 1))
    (hMshortmem : ∀ i ∈ Mshort, i ∈ Mset ∧ ¬ (ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i))
    (hcov : range m ⊆ ((𝒯 ∪ Ab).biUnion (fun I => Ico I.1 I.2)) ∪ (((range Q \ S).biUnion (fun i => Ico (p i) (p (i + 1)))) ∪ (Lset.biUnion (fun i => Ico (dL i) (p (i + 1)))) ∪ (Hset.biUnion (fun i => Ico (p i) (cH i))) ∪ (Mshort.biUnion (fun i => Ico (a' i) (b' i))) ∪ range ⌈η * m / (t - s)⌉₊ ∪ Ico (m - ⌈2 * η * m / (u - t)⌉₊) m)) :
    (1 - ε / 2 - (1 / (t - s) + 2 / (u - t)) * η) * m - 2 ≤ (((𝒯 ∪ Ab).biUnion (fun I => Ico I.1 I.2)).card : ℝ) := by
  classical
  set Cov := (𝒯 ∪ Ab).biUnion (fun I => Ico I.1 I.2) with hCov
  set KL := ⌈η * m / (t - s)⌉₊ with hKL
  set KH := ⌈2 * η * m / (u - t)⌉₊ with hKH
  set Lbad := (range Q \ S).biUnion (fun i => Ico (p i) (p (i + 1))) with hLbad
  set LtL := Lset.biUnion (fun i => Ico (dL i) (p (i + 1))) with hLtL
  set LtH := Hset.biUnion (fun i => Ico (p i) (cH i)) with hLtH
  set LM := Mshort.biUnion (fun i => Ico (a' i) (b' i)) with hLM
  change range m ⊆ Cov ∪ (Lbad ∪ LtL ∪ LtH ∪ LM ∪ range KL ∪ Ico (m - KH) m) at hcov
  change (1 - ε / 2 - (1 / (t - s) + 2 / (u - t)) * η) * m - 2 ≤ (Cov.card : ℝ)
  have hcard := card_le_card hcov
  rw [card_range] at hcard
  have hcu := (card_union_le Cov (Lbad ∪ LtL ∪ LtH ∪ LM ∪ range KL ∪ Ico (m - KH) m))
  have hc1 := card_union_le (Lbad ∪ LtL ∪ LtH ∪ LM ∪ range KL) (Ico (m - KH) m)
  have hc2 := card_union_le (Lbad ∪ LtL ∪ LtH ∪ LM) (range KL)
  have hc3 := card_union_le (Lbad ∪ LtL ∪ LtH) LM
  have hc4 := card_union_le (Lbad ∪ LtL) LtH
  have hc5 := card_union_le Lbad LtL
  have hm : (m : ℝ) ≤ Cov.card + Lbad.card + LtL.card + LtH.card + LM.card + KL +
      (Ico (m - KH) m).card := by
    rw [card_range] at hc2
    have : m ≤ Cov.card + Lbad.card + LtL.card + LtH.card + LM.card + KL +
        (Ico (m - KH) m).card := by omega
    exact_mod_cast this
  have hbadc : (Lbad.card : ℝ) ≤ ε ^ 2 / 64 * m :=
    (rw_card_biUnion_Ico_le _ _ _ fun i hi =>
      (hplt i (mem_range.mp (mem_sdiff.mp hi).1)).le).trans hbad
  have hsumQ := rw_sum_pieces hp0 hpQ
  have hLtLc : (LtL.card : ℝ) ≤ ∑ i ∈ Lset, ε / 32 * ((p (i + 1) : ℝ) - p i) :=
    (rw_card_biUnion_Ico_le _ _ _ fun i hi => (hdL i (hmemL i hi).1).2.1).trans
      (sum_le_sum fun i hi => hLtail i hi)
  have hLtHc : (LtH.card : ℝ) ≤ ∑ i ∈ Hset, ε / 32 * ((p (i + 1) : ℝ) - p i) :=
    (rw_card_biUnion_Ico_le _ _ _ fun i hi => (hcH i (hmemH i hi).1).1).trans
      (sum_le_sum fun i hi => hHhead i hi)
  have hLMc : (LM.card : ℝ) ≤ ∑ i ∈ Mshort, ε / 4 * ((p (i + 1) : ℝ) - p i) := by
    refine (rw_card_biUnion_Ico_le _ _ _ fun i hi => ?_).trans (sum_le_sum fun i hi => ?_)
    · exact (hab' i (hmemM i (hMshortmem i hi).1).1).2.1
    · exact (not_le.mp (hMshortmem i hi).2).le
  have hnn : ∀ i ∈ range Q, (0 : ℝ) ≤ (p (i + 1) : ℝ) - p i := fun i hi =>
    (hlenpos i (mem_range.mp hi)).le
  have hLH : ∑ i ∈ Lset, ((p (i + 1) : ℝ) - p i) + ∑ i ∈ Hset, ((p (i + 1) : ℝ) - p i) ≤ m := by
    rw [← sum_union]
    · rw [← hsumQ]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hnn i hi
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_range.mpr (hmemL i hi).1
      · exact mem_range.mpr (hmemH i hi).1
    · rw [Finset.disjoint_left]
      intro i hiL hiH
      linarith [(hmemL i hiL).2.2, (hmemH i hiH).2.2]
  have hMs : ∑ i ∈ Mshort, ((p (i + 1) : ℝ) - p i) ≤ m := by
    rw [← hsumQ]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hnn i hi
    intro i hi
    exact mem_range.mpr (hmemM i (hMshortmem i hi).1).1
  rw [← mul_sum] at hLtLc hLtHc hLMc
  have hKLc : (KL : ℝ) ≤ η * m / (t - s) + 1 := by
    rw [hKL]
    exact (Nat.ceil_lt_add_one (by have : 0 < t - s := (by linarith); positivity)).le
  have hKHc : ((Ico (m - KH) m).card : ℝ) ≤ 2 * η * m / (u - t) + 1 := by
    rw [Nat.card_Ico]
    have : m - (m - KH) ≤ KH := by omega
    have h1 : ((m - (m - KH) : ℕ) : ℝ) ≤ KH := by exact_mod_cast this
    refine h1.trans ?_
    rw [hKH]
    exact (Nat.ceil_lt_add_one (by have : 0 < u - t := (by linarith); positivity)).le
  have hε2 : ε ^ 2 / 64 * (m : ℝ) ≤ ε / 64 * m := by
    have he : ε ^ 2 ≤ ε := by
      nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right he hm0]
  have hfrac : (1 / (t - s) + 2 / (u - t)) * η * (m : ℝ) =
      η * m / (t - s) + 2 * η * m / (u - t) := by ring
  have hLsum : ε / 32 * ∑ i ∈ Lset, ((p (i + 1) : ℝ) - p i) +
      ε / 32 * ∑ i ∈ Hset, ((p (i + 1) : ℝ) - p i) ≤ ε / 32 * m := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hLH (by positivity)
  have hMsum : ε / 4 * ∑ i ∈ Mshort, ((p (i + 1) : ℝ) - p i) ≤ ε / 4 * m :=
    mul_le_mul_of_nonneg_left hMs (by positivity)
  nlinarith only [hm, hbadc, hLtLc, hLtHc, hLMc, hKLc, hKHc, hε2, hfrac, hLsum, hMsum, mul_nonneg hε.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Ren–Wang Proposition 6.4 from a partition whose pieces have length `≥ lam` and whose good
pieces are `ε²/64`-linear. The selected disjoint tents and linear blocks have length at least
`ε * lam / 4` and total length at least `(1 - ε / 2 - (1 / (t - s) + 2 / (u - t)) * η) * m - 2`.
Steep pieces generate excursions only when the corresponding earlier or later tilted crossing
exists; otherwise their long portions are charged to the initial or terminal interval. The short
heads and tails and the short, possibly empty, middle remainders are accounted for separately. -/
theorem rw64_from_pieces {s t u ε η lam : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u) (hu : u ≤ 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) (hlam : 0 < lam) (hlamu : 4 ≤ (u - s) * lam)
    {m Q : ℕ} {f : ℕ → ℝ} {p : ℕ → ℕ} {S : Finset ℕ} (hf0 : f 0 = 0)
    (hinc : ∀ i < m, 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2)
    (hlow : ∀ i ≤ m, t * i - η * m ≤ f i) (hup : f m ≤ (t + η) * m)
    (hpm : Monotone p) (hp0 : p 0 = 0) (hpQ : p Q = m)
    (hplen : ∀ i < Q, lam ≤ ((p (i + 1) : ℝ) - p i))
    (hlin : ∀ i ∈ S, OSEpsLinear f (ε ^ 2 / 64) (p i) (p (i + 1)))
    (hbad : ∑ i ∈ range Q \ S, ((p (i + 1) : ℝ) - p i) ≤ ε ^ 2 / 64 * m) :
    ∃ Bl : Finset (ℕ × ℕ), (∀ I ∈ Bl, I.2 ≤ m ∧ ε * lam / 4 ≤ (I.2 : ℝ) - I.1 ∧
          (RWTent f s u I.1 I.2 ∨ RWLinBlock f s u ε I.1 I.2)) ∧
        (∀ I ∈ Bl, ∀ J ∈ Bl, I ≠ J → RWIvDisj I J) ∧
        (1 - ε / 2 - (1 / (t - s) + 2 / (u - t)) * η) * m - 2 ≤ ∑ I ∈ Bl, ((I.2 : ℝ) - I.1) := by
  classical
  have hsu : s ≤ u := by linarith
  have hplt : ∀ i < Q, p i < p (i + 1) := fun i hi => by
    have h1 := hplen i hi
    have : (p i : ℝ) < p (i + 1) := by linarith
    exact_mod_cast this
  have hpm' : ∀ i ≤ Q, p i ≤ m := fun i hi => hpQ ▸ hpm hi
  have hpdisj : ∀ i j, i < Q → j < Q → i ≠ j → p (i + 1) ≤ p j ∨ p (j + 1) ≤ p i := by
    intro i j _ _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hpm (show i + 1 ≤ j by omega))
    · exact Or.inr (hpm (show j + 1 ≤ i by omega))
  set σ : ℕ → ℝ := fun i => (f (p (i + 1)) - f (p i)) / ((p (i + 1) : ℝ) - p i) with hσdef
  have hσ : ∀ i < Q, σ i * ((p (i + 1) : ℝ) - p i) = f (p (i + 1)) - f (p i) := fun i hi => by
    have : (0 : ℝ) < (p (i + 1) : ℝ) - p i := by linarith [hplen i hi]
    simp only [hσdef]; field_simp
  have hdev : ∀ i ∈ S, ∀ x, p i ≤ x → x ≤ p (i + 1) →
      |f x - f (p i) - σ i * ((x : ℝ) - p i)| ≤ ε ^ 2 / 64 * ((p (i + 1) : ℝ) - p i) :=
    fun i hi x h1 h2 => hlin i hi x h1 h2
  set Lset := (range Q).filter (fun i => i ∈ S ∧ σ i < s - ε / 2) with hLset
  set Hset := (range Q).filter (fun i => i ∈ S ∧ u + ε / 2 < σ i) with hHset
  set Mset := (range Q).filter (fun i => i ∈ S ∧ s - ε / 2 ≤ σ i ∧ σ i ≤ u + ε / 2) with hMset
  have hmemL : ∀ i ∈ Lset, i < Q ∧ i ∈ S ∧ σ i < s - ε / 2 := fun i hi => by
    rw [hLset, mem_filter, mem_range] at hi; exact ⟨hi.1, hi.2⟩
  have hmemH : ∀ i ∈ Hset, i < Q ∧ i ∈ S ∧ u + ε / 2 < σ i := fun i hi => by
    rw [hHset, mem_filter, mem_range] at hi; exact ⟨hi.1, hi.2⟩
  have hmemM : ∀ i ∈ Mset, i < Q ∧ i ∈ S ∧ s - ε / 2 ≤ σ i ∧ σ i ≤ u + ε / 2 := fun i hi => by
    rw [hMset, mem_filter, mem_range] at hi; exact ⟨hi.1, hi.2⟩
  -- leftmost minimizers of `f - s x` and rightmost minimizers of `f - u x` on the pieces
  have hdL : ∀ i, ∃ d, (i < Q → p i ≤ d ∧ d ≤ p (i + 1) ∧
      (∀ y, p i ≤ y → y ≤ p (i + 1) → f d - s * d ≤ f y - s * y) ∧
      ∀ y, p i ≤ y → y < d → f d - s * d < f y - s * y) := by
    intro i
    by_cases hi : i < Q
    · obtain ⟨d, h1, h2, h3, h4⟩ := rw_left_min (fun x => f x - s * x) (hplt i hi).le
      exact ⟨d, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose dL hdL using hdL
  have hcH : ∀ i, ∃ c, (i < Q → p i ≤ c ∧ c ≤ p (i + 1) ∧
      (∀ y, p i ≤ y → y ≤ p (i + 1) → f c - u * c ≤ f y - u * y) ∧
      ∀ y, c < y → y ≤ p (i + 1) → f c - u * c < f y - u * y) := by
    intro i
    by_cases hi : i < Q
    · obtain ⟨c, h1, h2, h3, h4⟩ := rw_right_min (fun x => f x - u * x) (hplt i hi).le
      exact ⟨c, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose cH hcH using hcH
  -- the short tails and heads cost at most a fraction `ε/32` of each steep piece;
  -- the long portions are covered by excursions when crossings exist, or charged at the endpoints.
  have hLtail := rw_low_piece_tail s ε Q f p σ S Lset dL hε hplt hσ hdev hmemL hdL
  have hHhead := rw_high_piece_head u ε Q f p σ S Hset cH hε hplt hdev hmemH hcH
  have hlenpos : ∀ i < Q, (0 : ℝ) < (p (i + 1) : ℝ) - p i := fun i hi => by linarith [hplen i hi]
  have hdLgt := rw_low_piece_length s ε lam Q p σ S Lset dL hε1 hlam hmemL hplen hlenpos hLtail
  have hcHlt := rw_high_piece_length u ε lam Q p σ S Hset cH hε1 hlam hmemH hplen hlenpos hHhead
  -- the excursions
  have hBf := rw_low_excursion_choice s ε Q f p σ S Lset dL hmemL hdL
  choose Bf hBf using hBf
  have hEf := rw_high_excursion_choice u ε m Q f p σ S Hset cH hmemH hcH
  choose Ef hEf using hEf
  set Lg := Lset.filter (fun i => ∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) with hLg
  set Hg := Hset.filter (fun i => ∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i)
    with hHg
  set Ls := Lg.image (fun i => (Bf i, dL i)) with hLs
  set Hs := Hg.image (fun i => (cH i, Ef i)) with hHs
  have hLsmem : ∀ q ∈ Ls, ∃ i ∈ Lset, (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) ∧
      q = (Bf i, dL i) := by
    intro q hq
    rw [hLs, mem_image] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    rw [hLg, mem_filter] at hi
    exact ⟨i, hi.1, hi.2, rfl⟩
  have hHsmem : ∀ q ∈ Hs, ∃ i ∈ Hset,
      (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) ∧ q = (cH i, Ef i) := by
    intro q hq
    rw [hHs, mem_image] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    rw [hHg, mem_filter] at hi
    exact ⟨i, hi.1, hi.2, rfl⟩
  have hhalf : 2 ≤ (u - s) * (lam / 2) := by nlinarith
  have hLprop := rw_low_excursion_bounds s u ε lam m Q f p σ S Lset dL Bf Ls hsu hhalf hpm' hmemL hdL hdLgt hBf hLsmem
  have hHprop := rw_high_excursion_bounds s u lam m f p Hset cH Ef Hs hsu hhalf hcHlt hEf hHsmem
  obtain ⟨𝒯, h𝒯, h𝒯disj, h𝒯cov⟩ := rw64_tents hs hsu hu hinc Hs Ls
    (fun q hq => ⟨(hHprop q hq).1, (hHprop q hq).2.1, (hHprop q hq).2.2.1⟩)
    (fun q hq => ⟨(hLprop q hq).1, (hLprop q hq).2.1, (hLprop q hq).2.2.1⟩)
  -- every tent contains a cell of a steep piece
  have hTcell := rw_tent_steep_cell s u ε lam m Q f p σ S Lset Hset Mset dL cH Bf Ef Ls Hs 𝒯 hmemL hmemH hmemM hplt hdLgt hcHlt hcH hBf
    (fun i hi hx => (hEf i hi hx).1) hLsmem hHsmem h𝒯
  -- the remainders of the flat pieces
  set supL : ℕ → ℕ := fun i => (𝒯.filter (fun T => T.1 ≤ p i ∧ p i < T.2)).sup Prod.snd with hsupL
  set rightTentDepth : ℕ → ℕ := fun i =>
    (𝒯.filter (fun T => T.1 < p (i + 1) ∧ p (i + 1) ≤ T.2)).sup (fun T => p (i + 1) - T.1)
    with hRightTentDepth
  set a' : ℕ → ℕ := fun i => min (p (i + 1)) (max (p i) (supL i)) with ha'
  set b' : ℕ → ℕ := fun i => max (a' i) (p (i + 1) - rightTentDepth i) with hb'
  have hab' : ∀ i < Q, p i ≤ a' i ∧ a' i ≤ b' i ∧ b' i ≤ p (i + 1) := by
    intro i hi
    have := hplt i hi
    simp only [ha', hb']
    omega
  set Mlong := Mset.filter (fun i => ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i)
    with hMlong
  set Mshort := Mset.filter (fun i => ¬ (ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i))
    with hMshort
  set Ab := Mlong.image (fun i => (a' i, b' i)) with hAb
  have hMlongmem : ∀ i ∈ Mlong, i ∈ Mset ∧ ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i :=
    fun i hi => by rw [hMlong, mem_filter] at hi; exact hi
  have hMlonglt : ∀ i ∈ Mlong, a' i < b' i := by
    intro i hi
    have h1 := (hMlongmem i hi).2
    have h2 := hlenpos i (hmemM i (hMlongmem i hi).1).1
    have : (a' i : ℝ) < b' i := by nlinarith
    exact_mod_cast this
  have hAT := rw_middle_remainder_disjoint Q p Mset Mlong 𝒯 supL rightTentDepth a' b' ε s u σ S hpdisj hTcell hmemM hMlongmem hMlonglt hab' hsupL hRightTentDepth ha' hb'
  have hAbmem : ∀ I ∈ Ab, ∃ i ∈ Mlong, I = (a' i, b' i) := by
    intro I hI
    rw [hAb, mem_image] at hI
    obtain ⟨i, hi, rfl⟩ := hI
    exact ⟨i, hi, rfl⟩
  have hdisjAll := rw_selected_blocks_disjoint Q p a' b' ε s u σ S Mset Mlong 𝒯 Ab hpdisj hab' hmemM hMlongmem hAT hAbmem h𝒯disj
  have hblockprops := rw_selected_block_properties s u ε lam m Q f p σ S Mset Mlong a' b' 𝒯 Hs Ls Ab hε hε1 hlam hplt hpm' hplen hlin hdev hlenpos hmemM hab' hMlongmem hMlonglt hAbmem h𝒯 hHprop hLprop
  refine ⟨𝒯 ∪ Ab, hblockprops, hdisjAll, ?_⟩
  have hleAll : ∀ I ∈ 𝒯 ∪ Ab, I.1 ≤ I.2 := by
    intro I hI
    rcases mem_union.mp hI with hI | hI
    · exact (h𝒯 I hI).1.1.le
    · obtain ⟨i, hi, rfl⟩ := hAbmem I hI
      exact (hMlonglt i hi).le
  rw [rw_sum_len_eq_card _ hleAll hdisjAll]
  have hLclass : ∀ i < Q, i ∈ S → σ i < s - ε / 2 → i ∈ Lset := by
    intro i hi hiS hiσ
    rw [hLset, mem_filter, mem_range]
    exact ⟨hi, hiS, hiσ⟩
  have hHclass : ∀ i < Q, i ∈ S → u + ε / 2 < σ i → i ∈ Hset := by
    intro i hi hiS hiσ
    rw [hHset, mem_filter, mem_range]
    exact ⟨hi, hiS, hiσ⟩
  have hMclass : ∀ i < Q, i ∈ S → s - ε / 2 ≤ σ i → σ i ≤ u + ε / 2 → i ∈ Mset := by
    intro i hi hiS hl hr
    rw [hMset, mem_filter, mem_range]
    exact ⟨hi, hiS, hl, hr⟩
  have hLchoice : ∀ i ∈ Lset, (∃ x < dL i, f x - s * x ≤ f (dL i) - s * dL i) → (Bf i, dL i) ∈ Hs ∪ Ls := by
    intro i hi hx
    refine mem_union_right _ ?_
    rw [hLs, mem_image]
    exact ⟨i, by rw [hLg, mem_filter]; exact ⟨hi, hx⟩, rfl⟩
  have hHchoice : ∀ i ∈ Hset, (∃ x, cH i < x ∧ x ≤ m ∧ f x - u * x ≤ f (cH i) - u * cH i) → (cH i, Ef i) ∈ Hs ∪ Ls := by
    intro i hi hx
    refine mem_union_left _ ?_
    rw [hHs, mem_image]
    exact ⟨i, by rw [hHg, mem_filter]; exact ⟨hi, hx⟩, rfl⟩
  have hLong : ∀ i ∈ Mset, ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i → i ∈ Mlong := by
    intro i hi hl
    rw [hMlong, mem_filter]
    exact ⟨hi, hl⟩
  have hShort : ∀ i ∈ Mset, ¬ (ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i) → i ∈ Mshort := by
    intro i hi hl
    rw [hMshort, mem_filter]
    exact ⟨hi, hl⟩
  have hMshortmem : ∀ i ∈ Mshort, i ∈ Mset ∧ ¬ (ε / 4 * ((p (i + 1) : ℝ) - p i) ≤ (b' i : ℝ) - a' i) := by
    intro i hi
    rw [hMshort, mem_filter] at hi
    exact hi
  have hcov := rw_partition_cells_cover s t u ε η lam m Q f p σ S Lset Hset Mset Mlong Mshort dL cH Bf Ef Ls Hs 𝒯 Ab supL rightTentDepth a' b' hst htu hf0 hlow hup hp0 hpQ hpm' hdL hdLgt hcHlt hBf hEf h𝒯cov hab' hsupL hRightTentDepth ha' hb' hAb hLclass hHclass hMclass hLchoice hHchoice hLong hShort
  exact rw_partition_covered_length s t u ε η m Q p σ f S Lset Hset Mset Mshort dL cH a' b' 𝒯 Ab hst htu hε hε1 hη hp0 hpQ hplt hbad hlenpos hmemL hmemH hmemM hdL hcH hLtail hHhead hab' hMshortmem hcov

/-- **Ren–Wang, Proposition 6.4 (discrete branching-function version).**
For `0 ≤ s < t < u ≤ 2` and `0 < ε ≤ 1` there are `τ > 0` and `m₀ : ℕ`, depending only
on `s, t, u, ε`, such that for every natural `m ≥ m₀`, every `η ≥ 0`, and every branching
function `f` on `{0, …, m}` with `f 0 = 0`, increments in `[0, 2]`,
`f i ≥ t i - η m` for `i ≤ m` and `f m ≤ (t + η) m`, there are blocks with integer
endpoints and disjoint interiors, each of length `≥ τ m`, each either `RWLinBlock`
(ε-linear with chord slope in `[s - ε, u + ε]`) or `RWTent` (chord slope in `[s, u]`
and the no-error form of (27)). Their total length is at least
`(1 - ε - (1/(t - s) + 2/(u - t)) * η) * m`. -/
theorem rw_prop_64 {s t u ε : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u) (hu : u ≤ 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ f : ℕ → ℝ, f 0 = 0 →
      (∀ i < m, 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2) → ∀ η : ℝ, 0 ≤ η →
      (∀ i ≤ m, t * i - η * m ≤ f i) → f m ≤ (t + η) * m →
      ∃ Bl : Finset (ℕ × ℕ), (∀ I ∈ Bl, I.2 ≤ m ∧ τ * m ≤ (I.2 : ℝ) - I.1 ∧
          (RWTent f s u I.1 I.2 ∨ RWLinBlock f s u ε I.1 I.2)) ∧
        (∀ I ∈ Bl, ∀ J ∈ Bl, I ≠ J → RWIvDisj I J) ∧
        (1 - ε - (1 / (t - s) + 2 / (u - t)) * η) * m ≤ ∑ I ∈ Bl, ((I.2 : ℝ) - I.1) := by
  obtain ⟨τ₀, hτ₀, m₀, hm₀⟩ := os_rademacher (ε := ε ^ 2 / 64) (L := 2) (by positivity) (by norm_num)
  have husp : 0 < u - s := by linarith
  refine ⟨ε * τ₀ / 4, by positivity, max m₀ (⌈4 / ((u - s) * τ₀)⌉₊ + ⌈4 / ε⌉₊),
    fun m hm f hf0 hinc η hη hlow hup => ?_⟩
  have hm0 : m₀ ≤ m := le_of_max_le_left hm
  have hm1 : ⌈4 / ((u - s) * τ₀)⌉₊ + ⌈4 / ε⌉₊ ≤ m := le_of_max_le_right hm
  have hmA : 4 / ((u - s) * τ₀) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ _).trans hm1)
  have hmB : 4 / ε ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hm1)
  have hA : 4 ≤ (u - s) * (τ₀ * m) := by
    rw [div_le_iff₀ (by positivity)] at hmA; linarith
  have hB : 2 ≤ ε / 2 * m := by
    rw [div_le_iff₀ hε] at hmB; linarith
  have hmpos : (0 : ℝ) < m :=
    (div_pos (by norm_num : (0 : ℝ) < 4) hε).trans_le hmB
  have hLip : ∀ i < m, |f (i + 1) - f i| ≤ 2 := fun i hi =>
    abs_le.mpr ⟨by linarith [(hinc i hi).1], (hinc i hi).2⟩
  obtain ⟨Q, p, S, hpm, hp0, hpQ, hplen, -, hlin, hbad⟩ := hm₀ m hm0 f hLip
  obtain ⟨Bl, h1, h2, h3⟩ := rw64_from_pieces hs hst htu hu hε hε1 hη (mul_pos hτ₀ hmpos) hA hf0 hinc
    hlow hup hpm hp0 hpQ hplen hlin hbad
  refine ⟨Bl, fun I hI => ⟨(h1 I hI).1, ?_, (h1 I hI).2.2⟩, h2, by linarith⟩
  have := (h1 I hI).2.1
  have he : ε * (τ₀ * m) / 4 = ε * τ₀ / 4 * m := by ring
  linarith

end

end Kolmogorov.PointToSet
