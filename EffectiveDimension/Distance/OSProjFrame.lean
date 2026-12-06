/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37
import EffectiveDimension.Geometry.OSSmallSubset
import EffectiveDimension.Geometry.RobustProjectionTheorem13

/-!
# Orponen–Shmerkin 2301.10199, §4.1–4.2: high multiplicity sets, cell form

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Definitions 3.3, 4.2, 4.4, 4.5, Theorem 4.7,
Terminology 4.13 and Remark 4.14 (text l. 714–722, 1094–1160, 1191–1222).

Everything lives on the grid of level-`n` cells (`δ = 2^{-n}`); a level-`a` cell `q` (`a ≤ n`) is the
ancestor `osAnc a n p` of a level-`n` cell `p`. Measures are weights `w ≥ 0` on finitely many level-`n`
cells `P`; the paper's continuous measure is the weight spread uniformly over each cell.

* `osWin n a P c j`: the level-`a` cells of `P` in the `ℓ∞`-window of radius `2^j` (in level-`a` units)
  around `c`; this replaces the disc `B(x, R)` with `R = 2^{j-a}` at scale `r = 2^{-a}`.
* `OSFrostW n t C P w` (Definition 3.3, `(δ, t, C)`-Frostman): the weight of every window is at most
  `C R^t`. `OSRegW n t C P` (Definition 4.2(ii)): every window holds at most `C (R/r)^t` level-`a`
  cells. Windows are not aligned with the dyadic grid, so both conditions are translation invariant.
* `osMult ω n a j λ P p` (Definition 4.4): the number of level-`a` cells of `P` in the window of
  radius `2^j` around `p` that lie within `ω` level-`a` units of the line through `p`'s level-`a` cell
  along the fibres of `π_λ(x, y) = x + λ y`. Directions are slopes `λ`, as in OS §4.10. The width `ω`
  replaces the neighbourhood `K^{(r)}`. Since moving a slope by `2^{-j}` (Theorem 4.21) and passing to a
  parent scale (Lemmas 4.40, 4.55) widen the neighbourhood, `Projection` carries the width as a
  parameter (the paper absorbs it into `K^{(r)}`).
* `osHigh ω n a j λ M P` (Definition 4.5): the cells `p ∈ P` with `osMult ≥ M`.
* `OSProjAt ω s σ t ε n` and `OSProjection ω s σ t` (Terminology 4.13, at width `ω`): for every `(δ, t, δ^{-ε})`-regular
  weight and every `(δ, s, δ^{-ε})`-set of slopes `E ⊆ [0, 1)`, some `λ ∈ E` gives the high
  multiplicity part of the unit cell `[0,1)²` weight at most `δ^ε`.
* `OSProjection.mono` (Remark 4.14) and `OSProjection.mono_width` (a wider neighbourhood is weaker).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The `ℓ∞`-window of radius `2^j` around `c`. -/
abbrev osInWin (c : ℤ × ℤ) (j : ℕ) (q : ℤ × ℤ) : Prop :=
  |q.1 - c.1| ≤ 2 ^ j ∧ |q.2 - c.2| ≤ 2 ^ j

/-- The level-`a` cells of `P` in the window of radius `2^j` around `c`. -/
def osWin (n a : ℕ) (P : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (j : ℕ) : Finset (ℤ × ℤ) :=
  (P.image (osAnc a n)).filter (osInWin c j)

/-- The weight of the cells of `P` whose level-`a` ancestor lies in the window. -/
def osWinMass (n a : ℕ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (c : ℤ × ℤ) (j : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => osInWin c j (osAnc a n p)), w p

/-- **Definition 3.3**, `(δ, t, C)`-Frostman weights (radius `R = 2^{j-a}`, `R ≥ 2^{-a} ≥ δ`). -/
def OSFrostW (n : ℕ) (t C : ℝ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) : Prop :=
  (∀ p, 0 ≤ w p) ∧ ∀ a, a ≤ n → ∀ (c : ℤ × ℤ) (j : ℕ),
    osWinMass n a P w c j ≤ C * (2 : ℝ) ^ (t * ((j : ℝ) - a))

/-- **Definition 4.2(ii)**: `|K ∩ B(x, R)|_r ≤ C (R/r)^t` for `δ ≤ r ≤ R`. -/
def OSRegW (n : ℕ) (t C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ a, a ≤ n → ∀ (c : ℤ × ℤ) (j : ℕ), ((osWin n a P c j).card : ℝ) ≤ C * (2 : ℝ) ^ (t * j)

/-- `q` lies within `ω` units of the fibre of `π_λ` through `c`. -/
abbrev osLineNbr (ω l : ℝ) (c q : ℤ × ℤ) : Prop :=
  |((q.1 - c.1 : ℤ) : ℝ) + l * ((q.2 - c.2 : ℤ) : ℝ)| ≤ ω

/-- **Definition 4.4**, the multiplicity `m_{K,λ}(p | [2^{-a}, 2^{j-a}])`. -/
def osMult (ω : ℝ) (n a j : ℕ) (l : ℝ) (P : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  ((osWin n a P (osAnc a n p) j).filter (osLineNbr ω l (osAnc a n p))).card

/-- **Definition 4.5**, the high multiplicity set `H_λ(K, M, [2^{-a}, 2^{j-a}])`. -/
def osHigh (ω : ℝ) (n a j : ℕ) (l M : ℝ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.filter fun p => M ≤ (osMult ω n a j l P p : ℝ)

/-- The weight of the cells of `S` in the unit cell `[0,1)²`. -/
def osUnitMass (n : ℕ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) : ℝ :=
  ∑ p ∈ S.filter (fun p => osAnc 0 n p = (0, 0)), w p

/-- **Theorem 4.7 / Terminology 4.13** at the scale `δ = 2^{-n}` with constant `ε`. -/
def OSProjAt (ω s σ t ε : ℝ) (n : ℕ) : Prop :=
  ∀ (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (E : Finset ℤ),
    OSFrostW n t ((2 : ℝ) ^ (ε * n)) P w → OSRegW n t ((2 : ℝ) ^ (ε * n)) P →
    (∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n) →
    IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E →
    ∃ k ∈ E, osUnitMass n (osHigh ω n n n (k * (2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (σ * n)) P) w ≤
      (2 : ℝ) ^ (-(ε * n))

/-- Slopes in `[0, 1)` are slopes in `[-1, 1)`. -/
theorem slope_range_wide {n : ℕ} {k : ℤ} (h : 0 ≤ k ∧ k < 2 ^ n) :
    -(2 : ℤ) ^ n ≤ k ∧ k + 1 ≤ 2 ^ n := by
  have : (0 : ℤ) < 2 ^ n := by positivity
  omega

/-- **Terminology 4.13**, `Projection(s, σ, t)` at width `ω`. -/
def OSProjection (ω s σ t : ℝ) : Prop :=
  ∃ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n → OSProjAt ω s σ t ε n

theorem osUnitMass_mono {n : ℕ} {S S' : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (h : S ⊆ S') : osUnitMass n S w ≤ osUnitMass n S' w :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun p _ _ => hw p

theorem osHigh_anti {ω : ℝ} {n a j : ℕ} {l M M' : ℝ} {P : Finset (ℤ × ℤ)} (h : M ≤ M') :
    osHigh ω n a j l M' P ⊆ osHigh ω n a j l M P :=
  monotone_filter_right _ fun _ _ hp => h.trans hp

/-- **Remark 4.14.** -/
theorem OSProjAt.mono {ω s σ σ' t ε : ℝ} {n : ℕ} (h : OSProjAt ω s σ t ε n) (hσ : σ ≤ σ') :
    OSProjAt ω s σ' t ε n := by
  intro P w E hF hR hE hEs
  obtain ⟨k, hk, hm⟩ := h P w E hF hR hE hEs
  refine ⟨k, hk, le_trans (osUnitMass_mono hF.1 (osHigh_anti ?_)) hm⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)

theorem OSProjection.mono {ω s σ σ' t : ℝ} (h : OSProjection ω s σ t) (hσ : σ ≤ σ') :
    OSProjection ω s σ' t := by
  obtain ⟨ε, hε, m₀, h⟩ := h
  exact ⟨ε, hε, m₀, fun n hn => (h n hn).mono hσ⟩

theorem osMult_mono_width {ω ω' : ℝ} (hω : ω ≤ ω') (n a j : ℕ) (l : ℝ) (P : Finset (ℤ × ℤ))
    (p : ℤ × ℤ) : osMult ω n a j l P p ≤ osMult ω' n a j l P p :=
  card_le_card (monotone_filter_right _ fun _ _ hq => le_trans hq hω)

theorem osHigh_mono_width {ω ω' : ℝ} (hω : ω ≤ ω') {n a j : ℕ} {l M : ℝ} {P : Finset (ℤ × ℤ)} :
    osHigh ω n a j l M P ⊆ osHigh ω' n a j l M P :=
  monotone_filter_right _ fun p _ hp => le_trans hp (by exact_mod_cast osMult_mono_width hω n a j l P p)

/-- A wider neighbourhood makes `Projection` weaker. -/
theorem OSProjAt.mono_width {ω ω' s σ t ε : ℝ} {n : ℕ} (h : OSProjAt ω' s σ t ε n) (hω : ω ≤ ω') :
    OSProjAt ω s σ t ε n := by
  intro P w E hF hR hE hEs
  obtain ⟨k, hk, hm⟩ := h P w E hF hR hE hEs
  exact ⟨k, hk, le_trans (osUnitMass_mono hF.1 (osHigh_mono_width hω)) hm⟩

theorem OSProjection.mono_width {ω ω' s σ t : ℝ} (h : OSProjection ω' s σ t) (hω : ω ≤ ω') :
    OSProjection ω s σ t := by
  obtain ⟨ε, hε, m₀, h⟩ := h
  exact ⟨ε, hε, m₀, fun n hn => (h n hn).mono_width hω⟩

/-! ### Basic estimates -/

theorem image_osAnc_self (n : ℕ) (P : Finset (ℤ × ℤ)) : P.image (osAnc n n) = P := by
  conv_rhs => rw [← image_id (s := P)]
  exact image_congr fun p _ => osAnc_self n p

theorem osWin_self_mem {n : ℕ} {P : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ P) (j : ℕ) :
    p ∈ P.filter (fun q => osInWin p j (osAnc n n q)) := by
  rw [mem_filter, osAnc_self]
  exact ⟨hp, by simp, by simp⟩

/-- A single cell has weight at most `C δ^t`. -/
theorem OSFrostW.le_single {n : ℕ} {t C : ℝ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (h : OSFrostW n t C P w) {p : ℤ × ℤ} (hp : p ∈ P) :
    w p ≤ C * (2 : ℝ) ^ (-(t * n)) := by
  have h1 := h.2 n le_rfl p 0
  have h2 : w p ≤ osWinMass n n P w p 0 :=
    single_le_sum (f := w) (fun q _ => h.1 q) (osWin_self_mem hp 0)
  refine h2.trans (h1.trans (le_of_eq ?_))
  congr 2; push_cast; ring

/-- The weight of a set of cells is at most its cardinality times `C δ^t`. -/
theorem OSFrostW.sum_le_card {n : ℕ} {t C : ℝ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (h : OSFrostW n t C P w) {G : Finset (ℤ × ℤ)} (hG : G ⊆ P) :
    ∑ p ∈ G, w p ≤ G.card * (C * (2 : ℝ) ^ (-(t * n))) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp => h.le_single (hG hp)

/-- Cells of the unit cell `[0,1)²` at level `n`. -/
theorem osAnc_zero_eq_zero_iff (n : ℕ) (p : ℤ × ℤ) :
    osAnc 0 n p = (0, 0) ↔ (0 ≤ p.1 ∧ p.1 < 2 ^ n) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ n) := by
  rw [osAnc_eq, Nat.sub_zero, Prod.ext_iff]
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · by_contra h; push Not at h
      have := Int.ediv_neg_of_neg_of_pos h hpos; omega
    · by_contra h; push Not at h
      have : (1 : ℤ) ≤ p.1 / 2 ^ n := (Int.le_ediv_iff_mul_le hpos).2 (by simpa using h)
      omega
    · by_contra h; push Not at h
      have := Int.ediv_neg_of_neg_of_pos h hpos; omega
    · by_contra h; push Not at h
      have : (1 : ℤ) ≤ p.2 / 2 ^ n := (Int.le_ediv_iff_mul_le hpos).2 (by simpa using h)
      omega
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨Int.ediv_eq_zero_of_lt h1 h2, Int.ediv_eq_zero_of_lt h3 h4⟩

end

end Kolmogorov.PointToSet
