/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialDimensionMin
import EffectiveDimension.Line.CompetingLines

/-!
# Window estimates and elimination of the intermediate exponent

Csörnyei–Stull, *Improved bounds for radial projections in the plane*,
proof of Theorem 1.3, equations (16)–(23).

The statement is purely about real sequences. For a pin `x`, a target `y`
and the line `ℓ` joining them, read

* `KL m = K^A_m(ℓ)`, `KLx m = K^A_m(ℓ | x)`, `KLy m n = K^A_{m,n}(ℓ | y)`,
* `KLJ n = K^J_n(ℓ)` for the oracle `J` of the pin,

and let `a = t_x`, `b = t_y` and `u` a lower-limit value of `KLJ n / n`.
The hypotheses are the two line-information inequalities (LI1), (LI2),
Theorem 3.5 at the pin and Theorem 3.7 at the target. The conclusion is
`min{b, (a+b)/2, 1} ≤ u`.

The window parameter of Theorem 3.7 is allowed to depend on the requested
error: whatever window it asks for, the lower bound from (LI1) and
Theorem 3.5 holds on it, because the logarithmic losses are paid at the
larger scale `n` and `m ≥ θ n`.
-/

namespace Kolmogorov.PointToSet

/-- Logarithmic loss at scale `k`. -/
noncomputable def windowLog (k : ℕ) : ℝ := Real.logb 2 ((k : ℝ) + 2)

theorem windowLog_nonneg (k : ℕ) : 0 ≤ windowLog k :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem windowLog_mono {m n : ℕ} (h : m ≤ n) : windowLog m ≤ windowLog n := by
  unfold windowLog
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  linarith

theorem phi_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : 0 < phi t s := by
  unfold phi
  exact lt_min ht (lt_min (by linarith) one_pos)

/-- The window lower bound for `K_{m,n}(ℓ | y)` from (LI1) and Theorem 3.5:
for every window fraction `θ > 0`, eventually `s₂ m ≤ KLy m n` for
`θ n ≤ m ≤ n`, where `s₂ = Φ(a,s) - 2ε`. Csörnyei–Stull, (18)–(19). -/
theorem window_lower_of_LI1
    (KL KLx : ℕ → ℝ) (KLy : ℕ → ℕ → ℝ) (c ε θ : ℝ) (hε : 0 < ε) (hθ : 0 < θ)
    (hLI1 : ∃ C : ℝ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
      KL m ≤ KLx m + KLy m n + C * (windowLog m + windowLog n) + C)
    (hT : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → KLx m + (c - ε) * m ≤ KL m) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n →
      (c - 2 * ε) * m ≤ KLy m n := by
  obtain ⟨C, N₁, h₁⟩ := hLI1
  obtain ⟨N₂, h₂⟩ := hT
  set C' := max C 0
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound (2 * C') (ε * θ) (by positivity)
  refine ⟨⌈((N₁ + N₂ : ℕ) : ℝ) / θ⌉₊ + R, ?_⟩
  intro n m hn hm hmn
  have hnR : R ≤ n := le_trans (Nat.le_add_left _ _) hn
  have hceil : ((N₁ + N₂ : ℕ) : ℝ) / θ ≤ n := by
    have h1 := Nat.le_ceil (((N₁ + N₂ : ℕ) : ℝ) / θ)
    have h2 : ((⌈((N₁ + N₂ : ℕ) : ℝ) / θ⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast le_trans (Nat.le_add_right _ _) hn
    linarith
  have hNm : ((N₁ + N₂ : ℕ) : ℝ) ≤ m := by
    have := (div_le_iff₀ hθ).mp hceil
    linarith
  have hN₁ : N₁ ≤ m := by
    have : ((N₁ : ℕ) : ℝ) ≤ m := by push_cast at hNm; linarith [Nat.cast_nonneg (α := ℝ) N₂]
    exact_mod_cast this
  have hN₂ : N₂ ≤ m := by
    have : ((N₂ : ℕ) : ℝ) ≤ m := by push_cast at hNm; linarith [Nat.cast_nonneg (α := ℝ) N₁]
    exact_mod_cast this
  have a₁ := h₁ m n hN₁ hmn
  have a₂ := h₂ m hN₂
  have hlog := hR n hnR
  have hLm := windowLog_mono hmn
  have hL0 := windowLog_nonneg m
  have hC'C : C ≤ C' := le_max_left _ _
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hloss : C * (windowLog m + windowLog n) + C ≤ ε * m := by
    have e1 : C * (windowLog m + windowLog n) ≤ C' * (windowLog m + windowLog n) :=
      mul_le_mul_of_nonneg_right hC'C (by linarith)
    have e2 : C' * (windowLog m + windowLog n) ≤ C' * (2 * windowLog n) :=
      mul_le_mul_of_nonneg_left (by linarith) hC'0
    have e3 : ε * (θ * n) ≤ ε * m := mul_le_mul_of_nonneg_left hm hε.le
    unfold windowLog at e1 e2 ⊢
    have : 2 * C' * Real.logb 2 ((n : ℝ) + 2) + 2 * C' ≤ ε * θ * n := hlog
    linarith only [e1, e2, e3, this, hC'C, hC'0]
  have hdist : (c - 2 * ε) * m = (c - ε) * m - ε * m := by ring
  linarith

/-- **Elimination of the intermediate exponent.** Csörnyei–Stull, proof of
Theorem 1.3, (16)–(23). -/
theorem radial_window_elimination
    (KL KLx KLJ : ℕ → ℝ) (KLy : ℕ → ℕ → ℝ) {a b u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hLI1 : ∃ C : ℝ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
      KL m ≤ KLx m + KLy m n + C * (windowLog m + windowLog n) + C)
    (hLI2 : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      KL n ≤ KLy n n + KLJ n + C * windowLog n + C)
    (hT35 : ∀ s : ℝ, 0 < s → s < u → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → KLx m + (phi a s - ε) * m ≤ KL m)
    (hT37 : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ((∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n → s * m ≤ KLy m n) →
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → KLy n n + (phi b s - ε) * n ≤ KL n))
    (hJ : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ KLJ n ≤ (u + ε) * n) :
    min b (min ((a + b) / 2) 1) ≤ u := by
  apply le_of_forall_pos_lt_add
  intro η hη
  set s := u - min (u / 2) (η / 4) with hs_def
  have hs0 : 0 < s := by
    have := min_le_left (u / 2) (η / 4); linarith
  have hsu : s < u := by
    have : 0 < min (u / 2) (η / 4) := lt_min (by linarith) (by linarith)
    linarith
  have hus : u - s ≤ η / 4 := by
    have := min_le_right (u / 2) (η / 4); linarith
  have hφ := phi_pos ha hs0
  set ε := min (η / 24) (phi a s / 4) with hε_def
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεη : ε ≤ η / 24 := min_le_left _ _
  have hεφ : ε ≤ phi a s / 4 := min_le_right _ _
  set s₂ := phi a s - 2 * ε
  have hs₂ : 0 < s₂ := by linarith
  obtain ⟨θ, hθ, -, himp⟩ := hT37 s₂ hs₂ ε hε
  obtain ⟨N₃, h₃⟩ := himp (window_lower_of_LI1 KL KLx KLy (phi a s) ε θ hε hθ hLI1
    (hT35 s hs0 hsu ε hε))
  obtain ⟨C₂, N₄, h₄⟩ := hLI2
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound (max C₂ 0) ε hε
  obtain ⟨n, hn, hnJ⟩ := hJ ε hε (N₃ + N₄ + R + 1)
  have a₃ := h₃ n (by omega)
  have a₄ := h₄ n (by omega)
  have aR := hR n (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL0 := windowLog_nonneg n
  have hloss : C₂ * windowLog n + C₂ ≤ ε * n := by
    have e1 : C₂ * windowLog n ≤ max C₂ 0 * windowLog n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hL0
    unfold windowLog at e1 ⊢
    linarith [le_max_left C₂ 0]
  have hkey : (phi b s₂ - 3 * ε - u) * n ≤ 0 := by nlinarith
  have hpb : phi b s₂ ≤ u + 3 * ε := by
    by_contra hc
    have : 0 < (phi b s₂ - 3 * ε - u) * n := mul_pos (by linarith) (by linarith)
    linarith
  have hfinal := phi_elimination (a := a) (b := b) (u := s) (v := s₂)
    (ε := (u - s) + 3 * ε) (by linarith) (by linarith) (by linarith)
  linarith

end Kolmogorov.PointToSet
