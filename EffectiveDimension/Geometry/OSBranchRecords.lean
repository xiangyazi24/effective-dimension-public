/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSRademacher

/-!
# Orponen–Shmerkin, §8: suffix minima and records of a branching function

Tools for the decomposition of OS Lemma 8.5 / Proposition 8.1 (arXiv:2106.03338v3, text l. 1943–2120).
The printed proof of Lemma 8.5 merges intervals of slope `< s` with earlier ones until the chord slope
is exactly `s`. Here the merged blocks are described globally: with `g x = f x - s x`, a point `x` is a
*record* if `g x ≤ g y` for all `x ≤ y ≤ m`, and any block that starts at a record is `s`-superlinear
(with no error term). The increase of the suffix minimum `ĝ x = min_{x ≤ y ≤ m} g y` happens only at
records; this is the accounting that replaces OS (9.1)'s use of `s_f(c_j, d_j) = s`.

* `osSufMin g m x`: the suffix minimum; `osSufMin_le`, `osSufMin_attained`, `osSufMin_mono`.
* `osSufMin_sub_le_card`: on `[c, d]`, `ĝ d - ĝ c ≤ B · #{records in [c, d)}` when `g` has increments
  `≤ B`.
* `osSufMin_sub_le_low`: on an `ε`-linear piece of chord slope `σ ≤ t₁`, `ĝ d - ĝ c ≤ (t₁ - s + ε)|I|`.
* `os_eps_linear_sub`: a sub-interval of an `ε`-linear interval is `4ε|I|`-linear, with chord slope
  within `2ε|I| / |J|`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Suffix minimum `min_{x ≤ y ≤ m} g y` (equal to `g x` for `x ≥ m`). -/
def osSufMin (g : ℕ → ℝ) (m : ℕ) (x : ℕ) : ℝ :=
  if m ≤ x then g x else min (g x) (osSufMin g m (x + 1))
termination_by m - x

theorem osSufMin_of_le {g : ℕ → ℝ} {m x : ℕ} (h : m ≤ x) : osSufMin g m x = g x := by
  rw [osSufMin]; simp [h]

theorem osSufMin_of_lt {g : ℕ → ℝ} {m x : ℕ} (h : x < m) :
    osSufMin g m x = min (g x) (osSufMin g m (x + 1)) := by
  rw [osSufMin]; simp [not_le.mpr h]

theorem osSufMin_le_self (g : ℕ → ℝ) (m x : ℕ) : osSufMin g m x ≤ g x := by
  rcases le_or_gt m x with h | h
  · rw [osSufMin_of_le h]
  · rw [osSufMin_of_lt h]; exact min_le_left _ _

theorem osSufMin_step {g : ℕ → ℝ} {m x : ℕ} (h : x < m) :
    osSufMin g m x ≤ osSufMin g m (x + 1) := by
  rw [osSufMin_of_lt h]; exact min_le_right _ _

theorem osSufMin_mono {g : ℕ → ℝ} {m x y : ℕ} (hxy : x ≤ y) (hy : y ≤ m) :
    osSufMin g m x ≤ osSufMin g m y := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih => exact (ih (by omega)).trans (osSufMin_step (by omega))

theorem osSufMin_le {g : ℕ → ℝ} {m x y : ℕ} (hxy : x ≤ y) (hy : y ≤ m) :
    osSufMin g m x ≤ g y :=
  (osSufMin_mono hxy hy).trans (osSufMin_le_self g m y)

theorem osSufMin_attained (g : ℕ → ℝ) (m : ℕ) :
    ∀ k x, m - x = k → x ≤ m → ∃ y, x ≤ y ∧ y ≤ m ∧ osSufMin g m x = g y := by
  intro k
  induction k with
  | zero => intro x hk hx; exact ⟨x, le_rfl, hx, osSufMin_of_le (by omega)⟩
  | succ k ih =>
    intro x hk hx
    have hlt : x < m := by omega
    obtain ⟨y, hy1, hy2, hy3⟩ := ih (x + 1) (by omega) (by omega)
    rw [osSufMin_of_lt hlt]
    rcases le_total (g x) (osSufMin g m (x + 1)) with h | h
    · exact ⟨x, le_rfl, hx, min_eq_left h⟩
    · exact ⟨y, by omega, hy2, (min_eq_right h).trans hy3⟩

/-- `x` is a record of `g` on `[0, m]`. -/
def OSRecord (g : ℕ → ℝ) (m x : ℕ) : Prop := x ≤ m ∧ g x = osSufMin g m x

instance (g : ℕ → ℝ) (m x : ℕ) : Decidable (OSRecord g m x) := Classical.dec _

theorem OSRecord.le {g : ℕ → ℝ} {m x y : ℕ} (h : OSRecord g m x) (hxy : x ≤ y) (hy : y ≤ m) :
    g x ≤ g y := by
  rw [h.2]; exact osSufMin_le hxy hy

/-- The suffix minimum increases only at records, and there by at most the increment of `g`. -/
theorem osSufMin_succ_sub_le {g : ℕ → ℝ} {m x : ℕ} (hx : x < m) {B : ℝ}
    (hB : g (x + 1) - g x ≤ B) :
    osSufMin g m (x + 1) - osSufMin g m x ≤ if OSRecord g m x then B else 0 := by
  split_ifs with hr
  · have := osSufMin_le_self g m (x + 1)
    rw [← hr.2]; linarith
  · have hne : g x ≠ osSufMin g m x := fun h => hr ⟨hx.le, h⟩
    rw [osSufMin_of_lt hx] at hne ⊢
    rcases le_total (g x) (osSufMin g m (x + 1)) with h | h
    · exact absurd (min_eq_left h).symm hne
    · rw [min_eq_right h]; simp

theorem osSufMin_sub_le_card {g : ℕ → ℝ} {m c d : ℕ} (hcd : c ≤ d) (hdm : d ≤ m) {B : ℝ}
    (hB : ∀ x < m, g (x + 1) - g x ≤ B) :
    osSufMin g m d - osSufMin g m c ≤ B * ((Ico c d).filter (OSRecord g m)).card := by
  induction d, hcd using Nat.le_induction with
  | base => simp
  | succ d hcd ih =>
    have h1 := ih (by omega)
    have h2 := osSufMin_succ_sub_le (g := g) (show d < m by omega) (hB d (by omega))
    rw [Nat.Ico_succ_right_eq_insert_Ico hcd, filter_insert]
    split_ifs at h2 ⊢ with hr
    · rw [card_insert_of_notMem (by simp)]
      push_cast; linarith
    · linarith

theorem card_le_of_min_max {F : Finset ℕ} (hF : F.Nonempty) :
    F.card ≤ F.max' hF - F.min' hF + 1 := by
  have : F ⊆ Icc (F.min' hF) (F.max' hF) := fun x hx =>
    mem_Icc.mpr ⟨F.min'_le x hx, F.le_max' x hx⟩
  have := card_le_card this
  rw [Nat.card_Icc] at this
  omega

/-- On an `ε`-linear piece of chord slope `σ ≤ t₁` (with `s ≤ t₁`), the suffix minimum of
`g = f - s x` grows by at most `(t₁ - s + ε) |I|`. -/
theorem osSufMin_sub_le_low {f : ℕ → ℝ} {s t₁ ε : ℝ} {m c d : ℕ} (hcd : c < d) (hdm : d ≤ m)
    (hst : s ≤ t₁) (hlin : OSEpsLinear f ε c d)
    (hσ : (f d - f c) / ((d : ℝ) - c) ≤ t₁) :
    osSufMin (fun x => f x - s * x) m d - osSufMin (fun x => f x - s * x) m c ≤
      (t₁ - s + ε) * ((d : ℝ) - c) := by
  set g : ℕ → ℝ := fun x => f x - s * x
  have hcd' : (0 : ℝ) < (d : ℝ) - c := by
    have : (c : ℝ) < d := by exact_mod_cast hcd
    linarith
  obtain ⟨y, hy1, hy2, hy3⟩ := osSufMin_attained g m (m - c) c rfl (by omega)
  rcases le_or_gt y d with hyd | hyd
  · have hdle := osSufMin_le_self g m d
    rw [hy3]
    set σ := (f d - f c) / ((d : ℝ) - c)
    have hl := hlin y hy1 hyd
    rw [abs_le] at hl
    have hy1' : (c : ℝ) ≤ y := by exact_mod_cast hy1
    have hyd' : (y : ℝ) ≤ d := by exact_mod_cast hyd
    have hfd : f d = f c + σ * ((d : ℝ) - c) := by
      simp only [σ]; field_simp; ring
    have key : g d - g y ≤ (σ - s) * ((d : ℝ) - y) + ε * ((d : ℝ) - c) := by
      simp only [g]; nlinarith
    have hσs : (σ - s) * ((d : ℝ) - y) ≤ (t₁ - s) * ((d : ℝ) - c) := by
      have h1 : (σ - s) * ((d : ℝ) - y) ≤ (t₁ - s) * ((d : ℝ) - y) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : (t₁ - s) * ((d : ℝ) - y) ≤ (t₁ - s) * ((d : ℝ) - c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    nlinarith
  · have h1 : osSufMin g m d ≤ g y := osSufMin_le hyd.le hy2
    have h2 : osSufMin g m c ≤ osSufMin g m d := osSufMin_mono hcd.le hdm
    have hε : 0 ≤ ε := by
      have := hlin c le_rfl hcd.le
      simp at this
      by_contra hneg
      push Not at hneg
      nlinarith
    have : t₁ - s + ε ≥ 0 := by linarith
    nlinarith

/-- A sub-interval `[u, v]` of an `ε`-linear interval `[a, b]` is linear with error `4ε|I|`, and its
chord slope is within `2ε|I|/|J|` of the chord slope of `[a, b]`. -/
theorem os_eps_linear_sub {f : ℕ → ℝ} {ε : ℝ} {a b u v : ℕ} (hlin : OSEpsLinear f ε a b)
    (hab : a < b) (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    (∀ x, u ≤ x → x ≤ v →
      |f x - f u - (f v - f u) / ((v : ℝ) - u) * ((x : ℝ) - u)| ≤ 4 * ε * ((b : ℝ) - a)) ∧
    (f b - f a) / ((b : ℝ) - a) * ((v : ℝ) - u) - 2 * ε * ((b : ℝ) - a) ≤ f v - f u := by
  set σ := (f b - f a) / ((b : ℝ) - a)
  have hab' : (0 : ℝ) < (b : ℝ) - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  have huv' : (0 : ℝ) < (v : ℝ) - u := by
    have : (u : ℝ) < v := by exact_mod_cast huv
    linarith
  have hu := hlin u hau (by omega)
  have hv := hlin v (by omega) hvb
  set eu := f u - f a - σ * ((u : ℝ) - a)
  set ev := f v - f a - σ * ((v : ℝ) - a)
  have hfvu : f v - f u = σ * ((v : ℝ) - u) + (ev - eu) := by simp only [eu, ev]; ring
  refine ⟨fun x hx1 hx2 => ?_, ?_⟩
  · have hx := hlin x (by omega) (by omega)
    set ex := f x - f a - σ * ((x : ℝ) - a)
    have hx1' : (u : ℝ) ≤ x := by exact_mod_cast hx1
    have hx2' : (x : ℝ) ≤ v := by exact_mod_cast hx2
    have hr0 : 0 ≤ ((x : ℝ) - u) / ((v : ℝ) - u) := div_nonneg (by linarith) huv'.le
    have hr1 : ((x : ℝ) - u) / ((v : ℝ) - u) ≤ 1 := by
      rw [div_le_one huv']; linarith
    have hexp : f x - f u - (f v - f u) / ((v : ℝ) - u) * ((x : ℝ) - u) =
        (ex - eu) - (ev - eu) * (((x : ℝ) - u) / ((v : ℝ) - u)) := by
      rw [hfvu]; simp only [ex, eu]; field_simp; ring
    rw [hexp]
    have h1 : |(ev - eu) * (((x : ℝ) - u) / ((v : ℝ) - u))| ≤ |ev - eu| := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact mul_le_of_le_one_right (abs_nonneg _) hr1
    calc _ ≤ |ex - eu| + |(ev - eu) * (((x : ℝ) - u) / ((v : ℝ) - u))| := abs_sub _ _
      _ ≤ (|ex| + |eu|) + (|ev| + |eu|) := add_le_add (abs_sub _ _) (h1.trans (abs_sub _ _))
      _ ≤ 4 * ε * ((b : ℝ) - a) := by linarith
  · rw [hfvu]
    have := abs_sub ev eu
    have h2 : -(2 * ε * ((b : ℝ) - a)) ≤ ev - eu := by
      have := neg_abs_le (ev - eu); linarith
    linarith

/-- The elements of a finite set `E ⊆ [0, m]` containing `0` and `m`, listed in increasing order. -/
theorem os_finset_seq (E : Finset ℕ) (m : ℕ) (h0 : 0 ∈ E) (hm : m ∈ E) (hle : ∀ x ∈ E, x ≤ m) :
    ∃ (n : ℕ) (e : ℕ → ℕ), n + 1 = E.card ∧ e 0 = 0 ∧ e n = m ∧
      (∀ a b, a < b → b ≤ n → e a < e b) ∧
      (∀ j ≤ n, e j ∈ E) ∧ (∀ j < n, ∀ y ∈ E, e j < y → e (j + 1) ≤ y) ∧
      (∀ x ∈ E, ∃ j ≤ n, e j = x) := by
  have hpos : 0 < E.card := card_pos.mpr ⟨0, h0⟩
  set k := E.card with hk
  set F := E.orderEmbOfFin hk.symm with hF
  have hne : E.Nonempty := ⟨0, h0⟩
  refine ⟨k - 1, fun j => if h : j < k then F ⟨j, h⟩ else m, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hpos, ↓reduceDIte]
    rw [hF, orderEmbOfFin_zero hk.symm hpos]
    exact le_antisymm (min'_le _ _ h0) (Nat.zero_le _)
  · simp only [show k - 1 < k by omega, ↓reduceDIte]
    have := orderEmbOfFin_last hk.symm hpos
    rw [hF, this]
    exact le_antisymm (max'_le _ _ _ hle) (le_max' _ _ hm)
  · intro a b hab hb
    simp only [show a < k by omega, show b < k by omega, ↓reduceDIte]
    exact F.strictMono (Fin.mk_lt_mk.mpr hab)
  · intro j hj
    simp only [show j < k by omega, ↓reduceDIte]
    exact orderEmbOfFin_mem _ _ _
  · intro j hj y hy hjy
    have hyr : y ∈ Set.range F := by rw [hF, range_orderEmbOfFin]; exact hy
    obtain ⟨i, rfl⟩ := hyr
    simp only [show j < k by omega, show j + 1 < k by omega, ↓reduceDIte] at hjy ⊢
    have h1 : (⟨j, by omega⟩ : Fin k) < i := F.lt_iff_lt.mp hjy
    have h2 : (⟨j + 1, by omega⟩ : Fin k) ≤ i :=
      Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp h1)
    exact F.le_iff_le.mpr h2
  · intro x hx
    have hxr : x ∈ Set.range F := by rw [hF, range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := hxr
    exact ⟨i.1, by have := i.2; omega, by simp only [i.2, ↓reduceDIte]⟩

end

end Kolmogorov.PointToSet
