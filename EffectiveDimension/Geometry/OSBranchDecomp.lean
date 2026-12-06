/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchRecords
import EffectiveDimension.Geometry.OSProp75Block

/-!
# Orponen–Shmerkin, Lemma 8.5 and Proposition 8.1 (combinatorial part)

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Lemma 8.5 and the proof of Proposition 8.1
(text l. 1943–2085), for a branching function `f` on `{0, …, m}` with increments in `[0, 2]`,
`f 0 = 0` and `f i ≥ t i - ε m`.

The blocks are chosen as follows (see `OSBranchRecords` for the records of `g = f - s x`):
* *bad*: only `[0, r₀]`, `r₀` the first record; `(t - s) r₀ ≤ ε m`;
* *good*: for an `ε₁`-linear piece of Lemma 8.4 with chord slope `≥ t₁`, the interval from its first to
  its last record, kept when it has length `≥ ρ |piece|`;
* *normal*: every other block; it starts at a record, so `f x ≥ f a + s (x - a)` on it exactly.

`os_branch_core` gives this decomposition from the output of Lemma 8.4 together with the accounting
inequality `(t - s - ε) m ≤ 2ε₁ m + (t₁ - s + ε₁) m + 2 G + 2ρ m + 2Q` (`G` the total good length),
which comes from the telescoping of the suffix minimum of `g` over the pieces. Compared with OS, normal
blocks are `s`-superlinear without error and the slope bound of OS Lemma 8.5(b) is not needed.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

private theorem os_piece_growth_bound {s t₁ ε₁ ρ : ℝ} {m Q : ℕ}
    {f : ℕ → ℝ} {p : ℕ → ℕ} {S Hsel : Finset ℕ}
    {g h len σ : ℕ → ℝ} {Rec : ℕ → Finset ℕ} {u xs : ℕ → ℕ}
    (hst₁ : s ≤ t₁) (hρ : 0 < ρ) (hts1 : 0 ≤ t₁ - s + ε₁)
    (hg : g = fun x => f x - s * x)
    (hh : h = osSufMin g m)
    (hlen : len = fun i => (p (i + 1) : ℝ) - p i)
    (hRec : Rec = fun i => (Ico (p i) (p (i + 1))).filter (OSRecord g m))
    (hσ : σ = fun i => (f (p (i + 1)) - f (p i)) / len i)
    (hu : u = fun i => if h : (Rec i).Nonempty then (Rec i).min' h else 0)
    (hxs : xs = fun i => if h : (Rec i).Nonempty then (Rec i).max' h else 0)
    (hHsel : Hsel = (S.filter fun i => t₁ ≤ σ i).filter
      (fun i => (Rec i).Nonempty ∧ ρ * len i ≤ (xs i : ℝ) - u i))
    (hHsel_sub : ∀ i ∈ Hsel, i ∈ S ∧ t₁ ≤ σ i ∧ (Rec i).Nonempty ∧
      ρ * len i ≤ (xs i : ℝ) - u i)
    (hplen : ∀ i < Q, p i < p (i + 1))
    (hpm : Monotone p) (hpleQ : ∀ i, i ≤ Q → p i ≤ m)
    (hlenpos : ∀ i < Q, 0 < len i) (hginc : ∀ x < m, g (x + 1) - g x ≤ 2)
    (hu_lt : ∀ i ∈ Hsel, u i < xs i)
    (hlin : ∀ i ∈ S, OSEpsLinear f ε₁ (p i) (p (i + 1))) :
∀ i ∈ range Q, h (p (i + 1)) - h (p i) ≤
    ((if i ∈ S then 0 else 2 * len i) + (t₁ - s + ε₁) * len i +
      (if i ∈ Hsel then 2 * ((xs i : ℝ) - u i) else 0) + 2 * ρ * len i + 2) := by
  intro i hi
  have hiQ := mem_range.mp hi
  have hcd : p i ≤ p (i + 1) := hpm (by omega)
  have hdm := hpleQ (i + 1) (by omega)
  have hli := hlenpos i hiQ
  have hcard : h (p (i + 1)) - h (p i) ≤ 2 * ((Rec i).card : ℝ) :=
    by rw [hh, hRec]; exact osSufMin_sub_le_card hcd hdm hginc
  have hcardIco : ((Rec i).card : ℝ) ≤ len i := by
    have h1 : (Rec i).card ≤ (Ico (p i) (p (i + 1))).card := by rw [hRec]; exact card_filter_le _ _
    rw [Nat.card_Ico] at h1
    have h2 : (((p (i + 1) - p i : ℕ)) : ℝ) = len i := by
      simp only [hlen]; rw [Nat.cast_sub hcd]
    rw [← h2]; exact_mod_cast h1
  have hρl : 0 ≤ 2 * ρ * len i := mul_nonneg (mul_nonneg (by norm_num) hρ.le) hli.le
  have hsl : 0 ≤ (t₁ - s + ε₁) * len i := mul_nonneg hts1 hli.le
  have hsel_nonneg : 0 ≤ (if i ∈ Hsel then 2 * ((xs i : ℝ) - u i) else 0) := by
    split_ifs with hs
    · have : (u i : ℝ) < xs i := by exact_mod_cast hu_lt i hs
      linarith
    · exact le_rfl
  by_cases hiS : i ∈ S
  · simp only [hiS, ↓reduceIte]
    by_cases hσi : t₁ ≤ σ i
    · by_cases hne : (Rec i).Nonempty
      · have hc := card_le_of_min_max hne
        have hu' : u i = (Rec i).min' hne := by simp only [hu, hne, ↓reduceDIte]
        have hxs' : xs i = (Rec i).max' hne := by simp only [hxs, hne, ↓reduceDIte]
        have hux : u i ≤ xs i := by rw [hu', hxs']; exact min'_le_max' _ _
        have hc' : ((Rec i).card : ℝ) ≤ (xs i : ℝ) - u i + 1 := by
          rw [← hu', ← hxs'] at hc
          have : ((Rec i).card : ℝ) ≤ ((xs i - u i + 1 : ℕ) : ℝ) := by exact_mod_cast hc
          rw [Nat.cast_add, Nat.cast_sub hux] at this
          simpa using this
        by_cases hsel : i ∈ Hsel
        · simp only [hsel, ↓reduceIte]
          linarith
        · simp only [hsel, ↓reduceIte]
          have hnot : ¬ ρ * len i ≤ (xs i : ℝ) - u i := by
            intro hc2
            apply hsel
            rw [hHsel]
            exact (mem_filter.mpr ⟨mem_filter.mpr ⟨hiS, hσi⟩, hne, hc2⟩)
          push Not at hnot
          linarith
      · have : (Rec i).card = 0 := by
          rw [card_eq_zero]; exact not_nonempty_iff_eq_empty.mp hne
        rw [this] at hcard
        simp at hcard
        linarith
    · have hlowp := osSufMin_sub_le_low (f := f) (s := s) (t₁ := t₁) (ε := ε₁) (m := m)
        (hplen i hiQ) hdm hst₁ (hlin i hiS) (by rw [hσ, hlen] at hσi; exact le_of_lt (not_le.mp hσi))
      have hnsel : i ∉ Hsel := fun hs => hσi (hHsel_sub i hs).2.1
      simp only [hnsel, ↓reduceIte]
      have : h (p (i + 1)) - h (p i) ≤ (t₁ - s + ε₁) * len i := by rw [hh, hg, hlen]; exact hlowp
      linarith
  · have hnsel : i ∉ Hsel := fun hs => hiS (hHsel_sub i hs).1
    simp only [hiS, hnsel, ↓reduceIte]
    linarith

private theorem os_selected_length_le_good {m Q n r₀ : ℕ} {p u xs e : ℕ → ℕ}
    {Hsel E : Finset ℕ} {ty : ℕ → OSBlockType}
    (hE : E = insert 0 (insert r₀ (insert m (Hsel.image u ∪ Hsel.image xs))))
    (hty : ty = fun j => if ∃ i ∈ Hsel, e j = u i then .good
      else if e j = 0 ∧ 0 < r₀ then .bad else .normal)
    (hpm : Monotone p) (hpleQ : ∀ i, i ≤ Q → p i ≤ m)
    (hHQ : ∀ i ∈ Hsel, i < Q) (hu_lt : ∀ i ∈ Hsel, u i < xs i)
    (hu_bounds : ∀ i ∈ Hsel, p i ≤ u i ∧ u i < p (i + 1))
    (hxs_bounds : ∀ i ∈ Hsel, p i ≤ xs i ∧ xs i < p (i + 1))
    (hen : e n = m) (hemono : ∀ a b, a < b → b ≤ n → e a < e b)
    (hesurj : ∀ x ∈ E, ∃ j ≤ n, e j = x)
    (hK2 : ∀ j < n, ∀ i ∈ Hsel, e j = u i → e (j + 1) = xs i) :
    ∑ i ∈ Hsel, ((xs i : ℝ) - u i) ≤
        ∑ j ∈ (range n).filter (ty · = .good), ((e (j + 1) : ℝ) - e j) := by
  have hφex : ∀ i, ∃ j, i ∈ Hsel → j < n ∧ e j = u i := by
    intro i
    by_cases hi : i ∈ Hsel
    · have huE : u i ∈ E := by
        simp only [hE, mem_insert, mem_union, mem_image]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      obtain ⟨j, hjn, hj⟩ := hesurj _ huE
      have hum : u i < m := by
        have := hu_lt i hi
        have := (hxs_bounds i hi).2
        have := hpleQ (i + 1) (by have := hHQ i hi; omega)
        omega
      refine ⟨j, fun _ => ⟨?_, hj⟩⟩
      rcases Nat.lt_or_ge j n with h' | h'
      · exact h'
      · have : j = n := by omega
        subst this; omega
    · exact ⟨0, fun h => absurd h hi⟩
  choose φ hφ using hφex
  have hu_inj : ∀ i ∈ Hsel, ∀ i' ∈ Hsel, u i = u i' → i = i' := by
    intro i hi i' hi' huu
    obtain ⟨hp1, hp2⟩ := hu_bounds i hi
    obtain ⟨hp1', hp2'⟩ := hu_bounds i' hi'
    rcases lt_trichotomy i i' with h | h | h
    · have := hpm (show i + 1 ≤ i' by omega); omega
    · exact h
    · have := hpm (show i' + 1 ≤ i by omega); omega
  have hgoodsum : ∑ i ∈ Hsel, ((xs i : ℝ) - u i) ≤
      ∑ j ∈ (range n).filter (ty · = .good), ((e (j + 1) : ℝ) - e j) := by
    have h1 : ∑ i ∈ Hsel, ((xs i : ℝ) - u i) =
        ∑ i ∈ Hsel, ((e (φ i + 1) : ℝ) - e (φ i)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hK2 (φ i) (hφ i hi).1 i hi (hφ i hi).2, (hφ i hi).2]
    have h2 : ∑ i ∈ Hsel, ((e (φ i + 1) : ℝ) - e (φ i)) =
        ∑ j ∈ Hsel.image φ, ((e (j + 1) : ℝ) - e j) := by
      rw [sum_image]
      intro i hi i' hi' hφφ
      apply hu_inj i hi i' hi'
      rw [← (hφ i hi).2, ← (hφ i' hi').2]
      exact congrArg e hφφ
    rw [h1, h2]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      refine mem_filter.mpr ⟨mem_range.mpr (hφ i hi).1, ?_⟩
      simp only [hty, show ∃ i' ∈ Hsel, e (φ i) = u i' from ⟨i, hi, (hφ i hi).2⟩, ↓reduceIte]
    · intro j hj _
      have hjn := mem_range.mp (mem_filter.mp hj).1
      have : (e j : ℝ) < e (j + 1) := by exact_mod_cast hemono j (j + 1) (by omega) (by omega)
      linarith
  exact hgoodsum

private theorem os_growth_accounting {s t t₁ ε ε₁ ρ G : ℝ} {m Q : ℕ}
    {p u xs : ℕ → ℕ} {S Hsel : Finset ℕ} {h len : ℕ → ℝ}
    (hp0 : p 0 = 0) (hpQ : p Q = m)
    (hlen : len = fun i => (p (i + 1) : ℝ) - p i)
    (hHQ : ∀ i ∈ Hsel, i < Q)
    (hbadS : ∑ i ∈ range Q \ S, len i ≤ ε₁ * m)
    (htel : ∑ i ∈ range Q, (h (p (i + 1)) - h (p i)) = h m - h 0)
    (hlowT : (t - s - ε) * m ≤ h m - h 0)
    (hpiece : ∀ i ∈ range Q, h (p (i + 1)) - h (p i) ≤
        ((if i ∈ S then 0 else 2 * len i) + (t₁ - s + ε₁) * len i +
          (if i ∈ Hsel then 2 * ((xs i : ℝ) - u i) else 0) + 2 * ρ * len i + 2))
    (hgoodsum : ∑ i ∈ Hsel, ((xs i : ℝ) - u i) ≤ G) :
    (t - s - ε) * m ≤ 2 * ε₁ * m + (t₁ - s + ε₁) * m + 2 * G + 2 * ρ * m + 2 * Q := by
  have hsum := Finset.sum_le_sum hpiece
  rw [htel] at hsum
  have hlensum : ∑ i ∈ range Q, len i = m := by
    have := Finset.sum_range_sub (fun i => (p i : ℝ)) Q
    simp only [hpQ, hp0, CharP.cast_eq_zero, sub_zero] at this
    rw [hlen]
    exact this
  have hbadsum : ∑ i ∈ range Q, (if i ∈ S then 0 else 2 * len i) ≤ 2 * ε₁ * m := by
    have : ∑ i ∈ range Q, (if i ∈ S then 0 else 2 * len i) =
        2 * ∑ i ∈ range Q \ S, len i := by
      rw [sdiff_eq_filter, sum_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, not_true_eq_false, mul_zero]
      · simp only [hi, ↓reduceIte, not_false_eq_true]
    rw [this]
    have hbad := hbadS
    linarith only [hbad]
  have hselsum : ∑ i ∈ range Q, (if i ∈ Hsel then 2 * ((xs i : ℝ) - u i) else 0) =
      2 * ∑ i ∈ Hsel, ((xs i : ℝ) - u i) := by
    rw [← sum_filter, mul_sum]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hHQ i h, h⟩⟩
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, hlensum, hselsum] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  linarith only [hsum, hlowT, hbadsum, hgoodsum]

/-- The block decomposition built from the pieces of Lemma 8.4. -/
theorem os_branch_core {s t t₁ ε ε₁ ρ : ℝ} (hs : 0 ≤ s) (hst₁ : s ≤ t₁) (hρ : 0 < ρ)
    (hε₁ : 0 ≤ ε₁) {m Q : ℕ} {f : ℕ → ℝ} {p : ℕ → ℕ} {S : Finset ℕ}
    (hf0 : f 0 = 0) (hinc : ∀ i < m, 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2)
    (hlow : ∀ i ≤ m, t * i - ε * m ≤ f i)
    (hpm : Monotone p) (hp0 : p 0 = 0) (hpQ : p Q = m) (hplen : ∀ i < Q, p i < p (i + 1))
    (hS : S ⊆ range Q) (hlin : ∀ i ∈ S, OSEpsLinear f ε₁ (p i) (p (i + 1)))
    (hbadS : ∑ i ∈ range Q \ S, ((p (i + 1) : ℝ) - p i) ≤ ε₁ * m) :
    ∃ (n : ℕ) (e : ℕ → ℕ) (ty : ℕ → OSBlockType), n ≤ 2 * Q + 2 ∧ e 0 = 0 ∧ e n = m ∧
      (∀ j < n, e j < e (j + 1)) ∧
      (∀ j < n, ty j = .good → ∃ i < Q, i ∈ S ∧ p i ≤ e j ∧ e (j + 1) ≤ p (i + 1) ∧
          ρ * ((p (i + 1) : ℝ) - p i) ≤ (e (j + 1) : ℝ) - e j ∧
          t₁ ≤ (f (p (i + 1)) - f (p i)) / ((p (i + 1) : ℝ) - p i)) ∧
      (∀ j < n, ty j = .normal → ∀ x, e j ≤ x → x ≤ e (j + 1) →
          f (e j) + s * ((x : ℝ) - e j) ≤ f x) ∧
      (∀ j < n, ty j = .bad → j = 0 ∧ (t - s) * e 1 ≤ ε * m) ∧
      (t - s - ε) * m ≤ 2 * ε₁ * m + (t₁ - s + ε₁) * m +
        2 * ∑ j ∈ (range n).filter (ty · = .good), ((e (j + 1) : ℝ) - e j) + 2 * ρ * m + 2 * Q := by
  set g : ℕ → ℝ := fun x => f x - s * x with hg
  have hginc : ∀ x < m, g (x + 1) - g x ≤ 2 := by
    intro x hx
    have := (hinc x hx).2
    simp only [hg]; push_cast; nlinarith
  set len : ℕ → ℝ := fun i => (p (i + 1) : ℝ) - p i with hlen
  have hlenpos : ∀ i < Q, 0 < len i := by
    intro i hi
    have : (p i : ℝ) < p (i + 1) := by exact_mod_cast hplen i hi
    simp only [hlen]; linarith
  have hpleQ : ∀ i, i ≤ Q → p i ≤ m := fun i hi => hpQ ▸ hpm hi
  -- records and the first record `r₀`
  set Rall := (range (m + 1)).filter (OSRecord g m) with hRall
  have hmrec : OSRecord g m m := ⟨le_rfl, (osSufMin_of_le le_rfl).symm⟩
  have hRne : Rall.Nonempty := ⟨m, mem_filter.mpr ⟨mem_range.mpr (by omega), hmrec⟩⟩
  set r₀ := Rall.min' hRne with hr₀
  have hr₀rec : OSRecord g m r₀ := (mem_filter.mp (min'_mem _ _)).2
  have hr₀le : ∀ x, OSRecord g m x → r₀ ≤ x := fun x hx =>
    min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (by have := hx.1; omega), hx⟩)
  obtain ⟨y, -, hym, hy⟩ := osSufMin_attained g m (m - 0) 0 rfl (Nat.zero_le _)
  have hyrec : OSRecord g m y :=
    ⟨hym, le_antisymm (by rw [← hy]; exact osSufMin_mono (Nat.zero_le _) hym)
      (osSufMin_le_self g m y)⟩
  have hg0 : g 0 = 0 := by simp [hg, hf0]
  have hr₀bd : (t - s) * r₀ ≤ ε * m := by
    have h1 : g y ≤ 0 := by rw [← hy, ← hg0]; exact osSufMin_le_self g m 0
    have h2 := hlow y hym
    have h3 : (r₀ : ℝ) ≤ y := by exact_mod_cast hr₀le y hyrec
    have hts : s ≤ t ∨ t < s := le_or_gt s t
    simp only [hg] at h1
    rcases hts with hts | hts
    · nlinarith
    · have : (0 : ℝ) ≤ r₀ := by positivity
      have hεm : 0 ≤ ε * m ∨ ε * m < 0 := le_or_gt 0 (ε * m)
      have h4 := hlow 0 (Nat.zero_le _)
      simp [hf0] at h4
      nlinarith
  have hr₀m : r₀ ≤ m := hr₀rec.1
  -- the pieces
  set Rec : ℕ → Finset ℕ := fun i => (Ico (p i) (p (i + 1))).filter (OSRecord g m) with hRec
  set σ : ℕ → ℝ := fun i => (f (p (i + 1)) - f (p i)) / len i with hσ
  set u : ℕ → ℕ := fun i => if h : (Rec i).Nonempty then (Rec i).min' h else 0 with hu
  set xs : ℕ → ℕ := fun i => if h : (Rec i).Nonempty then (Rec i).max' h else 0 with hxs
  set Hsel := (S.filter fun i => t₁ ≤ σ i).filter
    (fun i => (Rec i).Nonempty ∧ ρ * len i ≤ (xs i : ℝ) - u i) with hHsel
  have hHsel_sub : ∀ i ∈ Hsel, i ∈ S ∧ t₁ ≤ σ i ∧ (Rec i).Nonempty ∧
      ρ * len i ≤ (xs i : ℝ) - u i := by
    intro i hi
    simp only [hHsel, mem_filter] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2.1, hi.2.2⟩
  have hHQ : ∀ i ∈ Hsel, i < Q := fun i hi => mem_range.mp (hS (hHsel_sub i hi).1)
  have hu_mem : ∀ i ∈ Hsel, u i ∈ Rec i := by
    intro i hi; have hne := (hHsel_sub i hi).2.2.1
    simp only [hu, hne, ↓reduceDIte]; exact min'_mem _ _
  have hxs_mem : ∀ i ∈ Hsel, xs i ∈ Rec i := by
    intro i hi; have hne := (hHsel_sub i hi).2.2.1
    simp only [hxs, hne, ↓reduceDIte]; exact max'_mem _ _
  have hRec_mem : ∀ i x, x ∈ Rec i → p i ≤ x ∧ x < p (i + 1) ∧ OSRecord g m x := by
    intro i x hx
    simp only [hRec, mem_filter, mem_Ico] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hu_lt : ∀ i ∈ Hsel, u i < xs i := by
    intro i hi
    have h1 := (hHsel_sub i hi).2.2.2
    have h2 : 0 < ρ * len i := mul_pos hρ (hlenpos i (hHQ i hi))
    have : (u i : ℝ) < xs i := by linarith
    exact_mod_cast this
  -- the block points
  set E : Finset ℕ := insert 0 (insert r₀ (insert m (Hsel.image u ∪ Hsel.image xs))) with hE
  have hEle : ∀ x ∈ E, x ≤ m := by
    intro x hx
    simp only [hE, mem_insert, mem_union, mem_image] at hx
    rcases hx with rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Nat.zero_le _
    · exact hr₀m
    · exact le_rfl
    · exact (hRec_mem i _ (hu_mem i hi)).2.1.le.trans (hpleQ _ (hHQ i hi))
    · exact (hRec_mem i _ (hxs_mem i hi)).2.1.le.trans (hpleQ _ (hHQ i hi))
  obtain ⟨n, e, hnE, he0, hen, hemono, hemem, henext, hesurj⟩ :=
    os_finset_seq E m (by simp [hE]) (by simp [hE]) hEle
  have hEcard : E.card ≤ 2 * Q + 3 := by
    have h1 : Hsel.card ≤ Q := by
      have := card_le_card (show Hsel ⊆ range Q from fun i hi => mem_range.mpr (hHQ i hi))
      simpa using this
    have h2 := card_union_le (Hsel.image u) (Hsel.image xs)
    have h3 := card_image_le (s := Hsel) (f := u)
    have h4 := card_image_le (s := Hsel) (f := xs)
    have h5 := card_insert_le m (Hsel.image u ∪ Hsel.image xs)
    have h6 := card_insert_le r₀ (insert m (Hsel.image u ∪ Hsel.image xs))
    have h7 := card_insert_le 0 (insert r₀ (insert m (Hsel.image u ∪ Hsel.image xs)))
    rw [hE]; omega
  -- (K1) after the first record of a good piece, the next point is its last record
  have hK1 : ∀ i ∈ Hsel, ∀ x ∈ E, u i < x → xs i ≤ x := by
    intro i hi x hx hux
    have hiQ := hHQ i hi
    obtain ⟨hpu, -, hurec⟩ := hRec_mem i _ (hu_mem i hi)
    obtain ⟨-, hxsp, -⟩ := hRec_mem i _ (hxs_mem i hi)
    simp only [hE, mem_insert, mem_union, mem_image] at hx
    rcases hx with rfl | rfl | rfl | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩
    · omega
    · exact absurd (hr₀le _ hurec) (by omega)
    · exact (hxsp.trans_le (hpleQ _ hiQ)).le
    · obtain ⟨hpu', hup', -⟩ := hRec_mem i' _ (hu_mem i' hi')
      rcases lt_trichotomy i' i with h | rfl | h
      · have := hpm (show i' + 1 ≤ i by omega); omega
      · omega
      · have := hpm (show i + 1 ≤ i' by omega); omega
    · obtain ⟨hpx', hxp', -⟩ := hRec_mem i' _ (hxs_mem i' hi')
      rcases lt_trichotomy i' i with h | rfl | h
      · have := hpm (show i' + 1 ≤ i by omega); omega
      · exact le_rfl
      · have := hpm (show i + 1 ≤ i' by omega); omega
  have hK2 : ∀ j < n, ∀ i ∈ Hsel, e j = u i → e (j + 1) = xs i := by
    intro j hj i hi hji
    have hxsE : xs i ∈ E := by
      simp only [hE, mem_insert, mem_union, mem_image]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    apply le_antisymm (henext j hj _ hxsE (by rw [hji]; exact hu_lt i hi))
    exact hK1 i hi _ (hemem _ (by omega)) (by rw [← hji]; exact hemono j (j + 1) (by omega) (by omega))
  -- types
  set ty : ℕ → OSBlockType := fun j =>
    if ∃ i ∈ Hsel, e j = u i then .good else if e j = 0 ∧ 0 < r₀ then .bad else .normal with hty
  refine ⟨n, e, ty, by omega, he0, hen, fun j hj => hemono j (j + 1) (by omega) (by omega),
    ?_, ?_, ?_, ?_⟩
  · -- good blocks
    intro j hj hgood
    have hex : ∃ i ∈ Hsel, e j = u i := by
      by_contra hc; simp only [hty, hc, ↓reduceIte] at hgood; split_ifs at hgood
    obtain ⟨i, hi, hji⟩ := hex
    have hej1 := hK2 j hj i hi hji
    obtain ⟨hiS, hσi, -, hρi⟩ := hHsel_sub i hi
    obtain ⟨hpu, -, -⟩ := hRec_mem i _ (hu_mem i hi)
    obtain ⟨-, hxsp, -⟩ := hRec_mem i _ (hxs_mem i hi)
    refine ⟨i, hHQ i hi, hiS, by rw [hji]; exact hpu, by rw [hej1]; exact hxsp.le, ?_, hσi⟩
    rw [hej1, hji]; exact hρi
  · -- normal blocks start at a record
    intro j hj hnorm x hx1 hx2
    have hng : ¬ ∃ i ∈ Hsel, e j = u i := by
      intro hc; simp only [hty, hc, ↓reduceIte] at hnorm; cases hnorm
    have hnb : ¬ (e j = 0 ∧ 0 < r₀) := by
      intro hc; have h' := hnorm; simp only [hty] at h'
      split_ifs at h'
    have hrec : OSRecord g m (e j) := by
      have hmem := hemem j (by omega)
      have hjm : e j < m := by rw [← hen]; exact hemono j n hj le_rfl
      simp only [hE, mem_insert, mem_union, mem_image] at hmem
      rcases hmem with h | h | h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · have : r₀ = 0 := by by_contra hr; exact hnb ⟨h, by omega⟩
        rw [h, ← this]; exact hr₀rec
      · rw [h]; exact hr₀rec
      · omega
      · exact absurd ⟨i, hi, h.symm⟩ hng
      · rw [← h]; exact (hRec_mem i _ (hxs_mem i hi)).2.2
    have hxm : x ≤ m := hx2.trans (hEle _ (hemem (j + 1) (by omega)))
    have := hrec.le hx1 hxm
    simp only [hg] at this
    linarith
  · -- the bad block
    intro j hj hbad
    have hng : ¬ ∃ i ∈ Hsel, e j = u i := by
      intro hc; simp only [hty, hc, ↓reduceIte] at hbad; cases hbad
    have hb : e j = 0 ∧ 0 < r₀ := by
      by_contra hc; have h' := hbad; simp only [hty] at h'
      split_ifs at h'
    have hj0 : j = 0 := by
      by_contra hc
      have := hemono 0 j (by omega) (by omega)
      omega
    subst hj0
    refine ⟨rfl, ?_⟩
    have hr₀E : r₀ ∈ E := by simp [hE]
    have h1 : e 1 ≤ r₀ := henext 0 hj r₀ hr₀E (by omega)
    have hts : 0 ≤ t - s ∨ t - s < 0 := le_or_gt 0 (t - s)
    rcases hts with hts | hts
    · have : (e 1 : ℝ) ≤ r₀ := by exact_mod_cast h1
      nlinarith
    · have h4 := hlow 0 (Nat.zero_le _)
      have h5 := hlow m le_rfl
      simp [hf0] at h4
      have : (0 : ℝ) ≤ e 1 := by positivity
      have hfm : f m ≤ 2 * m := by
        have := os_abs_sub_le_of_lip (f := f) (L := 2) (m := m)
          (fun i hi => abs_le.mpr ⟨by linarith [(hinc i hi).1], (hinc i hi).2⟩)
          (Nat.zero_le m) le_rfl
        rw [hf0, sub_zero] at this
        simp at this; linarith [le_abs_self (f m)]
      have : (e 1 : ℝ) ≤ m := by exact_mod_cast (hEle _ (hemem 1 (by omega)))
      nlinarith
  · -- accounting
    set h : ℕ → ℝ := osSufMin g m with hh
    have htel : ∑ i ∈ range Q, (h (p (i + 1)) - h (p i)) = h m - h 0 := by
      have := Finset.sum_range_sub (fun i => h (p i)) Q
      simpa [hpQ, hp0] using this
    have hlowT : (t - s - ε) * m ≤ h m - h 0 := by
      have h1 : h m = g m := osSufMin_of_le le_rfl
      have h2 : h 0 ≤ 0 := by rw [← hg0]; exact osSufMin_le_self g m 0
      have h3 := hlow m le_rfl
      simp only [hg] at h1
      rw [h1]; nlinarith
    have hts1 : 0 ≤ t₁ - s + ε₁ := by linarith
    have hpiece := os_piece_growth_bound hst₁ hρ hts1 hg hh hlen hRec hσ hu hxs hHsel
      hHsel_sub hplen hpm hpleQ hlenpos hginc hu_lt hlin
    have hgoodsum := os_selected_length_le_good hE hty hpm hpleQ hHQ hu_lt
      (fun i hi => ⟨(hRec_mem i _ (hu_mem i hi)).1, (hRec_mem i _ (hu_mem i hi)).2.1⟩)
      (fun i hi => ⟨(hRec_mem i _ (hxs_mem i hi)).1, (hRec_mem i _ (hxs_mem i hi)).2.1⟩)
      hen hemono hesurj hK2
    exact os_growth_accounting hp0 hpQ hlen hHQ hbadS htel hlowT hpiece hgoodsum

/-- **OS Lemma 8.5 / Proposition 8.1** (combinatorial form). A branching function on `{0, …, m}`
with increments in `[0, 2]`, `f 0 = 0` and `f i ≥ t i - ε m` splits into a bounded number of blocks:
*good* blocks (length `≥ τ m`, `η`-linear, slope `≥ (3s + t)/4`), *normal* blocks (`s`-superlinear
from the left end) and *bad* blocks (total length `≤ η m`); the good blocks have total length
`≥ (t - s) m / 8`. -/
theorem os_branch_decomp {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 2) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ nB m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ f : ℕ → ℝ, f 0 = 0 →
      (∀ i < m, 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2) → (∀ i ≤ m, t * i - ε * m ≤ f i) →
      ∃ (n : ℕ) (e : ℕ → ℕ) (ty : ℕ → OSBlockType), n ≤ nB ∧ e 0 = 0 ∧ e n = m ∧
        (∀ j < n, e j < e (j + 1)) ∧
        (∀ j < n, ty j = .good → τ * m ≤ (e (j + 1) : ℝ) - e j ∧
            (3 * s + t) / 4 * ((e (j + 1) : ℝ) - e j) ≤ f (e (j + 1)) - f (e j) ∧
            OSEpsLinear f η (e j) (e (j + 1))) ∧
        (∀ j < n, ty j = .normal → ∀ x, e j ≤ x → x ≤ e (j + 1) →
            f (e j) + s * ((x : ℝ) - e j) ≤ f x) ∧
        ∑ j ∈ (range n).filter (ty · = .bad), ((e (j + 1) : ℝ) - e j) ≤ η * m ∧
        (t - s) / 8 * m ≤ ∑ j ∈ (range n).filter (ty · = .good), ((e (j + 1) : ℝ) - e j) := by
  have hts : 0 < t - s := by linarith
  set ρ : ℝ := (t - s) / 32 with hρ
  set μ : ℝ := min η ((t - s) / 2) with hμ
  set ε₁ : ℝ := ρ * μ / 4 with hε₁
  set ε : ℝ := (t - s) * min η (1 / 32) with hε
  have hρ0 : 0 < ρ := by positivity
  have hμ0 : 0 < μ := lt_min hη (by positivity)
  have hμη : μ ≤ η := min_le_left _ _
  have hμt : μ ≤ (t - s) / 2 := min_le_right _ _
  have hε₁0 : 0 < ε₁ := by positivity
  have hmin0 : 0 < min η (1 / 32) := lt_min hη (by norm_num)
  have hε0 : 0 < ε := by positivity
  obtain ⟨τ₀, hτ₀, m₀', h84⟩ := os_rademacher (ε := ε₁) (L := 2) hε₁0 (by norm_num)
  refine ⟨ε, hε0, ρ * τ₀, by positivity, 2 * ⌈1 / τ₀⌉₊ + 2,
    max m₀' (⌈16 / (τ₀ * (t - s))⌉₊ + 1), fun m hm f hf0 hinc hlow => ?_⟩
  have hm1 : m₀' ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : ⌈16 / (τ₀ * (t - s))⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hmbig : 16 / (τ₀ * (t - s)) ≤ m := by
    have := Nat.le_ceil (16 / (τ₀ * (t - s)))
    have : ((⌈16 / (τ₀ * (t - s))⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm2
    push_cast at this; linarith
  have hlip : ∀ i < m, |f (i + 1) - f i| ≤ 2 := fun i hi =>
    abs_le.mpr ⟨by linarith [(hinc i hi).1], (hinc i hi).2⟩
  obtain ⟨Q, p, S, hpm, hp0, hpQ, hplen, hS, hlin, hbadS⟩ := h84 m hm1 f hlip
  have hplt : ∀ i < Q, p i < p (i + 1) := by
    intro i hi
    have h1 := hplen i hi
    have : (p i : ℝ) < p (i + 1) := by nlinarith [mul_pos hτ₀ hmpos]
    exact_mod_cast this
  -- the number of pieces
  have hQτ : (Q : ℝ) * (τ₀ * m) ≤ m := by
    have hsum : ∑ i ∈ range Q, ((p (i + 1) : ℝ) - p i) = m := by
      have := Finset.sum_range_sub (fun i => (p i : ℝ)) Q
      simp only [hpQ, hp0, CharP.cast_eq_zero, sub_zero] at this
      exact this
    have := Finset.sum_le_sum fun i (hi : i ∈ range Q) => hplen i (mem_range.mp hi)
    rw [sum_const, card_range, nsmul_eq_mul, hsum] at this
    linarith
  have hQ1 : (Q : ℝ) ≤ 1 / τ₀ := by
    rw [le_div_iff₀ hτ₀]
    have := hQτ
    rw [show (Q : ℝ) * (τ₀ * m) = (Q * τ₀) * m by ring] at this
    nlinarith
  have hQ2 : 2 * (Q : ℝ) ≤ (t - s) / 8 * m := by
    have h1 : 16 / (τ₀ * (t - s)) * (τ₀ * (t - s)) = 16 := by field_simp
    have h2 : 16 ≤ m * (τ₀ * (t - s)) := by
      have := mul_le_mul_of_nonneg_right hmbig (show 0 ≤ τ₀ * (t - s) by positivity)
      linarith
    have h3 : 1 / τ₀ * τ₀ = 1 := by field_simp
    nlinarith
  have hQnat : Q ≤ ⌈1 / τ₀⌉₊ := by
    have := Nat.le_ceil (1 / τ₀)
    exact_mod_cast hQ1.trans this
  obtain ⟨n, e, ty, hn, he0, hen, hemono, hgood, hnormal, hbad, hacc⟩ :=
    os_branch_core (t := t) (t₁ := (s + t) / 2) (ε := ε) hs (by linarith) hρ0 hε₁0.le
      hf0 hinc hlow hpm hp0 hpQ hplt hS hlin hbadS
  refine ⟨n, e, ty, by omega, he0, hen, hemono, ?_, hnormal, ?_, ?_⟩
  · intro j hj hj'
    obtain ⟨i, hiQ, hiS, hpi, hpi1, hρlen, hσ⟩ := hgood j hj hj'
    have hlt := hemono j hj
    obtain ⟨hlin', hslope⟩ := os_eps_linear_sub (hlin i hiS) (hplt i hiQ) hpi hlt hpi1
    have hleni : 0 < (p (i + 1) : ℝ) - p i := by
      have : (p i : ℝ) < p (i + 1) := by exact_mod_cast hplt i hiQ
      linarith
    have hlenj : 0 < (e (j + 1) : ℝ) - e j := by
      have : (e j : ℝ) < e (j + 1) := by exact_mod_cast hlt
      linarith
    have h4 : 4 * ε₁ * ((p (i + 1) : ℝ) - p i) ≤ η * ((e (j + 1) : ℝ) - e j) := by
      have : 4 * ε₁ * ((p (i + 1) : ℝ) - p i) = μ * (ρ * ((p (i + 1) : ℝ) - p i)) := by
        rw [hε₁]; ring
      rw [this]
      exact mul_le_mul hμη hρlen (by positivity) hη.le
    refine ⟨?_, ?_, ?_⟩
    · have := hplen i hiQ
      calc ρ * τ₀ * m = ρ * (τ₀ * m) := by ring
        _ ≤ ρ * ((p (i + 1) : ℝ) - p i) := mul_le_mul_of_nonneg_left this hρ0.le
        _ ≤ _ := hρlen
    · have h2 : 2 * ε₁ * ((p (i + 1) : ℝ) - p i) ≤ (t - s) / 4 * ((e (j + 1) : ℝ) - e j) := by
        have : 2 * ε₁ * ((p (i + 1) : ℝ) - p i) = μ / 2 * (ρ * ((p (i + 1) : ℝ) - p i)) := by
          rw [hε₁]; ring
        rw [this]
        exact mul_le_mul (by linarith) hρlen (by positivity) (by linarith)
      have h3 : (s + t) / 2 * ((e (j + 1) : ℝ) - e j) ≤
          (f (p (i + 1)) - f (p i)) / ((p (i + 1) : ℝ) - p i) * ((e (j + 1) : ℝ) - e j) :=
        mul_le_mul_of_nonneg_right hσ hlenj.le
      linarith
    · intro x hx1 hx2
      exact (hlin' x hx1 hx2).trans h4
  · have hsub : (range n).filter (ty · = .bad) ⊆ {0} := by
      intro j hj
      obtain ⟨hjn, hjb⟩ := mem_filter.mp hj
      exact mem_singleton.mpr (hbad j (mem_range.mp hjn) hjb).1
    by_cases h0 : (0 : ℕ) ∈ (range n).filter (ty · = .bad)
    · have hset : (range n).filter (ty · = .bad) = {0} :=
        Subset.antisymm hsub (singleton_subset_iff.mpr h0)
      rw [hset, sum_singleton, he0]
      obtain ⟨h0n, h0b⟩ := mem_filter.mp h0
      have h1 := (hbad 0 (mem_range.mp h0n) h0b).2
      rw [hε] at h1
      have h2 : (e 1 : ℝ) ≤ min η (1 / 32) * m := by
        have : (t - s) * e 1 ≤ (t - s) * (min η (1 / 32) * m) := by linarith
        exact le_of_mul_le_mul_left this hts
      have h3 : min η (1 / 32) * m ≤ η * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hmpos.le
      simp only [CharP.cast_eq_zero, sub_zero, zero_add]
      linarith
    · have hset : (range n).filter (ty · = .bad) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro j hj
        have := mem_singleton.mp (hsub hj)
        subst this
        exact h0 hj
      rw [hset, sum_empty]
      positivity
  · have hε32 : ε ≤ (t - s) / 32 := by
      rw [hε]
      have := min_le_right η (1 / 32 : ℝ)
      nlinarith
    have hε₁32 : 3 * ε₁ ≤ (t - s) / 32 := by
      rw [hε₁, hρ]
      have : μ ≤ 1 := by linarith
      nlinarith
    nlinarith

end

end Kolmogorov.PointToSet
