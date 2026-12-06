/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchRecords

/-!
# Ren–Wang, Proposition 6.4: excursions and tents

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Proposition 6.4 and condition (27) (text l. 1156–1263). For a
branching function `f : ℕ → ℝ` with increments in `[0, 2]` and slopes `s ≤ u ≤ 2`:

* `RWTent f s u c d` is RW's type (b) condition: chord slope in `[s, u]` and
  `f x ≥ min (f c + u (x - c), f d - s (d - x))` on `[c, d]` (here with no error term);
* `RWLExc f s b d`: `b` is the last point before `d` with `f b - s b ≤ f d - s d`
  (an "`s`-excursion" ending at `d`; on `(b, d)` the function stays strictly above the line of slope `s`
  through `(d, f d)`);
* `RWHExc f u c e`: `e` is the first point after `c` with `f e - u e ≤ f c - u c`.

Both kinds of excursions are tents once they are long (`tent_of_rwLExc`, `tent_of_rwHExc`), and an
`H`-excursion that ends inside an `L`-excursion starting in it merges with it into a tent
(`tent_of_rw_cross`). The other crossing pattern cannot occur (`rw_not_cross`). With these facts the
family of all excursions, with crossing pairs merged, is laminar, and its maximal members are disjoint
tents covering every excursion (`rw64_tents`). This replaces the algorithm in RW's proof of
Proposition 6.4 (which starts from OS 2301.10199, Lemma 2.7); see `RW64Decomp` for the decomposition.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- RW condition (27) without error, together with the chord slope bounds `s ≤ s_f(c, d) ≤ u`. -/
def RWTent (f : ℕ → ℝ) (s u : ℝ) (c d : ℕ) : Prop :=
  c < d ∧ s * ((d : ℝ) - c) ≤ f d - f c ∧ f d - f c ≤ u * ((d : ℝ) - c) ∧
    ∀ x, c ≤ x → x ≤ d → min (f c + u * ((x : ℝ) - c)) (f d - s * ((d : ℝ) - x)) ≤ f x

/-- `b` is the last point before `d` with `f b - s b ≤ f d - s d`. -/
def RWLExc (f : ℕ → ℝ) (s : ℝ) (b d : ℕ) : Prop :=
  b < d ∧ f b - s * b ≤ f d - s * d ∧ ∀ y, b < y → y < d → f d - s * d < f y - s * y

/-- `e` is the first point after `c` with `f e - u e ≤ f c - u c`. -/
def RWHExc (f : ℕ → ℝ) (u : ℝ) (c e : ℕ) : Prop :=
  c < e ∧ f e - u * e ≤ f c - u * c ∧ ∀ y, c < y → y < e → f c - u * c < f y - u * y

/-- Interval containment `I ⊆ J` for intervals given by their endpoints. -/
abbrev RWIvSub (I J : ℕ × ℕ) : Prop := J.1 ≤ I.1 ∧ I.2 ≤ J.2

/-- Intervals with disjoint interiors. -/
abbrev RWIvDisj (I J : ℕ × ℕ) : Prop := I.2 ≤ J.1 ∨ J.2 ≤ I.1

/-- Two intervals are nested or have disjoint interiors. -/
abbrev RWIvLam (I J : ℕ × ℕ) : Prop := RWIvSub I J ∨ RWIvSub J I ∨ RWIvDisj I J

theorem RWIvLam.symm {I J : ℕ × ℕ} (h : RWIvLam I J) : RWIvLam J I := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (h.symm))

theorem rwLExc_exists {f : ℕ → ℝ} {s : ℝ} {d x : ℕ} (hxd : x < d)
    (hx : f x - s * x ≤ f d - s * d) : ∃ b, x ≤ b ∧ RWLExc f s b d := by
  classical
  set P : ℕ → Prop := fun y => f y - s * y ≤ f d - s * d with hP
  have hxb : x ≤ Nat.findGreatest P (d - 1) := Nat.le_findGreatest (by omega) hx
  have hbd : Nat.findGreatest P (d - 1) ≤ d - 1 := Nat.findGreatest_le _
  have hPb : P (Nat.findGreatest P (d - 1)) := Nat.findGreatest_spec (m := x) (by omega) hx
  refine ⟨Nat.findGreatest P (d - 1), hxb, by omega, hPb, fun y hby hyd => ?_⟩
  by_contra h
  push Not at h
  have := Nat.le_findGreatest (P := P) (show y ≤ d - 1 by omega) h
  omega

theorem rwHExc_exists {f : ℕ → ℝ} {u : ℝ} {c x : ℕ} (hcx : c < x)
    (hx : f x - u * x ≤ f c - u * c) : ∃ e, e ≤ x ∧ RWHExc f u c e := by
  classical
  have hex : ∃ y, c < y ∧ f y - u * y ≤ f c - u * c := ⟨x, hcx, hx⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨hcx, hx⟩, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun y hcy hye => ?_⟩
  by_contra h
  push Not at h
  exact Nat.find_min hex hye ⟨hcy, h⟩

theorem rwLExc_unique {f : ℕ → ℝ} {s : ℝ} {b b' d : ℕ} (h1 : RWLExc f s b d)
    (h2 : RWLExc f s b' d) : b = b' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := h1.2.2 b' h h2.1; linarith [h2.2.1]
  · have := h2.2.2 b h h1.1; linarith [h1.2.1]

theorem rwHExc_unique {f : ℕ → ℝ} {u : ℝ} {c e e' : ℕ} (h1 : RWHExc f u c e)
    (h2 : RWHExc f u c e') : e = e' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := h2.2.2 e h1.1 h; linarith [h1.2.1]
  · have := h1.2.2 e' h2.1 h; linarith [h2.2.1]

/-- `L`-excursions are nested or disjoint. -/
theorem rwLExc_lam {f : ℕ → ℝ} {s : ℝ} {b d b' d' : ℕ} (h1 : RWLExc f s b d)
    (h2 : RWLExc f s b' d') : RWIvLam (b, d) (b', d') := by
  have key : ∀ {b d b' d' : ℕ}, RWLExc f s b d → RWLExc f s b' d' → d < d' → b' < d → b' ≤ b := by
    intro b d b' d' h1 h2 hdd hbd
    have hd := h2.2.2 d hbd hdd
    by_contra hlt
    push Not at hlt
    have := h1.2.2 b' hlt hbd
    linarith [h2.2.1]
  rcases lt_trichotomy d d' with h | rfl | h
  · by_cases hb : b' < d
    · exact Or.inl ⟨key h1 h2 h hb, h.le⟩
    · exact Or.inr (Or.inr (Or.inl (by simp only; omega)))
  · obtain rfl := rwLExc_unique h1 h2
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · by_cases hb : b < d'
    · exact Or.inr (Or.inl ⟨key h2 h1 h hb, h.le⟩)
    · exact Or.inr (Or.inr (Or.inr (by simp only; omega)))

/-- `H`-excursions are nested or disjoint. -/
theorem rwHExc_lam {f : ℕ → ℝ} {u : ℝ} {c e c' e' : ℕ} (h1 : RWHExc f u c e)
    (h2 : RWHExc f u c' e') : RWIvLam (c, e) (c', e') := by
  have key : ∀ {c e c' e' : ℕ}, RWHExc f u c e → RWHExc f u c' e' → c < c' → c' < e → e' ≤ e := by
    intro c e c' e' h1 h2 hcc hce
    have hc := h1.2.2 c' hcc hce
    by_contra hlt
    push Not at hlt
    have := h2.2.2 e (by omega) hlt
    linarith [h1.2.1]
  rcases lt_trichotomy c c' with h | rfl | h
  · by_cases he : c' < e
    · exact Or.inr (Or.inl ⟨h.le, key h1 h2 h he⟩)
    · exact Or.inr (Or.inr (Or.inl (by simp only; omega)))
  · obtain rfl := rwHExc_unique h1 h2
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · by_cases he : c < e'
    · exact Or.inl ⟨h.le, key h2 h1 h he⟩
    · exact Or.inr (Or.inr (Or.inr (by simp only; omega)))

/-- An `L`-excursion cannot start before an `H`-excursion and end inside it. -/
theorem rw_not_cross {f : ℕ → ℝ} {s u : ℝ} (hsu : s ≤ u) {b d c e : ℕ} (hL : RWLExc f s b d)
    (hH : RWHExc f u c e) (hbc : b < c) (hcd : c < d) (hde : d < e) : False := by
  have h1 := hL.2.2 c hbc hcd
  have h2 := hH.2.2 d hcd hde
  have hdc : (0 : ℝ) ≤ (d : ℝ) - c := by
    have : (c : ℝ) < d := by exact_mod_cast hcd
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsu) hdc]

/-- A long `L`-excursion is a tent. -/
theorem tent_of_rwLExc {f : ℕ → ℝ} {s u : ℝ} (hs : 0 ≤ s) {b d : ℕ}
    (hinc : ∀ i, b ≤ i → i < d → 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2)
    (hlen : 2 ≤ (u - s) * ((d : ℝ) - b)) (h : RWLExc f s b d) : RWTent f s u b d := by
  have hbd := h.1
  have hbd' : (b : ℝ) < d := by exact_mod_cast hbd
  refine ⟨hbd, by nlinarith [h.2.1], ?_, fun x hbx hxd => ?_⟩
  · have hup : f d - f b ≤ s * ((d : ℝ) - b) + 2 - s := by
      rcases Nat.lt_or_ge (b + 1) d with hb1 | hb1
      · have h1 := h.2.2 (b + 1) (by omega) hb1
        have h2 := (hinc b le_rfl hbd).2
        push_cast at h1
        nlinarith
      · have hd : d = b + 1 := by omega
        subst hd
        have h2 := (hinc b le_rfl hbd).2
        push_cast
        nlinarith
    nlinarith
  · rcases Nat.eq_or_lt_of_le hbx with rfl | hbx'
    · exact (min_le_left _ _).trans (by simp)
    · rcases Nat.eq_or_lt_of_le hxd with rfl | hxd'
      · exact (min_le_right _ _).trans (by simp)
      · have := h.2.2 x hbx' hxd'
        exact (min_le_right _ _).trans (by nlinarith)

/-- A long `H`-excursion is a tent. -/
theorem tent_of_rwHExc {f : ℕ → ℝ} {s u : ℝ} (hu : u ≤ 2) {c e : ℕ}
    (hinc : ∀ i, c ≤ i → i < e → 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2)
    (hlen : 2 ≤ (u - s) * ((e : ℝ) - c)) (h : RWHExc f u c e) : RWTent f s u c e := by
  have hce := h.1
  have hce' : (c : ℝ) < e := by exact_mod_cast hce
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  refine ⟨hce, ?_, by nlinarith [h.2.1], fun x hcx hxe => ?_⟩
  · have hlow : u * (((e' + 1 : ℕ) : ℝ) - c) - u ≤ f (e' + 1) - f c := by
      have h2 := (hinc e' (by omega) (by omega)).1
      rcases Nat.lt_or_ge c e' with hc1 | hc1
      · have h1 := h.2.2 e' hc1 (by omega)
        push_cast
        nlinarith
      · have hd : e' = c := by omega
        subst hd
        push_cast
        nlinarith
    nlinarith
  · rcases Nat.eq_or_lt_of_le hxe with rfl | hxe'
    · exact (min_le_right _ _).trans (by simp)
    · rcases Nat.eq_or_lt_of_le hcx with rfl | hcx'
      · exact (min_le_left _ _).trans (by simp)
      · have := h.2.2 x hcx' hxe'
        exact (min_le_left _ _).trans (by nlinarith)

/-- An `H`-excursion `[c, e]` and an `L`-excursion `[b, d]` with `c < b < e ≤ d` merge into the tent
`[c, d]`. -/
theorem tent_of_rw_cross {f : ℕ → ℝ} {s u : ℝ} (hsu : s ≤ u) {b c d e : ℕ} (hH : RWHExc f u c e)
    (hL : RWLExc f s b d) (hcb : c < b) (hbe : b < e) (hed : e ≤ d) : RWTent f s u c d := by
  have hcb' : (c : ℝ) < b := by exact_mod_cast hcb
  have hed' : (e : ℝ) ≤ d := by exact_mod_cast hed
  have hbe' : (b : ℝ) < e := by exact_mod_cast hbe
  have hkb := hH.2.2 b hcb hbe
  have hge : f d - s * d ≤ f e - s * e := by
    rcases Nat.eq_or_lt_of_le hed with rfl | hlt
    · exact le_rfl
    · exact (hL.2.2 e hbe hlt).le
  refine ⟨by omega, ?_, ?_, fun x hcx hxd => ?_⟩
  · nlinarith [hL.2.1, mul_nonneg (sub_nonneg.mpr hsu) (show (0 : ℝ) ≤ (b : ℝ) - c by linarith)]
  · nlinarith [hH.2.1, mul_nonneg (sub_nonneg.mpr hsu) (show (0 : ℝ) ≤ (d : ℝ) - e by linarith)]
  · rcases Nat.lt_or_ge x e with hxe | hxe
    · rcases Nat.eq_or_lt_of_le hcx with rfl | hcx'
      · exact (min_le_left _ _).trans (by simp)
      · have := hH.2.2 x hcx' hxe
        exact (min_le_left _ _).trans (by nlinarith)
    · rcases Nat.eq_or_lt_of_le hxd with rfl | hxd'
      · exact (min_le_right _ _).trans (by simp)
      · have := hL.2.2 x (by omega) hxd'
        exact (min_le_right _ _).trans (by nlinarith)

/-- The maximal members of a laminar family of intervals have disjoint interiors and contain every
member. -/
theorem rw_laminar_max (F : Finset (ℕ × ℕ)) (hle : ∀ I ∈ F, I.1 ≤ I.2)
    (hlam : ∀ I ∈ F, ∀ J ∈ F, RWIvLam I J) :
    ∃ G ⊆ F, (∀ I ∈ G, ∀ J ∈ G, I ≠ J → RWIvDisj I J) ∧ ∀ I ∈ F, ∃ J ∈ G, RWIvSub I J := by
  classical
  refine ⟨F.filter (fun I => ∀ J ∈ F, RWIvSub I J → I = J), filter_subset _ _, ?_, ?_⟩
  · intro I hI J hJ hIJ
    rw [mem_filter] at hI hJ
    rcases hlam I hI.1 J hJ.1 with h | h | h
    · exact absurd (hI.2 J hJ.1 h) hIJ
    · exact absurd (hJ.2 I hI.1 h).symm hIJ
    · exact h
  · intro I hI
    obtain ⟨J, hJA, hJmax⟩ := (F.filter (fun J => RWIvSub I J)).exists_max_image
      (fun J => J.2 - J.1) ⟨I, mem_filter.mpr ⟨hI, le_rfl, le_rfl⟩⟩
    rw [mem_filter] at hJA
    refine ⟨J, mem_filter.mpr ⟨hJA.1, fun J' hJ' hJJ' => ?_⟩, hJA.2⟩
    have hIJ' : RWIvSub I J' := ⟨le_trans hJJ'.1 hJA.2.1, le_trans hJA.2.2 hJJ'.2⟩
    have h1 := hJmax J' (mem_filter.mpr ⟨hJ', hIJ'⟩)
    have h2 := hle J hJA.1
    have h3 := hle J' hJ'
    have h4 := hJJ'.1
    have h5 := hJJ'.2
    ext <;> omega


/-- **Merging step of RW Proposition 6.4.** Finitely many long `H`- and `L`-excursions in `[0, m]` are
covered by finitely many tents with disjoint interiors, each of which contains one of the
excursions. -/
theorem rw64_tents {f : ℕ → ℝ} {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 2) {m : ℕ}
    (hinc : ∀ i < m, 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2) (Hs Ls : Finset (ℕ × ℕ))
    (hH : ∀ p ∈ Hs, RWHExc f u p.1 p.2 ∧ p.2 ≤ m ∧ 2 ≤ (u - s) * ((p.2 : ℝ) - p.1))
    (hL : ∀ p ∈ Ls, RWLExc f s p.1 p.2 ∧ p.2 ≤ m ∧ 2 ≤ (u - s) * ((p.2 : ℝ) - p.1)) :
    ∃ 𝒯 : Finset (ℕ × ℕ),
      (∀ T ∈ 𝒯, RWTent f s u T.1 T.2 ∧ T.2 ≤ m ∧ ∃ p ∈ Hs ∪ Ls, RWIvSub p T) ∧
      (∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → RWIvDisj T T') ∧ ∀ p ∈ Hs ∪ Ls, ∃ T ∈ 𝒯, RWIvSub p T := by
  classical
  obtain ⟨HG, hHGs, hHGdisj, hHGcov⟩ := rw_laminar_max Hs (fun p hp => (hH p hp).1.1.le)
    (fun p hp q hq => rwHExc_lam (hH p hp).1 (hH q hq).1)
  have hHG : ∀ h ∈ HG, RWHExc f u h.1 h.2 ∧ h.2 ≤ m ∧ 2 ≤ (u - s) * ((h.2 : ℝ) - h.1) :=
    fun h hh => hH h (hHGs hh)
  set LB := Ls.filter (fun p => ∀ h ∈ HG, ¬ (h.1 < p.1 ∧ p.1 < h.2)) with hLB
  set CC := ((HG ×ˢ Ls).filter (fun q => q.1.1 < q.2.1 ∧ q.2.1 < q.1.2 ∧ q.1.2 ≤ q.2.2)).image
    (fun q => (q.1.1, q.2.2)) with hCC
  set F := HG ∪ LB ∪ CC with hF
  have hmemF : ∀ I ∈ F, I ∈ HG ∨ (I ∈ Ls ∧ ∀ h ∈ HG, ¬ (h.1 < I.1 ∧ I.1 < h.2)) ∨
      ∃ h ∈ HG, ∃ p ∈ Ls, h.1 < p.1 ∧ p.1 < h.2 ∧ h.2 ≤ p.2 ∧ I = (h.1, p.2) := by
    intro I hI
    rw [hF, mem_union, mem_union] at hI
    rcases hI with (hI | hI) | hI
    · exact Or.inl hI
    · rw [hLB, mem_filter] at hI; exact Or.inr (Or.inl hI)
    · rw [hCC, mem_image] at hI
      obtain ⟨⟨h, p⟩, hq, rfl⟩ := hI
      rw [mem_filter, mem_product] at hq
      exact Or.inr (Or.inr ⟨h, hq.1.1, p, hq.1.2, hq.2.1, hq.2.2.1, hq.2.2.2, rfl⟩)
  -- laminarity of `F`, case by case
  have lamAA : ∀ h ∈ HG, ∀ h' ∈ HG, RWIvLam h h' := by
    intro h hh h' hh'
    by_cases heq : h = h'
    · subst heq; exact Or.inl ⟨le_rfl, le_rfl⟩
    · exact Or.inr (Or.inr (hHGdisj h hh h' hh' heq))
  have lamAB : ∀ h ∈ HG, ∀ q ∈ Ls, (∀ h ∈ HG, ¬ (h.1 < q.1 ∧ q.1 < h.2)) → RWIvLam h q := by
    intro h hh q hq hno
    have hno' := hno h hh
    have hHh := (hHG h hh).1
    have hLq := (hL q hq).1
    by_cases h1 : h.2 ≤ q.1
    · exact Or.inr (Or.inr (Or.inl h1))
    have h2 : q.1 ≤ h.1 := by
      by_contra h3; exact hno' ⟨by omega, by omega⟩
    by_cases h3 : q.2 ≤ h.1
    · exact Or.inr (Or.inr (Or.inr h3))
    by_cases h4 : h.2 ≤ q.2
    · exact Or.inl ⟨h2, h4⟩
    rcases Nat.eq_or_lt_of_le h2 with h5 | h5
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact (rw_not_cross hsu hLq hHh h5 (by omega) (by omega)).elim
  have lamAC : ∀ h' ∈ HG, ∀ h ∈ HG, ∀ p ∈ Ls, h.1 < p.1 → p.1 < h.2 → h.2 ≤ p.2 →
      RWIvLam h' (h.1, p.2) := by
    intro h' hh' h hh p hp h1 h2 h3
    by_cases heq : h' = h
    · subst heq; exact Or.inl ⟨le_rfl, h3⟩
    have hHh := (hHG h hh).1
    have hHh' := (hHG h' hh').1
    rcases hHGdisj h' hh' h hh heq with hd | hd
    · exact Or.inr (Or.inr (Or.inl hd))
    · by_cases h4 : p.2 ≤ h'.1
      · exact Or.inr (Or.inr (Or.inr h4))
      by_cases h5 : h'.2 ≤ p.2
      · exact Or.inl ⟨by simp only; have := hHh.1; omega, h5⟩
      · exact (rw_not_cross hsu (hL p hp).1 hHh' (by omega) (by omega) (by omega)).elim
  have lamBB : ∀ p ∈ Ls, ∀ q ∈ Ls, RWIvLam p q := fun p hp q hq =>
    rwLExc_lam (hL p hp).1 (hL q hq).1
  have lamBC : ∀ q ∈ Ls, (∀ h ∈ HG, ¬ (h.1 < q.1 ∧ q.1 < h.2)) → ∀ h ∈ HG, ∀ p ∈ Ls,
      h.1 < p.1 → p.1 < h.2 → h.2 ≤ p.2 → RWIvLam q (h.1, p.2) := by
    intro q hq hno h hh p hp h1 h2 h3
    have hno' := hno h hh
    have hLq := (hL q hq).1
    have hLp := (hL p hp).1
    rcases rwLExc_lam hLp hLq with hs' | hs' | hs'
    · have : q.1 ≤ h.1 := by
        by_contra h4; exact hno' ⟨by omega, by omega⟩
      exact Or.inr (Or.inl ⟨this, hs'.2⟩)
    · exact Or.inl ⟨by omega, hs'.2⟩
    · rcases hs' with hs' | hs'
      · exact Or.inr (Or.inr (Or.inr hs'))
      · (try simp only at hs')
        by_cases h4 : q.2 ≤ h.1
        · exact Or.inr (Or.inr (Or.inl h4))
        have h5 : q.1 ≤ h.1 := by
          by_contra h6; exact hno' ⟨by omega, by have := hLq.1; omega⟩
        rcases Nat.eq_or_lt_of_le h5 with h6 | h6
        · exact Or.inl ⟨by simp only; omega, by simp only; have := hLp.1; omega⟩
        · exact (rw_not_cross hsu hLq (hHG h hh).1 h6 (by omega) (by omega)).elim
  have lamCC1 : ∀ h ∈ HG, ∀ p ∈ Ls, h.1 < p.1 → p.1 < h.2 → h.2 ≤ p.2 →
      ∀ h' ∈ HG, ∀ p' ∈ Ls, h'.1 < p'.1 → p'.1 < h'.2 → h'.2 ≤ p'.2 → h.2 ≤ h'.1 →
      RWIvLam (h.1, p.2) (h'.1, p'.2) := by
    intro h hh p hp h1 h2 h3 h' hh' p' hp' h1' h2' h3' hd
    by_cases h4 : p.2 ≤ h'.1
    · exact Or.inr (Or.inr (Or.inl h4))
    have hLp := (hL p hp).1
    have hLp' := (hL p' hp').1
    rcases rwLExc_lam hLp hLp' with hs' | hs' | hs'
    · omega
    · exact Or.inr (Or.inl ⟨by simp only; omega, hs'.2⟩)
    · rcases hs' with hs' | hs'
      · (try simp only at hs')
        exact (rw_not_cross hsu hLp (hHG h' hh').1 (by omega) (by omega) (by omega)).elim
      · (try simp only at hs'); have := hLp'.1; omega
  have lamCC : ∀ h ∈ HG, ∀ p ∈ Ls, h.1 < p.1 → p.1 < h.2 → h.2 ≤ p.2 →
      ∀ h' ∈ HG, ∀ p' ∈ Ls, h'.1 < p'.1 → p'.1 < h'.2 → h'.2 ≤ p'.2 →
      RWIvLam (h.1, p.2) (h'.1, p'.2) := by
    intro h hh p hp h1 h2 h3 h' hh' p' hp' h1' h2' h3'
    by_cases heq : h = h'
    · subst heq
      rcases le_total p.2 p'.2 with h4 | h4
      · exact Or.inl ⟨le_rfl, h4⟩
      · exact Or.inr (Or.inl ⟨le_rfl, h4⟩)
    rcases hHGdisj h hh h' hh' heq with hd | hd
    · exact lamCC1 h hh p hp h1 h2 h3 h' hh' p' hp' h1' h2' h3' hd
    · exact (lamCC1 h' hh' p' hp' h1' h2' h3' h hh p hp h1 h2 h3 hd).symm
  have hlamF : ∀ I ∈ F, ∀ J ∈ F, RWIvLam I J := by
    intro I hI J hJ
    rcases hmemF I hI with hI' | ⟨hI1, hI2⟩ | ⟨h, hh, p, hp, h1, h2, h3, rfl⟩ <;>
    rcases hmemF J hJ with hJ' | ⟨hJ1, hJ2⟩ | ⟨h', hh', p', hp', h1', h2', h3', rfl⟩
    · exact lamAA I hI' J hJ'
    · exact lamAB I hI' J hJ1 hJ2
    · exact lamAC I hI' h' hh' p' hp' h1' h2' h3'
    · exact (lamAB J hJ' I hI1 hI2).symm
    · exact lamBB I hI1 J hJ1
    · exact lamBC I hI1 hI2 h' hh' p' hp' h1' h2' h3'
    · exact (lamAC J hJ' h hh p hp h1 h2 h3).symm
    · exact (lamBC J hJ1 hJ2 h hh p hp h1 h2 h3).symm
    · exact lamCC h hh p hp h1 h2 h3 h' hh' p' hp' h1' h2' h3'
  -- every member of `F` is a tent containing an excursion
  have htentF : ∀ I ∈ F, RWTent f s u I.1 I.2 ∧ I.2 ≤ m ∧ ∃ p ∈ Hs ∪ Ls, RWIvSub p I := by
    intro I hI
    rcases hmemF I hI with hI' | ⟨hI1, -⟩ | ⟨h, hh, p, hp, h1, h2, h3, rfl⟩
    · obtain ⟨hHI, hIm, hlen⟩ := hHG I hI'
      exact ⟨tent_of_rwHExc hu (fun i _ hi => hinc i (by omega)) hlen hHI, hIm,
        I, mem_union_left _ (hHGs hI'), le_rfl, le_rfl⟩
    · obtain ⟨hLI, hIm, hlen⟩ := hL I hI1
      exact ⟨tent_of_rwLExc hs (fun i _ hi => hinc i (by omega)) hlen hLI, hIm,
        I, mem_union_right _ hI1, le_rfl, le_rfl⟩
    · exact ⟨tent_of_rw_cross hsu (hHG h hh).1 (hL p hp).1 h1 h2 h3, (hL p hp).2.1,
        p, mem_union_right _ hp, h1.le, le_rfl⟩
  obtain ⟨𝒯, h𝒯F, h𝒯disj, h𝒯cov⟩ := rw_laminar_max F (fun I hI => (htentF I hI).1.1.le) hlamF
  refine ⟨𝒯, fun T hT => htentF T (h𝒯F hT), h𝒯disj, fun p hp => ?_⟩
  have hpF : ∃ I ∈ F, RWIvSub p I := by
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨h, hh, hph⟩ := hHGcov p hp
      exact ⟨h, mem_union_left _ (mem_union_left _ hh), hph⟩
    · by_cases hex : ∃ h ∈ HG, h.1 < p.1 ∧ p.1 < h.2
      · obtain ⟨h, hh, h1, h2⟩ := hex
        by_cases h3 : h.2 ≤ p.2
        · refine ⟨(h.1, p.2), mem_union_right _ ?_, h1.le, le_rfl⟩
          rw [hCC, mem_image]
          exact ⟨(h, p), mem_filter.mpr ⟨mem_product.mpr ⟨hh, hp⟩, h1, h2, h3⟩, rfl⟩
        · exact ⟨h, mem_union_left _ (mem_union_left _ hh), h1.le, by omega⟩
      · push Not at hex
        refine ⟨p, mem_union_left _ (mem_union_right _ ?_), le_rfl, le_rfl⟩
        rw [hLB, mem_filter]
        exact ⟨hp, fun h hh hc => by have := hex h hh hc.1; omega⟩
  obtain ⟨I, hIF, hpI⟩ := hpF
  obtain ⟨T, hT, hIT⟩ := h𝒯cov I hIF
  exact ⟨T, hT, le_trans hIT.1 hpI.1, le_trans hpI.2 hIT.2⟩

end

end Kolmogorov.PointToSet
