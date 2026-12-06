/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThm62

/-!
# Orponen–Shmerkin, Theorem 6.2 with `ε` uniform in the exponent

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Theorem 6.2 (text l. 1414–1420) as used in the
proof of Proposition 7.5 (l. 1655–1680), where it is applied to a `(δ, t̄)`-regular set for some
`t̄ ≥ t` with `ε = ε(s, t)`. Theorem 6.2 itself gives `ε = ε(s, t̄)`; this file shows that one `ε` and one
threshold work for all `t̄ ∈ [t, 2]`.

* `IsDyadicNonconcentrated.of_ge_exp`: a `(δ, t, C)`-set is a `(δ, s, C δ^{t-s})`-set for `s ≥ t`.
* `os_thm_62_unif`: compactness of `[t, 2]`; near `t'` the hypotheses for `t̄` imply those for `t'`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- A `(δ, t, C)`-set is a `(δ, s, C δ^{t - s})`-set when `s ≥ t`. -/
theorem IsDyadicNonconcentrated.of_ge_exp {n : ℕ} {s t C : ℝ} {P : Finset (ℤ × ℤ)}
    (hP : IsDyadicNonconcentrated n t C P) (hts : t ≤ s) :
    IsDyadicNonconcentrated n s (C * FrostmanDyadic.side n ^ (t - s)) P := by
  obtain ⟨hne, ht0, hC, hcount⟩ := hP
  have hn0 := FrostmanDyadic.side_pos n
  refine ⟨hne, by linarith, mul_nonneg hC (Real.rpow_nonneg hn0.le _), fun m hm Q => ?_⟩
  refine (hcount m hm Q).trans ?_
  have hm0 := FrostmanDyadic.side_pos m
  have hmn : FrostmanDyadic.side n ≤ FrostmanDyadic.side m := by
    unfold FrostmanDyadic.side; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h1 : FrostmanDyadic.side m ^ t = FrostmanDyadic.side m ^ s * FrostmanDyadic.side m ^ (t - s) := by
    rw [← Real.rpow_add hm0]; ring_nf
  have h2 : FrostmanDyadic.side m ^ (t - s) ≤ FrostmanDyadic.side n ^ (t - s) :=
    Real.rpow_le_rpow_of_nonpos hn0 hmn (by linarith)
  rw [h1]
  have hs : 0 ≤ FrostmanDyadic.side m ^ s := Real.rpow_nonneg hm0.le _
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  calc C * (FrostmanDyadic.side m ^ s * FrostmanDyadic.side m ^ (t - s)) * P.card
      = C * FrostmanDyadic.side m ^ (t - s) * FrostmanDyadic.side m ^ s * P.card := by ring
    _ ≤ C * FrostmanDyadic.side n ^ (t - s) * FrostmanDyadic.side m ^ s * P.card := by
        apply mul_le_mul_of_nonneg_right _ hP0
        apply mul_le_mul_of_nonneg_right _ hs
        exact mul_le_mul_of_nonneg_left h2 hC

/-- `side n ^ (-a) ≤ side n ^ (-b)` for `a ≤ b`. -/
theorem side_rpow_neg_le (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    FrostmanDyadic.side n ^ (-a) ≤ FrostmanDyadic.side n ^ (-b) := by
  have h0 := FrostmanDyadic.side_pos n
  have h1 : FrostmanDyadic.side n ≤ 1 := by
    unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)

/-- **Theorem 6.2, uniform in the exponent.** Let `0 < s < 1` and `s < t ≤ 2`. There are `ε > 0` and
`m₀` such that Theorem 6.2 holds with this `ε` at all levels `2m`, `m ≥ m₀`, for every exponent
`t̄ ∈ [t, 2]` in place of `t`. -/
theorem os_thm_62_unif {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m₀ : ℕ, ∀ tb : ℝ, t ≤ tb → tb ≤ 2 → ∀ m ≥ m₀,
      ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
      (∀ p ∈ P, OSUnitCell (2 * m) p) →
      IsDyadicNonconcentrated (2 * m) tb (FrostmanDyadic.side (2 * m) ^ (-ε)) P →
      ((P.image (osAnc m (2 * m))).card : ℝ) ≤ FrostmanDyadic.side (2 * m) ^ (-(tb / 2 + ε)) →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T) →
      (∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s (FrostmanDyadic.side (2 * m) ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side (2 * m) ^ (-(2 * s + ε)) < ((P.biUnion Tf).card : ℝ) := by
  have h : ∀ t' ∈ Set.Icc t 2, ∃ ε : ℝ, 0 < ε ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
      (∀ p ∈ P, OSUnitCell (2 * m) p) →
      IsDyadicNonconcentrated (2 * m) t' (FrostmanDyadic.side (2 * m) ^ (-ε)) P →
      ((P.image (osAnc m (2 * m))).card : ℝ) ≤ FrostmanDyadic.side (2 * m) ^ (-(t' / 2 + ε)) →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T) →
      (∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s (FrostmanDyadic.side (2 * m) ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side (2 * m) ^ (-(2 * s + ε)) < ((P.biUnion Tf).card : ℝ) :=
    fun t' ht' => os_thm_62 hs0 hs1 (lt_of_lt_of_le hst ht'.1) ht'.2
  choose! εf hεf m₀f hm₀f using h
  have hcover : Set.Icc t 2 ⊆ ⋃ i : Set.Icc t 2, Set.Ioo ((i : ℝ) - εf i / 2) (i + εf i / 2) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have := hεf x hx
    constructor <;> simp only <;> linarith
  obtain ⟨u, hu⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Set.Icc t 2 => Set.Ioo ((i : ℝ) - εf i / 2) (i + εf i / 2)) (fun _ => isOpen_Ioo) hcover
  have hune : u.Nonempty := by
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp (hu ⟨le_rfl, ht2⟩)
    exact ⟨i, hi⟩
  set ε := u.inf' hune (fun i => εf i / 4) with hεdef
  have hε : 0 < ε := by
    rw [hεdef, Finset.lt_inf'_iff]
    intro i _
    have := hεf i i.2
    linarith
  refine ⟨ε, hε, u.sup (fun i => m₀f i), fun tb htb htb2 m hm P Tf hP hPnc hPΔ hT hTnc => ?_⟩
  obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hu ⟨htb, htb2⟩)
  set t' : ℝ := (i : ℝ) with ht'
  have hεi := hεf i i.2
  have hεle : ε ≤ εf i / 4 := Finset.inf'_le _ hi
  have hδ0 := FrostmanDyadic.side_pos (2 * m)
  have hδ1 : FrostmanDyadic.side (2 * m) ≤ 1 := by
    unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hm' : m ≥ m₀f i := le_trans (Finset.le_sup (f := fun i : Set.Icc t 2 => m₀f (i : ℝ)) hi) hm
  obtain ⟨hti1, hti2⟩ := hti
  have hPnc' : IsDyadicNonconcentrated (2 * m) t' (FrostmanDyadic.side (2 * m) ^ (-εf i)) P := by
    rcases le_total t' tb with h | h
    · exact (hPnc.of_le_exp (by linarith [i.2.1]) h).mono_const
        (side_rpow_neg_le _ (by linarith))
    · refine (hPnc.of_ge_exp h).mono_const ?_
      rw [← Real.rpow_add hδ0]
      have := side_rpow_neg_le (2 * m) (a := ε + (t' - tb)) (b := εf i) (by linarith)
      convert this using 2; ring
  have hPΔ' : ((P.image (osAnc m (2 * m))).card : ℝ) ≤
      FrostmanDyadic.side (2 * m) ^ (-(t' / 2 + εf i)) :=
    hPΔ.trans (side_rpow_neg_le _ (by linarith))
  have hTnc' : ∀ p ∈ P, IsDyadicNonconcentrated (2 * m) s (FrostmanDyadic.side (2 * m) ^ (-εf i)) (Tf p) :=
    fun p hp => (hTnc p hp).mono_const (side_rpow_neg_le _ (by linarith))
  exact lt_of_le_of_lt (side_rpow_neg_le _ (by linarith))
    (hm₀f i i.2 m hm' P Tf hP hPnc' hPΔ' hT hTnc')

end

end Kolmogorov.PointToSet
