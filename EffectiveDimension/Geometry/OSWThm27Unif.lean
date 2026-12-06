/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWThm27
import EffectiveDimension.Geometry.OSThm62Unif

/-!
# Orponen–Shmerkin–Wang, Theorem 2.7 with `ε` uniform in the tube exponent

Source: T. Orponen, P. Shmerkin, H. Wang, arXiv:2209.00348v1, Theorem 2.7 (text l. 400–415): "`ε` can be taken
uniform in any compact subset of `{(s, t) : s ∈ (0,1), t ∈ (s,2)}`". The bootstrap (Lemma 2.8, Corollary 2.18)
needs this in the tube exponent. It follows from Theorem 2.7 at single exponents by compactness, because
the hypotheses move in both directions: a `(δ, σ, C)`-family is a `(δ, σ', C)`-family for `σ' ≤ σ` and a
`(δ, σ', C δ^{σ - σ'})`-family for `σ' ≥ σ`. So near `σ'` the hypotheses at `σ` (with `ε/4`) give those at `σ'`
(with `ε`), and the conclusion at `σ'` gives the one at `σ`.

* `OSChartNonconc.of_le_exp`, `OSChartNonconc.of_ge_exp`, `OSChartNonconc.mono_const`;
* `osw_thm_27_unif`: one `ε` for all tube exponents in `[σ₀, σ₁]`, `0 < σ₀ ≤ σ₁ < 1`, `σ₁ < t`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem OSChartNonconc.mono_const {n : ℕ} {s C C' : ℝ} {Tx : Finset (Bool × (ℤ × ℤ))}
    (hT : OSChartNonconc n s C Tx) (hCC' : C ≤ C') : OSChartNonconc n s C' Tx := by
  obtain ⟨hne, hs, hC, hd⟩ := hT
  refine ⟨hne, hs, hC.trans hCC', fun c m hm Q => (hd c m hm Q).trans ?_⟩
  have := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le s
  gcongr

theorem OSChartNonconc.of_le_exp {n : ℕ} {s t C : ℝ} {Tx : Finset (Bool × (ℤ × ℤ))}
    (hT : OSChartNonconc n t C Tx) (hs0 : 0 ≤ s) (hst : s ≤ t) : OSChartNonconc n s C Tx := by
  obtain ⟨hne, ht, hC, hd⟩ := hT
  refine ⟨hne, hs0, hC, fun c m hm Q => (hd c m hm Q).trans ?_⟩
  have hsd := FrostmanDyadic.side_pos m
  have hs1 : FrostmanDyadic.side m ≤ 1 := by
    unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  have := Real.rpow_le_rpow_of_exponent_ge hsd hs1 hst
  gcongr

theorem OSChartNonconc.of_ge_exp {n : ℕ} {s t C : ℝ} {Tx : Finset (Bool × (ℤ × ℤ))}
    (hT : OSChartNonconc n t C Tx) (hts : t ≤ s) :
    OSChartNonconc n s (C * FrostmanDyadic.side n ^ (t - s)) Tx := by
  obtain ⟨hne, ht0, hC, hd⟩ := hT
  have hn0 := FrostmanDyadic.side_pos n
  refine ⟨hne, by linarith, mul_nonneg hC (Real.rpow_nonneg hn0.le _), fun c m hm Q => ?_⟩
  refine (hd c m hm Q).trans ?_
  have hm0 := FrostmanDyadic.side_pos m
  have hmn : FrostmanDyadic.side n ≤ FrostmanDyadic.side m := by
    unfold FrostmanDyadic.side; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h1 : FrostmanDyadic.side m ^ t = FrostmanDyadic.side m ^ s * FrostmanDyadic.side m ^ (t - s) := by
    rw [← Real.rpow_add hm0]; ring_nf
  have h2 : FrostmanDyadic.side m ^ (t - s) ≤ FrostmanDyadic.side n ^ (t - s) :=
    Real.rpow_le_rpow_of_nonpos hn0 hmn (by linarith)
  rw [h1]
  have hs : 0 ≤ FrostmanDyadic.side m ^ s := Real.rpow_nonneg hm0.le _
  have hP0 : (0 : ℝ) ≤ Tx.card := Nat.cast_nonneg _
  calc C * (FrostmanDyadic.side m ^ s * FrostmanDyadic.side m ^ (t - s)) * Tx.card
      = C * FrostmanDyadic.side m ^ (t - s) * FrostmanDyadic.side m ^ s * Tx.card := by ring
    _ ≤ C * FrostmanDyadic.side n ^ (t - s) * FrostmanDyadic.side m ^ s * Tx.card := by
        apply mul_le_mul_of_nonneg_right _ hP0
        apply mul_le_mul_of_nonneg_right _ hs
        exact mul_le_mul_of_nonneg_left h2 hC

/-- **OSW Theorem 2.7, uniform in the tube exponent.** For `0 < σ₀ ≤ σ₁ < 1` and `σ₁ < t ≤ 2` one `ε`
works for every tube exponent `σ ∈ [σ₀, σ₁]` (and the threshold depends only on the near-incidence
constant `K`). -/
theorem osw_thm_27_unif {σ₀ σ₁ t : ℝ} (h0 : 0 < σ₀) (h01 : σ₀ ≤ σ₁) (h1 : σ₁ < 1) (h1t : σ₁ < t)
    (ht2 : t ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ N₀ : ℕ, ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ σ₁ → ∀ N ≥ N₀,
      ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (Bool × (ℤ × ℤ))),
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t (FrostmanDyadic.side N ^ (-ε)) P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK N T.2 ∧ osNear N K (osChartPt T.1 p) T.2) →
      (∀ p ∈ P, OSChartNonconc N σ (FrostmanDyadic.side N ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side N ^ (-(2 * σ + ε)) ≤ ((P.biUnion Tf).card : ℝ) := by
  have h : ∀ σ' ∈ Set.Icc σ₀ σ₁, ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (Bool × (ℤ × ℤ))),
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t (FrostmanDyadic.side N ^ (-ε)) P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK N T.2 ∧ osNear N K (osChartPt T.1 p) T.2) →
      (∀ p ∈ P, OSChartNonconc N σ' (FrostmanDyadic.side N ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side N ^ (-(2 * σ' + ε)) ≤ ((P.biUnion Tf).card : ℝ) :=
    fun σ' hσ' => osw_thm_27 (lt_of_lt_of_le h0 hσ'.1) (lt_of_le_of_lt hσ'.2 h1)
      (lt_of_le_of_lt hσ'.2 h1t) ht2
  choose! εf hεf hNf using h
  have hcover : Set.Icc σ₀ σ₁ ⊆
      ⋃ i : Set.Icc σ₀ σ₁, Set.Ioo ((i : ℝ) - εf i / 4) (i + εf i / 4) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have := hεf x hx
    constructor <;> simp only <;> linarith
  obtain ⟨u, hu⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Set.Icc σ₀ σ₁ => Set.Ioo ((i : ℝ) - εf i / 4) (i + εf i / 4)) (fun _ => isOpen_Ioo) hcover
  have hune : u.Nonempty := by
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp (hu ⟨le_rfl, h01⟩)
    exact ⟨i, hi⟩
  set ε := u.inf' hune (fun i => εf i / 4) with hεdef
  have hε : 0 < ε := by
    rw [hεdef, Finset.lt_inf'_iff]
    intro i _
    have := hεf i i.2
    linarith
  refine ⟨ε, hε, fun K => ?_⟩
  choose! N₀f hN₀f using fun i (hi : i ∈ Set.Icc σ₀ σ₁) => hNf i hi K
  refine ⟨u.sup (fun i => N₀f i), fun σ hσ0 hσ1 N hN P Tf hP hPnc hT hTnc => ?_⟩
  obtain ⟨i, hi, hσi⟩ := Set.mem_iUnion₂.mp (hu ⟨hσ0, hσ1⟩)
  set σ' : ℝ := (i : ℝ) with hσ'
  have hεi := hεf i i.2
  have hεle : ε ≤ εf i / 4 := Finset.inf'_le _ hi
  have hδ0 := FrostmanDyadic.side_pos N
  have hN' : N ≥ N₀f i := le_trans (Finset.le_sup (f := fun i : Set.Icc σ₀ σ₁ => N₀f (i : ℝ)) hi) hN
  obtain ⟨hσi1, hσi2⟩ := hσi
  have hPnc' : IsDyadicNonconcentrated N t (FrostmanDyadic.side N ^ (-εf i)) P :=
    hPnc.mono_const (side_rpow_neg_le _ (by linarith))
  have hσ'0 : 0 ≤ σ' := by have := i.2.1; linarith
  have hTnc' : ∀ p ∈ P, OSChartNonconc N σ' (FrostmanDyadic.side N ^ (-εf i)) (Tf p) := by
    intro p hp
    rcases le_total σ' σ with h | h
    · exact ((hTnc p hp).of_le_exp hσ'0 h).mono_const (side_rpow_neg_le _ (by linarith))
    · refine ((hTnc p hp).of_ge_exp h).mono_const ?_
      rw [← Real.rpow_add hδ0]
      have := side_rpow_neg_le N (a := ε + (σ' - σ)) (b := εf i) (by linarith)
      convert this using 2; ring
  exact (side_rpow_neg_le _ (by linarith)).trans (hN₀f i i.2 N hN' P Tf hP hPnc' hT hTnc')

end

end Kolmogorov.PointToSet
