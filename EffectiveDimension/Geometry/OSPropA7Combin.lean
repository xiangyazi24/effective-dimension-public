/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSSmallSubset
import EffectiveDimension.Geometry.OSInductionCoarse

/-!
# Orponen–Shmerkin, Proposition A.7: the combinatorial reductions

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, proof of Proposition A.7 (text l. 2873–2945), before
the appeal to the projection theorem. Level `k` (`δ = 2⁻ᵏ`). Points are `(x, y) ∈ ℤ²` (`(xδ, yδ)` in the
plane), tubes are `(a, b) ∈ ℤ²` (the lines `X = (aδ) Y + bδ`), and the only incidence used is the
near-incidence (A.37): `|a y + b 2^k − x 2^k| ≤ c₀ 2^k`. One-dimensional sets `X ⊆ ℤ` are `(δ, s, C)`-sets when
`X × {0}` is.

* `card_filter_Icc_le`: a `(δ, s, C)`-set meets an integer interval of length `< L 2^{k-m}` in at most
  `(L+1) C 2^{-ms} |X|` points.
* `row_union_nonconc`: for fixed `y`, the union `T(y) = ∪_{x ∈ X_y} T(x, y)` has `|T(y)| ≳ δ^{-2s}` (bounded
  overlap) and is a `(δ, 2s)`-set (the paper's estimate of `|T(y) ∩ R|`).
* `exists_refinement`: the refinement `T̄` of tubes lying in many `T(y)`, and the set `Y'` of rows that keep
  a large part of `T̄`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Interval counts for one-dimensional `(δ, s, C)`-sets.** -/
theorem card_filter_Icc_le {k m : ℕ} (hm : m ≤ k) {s C : ℝ} {X : Finset ℤ}
    (hX : IsDyadicNonconcentrated k s C (X.image fun x => (x, (0 : ℤ)))) {lo hi : ℤ} {L : ℕ}
    (hL : hi - lo < L * 2 ^ (k - m)) :
    ((X.filter fun x => lo ≤ x ∧ x ≤ hi).card : ℝ) ≤ (L + 1) * (C * FrostmanDyadic.side m ^ s * X.card) := by
  classical
  set D : ℤ := 2 ^ (k - m) with hD
  have hD0 : 0 < D := by positivity
  have hsub : X.filter (fun x => lo ≤ x ∧ x ≤ hi) ⊆
      (Icc (lo / D) (lo / D + L)).biUnion (fun c => X.filter fun x => x / D = c) := by
    intro x hx
    obtain ⟨hxX, hlo, hhi⟩ := mem_filter.mp hx
    refine mem_biUnion.mpr ⟨x / D, mem_Icc.mpr ⟨Int.ediv_le_ediv hD0 hlo, ?_⟩, mem_filter.mpr ⟨hxX, rfl⟩⟩
    have h1 : x ≤ lo + L * D := by linarith
    have h2 := Int.ediv_le_ediv hD0 h1
    rwa [Int.add_mul_ediv_right _ _ hD0.ne'] at h2
  have hblock : ∀ c : ℤ, ((X.filter fun x => x / D = c).card : ℝ) ≤
      C * FrostmanDyadic.side m ^ s * X.card := by
    intro c
    have h := hX.2.2.2 m hm (c, 0)
    have hinj : Set.InjOn (fun x : ℤ => (x, (0 : ℤ))) (X : Set ℤ) := fun a _ b _ h => (Prod.mk.inj h).1
    have e1 : dyadicDescendants m k (X.image fun x => (x, (0 : ℤ))) (c, 0) =
        (X.filter fun x => x / D = c).image fun x => (x, (0 : ℤ)) := by
      ext p; simp only [dyadicDescendants, mem_filter, mem_image, os_dyadicAncestor_eq]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, he⟩
        exact ⟨x, ⟨hx, (Prod.mk.inj he).1⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rw [← hD, hxc]; simp
    have e2 : (X.image fun x => (x, (0 : ℤ))).card = X.card := card_image_of_injOn hinj
    rw [e1, card_image_of_injOn (hinj.mono (filter_subset _ _)), e2] at h
    exact h
  calc ((X.filter fun x => lo ≤ x ∧ x ≤ hi).card : ℝ)
      ≤ (((Icc (lo / D) (lo / D + L)).biUnion (fun c => X.filter fun x => x / D = c)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ Icc (lo / D) (lo / D + L), ((X.filter fun x => x / D = c).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c ∈ Icc (lo / D) (lo / D + L), C * FrostmanDyadic.side m ^ s * X.card :=
        sum_le_sum fun c _ => hblock c
    _ = (L + 1) * (C * FrostmanDyadic.side m ^ s * X.card) := by
        rw [sum_const, nsmul_eq_mul, Int.card_Icc]
        congr 1
        rw [show lo / D + L + 1 - lo / D = (L : ℤ) + 1 by ring]
        simp

/-- Integer bounds under division by a positive integer. -/
theorem int_ediv_bounds {D : ℤ} (hD : 0 < D) (v : ℤ) : v / D * D ≤ v ∧ v < (v / D + 1) * D :=
  ⟨Int.ediv_mul_le v hD.ne', Int.lt_ediv_add_one_mul_self v hD⟩

/-- The points `x` near-incident to a tube with `V = a y + b 2^k` lie in `[V/2^k − c₀, V/2^k + c₀]`. -/
theorem near_incident_range {D V x c : ℤ} (hD : 0 < D) (h : |V - x * D| ≤ c * D) :
    V / D - c ≤ x ∧ x ≤ V / D + c := by
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := int_ediv_bounds hD V
  constructor
  · by_contra hc; push Not at hc
    have : (x + c + 1) * D ≤ V / D * D := Int.mul_le_mul_of_nonneg_right (by omega) hD.le
    nlinarith
  · by_contra hc; push Not at hc
    have : (V / D + 1) * D ≤ (x - c) * D := Int.mul_le_mul_of_nonneg_right (by omega) hD.le
    nlinarith

theorem rpow_two_mul_eq {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : x ^ (2 * s) = (x ^ s) ^ 2 := by
  rw [mul_comm, Real.rpow_mul hx, Real.rpow_two]

/-- **The rows `T(y)`** (proof of Proposition A.7): bounded overlap gives `|T(y)| ≳ δ^{-2s}`, and the
interval count gives the `(δ, 2s)`-property. -/
theorem row_union_nonconc {k : ℕ} {s C N : ℝ} (hs : 0 ≤ s) (hC : 0 < C) {c₀ : ℕ} {y : ℤ}
    (hy0 : 0 ≤ y) (hy1 : y < 2 ^ k) {X : Finset ℤ}
    (hX : IsDyadicNonconcentrated k s C (X.image fun x => (x, (0 : ℤ))))
    (hXlow : 1 ≤ C * FrostmanDyadic.side k ^ s * X.card)
    (hXup : (X.card : ℝ) * FrostmanDyadic.side k ^ s ≤ N) (F : ℤ → Finset (ℤ × ℤ))
    (hF : ∀ x ∈ X, IsDyadicNonconcentrated k s C (F x) ∧ 1 ≤ C * FrostmanDyadic.side k ^ s * (F x).card ∧
      ((F x).card : ℝ) * FrostmanDyadic.side k ^ s ≤ N ∧
      ∀ T ∈ F x, |T.1 * y + T.2 * 2 ^ k - x * 2 ^ k| ≤ c₀ * 2 ^ k) :
    1 ≤ (2 * c₀ + 1) * C ^ 2 * FrostmanDyadic.side k ^ (2 * s) * (X.biUnion F).card ∧
      IsDyadicNonconcentrated k (2 * s) ((2 * c₀ + 4) * (2 * c₀ + 1) * C ^ 4 * N ^ 2)
        (X.biUnion F) := by
  classical
  set U := X.biUnion F with hU
  set D : ℤ := 2 ^ k with hD
  have hD0 : 0 < D := by positivity
  have hsk : 0 < FrostmanDyadic.side k ^ s := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos k) s
  have e2 := rpow_two_mul_eq (FrostmanDyadic.side_pos k).le s
  -- bounded overlap
  have hover : ∀ T ∈ U, (X.filter fun x => T ∈ F x).card ≤ 2 * c₀ + 1 := by
    intro T _
    have hsub : X.filter (fun x => T ∈ F x) ⊆
        Icc ((T.1 * y + T.2 * D) / D - c₀) ((T.1 * y + T.2 * D) / D + c₀) := by
      intro x hx
      obtain ⟨hxX, hTx⟩ := mem_filter.mp hx
      exact mem_Icc.mpr (near_incident_range hD0 ((hF x hxX).2.2.2 T hTx))
    refine (card_le_card hsub).trans (le_of_eq ?_)
    rw [Int.card_Icc]; omega
  have hsum : ∑ x ∈ X, (F x).card ≤ (2 * c₀ + 1) * U.card := by
    have h1 : ∑ x ∈ X, (F x).card = ∑ x ∈ X, (U.filter fun T => T ∈ F x).card := by
      refine sum_congr rfl fun x hx => ?_
      congr 1; ext T; simp only [mem_filter, hU, mem_biUnion]
      exact ⟨fun h => ⟨⟨x, hx, h⟩, h⟩, fun h => h.2⟩
    rw [h1, ← sum_card_filter_mem]
    calc ∑ T ∈ U, (X.filter fun x => T ∈ F x).card ≤ ∑ _T ∈ U, (2 * c₀ + 1) := sum_le_sum hover
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hUlow : 1 ≤ (2 * c₀ + 1) * C ^ 2 * FrostmanDyadic.side k ^ (2 * s) * U.card := by
    have h1 : (X.card : ℝ) ≤ ∑ x ∈ X, C * FrostmanDyadic.side k ^ s * ((F x).card : ℝ) := by
      calc (X.card : ℝ) = ∑ _x ∈ X, (1 : ℝ) := by simp
        _ ≤ _ := sum_le_sum fun x hx => (hF x hx).2.1
    have h2 : (∑ x ∈ X, ((F x).card : ℝ)) ≤ (2 * c₀ + 1) * U.card := by exact_mod_cast hsum
    rw [← mul_sum] at h1
    have hc : 0 ≤ C * FrostmanDyadic.side k ^ s := by positivity
    have h3 : (X.card : ℝ) ≤ C * FrostmanDyadic.side k ^ s * ((2 * c₀ + 1) * U.card) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hc)
    rw [e2]
    calc (1 : ℝ) ≤ C * FrostmanDyadic.side k ^ s * X.card := hXlow
      _ ≤ C * FrostmanDyadic.side k ^ s * (C * FrostmanDyadic.side k ^ s * ((2 * c₀ + 1) * U.card)) :=
          mul_le_mul_of_nonneg_left h3 hc
      _ = _ := by ring
  refine ⟨hUlow, ?_⟩
  have hUne : U.Nonempty := by
    rw [← card_pos]; by_contra h; push Not at h
    rw [Nat.le_zero.mp h] at hUlow; simp at hUlow; linarith
  refine ⟨hUne, by linarith, by positivity, fun m hm R => ?_⟩
  set J : ℤ := 2 ^ (k - m) with hJ
  have hJ0 : 0 < J := by positivity
  have hJD : J ≤ D := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k m)
  set L0 : ℤ := R.1 * J * y + R.2 * J * D with hL0
  -- the squares `x` with `T(x, y) ∩ R ≠ ∅` lie in an interval
  have hsub : dyadicDescendants m k U R ⊆ (X.filter fun x => L0 / D - c₀ ≤ x ∧
      x ≤ L0 / D + (2 * J + c₀)).biUnion (fun x => dyadicDescendants m k (F x) R) := by
    intro T hT
    obtain ⟨hTU, hTR⟩ := mem_filter.mp hT
    obtain ⟨x, hxX, hTx⟩ := mem_biUnion.mp hTU
    refine mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hxX, ?_⟩, mem_filter.mpr ⟨hTx, hTR⟩⟩
    rw [os_dyadicAncestor_eq] at hTR
    have hA := (Prod.mk.inj hTR).1; have hB := (Prod.mk.inj hTR).2
    obtain ⟨a1, a2⟩ := int_ediv_bounds hJ0 T.1
    obtain ⟨b1, b2⟩ := int_ediv_bounds hJ0 T.2
    rw [← hJ] at hA hB
    rw [hA] at a1 a2; rw [hB] at b1 b2
    have hinc := (hF x hxX).2.2.2 T hTx
    rw [abs_le] at hinc
    have hV1 : L0 ≤ T.1 * y + T.2 * D := by
      have : R.1 * J * y ≤ T.1 * y := Int.mul_le_mul_of_nonneg_right a1 hy0
      have : R.2 * J * D ≤ T.2 * D := Int.mul_le_mul_of_nonneg_right b1 hD0.le
      rw [hL0]; linarith
    have hV2 : T.1 * y + T.2 * D ≤ L0 + 2 * J * D := by
      have h1 : (T.1 - R.1 * J) * y ≤ J * D := by
        have : (T.1 - R.1 * J) * y ≤ J * y := Int.mul_le_mul_of_nonneg_right (by linarith) hy0
        have : J * y ≤ J * D := Int.mul_le_mul_of_nonneg_left (by rw [hD]; omega) hJ0.le
        linarith
      have h2 : (T.2 - R.2 * J) * D ≤ J * D := Int.mul_le_mul_of_nonneg_right (by linarith) hD0.le
      rw [hL0]; nlinarith
    have hx1 : L0 - c₀ * D ≤ x * D := by linarith
    have hx2 : x * D ≤ (L0 + 2 * J * D) + c₀ * D := by linarith
    obtain ⟨l1, l2⟩ := int_ediv_bounds hD0 L0
    constructor
    · by_contra hc; push Not at hc
      have : (x + c₀ + 1) * D ≤ L0 / D * D := Int.mul_le_mul_of_nonneg_right (by omega) hD0.le
      nlinarith
    · by_contra hc; push Not at hc
      have : (L0 / D + 1) * D ≤ (x - 2 * J - c₀) * D :=
        Int.mul_le_mul_of_nonneg_right (by omega) hD0.le
      nlinarith
  -- counting
  have hXI := card_filter_Icc_le (L := 2 * c₀ + 3) hm hX
    (lo := L0 / D - c₀) (hi := L0 / D + (2 * J + c₀)) (by push_cast; rw [← hJ]; nlinarith)
  have hsm : 0 ≤ FrostmanDyadic.side m ^ s := (Real.rpow_pos_of_pos (FrostmanDyadic.side_pos m) s).le
  have hFR : ∀ x ∈ X, ((dyadicDescendants m k (F x) R).card : ℝ) * FrostmanDyadic.side k ^ s ≤
      C * FrostmanDyadic.side m ^ s * N := by
    intro x hx
    have h := (hF x hx).1.2.2.2 m hm R
    have := mul_le_mul_of_nonneg_right h hsk.le
    calc ((dyadicDescendants m k (F x) R).card : ℝ) * FrostmanDyadic.side k ^ s
        ≤ C * FrostmanDyadic.side m ^ s * (F x).card * FrostmanDyadic.side k ^ s := this
      _ = C * FrostmanDyadic.side m ^ s * ((F x).card * FrostmanDyadic.side k ^ s) := by ring
      _ ≤ C * FrostmanDyadic.side m ^ s * N :=
          mul_le_mul_of_nonneg_left (hF x hx).2.2.1 (by positivity)
  set XI := X.filter fun x => L0 / D - c₀ ≤ x ∧ x ≤ L0 / D + (2 * J + c₀) with hXIdef
  have hcount : ((dyadicDescendants m k U R).card : ℝ) * FrostmanDyadic.side k ^ (2 * s) ≤
      (2 * c₀ + 4) * C ^ 2 * N ^ 2 * FrostmanDyadic.side m ^ (2 * s) := by
    have h1 : ((dyadicDescendants m k U R).card : ℝ) ≤
        ∑ x ∈ XI, ((dyadicDescendants m k (F x) R).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have h2 : (∑ x ∈ XI, ((dyadicDescendants m k (F x) R).card : ℝ)) * FrostmanDyadic.side k ^ s ≤
        XI.card * (C * FrostmanDyadic.side m ^ s * N) := by
      rw [sum_mul]
      calc ∑ x ∈ XI, ((dyadicDescendants m k (F x) R).card : ℝ) * FrostmanDyadic.side k ^ s
          ≤ ∑ _x ∈ XI, C * FrostmanDyadic.side m ^ s * N :=
            sum_le_sum fun x hx => hFR x (mem_filter.mp hx).1
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h3 : (XI.card : ℝ) * FrostmanDyadic.side k ^ s ≤
        (2 * c₀ + 4) * (C * FrostmanDyadic.side m ^ s * N) := by
      have := mul_le_mul_of_nonneg_right hXI hsk.le
      push_cast at this
      calc (XI.card : ℝ) * FrostmanDyadic.side k ^ s
          ≤ (2 * c₀ + 3 + 1) * (C * FrostmanDyadic.side m ^ s * X.card) * FrostmanDyadic.side k ^ s :=
            this
        _ = (2 * c₀ + 4) * (C * FrostmanDyadic.side m ^ s * (X.card * FrostmanDyadic.side k ^ s)) := by
            ring
        _ ≤ (2 * c₀ + 4) * (C * FrostmanDyadic.side m ^ s * N) := by gcongr
    have hN : 0 ≤ C * FrostmanDyadic.side m ^ s * N := by
      have : (0 : ℝ) ≤ N := le_trans (by positivity) hXup
      positivity
    rw [e2, rpow_two_mul_eq (FrostmanDyadic.side_pos m).le s]
    calc ((dyadicDescendants m k U R).card : ℝ) * (FrostmanDyadic.side k ^ s) ^ 2
        ≤ (∑ x ∈ XI, ((dyadicDescendants m k (F x) R).card : ℝ)) * FrostmanDyadic.side k ^ s *
            FrostmanDyadic.side k ^ s := by
          rw [sq, ← mul_assoc]; gcongr
      _ ≤ XI.card * (C * FrostmanDyadic.side m ^ s * N) * FrostmanDyadic.side k ^ s := by gcongr
      _ = (XI.card * FrostmanDyadic.side k ^ s) * (C * FrostmanDyadic.side m ^ s * N) := by ring
      _ ≤ (2 * c₀ + 4) * (C * FrostmanDyadic.side m ^ s * N) * (C * FrostmanDyadic.side m ^ s * N) := by
          gcongr
      _ = _ := by ring
  -- combine with the lower bound on `|U|`
  have hsk2 : 0 < FrostmanDyadic.side k ^ (2 * s) :=
    Real.rpow_pos_of_pos (FrostmanDyadic.side_pos k) _
  have hsm2 : 0 ≤ FrostmanDyadic.side m ^ (2 * s) :=
    (Real.rpow_pos_of_pos (FrostmanDyadic.side_pos m) _).le
  refine le_of_mul_le_mul_right ?_ hsk2
  calc ((dyadicDescendants m k U R).card : ℝ) * FrostmanDyadic.side k ^ (2 * s)
      ≤ (2 * c₀ + 4) * C ^ 2 * N ^ 2 * FrostmanDyadic.side m ^ (2 * s) := hcount
    _ = (2 * c₀ + 4) * C ^ 2 * N ^ 2 * FrostmanDyadic.side m ^ (2 * s) * 1 := (mul_one _).symm
    _ ≤ (2 * c₀ + 4) * C ^ 2 * N ^ 2 * FrostmanDyadic.side m ^ (2 * s) *
        ((2 * c₀ + 1) * C ^ 2 * FrostmanDyadic.side k ^ (2 * s) * U.card) :=
        mul_le_mul_of_nonneg_left hUlow (by positivity)
    _ = _ := by ring

/-- **The refinement `T̄` and the rows `Y'`** (proof of Proposition A.7). If each row `G y ⊆ T` is a
`(δ, 2s, C₂)`-set with `|G y| ≥ δ^{-2s}/C₁` and `|T| ≤ C δ^{-2s}`, the tubes lying in at least
`|Y|/(2CC₁)` rows form a `(δ, 2s, 8C²C₁²C₂)`-set `E`, and the rows `Y'` keeping `≥ δ^{-2s}/(4C₁)` tubes of `E`
satisfy `|Y| ≤ 4CC₁|Y'|`. -/
theorem exists_refinement {k : ℕ} {s τ C C₁ C₂ CY : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    {Y : Finset ℤ} (hY : IsDyadicNonconcentrated k τ CY (Y.image fun y => (y, (0 : ℤ))))
    (T : Finset (ℤ × ℤ)) (G : ℤ → Finset (ℤ × ℤ))
    (hG : ∀ y ∈ Y, G y ⊆ T ∧ IsDyadicNonconcentrated k (2 * s) C₂ (G y) ∧
      1 ≤ C₁ * FrostmanDyadic.side k ^ (2 * s) * (G y).card)
    (hT : (T.card : ℝ) * FrostmanDyadic.side k ^ (2 * s) ≤ C) :
    ∃ E ⊆ T, ∃ Y' ⊆ Y, Y'.Nonempty ∧
      IsDyadicNonconcentrated k τ (4 * C * C₁ * CY) (Y'.image fun y => (y, (0 : ℤ))) ∧
      IsDyadicNonconcentrated k (2 * s) (8 * C ^ 2 * C₁ ^ 2 * C₂) E ∧
      ∀ y ∈ Y', 1 ≤ 4 * C₁ * FrostmanDyadic.side k ^ (2 * s) * (E.filter fun T' => T' ∈ G y).card ∧
        (E.card : ℝ) ≤ 4 * C * C₁ * (E.filter fun T' => T' ∈ G y).card := by
  classical
  set σ := FrostmanDyadic.side k ^ (2 * s) with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos k) _
  have hinj : Set.InjOn (fun y : ℤ => (y, (0 : ℤ))) (Y : Set ℤ) := fun a _ b _ h => (Prod.mk.inj h).1
  have hYimg : (Y.image fun y => (y, (0 : ℤ))).card = Y.card := card_image_of_injOn hinj
  have hYne : Y.Nonempty := by
    obtain ⟨p, hp⟩ := hY.1; obtain ⟨y, hy, -⟩ := mem_image.mp hp; exact ⟨y, hy⟩
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  set f : ℤ × ℤ → ℕ := fun T' => (Y.filter fun y => T' ∈ G y).card with hf
  set E := T.filter fun T' => (Y.card : ℝ) ≤ 2 * C * C₁ * f T' with hE
  set GE : ℤ → Finset (ℤ × ℤ) := fun y => E.filter fun T' => T' ∈ G y with hGE
  have hET : E ⊆ T := filter_subset _ _
  -- double counting
  have hdc : ∀ A : Finset (ℤ × ℤ), ∑ y ∈ Y, (A.filter fun T' => T' ∈ G y).card = ∑ T' ∈ A, f T' :=
    fun A => (sum_card_filter_mem A Y G).symm
  have hGT : ∀ y ∈ Y, (T.filter fun T' => T' ∈ G y) = G y := fun y hy => by
    ext T'; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(hG y hy).1 h, h⟩⟩
  -- `σ Σ_y |G y ∩ E| ≥ |Y| / (2 C₁)`
  have hS : (Y.card : ℝ) ≤ C₁ * σ * ∑ y ∈ Y, ((G y).card : ℝ) := by
    rw [mul_sum]
    calc (Y.card : ℝ) = ∑ _y ∈ Y, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun y hy => (hG y hy).2.2
  have hsplit : (∑ y ∈ Y, ((G y).card : ℝ)) ≤ ∑ y ∈ Y, ((GE y).card : ℝ) +
      T.card * (Y.card / (2 * C * C₁)) := by
    have h1 : ∑ y ∈ Y, (G y).card = ∑ T' ∈ T, f T' := by
      rw [← hdc T]; exact sum_congr rfl fun y hy => by rw [hGT y hy]
    have h2 : ∑ y ∈ Y, (GE y).card = ∑ T' ∈ E, f T' := hdc E
    have h3 : (∑ T' ∈ T, (f T' : ℝ)) = ∑ T' ∈ E, (f T' : ℝ) +
        ∑ T' ∈ T.filter (fun T' => ¬ (Y.card : ℝ) ≤ 2 * C * C₁ * f T'), (f T' : ℝ) :=
      (sum_filter_add_sum_filter_not T _ _).symm
    have h4 : (∑ T' ∈ T.filter (fun T' => ¬ (Y.card : ℝ) ≤ 2 * C * C₁ * f T'), (f T' : ℝ)) ≤
        T.card * (Y.card / (2 * C * C₁)) := by
      calc (∑ T' ∈ T.filter (fun T' => ¬ (Y.card : ℝ) ≤ 2 * C * C₁ * f T'), (f T' : ℝ))
          ≤ ∑ _T' ∈ T.filter (fun T' => ¬ (Y.card : ℝ) ≤ 2 * C * C₁ * f T'),
              (Y.card / (2 * C * C₁)) := by
            refine sum_le_sum fun T' hT' => ?_
            have := (mem_filter.mp hT').2; push Not at this
            rw [le_div_iff₀ (by positivity)]; linarith
        _ ≤ ∑ _T' ∈ T, (Y.card / (2 * C * C₁) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h1' : (∑ y ∈ Y, ((G y).card : ℝ)) = ∑ T' ∈ T, (f T' : ℝ) := by exact_mod_cast h1
    have h2' : (∑ y ∈ Y, ((GE y).card : ℝ)) = ∑ T' ∈ E, (f T' : ℝ) := by exact_mod_cast h2
    rw [h1', h2', h3]; linarith
  have hlow : (Y.card : ℝ) ≤ 2 * C₁ * (σ * ∑ y ∈ Y, ((GE y).card : ℝ)) := by
    have hTσ : (T.card : ℝ) * σ * (Y.card / (2 * C * C₁)) ≤ Y.card / (2 * C₁) := by
      calc (T.card : ℝ) * σ * (Y.card / (2 * C * C₁)) ≤ C * (Y.card / (2 * C * C₁)) :=
            mul_le_mul_of_nonneg_right hT (by positivity)
        _ = Y.card / (2 * C₁) := by field_simp
    have := mul_le_mul_of_nonneg_left hsplit (by positivity : (0 : ℝ) ≤ C₁ * σ)
    have e : C₁ * σ * (Y.card / (2 * C₁)) = σ * Y.card / 2 := by field_simp
    have h5 : C₁ * σ * (T.card * (Y.card / (2 * C * C₁))) ≤ C₁ * (Y.card / (2 * C₁)) := by
      have := mul_le_mul_of_nonneg_left hTσ hC₁.le
      calc C₁ * σ * (T.card * (Y.card / (2 * C * C₁))) =
          C₁ * ((T.card : ℝ) * σ * (Y.card / (2 * C * C₁))) := by ring
        _ ≤ _ := this
    have e2 : C₁ * (Y.card / (2 * C₁)) = (Y.card : ℝ) / 2 := by field_simp
    nlinarith
  -- Markov for the rows
  have hfle : ∀ y ∈ Y, σ * ((GE y).card : ℝ) ≤ C := by
    intro y _
    have : ((GE y).card : ℝ) ≤ T.card := by exact_mod_cast card_le_card ((filter_subset _ _).trans hET)
    calc σ * ((GE y).card : ℝ) ≤ σ * T.card := mul_le_mul_of_nonneg_left this hσ0.le
      _ = T.card * σ := mul_comm _ _
      _ ≤ C := hT
  have hM := sum_le_filter_add Y (fun y => σ * ((GE y).card : ℝ)) (B := C)
    (θ := 1 / (4 * C₁)) (by positivity) hfle
  set Y' := Y.filter fun y => 1 / (4 * C₁) ≤ σ * ((GE y).card : ℝ) with hY'
  have hY'card : (Y.card : ℝ) ≤ 4 * C * C₁ * Y'.card := by
    rw [mul_sum] at hlow
    have e : 1 / (4 * C₁) * (Y.card : ℝ) = Y.card / (4 * C₁) := by ring
    rw [e] at hM
    have h1 : (Y.card : ℝ) ≤ 2 * C₁ * (C * Y'.card + Y.card / (4 * C₁)) :=
      hlow.trans (mul_le_mul_of_nonneg_left hM (by positivity))
    have e2 : 2 * C₁ * (C * Y'.card + Y.card / (4 * C₁)) = 2 * C * C₁ * Y'.card + Y.card / 2 := by
      field_simp; ring
    linarith
  have hY'ne : Y'.Nonempty := by
    rw [← card_pos]; by_contra h; push Not at h
    rw [Nat.le_zero.mp h, Nat.cast_zero, mul_zero] at hY'card; linarith
  have hrow : ∀ y ∈ Y', 1 ≤ 4 * C₁ * σ * (GE y).card := by
    intro y hy
    have := (mem_filter.mp hy).2
    rw [div_le_iff₀ (by positivity)] at this; linarith
  obtain ⟨y₀, hy₀⟩ := hY'ne
  have hEσ : 1 ≤ 4 * C₁ * σ * E.card := by
    have h1 := hrow y₀ hy₀
    have h2 : ((GE y₀).card : ℝ) ≤ E.card := by exact_mod_cast card_le_card (filter_subset _ _)
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * C₁ * σ)
    linarith
  have hEne : E.Nonempty := by
    rw [← card_pos]; by_contra h; push Not at h
    rw [Nat.le_zero.mp h, Nat.cast_zero, mul_zero] at hEσ; linarith
  refine ⟨E, hET, Y', filter_subset _ _, ⟨y₀, hy₀⟩, ?_, ?_, fun y hy => ⟨hrow y hy, ?_⟩⟩
  · -- `Y'` inherits nonconcentration
    have hsub : (Y'.image fun y => (y, (0 : ℤ))) ⊆ Y.image fun y => (y, (0 : ℤ)) :=
      image_subset_image (filter_subset _ _)
    have hY'img : (Y'.image fun y => (y, (0 : ℤ))).card = Y'.card :=
      card_image_of_injOn (hinj.mono (filter_subset _ _))
    have := IsDyadicNonconcentrated.of_subset hY hsub (image_nonempty.mpr ⟨y₀, hy₀⟩)
      (r := 4 * C * C₁) (by rw [hYimg, hY'img]; exact hY'card)
    exact this
  · -- `E` is a `(δ, 2s)`-set
    refine ⟨hEne, ?_, by positivity, fun m hm R => ?_⟩
    · obtain ⟨-, h2s, -⟩ := (hG y₀ (mem_filter.mp hy₀).1).2.1; exact h2s
    set ER := dyadicDescendants m k E R with hER
    have hsm : 0 ≤ FrostmanDyadic.side m ^ (2 * s) :=
      (Real.rpow_pos_of_pos (FrostmanDyadic.side_pos m) _).le
    have h1 : (ER.card : ℝ) * Y.card ≤ 2 * C * C₁ * ∑ T' ∈ ER, (f T' : ℝ) := by
      rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, sum_mul]
      refine sum_le_sum fun T' hT' => ?_
      have := (mem_filter.mp ((filter_subset _ _) hT')).2
      simp only [Nat.cast_one, one_mul]; exact this
    have h2 : ∑ T' ∈ ER, (f T' : ℝ) ≤ ∑ y ∈ Y, ((dyadicDescendants m k (G y) R).card : ℝ) := by
      have := hdc ER
      have h' : (∑ T' ∈ ER, (f T' : ℝ)) = ∑ y ∈ Y, ((ER.filter fun T' => T' ∈ G y).card : ℝ) := by
        exact_mod_cast this.symm
      rw [h']
      refine sum_le_sum fun y _ => ?_
      exact_mod_cast card_le_card fun T' hT' => by
        obtain ⟨hT'1, hT'2⟩ := mem_filter.mp hT'
        exact mem_filter.mpr ⟨hT'2, (mem_filter.mp hT'1).2⟩
    have h3 : ∑ y ∈ Y, ((dyadicDescendants m k (G y) R).card : ℝ) ≤
        Y.card * (C₂ * FrostmanDyadic.side m ^ (2 * s) * (C / σ)) := by
      calc ∑ y ∈ Y, ((dyadicDescendants m k (G y) R).card : ℝ)
          ≤ ∑ _y ∈ Y, C₂ * FrostmanDyadic.side m ^ (2 * s) * (C / σ) := by
            refine sum_le_sum fun y hy => ?_
            refine ((hG y hy).2.1.2.2.2 m hm R).trans ?_
            have : ((G y).card : ℝ) ≤ C / σ := by
              rw [le_div_iff₀ hσ0]
              have : ((G y).card : ℝ) ≤ T.card := by exact_mod_cast card_le_card (hG y hy).1
              nlinarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h4 : (ER.card : ℝ) ≤ 2 * C * C₁ * (C₂ * FrostmanDyadic.side m ^ (2 * s) * (C / σ)) := by
      have := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
      have e : 2 * C * C₁ * (Y.card * (C₂ * FrostmanDyadic.side m ^ (2 * s) * (C / σ))) =
          (2 * C * C₁ * (C₂ * FrostmanDyadic.side m ^ (2 * s) * (C / σ))) * Y.card := by ring
      rw [e] at this
      exact le_of_mul_le_mul_right this hYc
    have e : 2 * C * C₁ * (C₂ * FrostmanDyadic.side m ^ (2 * s) * (C / σ)) =
        2 * C ^ 2 * C₁ * C₂ * FrostmanDyadic.side m ^ (2 * s) * (1 / σ) := by field_simp
    rw [e] at h4
    have h5 : 1 / σ ≤ 4 * C₁ * E.card := by
      rw [div_le_iff₀ hσ0]; linarith
    calc (ER.card : ℝ) ≤ 2 * C ^ 2 * C₁ * C₂ * FrostmanDyadic.side m ^ (2 * s) * (1 / σ) := h4
      _ ≤ 2 * C ^ 2 * C₁ * C₂ * FrostmanDyadic.side m ^ (2 * s) * (4 * C₁ * E.card) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  · -- `|E| ≤ 4 C C₁ |G y ∩ E|`
    have h1 := hrow y hy
    have hE : (E.card : ℝ) * σ ≤ C := by
      have : (E.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hET
      nlinarith
    nlinarith

end

end Kolmogorov.PointToSet
