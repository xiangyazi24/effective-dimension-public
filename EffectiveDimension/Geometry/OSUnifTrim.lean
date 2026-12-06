/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSInductionCoarse

/-!
# Exact fibres at a coarse level

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, the pigeonholing behind (5.9) and (5.12) of the
proof of Theorem 5.2 (text l. 2218–2290), and T. Orponen, P. Shmerkin, arXiv:2106.03338v3,
Remark 5.5.

For a set `S` of level-`N` cells and a coarser level `a`, a dyadic class of fibre sizes
`osFib a N S V ∈ [2^k, 2^{k+1})` carries a `1/(K+1)` fraction of `S` (`exists_exact_class`); keeping
exactly `2^k` cells in `F` of these fibres gives a subset with exact fibres `2^k`
(`exists_exact_of_class`). `exists_exact_fibres` does this for one set, and
`exists_exact_fibres_family` for a family `S Q`, `Q ∈ D`: after discarding a `1/(K+1)²` fraction of
`D`, the subsets `S' Q` have the same fibre size `2^k`, the same number `F` of fibres, and
`|S Q| ≤ 4 (K+1) |S' Q|`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **A thick class of fibre sizes.** -/
theorem exists_exact_class (a N : ℕ) {K : ℕ} (S : Finset (ℤ × ℤ)) (hS : S.card ≤ 2 ^ K) :
    ∃ k ≤ K, ∃ G ⊆ S.image (osAnc a N), S.card ≤ (K + 1) * (2 * 2 ^ k) * G.card ∧
      ∀ V ∈ G, 2 ^ k ≤ osFib a N S V ∧ osFib a N S V < 2 * 2 ^ k := by
  classical
  have hw : ∀ V ∈ S.image (osAnc a N), Nat.log 2 (osFib a N S V) ≤ K := fun V _ =>
    log_two_le_of_le_two_pow (((sum_osFib_le_card a N S {V}).trans_eq' (by simp)).trans hS)
  obtain ⟨k, hk, hcls⟩ := exists_large_weighted_class (S.image (osAnc a N)) (osFib a N S)
    (fun V => Nat.log 2 (osFib a N S V)) K hw
  set G := (S.image (osAnc a N)).filter fun V => Nat.log 2 (osFib a N S V) = k with hG
  have hGb : ∀ V ∈ G, 2 ^ k ≤ osFib a N S V ∧ osFib a N S V < 2 * 2 ^ k := by
    intro V hV
    obtain ⟨hVi, hVk⟩ := mem_filter.mp hV
    rw [← hVk]; exact pow_log_bounds (osFib_ne_zero hVi)
  refine ⟨k, hk, G, filter_subset _ _, ?_, hGb⟩
  have htot : S.card = ∑ V ∈ S.image (osAnc a N), osFib a N S V := by
    rw [← card_filter_anc_mem a N S (S.image (osAnc a N))]
    congr 1; ext T; simp only [mem_filter, mem_image]
    exact ⟨fun h => ⟨h, T, h, rfl⟩, fun h => h.1⟩
  have h2 : ∑ V ∈ G, osFib a N S V ≤ (2 * 2 ^ k) * G.card := by
    calc ∑ V ∈ G, osFib a N S V ≤ ∑ _V ∈ G, 2 * 2 ^ k := sum_le_sum fun V hV => (hGb V hV).2.le
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [htot]
  calc _ ≤ (K + 1) * ∑ V ∈ G, osFib a N S V := hcls
    _ ≤ (K + 1) * ((2 * 2 ^ k) * G.card) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- **Exact fibres from a class.** -/
theorem exists_exact_of_class (a N k : ℕ) (S : Finset (ℤ × ℤ)) {G : Finset (ℤ × ℤ)}
    (hG : ∀ V ∈ G, 2 ^ k ≤ osFib a N S V) :
    ∃ S' ⊆ S, S'.card = 2 ^ k * G.card ∧ S'.image (osAnc a N) = G ∧
      ∀ V ∈ G, osFib a N S' V = 2 ^ k := by
  classical
  have hch : ∀ V ∈ G, ∃ F ⊆ S.filter (fun T => osAnc a N T = V), F.card = 2 ^ k :=
    fun V hV => exists_subset_card_eq (hG V hV)
  choose! F hFsub hFcard using hch
  have hFanc : ∀ V ∈ G, ∀ T ∈ F V, T ∈ S ∧ osAnc a N T = V := fun V hV T hT =>
    mem_filter.mp (hFsub V hV hT)
  have hdisj : (G : Set (ℤ × ℤ)).PairwiseDisjoint F := by
    intro V hV W hW hVW
    refine disjoint_left.2 fun T hTV hTW => hVW ?_
    rw [← (hFanc V hV T hTV).2, (hFanc W hW T hTW).2]
  refine ⟨G.biUnion F, fun T hT => ?_, ?_, ?_, ?_⟩
  · obtain ⟨V, hV, hTV⟩ := mem_biUnion.mp hT; exact (hFanc V hV T hTV).1
  · rw [card_biUnion hdisj, sum_congr rfl hFcard, sum_const, smul_eq_mul, mul_comm]
  · ext V; constructor
    · intro hV
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hV
      obtain ⟨W, hW, hTW⟩ := mem_biUnion.mp hT
      rw [(hFanc W hW T hTW).2]; exact hW
    · intro hV
      have hne : (F V).Nonempty := by
        rw [← card_pos, hFcard V hV]; exact Nat.one_le_two_pow
      obtain ⟨T, hT⟩ := hne
      exact mem_image.mpr ⟨T, mem_biUnion.mpr ⟨V, hV, hT⟩, (hFanc V hV T hT).2⟩
  · intro V hV
    rw [← hFcard V hV, osFib]
    congr 1
    ext T; simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨⟨W, hW, hTW⟩, hTV⟩
      rw [← hTV, (hFanc W hW T hTW).2]; exact hTW
    · intro hT
      exact ⟨⟨V, hV, hT⟩, (hFanc V hV T hT).2⟩

/-- Choosing `F'` of the fibres of a class. -/
theorem exists_exact_of_class_card (a N k : ℕ) (S : Finset (ℤ × ℤ)) {G : Finset (ℤ × ℤ)}
    (hG : ∀ V ∈ G, 2 ^ k ≤ osFib a N S V) {F' : ℕ} (hF' : F' ≤ G.card) :
    ∃ S' ⊆ S, S'.card = 2 ^ k * F' ∧ ∀ V ∈ S'.image (osAnc a N), osFib a N S' V = 2 ^ k := by
  classical
  obtain ⟨G', hG'G, hG'c⟩ := exists_subset_card_eq hF'
  obtain ⟨S', hS'S, hS'c, hS'img, hS'fib⟩ := exists_exact_of_class a N k S
    (G := G') fun V hV => hG V (hG'G hV)
  refine ⟨S', hS'S, by rw [hS'c, hG'c], fun V hV => hS'fib V ?_⟩
  rwa [hS'img] at hV

/-- **Exact fibres** for one set: `|S| ≤ 2(K+1)|S'|`. -/
theorem exists_exact_fibres (a N : ℕ) {K : ℕ} (S : Finset (ℤ × ℤ)) (hS : S.card ≤ 2 ^ K) :
    ∃ S' ⊆ S, ∃ k : ℕ, S.card ≤ 2 * (K + 1) * S'.card ∧
      ∀ V ∈ S'.image (osAnc a N), osFib a N S' V = 2 ^ k := by
  obtain ⟨k, -, G, -, hcard, hG⟩ := exists_exact_class a N S hS
  obtain ⟨S', hS'S, hS'c, hS'img, hS'fib⟩ := exists_exact_of_class a N k S (G := G)
    fun V hV => (hG V hV).1
  refine ⟨S', hS'S, k, ?_, fun V hV => hS'fib V (hS'img ▸ hV)⟩
  rw [hS'c]; calc S.card ≤ (K + 1) * (2 * 2 ^ k) * G.card := hcard
    _ = 2 * (K + 1) * (2 ^ k * G.card) := by ring

/-- **Exact fibres for a family**, with a common fibre size `2^k` and a common number `F` of
fibres. -/
theorem exists_exact_fibres_family {ι : Type*} [DecidableEq ι] (a N : ℕ) {K : ℕ} (D : Finset ι)
    (hD : D.Nonempty) (S : ι → Finset (ℤ × ℤ))
    (hS : ∀ Q ∈ D, (S Q).Nonempty ∧ (S Q).card ≤ 2 ^ K) :
    ∃ D' ⊆ D, ∃ S' : ι → Finset (ℤ × ℤ), ∃ k F : ℕ, D.card ≤ (K + 1) ^ 2 * D'.card ∧ 0 < F ∧
      ∀ Q ∈ D', S' Q ⊆ S Q ∧ (S' Q).card = 2 ^ k * F ∧ (S Q).card ≤ 4 * (K + 1) * (S' Q).card ∧
        ∀ V ∈ (S' Q).image (osAnc a N), osFib a N (S' Q) V = 2 ^ k := by
  classical
  have hcl : ∀ Q ∈ D, ∃ k ≤ K, ∃ G ⊆ (S Q).image (osAnc a N),
      (S Q).card ≤ (K + 1) * (2 * 2 ^ k) * G.card ∧
      ∀ V ∈ G, 2 ^ k ≤ osFib a N (S Q) V ∧ osFib a N (S Q) V < 2 * 2 ^ k :=
    fun Q hQ => exists_exact_class a N (S Q) (hS Q hQ).2
  choose! kQ hkQ GQ hGQsub hGQc hGQ using hcl
  -- pigeonhole the class index
  obtain ⟨k, -, hk⟩ := exists_large_weighted_class D (fun _ => 1) kQ K hkQ
  simp only [sum_const, smul_eq_mul, mul_one] at hk
  set D1 := D.filter fun Q => kQ Q = k with hD1
  -- pigeonhole the size of `S Q`
  have hlog : ∀ Q ∈ D1, Nat.log 2 (S Q).card ≤ K := fun Q hQ =>
    log_two_le_of_le_two_pow (hS Q (filter_subset _ _ hQ)).2
  obtain ⟨i, -, hi⟩ := exists_large_weighted_class D1 (fun _ => 1) (fun Q => Nat.log 2 (S Q).card)
    K hlog
  simp only [sum_const, smul_eq_mul, mul_one] at hi
  set D2 := D1.filter fun Q => Nat.log 2 (S Q).card = i with hD2
  have hD21 : D2 ⊆ D1 := filter_subset _ _
  have hD1D : D1 ⊆ D := filter_subset _ _
  have hDc : D.card ≤ (K + 1) ^ 2 * D2.card := by
    calc D.card ≤ (K + 1) * D1.card := hk
      _ ≤ (K + 1) * ((K + 1) * D2.card) := Nat.mul_le_mul_left _ hi
      _ = _ := by ring
  have hD2ne : D2.Nonempty := by
    rw [← card_pos]; have := hD.card_pos
    by_contra h; push Not at h; rw [Nat.le_zero.mp h, mul_zero] at hDc; omega
  have hD2k : ∀ Q ∈ D2, kQ Q = k := fun Q hQ => (mem_filter.mp (hD21 hQ)).2
  have hD2i : ∀ Q ∈ D2, 2 ^ i ≤ (S Q).card ∧ (S Q).card < 2 * 2 ^ i := by
    intro Q hQ
    rw [← (mem_filter.mp hQ).2]
    exact pow_log_bounds (hS Q (hD1D (hD21 hQ))).1.card_pos.ne'
  set F := D2.inf' hD2ne fun Q => (GQ Q).card with hF
  obtain ⟨Qm, hQm, hQmeq⟩ := exists_mem_eq_inf' hD2ne fun Q => (GQ Q).card
  have hFle : ∀ Q ∈ D2, F ≤ (GQ Q).card := fun Q hQ => inf'_le _ hQ
  have hiF : 2 ^ i ≤ (K + 1) * (2 * 2 ^ k) * F := by
    rw [hF, hQmeq]
    have := hGQc Qm (hD1D (hD21 hQm))
    rw [hD2k Qm hQm] at this
    exact (hD2i Qm hQm).1.trans this
  have hFpos : 0 < F := by
    by_contra h; push Not at h
    rw [Nat.le_zero.mp h, mul_zero] at hiF
    exact absurd hiF (by have := Nat.one_le_two_pow (n := i); omega)
  have hch : ∀ Q ∈ D2, ∃ S' ⊆ S Q, S'.card = 2 ^ k * F ∧
      ∀ V ∈ S'.image (osAnc a N), osFib a N S' V = 2 ^ k := by
    intro Q hQ
    have hG : ∀ V ∈ GQ Q, 2 ^ k ≤ osFib a N (S Q) V := fun V hV => by
      have := (hGQ Q (hD1D (hD21 hQ)) V hV).1; rwa [hD2k Q hQ] at this
    exact exists_exact_of_class_card a N k (S Q) hG (hFle Q hQ)
  choose! S' hS'sub hS'c hS'fib using hch
  refine ⟨D2, hD21.trans hD1D, S', k, F, hDc, hFpos, fun Q hQ =>
    ⟨hS'sub Q hQ, hS'c Q hQ, ?_, hS'fib Q hQ⟩⟩
  rw [hS'c Q hQ]
  have h1 := (hD2i Q hQ).2
  calc (S Q).card ≤ 2 * 2 ^ i := h1.le
    _ ≤ 2 * ((K + 1) * (2 * 2 ^ k) * F) := Nat.mul_le_mul_left _ hiF
    _ = 4 * (K + 1) * (2 ^ k * F) := by ring

end

end Kolmogorov.PointToSet
