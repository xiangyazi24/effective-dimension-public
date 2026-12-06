/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW46Separate
import EffectiveDimension.Distance.RW51Induct

/-!
# Ren–Wang, Proposition 4.6: the pigeonholes on `a(T)`, `b(T)` and Lemma 4.8

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Proposition 4.6 (text l. 752–787).

For a refined configuration `(P6, T4)` at `δ = 2^{-n}`, `Δ = 2^{-μL0}` (uniform at the levels `μk`, separated
`Δ`-squares, item (1) of Lemma 4.8 for every tube, at most `B` points of one `Δ`-square on a tube (the paper's (17)),
and `|T4(p)| ≥ m`), with `N = 2n + 1`:

* `inc(T) ≤ B a(T)`, `a(T)` the number of `Δ`-squares with an incidence on `T`;
* one dyadic `b = 2^j` has `N_{Δ,b}(T) ≥ a(T)/N` (the counts lie in `[1, 4^n]`);
* one class `(log₂ a(T), j(T))` keeps `1/N²` of the incidences `≥ |P6| m`;
* with `α = 2^i/N`: `α < 2` gives the `M|P|` bound, `|P6| ≥ α b δ^{-1+2ε}` the `δ^{-1} M` bound, and otherwise
  Lemma 4.8 (`rw_lemma_51_const`) gives `|T|² ≳ (|P6| m)³ / |P6|²`, the `M^{3/2} |P|^{1/2}` bound
  (`rw46_pigeon`, stated without square roots).
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

theorem rw46_card_le_four_pow {n : ℕ} {P : Finset (ℤ × ℤ)} (hPu : ∀ p ∈ P, OSUnitCell n p) :
    P.card ≤ 4 ^ n := by
  have h := rwD_card_le_four_pow (r := n) le_rfl (P := P) (pos := id) hPu
  have e : rwD n n P id = P := by
    unfold rwD; simp [osAnc_self]
  rwa [e] at h

private theorem rw46_incidence_bound (l n : ℕ) (P6 : Finset (ℤ × ℤ)) (T4 : ℤ × ℤ → Finset (ℤ × ℤ)) (B : ℝ)
    (hB : ∀ T Q, ((P6.filter fun p => osAnc l n p = Q ∧ T ∈ T4 p).card : ℝ) ≤ B) :
    ∀ T, ((P6.filter fun p => T ∈ T4 p).card : ℝ) ≤ B * ((P6.filter fun p => T ∈ T4 p).image (osAnc l n)).card := by
  intro T
  have e : (P6.filter fun p => T ∈ T4 p).card = ∑ Q ∈ ((P6.filter fun p => T ∈ T4 p).image (osAnc l n)), ((P6.filter fun p => T ∈ T4 p).filter fun p => osAnc l n p = Q).card :=
    card_eq_sum_card_image _ _
  have hle : ∀ Q, ((((P6.filter fun p => T ∈ T4 p).filter fun p => osAnc l n p = Q).card : ℕ) : ℝ) ≤ B := by
    intro Q
    refine le_trans ?_ (hB T Q)
    have : ((P6.filter fun p => T ∈ T4 p).filter fun p => osAnc l n p = Q) ⊆
        P6.filter fun p => osAnc l n p = Q ∧ T ∈ T4 p := by
      intro p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.2, hp.1.2⟩
    exact_mod_cast card_le_card this
  calc ((P6.filter fun p => T ∈ T4 p).card : ℝ) = ∑ Q ∈ ((P6.filter fun p => T ∈ T4 p).image (osAnc l n)),
        ((((P6.filter fun p => T ∈ T4 p).filter fun p => osAnc l n p = Q).card : ℕ) : ℝ) := by
        rw [e]; push_cast; rfl
    _ ≤ ∑ _Q ∈ ((P6.filter fun p => T ∈ T4 p).image (osAnc l n)), B := sum_le_sum fun Q _ => hle Q
    _ = B * (((P6.filter fun p => T ∈ T4 p).image (osAnc l n))).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

private theorem rw46_dyadic_count (n : ℕ) (N : ℝ) (hNdef : N = 2 * n + 1) (hN0 : 0 < N) (S : ℤ × ℤ → Finset (ℤ × ℤ)) (cnt : ℤ × ℤ → ℤ × ℤ → ℕ)
    (hcnt1 : ∀ T, ∀ Q ∈ S T, 1 ≤ cnt T Q) (hcntle : ∀ T Q, cnt T Q ≤ 2 ^ (2 * n)) :
    ∀ T, ∃ j, j ≤ 2 * n ∧
      ((S T).card : ℝ) ≤ N * ((S T).filter fun Q => 2 ^ j ≤ cnt T Q).card := by
  intro T
  rcases (S T).eq_empty_or_nonempty with h0 | _
  · exact ⟨0, Nat.zero_le _, by rw [h0]; simp⟩
  have hmaps : ∀ Q ∈ S T, Nat.log 2 (cnt T Q) ∈ range (2 * n + 1) := by
    intro Q _
    refine mem_range.mpr (Nat.lt_succ_of_le ?_)
    calc Nat.log 2 (cnt T Q) ≤ Nat.log 2 (2 ^ (2 * n)) := Nat.log_mono_right (hcntle T Q)
      _ = 2 * n := Nat.log_pow (by norm_num) _
  have hb : (range (2 * n + 1)).card • (((S T).card : ℝ) / N) ≤ (S T).card := by
    rw [card_range, nsmul_eq_mul]
    have : ((2 * n + 1 : ℕ) : ℝ) = N := by rw [hNdef]; push_cast; ring
    rw [this, mul_div_cancel₀ _ hN0.ne']
  obtain ⟨j, hjmem, hjb⟩ :=
    exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps nonempty_range_add_one hb
  refine ⟨j, Nat.lt_succ_iff.mp (mem_range.mp hjmem), ?_⟩
  have hsub : (S T).filter (fun Q => Nat.log 2 (cnt T Q) = j) ⊆
      (S T).filter (fun Q => 2 ^ j ≤ cnt T Q) := by
    intro Q hQ
    obtain ⟨hQS, hQj⟩ := mem_filter.mp hQ
    refine mem_filter.mpr ⟨hQS, ?_⟩
    rw [← hQj]
    exact Nat.pow_log_le_self 2 (by have := hcnt1 T Q hQS; omega)
  have hsubR : (((S T).filter (fun Q => Nat.log 2 (cnt T Q) = j)).card : ℝ) ≤
      ((S T).filter (fun Q => 2 ^ j ≤ cnt T Q)).card := by exact_mod_cast card_le_card hsub
  calc ((S T).card : ℝ) = N * (((S T).card : ℝ) / N) := by field_simp
    _ ≤ N * ((S T).filter fun Q => 2 ^ j ≤ cnt T Q).card := by gcongr; exact hjb.trans hsubR

private theorem rw46_total_incidence (P6 : Finset (ℤ × ℤ)) (T4 : ℤ × ℤ → Finset (ℤ × ℤ)) (m : ℝ) (hmT : ∀ p ∈ P6, m ≤ ((T4 p).card : ℝ)) :
    (P6.card : ℝ) * m ≤ ∑ T ∈ P6.biUnion T4, ((P6.filter fun p => T ∈ T4 p).card : ℝ) := by
  have e := sum_card_filter_mem_biUnion (P := P6) T4
  have e' : ∑ T ∈ P6.biUnion T4, ((P6.filter fun p => T ∈ T4 p).card : ℝ) = ∑ p ∈ P6, ((T4 p).card : ℝ) := by exact_mod_cast e
  rw [e']
  calc (P6.card : ℝ) * m = ∑ _p ∈ P6, m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P6, ((T4 p).card : ℝ) := sum_le_sum hmT

private theorem rw46_class_incidence_bound (P m N B : ℝ) (i : ℕ) (𝒯 𝒯' : Finset (ℤ × ℤ)) (S : ℤ × ℤ → Finset (ℤ × ℤ)) (inc : ℤ × ℤ → ℕ)
    (hN0 : 0 < N) (hB0 : 0 ≤ B) (hincS : ∀ T, (inc T : ℝ) ≤ B * (S T).card)
    (hSi : ∀ T ∈ 𝒯', 2 ^ i ≤ (S T).card ∧ (S T).card < 2 ^ (i + 1))
    (hI : P * m ≤ ∑ T ∈ 𝒯, (inc T : ℝ))
    (hyb : (∑ T ∈ 𝒯, (inc T : ℝ)) / N ^ 2 ≤ ∑ T ∈ 𝒯', (inc T : ℝ)) :
    P * m ≤ N ^ 2 * (𝒯'.card * (2 * B * 2 ^ i)) := by
  have hup : ∑ T ∈ 𝒯', (inc T : ℝ) ≤ 𝒯'.card * (2 * B * 2 ^ i) := by
    calc ∑ T ∈ 𝒯', (inc T : ℝ) ≤ ∑ _T ∈ 𝒯', 2 * B * 2 ^ i := by
          refine sum_le_sum fun T hT => (hincS T).trans ?_
          have h2 : ((S T).card : ℝ) ≤ 2 * 2 ^ i := by
            have := (hSi T hT).2
            have : ((S T).card : ℝ) < 2 ^ (i + 1) := by exact_mod_cast this
            rw [pow_succ] at this; linarith
          nlinarith
      _ = 𝒯'.card * (2 * B * 2 ^ i) := by rw [sum_const, nsmul_eq_mul]
  have h1' : P * m / N ^ 2 ≤ 𝒯'.card * (2 * B * 2 ^ i) := by
    refine le_trans ?_ (hyb.trans hup)
    gcongr
  rw [div_le_iff₀ (by positivity)] at h1'
  linarith

private theorem rw46_cubic_bound (P m N B C5 E5 t u α : ℝ) (i j : ℕ)
    (hN0 : 0 < N) (hB0 : 0 ≤ B) (hC5 : 0 < C5) (hE50 : 0 ≤ E5)
    (hP0 : 0 ≤ P) (hm : 0 < m) (h𝒯0 : 0 ≤ t) (h𝒯'𝒯 : t ≤ u)
    (hα2 : 2 ≤ α) (hα : α = 2 ^ i / N) (h2j : (1 : ℝ) ≤ 2 ^ j)
    (hstar : P * m ≤ N ^ 2 * (t * (2 * B * 2 ^ i)))
    (hlem' : t * α ^ 3 * ((2 : ℝ) ^ j) ^ 2 ≤ C5 * P ^ 2 * E5) :
    (P * m) ^ 3 ≤ (2 * B * N ^ 2) ^ 3 * (C5 * N ^ 3 * P ^ 2 * E5) * u ^ 2 := by
  have hu : 0 ≤ u := h𝒯0.trans h𝒯'𝒯
  -- `|𝒯'| 2^{3i} ≤ C5 N³ |P6|² E5`
  have hcube : t * (2 ^ i) ^ 3 ≤ C5 * N ^ 3 * P ^ 2 * E5 := by
    have h3 : t * α ^ 3 ≤ C5 * P ^ 2 * E5 := by
      calc t * α ^ 3 = t * α ^ 3 * 1 := by ring
        _ ≤ t * α ^ 3 * ((2 : ℝ) ^ j) ^ 2 := by
            gcongr; exact one_le_pow₀ h2j
        _ ≤ _ := hlem'
    have e2 : (2 : ℝ) ^ i = N * α := by rw [hα, mul_div_cancel₀ _ hN0.ne']
    have e : t * (2 ^ i) ^ 3 = N ^ 3 * (t * α ^ 3) := by
      rw [e2]; ring
    rw [e]
    calc N ^ 3 * (t * α ^ 3) ≤ N ^ 3 * (C5 * P ^ 2 * E5) := by gcongr
      _ = C5 * N ^ 3 * P ^ 2 * E5 := by ring
  -- `Y³ ≤ Z |𝒯'|²` with `Y = |P6| m / (2BN²) ≤ |𝒯'| 2^i`
  have hY : P * m ≤ 2 * B * N ^ 2 * (t * 2 ^ i) := hstar.trans (le_of_eq (by ring))
  have hY0 : 0 ≤ P * m := mul_nonneg hP0 hm.le
  have hc3 : (P * m) ^ 3 ≤ (2 * B * N ^ 2) ^ 3 * (t * 2 ^ i) ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hY0 hY 3
  have hZ : (t * 2 ^ i) ^ 3 ≤ (C5 * N ^ 3 * P ^ 2 * E5) * t ^ 2 := by
    calc (t * 2 ^ i) ^ 3 = t ^ 2 * (t * (2 ^ i) ^ 3) := by ring
      _ ≤ t ^ 2 * (C5 * N ^ 3 * P ^ 2 * E5) := by gcongr
      _ = _ := by ring
  have hBN : 0 ≤ (2 * B * N ^ 2) ^ 3 := by positivity
  have hZ0 : 0 ≤ C5 * N ^ 3 * P ^ 2 * E5 := by positivity
  calc (P * m) ^ 3 ≤ (2 * B * N ^ 2) ^ 3 * (t * 2 ^ i) ^ 3 := hc3
    _ ≤ (2 * B * N ^ 2) ^ 3 * ((C5 * N ^ 3 * P ^ 2 * E5) * t ^ 2) := by gcongr
    _ ≤ (2 * B * N ^ 2) ^ 3 * ((C5 * N ^ 3 * P ^ 2 * E5) * u ^ 2) := by gcongr
    _ = _ := by ring

private theorem rw46_large_point_bound (P m N B E2 t u α : ℝ) (i j : ℕ)
    (hN0 : 0 < N) (hB0 : 0 ≤ B) (hP6pos : 0 < P) (hE2pos : 0 < E2)
    (h𝒯0 : 0 ≤ t) (h𝒯'𝒯 : t ≤ u) (hα2 : 2 ≤ α)
    (hα : α = 2 ^ i / N) (h2j : (1 : ℝ) ≤ 2 ^ j)
    (hab : α * 2 ^ j * E2 ≤ P)
    (hstar : P * m ≤ N ^ 2 * (t * (2 * B * 2 ^ i))) :
    m * E2 ≤ 2 * B * N ^ 3 * u := by
  -- `2^i ≤ N |P6| / E2`
  have h2iE : (2 : ℝ) ^ i * E2 ≤ N * P := by
    have : α * E2 ≤ P := by
      calc α * E2 = α * 1 * E2 := by ring
        _ ≤ α * 2 ^ j * E2 := by gcongr
        _ ≤ P := hab
    rw [hα] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0] at this
    linarith
  have key : P * (m * E2) ≤ P * (2 * B * N ^ 3 * t) := by
    calc P * (m * E2) = (P * m) * E2 := by ring
      _ ≤ N ^ 2 * (t * (2 * B * 2 ^ i)) * E2 := by gcongr
      _ = N ^ 2 * t * 2 * B * (2 ^ i * E2) := by ring
      _ ≤ N ^ 2 * t * 2 * B * (N * P) := by gcongr
      _ = P * (2 * B * N ^ 3 * t) := by ring
  have := le_of_mul_le_mul_left key hP6pos
  calc m * E2 ≤ 2 * B * N ^ 3 * t := this
    _ ≤ 2 * B * N ^ 3 * u := by gcongr

/-- **Step 8.** -/
theorem rw46_pigeon {L0 : ℕ} (hL0 : 2 ≤ L0) : ∃ C5 : ℝ, 0 < C5 ∧
    ∀ (μ n : ℕ) (P6 : Finset (ℤ × ℤ)) (T4 : ℤ × ℤ → Finset (ℤ × ℤ)) (B m : ℝ),
    1 ≤ μ → μ * L0 + 5 ≤ n → P6.Nonempty → (∀ p ∈ P6, OSUnitCell n p) →
    (∀ k, 1 ≤ k → k ≤ L0 → RWUniform (μ * k) n P6 id) →
    (∀ i ∈ P6, ∀ i' ∈ P6, osAnc (μ * L0) n i ≠ osAnc (μ * L0) n i' →
      2 ≤ osDist (osAnc (μ * L0) n i) (osAnc (μ * L0) n i')) →
    (∀ p ∈ P6, ∀ T ∈ T4 p, OSSlopeOK n T ∧ osMeets n p T) →
    (∀ p ∈ P6, ∀ T ∈ T4 p, ∀ k, 1 ≤ k → k ≤ L0 → RWItem1 μ (μ * k) n P6 id T) →
    (∀ T Q, ((P6.filter fun p => osAnc (μ * L0) n p = Q ∧ T ∈ T4 p).card : ℝ) ≤ B) →
    0 < m → (∀ p ∈ P6, m ≤ ((T4 p).card : ℝ)) →
    (P6.card : ℝ) * m ≤ 4 * B * (2 * n + 1) ^ 3 * (P6.biUnion T4).card ∨
    m * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) ≤ 2 * B * (2 * n + 1) ^ 3 * (P6.biUnion T4).card ∨
    ((P6.card : ℝ) * m) ^ 3 ≤ (2 * B * (2 * n + 1) ^ 2) ^ 3 *
      (C5 * (2 * n + 1) ^ 3 * (P6.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0)) *
      ((P6.biUnion T4).card : ℝ) ^ 2 := by
  obtain ⟨C5, hC5, hlem⟩ := rw_lemma_51_const (ι := ℤ × ℤ) hL0
  refine ⟨C5, hC5, ?_⟩
  intro μ n P6 T4 B m hμ hn hne hPu hunif hsep hTs h1 hB hm hmT
  set l := μ * L0 with hl
  set 𝒯 := P6.biUnion T4 with h𝒯
  set N : ℝ := 2 * n + 1 with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hN0 : (0 : ℝ) < N := by linarith
  have hln : l ≤ n := by omega
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (hB (0, 0) (0, 0))
  have hP6card : P6.card ≤ 4 ^ n := rw46_card_le_four_pow hPu
  set inc : ℤ × ℤ → ℕ := fun T => (P6.filter fun p => T ∈ T4 p).card with hinc
  set S : ℤ × ℤ → Finset (ℤ × ℤ) := fun T => (P6.filter fun p => T ∈ T4 p).image (osAnc l n) with hS
  set cnt : ℤ × ℤ → ℤ × ℤ → ℕ := fun T Q => rwCellCount l n P6 id (fun i => osNear n 6 (id i) T) Q
    with hcnt
  -- `inc(T) ≤ B a(T)`
  have hincS : ∀ T, (inc T : ℝ) ≤ B * (S T).card := rw46_incidence_bound l n P6 T4 B hB
  -- the counts lie in `[1, 4^n]`
  have hcnt1 : ∀ T, ∀ Q ∈ S T, 1 ≤ cnt T Q := by
    intro T Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
    obtain ⟨hpP, hTp⟩ := mem_filter.mp hp
    have hnear : osNear n 6 p T := osNear_mono (by norm_num)
      (osNear_of_osMeets (hPu p hpP) (hTs p hpP T hTp).1 (hTs p hpP T hTp).2)
    apply card_pos.mpr
    exact ⟨p, mem_filter.mpr ⟨hpP, rfl, hnear⟩⟩
  have hcntle : ∀ T Q, cnt T Q ≤ 2 ^ (2 * n) := by
    intro T Q
    have : cnt T Q ≤ P6.card := card_le_card (filter_subset _ _)
    rw [pow_mul]; norm_num; exact this.trans hP6card
  have hSle : ∀ T, (S T).card ≤ 2 ^ (2 * n) := by
    intro T
    have hsub : S T ⊆ rwD l n P6 id := by
      intro Q hQ
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
      exact mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩
    have h4 := rwD_card_le_four_pow (r := l) hln (P := P6) (pos := id) hPu
    have h44 : 4 ^ l ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hln
    rw [pow_mul]; norm_num
    exact (card_le_card hsub).trans (h4.trans h44)
  -- one dyadic `b = 2^j` per tube
  have hj := rw46_dyadic_count n N hNdef hN0 S cnt hcnt1 hcntle
  choose jf hjf2 hjfS using hj
  -- total incidences
  have hI : (P6.card : ℝ) * m ≤ ∑ T ∈ 𝒯, (inc T : ℝ) := rw46_total_incidence P6 T4 m hmT
  -- the class pigeonhole
  set g : ℤ × ℤ → ℕ × ℕ := fun T => (Nat.log 2 (S T).card, jf T) with hg
  have hgmaps : ∀ T ∈ 𝒯, g T ∈ range (2 * n + 1) ×ˢ range (2 * n + 1) := by
    intro T _
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), mem_range.mpr (Nat.lt_succ_of_le (hjf2 T))⟩
    calc Nat.log 2 (S T).card ≤ Nat.log 2 (2 ^ (2 * n)) := Nat.log_mono_right (hSle T)
      _ = 2 * n := Nat.log_pow (by norm_num) _
  have hbig : (range (2 * n + 1) ×ˢ range (2 * n + 1)).card • ((∑ T ∈ 𝒯, (inc T : ℝ)) / N ^ 2) ≤
      ∑ T ∈ 𝒯, (inc T : ℝ) := by
    rw [card_product, card_range, nsmul_eq_mul]
    have : (((2 * n + 1) * (2 * n + 1) : ℕ) : ℝ) = N ^ 2 := by rw [hNdef]; push_cast; ring
    rw [this, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨y, -, hyb⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hgmaps
    ⟨(0, 0), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩⟩ hbig
  set 𝒯' := 𝒯.filter (fun T => g T = y) with h𝒯'
  set i := y.1 with hi
  set j := y.2 with hj
  have hmem𝒯 : ∀ T ∈ 𝒯', ∃ p ∈ P6, T ∈ T4 p := fun T hT => mem_biUnion.mp (mem_filter.mp hT).1
  have hgT : ∀ T ∈ 𝒯', Nat.log 2 (S T).card = i ∧ jf T = j := by
    intro T hT
    have := (mem_filter.mp hT).2
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hSpos : ∀ T ∈ 𝒯', 1 ≤ (S T).card := by
    intro T hT
    obtain ⟨p, hp, hTp⟩ := hmem𝒯 T hT
    exact card_pos.mpr ⟨osAnc l n p, mem_image_of_mem _ (mem_filter.mpr ⟨hp, hTp⟩)⟩
  have hSi : ∀ T ∈ 𝒯', 2 ^ i ≤ (S T).card ∧ (S T).card < 2 ^ (i + 1) := by
    intro T hT
    have h0 : (S T).card ≠ 0 := by have := hSpos T hT; omega
    rw [← (hgT T hT).1]
    exact ⟨Nat.pow_log_le_self 2 h0, Nat.lt_pow_succ_log_self (by norm_num) _⟩
  -- `(**)`: `|P6| m ≤ N² |𝒯'| 2B 2^i`
  have hstar := rw46_class_incidence_bound (P6.card : ℝ) m N B i 𝒯 𝒯' S inc hN0 hB0 hincS hSi hI hyb
  have h𝒯'𝒯 : (𝒯'.card : ℝ) ≤ 𝒯.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have h𝒯0 : (0 : ℝ) ≤ 𝒯'.card := Nat.cast_nonneg _
  have hP6pos : (0 : ℝ) < P6.card := by exact_mod_cast hne.card_pos
  have h2i : (0 : ℝ) < 2 ^ i := by positivity
  set α : ℝ := 2 ^ i / N with hα
  -- `α ≤ N_{Δ, 2^j}(T)` on `𝒯'`
  have hNc : ∀ T ∈ 𝒯', α ≤ rwNcount l n ((2 : ℝ) ^ j) P6 id (fun i => osNear n 6 (id i) T) := by
    intro T hT
    have h1T := hjfS T
    rw [(hgT T hT).2] at h1T
    have hsub : (S T).filter (fun Q => 2 ^ j ≤ cnt T Q) ⊆
        (P6.image fun i => osAnc l n (id i)).filter
          (fun Q => (2 : ℝ) ^ j ≤ (rwCellCount l n P6 id (fun i => osNear n 6 (id i) T) Q : ℝ)) := by
      intro Q hQ
      obtain ⟨hQS, hQj⟩ := mem_filter.mp hQ
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hQS
      refine mem_filter.mpr ⟨mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩, ?_⟩
      exact_mod_cast hQj
    have hc : (((S T).filter fun Q => 2 ^ j ≤ cnt T Q).card : ℝ) ≤
        rwNcount l n ((2 : ℝ) ^ j) P6 id (fun i => osNear n 6 (id i) T) := by
      unfold rwNcount; exact_mod_cast card_le_card hsub
    have hSi' : (2 : ℝ) ^ i ≤ (S T).card := by exact_mod_cast (hSi T hT).1
    rw [hα, div_le_iff₀ hN0]
    nlinarith
  by_cases hα2 : α < 2
  · left
    have h2iN : (2 : ℝ) ^ i < 2 * N := by rw [hα, div_lt_iff₀ hN0] at hα2; linarith
    calc (P6.card : ℝ) * m ≤ N ^ 2 * (𝒯'.card * (2 * B * 2 ^ i)) := hstar
      _ ≤ N ^ 2 * (𝒯'.card * (2 * B * (2 * N))) := by gcongr
      _ = 4 * B * N ^ 3 * 𝒯'.card := by ring
      _ ≤ 4 * B * N ^ 3 * 𝒯.card := by gcongr
  push Not at hα2
  set E2 : ℝ := (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) with hE2
  have hE2pos : 0 < E2 := by positivity
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  by_cases hab : (P6.card : ℝ) < α * 2 ^ j * E2
  · right; right
    have hlem' := hlem μ hμ n P6 id 𝒯' α ((2 : ℝ) ^ j) hn hPu hunif hsep
      (fun T hT => by obtain ⟨p, hp, hTp⟩ := hmem𝒯 T hT; exact (hTs p hp T hTp).1)
      (fun T hT k hk1 hk => by obtain ⟨p, hp, hTp⟩ := hmem𝒯 T hT; exact h1 p hp T hTp k hk1 hk)
      hα2 (by positivity) hab hNc
    obtain ⟨E5, hE5⟩ : ∃ E5 : ℝ, E5 = (2 : ℝ) ^ ((5 * n : ℝ) / L0) := ⟨_, rfl⟩
    rw [← hE5] at hlem'
    have hE50 : 0 ≤ E5 := by rw [hE5]; positivity
    rw [← hE5]
    exact rw46_cubic_bound (P6.card : ℝ) m N B C5 E5 𝒯'.card 𝒯.card α i j
      hN0 hB0 hC5 hE50 hP6pos.le hm h𝒯0 h𝒯'𝒯 hα2 hα h2j hstar hlem'
  · right; left
    exact rw46_large_point_bound (P6.card : ℝ) m N B E2 𝒯'.card 𝒯.card α i j
      hN0 hB0 hP6pos hE2pos h𝒯0 h𝒯'𝒯 hα2 hα h2j (le_of_not_gt hab) hstar

end

end Kolmogorov.PointToSet
