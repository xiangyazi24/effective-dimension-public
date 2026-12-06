/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW41Block
import EffectiveDimension.Geometry.OSSmallSubset

/-!
# Ren–Wang, Theorem 4.1, middle range, core case

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Theorem 4.1 (text l. 1340–1400).

`renWang_theorem41_middle_blockScales`: for `0 ≤ s ≤ 1`, `s < t < 2 - s`, assuming Theorem 6.1 (`RWThm61`, the only
hypothesis), for every `ε > 0` there are `η > 0` and a block length `ℓ` such that at every large
scale `δ = 2^{-ℓ m}` a `(δ, t, δ^{-η})`-set `P` carrying a nice configuration
`(δ, s, δ^{-η}, M)` has `|T| ≥ M δ^{-(s+t)/2 + ε}`.

Proof, as in the paper:
1. Shrink `P` to a subset of size `≤ δ^{-t}` (`exists_small_nonconc_subset`), and uniformise it on
   the scales `ℓ i` (Lemma 7.3 of Orponen–Shmerkin), losing `(4ℓ + 2)^m ≤ δ^{-η_p/4}`.
2. The branching function `f = osLogf ℓ Nf` has increments in `[0, 2]`, `f(i) ≥ t i - η_p m` and
   `f(m) ≤ t m`, so Proposition 6.4 (`rw_prop_64`) gives disjoint blocks of total length
   `≥ (1 - ε₀ - K η_p) m`, each a tent or `ε₀`-linear.
3. The blocks and the gaps between them form a scale sequence (`rw_block_seq`); each block gets its
   type and its hypotheses from `rw41_block` (Lemma 6.6), the gaps are bad.
4. Proposition 6.7 (`rw_prop_67`) for the family `rwFamily`, and the bookkeeping
   `∑_j |I_j| g_j ≥ ((s + f(m))/2 - 3a/2 - δ) m` (`rw41_sum_lower`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The gain on the structured blocks, summed: a block of slope `σ_j` gains
`|I_j|((s + σ_j)/2 - δ)`, a gap gains `≥ 0`, and the gaps carry increments `≤ 2 |I_j|`. -/
theorem rw41_sum_lower {n m : ℕ} {e : ℕ → ℕ} (hstep : ∀ j < n, e j < e (j + 1)) (he0 : e 0 = 0)
    (hen : e n = m) {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hlip : ∀ j < n, f (e (j + 1)) - f (e j) ≤ 2 * ((e (j + 1) : ℝ) - e j))
    {G : Finset ℕ} (hG : G ⊆ range n) {g : ℕ → ℝ} {s δ a : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hgG : ∀ j ∈ G, ((e (j + 1) : ℝ) - e j) *
      ((s + (f (e (j + 1)) - f (e j)) / ((e (j + 1) : ℝ) - e j)) / 2 - δ) ≤
        ((e (j + 1) : ℝ) - e j) * g j)
    (hgB : ∀ j ∈ range n, j ∉ G → 0 ≤ ((e (j + 1) : ℝ) - e j) * g j)
    (hgood : (1 - a) * m ≤ ∑ j ∈ G, ((e (j + 1) : ℝ) - e j)) :
    (s * m + f m) / 2 - (s + 2) / 2 * a * m - δ * m ≤
      ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) * g j := by
  have hlen : ∀ j < n, (0 : ℝ) < (e (j + 1) : ℝ) - e j := fun j hj => by
    have : (e j : ℝ) < e (j + 1) := by exact_mod_cast hstep j hj
    linarith
  have htot : ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) = m := by
    rw [sum_range_sub (fun j => (e j : ℝ)), hen, he0]; simp
  have hftot : ∑ j ∈ range n, (f (e (j + 1)) - f (e j)) = f m := by
    rw [sum_range_sub (fun j => f (e j)), hen, he0, hf0, sub_zero]
  have hbl0 : 0 ≤ ∑ j ∈ range n \ G, ((e (j + 1) : ℝ) - e j) :=
    sum_nonneg fun j hj => (hlen j (mem_range.mp (mem_sdiff.mp hj).1)).le
  have hglbl := (sum_sdiff hG (f := fun j => ((e (j + 1) : ℝ) - e j))).trans htot
  have hfsplit := (sum_sdiff hG (f := fun j => f (e (j + 1)) - f (e j))).trans hftot
  have hgsplit := sum_sdiff hG (f := fun j => ((e (j + 1) : ℝ) - e j) * g j)
  have hBf : ∑ j ∈ range n \ G, (f (e (j + 1)) - f (e j)) ≤
      2 * ∑ j ∈ range n \ G, ((e (j + 1) : ℝ) - e j) := by
    rw [mul_sum]; exact sum_le_sum fun j hj => hlip j (mem_range.mp (mem_sdiff.mp hj).1)
  have hBg : 0 ≤ ∑ j ∈ range n \ G, ((e (j + 1) : ℝ) - e j) * g j :=
    sum_nonneg fun j hj => hgB j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  have hGg : ∑ j ∈ G, ((s * ((e (j + 1) : ℝ) - e j) + (f (e (j + 1)) - f (e j))) / 2 -
      δ * ((e (j + 1) : ℝ) - e j)) ≤ ∑ j ∈ G, ((e (j + 1) : ℝ) - e j) * g j := by
    refine sum_le_sum fun j hj => le_trans (le_of_eq ?_) (hgG j hj)
    have := (hlen j (mem_range.mp (hG hj))).ne'
    field_simp
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum] at hGg
  have h1 : (s + 2) * ((1 - a) * m) ≤ (s + 2) * ∑ j ∈ G, ((e (j + 1) : ℝ) - e j) :=
    mul_le_mul_of_nonneg_left hgood (by linarith)
  have h3 : δ * ∑ j ∈ range n \ G, ((e (j + 1) : ℝ) - e j) +
      δ * ∑ j ∈ G, ((e (j + 1) : ℝ) - e j) = δ * m := by rw [← mul_add, hglbl]
  have h2 : 0 ≤ δ * ∑ j ∈ range n \ G, ((e (j + 1) : ℝ) - e j) := mul_nonneg hδ hbl0
  linarith

/-- Splitting off an allowance in the exponent. -/
theorem rw41_rpow_allow {Λ a b x y z : ℝ} (hΛa : Λ * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ x)
    (hz : z = a + b) (hb : x + b ≤ y) : Λ * (2 : ℝ) ^ z ≤ (2 : ℝ) ^ y := by
  rw [hz, Real.rpow_add (by norm_num), ← mul_assoc]
  calc Λ * (2 : ℝ) ^ a * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ x * (2 : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hΛa (by positivity)
    _ = (2 : ℝ) ^ (x + b) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le one_le_two hb

/-- The constant `D = 2^{25} (K+1)^2 max(1, 1/c)` of Proposition 6.7 for `rwFamily`. -/
theorem rw41_D {c : ℝ} (hc : 0 < c) (K : ℕ) :
    2 ^ 25 * ((K : ℝ) + 1) ≤ 2 ^ 25 * ((K : ℝ) + 1) ^ 2 * max 1 (1 / c) ∧
    256 * ((K : ℝ) + 1) ^ 5 ≤ (2 ^ 25 * ((K : ℝ) + 1) ^ 2 * max 1 (1 / c)) ^ 3 ∧
    1 ≤ c * (2 ^ 25 * ((K : ℝ) + 1) ^ 2 * max 1 (1 / c)) ^ 6 ∧
    1 ≤ 2 ^ 25 * ((K : ℝ) + 1) ^ 2 * max 1 (1 / c) := by
  set Cc := max 1 (1 / c) with hCcdef
  have hCc1 : 1 ≤ Cc := le_max_left _ _
  have hCcc : 1 ≤ c * Cc := by
    have : 1 / c ≤ Cc := le_max_right _ _
    rw [div_le_iff₀ hc] at this; linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hsq : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ 2 ^ 25 * ((K : ℝ) + 1) ^ 2 := by nlinarith
  have hD25 : (2 : ℝ) ^ 25 * ((K : ℝ) + 1) ^ 2 ≤ 2 ^ 25 * ((K : ℝ) + 1) ^ 2 * Cc :=
    le_mul_of_one_le_right (by positivity) hCc1
  have hD1 : 1 ≤ 2 ^ 25 * ((K : ℝ) + 1) ^ 2 * Cc := hX1.trans hD25
  refine ⟨le_trans (by nlinarith) hD25, ?_, ?_, hD1⟩
  · have h5 : ((K : ℝ) + 1) ^ 5 ≤ ((K : ℝ) + 1) ^ 6 := pow_le_pow_right₀ hK1 (by norm_num)
    have h6 : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ 6 := by positivity
    calc 256 * ((K : ℝ) + 1) ^ 5 ≤ (2 : ℝ) ^ 75 * ((K : ℝ) + 1) ^ 6 := by nlinarith
      _ = ((2 : ℝ) ^ 25 * ((K : ℝ) + 1) ^ 2) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hD25 3
  · have hCD : Cc ≤ 2 ^ 25 * ((K : ℝ) + 1) ^ 2 * Cc := le_mul_of_one_le_left (by linarith) hX1
    have h6 : 2 ^ 25 * ((K : ℝ) + 1) ^ 2 * Cc ≤ (2 ^ 25 * ((K : ℝ) + 1) ^ 2 * Cc) ^ 6 :=
      le_self_pow₀ hD1 (by norm_num)
    have := mul_le_mul_of_nonneg_left (hCD.trans h6) hc.le
    linarith

private theorem rw41_uniformisation_log_bound {ℓ m : ℕ} {η ηp : ℝ}
    (hℓR : (0 : ℝ) < ℓ) (hmR : (1 : ℝ) ≤ m) (hηp : 0 < ηp)
    (hℓlog : 4 * (ℓ : ℝ) + 2 ≤ (2 : ℝ) ^ (ηp / 4 * ℓ))
    (hℓ2 : 2 ≤ (ℓ : ℝ) * ηp) (hηa : η ≤ ηp / 4) :
    Real.logb 2 ((4 * (ℓ : ℝ) + 2) ^ m * (2 * (2 : ℝ) ^ (η * ((ℓ * m : ℕ) : ℝ)))) / ℓ ≤ ηp * m := by
  have hNR : ((ℓ * m : ℕ) : ℝ) = ℓ * m := Nat.cast_mul _ _
  have h4 : (0 : ℝ) < 4 * ℓ + 2 := by positivity
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_mul (by norm_num) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_self_eq_one one_lt_two,
    div_le_iff₀ hℓR]
  have h5 : Real.logb 2 (4 * (ℓ : ℝ) + 2) ≤ ηp / 4 * ℓ := by
    calc Real.logb 2 (4 * (ℓ : ℝ) + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (ηp / 4 * ℓ)) :=
          Real.logb_le_logb_of_le one_lt_two h4 hℓlog
      _ = ηp / 4 * ℓ := Real.logb_rpow (by norm_num) (by norm_num)
  have h6 : (m : ℝ) * Real.logb 2 (4 * (ℓ : ℝ) + 2) ≤ m * (ηp / 4 * ℓ) :=
    mul_le_mul_of_nonneg_left h5 (by linarith)
  have h7 : 2 * 1 ≤ (ℓ : ℝ) * ηp * m := mul_le_mul hℓ2 hmR (by norm_num) (by positivity)
  have h8 : η * ((ℓ * m : ℕ) : ℝ) ≤ ηp / 4 * (ℓ * m) := by
    rw [hNR]; exact mul_le_mul_of_nonneg_right hηa (by positivity)
  linarith only [h6, h7, h8]

private theorem rw41_small_subset_card {N : ℕ} {t : ℝ} {P P₁ : Finset (ℤ × ℤ)}
    (hcell : ∀ p ∈ P, OSUnitCell N p)
    (hP₁sz : (P₁.card : ℝ) * FrostmanDyadic.side N ^ t ≤ (P.image (osAnc 0 N)).card) :
    (P₁.card : ℝ) ≤ (2 : ℝ) ^ (t * N) := by
  have himg : (P.image (osAnc 0 N)).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hb
    rw [osAnc_zero_of_unitCell (hcell p hp), osAnc_zero_of_unitCell (hcell p' hp')]
  have h1 : (P₁.card : ℝ) * (2 : ℝ) ^ (-(t * N)) ≤ 1 := by
    rw [← side_rpow_eq_two_rpow]; exact hP₁sz.trans (by exact_mod_cast himg)
  have h2 : (2 : ℝ) ^ (-(t * N)) * (2 : ℝ) ^ (t * N) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  calc (P₁.card : ℝ) = (P₁.card * (2 : ℝ) ^ (-(t * N))) * (2 : ℝ) ^ (t * N) := by
        rw [mul_assoc, h2, mul_one]
    _ ≤ 1 * (2 : ℝ) ^ (t * N) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

private theorem rw41_uniform_log_upper {ℓ m : ℕ} {t : ℝ}
    {P : Finset (ℤ × ℤ)} {Nf : ℕ → ℕ}
    (hℓ : 0 < ℓ) (hcell' : ∀ p ∈ P, OSUnitCell (ℓ * m) p)
    (hne' : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P)
    (hcard : (P.card : ℝ) ≤ (2 : ℝ) ^ (t * ((ℓ * m : ℕ) : ℝ))) :
    osLogf ℓ Nf m ≤ t * m := by
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hNR : ((ℓ * m : ℕ) : ℝ) = ℓ * m := Nat.cast_mul _ _
  have h1 := card_eq_prod_of_uniform hk (by simp only [Nat.mul_zero]) rfl hcell' hne' hU
  have h2 := prod_eq_rpow_logf (Nf := Nf) hℓ (Nat.zero_le m)
    (fun r hr => one_le_Nf_of_uniform hne' hU hr)
  rw [← range_eq_Ico, ← h1, osLogf_zero, sub_zero] at h2
  have h4 : (2 : ℝ) ^ ((ℓ : ℝ) * osLogf ℓ Nf m) ≤ (2 : ℝ) ^ (t * ((ℓ * m : ℕ) : ℝ)) := h2 ▸ hcard
  rw [Real.rpow_le_rpow_left_iff one_lt_two, hNR] at h4
  exact le_of_mul_le_mul_left (by linarith only [h4]) hℓR

/-- **Steps 1–2.** A subset `P'` of size `≤ δ^{-t}`, uniform on the scales `ℓ i`, whose branching
function satisfies `f(m) ≤ t m` and `f(i) ≥ t i - η_p m`. -/
theorem rw41_prep {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm1 : 1 ≤ m) {t η ηp : ℝ} (hηp : 0 < ηp)
    (hℓlog : 4 * (ℓ : ℝ) + 2 ≤ (2 : ℝ) ^ (ηp / 4 * ℓ)) (hℓ2 : 2 ≤ (ℓ : ℝ) * ηp)
    (hηa : η ≤ ηp / 4) {P : Finset (ℤ × ℤ)} (hcell : ∀ p ∈ P, OSUnitCell (ℓ * m) p)
    (hPnc : IsDyadicNonconcentrated (ℓ * m) t ((2 : ℝ) ^ (η * ((ℓ * m : ℕ) : ℝ))) P) :
    ∃ P' ⊆ P, P'.Nonempty ∧ ∃ Nf : ℕ → ℕ, OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P' ∧
      osLogf ℓ Nf m ≤ t * m ∧ ∀ i ≤ m, t * i - ηp * m ≤ osLogf ℓ Nf i := by
  set N := ℓ * m with hNdef
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set C := (2 : ℝ) ^ (η * (N : ℝ)) with hCdef
  -- a subset of size `≤ δ^{-t}`
  obtain ⟨P₁, hP₁P, hP₁nc, hP₁sz, -⟩ := exists_small_nonconc_subset hPnc
  have hne₁ : P₁.Nonempty := hP₁nc.1
  have hP₁card := rw41_small_subset_card hcell hP₁sz
  -- uniformisation on the scales `ℓ i`
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  obtain ⟨P', hP'P₁, hne', Nf, hU, hcard⟩ := os_uniform_subset (k := (ℓ * ·)) (n := m) hk rfl hne₁
  have hprod : (∏ i ∈ range m, (4 * ((ℓ * (i + 1) - ℓ * i : ℕ) : ℝ) + 2)) =
      (4 * (ℓ : ℝ) + 2) ^ m := by
    rw [← card_range m, ← prod_const]
    refine prod_congr (by rw [card_range]) fun i _ => ?_
    congr 2
    rw [Nat.mul_succ]; congr 1; omega
  rw [hprod] at hcard
  have hP'nc := hP₁nc.of_subset hP'P₁ hne' hcard
  have hcell' : ∀ p ∈ P', OSUnitCell N p := fun p hp => hcell p (hP₁P (hP'P₁ hp))
  refine ⟨P', hP'P₁.trans hP₁P, hne', Nf, hU, ?_, fun i hi => ?_⟩
  · exact rw41_uniform_log_upper hℓ hcell' hne' hU
      ((show (P'.card : ℝ) ≤ P₁.card by exact_mod_cast card_le_card hP'P₁).trans hP₁card)
  · have h := os_logf_lower hℓ hne' hcell' hU hP'nc hi
    have hlog := rw41_uniformisation_log_bound hℓR hmR hηp hℓlog hℓ2 hηa
    change Real.logb 2 ((4 * (ℓ : ℝ) + 2) ^ m * (2 * C)) / ℓ ≤ ηp * m at hlog
    linarith only [h, hlog]

private theorem rw41_block_exponent_bounds {ℓ m L q κη τ ε₀ η₁ Λ : ℝ} {L0 : ℕ}
    (hℓR : 0 < ℓ) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hΛ : 0 ≤ Λ) (hq0 : 0 ≤ q) (hη₁ : 0 ≤ η₁)
    (hτL : τ * m ≤ L)
    (hΛ4 : Λ * (2 : ℝ) ^ (ℓ * 4) ≤ (2 : ℝ) ^ (κη * (ℓ * m)))
    (hq : q = 1 / (2 * (L0 : ℝ) ^ 2)) (hε₀q : ε₀ ≤ q) (hε₀η : 2 * ε₀ ≤ η₁ / 2)
    (hκq : κη ≤ τ * q) (hκη₁ : κη ≤ τ * (η₁ / 2)) :
    Λ * (2 : ℝ) ^ (ℓ * (2 + ε₀ * L)) ≤ (2 : ℝ) ^ (ℓ * L / (L0 : ℝ) ^ 2) ∧
    Λ * (2 : ℝ) ^ (ℓ * (4 + 2 * ε₀ * L)) ≤ (2 : ℝ) ^ (η₁ * (ℓ * L)) := by
  have hKN : ∀ r, 0 ≤ r → κη ≤ τ * r → κη * (ℓ * m) ≤ r * (ℓ * L) := by
    intro r hr h
    calc κη * (ℓ * m) ≤ (τ * r) * (ℓ * m) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = r * ℓ * (τ * m) := by ring
      _ ≤ r * ℓ * L := mul_le_mul_of_nonneg_left hτL (by positivity)
      _ = _ := by ring
  have hΛ2 : Λ * (2 : ℝ) ^ (ℓ * 2) ≤ (2 : ℝ) ^ (κη * (ℓ * m)) :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) hΛ) hΛ4
  have hsemi : Λ * (2 : ℝ) ^ (ℓ * (2 + ε₀ * L)) ≤
      (2 : ℝ) ^ (ℓ * L / (L0 : ℝ) ^ 2) := by
    refine rw41_rpow_allow hΛ2 (b := ℓ * (ε₀ * L)) (by ring) ?_
    have h1 := hKN q hq0 hκq
    have h2 : ε₀ * (ℓ * L) ≤ q * (ℓ * L) :=
      mul_le_mul_of_nonneg_right hε₀q (mul_nonneg hℓR.le hL)
    have h3 : ℓ * L / (L0 : ℝ) ^ 2 = 2 * (q * (ℓ * L)) := by
      rw [hq]; field_simp
    rw [h3]; linarith only [h1, h2]
  have hreg : Λ * (2 : ℝ) ^ (ℓ * (4 + 2 * ε₀ * L)) ≤
      (2 : ℝ) ^ (η₁ * (ℓ * L)) := by
    refine rw41_rpow_allow hΛ4 (b := ℓ * (2 * ε₀ * L)) (by ring) ?_
    have h1 := hKN (η₁ / 2) (by positivity) hκη₁
    have h2 : (2 * ε₀) * (ℓ * L) ≤ η₁ / 2 * (ℓ * L) :=
      mul_le_mul_of_nonneg_right hε₀η (mul_nonneg hℓR.le hL)
    linarith only [h1, h2]
  exact ⟨hsemi, hreg⟩

/-- **One structured block, with the allowances checked.** `rw41_block` with the conditions on
`Λ` reduced to `Λ 2^{4ℓ} ≤ 2^{κη ℓ m}` and the block length `≥ τ m`. -/
theorem rw41_block_allow {ℓ m : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hne : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {c d : ℕ} (hdm : d ≤ m)
    {s ε₀ ε₁ η₁ Λ τ q κη : ℝ} {L0 m₁ : ℕ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε₀ : 0 ≤ ε₀)
    (hε₁ : 0 ≤ ε₁) (hΛ : 0 ≤ Λ) (hq0 : 0 ≤ q) (hη₁ : 0 ≤ η₁)
    (hblk : RWTent (osLogf ℓ Nf) s (2 - s) c d ∨ RWLinBlock (osLogf ℓ Nf) s (2 - s) ε₀ c d)
    (hτL : τ * m ≤ (d : ℝ) - c)
    (hΛ4 : Λ * (2 : ℝ) ^ ((ℓ : ℝ) * 4) ≤ (2 : ℝ) ^ (κη * (ℓ * m)))
    (hq : q = 1 / (2 * (L0 : ℝ) ^ 2)) (hε₀q : ε₀ ≤ q) (hε₀η : 2 * ε₀ ≤ η₁ / 2)
    (hκq : κη ≤ τ * q) (hκη₁ : κη ≤ τ * (η₁ / 2)) (hm₁ : (m₁ : ℝ) ≤ τ * m) :
    ∃ ty : RWBlockType, ∃ CB : ℝ, 1 ≤ CB ∧
      RWBlockHyp' (ℓ * c) (ℓ * d) (ℓ * m) s η₁ L0 m₁ ty
        ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) Λ CB P ∧
      ((d : ℝ) - c) * ((s + (osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) / 2 -
          (ε₀ / 2 + 36 / L0 + ε₁)) ≤
        ((d : ℝ) - c) * rwGain s ε₁ L0 ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) ty ∧
      rwLoss ty CB ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((d : ℝ) - c))) := by
  have hcd : c < d := by rcases hblk with h | h; exacts [h.1, h.1]
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hL : (0 : ℝ) ≤ (d : ℝ) - c := by
    have : (c : ℝ) < d := by exact_mod_cast hcd
    linarith
  have hcast : ((ℓ * d - ℓ * c : ℕ) : ℝ) = ℓ * ((d : ℝ) - c) := by
    rw [Nat.cast_sub (Nat.mul_le_mul_left ℓ hcd.le)]; push_cast; ring
  obtain ⟨hsemi, hreg⟩ := rw41_block_exponent_bounds (L0 := L0) hℓR
    (Nat.cast_nonneg m) hL hΛ hq0 hη₁ hτL hΛ4 hq hε₀q hε₀η hκq hκη₁
  rw [← hcast] at hsemi hreg
  have hm₁' : m₁ ≤ ℓ * d - ℓ * c := by
    have : (m₁ : ℝ) ≤ ((ℓ * d - ℓ * c : ℕ) : ℝ) := by
      rw [hcast]
      have : (d : ℝ) - c ≤ ℓ * ((d : ℝ) - c) := le_mul_of_one_le_left hL hℓ1
      linarith
    exact_mod_cast this
  exact rw41_block hℓ hne hU hdm hs0 hs1 hε₀ hε₁ hΛ hblk hsemi hreg hm₁'

end

end Kolmogorov.PointToSet
