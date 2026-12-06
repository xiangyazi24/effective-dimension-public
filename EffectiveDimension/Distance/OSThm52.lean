/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm52MultiscaleIteration

/-!
# Orponen–Shmerkin 2301.10199, Theorem 5.2 (dyadic form)

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Theorem 5.2 and its proof, (5.18)–(5.27)
(text l. 2220–2531).

**Theorem 5.2.** Let `0 < s ≤ 1`, `s ≤ t ≤ 2 - s` and `u < (s + t)/2`. There are `η > 0` and
`m₀` such that, for `n ≥ m₀` and `δ = 2^{-n}`: if `P` is a `(δ, t, δ^{-η})`-regular set of
`δ`-squares in `[0,1)²` and every `p ∈ P` carries a `(δ, s, δ^{-η})`-set `T(p)` of `M` dyadic
`δ`-tubes through `p`, then `|⋃_p T(p)| ≥ M δ^{-u}`.

The proof runs the construction of `os52_iter` with `J` steps of size `h = ⌊n/(J+1)⌋` and the
counting core `os_theorem52_quasiProduct` at the scale `Δ = 2^{-h}`, and bounds the exceptional set with
`prod_ge_of_exceptional`. The parameters are chosen in this order: `v = (u + (s+t)/2)/2`, `ε`
from `os_theorem52_quasiProduct`, `ε₁ = min(ε, (v-u)/8)`, `E₀ = ⌈6/ε₁⌉`, `J` with
`(v-u)(J+1)/4 ≥ v(E₀+2) + 1`, `η = ε₁/(4(J+2)²)`, and `n` large.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The count of exponents at the end of the proof of Theorem 5.2. -/
theorem os52_exponent {u δ ε hR JR E : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ)
    (hε8 : ε ≤ δ / 8) (hε1 : ε ≤ 1) (hh : 0 ≤ hR) (hhu : 2 * u ≤ δ * hR) (hE0 : 0 ≤ E)
    (hJ : (u + δ) * (E + 2) + 1 ≤ δ / 4 * (JR + 1)) :
    ε * hR + u * ((JR + 1) * hR + JR) ≤ (u + δ - 2 * ε) * hR * (JR - 1 - E) := by
  have hE2 : 0 ≤ E + 2 := by linarith
  have hJpos : 0 < JR + 1 := by
    by_contra hneg; push Not at hneg
    have : δ / 4 * (JR + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    nlinarith [mul_nonneg hu hE2, mul_nonneg hδ.le hE2]
  have hlt : δ * (E + 2) < δ * ((JR + 1) / 4) := by nlinarith [mul_nonneg hu hE2]
  have hlt' : E + 2 < (JR + 1) / 4 := lt_of_mul_lt_mul_left hlt hδ.le
  have hD : 0 ≤ JR - 1 - E := by linarith
  have h1 : (u + 3 * δ / 4) * (JR - 1 - E) * hR ≤ (u + δ - 2 * ε) * hR * (JR - 1 - E) := by
    have hle : u + 3 * δ / 4 ≤ u + δ - 2 * ε := by linarith
    have := mul_le_mul_of_nonneg_right hle (mul_nonneg hD hh)
    linarith [this]
  have h2 : u * (JR + 1) + δ / 2 * (JR + 1) + 1 ≤ (u + 3 * δ / 4) * (JR - 1 - E) := by
    nlinarith [mul_nonneg hδ.le hE2]
  have h3 : (u * (JR + 1) + δ / 2 * (JR + 1) + 1) * hR ≤ (u + 3 * δ / 4) * (JR - 1 - E) * hR :=
    mul_le_mul_of_nonneg_right h2 hh
  have h4 : u * JR ≤ δ / 2 * (JR + 1) * hR := by
    have := mul_le_mul_of_nonneg_right hhu hJpos.le
    nlinarith
  have h5 : ε * hR ≤ hR := by nlinarith
  nlinarith [h1, h3, h4, h5]

theorem two_rpow_natCast_pow (x : ℝ) (k : ℕ) : ((2 : ℝ) ^ x) ^ k = (2 : ℝ) ^ (x * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- The polynomial and concentration losses over the chosen levels fit within the
exponential budget for one step. -/
private theorem os52_iterated_loss {n K J h : ℕ} {ε η κ A C00 : ℝ}
    (hε : 0 < ε) (hn : (n : ℝ) ≤ ((J : ℝ) + 2) * h)
    (hKdef : K = 2 * n + 4) (hAdef : A = 2 ^ 21 * ((K : ℝ) + 1) ^ 7 * C00)
    (hC00def : C00 = (2 : ℝ) ^ (η * n))
    (hηdef : η = ε / (4 * ((J : ℝ) + 2) ^ 2))
    (hκdef : κ = ε / (4 * ((J : ℝ) + 2)))
    (hpoly : ((2 : ℝ) ^ 25 * (2 * (n : ℝ) + 5)) ^ (7 * (J + 2)) ≤
      (2 : ℝ) ^ (κ * n)) :
    A ^ (J + 2) ≤ (2 : ℝ) ^ (ε / 2 * h) := by
  have hKR : (K : ℝ) + 1 = 2 * (n : ℝ) + 5 := by rw [hKdef]; push_cast; ring
  have hbase : (2 : ℝ) ^ 21 * ((K : ℝ) + 1) ^ 7 ≤ ((2 : ℝ) ^ 25 * (2 * (n : ℝ) + 5)) ^ 7 := by
    rw [hKR, mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h1 : ((2 : ℝ) ^ 21 * ((K : ℝ) + 1) ^ 7) ^ (J + 2) ≤ (2 : ℝ) ^ (κ * n) := by
    refine le_trans (pow_le_pow_left₀ (by positivity) hbase _) ?_
    rw [← pow_mul]; exact hpoly
  have h2 : C00 ^ (J + 2) = (2 : ℝ) ^ (η * n * ((J + 2 : ℕ) : ℝ)) := by
    rw [hC00def, two_rpow_natCast_pow]
  have hexp : κ * n + η * n * ((J + 2 : ℕ) : ℝ) ≤ ε / 2 * h := by
    have e : κ * n + η * n * ((J + 2 : ℕ) : ℝ) = ε * n / (2 * ((J : ℝ) + 2)) := by
      rw [hκdef, hηdef]; push_cast; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hn hε.le
    nlinarith only [this]
  calc A ^ (J + 2) = ((2 : ℝ) ^ 21 * ((K : ℝ) + 1) ^ 7) ^ (J + 2) * C00 ^ (J + 2) := by
        rw [hAdef, mul_pow]
    _ ≤ (2 : ℝ) ^ (κ * n) * (2 : ℝ) ^ (η * n * ((J + 2 : ℕ) : ℝ)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 : ℝ) ^ (κ * n + η * n * ((J + 2 : ℕ) : ℝ)) := by rw [← Real.rpow_add two_pos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- The ceiling choice for `E₀` makes the exceptional-index threshold exceed the total
possible loss in the run. -/
private theorem os52_exceptional_threshold {h J E₀ : ℕ} {ε A X : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hh5 : 5 ≤ h) (hA1 : 1 ≤ A)
    (hAJ : A ^ (J + 2) ≤ (2 : ℝ) ^ (ε / 2 * h))
    (hE₀ : E₀ = ⌈6 / ε⌉₊) (hXdef : X = (2 : ℝ) ^ (ε / 2 * h)) :
    A ^ J * (2 : ℝ) ^ (h + 4) < X ^ (E₀ + 1) := by
  have hhR : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hpow : ε / 2 * (h : ℝ) ≤ h := by
    have hhalf : ε / 2 ≤ 1 := by linarith only [hε1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hhalf hhR
  have hAJh : A ^ J ≤ (2 : ℝ) ^ (h : ℝ) :=
    ((pow_le_pow_right₀ hA1 (by omega)).trans hAJ).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow)
  have hE6 : 6 / ε ≤ (E₀ : ℝ) := by rw [hE₀]; exact Nat.le_ceil _
  have hE3 : 3 ≤ ε / 2 * ((E₀ : ℝ) + 1) := by
    rw [div_le_iff₀ hε] at hE6
    nlinarith only [hE6, hε]
  rw [hXdef, two_rpow_natCast_pow, ← Real.rpow_natCast 2 (h + 4)]
  calc A ^ J * (2 : ℝ) ^ ((h + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (h : ℝ) * (2 : ℝ) ^ ((h + 4 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hAJh (by positivity)
    _ = (2 : ℝ) ^ ((h : ℝ) + ((h + 4 : ℕ) : ℝ)) := by rw [← Real.rpow_add two_pos]
    _ < (2 : ℝ) ^ (ε / 2 * h * ((E₀ + 1 : ℕ) : ℝ)) := by
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        have h5 : (5 : ℝ) ≤ h := by exact_mod_cast hh5
        have h3 := mul_le_mul_of_nonneg_right hE3 hhR
        push_cast
        linarith only [h3, h5]

/-- The ceiling in the step count provides the linear margin required in the exponent estimate. -/
private theorem os52_step_count_margin {u δ : ℝ} {E₀ J : ℕ} (hδ : 0 < δ)
    (hJdef : J = E₀ + 2 + ⌈4 * ((u + δ) * ((E₀ : ℝ) + 2) + 1) / δ⌉₊) :
    (u + δ) * ((E₀ : ℝ) + 2) + 1 ≤ δ / 4 * ((J : ℝ) + 1) := by
  have hc := Nat.le_ceil (4 * ((u + δ) * ((E₀ : ℝ) + 2) + 1) / δ)
  have hJR : (J : ℝ) = (E₀ : ℝ) + 2 + (⌈4 * ((u + δ) * ((E₀ : ℝ) + 2) + 1) / δ⌉₊ : ℝ) := by
    rw [hJdef]; push_cast; ring
  rw [div_le_iff₀ hδ] at hc
  have e : δ / 4 * ((J : ℝ) + 1) = δ / 4 * ((E₀ : ℝ) + 3) +
      (⌈4 * ((u + δ) * ((E₀ : ℝ) + 2) + 1) / δ⌉₊ : ℝ) * δ / 4 := by rw [hJR]; ring
  have hnn : 0 ≤ δ / 4 * ((E₀ : ℝ) + 3) := by positivity
  linarith only [hc, e, hnn]

/-- **Orponen–Shmerkin 2301.10199, Theorem 5.2** (dyadic form). -/
theorem os_thm_52 {s t u : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hst : s ≤ t) (ht2 : t ≤ 2 - s)
    (hu : u < (s + t) / 2) :
    ∃ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n →
      ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)) (M : ℕ),
      (∀ p ∈ P, OSUnitCell n p) → OSRegular n t ((2 : ℝ) ^ (η * n)) P →
      (∀ p ∈ P, IsDyadicNonconcentrated n s ((2 : ℝ) ^ (η * n)) (Tf p) ∧ (Tf p).card = M ∧
        ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T) → 0 < M →
      (M : ℝ) * (2 : ℝ) ^ (u * n) ≤ ((P.biUnion Tf).card : ℝ) := by
  classical
  have ht0 : 0 ≤ t := by linarith
  set u₁ := max u ((s + t) / 4) with hu₁
  have hu₁0 : 0 < u₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hu₁2 : u₁ < (s + t) / 2 := max_lt hu (by linarith)
  have huu : u ≤ u₁ := le_max_left _ _
  set δ := ((s + t) / 2 - u₁) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδdef]; linarith
  set v := u₁ + δ with hvdef
  have hv : v < (s + t) / 2 := by rw [hvdef, hδdef]; linarith
  obtain ⟨ε₀, hε₀, m₁, H⟩ := os_theorem52_quasiProduct hs0 hst ht2 hv
  set ε₁ := min ε₀ (δ / 8) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε₀ (by linarith)
  have hε₁δ : ε₁ ≤ δ / 8 := min_le_right _ _
  have hε₁ε₀ : ε₁ ≤ ε₀ := min_le_left _ _
  have hε₁1 : ε₁ ≤ 1 := by linarith
  set E₀ : ℕ := ⌈6 / ε₁⌉₊ with hE₀
  set J : ℕ := E₀ + 2 + ⌈4 * ((u₁ + δ) * ((E₀ : ℝ) + 2) + 1) / δ⌉₊ with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hJE : E₀ + 2 ≤ J := by omega
  set η := ε₁ / (4 * ((J : ℝ) + 2) ^ 2) with hηdef
  have hη : 0 < η := by positivity
  set κ := ε₁ / (4 * ((J : ℝ) + 2)) with hκdef
  obtain ⟨N₀, hN₀⟩ := os_poly_le_exp (7 * (J + 2)) 0 (show 0 < κ by positivity)
  set H₀ : ℕ := max (max m₁ (max 5 J)) ⌈2 * u₁ / δ⌉₊ with hH₀
  refine ⟨η, hη, max N₀ ((J + 1) * H₀), fun n hn P Tf M hPu hreg hTf hM => ?_⟩
  -- the step size `h`
  set h := n / (J + 1) with hhdef
  have hhH : H₀ ≤ h :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact le_of_max_le_right hn)
  have hh5 : 5 ≤ h := le_trans (by omega) hhH
  have hm₁ : m₁ ≤ h := le_trans (by omega) hhH
  have hJh : J ≤ h := le_trans (by omega) hhH
  have hhu : 2 * u₁ / δ ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hhH)
  have hJn : (J + 1) * h ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self n (J + 1)
  have hnJ : n ≤ (J + 1) * h + J := by
    have h1 := Nat.div_add_mod n (J + 1)
    have h2 := Nat.mod_lt n (show 0 < J + 1 by omega)
    rw [← hhdef] at h1
    omega
  have hn2 : n ≤ (J + 2) * h := by
    have : (J + 2) * h = (J + 1) * h + h := by ring
    omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hn2R : (n : ℝ) ≤ ((J : ℝ) + 2) * h := by exact_mod_cast hn2
  have hnJR : (n : ℝ) ≤ ((J : ℝ) + 1) * h + J := by exact_mod_cast hnJ
  -- the levels `N_j = n - j h`
  have hNs : ∀ j < J, n - j * h = n - (j + 1) * h + h := by
    intro j hj
    have hj' : (j + 1) * h ≤ n := (Nat.mul_le_mul_right h (by omega : j + 1 ≤ J + 1)).trans hJn
    rw [add_mul, one_mul] at hj' ⊢
    omega
  have hNJ : h ≤ n - J * h := by
    have := hJn
    rw [add_mul, one_mul] at this
    omega
  -- the constants
  set C00 : ℝ := (2 : ℝ) ^ (η * n) with hC00def
  have hC00 : 1 ≤ C00 := Real.one_le_rpow (by norm_num) (by positivity)
  set K : ℕ := 2 * n + 4 with hKdef
  set A : ℝ := 2 ^ 21 * ((K : ℝ) + 1) ^ 7 * C00 with hAdef
  have hA1 : 1 ≤ A := (os52_consts hC00 le_rfl).1
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hAJ := os52_iterated_loss hε₁0 hn2R hKdef hAdef hC00def hηdef hκdef
    (by simpa only [pow_zero, mul_one] using hN₀ n (le_of_max_le_left hn))
  have hAle : A ≤ (2 : ℝ) ^ (ε₁ / 2 * h) := (le_self_pow₀ hA1 (by omega)).trans hAJ
  set X : ℝ := (2 : ℝ) ^ (ε₁ / 2 * h) with hXdef
  have hX1 : 1 < X := Real.one_lt_rpow (by norm_num) (by positivity)
  have hAX1 : A * X ≤ (2 : ℝ) ^ (ε₁ * h) := by
    calc A * X ≤ X * X := mul_le_mul_of_nonneg_right hAle (by positivity)
      _ = (2 : ℝ) ^ (ε₁ * h) := by rw [hXdef, ← Real.rpow_add two_pos]; ring_nf
  have hε₀h : (2 : ℝ) ^ (ε₁ * h) ≤ (2 : ℝ) ^ (ε₀ * h) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hε₁ε₀ hhR.le)
  have hhalf : (2 : ℝ) ^ (ε₁ / 2 * h) ≤ (2 : ℝ) ^ (ε₁ * h) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith only [mul_nonneg hε₁0.le hhR.le])
  -- the sizes
  have hPK : P.card ≤ 2 ^ K :=
    (card_unitCells_le hPu).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hTK : (P.biUnion Tf).card ≤ 2 ^ K := by
    refine (card_tubes_union_le fun T hT => ?_).trans le_rfl
    obtain ⟨p, hp, hTp⟩ := mem_biUnion.mp hT
    exact ⟨p, hPu p hp, (hTf p hp).2.2 T hTp⟩
  -- run the construction
  obtain ⟨a, b, ha, hb0, hbn, hbJ, hdec, hgood, hfin⟩ :=
    os52_iter (N := fun j => n - j * h) (K := K) (by simp) hNs hNJ hJ1 hs0.le hs1 ht0 hC00 le_rfl
      hX1.le (hAJ.trans (hhalf.trans hε₀h)) (hAX1.trans hε₀h) (H h hm₁) hPu hreg hTf hM hPK hTK
  -- the gain `G` at the good indices
  have hA2X : A ^ 2 * X ≤ (2 : ℝ) ^ (2 * ε₁ * h) := by
    calc A ^ 2 * X = A * (A * X) := by ring
      _ ≤ (2 : ℝ) ^ (ε₁ * h) * (2 : ℝ) ^ (ε₁ * h) :=
          mul_le_mul (hAle.trans hhalf) hAX1 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * ε₁ * h) := by rw [← Real.rpow_add two_pos]; ring_nf
  have hA2Xpos : 0 < A ^ 2 * X := by positivity
  set G : ℝ := (2 : ℝ) ^ (v * h) / (A ^ 2 * X) with hGdef
  have hGlow : (2 : ℝ) ^ ((v - 2 * ε₁) * h) ≤ G := by
    rw [hGdef, le_div_iff₀ hA2Xpos]
    calc (2 : ℝ) ^ ((v - 2 * ε₁) * h) * (A ^ 2 * X)
        ≤ (2 : ℝ) ^ ((v - 2 * ε₁) * h) * (2 : ℝ) ^ (2 * ε₁ * h) :=
          mul_le_mul_of_nonneg_left hA2X (by positivity)
      _ = (2 : ℝ) ^ (v * h) := by rw [← Real.rpow_add two_pos]; ring_nf
  have hG1 : 1 ≤ G :=
    le_trans (Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith only [hvdef, hu₁0, hδ, hε₁δ]) hhR.le)) hGlow
  have hE := os52_exceptional_threshold hε₁0 hε₁1 hh5 hA1 hAJ hE₀ hXdef
  have hprod := prod_ge_of_exceptional (E0 := E₀) (B := (2 : ℝ) ^ (h + 4)) hA1 hX1 hG1 ha hb0 hbn
    hJ1 hbJ hdec (fun i hi hb => by
      rw [hGdef, div_le_iff₀ hA2Xpos]; exact (hgood i hi hb).trans_eq (by ring)) hE
  -- the exponents
  have hD : ((J - 1 - E₀ : ℕ) : ℝ) = (J : ℝ) - 1 - E₀ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hJcond := os52_step_count_margin hδ hJdef
  have hexp : u₁ * n + ε₁ * h ≤ (v - 2 * ε₁) * h * ((J - 1 - E₀ : ℕ) : ℝ) := by
    rw [hD, hvdef]
    have h1 := os52_exponent hu₁0.le hδ hε₁δ hε₁1 hhR.le
      (by
        rw [div_le_iff₀ hδ] at hhu
        linarith only [hhu]) (Nat.cast_nonneg E₀) hJcond
    have h2 : u₁ * n ≤ u₁ * (((J : ℝ) + 1) * h + J) := mul_le_mul_of_nonneg_left hnJR hu₁0.le
    linarith only [h1, h2]
  have hAJε : A ^ J ≤ (2 : ℝ) ^ (ε₁ * h) :=
    ((pow_le_pow_right₀ hA1 (by omega)).trans hAJ).trans hhalf
  have hAJpos : 0 < A ^ J := by positivity
  have hMR : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hGpow : (2 : ℝ) ^ ((v - 2 * ε₁) * h * ((J - 1 - E₀ : ℕ) : ℝ)) ≤ G ^ (J - 1 - E₀) := by
    rw [← two_rpow_natCast_pow]
    exact pow_le_pow_left₀ (by positivity) hGlow _
  have key : (M : ℝ) * (2 : ℝ) ^ (u * n) * A ^ J ≤ A ^ J * (P.biUnion Tf).card := by
    calc (M : ℝ) * (2 : ℝ) ^ (u * n) * A ^ J ≤ M * (2 : ℝ) ^ (u₁ * n) * (2 : ℝ) ^ (ε₁ * h) := by
          gcongr
          · norm_num
      _ = M * (2 : ℝ) ^ (u₁ * n + ε₁ * h) := by rw [mul_assoc, ← Real.rpow_add two_pos]
      _ ≤ M * (2 : ℝ) ^ ((v - 2 * ε₁) * h * ((J - 1 - E₀ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hMR
      _ ≤ M * G ^ (J - 1 - E₀) := mul_le_mul_of_nonneg_left hGpow hMR
      _ ≤ M * ∏ i ∈ range J, a i := mul_le_mul_of_nonneg_left hprod hMR
      _ ≤ _ := hfin
  rw [mul_comm (A ^ J)] at key
  exact le_of_mul_le_mul_right key hAJpos

end

end Kolmogorov.PointToSet
