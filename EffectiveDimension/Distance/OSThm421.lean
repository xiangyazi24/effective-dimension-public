/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSSlopeUniform
import EffectiveDimension.Distance.OSRenorm
import EffectiveDimension.Distance.OSLemma314

/-!
# Orponen–Shmerkin 2301.10199, Theorem 4.21: small slices imply sparse slices

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Definition 4.20, Theorem 4.21 and its proof
(text l. 1261–1378).

`osLocHigh ω n σ j₀ λ P` (Definition 4.20 with `ρ = 2^{-j₀}`): the cells `p ∈ P` having, at some
scales `r = 2^{-b} ≤ R = 2^{j-b} ≤ 1` with `R/r = 2^j ≥ 2^{j₀}`, multiplicity `≥ 4 (R/r)^σ` in a
width-`ω` fibre neighbourhood. The paper allows `R ≤ 8`; Lemma 4.55 only uses `R = 8 δ^{1/2} ≤ 1`.

`os_thm_421`: if `Projection(s, σ, t)` holds at width `ω + 1`, then for every `η > 0` there is `ε > 0` such that for
`δ = 2^{-n}` small, every `(δ, t, δ^{-ε})`-regular weight and every `(δ, s, δ^{-ε})`-set of slopes `E`,
some `λ ∈ E` gives the local high multiplicity part of the unit cell at width `ω`, with `ρ ≤ δ^η`, weight
`≤ δ^ε`. The proof is the paper's: pigeonhole the scales `(r, R)`, make `E` uniform
(`os_slope_uniform`), pick a cell `B` of side `R` and the slopes `E'` for which `B` is heavy,
renormalise `B` to the unit cell (`OSRenorm`) and apply `Projection(s, σ, t)` at scale `r/R` to the
level-`j` parents of `E'`. Here `ε = ε₀ η / 16` (Remark 4.24: `ε ≲ η ε₀`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Definition 4.20**, the local high multiplicity set `H_{λ,loc}(K, σ, δ, 2^{-j₀})`. -/
def osLocHigh (ω : ℝ) (n : ℕ) (σ : ℝ) (j₀ : ℕ) (l : ℝ) (P : Finset (ℤ × ℤ)) :
    Finset (ℤ × ℤ) := by
  classical
  exact P.filter fun p => ∃ b ∈ range (n + 1), ∃ j ∈ Icc j₀ b,
    4 * (2 : ℝ) ^ (σ * j) ≤ (osMult ω n b j l P p : ℝ)

theorem mem_osLocHigh {ω : ℝ} {n : ℕ} {σ : ℝ} {j₀ : ℕ} {l : ℝ} {P : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ osLocHigh ω n σ j₀ l P ↔ p ∈ P ∧ ∃ b ∈ range (n + 1), ∃ j ∈ Icc j₀ b,
      4 * (2 : ℝ) ^ (σ * j) ≤ (osMult ω n b j l P p : ℝ) := by
  unfold osLocHigh; simp only [Finset.mem_filter]

/-! ### Auxiliary estimates -/

theorem OSFrostW.mono_const {n : ℕ} {t C C' : ℝ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (h : OSFrostW n t C P w) (hC : C ≤ C') : OSFrostW n t C' P w :=
  ⟨h.1, fun a ha c j => (h.2 a ha c j).trans (by gcongr)⟩

theorem OSRegW.mono_const {n : ℕ} {t C C' : ℝ} {P : Finset (ℤ × ℤ)} (h : OSRegW n t C P)
    (hC : C ≤ C') : OSRegW n t C' P :=
  fun a ha c j => (h a ha c j).trans (by gcongr)

theorem IsDeltaSetZ.subset_dense {δ s C D : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {A A' : Finset ℤ}
    (h : IsDeltaSetZ δ s C A) (hsub : A' ⊆ A) (hne : A'.Nonempty) (hd : (A.card : ℝ) ≤ D * A'.card) :
    IsDeltaSetZ δ s (C * D) A' := by
  refine ⟨hne, fun x r hr hr1 => ?_⟩
  have h1 := h.2 x r hr hr1
  have h2 : ((A'.filter fun k : ℤ => |(k : ℝ) * δ - x| < r).card : ℝ) ≤
      (A.filter fun k : ℤ => |(k : ℝ) * δ - x| < r).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hsub)
  have hrs : 0 ≤ C * r ^ s := mul_nonneg hC (Real.rpow_nonneg (hδ.le.trans hr) _)
  calc _ ≤ _ := h2
    _ ≤ C * r ^ s * A.card := h1
    _ ≤ C * r ^ s * (D * A'.card) := mul_le_mul_of_nonneg_left hd hrs
    _ = C * D * r ^ s * A'.card := by ring

/-- Pigeonhole: some term of a sum is at least the average. -/
theorem exists_ge_div_of_sum_ge {ι : Type*} {s : Finset ι} {g : ι → ℝ} {A N : ℝ} (hA : 0 ≤ A)
    (hN : 0 < N) (hs : (s.card : ℝ) ≤ N) (hsum : A ≤ ∑ i ∈ s, g i) (hne : s.Nonempty) :
    ∃ i ∈ s, A / N ≤ g i := by
  by_contra h
  push Not at h
  have h1 : ∑ i ∈ s, g i < ∑ _i ∈ s, A / N := sum_lt_sum_of_nonempty hne h
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : (s.card : ℝ) * (A / N) ≤ N * (A / N) :=
    mul_le_mul_of_nonneg_right hs (div_nonneg hA hN.le)
  rw [mul_div_cancel₀ _ hN.ne'] at h2
  linarith

/-- `K (n + 1)^4 ≤ 2^{c n}` for large `n`. -/
theorem exists_poly_le_two_rpow (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * ((n : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (c * n) := by
  have hr : (1 : ℝ) < 2 ^ c := Real.one_lt_rpow (by norm_num) hc
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 4 hr
  have hpos : (0 : ℝ) < 1 / (16 * |K| + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hrn : (0 : ℝ) < (2 ^ c) ^ n := by positivity
  have e : (2 : ℝ) ^ (c * n) = ((2 : ℝ) ^ c) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [e]
  rw [div_lt_iff₀ hrn] at h1
  have h4 : (16 * |K| + 1) * (n : ℝ) ^ 4 < (2 ^ c) ^ n := by
    have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 16 * |K| + 1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have h2 : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
    calc ((n : ℝ) + 1) ^ 4 ≤ (2 * n) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 16 * (n : ℝ) ^ 4 := by ring
  have h3 : K * ((n : ℝ) + 1) ^ 4 ≤ |K| * (16 * (n : ℝ) ^ 4) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))
  have h5 : 0 ≤ (n : ℝ) ^ 4 := by positivity
  nlinarith

/-- A step length `T` with `4T + 2 ≤ 2^{θ T}`. -/
theorem exists_step_le_two_rpow {θ : ℝ} (hθ : 0 < θ) :
    ∃ T : ℕ, 1 ≤ T ∧ (4 * T + 2 : ℝ) ≤ (2 : ℝ) ^ (θ * T) := by
  obtain ⟨N, hN⟩ := exists_poly_le_two_rpow 6 hθ
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have h := hN (max N 1) (le_max_left _ _)
  have hT : (1 : ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast le_max_right N 1
  have h1 : ((max N 1 : ℕ) : ℝ) + 1 ≤ (((max N 1 : ℕ) : ℝ) + 1) ^ 4 :=
    le_self_pow₀ (by linarith) (by norm_num)
  linarith

/-- Level-`j` parents of slopes in `[0, 1)` are slopes in `[0, 1)`. -/
theorem ediv_two_pow_range_nonneg {n j : ℕ} (hj : j ≤ n) {k : ℤ} (hk : 0 ≤ k ∧ k < 2 ^ n) :
    0 ≤ k / 2 ^ (n - j) ∧ k / 2 ^ (n - j) < 2 ^ j := by
  have hpos : (0 : ℤ) < 2 ^ (n - j) := by positivity
  have e : (2 : ℤ) ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
  refine ⟨Int.ediv_nonneg hk.1 hpos.le, ?_⟩
  rw [Int.ediv_lt_iff_lt_mul hpos]; rw [e] at hk; linarith [hk.2]

/-- Level-`j` parents of slopes in `[-1, 1)` are slopes in `[-1, 1)`. -/
theorem ediv_two_pow_range {n j : ℕ} (hj : j ≤ n) {k : ℤ} (hk : -(2 : ℤ) ^ n ≤ k ∧ k + 1 ≤ 2 ^ n) :
    -(2 : ℤ) ^ j ≤ k / 2 ^ (n - j) ∧ k / 2 ^ (n - j) + 1 ≤ 2 ^ j := by
  have hpos : (0 : ℤ) < 2 ^ (n - j) := by positivity
  have e : (2 : ℤ) ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
  constructor
  · rw [Int.le_ediv_iff_mul_le hpos]; rw [e] at hk; linarith [hk.1]
  · have : k / 2 ^ (n - j) < 2 ^ j := by
      rw [Int.ediv_lt_iff_lt_mul hpos]; rw [e] at hk; linarith [hk.2]
    omega

/-! ### Theorem 4.21 -/

private theorem slope_step_factor {c : ℝ} (hc : 0 < c) (j T n : ℕ)
    (hT : (4 * T + 2 : ℝ) ≤ (2 : ℝ) ^ (c / 16 * T)) :
    (4 * T + 2 : ℝ) ^ osSlopeSteps j T n ≤
      (2 : ℝ) ^ (c / 16 * T) * (2 : ℝ) ^ (c / 16 * n) := by
  set D : ℝ := (4 * T + 2 : ℝ) ^ osSlopeSteps j T n with hDdef
  have hD' : D ≤ (2 : ℝ) ^ (c / 16 * T) * (2 : ℝ) ^ (c / 16 * n) := by
    have h1 : D ≤ ((2 : ℝ) ^ (c / 16 * T)) ^ osSlopeSteps j T n := by
      rw [hDdef]; exact pow_le_pow_left₀ (by positivity) hT _
    have h2 : ((2 : ℝ) ^ (c / 16 * T)) ^ osSlopeSteps j T n =
        (2 : ℝ) ^ (c / 16 * T * osSlopeSteps j T n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (T : ℝ) * osSlopeSteps j T n ≤ T + n := by
      have : T * osSlopeSteps j T n ≤ T + n := by
        unfold osSlopeSteps
        have := Nat.div_mul_le_self (n - j + T - 1) T
        rw [mul_comm]; omega
      exact_mod_cast this
    rw [← Real.rpow_add (by norm_num)]
    refine h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : 0 ≤ c / 16 := by positivity
    nlinarith
  exact hD'

private theorem slope_constant_bound {c ε ε₀ A D C₂ : ℝ} {n j T : ℕ}
    (hεdef : ε = c / 16) (hAdef : A = (2 : ℝ) ^ (ε * n))
    (hC₂val : C₂ = 2 * A ^ 3 * ((n : ℝ) + 1) ^ 2)
    (hD' : D ≤ (2 : ℝ) ^ (c / 16 * T) * (2 : ℝ) ^ (c / 16 * n))
    (hpoly : 12 * (2 : ℝ) ^ (c / 16 * T) * ((n : ℝ) + 1) ^ 4 ≤
      (2 : ℝ) ^ (11 * c / 16 * n))
    (hcj : c * n ≤ ε₀ * j) :
    6 * (A * ((n : ℝ) + 1) ^ 2 * D * C₂) ≤ (2 : ℝ) ^ (ε₀ * j) := by
  have hslope : 6 * (A * ((n : ℝ) + 1) ^ 2 * D * C₂) ≤ (2 : ℝ) ^ (ε₀ * j) := by
    rw [hC₂val]
    have hA4 : A ^ 4 = (2 : ℝ) ^ (c / 16 * 4 * n) := by
      rw [hAdef, hεdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have h1 := hpoly
    have e1 : 6 * (A * ((n : ℝ) + 1) ^ 2 * D * (2 * A ^ 3 * ((n : ℝ) + 1) ^ 2)) =
        12 * ((n : ℝ) + 1) ^ 4 * A ^ 4 * D := by ring
    rw [e1, hA4]
    calc 12 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (c / 16 * 4 * n) * D
        ≤ 12 * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (c / 16 * 4 * n) *
            ((2 : ℝ) ^ (c / 16 * T) * (2 : ℝ) ^ (c / 16 * n)) := by gcongr
      _ = (12 * (2 : ℝ) ^ (c / 16 * T) * ((n : ℝ) + 1) ^ 4) *
            ((2 : ℝ) ^ (c / 16 * 4 * n) * (2 : ℝ) ^ (c / 16 * n)) := by ring
      _ ≤ (2 : ℝ) ^ (11 * c / 16 * n) * ((2 : ℝ) ^ (c / 16 * 4 * n) * (2 : ℝ) ^ (c / 16 * n)) := by
          gcongr
      _ = (2 : ℝ) ^ (c * n) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (ε₀ * j) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcj
  exact hslope

private theorem renorm_mass_threshold {c ε ε₀ A X Z Y : ℝ} {n j : ℕ}
    (hA : 0 < A) (hZ : 0 < Z) (hεdef : ε = c / 16)
    (hAdef : A = (2 : ℝ) ^ (ε * n))
    (hXdef : X = A⁻¹ / ((n : ℝ) + 1) ^ 2)
    (hYdef : Y = X / (2 * A * Z))
    (hpoly : 4 * ((n : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (7 * c / 8 * n))
    (hcj : c * n ≤ ε₀ * j) :
    (2 : ℝ) ^ (-(ε₀ * j)) < Z * Y := by
  have hfinal : (2 : ℝ) ^ (-(ε₀ * j)) < Z * Y := by
    have eZY : Z * Y = A⁻¹ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) := by
      rw [hYdef, hXdef]; field_simp
    rw [eZY]
    have h1 := hpoly
    have hA2 : A ^ 2 = (2 : ℝ) ^ (c / 8 * n) := by
      rw [hAdef, hεdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have h3 : (2 : ℝ) ^ (-(ε₀ * j)) ≤ (2 : ℝ) ^ (-(c * n)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ (-(c * n)) * ((2 : ℝ) ^ (7 * c / 8 * n) * A ^ 2) = 1 := by
      rw [hA2, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      convert Real.rpow_zero (2 : ℝ) using 2; ring
    have h5 : 2 * ((n : ℝ) + 1) ^ 2 < 4 * ((n : ℝ) + 1) ^ 4 := by
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(c * n)) := by positivity
    have hA2pos : 0 < A ^ 2 := by positivity
    have e : A⁻¹ ^ 2 = (A ^ 2)⁻¹ := inv_pow A 2
    rw [e]
    calc (2 : ℝ) ^ (-(ε₀ * j)) * (2 * ((n : ℝ) + 1) ^ 2)
        ≤ (2 : ℝ) ^ (-(c * n)) * (2 * ((n : ℝ) + 1) ^ 2) := by gcongr
      _ < (2 : ℝ) ^ (-(c * n)) * ((2 : ℝ) ^ (7 * c / 8 * n)) := by
          gcongr; linarith
      _ = (A ^ 2)⁻¹ := by
          exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc]; exact h4)
  exact hfinal

private theorem common_high_scales {ω σ A δ s X : ℝ} {n j₀ : ℕ}
    {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ} {E : Finset ℤ}
    (hF : ∀ p, 0 ≤ w p) (hA : 0 < A) (hδ : 0 < δ)
    (hEs : IsDeltaSetZ δ s A E)
    (hcon : ∀ k ∈ E, A⁻¹ < osUnitMass n (osLocHigh ω n σ j₀ (k * δ) P) w)
    (hXdef : X = A⁻¹ / ((n : ℝ) + 1) ^ 2) :
    ∃ b j : ℕ, j₀ ≤ j ∧ j ≤ b ∧ b ≤ n ∧
      ∃ E₁ ⊆ E, IsDeltaSetZ δ s (A * ((n : ℝ) + 1) ^ 2) E₁ ∧
        ∀ k ∈ E₁, X ≤ ∑ p ∈ P.filter (fun p =>
          osAnc 0 n p = (0, 0) ∧
          4 * (2 : ℝ) ^ (σ * j) ≤ (osMult ω n b j (k * δ) P p : ℝ)), w p := by
  classical
  -- the scales `(b, j)` with `j₀ ≤ j ≤ b ≤ n`
  set Λ := ((range (n + 1)) ×ˢ (range (n + 1))).filter
    (fun bj : ℕ × ℕ => j₀ ≤ bj.2 ∧ bj.2 ≤ bj.1) with hΛdef
  have hΛcard : (Λ.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : Λ.card ≤ (n + 1) * (n + 1) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, card_range]
    calc (Λ.card : ℝ) ≤ ((n + 1) * (n + 1) : ℕ) := by exact_mod_cast this
      _ = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
  set V : ℤ → ℕ × ℕ → Finset (ℤ × ℤ) := fun k bj => P.filter fun p =>
    osAnc 0 n p = (0, 0) ∧ 4 * (2 : ℝ) ^ (σ * bj.2) ≤ (osMult ω n bj.1 bj.2 (k * δ) P p : ℝ)

  have hcover : ∀ k : ℤ, osUnitMass n (osLocHigh ω n σ j₀ (k * δ) P) w ≤
      ∑ bj ∈ Λ, ∑ p ∈ V k bj, w p := by
    intro k
    unfold osUnitMass
    calc ∑ p ∈ (osLocHigh ω n σ j₀ (k * δ) P).filter (fun p => osAnc 0 n p = (0, 0)), w p
        ≤ ∑ p ∈ (osLocHigh ω n σ j₀ (k * δ) P).filter (fun p => osAnc 0 n p = (0, 0)),
            ∑ bj ∈ Λ, (if p ∈ V k bj then w p else 0) := by
          refine sum_le_sum fun p hp => ?_
          rw [mem_filter] at hp
          obtain ⟨hpL, hpu⟩ := hp
          rw [mem_osLocHigh] at hpL
          obtain ⟨hpP, b, hb, j, hj, hm⟩ := hpL
          rw [mem_Icc] at hj
          have hbj : (b, j) ∈ Λ := by
            rw [hΛdef, mem_filter, mem_product]
            exact ⟨⟨hb, mem_range.2 (by rw [mem_range] at hb; omega)⟩, hj⟩
          have hpV : p ∈ V k (b, j) := mem_filter.2 ⟨hpP, hpu, hm⟩
          have h1 := single_le_sum (f := fun bj => if p ∈ V k bj then w p else 0)
            (fun bj _ => by split_ifs; exacts [hF p, le_rfl]) hbj
          simp only [hpV, ↓reduceIte] at h1
          exact h1
      _ = ∑ bj ∈ Λ, ∑ p ∈ (osLocHigh ω n σ j₀ (k * δ) P).filter (fun p => osAnc 0 n p = (0, 0)),
            (if p ∈ V k bj then w p else 0) := sum_comm
      _ ≤ ∑ bj ∈ Λ, ∑ p ∈ V k bj, w p := by
          refine sum_le_sum fun bj _ => ?_
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2)
            fun p _ _ => hF p
  -- Step 1: a common pair of scales for each slope
  have hstep1 : ∀ k ∈ E, ∃ bj ∈ Λ, X ≤ ∑ p ∈ V k bj, w p := by
    intro k hk
    have h1 := hcon k hk
    have hcov := hcover k
    have hΛne : Λ.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty] at hcov
      have : (0 : ℝ) < A⁻¹ := by positivity
      linarith
    rw [hXdef]
    exact exists_ge_div_of_sum_ge (by positivity) (by positivity) hΛcard
      (h1.le.trans hcov) hΛne
  choose! κ hκΛ hκ using hstep1
  obtain ⟨k₀, hk₀⟩ := hEs.1
  have hfib : (E.card : ℝ) ≤ ∑ bj ∈ Λ, ((E.filter fun k => κ k = bj).card : ℝ) := by
    rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (fun k hk => hκΛ k hk)]
  obtain ⟨bj, hbjΛ, hbj⟩ := exists_ge_div_of_sum_ge (Nat.cast_nonneg _) (by positivity) hΛcard hfib
    ⟨κ k₀, hκΛ k₀ hk₀⟩
  set b := bj.1
  set j := bj.2
  rw [hΛdef, mem_filter, mem_product, mem_range, mem_range] at hbjΛ
  obtain ⟨⟨hbn', -⟩, hj₀j, hjb⟩ := hbjΛ
  have hbn : b ≤ n := by omega
  set E₁ := E.filter fun k => κ k = bj
  have hE₁card : (E.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * E₁.card := by
    rw [div_le_iff₀ (by positivity)] at hbj; linarith
  have hE₁ne : E₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < E.card := by exact_mod_cast card_pos.2 hEs.1
    have : (0 : ℝ) < E₁.card := by nlinarith
    exact_mod_cast this
  have hE₁s : IsDeltaSetZ δ s (A * ((n : ℝ) + 1) ^ 2) E₁ :=
    hEs.subset_dense hδ hA.le (filter_subset _ _) hE₁ne hE₁card
  refine ⟨b, j, hj₀j, hjb, hbn, E₁, filter_subset _ _, hE₁s, ?_⟩
  intro k hk
  have hk' := mem_filter.1 hk
  have h := hκ k hk'.1
  rw [hk'.2] at h
  exact h

private theorem heavy_cell_and_slopes {n a : ℕ} {t A X Z Y : ℝ}
    {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ} {E₂ : Finset ℤ}
    (V : ℤ → Finset (ℤ × ℤ)) (han : a ≤ n)
    (hF : OSFrostW n t A P w) (hR : OSRegW n t A P)
    (hA : 0 < A) (hX : 0 < X) (hZ : 0 < Z) (hY : 0 < Y)
    (hZdef : Z = (2 : ℝ) ^ (t * (a : ℝ))) (hYdef : Y = X / (2 * A * Z))
    (hV : ∀ k p, p ∈ V k → p ∈ P.filter (fun p => osAnc 0 n p = (0, 0)))
    (hE₂ne : E₂.Nonempty) (hmass₂ : ∀ k ∈ E₂, X ≤ ∑ p ∈ V k, w p) :
    ∃ B : ℤ × ℤ, ∃ E' ⊆ E₂, E'.Nonempty ∧
      (E₂.card : ℝ) ≤ (A / Z / Y) * E'.card ∧
      ∀ k ∈ E', Y ≤ ∑ p ∈ (V k).filter (fun p => osAnc a n p = B), w p := by
  classical
  -- Step 3: a heavy cell `B` of side `R = 2^{j-b}`
  set 𝔅 := (P.filter fun p => osAnc 0 n p = (0, 0)).image (osAnc a n)
  have h𝔅card : (𝔅.card : ℝ) ≤ A * Z := by
    have hsub : 𝔅 ⊆ osWin n a P (0, 0) a := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      rw [mem_filter] at hp
      have h0 : osAnc 0 a (osAnc a n p) = (0, 0) := by rw [osAnc_comp (Nat.zero_le a) han]; exact hp.2
      rw [osAnc_zero_eq_zero_iff] at h0
      rw [osWin, mem_filter]
      refine ⟨mem_image_of_mem _ hp.1, ?_, ?_⟩ <;> simp only [sub_zero] <;> rw [abs_le] <;>
        constructor <;> omega
    have h1 := hR a han (0, 0) a
    calc (𝔅.card : ℝ) ≤ (osWin n a P (0, 0) a).card := by exact_mod_cast card_le_card hsub
      _ ≤ A * Z := by rw [hZdef]; exact h1
  set m : ℤ → ℤ × ℤ → ℝ := fun k B => ∑ p ∈ (V k).filter (fun p => osAnc a n p = B), w p

  have hmsum : ∀ k, ∑ B ∈ 𝔅, m k B = ∑ p ∈ V k, w p := by
    intro k
    refine sum_fiberwise_of_maps_to (g := osAnc a n) (fun p hp => ?_) w
    exact mem_image_of_mem _ (hV k p hp)
  have hsumB : (E₂.card : ℝ) * X ≤ ∑ B ∈ 𝔅, ∑ k ∈ E₂, m k B := by
    rw [sum_comm]
    calc (E₂.card : ℝ) * X = ∑ _k ∈ E₂, X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ E₂, ∑ B ∈ 𝔅, m k B := by
          refine sum_le_sum fun k hk => ?_
          rw [hmsum]
          exact hmass₂ k hk
  have hE₂pos : (0 : ℝ) < E₂.card := by exact_mod_cast card_pos.2 hE₂ne
  have h𝔅ne : 𝔅.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at hsumB
    nlinarith
  obtain ⟨B, -, hB⟩ := exists_ge_div_of_sum_ge (by positivity) (by positivity) h𝔅card hsumB h𝔅ne
  -- upper bound for one slope
  set Ub : ℝ := A * (2 : ℝ) ^ (t * (((0 : ℕ) : ℝ) - a)) with hUbdef
  have hZUb : Z * Ub = A := by
    rw [hUbdef, hZdef, mul_left_comm, ← Real.rpow_add (by norm_num)]
    simp
  have hUb : 0 < Ub := by positivity
  have hmUb : ∀ k, m k B ≤ Ub := by
    intro k
    refine le_trans ?_ (hF.2 a han B 0)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hF.1 p
    intro p hp
    rw [mem_filter] at hp ⊢
    obtain ⟨hpV, hpB⟩ := hp
    refine ⟨(mem_filter.1 (hV k p hpV)).1, ?_⟩
    rw [hpB]; exact ⟨by simp, by simp⟩
  -- the heavy slopes `E'`
  set E' := E₂.filter fun k => Y ≤ m k B
  have hsplit : ∑ k ∈ E₂, m k B ≤ E'.card * Ub + E₂.card * Y := by
    rw [← sum_filter_add_sum_filter_not E₂ (fun k => Y ≤ m k B)]
    gcongr
    · calc ∑ k ∈ E', m k B ≤ ∑ _k ∈ E', Ub := sum_le_sum fun k _ => hmUb k
        _ = E'.card * Ub := by rw [sum_const, nsmul_eq_mul]
    · calc ∑ k ∈ E₂.filter (fun k => ¬Y ≤ m k B), m k B ≤ ∑ _k ∈ E₂.filter (fun k => ¬Y ≤ m k B), Y :=
            sum_le_sum fun k hk => (not_le.1 (mem_filter.1 hk).2).le
        _ = (E₂.filter (fun k => ¬Y ≤ m k B)).card * Y := by rw [sum_const, nsmul_eq_mul]
        _ ≤ E₂.card * Y := by gcongr; exact filter_subset _ _
  have hlow : 2 * (E₂.card * Y) ≤ ∑ k ∈ E₂, m k B := by
    have e : 2 * (E₂.card * Y) = E₂.card * X / (A * Z) := by
      rw [hYdef]; field_simp
    rw [e]; exact hB
  have hE'Ub : (E₂.card : ℝ) * Y ≤ E'.card * Ub := by linarith
  have hE'ne : E'.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty, Nat.cast_zero, zero_mul] at hE'Ub
    nlinarith
  set C₂ : ℝ := Ub / Y with hC₂def
  have hdense : (E₂.card : ℝ) ≤ C₂ * E'.card := by
    rw [hC₂def, div_mul_eq_mul_div, le_div_iff₀ hY]; linarith
  have hUb' : Ub = A / Z := by
    rw [eq_div_iff hZ.ne', mul_comm]
    exact hZUb
  rw [hC₂def, hUb'] at hdense
  exact ⟨B, E', filter_subset _ _, hE'ne, hdense, fun k hk => (mem_filter.1 hk).2⟩

/-- **OS Theorem 4.21** (cell form). -/
theorem os_thm_421 {ω s σ t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hP : OSProjection (ω + 1) s σ t) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∃ m₁ : ℕ, ∀ n : ℕ, m₁ ≤ n → ∀ (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
      (E : Finset ℤ), OSFrostW n t ((2 : ℝ) ^ (ε * n)) P w → OSRegW n t ((2 : ℝ) ^ (ε * n)) P →
      (∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n) →
      IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E →
      ∀ j₀ : ℕ, η * n ≤ j₀ →
      ∃ k ∈ E, osUnitMass n (osLocHigh ω n σ j₀ (k * (2 : ℝ) ^ (-(n : ℝ))) P) w ≤
        (2 : ℝ) ^ (-(ε * n)) := by
  classical
  obtain ⟨ε₀, hε₀, m₀, hproj⟩ := hP
  set c := ε₀ * η with hcdef
  have hc : 0 < c := mul_pos hε₀ hη
  set ε := c / 16 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨T, hT1, hT⟩ := exists_step_le_two_rpow (show 0 < c / 16 by positivity)
  obtain ⟨N1, hN1⟩ := exists_poly_le_two_rpow (12 * (2 : ℝ) ^ (c / 16 * T))
    (show 0 < 11 * c / 16 by positivity)
  obtain ⟨N2, hN2⟩ := exists_poly_le_two_rpow 4 (show 0 < 7 * c / 8 by positivity)
  obtain ⟨N3, hN3⟩ : ∃ N3 : ℕ, (m₀ : ℝ) ≤ η * N3 :=
    ⟨⌈m₀ / η⌉₊, by rw [mul_comm, ← div_le_iff₀ hη]; exact Nat.le_ceil _⟩
  refine ⟨ε, hε, max N1 (max N2 N3), fun n hn P w E hF hR hE hEs j₀ hj₀ => ?_⟩
  have hn1 : N1 ≤ n := le_of_max_le_left hn
  have hn2 : N2 ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn3 : N3 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  set δ : ℝ := (2 : ℝ) ^ (-(n : ℝ)) with hδdef
  have hδ : 0 < δ := by positivity
  set A : ℝ := (2 : ℝ) ^ (ε * n) with hAdef
  have hA : 0 < A := by positivity
  have hAinv : (2 : ℝ) ^ (-(ε * n)) = A⁻¹ := Real.rpow_neg (by norm_num) _
  by_contra hcon
  push Not at hcon
  set X : ℝ := A⁻¹ / ((n : ℝ) + 1) ^ 2 with hXdef
  have hX : 0 < X := by positivity
  have hcon' : ∀ k ∈ E, A⁻¹ < osUnitMass n (osLocHigh ω n σ j₀ (k * δ) P) w := by
    intro k hk
    rw [← hAinv]
    exact hcon k hk
  obtain ⟨b, j, hj₀j, hjb, hbn, E₁, hE₁sub, hE₁s, hmass₁⟩ :=
    common_high_scales hF.1 hA hδ hEs hcon' hXdef
  have hjn : j ≤ n := hjb.trans hbn
  set V : ℤ → Finset (ℤ × ℤ) := fun k => P.filter fun p =>
    osAnc 0 n p = (0, 0) ∧ 4 * (2 : ℝ) ^ (σ * j) ≤ (osMult ω n b j (k * δ) P p : ℝ)
  -- Step 2: uniformisation of the slopes
  obtain ⟨E₂, hE₂sub, hE₂ne, -, hcoarse⟩ :=
    os_slope_uniform hs0 hs1 (n := n) (j := j) hT1 hjn hE₁s
  set D : ℝ := (4 * T + 2 : ℝ) ^ osSlopeSteps j T n with hDdef
  have hE₂E : E₂ ⊆ E := fun _ hk => hE₁sub (hE₂sub hk)
  set a := b - j with hadef
  have han : a ≤ n := by omega
  set Z : ℝ := (2 : ℝ) ^ (t * (a : ℝ)) with hZdef
  have hZ : 0 < Z := by positivity
  set Y : ℝ := X / (2 * A * Z) with hYdef
  have hY : 0 < Y := by positivity
  have hV : ∀ k p, p ∈ V k → p ∈ P.filter (fun p => osAnc 0 n p = (0, 0)) := by
    intro k p hp
    have hp' := mem_filter.1 hp
    exact mem_filter.2 ⟨hp'.1, hp'.2.1⟩
  obtain ⟨B, E', hE'sub, hE'ne, hdense, hheavy⟩ :=
    heavy_cell_and_slopes V han hF hR hA hX hZ hY hZdef hYdef hV hE₂ne
      (fun k hk => hmass₁ k (hE₂sub hk))
  set C₂ : ℝ := A / Z / Y with hC₂def
  have hC₂ : 0 ≤ C₂ := by positivity
  have hC₂val : C₂ = 2 * A ^ 3 * ((n : ℝ) + 1) ^ 2 := by
    rw [hC₂def, hYdef, hXdef]; field_simp
  -- Step 4: coarse slopes and the renormalised weight
  have hE''s := hcoarse E' hE'sub hE'ne C₂ hC₂ hdense
  set E'' := E'.image fun k => k / 2 ^ (n - j) with hE''def
  have hjm₀ : m₀ ≤ j := by
    have : (m₀ : ℝ) ≤ j := by
      have h1 : η * (N3 : ℝ) ≤ η * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hn3) hη.le
      have h2 : (j₀ : ℝ) ≤ j := by exact_mod_cast hj₀j
      linarith
    exact_mod_cast this
  have hcj : c * n ≤ ε₀ * j := by
    have h2 : (j₀ : ℝ) ≤ j := by exact_mod_cast hj₀j
    rw [hcdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hj₀.trans h2) hε₀.le
  have hAj : A ≤ (2 : ℝ) ^ (ε₀ * j) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : ε * n ≤ c * n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- the slope constant
  have hD' : D ≤ (2 : ℝ) ^ (c / 16 * T) * (2 : ℝ) ^ (c / 16 * n) :=
    slope_step_factor hc j T n hT
  have hslope : 6 * (A * ((n : ℝ) + 1) ^ 2 * D * C₂) ≤ (2 : ℝ) ^ (ε₀ * j) :=
    slope_constant_bound hεdef hAdef hC₂val hD' (hN1 n hn1) hcj
  have hδj : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := by positivity
  have hE''s' := hE''s.mono_const hδj hslope
  have hE''range : ∀ k' ∈ E'', 0 ≤ k' ∧ k' < 2 ^ j := by
    intro k' hk'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hk'
    exact ediv_two_pow_range_nonneg hjn (hE k (hE₂E (hE'sub hk)))
  have hFr := (hF.renorm hjb hbn B).mono_const hAj
  have hRr := (hR.renorm hjb hbn B).mono_const hAj
  obtain ⟨k', hk', hsmall⟩ := hproj j hjm₀ (osRenP n b j B P) (osRenW t n b j B P w) E''
    hFr hRr hE''range hE''s'
  obtain ⟨k, hkE', rfl⟩ := mem_image.mp hk'
  -- Step 5: the heavy part of `B` is high multiplicity after renormalisation
  have hl : |k * δ - ((k / 2 ^ (n - j) : ℤ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ))| ≤ (2 : ℝ) ^ (-(j : ℝ)) := by
    obtain ⟨b1, b2⟩ := ediv_two_pow_bounds hjn k
    rw [abs_le]; constructor <;> linarith
  set G := (V k).filter (fun p => osAnc a n p = B) with hGdef
  have hGP : G ⊆ P := fun p hp => (mem_filter.1 (mem_filter.1 hp).1).1
  have hGB : ∀ p ∈ G, osAnc (b - j) n p = B := fun p hp => (mem_filter.1 hp).2
  have hGS : ∀ p ∈ G, osAnc b n p - osShift j B ∈
      osHigh (ω + 1) j j j (((k / 2 ^ (n - j) : ℤ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ((2 : ℝ) ^ (σ * j))
        (osRenP n b j B P) := by
    intro p hp
    have hpV := (mem_filter.1 (mem_filter.1 hp).1).2
    rw [osHigh, mem_filter]
    refine ⟨mem_image.2 ⟨osAnc b n p, mem_image_of_mem _ (hGP hp), rfl⟩, ?_⟩
    have h1 : (osMult ω n b j (k * δ) P p : ℝ) ≤
        osMult (ω + 1) j j j (((k / 2 ^ (n - j) : ℤ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) (osRenP n b j B P)
          (osAnc b n p - osShift j B) := by
      exact_mod_cast osMult_le_renorm hl B p
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (σ * j) := by positivity
    linarith [hpV.2]
  have hmass := osUnitMass_renorm_ge hjb hbn (t := t) hF.1 B hGP hGB hGS
  have hmk : Y ≤ ∑ p ∈ G, w p := hheavy k hkE'
  have hfinal : (2 : ℝ) ^ (-(ε₀ * j)) < Z * Y :=
    renorm_mass_threshold hA hZ hεdef hAdef hXdef hYdef (hN2 n hn2) hcj
  have hZYle : Z * Y ≤ Z * ∑ p ∈ G, w p := mul_le_mul_of_nonneg_left hmk hZ.le
  exact (not_lt_of_ge hsmall) (hfinal.trans_le (hZYle.trans hmass))

end

end Kolmogorov.PointToSet
