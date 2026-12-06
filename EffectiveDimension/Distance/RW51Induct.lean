/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW51Low

/-!
# Ren–Wang, Lemma 5.1: the induction on `δ`

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Lemma 4.8 = Lemma 5.1 and its proof (text l. 624–640,
792–1072).

We fix `ε = 1/L₀` and `Δ = 2^{-m}` with `m = μ L₀`, and prove
`|T| a³ b² ≤ |P|² δ^{-5ε}` (`δ = 2^{-n}`) by strong induction on `n`, for every `μ` above a threshold
depending on `L₀` (`rw51_induct`). The induction step is the case analysis of the paper:

* `n < m + μ` (Step 2): no tube satisfies the hypotheses (`rw51_base_one`);
* `a ≤ 2·4^μ`: the weak estimate (23) (`renWang_lemma51_quadraticCount`);
* `a > 2·4^μ`: the scale `w = 2^{-μk}` of Step 3 (`rw51_scale`), the high–low dichotomy of Steps 4–5
  (`rw51_dichotomy`) with `S = 2^σ`, `D = 2^{μ-9}`; the high-frequency case is closed by `rw51_high`, the
  low-frequency case by `rw51_low` and the induction hypothesis at the level `n' = n - (μ - 5)` for the
  ancestor multiset (`rwD_anc`, `rwUniform_anc`, `rwItem1_anc`).

The numerical side conditions (`hN1`–`hN6`, `hTail`) say that polynomials in `μ` are dominated by
`2^{cμ/L₀}`; `rw_lemma_51` shows that they hold for all large `μ`, and `rw_lemma_51_const` gives the
statement of Lemma 4.8 for every `μ ≥ 1` with a constant depending only on `L₀`.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

variable {ι : Type*}

/-! ### The ancestor multiset -/

theorem rwD_anc {r n' n : ℕ} (hr : r ≤ n') (hn : n' ≤ n) (P : Finset ι) (pos : ι → ℤ × ℤ) :
    rwD r n' P (fun i => osAnc n' n (pos i)) = rwD r n P pos := by
  unfold rwD; simp only [osAnc_comp hr hn]

theorem rwCnt_anc {r n' n : ℕ} (hr : r ≤ n') (hn : n' ≤ n) (P : Finset ι) (pos : ι → ℤ × ℤ)
    (Q : ℤ × ℤ) : rwCnt r n' P (fun i => osAnc n' n (pos i)) Q = rwCnt r n P pos Q := by
  unfold rwCnt; simp only [osAnc_comp hr hn]

theorem rwUniform_anc {r n' n : ℕ} (hr : r ≤ n') (hn : n' ≤ n) (P : Finset ι)
    (pos : ι → ℤ × ℤ) : RWUniform r n' P (fun i => osAnc n' n (pos i)) ↔ RWUniform r n P pos := by
  unfold RWUniform; simp only [rwCnt_anc hr hn, osAnc_comp hr hn]

theorem rwItem1_anc {r n' n : ℕ} (hr : r ≤ n') (hn : n' ≤ n) (μ : ℕ) (P : Finset ι)
    (pos : ι → ℤ × ℤ) (T : ℤ × ℤ) :
    RWItem1 μ r n' P (fun i => osAnc n' n (pos i)) (osAnc n' n T) ↔ RWItem1 μ r n P pos T := by
  unfold RWItem1; rw [rwD_anc hr hn]; simp only [osAnc_comp hr hn]

/-! ### Numerical lemmas -/

/-- `32^μ ≤ δ^{-5ε}` when `Δ ≥ δ`. -/
theorem rw_pow32_le {μ L0 n : ℕ} (hL0 : 0 < L0) (hn : μ * L0 ≤ n) :
    (32 : ℝ) ^ μ ≤ (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by
  have e : (32 : ℝ) ^ μ = (2 : ℝ) ^ ((5 * μ : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]; norm_num
  rw [e]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have hL : (0 : ℝ) < L0 := by exact_mod_cast hL0
  rw [le_div_iff₀ hL]
  have : ((μ * L0 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at this ⊢; nlinarith

/-- The Gaussian tail of Step 4 with `S = 2^σ`, `D = 2^σ 2^e`. -/
theorem rw51_tail {c0 e m j σ D : ℕ} (hjm : j ≤ m) (hc0 : rwA0 < 2 ^ c0)
    (hTail : 20 * (c0 + 4 + 4 * m) ≤ (2 ^ e) ^ 2) (hD : (D : ℝ) = 2 ^ σ * 2 ^ e) :
    rwA0 / (2 : ℝ) ^ σ * Real.exp (-(D : ℝ) ^ 2 / (20 * ((2 : ℝ) ^ σ) ^ 2)) *
      (3 * 4 ^ j * 4 ^ m) ≤ 1 / 4 := by
  have hs : (0 : ℝ) < 2 ^ σ := by positivity
  have hA := rwA0_pos
  have e1 : -(D : ℝ) ^ 2 / (20 * ((2 : ℝ) ^ σ) ^ 2) = -(((2 : ℝ) ^ e) ^ 2 / 20) := by
    rw [hD]; field_simp
  set N := c0 + 4 + 4 * m with hNdef
  have hN : (N : ℝ) ≤ ((2 : ℝ) ^ e) ^ 2 / 20 := by
    have := (Nat.cast_le (α := ℝ)).mpr hTail
    push_cast at this ⊢; linarith
  have hexp : Real.exp (-(((2 : ℝ) ^ e) ^ 2 / 20)) ≤ 1 / 2 ^ N := by
    have h2e : (2 : ℝ) ^ N ≤ Real.exp N := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := pow_le_pow_left₀ (by norm_num) h2 N
        _ = Real.exp N := by rw [← Real.exp_nat_mul, mul_one]
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact h2e.trans (Real.exp_le_exp.mpr hN)
  have hA' : rwA0 / (2 : ℝ) ^ σ ≤ 2 ^ c0 :=
    (div_le_self hA.le (one_le_pow₀ (by norm_num))).trans hc0.le
  have h4 : (4 : ℝ) ^ j ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hjm
  have h2N : (2 : ℝ) ^ N = 2 ^ c0 * 16 * 16 ^ m := by
    rw [hNdef, pow_add, pow_add, pow_mul]; norm_num
  rw [e1]
  calc rwA0 / (2 : ℝ) ^ σ * Real.exp (-(((2 : ℝ) ^ e) ^ 2 / 20)) * (3 * 4 ^ j * 4 ^ m)
      ≤ 2 ^ c0 * (1 / 2 ^ N) * (3 * 4 ^ m * 4 ^ m) := by
        gcongr
    _ = 3 / 16 := by
        rw [h2N, mul_assoc (3 : ℝ), ← mul_pow]; field_simp; norm_num
    _ ≤ 1 / 4 := by norm_num

/-- The number of dyadic classes in the pigeonhole on `F(T)` (hypothesis `hNF` of `rw51_low`). -/
theorem rw51_NF {c0 m j σ : ℕ} {a : ℝ} (hjm : j ≤ m) (hc0 : rwA0 < 2 ^ c0) (ha : 2 ≤ a) :
    3 * 4 ^ j * 4 ^ m < (2 : ℝ) ^ (4 * m + c0 + 4) * ((2 : ℝ) ^ σ * a / (8 * rwA0)) := by
  have hA := rwA0_pos
  have h4 : (4 : ℝ) ^ j ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hjm
  have hs : (1 : ℝ) ≤ 2 ^ σ := one_le_pow₀ (by norm_num)
  have h2N : (2 : ℝ) ^ (4 * m + c0 + 4) = 2 ^ c0 * 16 * 16 ^ m := by
    rw [pow_add, pow_add, pow_mul]; norm_num; ring
  have h16 : (4 : ℝ) ^ m * 4 ^ m = 16 ^ m := by rw [← mul_pow]; norm_num
  have hc : (0 : ℝ) < 2 ^ c0 := by positivity
  calc (3 : ℝ) * 4 ^ j * 4 ^ m ≤ 3 * 16 ^ m := by rw [← h16]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) m]
    _ < 2 ^ (4 * m + c0 + 4) / (4 * 2 ^ c0) := by
        rw [h2N]; field_simp; nlinarith [pow_pos (by norm_num : (0:ℝ) < 16) m]
    _ < 2 ^ (4 * m + c0 + 4) / (4 * rwA0) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    _ = 2 ^ (4 * m + c0 + 4) * (2 / (8 * rwA0)) := by field_simp; ring
    _ ≤ 2 ^ (4 * m + c0 + 4) * ((2 : ℝ) ^ σ * a / (8 * rwA0)) := by
        gcongr; nlinarith

/-- Step 6: the new richness is at least `2`. -/
theorem rw51_a_step {a θ kk NG μr s t A0 : ℝ} (hs : 0 < s) (hA0 : 0 < A0)
    (hNG : 0 < NG) (hNGμ : NG ≤ μr) (hk : 0 < kk) (hk4 : kk ≤ 4 * s * t)
    (hθ : s * a / (8 * A0) ≤ θ) (ha : 256 * A0 * μr * t ≤ a) : 2 ≤ θ / (4 * NG * kk) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * (4 * NG * kk) ≤ 32 * μr * s * t := by nlinarith
  have h2 : 32 * μr * s * t ≤ s * a / (8 * A0) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- Step 6: the new pair `(a', b')` satisfies `a' b' > δ'^{1-2ε} |P|`. -/
theorem rw51_ab_step {P a b θ kk NG μr s t A0 Ex E2 : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (ht : 0 < t) (hA0 : 0 < A0) (hEx : 0 < Ex) (hNG : 0 < NG) (hNGμ : NG ≤ μr) (hk : 0 < kk)
    (hP : P < a * b * Ex) (hθ : s * a / (8 * A0) ≤ θ) (h5 : 8704 * A0 * μr * t ≤ E2) :
    P < θ / (4 * NG * kk) * (kk * b / 17) * (Ex * E2 / (16 * s * t)) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hθ' : s * a ≤ 8 * A0 * θ := by rwa [div_le_iff₀ (by positivity), mul_comm θ] at hθ
  have e : θ / (4 * NG * kk) * (kk * b / 17) * (Ex * E2 / (16 * s * t)) =
      θ * b * Ex * E2 / (1088 * NG * s * t) := by field_simp; ring
  rw [e, lt_div_iff₀ (by positivity)]
  have hμ : 0 < μr := hNG.trans_le hNGμ
  calc P * (1088 * NG * s * t) < a * b * Ex * (1088 * NG * s * t) :=
        mul_lt_mul_of_pos_right hP (by positivity)
    _ ≤ a * b * Ex * (1088 * μr * s * t) := by gcongr
    _ = (s * a) * (1088 * b * Ex * μr * t) := by ring
    _ ≤ (8 * A0 * θ) * (1088 * b * Ex * μr * t) := by gcongr
    _ = θ * b * Ex * (8704 * A0 * μr * t) := by ring
    _ ≤ θ * b * Ex * E2 := by gcongr

/-- Step 6: combining the pigeonhole count with the induction hypothesis. -/
theorem renWang_lemma51_induction_arith {T Tt a b θ kk NG NF G μr s t A0 Q E3 : ℝ} (hTt0 : 0 ≤ Tt)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t) (hA0 : 0 < A0) (hNG : 0 < NG)
    (hNGμ : NG ≤ μr) (hNF : 0 ≤ NF) (hk : 0 < kk) (hk4 : kk ≤ 4 * s * t)
    (hG : G = 256 * s ^ 2 * t ^ 2) (hQ : 0 ≤ Q) (hθ : s * a / (8 * A0) ≤ θ)
    (hTT : T * (s * a / (8 * A0)) ≤ 2 * NF * θ * (NG * (G * Tt)))
    (hIH : Tt * (θ / (4 * NG * kk)) ^ 3 * (kk * b / 17) ^ 2 ≤ Q)
    (h6 : 36992 * 512 * 1024 * A0 ^ 3 * NF * μr ^ 4 * t ^ 3 ≤ E3) :
    T * a ^ 3 * b ^ 2 ≤ E3 * Q := by
  set β := s * a / (8 * A0) with hβ
  have hβ0 : 0 < β := by positivity
  have hθ0 : 0 < θ := hβ0.trans_le hθ
  have e : Tt * (θ / (4 * NG * kk)) ^ 3 * (kk * b / 17) ^ 2 =
      Tt * θ ^ 3 * b ^ 2 / (18496 * NG ^ 3 * kk) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at hIH
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have h1 : T * b ^ 2 * β ^ 3 ≤ 36992 * NF * NG ^ 4 * G * kk * Q := by
    calc T * b ^ 2 * β ^ 3 = (T * β) * b ^ 2 * β ^ 2 := by ring
      _ ≤ (2 * NF * θ * (NG * (G * Tt))) * b ^ 2 * θ ^ 2 := by gcongr
      _ = 2 * NF * NG * G * (Tt * θ ^ 3 * b ^ 2) := by ring
      _ ≤ 2 * NF * NG * G * (Q * (18496 * NG ^ 3 * kk)) := by gcongr
      _ = 36992 * NF * NG ^ 4 * G * kk * Q := by ring
  have hβ3 : β ^ 3 = s ^ 3 * a ^ 3 / (512 * A0 ^ 3) := by rw [hβ]; field_simp; ring
  rw [hβ3] at h1
  have h2 : T * a ^ 3 * b ^ 2 * s ^ 3 ≤ 512 * A0 ^ 3 * (36992 * NF * NG ^ 4 * G * kk * Q) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 512 * A0 ^ 3)
    have e2 : 512 * A0 ^ 3 * (T * b ^ 2 * (s ^ 3 * a ^ 3 / (512 * A0 ^ 3))) =
        T * a ^ 3 * b ^ 2 * s ^ 3 := by field_simp
    linarith
  have hNG4 : NG ^ 4 ≤ μr ^ 4 := pow_le_pow_left₀ hNG.le hNGμ 4
  have h3 : 512 * A0 ^ 3 * (36992 * NF * NG ^ 4 * G * kk * Q) ≤
      s ^ 3 * ((36992 * 512 * 1024 * A0 ^ 3 * NF * μr ^ 4 * t ^ 3) * Q) := by
    rw [hG]
    calc 512 * A0 ^ 3 * (36992 * NF * NG ^ 4 * (256 * s ^ 2 * t ^ 2) * kk * Q)
        ≤ 512 * A0 ^ 3 * (36992 * NF * μr ^ 4 * (256 * s ^ 2 * t ^ 2) * (4 * s * t) * Q) := by
          gcongr
      _ = s ^ 3 * ((36992 * 512 * 1024 * A0 ^ 3 * NF * μr ^ 4 * t ^ 3) * Q) := by ring
  have h4 : s ^ 3 * ((36992 * 512 * 1024 * A0 ^ 3 * NF * μr ^ 4 * t ^ 3) * Q) ≤
      s ^ 3 * (E3 * Q) := by gcongr
  have h5 : T * a ^ 3 * b ^ 2 * s ^ 3 ≤ E3 * Q * s ^ 3 := by linarith
  exact le_of_mul_le_mul_right h5 (by positivity)

/-! ### The induction -/

/-- **Lemma 5.1 (= Lemma 4.8), for a fixed large `μ`.** Under the numerical conditions `hN1`–`hN6`, `hTail`
(polynomials in `μ` dominated by `2^{cμ/L₀}`), every multiset `P` satisfying the hypotheses of the lemma at
scale `δ = 2^{-n}` has `|T| a³ b² ≤ |P|² δ^{-5ε}`. Strong induction on `n`. -/
theorem rw51_induct [DecidableEq ι] {L0 μ e c0 : ℕ} (hL0 : 2 ≤ L0) (hc0 : rwA0 < 2 ^ c0)
    (he3 : 3 ≤ e) (hN1 : e + 9 ≤ μ) (hTail : 20 * (c0 + 4 + 4 * (μ * L0)) ≤ (2 ^ e) ^ 2)
    (hN2 : (36 * 14586 * 4 : ℝ) * (μ * L0 : ℕ) ≤ 2 ^ μ)
    (hN3 : (64 * 2 * 5 * 36 * 30702 * 4 * 2 : ℝ) * rwB0 ^ 2 * (μ * L0 : ℕ) ≤ 2 ^ μ)
    (hN4 : 256 * rwA0 * μ * 2 ^ e ≤ (2 : ℝ) * 4 ^ μ)
    (hN5 : 8704 * rwA0 * μ * 2 ^ e ≤ (2 : ℝ) ^ ((2 * ((μ - 5 : ℕ) : ℝ)) / L0))
    (hN6 : (36992 * 512 * 1024 : ℝ) * rwA0 ^ 3 * (4 * (μ * L0) + c0 + 4 : ℕ) * (μ : ℝ) ^ 4 *
      (2 ^ e) ^ 3 ≤ (2 : ℝ) ^ ((5 * ((μ - 5 : ℕ) : ℝ)) / L0)) :
    ∀ n (P : Finset ι) (pos : ι → ℤ × ℤ) (Tset : Finset (ℤ × ℤ)) (a b : ℝ),
      μ * L0 + 5 ≤ n → (∀ i ∈ P, OSUnitCell n (pos i)) →
      (∀ k, 1 ≤ k → k ≤ L0 → RWUniform (μ * k) n P pos) →
      (∀ i ∈ P, ∀ i' ∈ P, osAnc (μ * L0) n (pos i) ≠ osAnc (μ * L0) n (pos i') →
        2 ≤ osDist (osAnc (μ * L0) n (pos i)) (osAnc (μ * L0) n (pos i'))) →
      (∀ T ∈ Tset, OSSlopeOK n T) →
      (∀ T ∈ Tset, ∀ k, 1 ≤ k → k ≤ L0 → RWItem1 μ (μ * k) n P pos T) →
      2 ≤ a → 0 < b → (P.card : ℝ) < a * b * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) →
      (∀ T ∈ Tset, a ≤ rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T)) →
      (Tset.card : ℝ) * a ^ 3 * b ^ 2 ≤ (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P pos Tset a b hn hPu hunif hsep hT h1 ha hb hab hN
  have hμ12 : 12 ≤ μ := by omega
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have h32 : (32 : ℝ) ^ μ * P.card ^ 2 ≤ (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by
    rw [mul_comm]; gcongr; exact rw_pow32_le (by omega) (by omega)
  rcases Tset.eq_empty_or_nonempty with hemp | ⟨T0, hT0⟩
  · rw [hemp, card_empty, Nat.cast_zero, zero_mul, zero_mul]; positivity
  have hL1 : 1 ≤ L0 := by omega
  -- Step 2: the base case
  by_cases hbase : n < μ * L0 + μ
  · exact (rw51_base_one hL0 (by omega) (by omega) hbase hPu (hunif L0 hL1 le_rfl) (hT T0 hT0)
      (h1 T0 hT0 L0 hL1 le_rfl) (by linarith) hb hab (hN T0 hT0)).elim
  push Not at hbase
  have hT0r : (0 : ℝ) ≤ Tset.card := Nat.cast_nonneg _
  have h2μ : (32 : ℝ) ^ μ = 2 ^ μ * 16 ^ μ := by rw [← mul_pow]; norm_num
  -- the weak estimate (23)
  by_cases hsmall : a ≤ 2 * 4 ^ μ
  · have hw := renWang_lemma51_quadraticCount (by omega) hPu hunif hsep hT h1 ha hb hN
    have hw0 : 0 ≤ (Tset.card : ℝ) * a ^ 2 * b ^ 2 := by positivity
    calc (Tset.card : ℝ) * a ^ 3 * b ^ 2 = a * (Tset.card * a ^ 2 * b ^ 2) := by ring
      _ ≤ (2 * 4 ^ μ : ℝ) * (36 * 14586 * (2 * 4 ^ μ) * (μ * L0 : ℕ) * (P.card : ℝ) ^ 2) :=
          mul_le_mul hsmall hw hw0 (by positivity)
      _ = ((36 * 14586 * 4 : ℝ) * (μ * L0 : ℕ)) * (4 ^ μ * 4 ^ μ) * (P.card : ℝ) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ μ * (4 ^ μ * 4 ^ μ) * (P.card : ℝ) ^ 2 := by gcongr
      _ = (32 : ℝ) ^ μ * P.card ^ 2 := by rw [h2μ, ← mul_pow]; norm_num
      _ ≤ _ := h32
  push Not at hsmall
  -- Step 3: the intermediate scale `w = 2^{-μk}`
  obtain ⟨k, hk1, hkL, hsc1, hsc2, hK⟩ := rw51_scale hL1 (by omega) hPu hunif (hT T0 hT0)
    (h1 T0 hT0 L0 hL1 le_rfl) hb (hN T0 hT0) (by norm_num : (1 : ℝ) ≤ 2) hsmall
  have hjm : μ * k ≤ μ * L0 := Nat.mul_le_mul_left _ hkL.le
  -- the parameters `S = 2^σ`, `D = 2^{μ-9} = S 2^e`
  set σ := μ - e - 9 with hσ
  set s : ℝ := (2 : ℝ) ^ σ with hs_def
  set t : ℝ := (2 : ℝ) ^ e with ht_def
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hDst : (((2 ^ (μ - 9) : ℕ) : ℕ) : ℝ) = s * t := by
    push_cast; rw [hs_def, ht_def, ← pow_add]; congr 1; omega
  have hD8 : (8 : ℝ) ≤ ((2 ^ (μ - 9) : ℕ) : ℝ) := by
    have : 2 ^ 3 ≤ 2 ^ (μ - 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show 8 ≤ 2 ^ (μ - 9) by simpa using this)
  have htail := rw51_tail (c0 := c0) (σ := σ) hjm hc0 hTail hDst
  have hA0 := rwA0_pos
  rcases rw51_dichotomy (μ := μ) (D := 2 ^ (μ - 9)) hjm (by omega) (by omega) hPu hT
      (fun T hTm => h1 T hTm k hk1 hkL.le) ha hb hsc1 hN hs1 htail with hlow | hhigh
  swap
  · -- Step 5: the high-frequency case
    have hH := rw51_high hjm (by omega) (hunif k hk1 hkL.le) hsep (K := 4 * 2 ^ μ) (by positivity)
      hK hT (by linarith) hb hs0.le (A := 2 * 4 ^ μ) (by positivity) hsc2 hhigh
    have hmj : (((μ * L0 - μ * k : ℕ)) : ℝ) ≤ (μ * L0 : ℕ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hsμ : s ≤ 2 ^ μ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hB := rwB0_pos
    calc (Tset.card : ℝ) * a ^ 3 * b ^ 2
        ≤ 64 * rwB0 ^ 2 * s * (2 * 4 ^ μ) *
          (5 * (36 * 30702 * (4 * 2 ^ μ) * ((μ * L0 - μ * k : ℕ) : ℝ)) * (2 * (P.card : ℝ) ^ 2)) := hH
      _ = (64 * 2 * 5 * 36 * 30702 * 4 * 2) * rwB0 ^ 2 * ((μ * L0 - μ * k : ℕ) : ℝ) *
          (s * (4 ^ μ * 2 ^ μ)) * P.card ^ 2 := by ring
      _ ≤ (64 * 2 * 5 * 36 * 30702 * 4 * 2) * rwB0 ^ 2 * (μ * L0 : ℕ) *
          (2 ^ μ * (4 ^ μ * 2 ^ μ)) * P.card ^ 2 := by gcongr
      _ ≤ 2 ^ μ * (2 ^ μ * (4 ^ μ * 2 ^ μ)) * P.card ^ 2 := by gcongr
      _ = (32 : ℝ) ^ μ * P.card ^ 2 := by
          rw [show (32 : ℝ) = 2 * 2 * 4 * 2 by norm_num, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ _ := h32
  -- Step 6: the low-frequency case, passing to the level `n' = n - (μ - 5)`
  set n' := n - (μ - 5) with hn'
  have hnn' : n - n' = μ - 5 := by omega
  have hD9 : 2 ^ (μ - 9) + 9 ≤ 2 ^ (n - n') := by
    rw [hnn', show μ - 5 = (μ - 9) + 4 by omega, pow_add]
    have : 2 ^ 3 ≤ 2 ^ (μ - 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hNG : 2 * 2 ^ (μ - 9) + 3 < 2 ^ (μ - 7) := by
    rw [show μ - 7 = (μ - 9) + 2 by omega, pow_add]
    have : 2 ^ 3 ≤ 2 ^ (μ - 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hNF := rw51_NF (c0 := c0) (σ := σ) hjm hc0 ha
  obtain ⟨θ, kk, Tt, hβθ, hk1', hk2', hTanc, hTN, hTT⟩ := rw51_low (NF := 4 * (μ * L0) + c0 + 4)
    (NG := μ - 7) hjm (by omega : μ * L0 ≤ n') (Nat.sub_le _ _) hD9 hPu hT (by linarith) hb hs0
    hlow hNF hNG
  -- the induction hypothesis for the ancestor multiset
  have hmn' : μ * L0 ≤ n' := by omega
  have hn'n : n' ≤ n := Nat.sub_le _ _
  have hk0 : 0 < kk := by linarith
  have hNGr : (0 : ℝ) < ((μ - 7 : ℕ) : ℝ) := by exact_mod_cast (show 0 < μ - 7 by omega)
  have hNGμ : ((μ - 7 : ℕ) : ℝ) ≤ μ := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hk4 : kk ≤ 4 * s * t := by
    have := hk2'; rw [hDst] at this hD8; nlinarith
  have hab' : (P.card : ℝ) < θ / (4 * ((μ - 7 : ℕ) : ℝ) * kk) * (kk * b / 17) *
      (2 : ℝ) ^ ((n' : ℝ) - 2 * n' / L0) := by
    have hn'r : (n' : ℝ) = n - ((μ - 5 : ℕ) : ℝ) := by rw [hn']; push_cast [Nat.cast_sub (show μ - 5 ≤ n by omega)]; ring
    have hL0r : (0 : ℝ) < L0 := by exact_mod_cast (show 0 < L0 by omega)
    have e1 : (n' : ℝ) - 2 * n' / L0 =
        ((n : ℝ) - 2 * n / L0) + 2 * ((μ - 5 : ℕ) : ℝ) / L0 - ((μ - 5 : ℕ) : ℝ) := by
      rw [hn'r]; field_simp; ring
    have e2 : (2 : ℝ) ^ (μ - 5) = 16 * s * t := by
      rw [hs_def, ht_def, show μ - 5 = σ + e + 4 by omega, pow_add, pow_add]; ring
    rw [e1, Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_natCast, e2]
    exact rw51_ab_step (by linarith) hb hs0 ht0 hA0 (by positivity) hNGr hNGμ hk0 hab hβθ hN5
  have hIH := ih n' (by omega) P (fun i => osAnc n' n (pos i)) Tt
    (θ / (4 * ((μ - 7 : ℕ) : ℝ) * kk)) (kk * b / 17) (by omega)
    (fun i hi => OSUnitCell_ancestor hn'n (hPu i hi))
    (fun k' hk' hk'' => (rwUniform_anc ((Nat.mul_le_mul_left _ hk'').trans hmn') hn'n P pos).mpr
      (hunif k' hk' hk''))
    (by
      intro i hi i' hi'
      simp only [osAnc_comp hmn' hn'n]
      exact hsep i hi i' hi')
    (by
      intro T' hT'
      obtain ⟨T, hTm, rfl⟩ := hTanc T' hT'
      exact OSSlopeOK_ancestor hn'n (hT T hTm))
    (by
      intro T' hT' k' hk' hk''
      obtain ⟨T, hTm, rfl⟩ := hTanc T' hT'
      exact (rwItem1_anc ((Nat.mul_le_mul_left _ hk'').trans hmn') hn'n μ P pos T).mpr
        (h1 T hTm k' hk' hk''))
    (rw51_a_step hs0 hA0 hNGr hNGμ hk0 hk4 hβθ (by linarith))
    (by positivity) hab' hTN
  -- combining
  have hn'r : (n' : ℝ) = n - ((μ - 5 : ℕ) : ℝ) := by
    rw [hn']; push_cast [Nat.cast_sub (show μ - 5 ≤ n by omega)]; ring
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast (show 0 < L0 by omega)
  have e3 : (2 : ℝ) ^ ((5 * n' : ℝ) / L0) =
      (2 : ℝ) ^ ((5 * n : ℝ) / L0) / (2 : ℝ) ^ ((5 * ((μ - 5 : ℕ) : ℝ)) / L0) := by
    rw [← Real.rpow_sub two_pos]; congr 1; rw [hn'r]; field_simp
  rw [e3] at hIH
  have hG : (4 : ℝ) ^ (n - n') = 256 * s ^ 2 * t ^ 2 := by
    rw [hnn', hs_def, ht_def, show μ - 5 = σ + e + 4 by omega, pow_add, pow_add,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]; ring
  have hE3 : (0 : ℝ) < (2 : ℝ) ^ ((5 * ((μ - 5 : ℕ) : ℝ)) / L0) := Real.rpow_pos_of_pos two_pos _
  set E3 : ℝ := (2 : ℝ) ^ ((5 * ((μ - 5 : ℕ) : ℝ)) / L0) with hE3def
  have hQ0 : 0 ≤ (P.card : ℝ) ^ 2 * ((2 : ℝ) ^ ((5 * n : ℝ) / L0) / E3) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (Real.rpow_nonneg (by norm_num) _) hE3.le)
  set Q : ℝ := (P.card : ℝ) ^ 2 * ((2 : ℝ) ^ ((5 * n : ℝ) / L0) / E3) with hQdef
  set NF : ℝ := ((4 * (μ * L0) + c0 + 4 : ℕ) : ℝ) with hNFdef
  set NG : ℝ := ((μ - 7 : ℕ) : ℝ) with hNGdef
  have hfin : (Tset.card : ℝ) * a ^ 3 * b ^ 2 ≤ E3 * Q :=
    renWang_lemma51_induction_arith (T := Tset.card) (Tt := Tt.card) (a := a) (b := b) (θ := θ) (kk := kk) (NG := NG)
      (NF := NF) (G := (4 : ℝ) ^ (n - n')) (μr := μ) (s := s) (t := t) (A0 := rwA0) (Q := Q)
      (E3 := E3) (Nat.cast_nonneg Tt.card) (by linarith) hb hs0 ht0 hA0 hNGr hNGμ
      (Nat.cast_nonneg _) hk0 hk4 hG hQ0 hβθ hTT hIH hN6
  calc (Tset.card : ℝ) * a ^ 3 * b ^ 2 ≤ E3 * Q := hfin
    _ = _ := by rw [hQdef, mul_comm E3, mul_assoc, div_mul_cancel₀ _ hE3.ne']

/-! ### Choice of `μ` -/

/-- Polynomials are eventually dominated by `2^{cμ}`. -/
theorem rw_eventually_poly_le (C c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ μ : ℕ in Filter.atTop, C * (μ : ℝ) ^ k ≤ (2 : ℝ) ^ (c * μ) := by
  have hr : 1 < (2 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc
  have e : ∀ μ : ℕ, ((2 : ℝ) ^ c) ^ μ = (2 : ℝ) ^ (c * μ) := fun μ => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rcases le_or_gt C 0 with hC | hC
  · exact Filter.Eventually.of_forall fun μ =>
      (mul_nonpos_of_nonpos_of_nonneg hC (by positivity)).trans (Real.rpow_nonneg (by norm_num) _)
  · have h := (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (gt_mem_nhds (inv_pos.mpr hC))
    filter_upwards [h] with μ hμ
    have hrμ : 0 < ((2 : ℝ) ^ c) ^ μ := by positivity
    rw [div_lt_iff₀ hrμ] at hμ
    rw [← e]
    calc C * (μ : ℝ) ^ k ≤ C * (C⁻¹ * ((2 : ℝ) ^ c) ^ μ) := by gcongr
      _ = ((2 : ℝ) ^ c) ^ μ := by field_simp

theorem rw_eventually_poly_le_pow (C : ℝ) (k : ℕ) :
    ∀ᶠ μ : ℕ in Filter.atTop, C * (μ : ℝ) ^ k ≤ (2 : ℝ) ^ μ := by
  filter_upwards [rw_eventually_poly_le C 1 one_pos k] with μ h
  rwa [one_mul, Real.rpow_natCast] at h

/-- `2^{c(μ - 5)/L₀} = 2^{(c/L₀) μ} / 2^{5c/L₀}`. -/
theorem rw_rpow_shift {μ L0 : ℕ} (c : ℝ) (hμ : 5 ≤ μ) (hL0 : 0 < L0) :
    (2 : ℝ) ^ ((c * ((μ - 5 : ℕ) : ℝ)) / L0) = (2 : ℝ) ^ (c / L0 * μ) / (2 : ℝ) ^ (5 * c / L0) := by
  rw [← Real.rpow_sub two_pos]
  congr 1
  have hL : (L0 : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
  push_cast [Nat.cast_sub hμ]
  field_simp

/-- **Lemma 5.1 (= Lemma 4.8) of Ren–Wang, for `Δ` small.** For every `L₀ ≥ 2` (`ε = 1/L₀`) there is `μ₀`
such that for `Δ = 2^{-μL₀}` with `μ ≥ μ₀`, every multiset `P` of dyadic `δ`-squares (`δ = 2^{-n} ≤ Δ/32`)
that is uniform at the levels `Δ^{kε}` and `Δ`-separated, and every set `T` of tubes satisfying (1) and (2)
with `a ≥ 2`, `ab > δ^{1-2ε}|P|`, satisfy `|T| ≤ |P|² δ^{-5ε}/(a³b²)`. -/
theorem rw_lemma_51 [DecidableEq ι] {L0 : ℕ} (hL0 : 2 ≤ L0) :
    ∃ μ0 : ℕ, ∀ μ, μ0 ≤ μ →
    ∀ n (P : Finset ι) (pos : ι → ℤ × ℤ) (Tset : Finset (ℤ × ℤ)) (a b : ℝ),
      μ * L0 + 5 ≤ n → (∀ i ∈ P, OSUnitCell n (pos i)) →
      (∀ k, 1 ≤ k → k ≤ L0 → RWUniform (μ * k) n P pos) →
      (∀ i ∈ P, ∀ i' ∈ P, osAnc (μ * L0) n (pos i) ≠ osAnc (μ * L0) n (pos i') →
        2 ≤ osDist (osAnc (μ * L0) n (pos i)) (osAnc (μ * L0) n (pos i'))) →
      (∀ T ∈ Tset, OSSlopeOK n T) →
      (∀ T ∈ Tset, ∀ k, 1 ≤ k → k ≤ L0 → RWItem1 μ (μ * k) n P pos T) →
      2 ≤ a → 0 < b → (P.card : ℝ) < a * b * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) →
      (∀ T ∈ Tset, a ≤ rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T)) →
      (Tset.card : ℝ) * a ^ 3 * b ^ 2 ≤ (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt rwA0 (by norm_num : (1 : ℝ) < 2)
  have hL0p : 0 < L0 := by omega
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast hL0p
  have hA := rwA0_pos
  set K : ℝ := (L0 : ℝ) + c0 + 16 with hK
  have hK0 : 0 < K := by positivity
  have hev : ∀ᶠ μ : ℕ in Filter.atTop, ∀ n (P : Finset ι) (pos : ι → ℤ × ℤ)
      (Tset : Finset (ℤ × ℤ)) (a b : ℝ),
      μ * L0 + 5 ≤ n → (∀ i ∈ P, OSUnitCell n (pos i)) →
      (∀ k, 1 ≤ k → k ≤ L0 → RWUniform (μ * k) n P pos) →
      (∀ i ∈ P, ∀ i' ∈ P, osAnc (μ * L0) n (pos i) ≠ osAnc (μ * L0) n (pos i') →
        2 ≤ osDist (osAnc (μ * L0) n (pos i)) (osAnc (μ * L0) n (pos i'))) →
      (∀ T ∈ Tset, OSSlopeOK n T) →
      (∀ T ∈ Tset, ∀ k, 1 ≤ k → k ≤ L0 → RWItem1 μ (μ * k) n P pos T) →
      2 ≤ a → 0 < b → (P.card : ℝ) < a * b * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) →
      (∀ T ∈ Tset, a ≤ rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T)) →
      (Tset.card : ℝ) * a ^ 3 * b ^ 2 ≤ (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by
    filter_upwards [Filter.eventually_ge_atTop 12,
      rw_eventually_poly_le_pow (4096 * K) 1,
      rw_eventually_poly_le_pow (36 * 14586 * 4 * L0) 1,
      rw_eventually_poly_le_pow ((64 * 2 * 5 * 36 * 30702 * 4 * 2) * rwB0 ^ 2 * L0) 1,
      rw_eventually_poly_le_pow (256 * rwA0 * (8 * K)) 2,
      rw_eventually_poly_le (8704 * rwA0 * (8 * K) * (2 : ℝ) ^ (5 * 2 / (L0 : ℝ))) (2 / L0)
        (by positivity) 2,
      rw_eventually_poly_le ((36992 * 512 * 1024) * rwA0 ^ 3 * (4 * L0 + c0 + 4) * (8 * K) ^ 3 *
        (2 : ℝ) ^ (5 * 5 / (L0 : ℝ))) (5 / L0) (by positivity) 8]
      with μ hμ12 h1 h2 h3 h4 h5 h6
    simp only [pow_one] at h1 h2 h3
    have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast (show 1 ≤ μ by omega)
    set M := μ * L0 + c0 + 16 with hM
    set e := Nat.log 2 M + 3 with he
    have hM0 : M ≠ 0 := by omega
    have hMe : 4 * M < 2 ^ e := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
      rw [he, show Nat.log 2 M + 3 = (Nat.log 2 M).succ + 2 by omega, pow_add]; omega
    have heM : 2 ^ e ≤ 8 * M := by
      have := Nat.pow_log_le_self 2 hM0
      rw [he, pow_add]; omega
    have hMK : (M : ℝ) ≤ K * μ := by
      have eM : (M : ℝ) = μ * L0 + c0 + 16 := by rw [hM]; push_cast; ring
      have hc : (0 : ℝ) ≤ c0 + 16 := by positivity
      have := mul_le_mul_of_nonneg_left hμ1 hc
      rw [eM, hK]; linarith
    have h2e : (2 : ℝ) ^ e ≤ 8 * K * μ := by
      have : ((2 ^ e : ℕ) : ℝ) ≤ ((8 * M : ℕ) : ℝ) := by exact_mod_cast heM
      push_cast at this; linarith
    have he3 : 3 ≤ e := by omega
    have hTail : 20 * (c0 + 4 + 4 * (μ * L0)) ≤ (2 ^ e) ^ 2 := by
      have h16 : 16 ≤ M := by omega
      calc 20 * (c0 + 4 + 4 * (μ * L0)) ≤ 16 * (16 * M) := by omega
        _ ≤ 16 * (M * M) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right M h16)
        _ = (4 * M) * (4 * M) := by ring
        _ ≤ 2 ^ e * 2 ^ e := Nat.mul_le_mul hMe.le hMe.le
        _ = (2 ^ e) ^ 2 := (sq _).symm
    have hN1 : e + 9 ≤ μ := by
      have : (2 : ℝ) ^ (e + 9) ≤ 2 ^ μ := by
        rw [pow_add]
        calc (2 : ℝ) ^ e * 2 ^ 9 ≤ 8 * K * μ * 2 ^ 9 := by gcongr
          _ = 4096 * K * μ := by ring
          _ ≤ 2 ^ μ := h1
      exact (pow_le_pow_iff_right₀ (by norm_num)).mp this
    have hmu : ((μ * L0 : ℕ) : ℝ) = μ * L0 := by push_cast; ring
    refine rw51_induct (e := e) hL0 hc0 he3 hN1 hTail ?_ ?_ ?_ ?_ ?_
    · rw [hmu]; linarith
    · rw [hmu]; linarith
    · have h24 : (2 : ℝ) ^ μ ≤ 2 * 4 ^ μ := by
        have : (2 : ℝ) ^ μ ≤ 4 ^ μ := pow_le_pow_left₀ (by norm_num) (by norm_num) μ
        linarith [pow_pos (by norm_num : (0 : ℝ) < 4) μ]
      calc 256 * rwA0 * μ * 2 ^ e ≤ 256 * rwA0 * μ * (8 * K * μ) := by gcongr
        _ = 256 * rwA0 * (8 * K) * (μ : ℝ) ^ 2 := by ring
        _ ≤ 2 ^ μ := h4
        _ ≤ 2 * 4 ^ μ := h24
    · rw [rw_rpow_shift 2 (by omega) hL0p, le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
      calc 8704 * rwA0 * μ * 2 ^ e * (2 : ℝ) ^ (5 * 2 / (L0 : ℝ))
          ≤ 8704 * rwA0 * μ * (8 * K * μ) * (2 : ℝ) ^ (5 * 2 / (L0 : ℝ)) := by gcongr
        _ = 8704 * rwA0 * (8 * K) * (2 : ℝ) ^ (5 * 2 / (L0 : ℝ)) * (μ : ℝ) ^ 2 := by ring
        _ ≤ _ := h5
    · rw [rw_rpow_shift 5 (by omega) hL0p, le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
      have hNF : (((4 * (μ * L0) + c0 + 4 : ℕ)) : ℝ) ≤ (4 * L0 + c0 + 4) * μ := by
        push_cast
        have hc : (0 : ℝ) ≤ c0 + 4 := by positivity
        have := mul_le_mul_of_nonneg_left hμ1 hc
        linarith
      calc (36992 * 512 * 1024 : ℝ) * rwA0 ^ 3 * ((4 * (μ * L0) + c0 + 4 : ℕ) : ℝ) * (μ : ℝ) ^ 4 *
            (2 ^ e) ^ 3 * (2 : ℝ) ^ (5 * 5 / (L0 : ℝ))
          ≤ (36992 * 512 * 1024 : ℝ) * rwA0 ^ 3 * ((4 * L0 + c0 + 4) * μ) * (μ : ℝ) ^ 4 *
            (8 * K * μ) ^ 3 * (2 : ℝ) ^ (5 * 5 / (L0 : ℝ)) := by gcongr
        _ = (36992 * 512 * 1024) * rwA0 ^ 3 * (4 * L0 + c0 + 4) * (8 * K) ^ 3 *
            (2 : ℝ) ^ (5 * 5 / (L0 : ℝ)) * (μ : ℝ) ^ 8 := by ring
        _ ≤ _ := h6
  obtain ⟨μ0, hμ0⟩ := Filter.eventually_atTop.mp hev
  exact ⟨μ0, hμ0⟩

/-- **Lemma 4.8 of Ren–Wang** with a constant depending only on `ε = 1/L₀`, for every `Δ = 2^{-μL₀}`,
`μ ≥ 1`: `|T| a³ b² ≤ C_ε |P|² δ^{-5ε}`. Below the threshold `μ₀` of `rw_lemma_51` the weak estimate (23)
and `a ≤ |D_Δ(P)| ≤ Δ^{-2}` suffice. -/
theorem rw_lemma_51_const [DecidableEq ι] {L0 : ℕ} (hL0 : 2 ≤ L0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ, 1 ≤ μ →
    ∀ n (P : Finset ι) (pos : ι → ℤ × ℤ) (Tset : Finset (ℤ × ℤ)) (a b : ℝ),
      μ * L0 + 5 ≤ n → (∀ i ∈ P, OSUnitCell n (pos i)) →
      (∀ k, 1 ≤ k → k ≤ L0 → RWUniform (μ * k) n P pos) →
      (∀ i ∈ P, ∀ i' ∈ P, osAnc (μ * L0) n (pos i) ≠ osAnc (μ * L0) n (pos i') →
        2 ≤ osDist (osAnc (μ * L0) n (pos i)) (osAnc (μ * L0) n (pos i'))) →
      (∀ T ∈ Tset, OSSlopeOK n T) →
      (∀ T ∈ Tset, ∀ k, 1 ≤ k → k ≤ L0 → RWItem1 μ (μ * k) n P pos T) →
      2 ≤ a → 0 < b → (P.card : ℝ) < a * b * (2 : ℝ) ^ ((n : ℝ) - 2 * n / L0) →
      (∀ T ∈ Tset, a ≤ rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T)) →
      (Tset.card : ℝ) * a ^ 3 * b ^ 2 ≤ C * (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by
  obtain ⟨μ0, hμ0⟩ := rw_lemma_51 (ι := ι) hL0
  set C0 : ℝ := (4 : ℝ) ^ (μ0 * L0) * (36 * 14586 * (2 * 4 ^ μ0) * (μ0 * L0 : ℕ)) with hC0
  refine ⟨max 1 C0, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro μ hμ n P pos Tset a b hn hPu hunif hsep hT h1 ha hb hab hN
  have hE : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 * n : ℝ) / L0) := Real.one_le_rpow (by norm_num) (by positivity)
  have hP0 : (0 : ℝ) ≤ (P.card : ℝ) ^ 2 := by positivity
  by_cases hbig : μ0 ≤ μ
  · calc (Tset.card : ℝ) * a ^ 3 * b ^ 2 ≤ (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) :=
          hμ0 μ hbig n P pos Tset a b hn hPu hunif hsep hT h1 ha hb hab hN
      _ = 1 * (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by ring
      _ ≤ max 1 C0 * (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by
          gcongr; exact le_max_left _ _
  push Not at hbig
  rcases Tset.eq_empty_or_nonempty with hemp | ⟨T0, hT0⟩
  · rw [hemp, card_empty, Nat.cast_zero, zero_mul, zero_mul]
    have : (0 : ℝ) ≤ max 1 C0 := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hw := renWang_lemma51_quadraticCount (by omega) hPu hunif hsep hT h1 ha hb hN
  have ha4 : a ≤ (4 : ℝ) ^ (μ * L0) := by
    have h := hN T0 hT0
    have : rwNcount (μ * L0) n b P pos (fun i => osNear n 6 (pos i) T0) ≤ 4 ^ (μ * L0) :=
      le_trans (card_filter_le _ _) (rwD_card_le_four_pow (r := μ * L0) (by omega) hPu)
    exact h.trans (by exact_mod_cast this)
  have hw0 : 0 ≤ (Tset.card : ℝ) * a ^ 2 * b ^ 2 := by positivity
  have hmono : (4 : ℝ) ^ (μ * L0) * (36 * 14586 * (2 * 4 ^ μ) * (μ * L0 : ℕ)) ≤ C0 := by
    rw [hC0]
    have h1' : μ * L0 ≤ μ0 * L0 := Nat.mul_le_mul_right _ hbig.le
    have : ((μ * L0 : ℕ) : ℝ) ≤ ((μ0 * L0 : ℕ) : ℝ) := by exact_mod_cast h1'
    gcongr <;> norm_num
  calc (Tset.card : ℝ) * a ^ 3 * b ^ 2 = a * (Tset.card * a ^ 2 * b ^ 2) := by ring
    _ ≤ (4 : ℝ) ^ (μ * L0) * (36 * 14586 * (2 * 4 ^ μ) * (μ * L0 : ℕ) * (P.card : ℝ) ^ 2) :=
        mul_le_mul ha4 hw hw0 (by positivity)
    _ = ((4 : ℝ) ^ (μ * L0) * (36 * 14586 * (2 * 4 ^ μ) * (μ * L0 : ℕ))) * (P.card : ℝ) ^ 2 := by
        ring
    _ ≤ max 1 C0 * (P.card : ℝ) ^ 2 * 1 := by
        rw [mul_one]; gcongr; exact hmono.trans (le_max_right _ _)
    _ ≤ max 1 C0 * (P.card : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * n : ℝ) / L0) := by
        have : (0 : ℝ) ≤ max 1 C0 * (P.card : ℝ) ^ 2 :=
          mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hP0
        gcongr

end

end Kolmogorov.PointToSet
