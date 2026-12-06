/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionCounting
import EffectiveDimension.Distance.CholakProjectionFailure
import EffectiveDimension.Distance.CholakOverloadRank
import EffectiveDimension.Projections.OracleRankLength
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 4 at one scale

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5. Fix the point,
the direction and the oracle. At one precision `r`, with a parent precision
`q`, a failure of the half-information bound together with retention forces
one of two inequalities, each with a logarithmic error:

* `2εr − 2q − 2δr ≤ O(log r)` (the centre of `e` is kept, and the decoding
  count of a separated pair applies), or
* `K^A_{q-2}(e) ≤ 2δr + O(log r)` (the centre of `e` is dropped, so its parent
  is overloaded, or the centre itself is cheap).

All parameters of the c.e. relations are coded in one record of
logarithmic length.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability InnerProductSpace RealInnerProductSpace

noncomputable section

theorem logb_two_le_two_mul {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 y ≤ 2 * y := by
  have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

theorem logb_le_lin {K y r : ℝ} (hK : 0 < K) (hy : 0 < y) (hr : 0 ≤ r)
    (h : y ≤ K * (r + 2)) : Real.logb 2 y ≤ Real.logb 2 K + Real.logb 2 (r + 2) := by
  rw [← Real.logb_mul hK.ne' (by linarith)]
  exact Real.logb_le_logb_of_le (by norm_num) hy h

/-- A nine-entry parameter record whose entries are linear in `r` has
logarithmic length. -/
theorem paramCode_length_log {Cp : ℝ} (hCp : 1 ≤ Cp) (r : ℕ) (l : List ℕ) (hl : l.length = 9)
    (h : ∀ n ∈ l, (n : ℝ) ≤ Cp * ((r : ℝ) + 2)) :
    ((paramCode l).length : ℝ) ≤
      18 * Real.logb 2 ((r : ℝ) + 2) + (18 * Real.logb 2 (Cp + 1) + 27) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈Cp * ((r : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have hlt : ∀ n ∈ l, n < 2 ^ (Nat.log 2 P + 1) := by
    intro n hn
    have h1 : n ≤ P := by
      have h2 : (n : ℝ) ≤ P := (h n hn).trans (hP ▸ Nat.le_ceil _)
      exact_mod_cast h2
    exact lt_of_le_of_lt h1 (Nat.lt_pow_succ_log_self (by norm_num) P)
  have hlen := paramCode_length_le l _ hlt
  rw [hl] at hlen
  have hlen' : ((paramCode l).length : ℝ) ≤ 9 * (2 * ((Nat.log 2 P : ℕ) + 1 : ℝ) + 1) := by
    exact_mod_cast hlen
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hL0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hC0 : 0 ≤ Real.logb 2 (Cp + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlog : (Nat.log 2 P : ℝ) ≤ Real.logb 2 (Cp + 1) + Real.logb 2 ((r : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos P with hP0 | hP0
    · rw [hP0]; simp only [Nat.log_zero_right, Nat.cast_zero]; linarith
    · have h1 := Real.natLog_le_logb P 2
      push_cast at h1
      have hPpos : (0 : ℝ) < P := by exact_mod_cast hP0
      have hP1 : (P : ℝ) ≤ Cp * ((r : ℝ) + 2) + 1 := by
        rw [hP]; exact (Nat.ceil_lt_add_one (by positivity)).le
      refine h1.trans (logb_le_lin (by linarith) hPpos hr0 ?_)
      nlinarith
  linarith

theorem trueRowRel_congr {A O : Set ℕ} {vO : ℕ → Q2} {K₀ B : ℕ} {a a' : BitString}
    (h0 : param a 0 = param a' 0) (h1 : param a 1 = param a' 1) (h3 : param a 3 = param a' 3)
    (h4 : param a 4 = param a' 4) (h5 : param a 5 = param a' 5) (z : BitString) :
    TrueRowRel A O vO K₀ B a z ↔ TrueRowRel A O vO K₀ B a' z := by
  simp only [TrueRowRel, XRel, h0, h1, h3, h4, h5]

theorem two_pow_parent_le {q r : ℕ} (h : 2 * q + 8 ≤ r) :
    (144 : ℝ) / 2 ^ r ≤ (1 / 2 ^ q) ^ 2 := by
  have h1 : (2 : ℝ) ^ (2 * q) * 2 ^ 8 ≤ 2 ^ r := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (1 / 2 ^ q : ℝ) ^ 2 = 1 / 2 ^ (2 * q) := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm]
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at h1 ⊢
  have := pow_pos (two_pos (α := ℝ)) (2 * q)
  linarith

theorem log_le_of_card_le {n k : ℕ} (h : n ≤ 2 ^ k) : Nat.log 2 n ≤ k :=
  (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) k).le

/-- Theorem 4 at one scale. -/
theorem theorem4_scale (A : Set ℕ) {e : PlanePoint} (he : ‖e‖ = 1) (x : PlanePoint)
    (δ ε : ℚ) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s q : ℕ, s ≤ r → 5 ≤ r → 2 ≤ q → 2 * q + 8 ≤ r →
      RetainsPointAt A e x δ r → ¬ MixedHalfAt A e x ⟪e, x⟫_ℝ ε r s →
      2 * (ε : ℝ) * r - 2 * q - 2 * (δ : ℝ) * r ≤ C * Real.logb 2 ((r : ℝ) + 2) + C ∨
      (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius (q - 2)) : ℝ) ≤
        2 * (δ : ℝ) * r + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  classical
  obtain ⟨O, hO⟩ : ∃ O, O = oracleJoin A (pointOracle e) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i, |(x i : ℝ)| ≤ M := by
    refine ⟨⌈|x 0| + |x 1|⌉₊, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      linarith only [Nat.le_ceil (|x 0| + |x 1|), abs_nonneg (x 0), abs_nonneg (x 1)]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 4 * M + 5 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ, hmono, huse⟩ := exists_universal_string_operator O
  have he₀ : ∀ i, |(chartPoint e i : ℝ)| ≤ 3 / 2 := chartPoint_le he
  -- constants
  obtain ⟨C₁, hC₁, hfail⟩ := failure_program A e x ε
  obtain ⟨C₂, hC₂, hchain⟩ := grid_chain A x
  obtain ⟨C₃, hC₃, hret⟩ := retention_grid A e x δ
  have hAO : TuringReducible (charOracle A) (charOracle O) := hO ▸ oracle_joins A (pointOracle e)
  have hvO : ComputableIn {charOracle O} (trueCentre e) := hO ▸ trueCentre_computableIn A e
  obtain ⟨C₄, hC₄, hrankO⟩ := exists_oracleComplexity_le_short_rank O
    (TrueRowRel A O (trueCentre e) K₀ K₀) (uniformlyREIn_TrueRowRel A O hAO _ hvO K₀ K₀)
  obtain ⟨C₅, hC₅, hrankV⟩ := exists_oracleComplexity_le_short_rank A
    (KeptRel A Φ hΦ K₀ K₀ (chartPoint e)) (uniformlyREIn_KeptRel A Φ hΦ K₀ K₀ (chartPoint e))
  obtain ⟨C₆, hC₆, hcount⟩ := decoding_count A Φ hΦ K₀ K₀ (chartPoint e) he₀
  obtain ⟨C₇, hC₇, hover⟩ := overloadedParent_complexity_le_rank_budget A
    (NomRel A Φ hΦ K₀ K₀ (chartPoint e)) (uniformlyREIn_NomRel A Φ hΦ K₀ K₀ (chartPoint e))
    parentOf parentOf_computable capOf capOf_computable (fun a => pow_pos two_pos _)
  obtain ⟨c₈, hc₈⟩ := oracle_precision_parameter_finite_cost A
    (fun _ : Unit => fun p : BitString × ℕ => gridCode p.1 p.2)
    (fun _ => gridCode_computable Computable.fst Computable.snd)
  obtain ⟨c₀, hc₀⟩ := trueCentre_complexity_le A
  obtain ⟨Mx, hMx, hlinx⟩ := advisedGridCode_complexity_linear_at_point 2 (by decide) A x
  obtain ⟨Me, hMe, hline⟩ := advisedGridCode_complexity_linear_at_point 2 (by decide) A e
  -- derived constants
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = 1 + Mx + 3 * C₁ + Me + 4 + |c₀| := ⟨_, rfl⟩
  have hCp1 : 1 ≤ Cp := by
    rw [hCp]
    linarith only [hMx, hC₁, hMe, abs_nonneg c₀]
  obtain ⟨Da, hDa⟩ : ∃ Da : ℝ, Da = 18 * Real.logb 2 (Cp + 1) + 27 := ⟨_, rfl⟩
  have hDa0 : 0 ≤ Da := by
    have hlogCp := Real.logb_nonneg (b := 2) (by norm_num)
      (show (1 : ℝ) ≤ Cp + 1 by linarith only [hCp1])
    rw [hDa]
    linarith only [hlogCp]
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = Cp + 2 * Da + 75 := ⟨_, rfl⟩
  have hKb1 : 1 ≤ Kb := by rw [hKb]; linarith only [hCp1, hDa0]
  obtain ⟨lK, hlK⟩ : ∃ lK : ℝ, lK = Real.logb 2 Kb := ⟨_, rfl⟩
  have hlK0 : 0 ≤ lK := by rw [hlK]; exact Real.logb_nonneg (by norm_num) hKb1
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 200 + 2 * C₁ + C₂ + 4 * C₃ + 4 * C₄ + 2 * C₅ + C₆ +
    2 * C₇ + 2 * |c₈| + 10 * Da + 20 * lK + 50 := ⟨_, rfl⟩
  have hCfc : 2 * C₁ + C₂ + 4 * C₃ + 4 * C₄ + 2 * C₅ + C₆ + 2 * C₇ + 2 * |c₈| + 10 * Da +
      20 * lK + 50 ≤ Cf := by rw [hCf]; linarith only
  have hCf0 : 0 ≤ Cf := by
    rw [hCf]
    linarith only [hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hC₇, abs_nonneg c₈, hDa0, hlK0]
  refine ⟨Cf, hCf0, ?_⟩
  intro r s q hs hr5 hq2 hqr hretain hnot
  -- notation
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2 ((r : ℝ) + 2) := ⟨_, rfl⟩
  rw [← hL]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.logb_nonneg (by norm_num) (by linarith only [hr0])
  have hLr : L ≤ 2 * ((r : ℝ) + 2) := by rw [hL]; exact logb_two_le_two_mul (by linarith only [hr0])
  have hlog : ∀ y : ℝ, 0 < y → y ≤ Kb * ((r : ℝ) + 2) → Real.logb 2 y ≤ lK + L := by
    intro y hy h
    rw [hlK, hL]
    exact logb_le_lin (lt_of_lt_of_le zero_lt_one hKb1) hy hr0 h
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hDar : Da ≤ Da * ((r : ℝ) + 2) := le_mul_of_one_le_right hDa0 (by linarith only [hr0])
  have hKbig : ∀ y : ℝ, y ≤ Cp * ((r : ℝ) + 2) + 2 * (18 * L + Da) + 3 → y ≤ Kb * ((r : ℝ) + 2) := by
    intro y hy
    rw [hKb]
    linarith only [hy, hLr, hDar, hr0]
  have hlog' : ∀ y : ℝ, 0 < y → y ≤ Cp * ((r : ℝ) + 2) + 2 * (18 * L + Da) + 3 →
      Real.logb 2 y ≤ lK + L := fun y hy h => hlog y hy (hKbig y h)
  have hqr' : (q : ℝ) + 4 ≤ r := by
    have : q + 4 ≤ r := by omega
    exact_mod_cast this
  -- the failure program
  obtain ⟨π, hπ, hm⟩ := hfail r s hs hnot
  rw [← hO] at hπ
  rw [← hL] at hm
  -- complexities
  obtain ⟨kX, hkX⟩ : ∃ k, k = oracleComplexity A (xCode x r) := ⟨_, rfl⟩
  obtain ⟨kS, hkS⟩ : ∃ k, k = oracleComplexity A (xCode x s) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ k, k = oraclePrefixComplexityNat A (xCode x r) (xCode x s) := ⟨_, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z, z = vcode (trueCentre e r) := ⟨_, rfl⟩
  obtain ⟨kE, hkE⟩ : ∃ k, k = oracleComplexity A z₀ := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ k, k = π.length := ⟨_, rfl⟩
  rw [← hJ, ← hmdef] at hm
  have hch := hchain r s hs
  rw [← hkX, ← hkS, ← hJ, ← hL] at hch
  have hXlin : (kX : ℝ) + 1 ≤ Mx * ((r : ℝ) + 2) := by rw [hkX]; exact hlinx [] r
  have hSlin : (kS : ℝ) + 1 ≤ Mx * ((r : ℝ) + 2) := by
    have h1 : (kS : ℝ) + 1 ≤ Mx * ((s : ℝ) + 2) := by rw [hkS]; exact hlinx [] s
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hsr]) hMx.le)
  have hJlin : (J : ℝ) + 1 ≤ Mx * ((r : ℝ) + 2) := by rw [hJ]; exact hlinx (xCode x s) r
  have hElin : (kE : ℝ) ≤ (Me + 4 + |c₀|) * ((r : ℝ) + 2) := by
    have h1 := hc₀ e r
    have h2 := hline [] r
    have h3 : Real.logb 2 ((r : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1) :=
      logb_two_le_two_mul (by linarith only [hr0])
    have h4 : (kE : ℝ) ≤ (oracleComplexity A (vcode (realDyadicGrid e r)) : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 1) + c₀ := by rw [hkE, hz₀]; exact h1
    have h5 : (oracleComplexity A (vcode (realDyadicGrid e r)) : ℝ) + 1 ≤ Me * ((r : ℝ) + 2) := h2
    have hslack : |c₀| ≤ |c₀| * ((r : ℝ) + 2) :=
      le_mul_of_one_le_right (abs_nonneg c₀) (by linarith only [hr0])
    linarith only [h3, h4, h5, hslack, le_abs_self c₀]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmlin : (m : ℝ) ≤ (Mx + 3 * C₁) * ((r : ℝ) + 2) := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hεr : 0 ≤ (ε : ℝ) * r := mul_nonneg (by exact_mod_cast hε) hr0
    have hCL : C₁ * L ≤ C₁ * (2 * ((r : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left hLr hC₁
    have hC : C₁ ≤ C₁ * ((r : ℝ) + 2) :=
      le_mul_of_one_le_right hC₁ (by linarith only [hr0])
    linarith only [hm, hJlin, hJ0, hεr, hCL, hC]
  -- the true row and its size
  obtain ⟨a₀, ha₀⟩ : ∃ a, a = paramCode [r, s, q, kX, kS, m, 0, 0, 0] := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : BitString → Finset BitString, S = fun a' =>
    (TrueRowRel_finite A O (trueCentre e) K₀ K₀ a').toFinset := ⟨_, rfl⟩
  have hSmem : ∀ a' z, z ∈ S a' ↔ TrueRowRel A O (trueCentre e) K₀ K₀ a' z :=
    fun a' z => by rw [hSdef]; exact Set.Finite.mem_toFinset _
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.log 2 (S a₀).card := ⟨_, rfl⟩
  -- the parameter record
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * (18 * L + Da) + 2 + 2 * (lK + L) + C₅ + 6 := ⟨_, rfl⟩
  obtain ⟨Rb, hRb⟩ : ∃ R : ℝ, R = (kE : ℝ) + 2 * t - 2 * kX - Λ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌊Rb⌋₊ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = paramCode [r, s, q, kX, kS, m, t, kE, b] := ⟨_, rfl⟩
  have hp (i : ℕ) (hi : i < 9) : param a i = [r, s, q, kX, kS, m, t, kE, b][i] := by
    rw [ha]; exact param_paramCode [r, s, q, kX, kS, m, t, kE, b] i hi
  have hp₀ (i : ℕ) (hi : i < 9) : param a₀ i = [r, s, q, kX, kS, m, 0, 0, 0][i] := by
    rw [ha₀]; exact param_paramCode [r, s, q, kX, kS, m, 0, 0, 0] i hi
  have hp0 : param a 0 = r := hp 0 (by norm_num)
  have hp1 : param a 1 = s := hp 1 (by norm_num)
  have hp2 : param a 2 = q := hp 2 (by norm_num)
  have hp3 : param a 3 = kX := hp 3 (by norm_num)
  have hp4 : param a 4 = kS := hp 4 (by norm_num)
  have hp5 : param a 5 = m := hp 5 (by norm_num)
  have hp6 : param a 6 = t := hp 6 (by norm_num)
  have hp7 : param a 7 = kE := hp 7 (by norm_num)
  have hp8 : param a 8 = b := hp 8 (by norm_num)
  have hSa : S a = S a₀ := by
    ext z
    rw [hSmem, hSmem]
    exact trueRowRel_congr (by rw [hp0, hp₀ 0 (by norm_num)]; rfl)
      (by rw [hp1, hp₀ 1 (by norm_num)]; rfl) (by rw [hp3, hp₀ 3 (by norm_num)]; rfl)
      (by rw [hp4, hp₀ 4 (by norm_num)]; rfl) (by rw [hp5, hp₀ 5 (by norm_num)]; rfl) z
  -- the target is in the true row
  have hxrow : TrueRowRel A O (trueCentre e) K₀ K₀ a (xCode x r) := by
    have := xCode_trueRow A he x M hM (by omega) hs π (hO ▸ hπ) hp0 hp1
      (by rw [hp3, hkX]) (by rw [hp4, hkS]) (by rw [hp5, hmdef])
    rw [← hO, ← hK₀] at this
    exact this
  have hSne : 0 < (S a).card := Finset.card_pos.mpr ⟨_, (hSmem a _).mpr hxrow⟩
  have hScard : (S a).card ≤ 2 ^ kX := by
    refine oracleConditionalSublevel_card_le A [] (S a) kX (fun z hz => ?_)
    have h := ((hSmem a z).mp hz).1.2.1
    rw [hp3] at h
    exact h
  have htX : t ≤ kX := by rw [ht, ← hSa]; exact log_le_of_card_le hScard
  have htcard : 2 ^ t ≤ (S a).card := by
    rw [ht, hSa]; exact Nat.pow_log_le_self 2 (by rw [← hSa]; exact hSne.ne')
  -- parameter sizes
  have hRble : Rb ≤ kE := by
    have htlin : (t : ℝ) ≤ kX := by exact_mod_cast htX
    have hΛ0 : 0 ≤ Λ := by
      rw [hΛ]
      linarith only [hL0, hDa0, hlK0, hC₅]
    rw [hRb]; linarith only [htlin, hΛ0]
  have hbE : (b : ℝ) ≤ kE := by
    rw [hb]
    rcases le_or_gt 0 Rb with h | h
    · exact (Nat.floor_le h).trans hRble
    · rw [Nat.floor_eq_zero.mpr (h.trans zero_lt_one)]; simp
  have htlin : (t : ℝ) ≤ kX := by exact_mod_cast htX
  have hr2 : (0 : ℝ) ≤ (r : ℝ) + 2 := by linarith only [hr0]
  have hc1 : (r : ℝ) ≤ Cp * ((r : ℝ) + 2) := by
    have : (r : ℝ) ≤ 1 * ((r : ℝ) + 2) := by linarith only
    exact this.trans (mul_le_mul_of_nonneg_right hCp1 hr2)
  have hc2 : Mx * ((r : ℝ) + 2) ≤ Cp * ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by rw [hCp]; linarith only [hC₁, hMe, abs_nonneg c₀]) hr2
  have hc3 : (Mx + 3 * C₁) * ((r : ℝ) + 2) ≤ Cp * ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by rw [hCp]; linarith only [hMe, abs_nonneg c₀]) hr2
  have hc4 : (Me + 4 + |c₀|) * ((r : ℝ) + 2) ≤ Cp * ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by rw [hCp]; linarith only [hMx, hC₁]) hr2
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq' : (q : ℝ) ≤ r := by linarith only [hqr']
  have halen : (a.length : ℝ) ≤ 18 * L + Da := by
    rw [ha, hL, hDa]
    refine paramCode_length_log hCp1 r _ (by rfl) ?_
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      linarith only [hc1, hc2, hc3, hc4, hq', hsr, hXlin, hSlin, hmlin, htlin, hElin, hbE, hq0]
  have ha0 : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  -- the lower bound for t
  have htlow : (kX : ℝ) - t ≤ (δ : ℝ) * r + 46 * L + (C₃ + 2 + 2 * Da + 2 * lK + C₄) := by
    have h1 := hret r hretain
    rw [← hkX, ← hO, ← hL] at h1
    have h2 := hrankO a (xCode x r) hxrow (t + 1) S (fun a' z hz => (hSmem a' z).mpr hz)
      (by rw [hSa, ht]; exact Nat.lt_pow_succ_log_self (by norm_num) _)
    push_cast at h2
    have h3 : Real.logb 2 ((t : ℝ) + 1 + 2 * a.length + 2) ≤ lK + L := by
      apply hlog' _ (by positivity)
      linarith only [htlin, hXlin, hc2, halen]
    linarith only [h1, h2, h3, halen]
  have hCfL : (200 + 2 * C₁ + C₂) * L ≤ Cf * L :=
    mul_le_mul_of_nonneg_right
      (by rw [hCf]; linarith only [hC₃, hC₄, hC₅, hC₆, hC₇, abs_nonneg c₈, hDa0, hlK0]) hL0
  have hC₁L := mul_nonneg hC₁ hL0
  have hC₂L := mul_nonneg hC₂ hL0
  have hlogq : Real.logb 2 ((q : ℝ) + 1) ≤ lK + L :=
    hlog' _ (by positivity) (by linarith only [hq', hc1, hL0, hDa0])
  -- the true centre is nominated
  obtain ⟨u, hcent, hrow⟩ := exists_prefix_trueRow_subset A e Φ hmono (hO ▸ huse) K₀ K₀ a (S a)
    (fun z hz => by rw [← hO]; exact (hSmem a z).mp hz)
  generalize hw₀ : oraclePrefix (oracleIndicator (oracleJoin A (pointOracle e))) u = w₀
    at hcent hrow
  rw [hp0] at hcent
  obtain ⟨n, hn⟩ := exists_enumerationPrefix_card_le A (RowRel A Φ K₀ K₀)
    (uniformlyREIn_RowRel A Φ hΦ K₀ K₀) (rowKey a w₀) (S a) hrow
  have hlarge : LargeRow A Φ hΦ K₀ K₀ (param a 6) (rowKey a w₀) :=
    ⟨n, by rw [hp6]; exact htcard.trans hn⟩
  have hgrid0 : gridCode z₀ (param a 0) = z₀ := by
    rw [hp0, hz₀, gridCode_vcode]
    unfold trueCentre
    rw [grid_grid _ le_rfl]
  have hnom : NomRel A Φ hΦ K₀ K₀ (chartPoint e) a z₀ :=
    ⟨hgrid0, by rw [hp0, hz₀, vdec_vcode]; exact trueCentre_chartOK he hr5,
      by rw [hp7, hkE], w₀, by rw [hp0, hcent, hz₀], hlarge⟩
  -- the parent of the true centre
  have hparent : (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius (q - 2)) : ℝ)
      ≤ oracleComplexity A (gridCode z₀ q) := by
    have h := trueCentre_parent_precision A e hq2 (show q < r by omega)
    rw [hz₀, gridCode_vcode]
    exact_mod_cast h
  have hpc : (oracleComplexity A (gridCode z₀ q) : ℝ) ≤
      kE + 2 * Real.logb 2 ((q : ℝ) + 1) + c₈ := by
    have := hc₈ () z₀ q
    rw [hkE]
    exact this
  have hc8 := le_abs_self c₈
  have hc8' := abs_nonneg c₈
  rcases le_or_gt 0 Rb with hRb0 | hRb0
  swap
  · -- the centre itself is cheap
    right
    have h1 : (kE : ℝ) < 2 * kX - 2 * t + Λ := by rw [hRb] at hRb0; linarith only [hRb0]
    rw [hΛ] at h1
    linarith only [hparent, hpc, hlogq, h1, htlow, hL0, hlK0, hDa0, hC₃, hC₄, hC₅, hC₇, hc8,
      hCfL, hCfc, hC₁, hC₂, hC₆, hC₁L, hC₂L, hc8']
  have hbfl : (b : ℝ) ≤ Rb := hb ▸ Nat.floor_le hRb0
  have hbgt : Rb - 1 < b := hb ▸ Nat.sub_one_lt_floor Rb
  have hbEn : b ≤ kE := by exact_mod_cast hbE
  by_cases hkept : KeptRel A Φ hΦ K₀ K₀ (chartPoint e) a z₀
  · -- kept: count the common targets of a separated pair
    left
    obtain ⟨V, hVdef⟩ : ∃ V : Finset BitString,
        V = (KeptRel_finite A Φ hΦ K₀ K₀ (chartPoint e) a).toFinset := ⟨_, rfl⟩
    have hVmem : ∀ z, z ∈ V ↔ KeptRel A Φ hΦ K₀ K₀ (chartPoint e) a z :=
      fun z => by rw [hVdef]; exact Set.Finite.mem_toFinset _
    have hVne : V.Nonempty := ⟨z₀, (hVmem z₀).mpr hkept⟩
    have hVcard : V.card ≤ 2 ^ kE := by
      refine oracleConditionalSublevel_card_le A [] V kE (fun z hz => ?_)
      have h := (KeptRel.nom A Φ hΦ K₀ K₀ (chartPoint e) ((hVmem z).mp hz)).2.2.1
      rw [hp7] at h
      exact h
    have hlogV : Nat.log 2 V.card ≤ kE := log_le_of_card_le hVcard
    have hlogV' : (Nat.log 2 V.card : ℝ) ≤ kE := by exact_mod_cast hlogV
    have hrk := hrankV a z₀ hkept (Nat.log 2 V.card + 1)
      (fun a' => (KeptRel_finite A Φ hΦ K₀ K₀ (chartPoint e) a').toFinset)
      (fun a' z hz => (Set.Finite.mem_toFinset _).mpr hz)
      (by rw [← hVdef]; exact Nat.lt_pow_succ_log_self (by norm_num) _)
    rw [← hkE] at hrk
    push_cast at hrk
    have hl : Real.logb 2 ((Nat.log 2 V.card : ℝ) + 1 + 2 * a.length + 2) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [hlogV', hElin, hc4, halen])
    have hexpR : (b : ℝ) + 2 * kX + 6 ≤ 2 * t + Nat.log 2 V.card := by
      rw [hRb, hΛ] at hbfl
      linarith only [hbfl, hrk, hl, halen]
    have hexp : b + 2 * kX + 6 ≤ 2 * t + Nat.log 2 V.card := by exact_mod_cast hexpR
    have hnat : 9 * 2 ^ b * 4 * (2 ^ kX) ^ 2 ≤ (2 ^ t) ^ 2 * V.card := by
      have e1 : (2 ^ kX) ^ 2 = 2 ^ (2 * kX) := by rw [← pow_mul, mul_comm]
      have e2 : 2 ^ (b + 2 * kX + 6) = 2 ^ b * 2 ^ (2 * kX) * 64 := by
        rw [pow_add, pow_add]; norm_num
      have e3 : 2 ^ (2 * t + Nat.log 2 V.card) = (2 ^ t) ^ 2 * 2 ^ Nat.log 2 V.card := by
        rw [pow_add, ← pow_mul, mul_comm t 2]
      calc 9 * 2 ^ b * 4 * (2 ^ kX) ^ 2 = 36 * (2 ^ b * 2 ^ (2 * kX)) := by rw [e1]; ring
        _ ≤ 2 ^ b * 2 ^ (2 * kX) * 64 := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by norm_num)
        _ = 2 ^ (b + 2 * kX + 6) := e2.symm
        _ ≤ 2 ^ (2 * t + Nat.log 2 V.card) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = (2 ^ t) ^ 2 * 2 ^ Nat.log 2 V.card := e3
        _ ≤ (2 ^ t) ^ 2 * V.card :=
          Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Finset.card_pos.mpr hVne).ne')
    have hdc := hcount a V (fun z hz => (hVmem z).mp hz) hVne
      (by rw [hp0, hp2]; exact two_pow_parent_le hqr)
      (by rw [hp8, hp3, hp6]; exact_mod_cast hnat)
    rw [hp6, hp3, hp4, hp5, hp2] at hdc
    have hla : Real.logb 2 ((a.length : ℝ) + 1) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [halen, hc1, hr0, hL0, hDa0])
    have hlm : Real.logb 2 ((m : ℝ) + 1) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [hmlin, hc3, hL0, hDa0])
    have hεr : (0 : ℝ) ≤ ε := by exact_mod_cast hε
    linarith only [hdc, hm, hch, htlow, hla, hlm, hlogq, halen, hCfL, hCfc, hL0, hlK0, hDa0,
      hC₃, hC₄, hC₅, hC₇, hc8, hC₁, hC₂, hC₆, hC₁L, hC₂L, hc8', hεr, hr0]
  · -- dropped: the parent is overloaded
    right
    have hov := overloaded_of_not_kept A Φ hΦ K₀ K₀ (chartPoint e) hnom hkept
    have hS'card : ((oracleSublevel_finite A [] (param a 7)).toFinset).card ≤ 2 ^ kE := by
      refine oracleConditionalSublevel_card_le A [] _ kE (fun z hz => ?_)
      have h := (Set.Finite.mem_toFinset _).mp hz
      rw [hp7] at h
      exact h
    have hh := hover (fun a' => (oracleSublevel_finite A [] (param a' 7)).toFinset)
      (fun a' w hw => (Set.Finite.mem_toFinset _).mpr hw.2.2.1) a (parentOf a z₀) (kE - b + 1)
      hov (by
        show _ < 2 ^ param a 8 * 2 ^ (kE - b + 1)
        rw [hp8, ← pow_add, show b + (kE - b + 1) = kE + 1 by omega]
        exact lt_of_le_of_lt hS'card (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    have hpar : parentOf a z₀ = gridCode z₀ q := by unfold parentOf; rw [hp2]
    rw [hpar] at hh
    have hcast : ((kE - b + 1 : ℕ) : ℝ) = kE - b + 1 := by
      push_cast [Nat.cast_sub hbEn]; ring
    rw [hcast] at hh
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hl : Real.logb 2 ((kE : ℝ) - b + 1 + 2 * a.length + 2) ≤ lK + L :=
      hlog' _ (by linarith only [hbE, ha0]) (by linarith only [hElin, hc4, halen, hb0])
    rw [hRb, hΛ] at hbgt
    linarith only [hparent, hh, hl, hbgt, htlow, halen, hL0, hlK0, hDa0, hC₃, hC₄, hC₅, hC₇,
      hc8, hCfL, hCfc, hC₁, hC₂, hC₆, hC₁L, hC₂L, hc8']

end

end Kolmogorov.PointToSet.Cholak
