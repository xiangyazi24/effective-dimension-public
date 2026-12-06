/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW51HighLow
import EffectiveDimension.Distance.RW51Scale

/-!
# Ren–Wang, Lemma 5.1, Step 5: the high-frequency case

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Lemma 5.1, Step 5 (text l. 962–990).

The high-frequency alternative of `rw51_dichotomy` is bounded by Lemma 5.2 inside every cell `Q ∈ D_w(P)`:

* `rw_rows_close`: two level-`j` cells of one column met by the same `8`-thickened tubelet are at most `2` rows
  apart, so the weight `w_𝐓(u) = Σ_Q g_Q(𝐓, u)` has at most `5` nonzero terms and `w² ≤ 5 Σ_Q g_Q²`
  (`rwW_sq_le`);
* `rw51_high_energy`: Lemma 5.2 (`rw_energy`) inside every `Q`, with the spacing (C2) and the pair bound
  `card_tubelets_two_le` (`c = 8`, constant `86·21·17 = 30702`), summed with `|P ∩ Q| ≤ 2|P|/|D_w(P)|`:
  `b² Σ w² · |D_w(P)| ≤ 5·36·30702·K·(m − j)·2|P|²`;
* `rw51_high`: with (24), `a w^{-1} ≤ C_* 4^μ |D_w(P)|`, the high-frequency alternative gives
  `|T| a³ b² ≤ 64 B₀² S C_* 4^μ · 5·36·30702·K·(m − j)·2|P|²`.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

variable {ι : Type*}

/-- Two numbers less than `2M` apart have floor quotients at most `2` apart. -/
theorem abs_ediv_sub_le_two {x y M : ℤ} (hM : 0 < M) (h : |x - y| < 2 * M) : |x / M - y / M| ≤ 2 := by
  have h1 := Int.ediv_mul_le x hM.ne'
  have h2 := Int.lt_ediv_add_one_mul_self x hM
  have h3 := Int.ediv_mul_le y hM.ne'
  have h4 := Int.lt_ediv_add_one_mul_self y hM
  rw [abs_lt] at h
  have e1 : (x / M - y / M) * M < 3 * M := by nlinarith
  have e2 : (y / M - x / M) * M < 3 * M := by nlinarith
  have f1 := lt_of_mul_lt_mul_right e1 hM.le
  have f2 := lt_of_mul_lt_mul_right e2 hM.le
  rw [abs_le]; constructor <;> omega

/-- Squares with the same level-`j` ancestor are `< 2^{n-j}` apart. -/
theorem osDist_lt_of_osAnc_eq {j n : ℕ} {p q : ℤ × ℤ} (h : osAnc j n p = osAnc j n q) :
    osDist p q < 2 ^ (n - j) := by
  rw [osAnc_eq, osAnc_eq] at h
  have hM : (0 : ℤ) < 2 ^ (n - j) := by positivity
  unfold osDist
  exact max_lt (abs_sub_lt_of_ediv_eq hM (Prod.mk.inj h).1.symm)
    (abs_sub_lt_of_ediv_eq hM (Prod.mk.inj h).2.symm)

/-- **Two cells of one column met by one tubelet** are at most `2` rows apart. -/
theorem rw_rows_close {n j : ℕ} (hjn : j + 5 ≤ n) {B u p q : ℤ × ℤ} (hB : OSSlopeOK (n - j) B)
    (hp : rwInTubelet n j 8 (B, u) p) (hq : rwInTubelet n j 8 (B, u) q) :
    |(osAnc j n p).2 - (osAnc j n q).2| ≤ 2 := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  set M : ℤ := 2 ^ (n - j) with hMdef
  have hM : 0 < M := by positivity
  have hM32 : (32 : ℤ) ≤ M := by
    calc (32 : ℤ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (n - j) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hrow : |rwRow n j B p - rwRow n j B q| ≤ 2 * ((8 : ℕ) : ℤ) := by
    have e : rwRow n j B p - rwRow n j B q = (rwRow n j (B, u).1 p - (B, u).2.2) -
        (rwRow n j (B, u).1 q - (B, u).2.2) := by ring
    rw [e]
    calc _ ≤ |rwRow n j (B, u).1 p - (B, u).2.2| + |rwRow n j (B, u).1 q - (B, u).2.2| := abs_sub _ _
      _ ≤ 8 + 8 := add_le_add hp2 hq2
      _ = _ := by norm_num
  have hc := rwRow_close B p q hrow
  have hd : |p.1 - q.1| < M := by
    exact abs_sub_lt_of_ediv_eq hM (hp1.trans hq1.symm)
  obtain ⟨hB1, hB2⟩ := hB
  have hBabs : |B.1| ≤ M := abs_le.mpr ⟨hB1, hB2.le⟩
  have hprod : |B.1 * (p.1 - q.1)| ≤ M * (M - 1) := by
    rw [abs_mul]
    exact mul_le_mul hBabs (by omega) (abs_nonneg _) hM.le
  have hy : |(p.2 - q.2) * M| < (17 + M) * M := by
    have e : (p.2 - q.2) * M = ((p.2 - q.2) * M - B.1 * (p.1 - q.1)) + B.1 * (p.1 - q.1) := by ring
    rw [e]
    calc _ ≤ |(p.2 - q.2) * M - B.1 * (p.1 - q.1)| + |B.1 * (p.1 - q.1)| := abs_add_le _ _
      _ < (2 * ((8 : ℕ) : ℤ) + 1) * M + M * (M - 1) := add_lt_add_of_lt_of_le hc hprod
      _ ≤ (17 + M) * M := by push_cast; nlinarith
  rw [abs_mul, abs_of_pos hM] at hy
  have hy' : |p.2 - q.2| < 2 * M := by
    have := lt_of_mul_lt_mul_right hy hM.le; omega
  rw [osAnc_eq, osAnc_eq]
  exact abs_ediv_sub_le_two hM hy'

/-- **The multiplicity of the column cover**: `w_𝐓(u)² ≤ 5 Σ_Q g_Q(𝐓, u)²`. -/
theorem rwW_sq_le [DecidableEq ι] {m n j : ℕ} (hjn : j + 5 ≤ n) {b : ℝ} (hb : 0 < b) (P : Finset ι)
    (pos : ι → ℤ × ℤ) {B : ℤ × ℤ} (hB : OSSlopeOK (n - j) B) (u : ℤ × ℤ) :
    rwW m n j b P pos B u ^ 2 ≤ 5 * ∑ Q ∈ rwD j n P pos, rwG m n j b P pos Q (B, u) ^ 2 := by
  classical
  set col := (rwD j n P pos).filter fun Q => Q.1 = u.1 with hcol
  set S := col.filter fun Q => rwG m n j b P pos Q (B, u) ≠ 0 with hS
  have hW : rwW m n j b P pos B u = ∑ Q ∈ S, rwG m n j b P pos Q (B, u) := by
    rw [hS, sum_filter_ne_zero]; rfl
  -- every cell of `S` holds a point of the tubelet
  have hpt : ∀ Q ∈ S, Q.1 = u.1 ∧ ∃ i ∈ P, osAnc j n (pos i) = Q ∧ rwInTubelet n j 8 (B, u) (pos i) := by
    intro Q hQ
    obtain ⟨hQc, hg⟩ := mem_filter.mp hQ
    refine ⟨(mem_filter.mp hQc).2, ?_⟩
    have h2 : 2 ≤ rwNQ m n j b P pos Q (B, u) := by
      by_contra h; exact hg (by unfold rwG; simp [h])
    obtain ⟨i, hi, hmem⟩ := exists_mem_of_rwNcount_pos hb (show 0 < rwNQ m n j b P pos Q (B, u) by omega)
    obtain ⟨hiP, hiQ⟩ := mem_filter.mp hi
    exact ⟨i, hiP, hiQ, hmem⟩
  have hS5 : (S.card : ℝ) ≤ 5 := by
    rcases S.eq_empty_or_nonempty with he | ⟨Q0, hQ0⟩
    · rw [he, card_empty]; norm_num
    obtain ⟨-, i0, -, hi0Q, hi0m⟩ := hpt Q0 hQ0
    have hle : S.card ≤ (Icc (Q0.2 - 2) (Q0.2 + 2)).card := by
      refine card_le_card_of_injOn (fun Q => Q.2) (fun Q hQ => ?_) (fun Q hQ Q' hQ' h => ?_)
      · obtain ⟨-, i, -, hiQ, him⟩ := hpt Q (mem_coe.mp hQ)
        have := rw_rows_close hjn hB him hi0m
        rw [hiQ, hi0Q, abs_le] at this
        rw [coe_Icc, Set.mem_Icc]; constructor <;> linarith
      · exact Prod.ext ((hpt Q (mem_coe.mp hQ)).1.trans (hpt Q' (mem_coe.mp hQ')).1.symm) h
    rw [Int.card_Icc] at hle
    have : S.card ≤ 5 := by omega
    exact_mod_cast this
  have hsub : S ⊆ rwD j n P pos := (filter_subset _ _).trans (filter_subset _ _)
  calc rwW m n j b P pos B u ^ 2 = (∑ Q ∈ S, rwG m n j b P pos Q (B, u)) ^ 2 := by rw [hW]
    _ ≤ S.card * ∑ Q ∈ S, rwG m n j b P pos Q (B, u) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 5 * ∑ Q ∈ S, rwG m n j b P pos Q (B, u) ^ 2 :=
        mul_le_mul_of_nonneg_right hS5 (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ 5 * ∑ Q ∈ rwD j n P pos, rwG m n j b P pos Q (B, u) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
          (by norm_num)

/-- **Lemma 5.2 inside one cell `Q`** for the cut tubelets. -/
theorem rw51_cell_energy [DecidableEq ι] {m n j : ℕ} (hjm : j ≤ m) (hmn : m + 6 ≤ n) {P : Finset ι}
    {pos : ι → ℤ × ℤ}
    (hsep : ∀ i ∈ P, ∀ i' ∈ P, osAnc m n (pos i) ≠ osAnc m n (pos i') →
      2 ≤ osDist (osAnc m n (pos i)) (osAnc m n (pos i')))
    {K : ℝ} {Q : ℤ × ℤ}
    (hK : ∀ r, j ≤ r → r < m → ∀ R : ℤ × ℤ,
      ((P.filter fun i => osAnc j n (pos i) = Q ∧ osAnc r n (pos i) = R).card : ℝ) ≤
        K * rwCnt j n P pos Q / 2 ^ (r - j))
    {U : Finset ((ℤ × ℤ) × (ℤ × ℤ))} (hU : ∀ τ ∈ U, RWTubeletOK n j 0 τ) {b : ℝ} (hb : 0 < b) :
    b ^ 2 * ∑ τ ∈ U, rwG m n j b P pos Q τ ^ 2 ≤
      36 * 30702 * K * (m - j : ℕ) * (rwCnt j n P pos Q : ℝ) ^ 2 := by
  classical
  set PQ := P.filter fun i => osAnc j n (pos i) = Q with hPQ
  have hcnt : rwCnt j n P pos Q = PQ.card := rfl
  have hE := rw_energy hjm (by omega) (P := PQ) (pos := pos) (K := K)
    (fun r hr hr' R => by
      rw [filter_filter, ← hcnt]; exact hK r hr hr' R)
    (fun i hi i' hi' h => osDist_ge_of_osAnc_far (hsep i (mem_filter.mp hi).1 i' (mem_filter.mp hi').1 h))
    (fun i hi i' hi' => osDist_lt_of_osAnc_eq ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm))
    (U := U) (mem := fun τ i => rwInTubelet n j 8 τ (pos i)) (C0 := 30702) (by norm_num)
    (fun i hi i' hi' h => by
      have hfar := osDist_ge_of_osAnc_far (hsep i (mem_filter.mp hi).1 i' (mem_filter.mp hi').1 h)
      have hd : 2 * (2 * ((8 : ℕ) : ℤ) + 1) ≤ osDist (pos i) (pos i') := by
        have h2 : (64 : ℤ) ≤ 2 ^ (n - m) := by
          calc (64 : ℤ) = 2 ^ 6 := by norm_num
            _ ≤ 2 ^ (n - m) := pow_le_pow_right₀ (by norm_num) (by omega)
        push_cast; linarith
      have := card_tubelets_two_le (by omega : j ≤ n) hd U hU
      refine this.trans (le_of_eq ?_)
      push_cast; ring)
    hb.le
  have hg : ∑ τ ∈ U, rwG m n j b P pos Q τ ^ 2 = ∑ τ ∈ U.filter (fun τ =>
      2 ≤ rwNcount m n b PQ pos (fun i => rwInTubelet n j 8 τ (pos i))),
      (rwNcount m n b PQ pos (fun i => rwInTubelet n j 8 τ (pos i)) : ℝ) ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun τ _ => ?_
    unfold rwG rwNQ
    split_ifs <;> simp [hPQ]
  rw [hg, hcnt]
  exact hE

/-- **The high-frequency energy**: `b² Σ_𝐓 Σ_u w_𝐓(u)² · |D_w(P)| ≤ 5·36·30702·K·(m − j)·2|P|²`. -/
theorem rw51_high_energy [DecidableEq ι] {m n j : ℕ} (hjm : j ≤ m) (hmn : m + 6 ≤ n) {P : Finset ι}
    {pos : ι → ℤ × ℤ} (hunif : RWUniform j n P pos)
    (hsep : ∀ i ∈ P, ∀ i' ∈ P, osAnc m n (pos i) ≠ osAnc m n (pos i') →
      2 ≤ osDist (osAnc m n (pos i)) (osAnc m n (pos i')))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i0 ∈ P, ∀ r, j ≤ r → r < m → ∀ R : ℤ × ℤ,
      ((P.filter fun i => osAnc j n (pos i) = osAnc j n (pos i0) ∧ osAnc r n (pos i) = R).card : ℝ) ≤
        K * rwCnt j n P pos (osAnc j n (pos i0)) / 2 ^ (r - j))
    {Fat : Finset (ℤ × ℤ)} (hFat : ∀ B ∈ Fat, OSSlopeOK (n - j) B) {b : ℝ} (hb : 0 < b) :
    b ^ 2 * (∑ B ∈ Fat, ∑ u ∈ rwU j, rwW m n j b P pos B u ^ 2) * (rwD j n P pos).card ≤
      5 * (36 * 30702 * K * (m - j : ℕ)) * (2 * (P.card : ℝ) ^ 2) := by
  classical
  set D := rwD j n P pos with hD
  set C := 36 * 30702 * K * (m - j : ℕ) with hC
  have hC0 : 0 ≤ C := by positivity
  set U := Fat ×ˢ rwU j with hUdef
  have hU : ∀ τ ∈ U, RWTubeletOK n j 0 τ := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := mem_product.mp hτ
    obtain ⟨-, h3⟩ := mem_product.mp h2
    obtain ⟨h4, h5⟩ := mem_Icc.mp h3
    exact ⟨hFat _ h1, by simpa using h4, by simpa using h5⟩
  have h1 : b ^ 2 * (∑ B ∈ Fat, ∑ u ∈ rwU j, rwW m n j b P pos B u ^ 2) ≤
      5 * ∑ Q ∈ D, b ^ 2 * ∑ τ ∈ U, rwG m n j b P pos Q τ ^ 2 := by
    calc b ^ 2 * (∑ B ∈ Fat, ∑ u ∈ rwU j, rwW m n j b P pos B u ^ 2)
        ≤ b ^ 2 * (∑ B ∈ Fat, ∑ u ∈ rwU j, 5 * ∑ Q ∈ D, rwG m n j b P pos Q (B, u) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun B hB => sum_le_sum fun u _ =>
            rwW_sq_le (by omega) hb P pos (hFat B hB) u) (sq_nonneg b)
      _ = 5 * (b ^ 2 * ∑ B ∈ Fat, ∑ u ∈ rwU j, ∑ Q ∈ D, rwG m n j b P pos Q (B, u) ^ 2) := by
          simp_rw [← mul_sum]; ring
      _ = 5 * ∑ Q ∈ D, b ^ 2 * ∑ τ ∈ U, rwG m n j b P pos Q τ ^ 2 := by
          rw [← mul_sum]
          congr 2
          calc ∑ B ∈ Fat, ∑ u ∈ rwU j, ∑ Q ∈ D, rwG m n j b P pos Q (B, u) ^ 2
              = ∑ B ∈ Fat, ∑ Q ∈ D, ∑ u ∈ rwU j, rwG m n j b P pos Q (B, u) ^ 2 :=
                sum_congr rfl fun B _ => sum_comm
            _ = ∑ Q ∈ D, ∑ B ∈ Fat, ∑ u ∈ rwU j, rwG m n j b P pos Q (B, u) ^ 2 := sum_comm
            _ = ∑ Q ∈ D, ∑ τ ∈ Fat ×ˢ rwU j, rwG m n j b P pos Q τ ^ 2 :=
                sum_congr rfl fun Q _ =>
                  (sum_product Fat (rwU j) (fun τ => rwG m n j b P pos Q τ ^ 2)).symm
  have h2 : ∀ Q ∈ D, b ^ 2 * ∑ τ ∈ U, rwG m n j b P pos Q τ ^ 2 ≤ C * (rwCnt j n P pos Q : ℝ) ^ 2 := by
    intro Q hQ
    obtain ⟨i0, hi0, hQi⟩ := mem_image.mp hQ
    have hQi' : osAnc j n (pos i0) = Q := hQi
    refine rw51_cell_energy (Q := Q) (U := U) hjm hmn hsep (fun r hr hr' R => ?_) hU hb
    have := hK i0 hi0 r hr hr' R
    rwa [hQi'] at this
  have h3 : (∑ Q ∈ D, (rwCnt j n P pos Q : ℝ) ^ 2) * D.card ≤ 2 * (P.card : ℝ) ^ 2 := by
    have hsumP : (P.card : ℝ) = ∑ Q ∈ D, (rwCnt j n P pos Q : ℝ) := by
      exact_mod_cast rw_card_eq_sum_cnt j n P pos
    calc (∑ Q ∈ D, (rwCnt j n P pos Q : ℝ) ^ 2) * D.card
        = ∑ Q ∈ D, (rwCnt j n P pos Q : ℝ) * (D.card * rwCnt j n P pos Q) := by
          rw [sum_mul]; refine sum_congr rfl fun Q _ => by ring
      _ ≤ ∑ Q ∈ D, (rwCnt j n P pos Q : ℝ) * (2 * P.card) := by
          refine sum_le_sum fun Q hQ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          obtain ⟨i0, hi0, rfl⟩ := mem_image.mp hQ
          exact_mod_cast rwD_card_mul_cnt_le hunif hi0
      _ = 2 * (P.card : ℝ) ^ 2 := by rw [← sum_mul, ← hsumP]; ring
  calc b ^ 2 * (∑ B ∈ Fat, ∑ u ∈ rwU j, rwW m n j b P pos B u ^ 2) * D.card
      ≤ (5 * ∑ Q ∈ D, C * (rwCnt j n P pos Q : ℝ) ^ 2) * D.card :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum h2) (by norm_num)))
          (Nat.cast_nonneg _)
    _ = 5 * C * ((∑ Q ∈ D, (rwCnt j n P pos Q : ℝ) ^ 2) * D.card) := by rw [← mul_sum]; ring
    _ ≤ 5 * C * (2 * (P.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- From the high-frequency alternative to a bound on `|T|`. -/
theorem rw51_high_of_alt {a b S X Dc E0 Tc A : ℝ} (ha : 0 < a) (hb : 0 < b) (hS : 0 ≤ S) (hX : 0 ≤ X)
    (hT : 0 ≤ Tc) {w : ℝ} (hw : 0 < w)
    (halt : a * Tc / 8 ≤ rwB0 * Real.sqrt (S * w * X * Tc)) (hE : b ^ 2 * X * Dc ≤ E0)
    (hscale : a * w ≤ A * Dc) (hA : 0 ≤ A) :
    Tc * a ^ 3 * b ^ 2 ≤ 64 * rwB0 ^ 2 * S * A * E0 := by
  have hB0 := rwB0_pos
  have hsq : (a * Tc / 8) ^ 2 ≤ rwB0 ^ 2 * (S * w * X * Tc) := by
    have h0 : 0 ≤ a * Tc / 8 := by positivity
    calc (a * Tc / 8) ^ 2 ≤ (rwB0 * Real.sqrt (S * w * X * Tc)) ^ 2 := pow_le_pow_left₀ h0 halt 2
      _ = rwB0 ^ 2 * (S * w * X * Tc) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hDc : 0 ≤ Dc := by
    by_contra h; push Not at h
    have : A * Dc ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA h.le
    nlinarith [mul_pos ha hw]
  rcases hT.eq_or_lt with h0 | hTpos
  · rw [← h0]; simp only [zero_mul]
    have : 0 ≤ E0 := le_trans (by positivity) hE
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hS) hA) this
  have h1 : a ^ 2 * Tc ≤ 64 * rwB0 ^ 2 * (S * w * X) := by
    have : (a ^ 2 * Tc) * Tc ≤ (64 * rwB0 ^ 2 * (S * w * X)) * Tc := by nlinarith
    exact le_of_mul_le_mul_right this hTpos
  calc Tc * a ^ 3 * b ^ 2 = (a ^ 2 * Tc) * (a * b ^ 2) := by ring
    _ ≤ (64 * rwB0 ^ 2 * (S * w * X)) * (a * b ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 64 * rwB0 ^ 2 * S * (b ^ 2 * X) * (a * w) := by ring
    _ ≤ 64 * rwB0 ^ 2 * S * (b ^ 2 * X) * (A * Dc) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = 64 * rwB0 ^ 2 * S * A * (b ^ 2 * X * Dc) := by ring
    _ ≤ 64 * rwB0 ^ 2 * S * A * E0 := mul_le_mul_of_nonneg_left hE (by positivity)

/-- **Step 5, the high-frequency case.** -/
theorem rw51_high [DecidableEq ι] {m n j : ℕ} (hjm : j ≤ m) (hmn : m + 6 ≤ n) {P : Finset ι}
    {pos : ι → ℤ × ℤ} (hunif : RWUniform j n P pos)
    (hsep : ∀ i ∈ P, ∀ i' ∈ P, osAnc m n (pos i) ≠ osAnc m n (pos i') →
      2 ≤ osDist (osAnc m n (pos i)) (osAnc m n (pos i')))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i0 ∈ P, ∀ r, j ≤ r → r < m → ∀ R : ℤ × ℤ,
      ((P.filter fun i => osAnc j n (pos i) = osAnc j n (pos i0) ∧ osAnc r n (pos i) = R).card : ℝ) ≤
        K * rwCnt j n P pos (osAnc j n (pos i0)) / 2 ^ (r - j))
    {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, OSSlopeOK n T) {a b S A : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hS : 0 ≤ S) (hA : 0 ≤ A) (hscale : a * 2 ^ j ≤ A * (rwD j n P pos).card)
    (halt : a * Tset.card / 8 ≤ rwB0 * Real.sqrt (S * 2 ^ j *
        (∑ B ∈ Tset.image (rwFat n j), ∑ u ∈ rwU j, rwW m n j b P pos B u ^ 2) * Tset.card)) :
    (Tset.card : ℝ) * a ^ 3 * b ^ 2 ≤
      64 * rwB0 ^ 2 * S * A * (5 * (36 * 30702 * K * (m - j : ℕ)) * (2 * (P.card : ℝ) ^ 2)) := by
  have hFat : ∀ B ∈ Tset.image (rwFat n j), OSSlopeOK (n - j) B := by
    intro B hB
    obtain ⟨T, hTm, rfl⟩ := mem_image.mp hB
    exact OSSlopeOK_ancestor (by omega) (hT T hTm)
  have hE := rw51_high_energy hjm hmn hunif hsep hK0 hK hFat hb
  exact rw51_high_of_alt ha hb hS (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _) (by positivity) halt hE hscale hA

end

end Kolmogorov.PointToSet
