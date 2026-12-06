/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Block schedule and digit-window corrections for Davies-type sets

The block endpoints satisfy `a 0 = 4`, `a (n+1) = (b n)^2`, `b n = (n+2) * a n`.
For a point `x` and a family of directions, each block adds the digits of `-(t*x)`
between positions `a n` and `b n` to the second coordinate. Then `t*x + z` is
within `2^(-b n)` of a short dyadic rational at every block assigned to `t`.

Reference: R. O. Davies, "Two counterexamples concerning Hausdorff
dimensions of projections" (1979); D. M. Stull, *Optimal Oracles for
Point-to-Set Principles*, Theorem 29.
-/

open Filter
open scoped BigOperators Topology

namespace Kolmogorov.PointToSet

/-- Left block endpoints: a 0 = 4, a (n+1) = ((n+2) * a n)^2. -/
def daviesA : ℕ → ℕ
  | 0 => 4
  | n+1 => ((n+2) * daviesA n)^2

/-- Right block endpoints b n = (n+2) * a n. -/
def daviesB (n : ℕ) : ℕ := (n+2) * daviesA n

/-- Dyadic floor: the lower endpoint of the dyadic cell containing u. -/
noncomputable def daviesFloor (u : ℝ) (k : ℕ) : ℝ := (⌊u * 2^k⌋ : ℝ) / 2^k

/-- The correction in one block, or zero if no direction is assigned. -/
noncomputable def daviesDelta (x : ℝ) (o : Option ℝ) (n : ℕ) : ℝ :=
  match o with
  | none => 0
  | some t => daviesFloor (-(t*x)) (daviesB n) - daviesFloor (-(t*x)) (daviesA n)

/-- The second coordinate obtained by summing the block corrections. -/
noncomputable def daviesZ (x : ℝ) (τ : ℕ → Option ℝ) : ℝ := ∑' n, daviesDelta x (τ n) n

/-- Every left endpoint is at least four. -/
theorem daviesA_ge_four (n : ℕ) : 4 ≤ daviesA n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 4 ≤ ((n + 2) * daviesA n)^2
    have h : 4 ≤ (n + 2) * daviesA n := by
      calc
        4 ≤ 1 * daviesA n := by simpa only [one_mul] using ih
        _ ≤ (n + 2) * daviesA n := Nat.mul_le_mul_right _ (by omega)
    calc
      4 ≤ 4 * 4 := by decide
      _ ≤ ((n + 2) * daviesA n) * ((n + 2) * daviesA n) :=
        Nat.mul_le_mul h h
      _ = ((n + 2) * daviesA n)^2 := by rw [pow_two]

/-- Every block has positive length. -/
theorem daviesA_lt_daviesB (n : ℕ) : daviesA n < daviesB n := by
  have ha := daviesA_ge_four n
  unfold daviesB
  calc
    daviesA n < 2 * daviesA n := by omega
    _ ≤ (n + 2) * daviesA n := Nat.mul_le_mul_right _ (by omega)

/-- The next left endpoint is the square of the current right endpoint. -/
private theorem daviesA_succ_eq (n : ℕ) : daviesA (n+1) = daviesB n ^ 2 := rfl

/-- The next left endpoint is at least twice the current right endpoint. -/
theorem two_mul_daviesB_le_daviesA_succ (n : ℕ) : 2 * daviesB n ≤ daviesA (n+1) := by
  have ha := daviesA_ge_four n
  have hab := daviesA_lt_daviesB n
  have hb : 2 ≤ daviesB n := by omega
  rw [daviesA_succ_eq, pow_two]
  exact Nat.mul_le_mul_right (daviesB n) hb

/-- There are at least two unused digits after each block. -/
theorem daviesB_add_two_le_daviesA_succ (n : ℕ) : daviesB n + 2 ≤ daviesA (n+1) := by
  have ha := daviesA_ge_four n
  have hab := daviesA_lt_daviesB n
  have h := two_mul_daviesB_le_daviesA_succ n
  omega

/-- The left endpoints form a strictly increasing sequence. -/
theorem daviesA_strictMono : StrictMono daviesA := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h₁ := daviesA_lt_daviesB n
  have h₂ := daviesB_add_two_le_daviesA_succ n
  omega

private theorem daviesA_add_lower (n m : ℕ) : daviesA n + m ≤ daviesA (n+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : daviesA (n+m) < daviesA (n+m+1) := daviesA_strictMono (by omega)
    rw [show n + (m+1) = n+m+1 by omega]
    omega

private theorem daviesA_lower (n : ℕ) : n + 4 ≤ daviesA n := by
  have h := daviesA_add_lower 0 n
  rw [Nat.zero_add] at h
  change 4 + n ≤ daviesA n at h
  omega

/-- Each left endpoint is at least its index. -/
theorem daviesA_ge_self (n : ℕ) : n ≤ daviesA n := by
  have h := daviesA_lower n
  omega

/-- The right endpoints tend to infinity, viewed as real numbers. -/
theorem daviesB_tendsto_atTop : Filter.Tendsto (fun n => (daviesB n : ℝ)) Filter.atTop Filter.atTop := by
  refine tendsto_atTop.2 ?_
  intro r
  obtain ⟨N, hN⟩ := exists_nat_ge r
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : N ≤ daviesB n := hn.trans ((daviesA_ge_self n).trans (daviesA_lt_daviesB n).le)
  exact hN.trans (by exact_mod_cast h)

/-- The ratio of left to right endpoints tends to zero. -/
theorem daviesA_div_daviesB_tendsto : Filter.Tendsto (fun n => (daviesA n : ℝ) / daviesB n) Filter.atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro r
    obtain ⟨N, hN⟩ := exists_nat_ge r
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ht
  refine hi.congr ?_
  intro n
  have haNat : daviesA n ≠ 0 := by
    have h := daviesA_ge_four n
    omega
  have ha : (daviesA n : ℝ) ≠ 0 := by exact_mod_cast haNat
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold daviesB
  push_cast
  field_simp [ha, hn]

/-- The logarithmic overhead is eventually bounded by any positive
linear fraction of the right endpoint. -/
theorem daviesB_log_eventually (D ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, D * Real.logb 2 ((daviesB n : ℝ) + 2) + D ≤ ε * daviesB n := by
  have ht : Tendsto (fun n : ℕ => (daviesB n : ℝ) + 2) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro r
    filter_upwards [(tendsto_atTop.1 daviesB_tendsto_atTop) r] with n hn
    linarith
  have hbase := Real.tendsto_pow_logb_div_mul_add_atTop
    (b := (2 : ℝ)) 1 (-2) 1 one_ne_zero
  have hlog : Tendsto
      (fun n : ℕ => Real.logb 2 ((daviesB n : ℝ) + 2) / (daviesB n : ℝ))
      atTop (nhds 0) := by
    refine (hbase.comp ht).congr ?_
    intro n
    change Real.logb 2 ((daviesB n : ℝ) + 2)^1 /
      (1 * ((daviesB n : ℝ) + 2) + -2) =
      Real.logb 2 ((daviesB n : ℝ) + 2) / (daviesB n : ℝ)
    rw [pow_one, one_mul, add_neg_cancel_right]
  have hi : Tendsto (fun n : ℕ => 1 / (daviesB n : ℝ)) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp daviesB_tendsto_atTop)
  have hl : Tendsto
      (fun n : ℕ => D * (Real.logb 2 ((daviesB n : ℝ) + 2) / (daviesB n : ℝ)) +
        D * (1 / (daviesB n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using (hlog.const_mul D).add (hi.const_mul D)
  have he : ∀ᶠ n : ℕ in atTop,
      D * (Real.logb 2 ((daviesB n : ℝ) + 2) / (daviesB n : ℝ)) +
        D * (1 / (daviesB n : ℝ)) < ε :=
    hl.eventually (Iio_mem_nhds hε)
  filter_upwards [he] with n hn
  have hbNat : 0 < daviesB n := (Nat.zero_le (daviesA n)).trans_lt (daviesA_lt_daviesB n)
  have hb : 0 < (daviesB n : ℝ) := by exact_mod_cast hbNat
  have hdiv : (D * Real.logb 2 ((daviesB n : ℝ) + 2) + D) /
      (daviesB n : ℝ) < ε := by
    calc
      _ = D * (Real.logb 2 ((daviesB n : ℝ) + 2) / (daviesB n : ℝ)) +
          D * (1 / (daviesB n : ℝ)) := by ring
      _ < ε := hn
  exact ((div_lt_iff₀ hb).mp hdiv).le

/-- Increasing a dyadic exponent decreases the reciprocal power. -/
private theorem davies_inv_pow_le {j k : ℕ} (h : j ≤ k) :
    (1 : ℝ) / 2^k ≤ 1 / 2^j := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

/-- An integer grid point remains a grid point at every finer dyadic scale. -/
private theorem davies_rescale (m : ℤ) {j k : ℕ} (h : j ≤ k) :
    ∃ M : ℤ, (m : ℝ) / 2^j = (M : ℝ) / 2^k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨m * (2 : ℤ)^l, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

/-- The dyadic floor never exceeds its argument. -/
theorem daviesFloor_le (u : ℝ) (k : ℕ) : daviesFloor u k ≤ u := by
  unfold daviesFloor
  exact (div_le_iff₀ (by positivity)).2 (Int.floor_le _)

/-- The dyadic floor differs from its argument by strictly less than one cell. -/
theorem daviesFloor_gt (u : ℝ) (k : ℕ) : u - 1/2^k < daviesFloor u k := by
  have h := Int.lt_floor_add_one (u * (2 : ℝ)^k)
  unfold daviesFloor
  apply (lt_div_iff₀ (by positivity)).2
  calc
    (u - 1/2^k) * 2^k = u * 2^k - 1 := by field_simp
    _ < (⌊u * 2^k⌋ : ℝ) := by linarith

/-- The dyadic floor is an integer multiple of the dyadic mesh. -/
theorem daviesFloor_int_mul (u : ℝ) (k : ℕ) : ∃ m : ℤ, daviesFloor u k = m / 2^k :=
  ⟨⌊u * 2^k⌋, rfl⟩

/-- Finer dyadic floors are no smaller than coarser ones. -/
theorem daviesFloor_mono (u : ℝ) {j k : ℕ} (h : j ≤ k) : daviesFloor u j ≤ daviesFloor u k := by
  obtain ⟨m, hm⟩ := daviesFloor_int_mul u j
  obtain ⟨M, hM⟩ := davies_rescale m h
  have hgrid : daviesFloor u j = (M : ℝ) / 2^k := hm.trans hM
  have hu := daviesFloor_le u j
  rw [hgrid] at hu
  have hp : 0 < (2 : ℝ)^k := by positivity
  have hMf : M ≤ ⌊u * 2^k⌋ := Int.le_floor.mpr ((div_le_iff₀ hp).mp hu)
  rw [hgrid, daviesFloor]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hMf) hp.le

/-- Every block correction is nonnegative. -/
theorem daviesDelta_nonneg (x : ℝ) (o : Option ℝ) (n : ℕ) : 0 ≤ daviesDelta x o n := by
  cases o with
  | none => exact le_rfl
  | some t =>
    exact sub_nonneg.mpr (daviesFloor_mono (-(t*x)) (daviesA_lt_daviesB n).le)

/-- A block correction is bounded by its left-endpoint mesh. -/
theorem daviesDelta_lt (x : ℝ) (o : Option ℝ) (n : ℕ) : daviesDelta x o n ≤ 1/2^(daviesA n) := by
  cases o with
  | none =>
    change (0 : ℝ) ≤ 1/2^(daviesA n)
    positivity
  | some t =>
    change daviesFloor (-(t*x)) (daviesB n) - daviesFloor (-(t*x)) (daviesA n) ≤
      1/2^(daviesA n)
    linarith [daviesFloor_le (-(t*x)) (daviesB n), daviesFloor_gt (-(t*x)) (daviesA n)]

/-- A block correction is an integer multiple of the right-endpoint mesh. -/
theorem daviesDelta_int_mul (x : ℝ) (o : Option ℝ) (n : ℕ) : ∃ m : ℤ, daviesDelta x o n = m / 2^(daviesB n) := by
  cases o with
  | none => exact ⟨0, by simp [daviesDelta]⟩
  | some t =>
    obtain ⟨m, hm⟩ := daviesFloor_int_mul (-(t*x)) (daviesB n)
    obtain ⟨l, hl⟩ := daviesFloor_int_mul (-(t*x)) (daviesA n)
    obtain ⟨L, hL⟩ := davies_rescale l (daviesA_lt_daviesB n).le
    refine ⟨m - L, ?_⟩
    change daviesFloor (-(t*x)) (daviesB n) - daviesFloor (-(t*x)) (daviesA n) =
      ((m-L : ℤ) : ℝ) / 2^(daviesB n)
    rw [hm, hl, hL]
    push_cast
    ring

/-- A geometric majorant of mesh 2^(-k-1) has total sum 2^(-k). -/
private theorem davies_seriesEstimate (f : ℕ → ℝ) (k : ℕ)
    (h0 : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ 1/2^(k+1+n)) :
    Summable f ∧ (∑' n, f n) ≤ 1/2^k := by
  have hg : HasSum (fun n : ℕ => ((1 : ℝ)/2^k)/2/2^n) (1/2^k) :=
    hasSum_geometric_two' _
  have h : ∀ n : ℕ, f n ≤ ((1 : ℝ)/2^k)/2/2^n := by
    intro n
    calc
      f n ≤ 1/2^(k+1+n) := hle n
      _ = ((1 : ℝ)/2^k)/2/2^n := by
        rw [pow_add, pow_succ]
        field_simp
  have hf : Summable f := Summable.of_nonneg_of_le h0 h hg.summable
  refine ⟨hf, ?_⟩
  exact (hf.tsum_le_tsum h hg.summable).trans_eq hg.tsum_eq

private theorem davies_seriesEstimate_all (x : ℝ) (τ : ℕ → Option ℝ) :
    Summable (fun n => daviesDelta x (τ n) n) ∧
      (∑' n, daviesDelta x (τ n) n) ≤ (1 : ℝ)/2^3 := by
  apply davies_seriesEstimate (fun n => daviesDelta x (τ n) n) 3
  · intro n
    exact daviesDelta_nonneg x (τ n) n
  · intro n
    apply (daviesDelta_lt x (τ n) n).trans
    apply davies_inv_pow_le
    have h := daviesA_lower n
    omega

/-- The correction series converges absolutely, independently of the directions. -/
theorem daviesDelta_summable (x : ℝ) (τ : ℕ → Option ℝ) : Summable (fun n => daviesDelta x (τ n) n) :=
  (davies_seriesEstimate_all x τ).1

/-- The second coordinate is nonnegative. -/
theorem daviesZ_nonneg (x : ℝ) (τ : ℕ → Option ℝ) : 0 ≤ daviesZ x τ := by
  unfold daviesZ
  exact tsum_nonneg (fun n => daviesDelta_nonneg x (τ n) n)

/-- The second coordinate is uniformly bounded by one quarter. -/
theorem daviesZ_le (x : ℝ) (τ : ℕ → Option ℝ) : daviesZ x τ ≤ 1/4 := by
  exact (davies_seriesEstimate_all x τ).2.trans (by norm_num)

/-- The head through the block preceding n is a grid point at scale a n. -/
theorem daviesHead_int_mul (x : ℝ) (τ : ℕ → Option ℝ) (n : ℕ) :
    ∃ m : ℤ, ∑ i ∈ Finset.range n, daviesDelta x (τ i) i = m / 2^(daviesA n) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨M, hM⟩ := davies_rescale m (daviesA_strictMono (Nat.lt_succ_self n)).le
    obtain ⟨l, hl⟩ := daviesDelta_int_mul x (τ n) n
    have h : daviesB n ≤ daviesA (n+1) := by
      have h' := daviesB_add_two_le_daviesA_succ n
      omega
    obtain ⟨L, hL⟩ := davies_rescale l h
    refine ⟨M+L, ?_⟩
    rw [Finset.sum_range_succ, hm, hM, hl, hL]
    push_cast
    ring

/-- All corrections strictly after n have total size at most half the b n mesh. -/
theorem daviesTail_le (x : ℝ) (τ : ℕ → Option ℝ) (n : ℕ) :
    0 ≤ ∑' m, daviesDelta x (τ (m+n+1)) (m+n+1) ∧ ∑' m, daviesDelta x (τ (m+n+1)) (m+n+1) ≤ 1/2^(daviesB n + 1) := by
  have h0 (m : ℕ) : 0 ≤ daviesDelta x (τ (m+n+1)) (m+n+1) :=
    daviesDelta_nonneg _ _ _
  refine ⟨tsum_nonneg h0, ?_⟩
  apply (davies_seriesEstimate
    (fun m => daviesDelta x (τ (m+n+1)) (m+n+1)) (daviesB n + 1) h0 ?_).2
  intro m
  apply (daviesDelta_lt x (τ (m+n+1)) (m+n+1)).trans
  apply davies_inv_pow_le
  have h := daviesA_add_lower (n+1) m
  rw [show n+1+m = m+n+1 by omega] at h
  have h' := daviesB_add_two_le_daviesA_succ n
  omega

/-- Split the second coordinate after the nth block. -/
theorem daviesZ_split (x : ℝ) (τ : ℕ → Option ℝ) (n : ℕ) :
    daviesZ x τ = ∑ i ∈ Finset.range (n+1), daviesDelta x (τ i) i + ∑' m, daviesDelta x (τ (m+n+1)) (m+n+1) := by
  simpa only [daviesZ, Nat.add_assoc] using
    (Summable.sum_add_tsum_nat_add (n+1) (daviesDelta_summable x τ)).symm

private theorem davies_tail_mesh_lt (n : ℕ) :
    (1 : ℝ)/2^(daviesB n+1) < 1/2^(daviesB n) := by
  rw [pow_succ, ← div_div]
  have h : 0 < (1 : ℝ)/2^(daviesB n) := by positivity
  linarith

/-- A block assigned to a direction makes the corresponding projection
lie within one right-endpoint mesh of a bounded integer grid point. -/
theorem daviesZ_direction_block {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {τ : ℕ → Option ℝ}
    (hτ : ∀ n t, τ n = some t → |t| ≤ 1) {n : ℕ} {t : ℝ} (hn : τ n = some t) :
    ∃ N : ℤ, -(2:ℤ)^(daviesA n) ≤ N ∧ N ≤ (2:ℤ)^(daviesA n + 1) ∧
      |t * x + daviesZ x τ - (N : ℝ) / 2^(daviesA n)| < 1 / 2^(daviesB n) := by
  obtain ⟨H, hH⟩ := daviesHead_int_mul x τ n
  obtain ⟨J, hJ⟩ := daviesFloor_int_mul (-(t*x)) (daviesA n)
  have hgrid :
      (∑ i ∈ Finset.range n, daviesDelta x (τ i) i) -
        daviesFloor (-(t*x)) (daviesA n) = ((H-J : ℤ) : ℝ)/2^(daviesA n) := by
    rw [hH, hJ]
    push_cast
    ring
  have hd : daviesDelta x (τ n) n =
      daviesFloor (-(t*x)) (daviesB n) - daviesFloor (-(t*x)) (daviesA n) := by
    rw [hn]
    rfl
  have hz := daviesZ_split x τ n
  rw [Finset.sum_range_succ, hd] at hz
  have hT := daviesTail_le x τ n
  have hTlt := hT.2.trans_lt (davies_tail_mesh_lt n)
  have hFle := daviesFloor_le (-(t*x)) (daviesB n)
  have hFgt := daviesFloor_gt (-(t*x)) (daviesB n)
  have herr :
      |t*x + daviesZ x τ - ((H-J : ℤ) : ℝ)/2^(daviesA n)| < 1/2^(daviesB n) := by
    apply abs_lt.mpr
    constructor
    · linarith [hT.1]
    · linarith
  have htx : |t*x| ≤ 1 := by
    calc
      |t*x| = |t| * x := by rw [abs_mul, abs_of_nonneg hx.1]
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right (hτ n t hn) hx.1
      _ ≤ 1 := by simpa only [one_mul] using hx.2
  obtain ⟨htlo, hthi⟩ := abs_le.mp htx
  obtain ⟨helo, hehi⟩ := abs_lt.mp herr
  have hZlo := daviesZ_nonneg x τ
  have hZhi := daviesZ_le x τ
  have hsmall : (1 : ℝ)/2^(daviesB n) ≤ 1/2^(daviesA n) :=
    davies_inv_pow_le (daviesA_lt_daviesB n).le
  have hAhalf : (1 : ℝ)/2^(daviesA n) ≤ 1/2 := by
    have ha := daviesA_ge_four n
    have hh : (1 : ℝ)/2^(daviesA n) ≤ 1/2^1 :=
      davies_inv_pow_le (by omega)
    simpa only [pow_one] using hh
  have hp : 0 < (2 : ℝ)^(daviesA n) := by positivity
  have hlo : -1 - (1 : ℝ)/2^(daviesA n) < ((H-J : ℤ) : ℝ)/2^(daviesA n) := by
    linarith
  have hloReal : -(2 : ℝ)^(daviesA n) - 1 < ((H-J : ℤ) : ℝ) := by
    have hm := (lt_div_iff₀ hp).mp hlo
    have heq : (-1 - (1 : ℝ)/2^(daviesA n)) * 2^(daviesA n) =
        -(2 : ℝ)^(daviesA n) - 1 := by field_simp
    rwa [heq] at hm
  have hloInt : -(2 : ℤ)^(daviesA n) - 1 < H-J := by exact_mod_cast hloReal
  have hhi : ((H-J : ℤ) : ℝ)/2^(daviesA n) ≤ 2 := by
    linarith
  have hhiReal : ((H-J : ℤ) : ℝ) ≤ (2 : ℝ)^(daviesA n+1) := by
    rw [pow_succ, mul_comm ((2 : ℝ)^(daviesA n)) 2]
    exact (div_le_iff₀ hp).mp hhi
  refine ⟨H-J, by omega, ?_, herr⟩
  exact_mod_cast hhiReal

/-- An unassigned block makes the second coordinate itself lie within one
right-endpoint mesh of a bounded nonnegative integer grid point. -/
theorem daviesZ_free_block {x : ℝ} {τ : ℕ → Option ℝ} {n : ℕ} (hn : τ n = none) :
    ∃ N : ℕ, N ≤ 2^(daviesA n) ∧
      |daviesZ x τ - (N : ℝ) / 2^(daviesA n)| < 1 / 2^(daviesB n) := by
  obtain ⟨H, hH⟩ := daviesHead_int_mul x τ n
  have hd : daviesDelta x (τ n) n = 0 := by
    rw [hn]
    rfl
  have hz := daviesZ_split x τ n
  rw [Finset.sum_range_succ, hd, add_zero] at hz
  have hT := daviesTail_le x τ n
  have hTlt := hT.2.trans_lt (davies_tail_mesh_lt n)
  have hhead0 : 0 ≤ ∑ i ∈ Finset.range n, daviesDelta x (τ i) i :=
    Finset.sum_nonneg (fun i _ => daviesDelta_nonneg x (τ i) i)
  have hp : 0 < (2 : ℝ)^(daviesA n) := by positivity
  have hHdiv0 : 0 ≤ (H : ℝ)/2^(daviesA n) := by rw [← hH]; exact hhead0
  have hHreal0 : 0 ≤ (H : ℝ) := by
    simpa only [zero_mul] using (le_div_iff₀ hp).mp hHdiv0
  have hH0 : 0 ≤ H := by exact_mod_cast hHreal0
  have hN : (H.toNat : ℤ) = H := Int.toNat_of_nonneg hH0
  have hNreal : (H.toNat : ℝ) = (H : ℝ) := by exact_mod_cast hN
  have hHdiv1 : (H : ℝ)/2^(daviesA n) ≤ 1 := by
    linarith [hT.1, daviesZ_le x τ]
  have hHreal1 : (H.toNat : ℝ) ≤ (2 : ℝ)^(daviesA n) := by
    rw [hNreal]
    simpa only [one_mul] using (div_le_iff₀ hp).mp hHdiv1
  refine ⟨H.toNat, ?_, ?_⟩
  · exact_mod_cast hHreal1
  · rw [hNreal, ← hH]
    have hmesh : 0 < (1 : ℝ)/2^(daviesB n) := by positivity
    exact abs_lt.mpr ⟨by linarith [hT.1], by linarith⟩

end Kolmogorov.PointToSet
