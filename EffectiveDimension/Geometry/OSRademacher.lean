/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Orponen–Shmerkin, Lemma 8.4: a quantitative Rademacher theorem (discrete form)

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Lemma 8.4 (text l. 1925), quoted there from
Shmerkin [28, Lemma 4.4] without proof. Here it is proved for functions on the integer points
`0, 1, …, m` (the only form used by OS §8–9, where the branching function is evaluated at integers).

* `OSEpsLinear f ε a b`: `|f x - L(x)| ≤ ε (b - a)` on `a ≤ x ≤ b`, `L` the chord of `f` on `[a, b]`.
* `os_rademacher`: for `ε > 0` and `L ≥ 0` there are `τ > 0` and `m₀` such that for `m ≥ m₀` every
  `L`-Lipschitz `f` on `{0, …, m}` has a partition `0 = p 0 < p 1 < ⋯ < p Q = m` into intervals of
  length `≥ τ m`, all but a set of total length `≤ ε m` of them `ε`-linear.

Proof (energy increment): the `q`-adic partitions `p_ℓ(i) = ⌊i m / q^ℓ⌋` are nested; the energy
`E_ℓ = Σ_i (Δf)²/|I|` is increasing and `≤ L² m`, so some level has an increment `≤ L² m / R`. The
increment on a parent interval `I` is `V_I = Σ_J (Δ_J f - s_I |J|)²/|J|`, and by Sedrakyan's lemma
`|f - L_I| ≤ √(|I| V_I)` at the child endpoints; inside a child the Lipschitz bound adds `2 L |J|`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- `f` is `ε`-linear on the integer interval `[a, b]` (OS Definition 8.2). -/
def OSEpsLinear (f : ℕ → ℝ) (ε : ℝ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b →
    |f x - f a - (f b - f a) / ((b : ℝ) - a) * ((x : ℝ) - a)| ≤ ε * ((b : ℝ) - a)

/-- Points of the `q`-adic partition of `[0, m]` at level `ℓ`. -/
def osPt (q m ℓ i : ℕ) : ℕ := i * m / q ^ ℓ

theorem osPt_mono (q m ℓ : ℕ) : Monotone (osPt q m ℓ) := fun _ _ h =>
  Nat.div_le_div_right (Nat.mul_le_mul_right m h)

theorem osPt_nested {q : ℕ} (hq : 0 < q) (m ℓ i : ℕ) :
    osPt q m (ℓ + 1) (q * i) = osPt q m ℓ i := by
  unfold osPt
  rw [pow_succ, show q * i * m = i * m * q by ring]
  exact Nat.mul_div_mul_right _ _ hq

theorem osPt_zero (q m ℓ : ℕ) : osPt q m ℓ 0 = 0 := by simp [osPt]

theorem osPt_top {q : ℕ} (hq : 0 < q) (m ℓ : ℕ) : osPt q m ℓ (q ^ ℓ) = m := by
  unfold osPt
  rw [mul_comm]
  exact Nat.mul_div_cancel _ (pow_pos hq ℓ)

theorem osPt_len_ge (q m ℓ i : ℕ) : m / q ^ ℓ ≤ osPt q m ℓ (i + 1) - osPt q m ℓ i := by
  unfold osPt
  have : i * m / q ^ ℓ + m / q ^ ℓ ≤ (i * m + m) / q ^ ℓ := Nat.div_add_div_le_add_div
  rw [show (i + 1) * m = i * m + m by ring]
  omega

theorem nat_div_gt (a c : ℕ) (hc : 0 < c) : (a : ℝ) / c - 1 < ((a / c : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod a c
  have h2 := Nat.mod_lt a hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hc']
  have : (a : ℝ) = c * ((a / c : ℕ) : ℝ) + ((a % c : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h3 : ((a % c : ℕ) : ℝ) < c := by exact_mod_cast h2
  nlinarith

theorem osPt_len_le {q : ℕ} (hq : 0 < q) (m ℓ i : ℕ) :
    (osPt q m ℓ (i + 1) : ℝ) - osPt q m ℓ i ≤ (m : ℝ) / q ^ ℓ + 1 := by
  have hQ : 0 < q ^ ℓ := pow_pos hq ℓ
  have h1 : (osPt q m ℓ (i + 1) : ℝ) ≤ (((i + 1) * m : ℕ) : ℝ) / ((q ^ ℓ : ℕ) : ℝ) :=
    Nat.cast_div_le
  have h2 := nat_div_gt (i * m) (q ^ ℓ) hQ
  have hQ' : (0 : ℝ) < ((q ^ ℓ : ℕ) : ℝ) := by exact_mod_cast hQ
  unfold osPt at h1 ⊢
  push_cast at h1 h2 ⊢
  have : ((i : ℝ) + 1) * m / q ^ ℓ = (i : ℝ) * m / q ^ ℓ + m / q ^ ℓ := by ring
  linarith

/-- Telescoping bound for a function with increments `≤ L` on `{0, …, m}`. -/
theorem os_abs_sub_le_of_lip {f : ℕ → ℝ} {L : ℝ} {m : ℕ} (hf : ∀ i < m, |f (i + 1) - f i| ≤ L)
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) : |f b - f a| ≤ L * ((b : ℝ) - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih (by omega)
    have h2 := hf b (by omega)
    calc |f (b + 1) - f a| = |(f (b + 1) - f b) + (f b - f a)| := by ring_nf
      _ ≤ |f (b + 1) - f b| + |f b - f a| := abs_add_le _ _
      _ ≤ L + L * ((b : ℝ) - a) := add_le_add h2 h1
      _ = L * (((b + 1 : ℕ) : ℝ) - a) := by push_cast; ring

theorem os_sum_range_mul (F : ℕ → ℝ) (a b : ℕ) :
    ∑ x ∈ range (a * b), F x = ∑ i ∈ range a, ∑ j ∈ range b, F (b * i + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_comm a b]

/-! ### Lengths, increments and energies of the partitions -/

/-- Length of the `i`-th interval at level `ℓ`. -/
def osW (q m ℓ i : ℕ) : ℝ := (osPt q m ℓ (i + 1) : ℝ) - osPt q m ℓ i

/-- Increment of `f` on the `i`-th interval at level `ℓ`. -/
def osDf (f : ℕ → ℝ) (q m ℓ i : ℕ) : ℝ := f (osPt q m ℓ (i + 1)) - f (osPt q m ℓ i)

/-- Energy of the level-`ℓ` partition. -/
def osEn (f : ℕ → ℝ) (q m ℓ : ℕ) : ℝ := ∑ i ∈ range (q ^ ℓ), osDf f q m ℓ i ^ 2 / osW q m ℓ i

/-- Energy increment on the `i`-th interval at level `ℓ`. -/
def osVar (f : ℕ → ℝ) (q m ℓ i : ℕ) : ℝ :=
  ∑ j ∈ range q, (osDf f q m (ℓ + 1) (q * i + j) -
    osDf f q m ℓ i / osW q m ℓ i * osW q m (ℓ + 1) (q * i + j)) ^ 2 / osW q m (ℓ + 1) (q * i + j)

theorem osW_pos {q m ℓ : ℕ} (hq : 0 < q) (hm : q ^ ℓ ≤ m) (i : ℕ) : 0 < osW q m ℓ i := by
  have h1 := osPt_len_ge q m ℓ i
  have h2 : 1 ≤ m / q ^ ℓ := (Nat.one_le_div_iff (pow_pos hq ℓ)).mpr hm
  have h3 : osPt q m ℓ i ≤ osPt q m ℓ (i + 1) := osPt_mono q m ℓ (by omega)
  unfold osW
  have : (osPt q m ℓ i : ℝ) + 1 ≤ osPt q m ℓ (i + 1) := by exact_mod_cast (by omega)
  linarith

theorem osW_ge {q m ℓ : ℕ} (hq : 0 < q) (i : ℕ) : (m : ℝ) / q ^ ℓ - 1 < osW q m ℓ i := by
  have hQ : 0 < q ^ ℓ := pow_pos hq ℓ
  have h1 := osPt_len_ge q m ℓ i
  have h2 := nat_div_gt m (q ^ ℓ) hQ
  have h3 : osPt q m ℓ i ≤ osPt q m ℓ (i + 1) := osPt_mono q m ℓ (by omega)
  have : ((m / q ^ ℓ : ℕ) : ℝ) ≤ osW q m ℓ i := by
    unfold osW
    rw [← Nat.cast_sub h3]
    exact_mod_cast h1
  push_cast at h2
  linarith

/-- Children of the `i`-th interval: prefix sums of lengths. -/
theorem os_sum_child_W {q : ℕ} (hq : 0 < q) (m ℓ i J : ℕ) :
    ∑ j ∈ range J, osW q m (ℓ + 1) (q * i + j) =
      (osPt q m (ℓ + 1) (q * i + J) : ℝ) - osPt q m ℓ i := by
  have := Finset.sum_range_sub (fun j => (osPt q m (ℓ + 1) (q * i + j) : ℝ)) J
  simp only [add_zero, osPt_nested hq] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by simp [osW, add_assoc]

theorem os_sum_child_D {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) (m ℓ i J : ℕ) :
    ∑ j ∈ range J, osDf f q m (ℓ + 1) (q * i + j) =
      f (osPt q m (ℓ + 1) (q * i + J)) - f (osPt q m ℓ i) := by
  have := Finset.sum_range_sub (fun j => f (osPt q m (ℓ + 1) (q * i + j))) J
  simp only [add_zero, osPt_nested hq] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by simp [osDf, add_assoc]

theorem os_child_top {q : ℕ} (hq : 0 < q) (m ℓ i : ℕ) :
    osPt q m (ℓ + 1) (q * i + q) = osPt q m ℓ (i + 1) := by
  rw [show q * i + q = q * (i + 1) by ring, osPt_nested hq]

theorem osEn_le {f : ℕ → ℝ} {L : ℝ} {q m ℓ : ℕ} (hq : 0 < q) (hm : q ^ ℓ ≤ m)
    (hf : ∀ i < m, |f (i + 1) - f i| ≤ L) : osEn f q m ℓ ≤ L ^ 2 * m := by
  have hsum : ∑ i ∈ range (q ^ ℓ), osW q m ℓ i = m := by
    have := Finset.sum_range_sub (fun i => (osPt q m ℓ i : ℝ)) (q ^ ℓ)
    simp only [osPt_top hq, osPt_zero, CharP.cast_eq_zero, sub_zero] at this
    rw [← this]; rfl
  unfold osEn
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hw := osW_pos hq hm i
  have hle : osPt q m ℓ (i + 1) ≤ m :=
    (osPt_mono q m ℓ (mem_range.mp hi)).trans (osPt_top hq m ℓ).le
  have hD : |osDf f q m ℓ i| ≤ L * osW q m ℓ i :=
    os_abs_sub_le_of_lip hf (osPt_mono q m ℓ (by omega)) hle
  rw [div_le_iff₀ hw]
  have : osDf f q m ℓ i ^ 2 ≤ (L * osW q m ℓ i) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  nlinarith

theorem osEn_succ {f : ℕ → ℝ} {q m ℓ : ℕ} (hq : 0 < q) (hm : q ^ (ℓ + 1) ≤ m) :
    osEn f q m (ℓ + 1) - osEn f q m ℓ = ∑ i ∈ range (q ^ ℓ), osVar f q m ℓ i := by
  have hmℓ : q ^ ℓ ≤ m := le_trans (Nat.pow_le_pow_right hq (by omega)) hm
  unfold osEn
  rw [pow_succ, os_sum_range_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw := osW_pos hq hmℓ i
  have hW := os_sum_child_W hq m ℓ i q
  have hD := os_sum_child_D hq f m ℓ i q
  rw [os_child_top hq] at hW hD
  set w := osW q m ℓ i
  set D := osDf f q m ℓ i
  have hW' : ∑ j ∈ range q, osW q m (ℓ + 1) (q * i + j) = w := hW
  have hD' : ∑ j ∈ range q, osDf f q m (ℓ + 1) (q * i + j) = D := hD
  have key : ∀ j ∈ range q,
      (osDf f q m (ℓ + 1) (q * i + j) - D / w * osW q m (ℓ + 1) (q * i + j)) ^ 2 /
          osW q m (ℓ + 1) (q * i + j) =
        osDf f q m (ℓ + 1) (q * i + j) ^ 2 / osW q m (ℓ + 1) (q * i + j) -
          2 * (D / w) * osDf f q m (ℓ + 1) (q * i + j) +
          (D / w) ^ 2 * osW q m (ℓ + 1) (q * i + j) := by
    intro j _
    have := osW_pos hq hm (q * i + j)
    field_simp
    ring
  unfold osVar
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hW', hD']
  field_simp
  ring

theorem osVar_nonneg {f : ℕ → ℝ} {q m ℓ : ℕ} (hq : 0 < q) (hm : q ^ (ℓ + 1) ≤ m) (i : ℕ) :
    0 ≤ osVar f q m ℓ i :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (osW_pos hq hm _).le

/-- A good parent interval (small energy increment) is `ε`-linear. -/
theorem os_linear_of_var {f : ℕ → ℝ} {L ε : ℝ} {q m ℓ i : ℕ} (hq : 2 ≤ q) (hL : 0 ≤ L)
    (hε : 0 < ε) (hqL : 16 * L ≤ ε * q) (hm : q ^ (ℓ + 1) ≤ m) (hi : i < q ^ ℓ)
    (hf : ∀ i < m, |f (i + 1) - f i| ≤ L)
    (hV : osVar f q m ℓ i ≤ (ε / 2) ^ 2 * osW q m ℓ i) :
    OSEpsLinear f ε (osPt q m ℓ i) (osPt q m ℓ (i + 1)) := by
  have hq0 : 0 < q := by omega
  have hmℓ : q ^ ℓ ≤ m := le_trans (Nat.pow_le_pow_right hq0 (by omega)) hm
  have hw := osW_pos hq0 hmℓ i
  set w := osW q m ℓ i with hwdef
  set D := osDf f q m ℓ i with hDdef
  intro x hx1 hx2
  have hex : ∃ j, x ≤ osPt q m (ℓ + 1) (q * i + (j + 1)) :=
    ⟨q - 1, by rw [show q * i + (q - 1 + 1) = q * i + q by omega, os_child_top hq0]; exact hx2⟩
  set j0 := Nat.find hex with hj0
  have hj0x : x ≤ osPt q m (ℓ + 1) (q * i + (j0 + 1)) := Nat.find_spec hex
  have hj0q : j0 ≤ q - 1 := Nat.find_min' hex
    (by rw [show q * i + (q - 1 + 1) = q * i + q by omega, os_child_top hq0]; exact hx2)
  have hcx : osPt q m (ℓ + 1) (q * i + j0) ≤ x := by
    rcases Nat.eq_zero_or_pos j0 with h0 | h0
    · rw [h0, add_zero, osPt_nested hq0]; exact hx1
    · have := Nat.find_min hex (show j0 - 1 < j0 by omega)
      rw [show j0 - 1 + 1 = j0 by omega] at this
      omega
  set c := osPt q m (ℓ + 1) (q * i + j0) with hc
  have hle_top : osPt q m ℓ (i + 1) ≤ m :=
    (osPt_mono q m ℓ (show i + 1 ≤ q ^ ℓ by omega)).trans (osPt_top hq0 m ℓ).le
  have hxm : x ≤ m := le_trans hx2 hle_top
  -- the chord part at the child endpoint `c`
  have hpre : (f c - f (osPt q m ℓ i) - D / w * ((c : ℝ) - osPt q m ℓ i)) ^ 2 ≤
      (ε / 2) ^ 2 * w ^ 2 := by
    have hWc := os_sum_child_W hq0 m ℓ i j0
    have hDc := os_sum_child_D hq0 f m ℓ i j0
    rw [← hc] at hWc hDc
    have hsplit : f c - f (osPt q m ℓ i) - D / w * ((c : ℝ) - osPt q m ℓ i) =
        ∑ j ∈ range j0, (osDf f q m (ℓ + 1) (q * i + j) - D / w * osW q m (ℓ + 1) (q * i + j)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hWc, hDc]
    rw [hsplit]
    rcases Nat.eq_zero_or_pos j0 with h0 | h0
    · rw [h0]; simp; positivity
    have hpos : ∀ j ∈ range j0, 0 < osW q m (ℓ + 1) (q * i + j) := fun _ _ => osW_pos hq0 hm _
    have hsed := Finset.sq_sum_div_le_sum_sq_div (range j0)
      (fun j => osDf f q m (ℓ + 1) (q * i + j) - D / w * osW q m (ℓ + 1) (q * i + j)) hpos
    have hsub : ∑ j ∈ range j0, (osDf f q m (ℓ + 1) (q * i + j) -
        D / w * osW q m (ℓ + 1) (q * i + j)) ^ 2 / osW q m (ℓ + 1) (q * i + j) ≤
        osVar f q m ℓ i := by
      unfold osVar
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun j _ _ => div_nonneg (sq_nonneg _) (osW_pos hq0 hm _).le
    have hWpos : 0 < ∑ j ∈ range j0, osW q m (ℓ + 1) (q * i + j) :=
      Finset.sum_pos hpos (nonempty_range_iff.mpr (by omega))
    have hWle : ∑ j ∈ range j0, osW q m (ℓ + 1) (q * i + j) ≤ w := by
      have := os_sum_child_W hq0 m ℓ i q
      rw [os_child_top hq0] at this
      rw [hwdef, osW, ← this]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun j _ _ => (osW_pos hq0 hm _).le
    rw [div_le_iff₀ hWpos] at hsed
    calc _ ≤ osVar f q m ℓ i * ∑ j ∈ range j0, osW q m (ℓ + 1) (q * i + j) :=
          le_trans hsed (mul_le_mul_of_nonneg_right hsub hWpos.le)
      _ ≤ (ε / 2) ^ 2 * w * w := mul_le_mul hV hWle hWpos.le (by positivity)
      _ = _ := by ring
  have hpre' : |f c - f (osPt q m ℓ i) - D / w * ((c : ℝ) - osPt q m ℓ i)| ≤ ε / 2 * w :=
    abs_le_of_sq_le_sq (by rw [mul_pow]; exact hpre) (by positivity)
  -- the part inside the child
  have hslope : |D / w| ≤ L := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact os_abs_sub_le_of_lip hf (osPt_mono q m ℓ (by omega)) hle_top
  have hxc : |f x - f c| ≤ L * ((x : ℝ) - c) := os_abs_sub_le_of_lip hf hcx hxm
  have hxc' : ((x : ℝ) - c) ≤ osW q m (ℓ + 1) (q * i + j0) := by
    unfold osW
    have : (x : ℝ) ≤ osPt q m (ℓ + 1) (q * i + j0 + 1) := by exact_mod_cast hj0x
    linarith
  have hxc0 : (0 : ℝ) ≤ (x : ℝ) - c := by
    have : (c : ℝ) ≤ x := by exact_mod_cast hcx
    linarith
  have hWchild := osPt_len_le hq0 m (ℓ + 1) (q * i + j0)
  have hWpar := osW_ge (m := m) (ℓ := ℓ) hq0 i
  have hA : (1 : ℝ) ≤ (m : ℝ) / q ^ (ℓ + 1) := by
    rw [le_div_iff₀ (by positivity)]
    simp only [one_mul]; exact_mod_cast hm
  have hqA : (m : ℝ) / q ^ ℓ = q * ((m : ℝ) / q ^ (ℓ + 1)) := by
    rw [pow_succ]; field_simp
  rw [hqA] at hWpar
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set A := (m : ℝ) / q ^ (ℓ + 1)
  have hinner : |f x - f c - D / w * ((x : ℝ) - c)| ≤ (ε / 2) * w := by
    have h1 : |f x - f c - D / w * ((x : ℝ) - c)| ≤ 2 * L * (A + 1) := by
      calc _ ≤ |f x - f c| + |D / w * ((x : ℝ) - c)| := abs_sub _ _
        _ ≤ L * ((x : ℝ) - c) + L * ((x : ℝ) - c) := by
            rw [abs_mul, abs_of_nonneg hxc0]
            exact add_le_add hxc (mul_le_mul_of_nonneg_right hslope hxc0)
        _ ≤ 2 * L * (A + 1) := by
            have : (x : ℝ) - c ≤ A + 1 := by unfold osW at hxc'; linarith
            nlinarith
    have h2 : 2 * L * (A + 1) ≤ (ε / 2) * (q * A - 1) := by nlinarith
    have h3 : (ε / 2) * (q * A - 1) ≤ (ε / 2) * w := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  have hsplit : f x - f (osPt q m ℓ i) - D / w * ((x : ℝ) - osPt q m ℓ i) =
      (f c - f (osPt q m ℓ i) - D / w * ((c : ℝ) - osPt q m ℓ i)) +
        (f x - f c - D / w * ((x : ℝ) - c)) := by ring
  have hgoal : |f x - f (osPt q m ℓ i) - D / w * ((x : ℝ) - osPt q m ℓ i)| ≤ ε * w := by
    rw [hsplit]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (ε / 2) * w + (ε / 2) * w := by
          exact add_le_add hpre' hinner
      _ = ε * w := by ring
  simpa [hDdef, hwdef, osDf, osW] using hgoal

/-- **OS Lemma 8.4** (discrete): a Lipschitz function on `{0, …, m}` is `ε`-linear on all but `ε m`
of a partition of `[0, m]` into intervals of length `≥ τ m`. -/
theorem os_rademacher {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ f : ℕ → ℝ, (∀ i < m, |f (i + 1) - f i| ≤ L) →
      ∃ (Q : ℕ) (p : ℕ → ℕ) (S : Finset ℕ), Monotone p ∧ p 0 = 0 ∧ p Q = m ∧
        (∀ i < Q, τ * m ≤ ((p (i + 1) : ℝ) - p i)) ∧ S ⊆ range Q ∧
        (∀ i ∈ S, OSEpsLinear f ε (p i) (p (i + 1))) ∧
        ∑ i ∈ range Q \ S, ((p (i + 1) : ℝ) - p i) ≤ ε * m := by
  set q : ℕ := ⌈16 * L / ε⌉₊ + 2 with hqdef
  set θ : ℝ := (ε / 2) ^ 2 with hθ
  set R : ℕ := ⌈L ^ 2 / (θ * ε)⌉₊ + 1 with hRdef
  refine ⟨1 / (2 * q ^ R), by positivity, 2 * q ^ R, fun m hm f hf => ?_⟩
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hθ0 : 0 < θ := by positivity
  have hqL : 16 * L ≤ ε * q := by
    have h1 : 16 * L / ε ≤ (⌈16 * L / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (q : ℝ) = ⌈16 * L / ε⌉₊ + 2 := by rw [hqdef]; push_cast; ring
    rw [div_le_iff₀ hε] at h1
    nlinarith
  have hqR : 0 < q ^ R := pow_pos hq0 R
  have hmR : q ^ R ≤ m := by omega
  have htel : ∑ ℓ ∈ range R, (osEn f q m (ℓ + 1) - osEn f q m ℓ) =
      osEn f q m R - osEn f q m 0 := Finset.sum_range_sub (fun ℓ => osEn f q m ℓ) R
  have hm0 : q ^ 0 ≤ m := le_trans (Nat.pow_le_pow_right hq0 (by omega)) hmR
  have hE0 : 0 ≤ osEn f q m 0 :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (osW_pos hq0 hm0 i).le
  have hER := osEn_le hq0 hmR hf
  have hR0 : (0 : ℝ) < R := by positivity
  obtain ⟨ℓ, hℓR, hℓ⟩ : ∃ ℓ < R, osEn f q m (ℓ + 1) - osEn f q m ℓ ≤ L ^ 2 * m / R := by
    by_contra h
    push Not at h
    have hlt : ∑ _ℓ ∈ range R, L ^ 2 * m / R <
        ∑ ℓ ∈ range R, (osEn f q m (ℓ + 1) - osEn f q m ℓ) :=
      Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
        fun ℓ hℓ => h ℓ (mem_range.mp hℓ)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, htel] at hlt
    have : (R : ℝ) * (L ^ 2 * m / R) = L ^ 2 * m := by field_simp
    linarith
  have hmℓ1 : q ^ (ℓ + 1) ≤ m := le_trans (Nat.pow_le_pow_right hq0 (by omega)) hmR
  set S := (range (q ^ ℓ)).filter fun i => osVar f q m ℓ i ≤ θ * osW q m ℓ i with hS
  refine ⟨q ^ ℓ, osPt q m ℓ, S, osPt_mono q m ℓ, osPt_zero q m ℓ, osPt_top hq0 m ℓ, ?_,
    filter_subset _ _, ?_, ?_⟩
  · intro i _
    have h1 := osW_ge (m := m) (ℓ := ℓ) hq0 i
    have h2 : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ R :=
      pow_le_pow_right₀ (by exact_mod_cast hq0) (by omega)
    have h3 : (m : ℝ) / q ^ R ≤ (m : ℝ) / q ^ ℓ :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    have h4 : (2 * q ^ R : ℝ) ≤ m := by exact_mod_cast hm
    have hqR' : (0 : ℝ) < (q : ℝ) ^ R := by positivity
    have h5 : 1 / (2 * (q : ℝ) ^ R) * m ≤ (m : ℝ) / q ^ R - 1 := by
      rw [div_mul_eq_mul_div, one_mul, le_sub_iff_add_le, div_add_one (by positivity),
        div_le_div_iff₀ (by positivity) hqR']
      nlinarith
    show 1 / (2 * (q : ℝ) ^ R) * m ≤ osW q m ℓ i
    linarith
  · intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
    exact os_linear_of_var hq2 hL hε hqL hmℓ1 (mem_range.mp hi1) hf hi2
  · have hbad : ∀ i ∈ range (q ^ ℓ) \ S, osW q m ℓ i ≤ osVar f q m ℓ i / θ := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
      have : ¬ osVar f q m ℓ i ≤ θ * osW q m ℓ i := fun h => hi2 (mem_filter.mpr ⟨hi1, h⟩)
      rw [le_div_iff₀ hθ0]
      linarith
    have hsum : ∑ i ∈ range (q ^ ℓ) \ S, osVar f q m ℓ i ≤ ∑ i ∈ range (q ^ ℓ), osVar f q m ℓ i :=
      Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun i _ _ => osVar_nonneg hq0 hmℓ1 i
    rw [← osEn_succ hq0 hmℓ1] at hsum
    have hRbig : L ^ 2 / (θ * ε) ≤ R := by
      have := Nat.le_ceil (L ^ 2 / (θ * ε))
      rw [hRdef]; push_cast; linarith
    have hfin : L ^ 2 * m / R / θ ≤ ε * m := by
      rw [div_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hRbig
      have hm' : (0 : ℝ) ≤ m := by positivity
      nlinarith
    calc ∑ i ∈ range (q ^ ℓ) \ S, ((osPt q m ℓ (i + 1) : ℝ) - osPt q m ℓ i)
        ≤ ∑ i ∈ range (q ^ ℓ) \ S, osVar f q m ℓ i / θ := Finset.sum_le_sum hbad
      _ = (∑ i ∈ range (q ^ ℓ) \ S, osVar f q m ℓ i) / θ := by rw [Finset.sum_div]
      _ ≤ (L ^ 2 * m / R) / θ := div_le_div_of_nonneg_right (le_trans hsum hℓ) hθ0.le
      _ ≤ ε * m := hfin

end

end Kolmogorov.PointToSet
