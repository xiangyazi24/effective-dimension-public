/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullDelayedDirection
import EffectiveDimension.Projections.FiedlerStullExactPadding

/-!
# The printed direction sets `D_0` and `D_s`

Fiedler--Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Section 4,
equations (13) and (14), and the definitions of `D_0(A)` and `D_s(A)`.

* `FiedlerStullML A θ`: the printed set `ML`, relative to the oracle `A`
  (`K^A_r(θ) ≥ r - c log r` for every `r`).
* `fiedlerStullBlockErasure u`: the erased bit positions `[r_n, u n)` (zero-based).
* `fiedlerStullMaskedAngle M θ`: the real `d_θ` with the bits in `M` set to zero.
* `fiedlerStullD0`, `fiedlerStullDs s`: the printed sets `D_0` and `D_s`.
* `FiedlerStullD0Member`, `FiedlerStullDsMember`: the printed conditions (1), (2)
  defining `e ∈ D_0(A)` and `e ∈ D_s(A)`.

This module counts erased positions and shows that a retained-digit lower bound for
`K^A_r(e)` gives the sparse direction profile and the printed windows.
-/

namespace Kolmogorov.PointToSet

open Classical
open scoped ENNReal Computability

noncomputable section

/-- The printed precision sequence `r_n` for `n ≥ 1`: `r_1 = 2`, `r_{n+1} = 2^(2^(r_n))`. -/
def fiedlerStullPrintedPrecision (n : ℕ) : ℕ := fiedlerStullSparsePrecision (n - 1)

/-- The printed set `ML` relative to an oracle `A`:
`K^A_r(θ) ≥ r - c log r` for some constant `c` and every `r`. -/
def FiedlerStullML (A : Set ℕ) (θ : ℝ) : Prop :=
  0 < θ ∧ θ < Real.pi ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℕ,
    (r : ℝ) - c * Real.logb 2 (r : ℝ) ≤
      (precisionComplexityNat realPresentation A θ (dyadicRadius r) : ℝ)

/-- The zero-based positions of the binary expansion erased in the blocks
`[r_n, u n)`; position `i` carries the bit `θ[i+1]`. -/
def fiedlerStullBlockErasure (u : ℕ → ℕ) : Set ℕ :=
  {i | ∃ n : ℕ, fiedlerStullSparsePrecision n ≤ i ∧ i < u n}

/-- The real `d_θ`: the integer part of `θ` and its binary expansion with the bits at the
positions in `M` replaced by zero. -/
def fiedlerStullMaskedAngle (M : Set ℕ) (θ : ℝ) : ℝ :=
  (⌊θ⌋ : ℝ) + binaryReal (fun i => if i ∈ M then false else signedBinaryBit θ i)

/-- The direction set built from Martin-Löf angles by erasing the blocks `[r_n, u n)`. -/
def fiedlerStullDirectionSet (u : ℕ → ℕ) : Set PlanePoint :=
  {e | ∃ θ : ℝ, FiedlerStullML ∅ θ ∧
    e = stullProjectionAngle (fiedlerStullMaskedAngle (fiedlerStullBlockErasure u) θ)}

/-- The printed set `D_0` of equation (13): the blocks `(r_n, n r_n]` are erased. -/
def fiedlerStullD0 : Set PlanePoint :=
  fiedlerStullDirectionSet fiedlerStullSparseEnd

/-- The printed set `D_s` of equation (14): the blocks `(r_n, ⌊r_n / s⌋]` are erased. -/
def fiedlerStullDs (s : ℝ) : Set PlanePoint :=
  fiedlerStullDirectionSet fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊

/-- The shape shared by the printed conditions (1) and (2) of `D_0(A)` and `D_s(A)`:
`t n` is the start of the second window and `D n` its printed deficit. -/
def FiedlerStullWindowMember (t : ℕ → ℕ) (D : ℕ → ℝ) (A : Set ℕ) (e : PlanePoint) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 1 ≤ n →
    (∀ r : ℕ, r ≤ fiedlerStullPrintedPrecision n →
      (r : ℝ) - c * Real.logb 2 (fiedlerStullPrintedPrecision n : ℝ) ≤
        finiteFibrePointCost A e r) ∧
    (∀ r : ℕ, t n ≤ r → r ≤ fiedlerStullPrintedPrecision (n + 1) →
      (r : ℝ) - D n - c * Real.logb 2 (r : ℝ) ≤ finiteFibrePointCost A e r)

/-- The printed definition of `e ∈ D_0(A)`: (1) `K^A_r(e) ≥ r - c log r_n` for `r ≤ r_n`;
(2) `K^A_r(e) ≥ r - (n-1) r_n - c log r` for `n r_n ≤ r ≤ r_{n+1}`. -/
def FiedlerStullD0Member (A : Set ℕ) (e : PlanePoint) : Prop :=
  FiedlerStullWindowMember (fun n => n * fiedlerStullPrintedPrecision n)
    (fun n => ((n : ℝ) - 1) * fiedlerStullPrintedPrecision n) A e

/-- The printed definition of `e ∈ D_s(A)`: (1) as for `D_0`;
(2) `K^A_r(e) ≥ r - ⌊(1-s)/s⌋ r_n - c log r` for `⌊r_n/s⌋ ≤ r ≤ r_{n+1}`. -/
def FiedlerStullDsMember (s : ℝ) (A : Set ℕ) (e : PlanePoint) : Prop :=
  FiedlerStullWindowMember (fun n => ⌊(fiedlerStullPrintedPrecision n : ℝ) / s⌋₊)
    (fun n => (⌊(1 - s) / s⌋₊ : ℝ) * fiedlerStullPrintedPrecision n) A e

/-- The repaired condition (2) for `D_s(A)`: the deficit is the length
`⌊r_n/s⌋ - r_n` of the erased block. -/
def FiedlerStullDsMemberRepaired (s : ℝ) (A : Set ℕ) (e : PlanePoint) : Prop :=
  FiedlerStullWindowMember (fun n => ⌊(fiedlerStullPrintedPrecision n : ℝ) / s⌋₊)
    (fun n => (⌊(fiedlerStullPrintedPrecision n : ℝ) / s⌋₊ : ℝ) -
      fiedlerStullPrintedPrecision n) A e

theorem FiedlerStullWindowMember.congr {t t' : ℕ → ℕ} {D D' : ℕ → ℝ} {A : Set ℕ}
    {e : PlanePoint} (h : FiedlerStullWindowMember t D A e)
    (ht : ∀ n, 1 ≤ n → t n = t' n) (hD : ∀ n, 1 ≤ n → D n = D' n) :
    FiedlerStullWindowMember t' D' A e := by
  obtain ⟨c, hc, hn⟩ := h
  refine ⟨c, hc, fun n hn1 => ⟨(hn n hn1).1, fun r hr hr' => ?_⟩⟩
  rw [← ht n hn1] at hr
  have := (hn n hn1).2 r hr hr'
  rwa [hD n hn1] at this

/-! ### Counting erased positions -/

/-- A bound for the number of erased positions below the start of block `m`. -/
def fiedlerStullErasureBound (U0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => U0 + 2 ^ fiedlerStullSparsePrecision m

theorem fiedlerStullErasureBound_ge {u : ℕ → ℕ} {U0 : ℕ}
    (hu : ∀ k, u k ≤ U0 + 2 ^ fiedlerStullSparsePrecision k) {k m : ℕ} (h : k < m) :
    u k ≤ fiedlerStullErasureBound U0 m := by
  cases m with
  | zero => omega
  | succ m' =>
    have h2 : 2 ^ fiedlerStullSparsePrecision k ≤ 2 ^ fiedlerStullSparsePrecision m' :=
      Nat.pow_le_pow_right (by norm_num)
        (fiedlerStullSparsePrecision_strictMono.monotone (by omega))
    have h1 := hu k
    change u k ≤ U0 + 2 ^ fiedlerStullSparsePrecision m'
    omega

theorem fiedlerStullErasure_card_before {u : ℕ → ℕ} {U0 : ℕ}
    (hu : ∀ k, u k ≤ U0 + 2 ^ fiedlerStullSparsePrecision k) (m r : ℕ)
    (hr : r ≤ fiedlerStullSparsePrecision m) :
    fiedlerStullErasedCount (fiedlerStullBlockErasure u) r ≤
      fiedlerStullErasureBound U0 m := by
  unfold fiedlerStullErasedCount
  have hsub : (Finset.range r).filter (fun i => i ∈ fiedlerStullBlockErasure u) ⊆
      Finset.range (fiedlerStullErasureBound U0 m) := by
    intro i hi
    obtain ⟨hir, k, hka, hku⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hir
    have hkm : k < m := by
      by_contra! h
      have := fiedlerStullSparsePrecision_strictMono.monotone h
      omega
    have := fiedlerStullErasureBound_ge hu hkm
    exact Finset.mem_range.mpr (by omega)
  simpa only [Finset.card_range] using Finset.card_le_card hsub

theorem fiedlerStullErasure_card_within {u : ℕ → ℕ} {U0 : ℕ}
    (hu : ∀ k, u k ≤ U0 + 2 ^ fiedlerStullSparsePrecision k) (m r : ℕ)
    (hr : r ≤ fiedlerStullSparsePrecision (m + 1)) :
    fiedlerStullErasedCount (fiedlerStullBlockErasure u) r ≤
      fiedlerStullErasureBound U0 m +
        (min r (u m) - fiedlerStullSparsePrecision m) := by
  unfold fiedlerStullErasedCount
  have hsub : (Finset.range r).filter (fun i => i ∈ fiedlerStullBlockErasure u) ⊆
      Finset.range (fiedlerStullErasureBound U0 m) ∪
        Finset.Ico (fiedlerStullSparsePrecision m) (min r (u m)) := by
    intro i hi
    obtain ⟨hir, k, hka, hku⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hir
    have hkm : k ≤ m := by
      by_contra! h
      have := fiedlerStullSparsePrecision_strictMono.monotone (show m + 1 ≤ k by omega)
      omega
    rcases Nat.lt_or_ge k m with hlt | hge
    · have := fiedlerStullErasureBound_ge hu hlt
      exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · have hkm' : k = m := le_antisymm hkm hge
      subst hkm'
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hka, lt_min hi' hku⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.range (fiedlerStullErasureBound U0 m))
    (Finset.Ico (fiedlerStullSparsePrecision m) (min r (u m)))
  rw [Finset.card_range, Nat.card_Ico] at h2
  omega

/-! ### Allowances -/

theorem fiedlerStull_allowance_mono {a b : ℕ} (h : a ≤ b) :
    finiteFibreAllowance a ≤ finiteFibreAllowance b := by
  have hab : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith
  have hpos : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hab
  unfold finiteFibreAllowance finiteConditionedLog
  linarith

theorem fiedlerStull_allowance_le_three_logb (r : ℕ) (hr : 2 ≤ r) :
    finiteFibreAllowance r ≤ 3 * Real.logb 2 (r : ℝ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := zero_lt_two.trans_le hr'
  have hlog : 1 ≤ Real.logb 2 (r : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    simpa using hr'
  have hle : Real.logb 2 ((r : ℝ) + 2) ≤ Real.logb 2 (2 * (r : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne',
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hle
  unfold finiteFibreAllowance finiteConditionedLog
  linarith

theorem fiedlerStullErasureBound_le_allowance (U0 m : ℕ) :
    (fiedlerStullErasureBound U0 m : ℝ) ≤
      ((U0 : ℝ) + 1) * finiteFibreAllowance (fiedlerStullSparsePrecision m) := by
  have hone := fsAllowance_one (fiedlerStullSparsePrecision m)
  have hU0 : (0 : ℝ) ≤ U0 := Nat.cast_nonneg U0
  cases m with
  | zero =>
    have h0 : fiedlerStullErasureBound U0 0 = 0 := rfl
    rw [h0, Nat.cast_zero]
    exact mul_nonneg (by positivity) (by linarith)
  | succ m =>
    have heq : Real.logb 2 (fiedlerStullSparsePrecision (m + 1) : ℝ) =
        (2 : ℝ) ^ fiedlerStullSparsePrecision m := by
      change Real.logb 2 ((2 ^ (2 ^ fiedlerStullSparsePrecision m) : ℕ) : ℝ) = _
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      norm_num
    have hpos : (0 : ℝ) < fiedlerStullSparsePrecision (m + 1) := by
      have h := fsPrecision_ge (m + 1)
      exact_mod_cast (show 0 < fiedlerStullSparsePrecision (m + 1) by omega)
    have hmon : Real.logb 2 (fiedlerStullSparsePrecision (m + 1) : ℝ) ≤
        finiteConditionedLog (fiedlerStullSparsePrecision (m + 1)) := by
      unfold finiteConditionedLog
      exact Real.logb_le_logb_of_le (by norm_num) hpos (by linarith)
    rw [heq] at hmon
    change ((U0 + 2 ^ fiedlerStullSparsePrecision m : ℕ) : ℝ) ≤ _
    push_cast
    unfold finiteFibreAllowance
    have hL : 0 ≤ finiteConditionedLog (fiedlerStullSparsePrecision (m + 1)) := by
      linarith [finiteConditionedLog_one_le (fiedlerStullSparsePrecision (m + 1))]
    nlinarith [mul_nonneg hU0 hL]

/-! ### Profiles from retained-digit bounds -/

/-- A retained-digit lower bound for `K^A_r(e)` gives the sparse direction profile, for the
blocks `[r_n, u n)` with `u n ≤ U0 + 2^(r_n)`. -/
theorem fiedlerStull_blockProfile_of_retained {u : ℕ → ℕ} {U0 : ℕ}
    (hu : ∀ k, u k ≤ U0 + 2 ^ fiedlerStullSparsePrecision k)
    (hau : ∀ k, fiedlerStullSparsePrecision k ≤ u k)
    (A : Set ℕ) (e : PlanePoint) (c0 : ℕ)
    (h : ∀ r : ℕ, fiedlerStullRetainedCount (fiedlerStullBlockErasure u) r ≤
      precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + c0) :
    FiedlerStullSparseDirectionProfile A e 1 fiedlerStullSparsePrecision u := by
  have hrate (r : ℕ) : (r : ℝ) - (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) -
      c0 ≤ finiteFibrePointCost A e r := by
    have hc : (fiedlerStullRetainedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
        finiteFibrePointCost A e r + c0 := by exact_mod_cast h r
    unfold fiedlerStullRetainedCount at hc
    rw [Nat.cast_sub (fsErasedCount_le _ _)] at hc
    linarith
  have hc0 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg c0
  refine ⟨(U0 : ℝ) + 1 + c0, by positivity, fun n => ⟨?_, ?_⟩⟩
  · intro r hr
    have hcount : (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
        (fiedlerStullErasureBound U0 n : ℝ) := by
      exact_mod_cast fiedlerStullErasure_card_before hu n r hr
    have hb := fiedlerStullErasureBound_le_allowance U0 n
    have hone := fsAllowance_one (fiedlerStullSparsePrecision n)
    have h1 : (c0 : ℝ) ≤ (c0 : ℝ) * finiteFibreAllowance (fiedlerStullSparsePrecision n) := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hone)]
    have h2 : ((U0 : ℝ) + 1 + c0) * finiteFibreAllowance (fiedlerStullSparsePrecision n) =
        ((U0 : ℝ) + 1) * finiteFibreAllowance (fiedlerStullSparsePrecision n) +
          (c0 : ℝ) * finiteFibreAllowance (fiedlerStullSparsePrecision n) := by ring
    linarith [hrate r]
  · intro r hlow hhigh
    have hcountN := fiedlerStullErasure_card_within hu n r hhigh
    have hcount : (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
        (fiedlerStullErasureBound U0 n : ℝ) + (u n : ℝ) := by
      have : fiedlerStullErasedCount (fiedlerStullBlockErasure u) r ≤
          fiedlerStullErasureBound U0 n + u n := hcountN.trans (by omega)
      exact_mod_cast this
    have hb := fiedlerStullErasureBound_le_allowance U0 n
    have hmono : finiteFibreAllowance (fiedlerStullSparsePrecision n) ≤ finiteFibreAllowance r :=
      fiedlerStull_allowance_mono ((hau n).trans hlow)
    have hone := fsAllowance_one (fiedlerStullSparsePrecision n)
    have hb' : (fiedlerStullErasureBound U0 n : ℝ) ≤ ((U0 : ℝ) + 1) * finiteFibreAllowance r :=
      hb.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    have hone' : 1 ≤ finiteFibreAllowance r := hone.trans hmono
    have h1 : (c0 : ℝ) ≤ (c0 : ℝ) * finiteFibreAllowance r := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hone')]
    have h2 : ((U0 : ℝ) + 1 + c0) * finiteFibreAllowance r =
        ((U0 : ℝ) + 1) * finiteFibreAllowance r + (c0 : ℝ) * finiteFibreAllowance r := by ring
    show (1 : ℝ) * (r : ℝ) - (u n : ℝ) - ((U0 : ℝ) + 1 + c0) * finiteFibreAllowance r ≤ _
    linarith [hrate r]

/-- A retained-digit lower bound gives the printed windows (1) and (2), with the deficit
`u m - r_{m+1}` of the erased block. -/
theorem fiedlerStull_windowMember_of_retained {u : ℕ → ℕ} {U0 : ℕ}
    (hu : ∀ k, u k ≤ U0 + 2 ^ fiedlerStullSparsePrecision k)
    (hau : ∀ k, fiedlerStullSparsePrecision k ≤ u k)
    (A : Set ℕ) (e : PlanePoint) (c0 : ℕ)
    (h : ∀ r : ℕ, fiedlerStullRetainedCount (fiedlerStullBlockErasure u) r ≤
      precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + c0) :
    FiedlerStullWindowMember (fun n => u (n - 1))
      (fun n => (u (n - 1) : ℝ) - fiedlerStullPrintedPrecision n) A e := by
  have hrate (r : ℕ) : (r : ℝ) - (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) -
      c0 ≤ finiteFibrePointCost A e r := by
    have hc : (fiedlerStullRetainedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
        finiteFibrePointCost A e r + c0 := by exact_mod_cast h r
    unfold fiedlerStullRetainedCount at hc
    rw [Nat.cast_sub (fsErasedCount_le _ _)] at hc
    linarith
  have hc0 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg c0
  refine ⟨3 * ((U0 : ℝ) + 1) + c0, by positivity, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm2 : 2 ≤ fiedlerStullSparsePrecision m := by have := fsPrecision_ge m; omega
  have hlogm : 1 ≤ Real.logb 2 (fiedlerStullSparsePrecision m : ℝ) := by
    have hpos : (0 : ℝ) < fiedlerStullSparsePrecision m := by
      exact_mod_cast (show 0 < fiedlerStullSparsePrecision m by omega)
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    simpa using (by exact_mod_cast hm2 : (2 : ℝ) ≤ fiedlerStullSparsePrecision m)
  refine ⟨?_, ?_⟩
  · intro r hr
    change r ≤ fiedlerStullSparsePrecision m at hr
    have hcount : (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
        (fiedlerStullErasureBound U0 m : ℝ) := by
      exact_mod_cast fiedlerStullErasure_card_before hu m r hr
    have hb := fiedlerStullErasureBound_le_allowance U0 m
    have hl3 := fiedlerStull_allowance_le_three_logb _ hm2
    have hb3 : (fiedlerStullErasureBound U0 m : ℝ) ≤
        3 * ((U0 : ℝ) + 1) * Real.logb 2 (fiedlerStullSparsePrecision m : ℝ) := by
      calc _ ≤ _ := hb
        _ ≤ ((U0 : ℝ) + 1) * (3 * Real.logb 2 (fiedlerStullSparsePrecision m : ℝ)) :=
          mul_le_mul_of_nonneg_left hl3 (by positivity)
        _ = _ := by ring
    have h1 : (c0 : ℝ) ≤ (c0 : ℝ) * Real.logb 2 (fiedlerStullSparsePrecision m : ℝ) := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hlogm)]
    have h2 : (3 * ((U0 : ℝ) + 1) + c0) * Real.logb 2 (fiedlerStullSparsePrecision m : ℝ) =
        3 * ((U0 : ℝ) + 1) * Real.logb 2 (fiedlerStullSparsePrecision m : ℝ) +
          (c0 : ℝ) * Real.logb 2 (fiedlerStullSparsePrecision m : ℝ) := by ring
    change (r : ℝ) - _ * Real.logb 2 (fiedlerStullSparsePrecision m : ℝ) ≤ _
    linarith [hrate r]
  · intro r hlow hhigh
    change u m ≤ r at hlow
    change r ≤ fiedlerStullSparsePrecision (m + 1) at hhigh
    have hcountN := fiedlerStullErasure_card_within hu m r hhigh
    have hcount : (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
        (fiedlerStullErasureBound U0 m : ℝ) + ((u m : ℝ) - fiedlerStullSparsePrecision m) := by
      have h1 : fiedlerStullErasedCount (fiedlerStullBlockErasure u) r ≤
          fiedlerStullErasureBound U0 m + (u m - fiedlerStullSparsePrecision m) :=
        hcountN.trans (by omega)
      have h2 : ((u m - fiedlerStullSparsePrecision m : ℕ) : ℝ) =
          (u m : ℝ) - fiedlerStullSparsePrecision m := Nat.cast_sub (hau m)
      have h3 : (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
          (fiedlerStullErasureBound U0 m : ℝ) + ((u m - fiedlerStullSparsePrecision m : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hrm : 2 ≤ r := by have := hau m; omega
    have hb := fiedlerStullErasureBound_le_allowance U0 m
    have hmono : finiteFibreAllowance (fiedlerStullSparsePrecision m) ≤ finiteFibreAllowance r :=
      fiedlerStull_allowance_mono ((hau m).trans hlow)
    have hl3 := fiedlerStull_allowance_le_three_logb r hrm
    have hlogr : 1 ≤ Real.logb 2 (r : ℝ) := by
      have hpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
      simpa using (by exact_mod_cast hrm : (2 : ℝ) ≤ r)
    have hb3 : (fiedlerStullErasureBound U0 m : ℝ) ≤
        3 * ((U0 : ℝ) + 1) * Real.logb 2 (r : ℝ) := by
      calc _ ≤ _ := hb
        _ ≤ ((U0 : ℝ) + 1) * finiteFibreAllowance r :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ ((U0 : ℝ) + 1) * (3 * Real.logb 2 (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hl3 (by positivity)
        _ = _ := by ring
    have h1 : (c0 : ℝ) ≤ (c0 : ℝ) * Real.logb 2 (r : ℝ) := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hlogr)]
    have h2 : (3 * ((U0 : ℝ) + 1) + c0) * Real.logb 2 (r : ℝ) =
        3 * ((U0 : ℝ) + 1) * Real.logb 2 (r : ℝ) + (c0 : ℝ) * Real.logb 2 (r : ℝ) := by ring
    change (r : ℝ) - ((u m : ℝ) - fiedlerStullSparsePrecision m) -
      _ * Real.logb 2 (r : ℝ) ≤ _
    linarith [hrate r]

/-- The retained-digit count is at least `s r` up to a logarithmic allowance, for blocks of
length `⌊r_n / s⌋`. -/
theorem fiedlerStull_retained_slope {u : ℕ → ℕ} {U0 : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hu : ∀ k, u k ≤ U0 + 2 ^ fiedlerStullSparsePrecision k)
    (hus : ∀ k, s * (u k : ℝ) ≤ fiedlerStullSparsePrecision k)
    (hau : ∀ k, fiedlerStullSparsePrecision k ≤ u k) (r : ℕ) :
    s * (r : ℝ) - ((U0 : ℝ) + 1) * finiteFibreAllowance r ≤
      (fiedlerStullRetainedCount (fiedlerStullBlockErasure u) r : ℝ) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hU0 : (0 : ℝ) ≤ U0 := Nat.cast_nonneg U0
  have hret : (fiedlerStullRetainedCount (fiedlerStullBlockErasure u) r : ℝ) =
      (r : ℝ) - fiedlerStullErasedCount (fiedlerStullBlockErasure u) r := by
    unfold fiedlerStullRetainedCount
    rw [Nat.cast_sub (fsErasedCount_le _ _)]
  rw [hret]
  rcases le_or_gt r (fiedlerStullSparsePrecision 0) with hr | hr
  · have hcount := fiedlerStullErasure_card_before hu 0 r hr
    have h0 : fiedlerStullErasedCount (fiedlerStullBlockErasure u) r = 0 := by
      simpa [fiedlerStullErasureBound] using hcount
    rw [h0, Nat.cast_zero]
    have hone := fsAllowance_one r
    have hX := mul_nonneg (add_nonneg hU0 zero_le_one) (zero_le_one.trans hone)
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hs1), hX]
  · obtain ⟨m, -, hma, hmb⟩ := fiedlerStullSparseIndex fiedlerStullSparsePrecision
      fiedlerStullSparsePrecision_strictMono 0 r hr.le
    have hcountN := fiedlerStullErasure_card_within hu m r hmb.le
    have hb := fiedlerStullErasureBound_le_allowance U0 m
    have hmono : finiteFibreAllowance (fiedlerStullSparsePrecision m) ≤ finiteFibreAllowance r :=
      fiedlerStull_allowance_mono hma
    have hb' : (fiedlerStullErasureBound U0 m : ℝ) ≤ ((U0 : ℝ) + 1) * finiteFibreAllowance r :=
      hb.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    have hmin_ge : fiedlerStullSparsePrecision m ≤ min r (u m) := le_min hma (hau m)
    have hcast : ((min r (u m) - fiedlerStullSparsePrecision m : ℕ) : ℝ) =
        ((min r (u m) : ℕ) : ℝ) - fiedlerStullSparsePrecision m := Nat.cast_sub hmin_ge
    have hcount : (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
        (fiedlerStullErasureBound U0 m : ℝ) +
          (((min r (u m) : ℕ) : ℝ) - fiedlerStullSparsePrecision m) := by
      have h3 : (fiedlerStullErasedCount (fiedlerStullBlockErasure u) r : ℝ) ≤
          (fiedlerStullErasureBound U0 m : ℝ) +
            ((min r (u m) - fiedlerStullSparsePrecision m : ℕ) : ℝ) := by
        exact_mod_cast hcountN
      linarith
    have hmu := hus m
    rcases le_total r (u m) with hru | hur
    · have hmin : ((min r (u m) : ℕ) : ℝ) = r := by
        rw [min_eq_left hru]
      have hrR : (r : ℝ) ≤ u m := by exact_mod_cast hru
      nlinarith [mul_le_mul_of_nonneg_left hrR hs.le, hmin, hcount, hb', hcast]
    · have hmin : ((min r (u m) : ℕ) : ℝ) = u m := by
        rw [min_eq_right hur]
      have hurR : (u m : ℝ) ≤ r := by exact_mod_cast hur
      nlinarith [mul_le_mul_of_nonneg_left hurR (sub_nonneg.mpr hs1), hmin, hcount, hb', hcast]

end

end Kolmogorov.PointToSet
