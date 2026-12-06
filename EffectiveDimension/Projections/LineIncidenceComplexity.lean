/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidenceFamilies
import EffectiveDimension.Projections.OracleBudgetCount
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Combinatorics.Pigeonhole

/-!
# The normalized dyadic incidence argument of Csörnyei–Stull, Theorem 3.7

Write `cell_n z` for the finite word
`dyadicCellWord n (FrostmanDyadic.coord n z)`, and `K_A` for the oracle
prefix complexities of finite words (unconditional or with a finite
condition). The point `x` and the slope-intercept parameters `ℓ` of an
incident nonvertical line both belong to the half-open unit square.

The tube family is enumerated using the finite condition
`wT = pairCode (natBits aℓ) (cell_n x)`, where `aℓ = K_A(cell_n ℓ)`.
This includes the full fine point cell; only the additional budget numeral
has logarithmic length. The point family, consisting of cells carrying
many low-complexity tubes, is enumerated using six integer parameters
whose combined advice has length and complexity `O(log(n+2))`.
Both enumerations are supplied by `LineIncidenceFamilies`.

The conditional window profile (Proposition 3.6) extracts nonconcentrated
subfamilies, and the Ren–Wang incidence estimate (Theorem 2.1) bounds the
number of distinct active tubes from below. Since these tubes have
unconditional complexity at most `aℓ`, the resulting estimate is

`K_A(cell_n ℓ) ≥ K_A(cell_n ℓ | wT) + (min{t,(s+t)/2,1} - ε) n
  - c log₂(n+2)`.

For fixed admissible `s,t` and requested loss `ε > 0`, the proof chooses
a cutoff `0 < θ ≤ 1` after `ε` and before the resolution and the incident
pair. The unconditional window slope of `x` and the slope of `ℓ`
conditioned on `wT`, over `θ n ≤ m ≤ n` with positive integer `m`,
must be at least `t` and `s`, respectively.

The Ren–Wang estimate is an explicit hypothesis
`RenWangIncidenceEstimate`. This is a two-parameter dyadic core, not
the printed fixed-cutoff direction version of Theorem 3.7. The transfer to
precision complexity, more general charts, and the fixed-cutoff direction
estimate are separate steps, not established in this module. In particular
conditioning on `wT` is not conditioning by a real-point oracle.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-! ## Points in the unit square -/

/-- Both coordinates lie in `[0,1)`. (Csörnyei–Stull, Theorem 3.7.) -/
def InUnitSquare (z : PlanePoint) : Prop := ∀ i, 0 ≤ z i ∧ z i < 1

/-- The scale-`n` cell of a point of the unit square is normalized. (Csörnyei–Stull, Theorem 3.7.) -/
theorem coord_normalized_of_unit {z : PlanePoint} (hz : InUnitSquare z) (n : ℕ) :
    ∀ i, 0 ≤ FrostmanDyadic.coord n z i ∧ FrostmanDyadic.coord n z i < (2:ℤ)^n := by
  intro i
  have hs := FrostmanDyadic.side_pos n
  refine ⟨Int.floor_nonneg.mpr (div_nonneg (hz i).1 hs.le), Int.floor_lt.mpr ?_⟩
  rw [div_lt_iff₀ hs]
  push_cast
  rw [mul_comm, side_mul_two_pow]
  exact (hz i).2

/-- A coordinate with a normalized dyadic label has absolute value at most one.
Csörnyei–Stull, §2.1 and Theorem 3.7, unit-chart bounds. -/
theorem abs_le_one_of_coord_normalized {p : PlanePoint} {n : ℕ} {i : Fin 2}
    (h : 0 ≤ FrostmanDyadic.coord n p i ∧ FrostmanDyadic.coord n p i < (2:ℤ)^n) :
    |p i| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := FrostmanDyadic.coord_interval n p i
  have hs := FrostmanDyadic.side_pos n
  have hc0 : (0:ℝ) ≤ (FrostmanDyadic.coord n p i : ℝ) := by exact_mod_cast h.1
  have hc1 : (FrostmanDyadic.coord n p i : ℝ) + 1 ≤ (2:ℝ)^n := by
    have : FrostmanDyadic.coord n p i + 1 ≤ (2:ℤ)^n := h.2
    exact_mod_cast this
  have hp0 : 0 ≤ p i := le_trans (mul_nonneg hc0 hs.le) h₁
  have hp1 : p i < 1 := by
    calc p i < ((FrostmanDyadic.coord n p i : ℝ) + 1) * FrostmanDyadic.side n := h₂
      _ ≤ (2:ℝ)^n * FrostmanDyadic.side n := mul_le_mul_of_nonneg_right hc1 hs.le
      _ = 1 := by rw [mul_comm, side_mul_two_pow]
  rw [abs_le]
  constructor <;> linarith

/-- A point of the cell of a normalized code lies in the closed unit box. (Csörnyei–Stull, Theorem 3.7.) -/
theorem abs_le_one_of_mem_cell {n : ℕ} {Q : DyadicCellCode}
    (hQ : ∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) {p : PlanePoint}
    (hp : p ∈ FrostmanDyadic.cell n (cellCodeAddress Q)) : |p 0| ≤ 1 ∧ |p 1| ≤ 1 := by
  have hl : cellCodeAddress (FrostmanDyadic.coord n p) = cellCodeAddress Q := by
    rw [← label_eq_cellCodeAddress]
    exact hp
  have hc := cellCodeAddress_injective hl
  exact ⟨abs_le_one_of_coord_normalized (by rw [hc]; exact hQ 0),
    abs_le_one_of_coord_normalized (by rw [hc]; exact hQ 1)⟩

/-- Every point in every normalized dyadic point cell lies in the box
`[-1,1]²`. Csörnyei–Stull, §2.1 and Theorem 3.7, unit-chart bounds. -/
theorem isBoundedDyadicPointFamily_image {n : ℕ} {W : Finset DyadicCellCode}
    (hW : ∀ Q ∈ W, ∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) :
    IsBoundedDyadicPointFamily n 1 (W.image cellCodeAddress) := by
  intro Q hQ p hp
  obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
  exact abs_le_one_of_mem_cell (hW Q' hQ') hp

/-- Every slope-intercept parameter pair in a normalized dual cell lies in
`[-1,1]²`. Csörnyei–Stull, §2.1, (6), and Theorem 3.7. -/
theorem isBoundedDyadicTubeFamily_image {n : ℕ} {W : Finset DyadicCellCode}
    (hW : ∀ Q ∈ W, ∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) :
    IsBoundedDyadicTubeFamily n 1 (W.image cellCodeAddress) := by
  change IsBoundedDyadicPointFamily n 1 (W.image cellCodeAddress)
  exact isBoundedDyadicPointFamily_image hW

/-- If the nonvertical line with parameters `ℓ` passes through `x`, the dual
cell of `ℓ` contains the parameters of a line through a point in the physical
cell of `x`. Csörnyei–Stull, §2.1, (6), and Theorem 3.7. -/
theorem tubeMeets_of_onLine (n : ℕ) {x ℓ : PlanePoint} (h : x 1 = ℓ 0 * x 0 + ℓ 1) :
    DyadicTubeMeetsPointCell n (cellCodeAddress (FrostmanDyadic.coord n x))
      (cellCodeAddress (FrostmanDyadic.coord n ℓ)) := by
  have hb : x 1 - ℓ 0 * x 0 = ℓ 1 := by
    linarith only [h]
  have hlabel : dyadicTubeOfPointSlope n x (ℓ 0) =
      cellCodeAddress (FrostmanDyadic.coord n ℓ) := by
    rw [dyadicTubeOfPointSlope, dyadicTubeLabel, hb, label_eq_cellCodeAddress]
    congr 1
    funext i
    fin_cases i <;> simp [FrostmanDyadic.coord]
  have hinc := dyadicTubeOfPointSlope_incident n x (ℓ 0)
  rw [hlabel] at hinc
  simpa only [dyadicPointLabel, label_eq_cellCodeAddress] using hinc

/-! ## Counting and complexity helpers -/

/-- The unconditional complexity fibre at level `a` has fewer than `2^{a+1}` cells. (Csörnyei–Stull, Theorem 3.7.) -/
theorem card_dyadicCellComplexityFiber_lt (A : Set ℕ) (a n : ℕ) :
    (dyadicCellComplexityFiber A a n []).card < 2^(a+1) := by
  classical
  have hinj : Set.InjOn (dyadicCellWord n) (dyadicCellComplexityFiber A a n [] : Set _) := by
    intro Q hQ T hT h
    exact ((dyadicCellWord_eq_iff n n Q T (fun i => (normalized_of_mem_fiber hQ i).1)
      (fun i => (normalized_of_mem_fiber hT i).1)).mp h).2
  rw [← Finset.card_image_of_injOn hinj]
  apply oracleBudget_card_lt A [] a
  intro w hw
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hw
  have h := ((mem_dyadicCellComplexityFiber A a n [] Q).mp hQ).2
  rw [← oraclePrefixComplexity_coe]
  exact_mod_cast h

/-- Real caps with a rational exponent give the rational certificate. (Csörnyei–Stull, Theorem 3.7.) -/
theorem rational_of_descendantCount_le {n : ℕ} {F : DyadicFamilyIndex DyadicCellCode n}
    {a b : ℕ} {C : ℚ} (hF : F.cells.Nonempty) (hb : 0 < b) (hC : 0 ≤ C)
    (h : ∀ m ≤ n, ∀ Q, (dyadicDescendantCount F m Q:ℝ) ≤
      (C:ℝ)*(2:ℝ)^(-((a:ℝ)/(b:ℝ))*(m:ℝ))*(F.cells.card:ℝ)) :
    IsDyadicNonconcentratedRational F a b C := by
  refine (dyadicNonconcentratedRational_iff_all_cells F a b C).mpr ⟨hF, hb, hC, ?_⟩
  intro m hm Q
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have h2 : (0:ℝ) < (2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)) := by positivity
  have hpow : ((2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)))^b = (2:ℝ)^(a*m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hle : (dyadicDescendantCount F m Q:ℝ) * (2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)) ≤
      (C:ℝ)*(F.cells.card:ℝ) := by
    have := h m hm Q
    rw [neg_mul, Real.rpow_neg (by norm_num)] at this
    calc (dyadicDescendantCount F m Q:ℝ) * (2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ))
        ≤ (C:ℝ) * ((2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)))⁻¹ * (F.cells.card:ℝ) *
          (2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)) := mul_le_mul_of_nonneg_right this h2.le
      _ = (C:ℝ)*(F.cells.card:ℝ) := by field_simp
  have hD : (0:ℝ) ≤ (dyadicDescendantCount F m Q:ℝ) * (2:ℝ)^((a:ℝ)/(b:ℝ)*(m:ℝ)) := by
    positivity
  have hr := pow_le_pow_left₀ hD hle b
  rw [mul_pow, hpow, mul_pow] at hr
  exact_mod_cast hr

/-- Descendant counts are monotone in the family. (Csörnyei–Stull, Theorem 3.7.) -/
theorem dyadicDescendantCount_mono {n : ℕ} {P P' : Finset DyadicCellCode} (h : P ⊆ P')
    (m : ℕ) (Q : DyadicCellCode) :
    dyadicDescendantCount (dyadicAddressFamily n P) m Q ≤
      dyadicDescendantCount (dyadicAddressFamily n P') m Q := by
  unfold dyadicDescendantCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- If the old conditional complexity at each window precision is at most
the new conditional complexity plus `D`, then the new minimum window slope
is at least the old minimum minus `D/(θ n)`.
Csörnyei–Stull, Proposition 3.6 and Theorem 3.7. -/
theorem dyadicCondWindowSlope_sub_le (A : Set ℕ) (w w' : BitString) (z : PlanePoint)
    {θ : ℝ} {n : ℕ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hn : 0 < n) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ m ∈ dyadicComplexityWindow θ n,
      (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m z)) w:ℝ) ≤
        (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m z)) w':ℝ) + D) :
    dyadicCondWindowSlope A w z θ n - D/(θ*(n:ℝ)) ≤ dyadicCondWindowSlope A w' z θ n := by
  obtain ⟨m, hm, heq⟩ := dyadicCondWindowSlope_eq_ratio A w' z hθ₁ hn
  have hle := dyadicCondWindowSlope_mul_le_of_mem A w z hm
  obtain ⟨hm0, hθm, -⟩ := mem_dyadicComplexityWindow.mp hm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hθn : 0 < θ*(n:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have h1 : D/(m:ℝ) ≤ D/(θ*(n:ℝ)) := div_le_div_of_nonneg_left hD hθn hθm
  have h2 : dyadicCondWindowSlope A w z θ n ≤
      dyadicCondWindowSlope A w' z θ n + D/(m:ℝ) := by
    rw [heq, ← add_div, le_div_iff₀ hmR]
    exact hle.trans (h m hm)
  linarith

/-- Removing a finite condition `v` increases oracle prefix complexity by
at most `K_A(v) + c`, where the additive coding constant `c` depends on
`A` and the fixed machines but is uniform in both words.
Csörnyei–Stull, Theorem 3.7, advice accounting. -/
theorem oracle_condition_shift (A : Set ℕ) :
    ∃ c : ℕ, ∀ u v : BitString,
      oraclePrefixComplexityNat A u [] ≤
        oraclePrefixComplexityNat A u v + oracleComplexity A v + c := by
  obtain ⟨c₁, h₁⟩ := oracle_conditional_remove_short_info A
  obtain ⟨c₂, h₂⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨c₁ + c₂, fun u v => ?_⟩
  have := h₁ u [] v
  have := h₂ u (pairCode [] v)
  rw [decodeSecond_pairCode] at this
  omega

/-- `log₂ (N+1) ≤ N`. (Csörnyei–Stull, Theorem 3.7.) -/
theorem logb_natCast_succ_le (N : ℕ) : Real.logb 2 ((N:ℝ)+1) ≤ N := by
  have h : ((N:ℝ)+1) ≤ (2:ℝ)^N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
  calc Real.logb 2 ((N:ℝ)+1) ≤ Real.logb 2 ((2:ℝ)^N) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h
    _ = N := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]

/-- Pairing two natural numbers below a common bound gives a code below its square, used for short advice in Csörnyei–Stull, Theorem 3.7. -/
theorem pair_lt_sq {a b Y : ℕ} (ha : a < Y) (hb : b < Y) : Nat.pair a b < Y^2 :=
  (Nat.pair_lt_max_add_one_sq a b).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_of_lt (max_lt ha hb)) 2)

/-- Six parameters below `2^J` encode below `2^{32 J}`. (Csörnyei–Stull, Theorem 3.7.) -/
theorem encode_linePointParams_lt {p : LinePointParams} {J : ℕ}
    (h₁ : p.1 < 2^J) (h₂ : p.2.1 < 2^J) (h₃ : p.2.2.1 < 2^J) (h₄ : p.2.2.2.1 < 2^J)
    (h₅ : p.2.2.2.2.1 < 2^J) (h₆ : p.2.2.2.2.2 < 2^J) :
    Encodable.encode p < 2^(32*J) := by
  obtain ⟨a, b, c, d, e, f⟩ := p
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Encodable.encode_prod_val, Encodable.encode_nat]
  have hmono {i j : ℕ} (hij : i ≤ j) {x : ℕ} (hx : x < 2^i) : x < 2^j :=
    hx.trans_le (Nat.pow_le_pow_right (by norm_num) hij)
  have hsq {x y i : ℕ} (hx : x < 2^i) (hy : y < 2^i) : Nat.pair x y < 2^(2*i) := by
    have := pair_lt_sq hx hy
    rwa [← pow_mul, mul_comm] at this
  have k₁ : Nat.pair e f < 2^(2*J) := hsq h₅ h₆
  have k₂ : Nat.pair d (Nat.pair e f) < 2^(4*J) := by
    have := hsq (hmono (show J ≤ 2*J by omega) h₄) k₁
    rwa [show 2*(2*J) = 4*J by ring] at this
  have k₃ : Nat.pair c (Nat.pair d (Nat.pair e f)) < 2^(8*J) := by
    have := hsq (hmono (show J ≤ 4*J by omega) h₃) k₂
    rwa [show 2*(4*J) = 8*J by ring] at this
  have k₄ : Nat.pair b (Nat.pair c (Nat.pair d (Nat.pair e f))) < 2^(16*J) := by
    have := hsq (hmono (show J ≤ 8*J by omega) h₂) k₃
    rwa [show 2*(8*J) = 16*J by ring] at this
  have := hsq (hmono (show J ≤ 16*J by omega) h₁) k₄
  rwa [show 2*(16*J) = 32*J by ring] at this

/-- The point-family advice costs `O(log X)` when all parameters are at most `X`. (Csörnyei–Stull, Theorem 3.7.) -/
theorem linePointAdvice_complexity_le (A : Set ℕ) :
    ∃ c : ℝ, ∀ (p : LinePointParams) (X : ℕ), p.1 ≤ X → p.2.1 ≤ X → p.2.2.1 ≤ X →
      p.2.2.2.1 ≤ X → p.2.2.2.2.1 ≤ X → p.2.2.2.2.2 ≤ X →
      (oracleComplexity A (linePointAdvice p) : ℝ) ≤
        96 * (Real.logb 2 ((X:ℝ)+1) + 1) + c := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_length_add_log A
  refine ⟨c, ?_⟩
  intro p X h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨J, hJ⟩ : ∃ J, J = Nat.log 2 X + 1 := ⟨_, rfl⟩
  have hX : X < 2^J := hJ ▸ Nat.lt_pow_succ_log_self (by norm_num) X
  have henc := encode_linePointParams_lt (h₁.trans_lt hX) (h₂.trans_lt hX) (h₃.trans_lt hX)
    (h₄.trans_lt hX) (h₅.trans_lt hX) (h₆.trans_lt hX)
  have hlen : (linePointAdvice p).length ≤ 32*J := length_natBits_lt_pow henc
  have hlenR : ((linePointAdvice p).length : ℝ) ≤ 32*(J:ℝ) := by exact_mod_cast hlen
  have hlog : Real.logb 2 (((linePointAdvice p).length : ℝ)+1) ≤ 32*(J:ℝ) :=
    (logb_natCast_succ_le _).trans hlenR
  have hJR : (J:ℝ) ≤ Real.logb 2 ((X:ℝ)+1) + 1 := by
    rw [hJ]
    push_cast
    have h1 := Real.natLog_le_logb X 2
    have h2 : Real.logb 2 (X:ℝ) ≤ Real.logb 2 ((X:ℝ)+1) := by
      rcases Nat.eq_zero_or_pos X with h | h
      · subst h; simp
      · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h) (by linarith)
    push_cast at h1
    linarith
  have := hc (linePointAdvice p)
  linarith

/-- Eventually `a log₂(n+2) + b ≤ λ n`. (Csörnyei–Stull, Theorem 3.7.) -/
theorem eventually_log_add_le (a b lam : ℝ) (ha : 0 ≤ a) (hlam : 0 < lam) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a * Real.logb 2 ((n:ℝ)+2) + b ≤ lam * (n:ℝ) := by
  obtain ⟨N₁, -, hN₁⟩ := exists_scale_log_le_fraction (lam/(2*(a+1))) (by positivity)
  refine ⟨max N₁ ⌈2*|b|/lam⌉₊, fun n hn => ?_⟩
  have hl := hN₁ n (le_of_max_le_left hn)
  have hc : 2*|b|/lam ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hb : b ≤ lam/2*(n:ℝ) := by
    rw [div_le_iff₀ hlam] at hc
    linarith [le_abs_self b]
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have ha' : a * Real.logb 2 ((n:ℝ)+2) ≤ lam/2*(n:ℝ) := by
    calc a * Real.logb 2 ((n:ℝ)+2) ≤ a * (lam/(2*(a+1))*(n:ℝ)) :=
          mul_le_mul_of_nonneg_left hl ha
      _ = (a/(a+1)) * (lam/2*(n:ℝ)) := by field_simp
      _ ≤ 1 * (lam/2*(n:ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by linarith)]
          linarith
      _ = lam/2*(n:ℝ) := one_mul _
  linarith

/-- The Ren–Wang exponent decreases by at most `ε/4` under the stated
lower bounds on the perturbed exponents.
Csörnyei–Stull, Theorems 2.1 and 3.7. -/
theorem renWangExponent_perturb {s t r t' ε : ℝ} (hr : s - ε/4 ≤ r) (ht : t - ε/8 ≤ t')
    (hε : 0 < ε) : renWangExponent s t - ε/4 ≤ renWangExponent r t' := by
  unfold renWangExponent
  have h1 := min_le_left t (min ((s+t)/2) 1)
  have h2 := min_le_right t (min ((s+t)/2) 1)
  have h3 := min_le_left ((s+t)/2) 1
  have h4 := min_le_right ((s+t)/2) 1
  refine le_min (by linarith) (le_min (by linarith) (by linarith))

/-! ## The Ren–Wang count at one scale -/

/-- Chosen witness tube families for the members of the point family. (Csörnyei–Stull, Theorem 3.7.) -/
noncomputable def linePointTubes (A : Set ℕ) (p : LinePointParams) (n : ℕ)
    (Q : DyadicCellCode) : Finset DyadicCellCode := by
  classical
  exact if h : Q ∈ linePointFamily A p n then
    Classical.choose (exists_tubes_of_mem_linePointFamily h) else ∅

/-- Each chosen family certifies the required cardinality, incidence, and nonconcentration for the point family of Csörnyei–Stull, Theorem 3.7. -/
theorem linePointTubes_spec {A : Set ℕ} {p : LinePointParams} {n : ℕ} {Q : DyadicCellCode}
    (h : Q ∈ linePointFamily A p n) :
    linePointTubes A p n Q ⊆ dyadicCellComplexityFiber A p.2.1 n [] ∧
      2^p.2.2.1 ≤ (linePointTubes A p n Q).card ∧
      (∀ L ∈ linePointTubes A p n Q,
        DyadicTubeMeetsPointCell n (cellCodeAddress Q) (cellCodeAddress L)) ∧
      IsDyadicNonconcentratedRational (dyadicAddressFamily n (linePointTubes A p n Q))
        p.2.2.2.2.1 p.2.2.2.2.2 (((2^p.2.2.2.1 : ℕ) : ℚ)/((1:ℕ):ℚ)) := by
  classical
  unfold linePointTubes
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (exists_tubes_of_mem_linePointFamily h)

/-- **The incidence count.** A nonconcentrated subfamily of the point
family, after pigeonholing the sizes of the witness tube families, is a
Ren–Wang configuration; all its active tubes lie in the complexity fibre of
the line, which has fewer than `2^{a+1}` cells. (Csörnyei–Stull, Theorem 3.7.) -/
theorem lineIncidence_count {A : Set ℕ} {n : ℕ} {r t' η c₀ γ ε' : ℝ}
    (hr : 0 ≤ r) (ht' : 0 ≤ t') (hc₀ : 0 < c₀)
    (hRW : ∀ (M : ℕ) (P : Finset DyadicCellAddress)
      (T : DyadicCellAddress → Finset DyadicCellAddress),
      IsDyadicIncidenceConfiguration n r t' η 1 2 1 M P T → IsUnitDyadicIncidence n P T →
      c₀ * (FrostmanDyadic.side n) ^ (-γ + ε') * (M:ℝ) ≤ ((activeDyadicTubes P T).card : ℝ))
    (p : LinePointParams) (hrat : (p.2.2.2.2.1:ℝ)/(p.2.2.2.2.2:ℝ) = r)
    (he : (2:ℝ)^p.2.2.2.1 ≤ (2:ℝ)^(η*(n:ℝ)))
    (P' : Finset DyadicCellCode) (hP' : P' ⊆ linePointFamily A p n) (hne : P'.Nonempty)
    (D : ℝ) (hD : 0 ≤ D) (hDη : D * ((p.2.1:ℝ)+1) ≤ (2:ℝ)^(η*(n:ℝ)))
    (hcap : ∀ m ≤ n, ∀ Q, (dyadicDescendantCount (dyadicAddressFamily n P') m Q:ℝ) ≤
      D*(2:ℝ)^(-t'*(m:ℝ))*(P'.card:ℝ)) :
    c₀ * (2:ℝ)^((γ - ε')*(n:ℝ)) * (2:ℝ)^p.2.2.1 < (2:ℝ)^(p.2.1+1) := by
  classical
  set W := linePointTubes A p n with hWdef
  set k := p.2.2.1 with hk
  set a := p.2.1 with ha
  have hspec (Q : DyadicCellCode) (hQ : Q ∈ P') := linePointTubes_spec (hP' hQ)
  have hcard0 (Q : DyadicCellCode) (hQ : Q ∈ P') : (W Q).card ≠ 0 := by
    have h1 := (hspec Q hQ).2.1
    exact Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.two_pow_pos _) h1)
  have hcardlt (Q : DyadicCellCode) (hQ : Q ∈ P') : (W Q).card < 2^(a+1) :=
    (Finset.card_le_card (hspec Q hQ).1).trans_lt (card_dyadicCellComplexityFiber_lt A a n)
  let j : DyadicCellCode → ℕ := fun Q => Nat.log 2 (W Q).card
  have hj (Q : DyadicCellCode) (hQ : Q ∈ P') : j Q ∈ Finset.Icc k a := by
    refine Finset.mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by norm_num) (hspec Q hQ).2.1, ?_⟩
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (hcard0 Q hQ) (hcardlt Q hQ))
  obtain ⟨Q₀, hQ₀⟩ := hne
  have htne : (Finset.Icc k a).Nonempty := ⟨j Q₀, hj Q₀ hQ₀⟩
  have htpos : (0:ℝ) < ((Finset.Icc k a).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr htne
  obtain ⟨j₀, hj₀, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := P') (t := Finset.Icc k a) (f := j)
    (b := (P'.card:ℝ) / ((Finset.Icc k a).card:ℝ)) hj htne
    (by rw [nsmul_eq_mul, mul_div_cancel₀ _ htpos.ne'])
  set P'' := P'.filter (fun Q => j Q = j₀) with hP''
  have hP''sub : P'' ⊆ P' := Finset.filter_subset _ _
  have htcard : ((Finset.Icc k a).card:ℝ) ≤ (a:ℝ)+1 := by
    rw [Nat.card_Icc]
    exact_mod_cast (show a + 1 - k ≤ a + 1 by omega)
  have hP'le : (P'.card:ℝ) ≤ ((a:ℝ)+1) * (P''.card:ℝ) := by
    have h := (div_le_iff₀ htpos).mp hfib
    calc (P'.card:ℝ) ≤ (P''.card:ℝ) * ((Finset.Icc k a).card:ℝ) := h
      _ ≤ (P''.card:ℝ) * ((a:ℝ)+1) := mul_le_mul_of_nonneg_left htcard (by positivity)
      _ = _ := mul_comm _ _
  have hP''ne : P''.Nonempty := by
    rw [← Finset.card_pos]
    have h0 : (0:ℝ) < (P'.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨Q₀, hQ₀⟩
    have : (0:ℝ) < (P''.card:ℝ) := by
      by_contra hc
      replace hc := not_lt.mp hc
      have : ((a:ℝ)+1) * (P''.card:ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
      linarith
    exact_mod_cast this
  have hside : (FrostmanDyadic.side n) ^ (-η) = (2:ℝ)^(η*(n:ℝ)) := by
    rw [side_rpow]
    ring_nf
  have hmem'' (Q : DyadicCellCode) (hQ : Q ∈ P'') : Q ∈ P' ∧ j Q = j₀ :=
    Finset.mem_filter.mp hQ
  let Tf : DyadicCellAddress → Finset DyadicCellAddress :=
    fun Q => (W (addressCellCode Q)).image cellCodeAddress
  have hTf (Q : DyadicCellCode) : Tf (cellCodeAddress Q) = (W Q).image cellCodeAddress := by
    simp only [Tf, addressCellCode_cellCodeAddress]
  have hconf : IsDyadicIncidenceConfiguration n r t' η 1 2 1 (2^j₀)
      (P''.image cellCodeAddress) Tf := by
    refine ⟨one_pos, one_pos, one_le_two, ?_, ?_, ?_⟩
    · exact isBoundedDyadicPointFamily_image (fun Q hQ =>
        normalized_of_mem_fiber (linePointFamily_subset A p n (hP' (hmem'' Q hQ).1)))
    · rw [hside]
      refine isDyadicNonconcentrated_image hP''ne ht' (by positivity) ?_
      intro m hm Q
      have h1 := dyadicDescendantCount_mono hP''sub m Q (n := n)
      have h1R : (dyadicDescendantCount (dyadicAddressFamily n P'') m Q:ℝ) ≤
          (dyadicDescendantCount (dyadicAddressFamily n P') m Q:ℝ) := by exact_mod_cast h1
      have h2 := hcap m hm Q
      have h3 : (0:ℝ) ≤ D*(2:ℝ)^(-t'*(m:ℝ)) := by positivity
      calc (dyadicDescendantCount (dyadicAddressFamily n P'') m Q:ℝ)
          ≤ D*(2:ℝ)^(-t'*(m:ℝ))*(P'.card:ℝ) := h1R.trans h2
        _ ≤ D*(2:ℝ)^(-t'*(m:ℝ))*(((a:ℝ)+1) * (P''.card:ℝ)) :=
            mul_le_mul_of_nonneg_left hP'le h3
        _ = (D*((a:ℝ)+1))*(2:ℝ)^(-t'*(m:ℝ))*(P''.card:ℝ) := by ring
        _ ≤ (2:ℝ)^(η*(n:ℝ))*(2:ℝ)^(-t'*(m:ℝ))*(P''.card:ℝ) := by
            gcongr
    · intro Q hQ
      obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨hQ'P', hjQ'⟩ := hmem'' Q' hQ'
      obtain ⟨hsub, -, hmeet, hratW⟩ := hspec Q' hQ'P'
      rw [hTf]
      have hWne : (W Q').Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (hcard0 Q' hQ'P'))
      have hcimg : ((W Q').image cellCodeAddress).card = (W Q').card :=
        Finset.card_image_of_injective _ cellCodeAddress_injective
      refine ⟨isBoundedDyadicTubeFamily_image (fun L hL => normalized_of_mem_fiber (hsub hL)),
        ?_, ?_, ?_, ?_⟩
      · rw [hside]
        refine isDyadicNonconcentrated_image hWne hr (by positivity) ?_
        intro m hm L
        have h := descendantCount_le_of_rational hratW m hm L
        have hC : (((((2^p.2.2.2.1 : ℕ) : ℚ)/((1:ℕ):ℚ) : ℚ)) : ℝ) = (2:ℝ)^p.2.2.2.1 := by
          push_cast; ring
        rw [hC, hrat] at h
        have h3 : (0:ℝ) ≤ (2:ℝ)^(-r*(m:ℝ))*((W Q').card:ℝ) := by positivity
        calc (dyadicDescendantCount (dyadicAddressFamily n (W Q')) m L:ℝ)
            ≤ (2:ℝ)^p.2.2.2.1*(2:ℝ)^(-r*(m:ℝ))*((dyadicAddressFamily n (W Q')).cells.card:ℝ) := h
          _ = (2:ℝ)^p.2.2.2.1*((2:ℝ)^(-r*(m:ℝ))*((W Q').card:ℝ)) := by
              rw [mul_assoc]; rfl
          _ ≤ (2:ℝ)^(η*(n:ℝ))*((2:ℝ)^(-r*(m:ℝ))*((W Q').card:ℝ)) :=
              mul_le_mul_of_nonneg_right he h3
          _ = _ := by ring
      · rw [hcimg, one_mul]
        have := Nat.pow_log_le_self 2 (hcard0 Q' hQ'P')
        rw [← hjQ']
        exact_mod_cast this
      · rw [hcimg]
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (W Q').card
        have h2 : (W Q').card ≤ 2 * 2^j₀ := by
          rw [← hjQ']
          rw [Nat.pow_succ] at this
          change (W Q').card < 2^(j Q') * 2 at this
          omega
        exact_mod_cast h2
      · intro L hL
        obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
        exact hmeet L' hL'
  have hunit : IsUnitDyadicIncidence n (P''.image cellCodeAddress) Tf := by
    refine ⟨fun Q hQ => ?_, fun Q hQ L hL => ?_⟩
    · obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
      have h := normalized_of_mem_fiber (linePointFamily_subset A p n (hP' (hmem'' Q' hQ').1))
      exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩
    · obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
      rw [hTf] at hL
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
      have h := normalized_of_mem_fiber ((hspec Q' (hmem'' Q' hQ').1).1 hL')
      have h2 : (0 : ℤ) ≤ 2 ^ n := by positivity
      exact ⟨by change -(2 : ℤ) ^ n ≤ L' 0; linarith [(h 0).1], (h 0).2⟩
  have hbound := hRW _ _ _ hconf hunit
  have hact : activeDyadicTubes (P''.image cellCodeAddress) Tf ⊆
      (dyadicCellComplexityFiber A a n []).image cellCodeAddress := by
    intro L hL
    obtain ⟨Q, hQ, hLQ⟩ := Finset.mem_biUnion.mp hL
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    rw [hTf] at hLQ
    obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hLQ
    exact Finset.mem_image_of_mem _ ((hspec Q' (hmem'' Q' hQ').1).1 hL')
  have hactcard : (activeDyadicTubes (P''.image cellCodeAddress) Tf).card < 2^(a+1) :=
    ((Finset.card_le_card hact).trans Finset.card_image_le).trans_lt
      (card_dyadicCellComplexityFiber_lt A a n)
  have hactR : ((activeDyadicTubes (P''.image cellCodeAddress) Tf).card:ℝ) < (2:ℝ)^(a+1) := by
    exact_mod_cast hactcard
  have hkj : k ≤ j₀ := (Finset.mem_Icc.mp hj₀).1
  have hpow : (2:ℝ)^k ≤ (2:ℝ)^j₀ := pow_le_pow_right₀ (by norm_num) hkj
  have hside' : (FrostmanDyadic.side n) ^ (-γ + ε') = (2:ℝ)^((γ - ε')*(n:ℝ)) := by
    rw [side_rpow]
    ring_nf
  rw [hside'] at hbound
  push_cast at hbound
  calc c₀ * (2:ℝ)^((γ - ε')*(n:ℝ)) * (2:ℝ)^k
      ≤ c₀ * (2:ℝ)^((γ - ε')*(n:ℝ)) * (2:ℝ)^j₀ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ _ := hbound
    _ < _ := hactR

/-! ## Theorem 3.7 at the dyadic level -/

/-! ## Arithmetic and advice estimates for the one-scale argument -/

/-- A positive cardinality dominates the power of the truncated natural floor
whenever it dominates the corresponding real power. -/
private theorem card_ge_pow_natFloor {N : ℕ} {u : ℝ} (hN : 0 < N)
    (h : (2:ℝ)^u ≤ (N:ℝ)) : 2^⌊u⌋₊ ≤ N := by
  have hR : (2:ℝ)^⌊u⌋₊ ≤ (N:ℝ) := by
    by_cases hu : 0 ≤ u
    · calc (2:ℝ)^⌊u⌋₊ = (2:ℝ)^((⌊u⌋₊ : ℕ):ℝ) :=
          (Real.rpow_natCast 2 _).symm
        _ ≤ (2:ℝ)^u :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hu)
        _ ≤ (N:ℝ) := h
    · have hz : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith only [hu])
      rw [hz, pow_zero]
      exact_mod_cast hN
  exact_mod_cast hR

/-- Increasing the cap constant and decreasing its exponent preserve
the descendant bounds in Proposition 3.6. -/
private theorem descendant_caps_weaken {n : ℕ} {P : Finset DyadicCellCode}
    {u v C D : ℝ} (hCD : C ≤ D) (hD : 0 ≤ D) (hvu : v ≤ u)
    (hcap : ∀ m ≤ n, ∀ Q, (dyadicDescendantCount (dyadicAddressFamily n P) m Q:ℝ) ≤
      C*(2:ℝ)^(-u*(m:ℝ))*(P.card:ℝ)) :
    ∀ m ≤ n, ∀ Q, (dyadicDescendantCount (dyadicAddressFamily n P) m Q:ℝ) ≤
      D*(2:ℝ)^(-v*(m:ℝ))*(P.card:ℝ) := by
  intro m hm Q
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have he : (2:ℝ)^(-u*(m:ℝ)) ≤ (2:ℝ)^(-v*(m:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (neg_le_neg hvu) hm0)
  exact (hcap m hm Q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hCD he (by positivity) hD) (Nat.cast_nonneg _))

/-- The tube profile yields the rational nonconcentration certificate used
in the enumerable point family of Theorem 3.7. -/
private theorem rational_of_tube_profile {n rn rd e : ℕ} {T : Finset DyadicCellCode}
    {α σ : ℝ} (hT : T.Nonempty) (hrd : 0 < rd) (he : α ≤ (e:ℝ))
    (hr : (rn:ℝ)/(rd:ℝ) ≤ σ)
    (hcap : ∀ m ≤ n, ∀ Q, (dyadicDescendantCount (dyadicAddressFamily n T) m Q:ℝ) ≤
      (2:ℝ)^α*(2:ℝ)^(-σ*(m:ℝ))*(T.card:ℝ)) :
    IsDyadicNonconcentratedRational (dyadicAddressFamily n T) rn rd
      (((2^e : ℕ) : ℚ)/((1:ℕ):ℚ)) := by
  refine rational_of_descendantCount_le hT hrd (by positivity) ?_
  have hC : (((((2^e : ℕ) : ℚ)/((1:ℕ):ℚ) : ℚ)) : ℝ) = (2:ℝ)^e := by
    push_cast
    ring
  rw [hC]
  have hpow : (2:ℝ)^α ≤ (2:ℝ)^e := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  exact descendant_caps_weaken hpow (by positivity) hr hcap

/-- Six linear-size parameters give logarithmic-size point advice at scale
n, with the floor and ceiling choices used in Theorem 3.7. -/
private theorem linePointAdvice_scale_le (A : Set ℕ) (cadv : ℝ)
    (hadv : ∀ (p : LinePointParams) (X : ℕ), p.1 ≤ X → p.2.1 ≤ X → p.2.2.1 ≤ X →
      p.2.2.2.1 ≤ X → p.2.2.2.2.1 ≤ X → p.2.2.2.2.2 ≤ X →
      (oracleComplexity A (linePointAdvice p):ℝ) ≤
        96 * (Real.logb 2 ((X:ℝ)+1) + 1) + cadv)
    (n ax aℓ rn rd : ℕ) (B CT θ cT Kc : ℝ)
    (hB : 1 ≤ B) (hCT : 0 ≤ CT) (hθ : θ ≤ 1) (hcT : 0 ≤ cT)
    (hax : (ax:ℝ) ≤ B*((n:ℝ)+2)) (haℓ : (aℓ:ℝ) ≤ B*((n:ℝ)+2))
    (hKc : Kc ≤ B*((n:ℝ)+2)) :
    let Λ := B + CT + (rn:ℝ) + (rd:ℝ) + 1
    (oracleComplexity A (linePointAdvice
      (ax, aℓ, ⌊Kc - cT*Real.logb 2 ((n:ℝ)+2)⌋₊, ⌈CT*θ*(n:ℝ)⌉₊, rn, rd)):ℝ) ≤
        96*(Real.logb 2 (Λ+2) + Real.logb 2 ((n:ℝ)+2) + 1) + cadv := by
  dsimp only
  set Λ : ℝ := B + CT + (rn:ℝ) + (rd:ℝ) + 1 with hΛ
  set k := ⌊Kc - cT*Real.logb 2 ((n:ℝ)+2)⌋₊
  set e := ⌈CT*θ*(n:ℝ)⌉₊
  set X := ⌈Λ*((n:ℝ)+2)⌉₊
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hrn0 : (0:ℝ) ≤ rn := Nat.cast_nonneg _
  have hrd0 : (0:ℝ) ≤ rd := Nat.cast_nonneg _
  have hΛB : B ≤ Λ := by linarith only [hΛ, hCT, hrn0, hrd0]
  have hΛCT : CT ≤ Λ := by linarith only [hΛ, hB, hrn0, hrd0]
  have hΛrn : (rn:ℝ) ≤ Λ := by linarith only [hΛ, hB, hCT, hrd0]
  have hΛrd : (rd:ℝ) ≤ Λ := by linarith only [hΛ, hB, hCT, hrn0]
  have hΛ1 : 1 ≤ Λ := hB.trans hΛB
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hXge : Λ*((n:ℝ)+2) ≤ (X:ℝ) := Nat.le_ceil _
  have hΛn : Λ ≤ Λ*((n:ℝ)+2) := by
    calc Λ = Λ * 1 := (mul_one _).symm
      _ ≤ Λ*((n:ℝ)+2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hn0]) hΛ0
  have hBΛ : B*((n:ℝ)+2) ≤ Λ*((n:ℝ)+2) :=
    mul_le_mul_of_nonneg_right hΛB (by positivity)
  have hax' : ax ≤ X := by
    have h : (ax:ℝ) ≤ (X:ℝ) := hax.trans (hBΛ.trans hXge)
    exact_mod_cast h
  have haℓ' : aℓ ≤ X := by
    have h : (aℓ:ℝ) ≤ (X:ℝ) := haℓ.trans (hBΛ.trans hXge)
    exact_mod_cast h
  have hk' : k ≤ X := by
    refine (Nat.floor_le_ceil _).trans (Nat.ceil_mono ?_)
    have hlog0 : 0 ≤ Real.logb 2 ((n:ℝ)+2) :=
      Real.logb_nonneg (by norm_num) (by linarith only [hn0])
    exact (sub_le_self _ (mul_nonneg hcT hlog0)).trans (hKc.trans hBΛ)
  have he' : e ≤ X := by
    refine Nat.ceil_mono ?_
    have hCTθ : CT*θ ≤ CT := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hθ hCT
    exact (mul_le_mul_of_nonneg_right hCTθ hn0).trans
      (mul_le_mul hΛCT (by linarith only [hn0]) hn0 hΛ0)
  have hrn' : rn ≤ X := by
    have h : (rn:ℝ) ≤ (X:ℝ) := hΛrn.trans (hΛn.trans hXge)
    exact_mod_cast h
  have hrd' : rd ≤ X := by
    have h : (rd:ℝ) ≤ (X:ℝ) := hΛrd.trans (hΛn.trans hXge)
    exact_mod_cast h
  have hKwP := hadv (ax, aℓ, k, e, rn, rd) X hax' haℓ' hk' he' hrn' hrd'
  have hXlog : Real.logb 2 ((X:ℝ)+1) ≤
      Real.logb 2 (Λ+2) + Real.logb 2 ((n:ℝ)+2) := by
    have hX1 : (X:ℝ) < Λ*((n:ℝ)+2) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    nlinarith only [hX1, hn0]
  linarith only [hKwP, hXlog]

/-- Finite point advice can decrease the window slope by at most its
complexity plus the uniform coding constant, divided by `θ n`.
This is the slope loss in Csörnyei–Stull, Theorem 3.7. -/
private theorem point_slope_of_advice_budget (A : Set ℕ) (x : PlanePoint)
    (w : BitString) {n cs : ℕ} {θ t μ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hn : 0 < n)
    (hcs : ∀ u v : BitString, oraclePrefixComplexityNat A u [] ≤
      oraclePrefixComplexityNat A u v + oracleComplexity A v + cs)
    (htx : t ≤ dyadicCondWindowSlope A [] x θ n)
    (hcost : (oracleComplexity A w:ℝ) + (cs:ℝ) ≤ μ*θ*(n:ℝ)) :
    t - μ ≤ dyadicCondWindowSlope A w x θ n := by
  have hD0 : (0:ℝ) ≤ (oracleComplexity A w:ℝ) + (cs:ℝ) := by positivity
  have hsub := dyadicCondWindowSlope_sub_le A [] w x hθ hθ₁ hn _ hD0 (fun m _ => by
    rw [← add_assoc]
    exact_mod_cast hcs (dyadicCellWord m (FrostmanDyadic.coord m x)) w)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hθn : 0 < θ*(n:ℝ) := mul_pos hθ hnR
  have hDle : ((oracleComplexity A w:ℝ) + (cs:ℝ))/(θ*(n:ℝ)) ≤ μ := by
    rw [div_le_iff₀ hθn]
    simpa only [mul_assoc] using hcost
  linarith only [htx, hsub, hDle]

/-- The factor for pigeonholing the tube cardinalities is absorbed in the
other half of the Ren–Wang nonconcentration allowance. -/
private theorem incidence_cap_budget {n a : ℕ} {B α η : ℝ}
    (hB : 1 ≤ B) (hα : α ≤ η/2*(n:ℝ))
    (ha : (a:ℝ) ≤ B*((n:ℝ)+2))
    (hlog : Real.logb 2 ((n:ℝ)+2) + Real.logb 2 (B+1) ≤ η/2*(n:ℝ)) :
    (2:ℝ)^α * ((a:ℝ)+1) ≤ (2:ℝ)^(η*(n:ℝ)) := by
  have h1 : (2:ℝ)^α ≤ (2:ℝ)^(η/2*(n:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  have h2 : (a:ℝ)+1 ≤ (2:ℝ)^(η/2*(n:ℝ)) := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hB' : (a:ℝ)+1 ≤ (B+1)*((n:ℝ)+2) := by
      nlinarith only [ha, hn0]
    refine hB'.trans ?_
    rw [← Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      Real.logb_mul (by positivity) (by positivity)]
    linarith only [hlog]
  calc (2:ℝ)^α * ((a:ℝ)+1) ≤ (2:ℝ)^(η/2*(n:ℝ)) * (2:ℝ)^(η/2*(n:ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2:ℝ)^(η*(n:ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        ring_nf

/-- Rounding up a tube cap exponent is harmless if its one-bit loss
has already been reserved in the Ren–Wang allowance. -/
private theorem rpow_natCeil_le {a b : ℝ} (ha : 0 ≤ a) (hab : a+1 ≤ b) :
    (2:ℝ)^⌈a⌉₊ ≤ (2:ℝ)^b := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_of_lt ((Nat.ceil_lt_add_one ha).trans_le hab))

/-- Taking logarithms of the incidence count and paying the floor loss
gives the complexity gain of Theorem 3.7. -/
private theorem complexity_gain_of_incidence_count {n a k : ℕ}
    {γ γ' ε c₀ cT Kc : ℝ} (hc₀ : 0 < c₀) (hγ : γ - ε/4 ≤ γ')
    (hcount : c₀ * (2:ℝ)^((γ' - ε/4)*(n:ℝ)) * (2:ℝ)^k < (2:ℝ)^(a+1))
    (hkX : Kc - cT*Real.logb 2 ((n:ℝ)+2) < (k:ℝ)+1)
    (h4 : 2 - Real.logb 2 c₀ ≤ ε/2*(n:ℝ)) :
    Kc + (γ - ε)*(n:ℝ) - cT*Real.logb 2 ((n:ℝ)+2) ≤ (a:ℝ) := by
  have hexp : Real.logb 2 c₀ + (γ' - ε/4)*(n:ℝ) + (k:ℝ) < (a:ℝ)+1 := by
    have hc : c₀ = (2:ℝ)^(Real.logb 2 c₀) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hc₀).symm
    have hL : c₀ * (2:ℝ)^((γ' - ε/4)*(n:ℝ)) * (2:ℝ)^k =
        (2:ℝ)^(Real.logb 2 c₀ + (γ' - ε/4)*(n:ℝ) + (k:ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast, ← hc]
    have hR : (2:ℝ)^(a+1) = (2:ℝ)^((a:ℝ)+1) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rw [hL, hR] at hcount
    exact (Real.rpow_lt_rpow_left_iff (by norm_num)).mp hcount
  have hγn : (γ - ε/2)*(n:ℝ) ≤ (γ' - ε/4)*(n:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hγ]) (Nat.cast_nonneg _)
  nlinarith only [hexp, hkX, hγn, h4]

/-- **Csörnyei–Stull, Theorem 3.7 (normalized two-parameter dyadic core),
conditional on Ren–Wang.**
Fix `0 < s ≤ 1`, `0 < t ≤ 2` and `ε > 0`. Choose a window cutoff
`0 < θ ≤ 1` after `ε`, and constants `c ≥ 0` and `N` before the
resolution and the incident pair. For each `n ≥ N`, write `cell_n z` for
the finite word of the depth-`n` cell of `z`, let
`aℓ = K_A(cell_n ℓ)`, and set
`wT = pairCode (natBits aℓ) (cell_n x)`.
If `x` lies on the line with slope-intercept parameters `ℓ`, both in the
half-open unit square, and their respective window slopes (of `x`
unconditionally and of `ℓ` given `wT`) over positive integer precisions
`θ n ≤ m ≤ n` are at least `t` and `s`, then

`K_A(cell_n ℓ) ≥ K_A(cell_n ℓ | wT) +
  (min{t,(s+t)/2,1} - ε) n - c log₂(n+2)`.

The tube condition contains the fine point word; its budget numeral,
not the whole condition, has logarithmic length. The six-parameter
point-family advice used in the proof has logarithmic complexity.
The complexities here are of finite words with finite conditioning, not
precision complexities or complexities relative to a real-point oracle.
This core does not itself establish the fixed-cutoff direction form of
Theorem 3.7 or its precision-complexity translation. -/
theorem lineIncidence_complexity_gain (A : Set ℕ) (hRW : RenWangIncidenceEstimate)
    (s t ε : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) (ht₂ : t ≤ 2) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ c : ℝ, 0 ≤ c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ x ℓ : PlanePoint, InUnitSquare x → InUnitSquare ℓ → x 1 = ℓ 0 * x 0 + ℓ 1 →
      t ≤ dyadicCondWindowSlope A [] x θ n →
      s ≤ dyadicCondWindowSlope A
        (lineTubeAdvice (oracleComplexity A (dyadicCellWord n (FrostmanDyadic.coord n ℓ))) n
          (FrostmanDyadic.coord n x)) ℓ θ n →
      (oraclePrefixComplexityNat A (dyadicCellWord n (FrostmanDyadic.coord n ℓ))
          (lineTubeAdvice (oracleComplexity A (dyadicCellWord n (FrostmanDyadic.coord n ℓ))) n
            (FrostmanDyadic.coord n x)) : ℝ) +
        (renWangExponent s t - ε) * (n:ℝ) - c * Real.logb 2 ((n:ℝ)+2) ≤
      (oracleComplexity A (dyadicCellWord n (FrostmanDyadic.coord n ℓ)) : ℝ) := by
  classical
  obtain ⟨CT, cT, hCT, hcT, hT⟩ := dyadic_finite_window_complexity_profile_conditional_uniform A
    (lineTubeRelation A) (uniformlyREIn_lineTubeRelation A)
  obtain ⟨CP, cP, hCP, -, hP⟩ := dyadic_finite_window_complexity_profile_conditional_uniform A
    (linePointRelation A) (uniformlyREIn_linePointRelation A)
  obtain ⟨B, hB, hBlin⟩ := dyadicCell_conditional_complexity_linear A
  obtain ⟨cadv, hadv⟩ := linePointAdvice_complexity_le A
  obtain ⟨cs, hcs⟩ := oracle_condition_shift A
  -- the rational tube exponent `r = rn/rd`
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show max (s/2) (s - ε/4) < s by
    apply max_lt <;> linarith)
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hq₁.le)
  have hq0' : (0:ℚ) < q := by exact_mod_cast hq0
  have hnum : (0:ℤ) ≤ q.num := Rat.num_nonneg.mpr hq0'.le
  set rn := q.num.toNat with hrn
  set rd := q.den with hrd
  have hqrat : (rn:ℝ)/(rd:ℝ) = (q:ℝ) := by
    have h1 : ((rn:ℤ):ℝ) = (q.num:ℝ) := by rw [hrn, Int.toNat_of_nonneg hnum]
    rw [Rat.cast_def, ← h1]
    rfl
  have hqs : (q:ℝ) ≤ 1 := hq₂.le.trans hs₁
  have hqlow : s - ε/4 ≤ (q:ℝ) := (le_max_right _ _).trans hq₁.le
  -- the perturbed point exponent `t'`
  set μ := min (t/2) (ε/8) with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) (by positivity)
  have hμt : μ ≤ t/2 := min_le_left _ _
  have hμε : μ ≤ ε/8 := min_le_right _ _
  set t' := t - μ with ht'
  have ht'0 : 0 < t' := by linarith only [ht', ht, hμt]
  have ht'2 : t' ≤ 2 := by linarith only [ht', ht₂, hμ0]
  obtain ⟨η, hη, k₀, c₀, hc₀, hRWc⟩ := hRW (ε/4) (q:ℝ) t' (by positivity) hq0 hqs ht'0 ht'2
    1 2 one_pos one_le_two
  -- the window fraction
  set θ := min 1 (η/(2*(CT+CP))) with hθdef
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have hθη : θ*(2*(CT+CP)) ≤ η := by
    have h := min_le_right 1 (η/(2*(CT+CP)))
    rwa [le_div_iff₀ (by positivity)] at h
  have hCTθ : CT*θ ≤ η/2 := by
    nlinarith only [hθη, mul_nonneg hCP.le hθ.le]
  have hCPθ : CP*θ ≤ η/2 := by
    nlinarith only [hθη, mul_nonneg hCT.le hθ.le]
  obtain ⟨NT, -, hNT⟩ := hT θ hθ hθ₁
  obtain ⟨NP, -, hNP⟩ := hP θ hθ hθ₁
  -- size of the parameters
  set Λ : ℝ := B + CT + (rn:ℝ) + (rd:ℝ) + 1 with hΛ
  -- the eventual inequalities
  obtain ⟨N₁, hN₁⟩ := eventually_log_add_le 0 1 (η/2) le_rfl (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_log_add_le 1 (Real.logb 2 (B+1)) (η/2) zero_le_one
    (by positivity)
  obtain ⟨N₃, hN₃⟩ := eventually_log_add_le 96 (96*(Real.logb 2 (Λ+2)+1) + cadv + cs)
    (μ*θ) (by norm_num) (by positivity)
  obtain ⟨N₄, hN₄⟩ := eventually_log_add_le 0 (2 - Real.logb 2 c₀) (ε/2) le_rfl
    (by positivity)
  refine ⟨θ, hθ, hθ₁, cT, hcT, max (max (max NT NP) (max k₀ 1)) (max (max N₁ N₂) (max N₃ N₄)),
    ?_⟩
  intro n hn x ℓ hx hℓ hon htx hsℓ
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨hnT, hnP⟩, ⟨hnk, hn1⟩⟩, ⟨⟨hn₁, hn₂⟩, ⟨hn₃, hn₄⟩⟩⟩ := hn
  have hnR : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hn0 : 0 < n := hn1
  set Qx := FrostmanDyadic.coord n x with hQxdef
  set Lℓ := FrostmanDyadic.coord n ℓ with hLℓdef
  have hQx := coord_normalized_of_unit hx n
  have hLℓ := coord_normalized_of_unit hℓ n
  set aℓ := oracleComplexity A (dyadicCellWord n Lℓ) with haℓ
  set ax := oracleComplexity A (dyadicCellWord n Qx) with hax
  set wT := lineTubeAdvice aℓ n Qx with hwT
  -- the tube family and its profile at `ℓ`
  have hLmem : Lℓ ∈ lineTubeFamily A aℓ n Qx :=
    (mem_lineTubeFamily A aℓ n Qx Lℓ).mpr
      ⟨(mem_dyadicCellComplexityFiber A aℓ n [] Lℓ).mpr ⟨hLℓ, le_rfl⟩, tubeMeets_of_onLine n hon⟩
  have hnormT : IsNormalizedDyadicFamily n (lineTubeFamily A aℓ n Qx) :=
    fun Q hQ => normalized_of_mem_fiber (lineTubeFamily_subset A aℓ n Qx hQ)
  obtain ⟨T', hT'sub, hLT', hTcap, hTsize⟩ :=
    hNT n hnT ℓ wT _ hnormT (enumerates_lineTubeFamily A aℓ n Qx hQx) hLmem
  set Kc : ℝ := (oraclePrefixComplexityNat A (dyadicCellWord n Lℓ) wT : ℝ) with hKc
  set k := ⌊Kc - cT*Real.logb 2 ((n:ℝ)+2)⌋₊ with hk
  set e := ⌈CT*θ*(n:ℝ)⌉₊ with he
  set p : LinePointParams := (ax, aℓ, k, e, rn, rd) with hp
  have hT'ne : T'.Nonempty := ⟨Lℓ, hLT'⟩
  have hkT : 2^k ≤ T'.card :=
    card_ge_pow_natFloor (Finset.card_pos.mpr hT'ne) hTsize
  have hratT : IsDyadicNonconcentratedRational (dyadicAddressFamily n T') rn rd
      (((2^e : ℕ) : ℚ)/((1:ℕ):ℚ)) := by
    have hr : (rn:ℝ)/(rd:ℝ) ≤ dyadicCondWindowSlope A wT ℓ θ n := by
      rw [hqrat]
      exact hq₂.le.trans hsℓ
    exact rational_of_tube_profile hT'ne q.den_pos (Nat.le_ceil _) hr hTcap
  have hQxfib : Qx ∈ dyadicCellComplexityFiber A ax n [] :=
    (mem_dyadicCellComplexityFiber A ax n [] Qx).mpr ⟨hQx, le_rfl⟩
  have hQxF : Qx ∈ linePointFamily A p n :=
    mem_linePointFamily_of_tubes (p := p) hQxfib T'
      (hT'sub.trans (lineTubeFamily_subset A aℓ n Qx)) hkT
      (fun L hL => ((mem_lineTubeFamily A aℓ n Qx L).mp (hT'sub hL)).2) hratT
  -- the point family and its profile at `x`
  set wP := linePointAdvice p with hwP
  have hnormP : IsNormalizedDyadicFamily n (linePointFamily A p n) :=
    fun Q hQ => normalized_of_mem_fiber (linePointFamily_subset A p n hQ)
  obtain ⟨P', hP'sub, hxP', hPcap, -⟩ :=
    hNP n hnP x wP _ hnormP (enumerates_linePointFamily A p n) hQxF
  -- The advice budget and the conditional slope are separate scalar estimates.
  have haxB : (ax:ℝ) ≤ B*((n:ℝ)+2) := hBlin n Qx [] hQx
  have haℓB : (aℓ:ℝ) ≤ B*((n:ℝ)+2) := hBlin n Lℓ [] hLℓ
  have hKcB : Kc ≤ B*((n:ℝ)+2) := hBlin n Lℓ wT hLℓ
  have hKwP : (oracleComplexity A wP:ℝ) ≤
      96*(Real.logb 2 (Λ+2) + Real.logb 2 ((n:ℝ)+2) + 1) + cadv :=
    linePointAdvice_scale_le A cadv hadv n ax aℓ rn rd B CT θ cT Kc
      hB hCT.le hθ₁ hcT haxB haℓB hKcB
  have hcost : (oracleComplexity A wP:ℝ) + (cs:ℝ) ≤ μ*θ*(n:ℝ) := by
    have h := hN₃ n hn₃
    linarith only [hKwP, h]
  have hslope : t' ≤ dyadicCondWindowSlope A wP x θ n :=
    point_slope_of_advice_budget A x wP hθ hθ₁ hn0 hcs htx hcost
  set D := (2:ℝ)^(CP*θ*(n:ℝ)) with hD
  have hcapP : ∀ m ≤ n, ∀ Q, (dyadicDescendantCount (dyadicAddressFamily n P') m Q:ℝ) ≤
      D*(2:ℝ)^(-t'*(m:ℝ))*(P'.card:ℝ) :=
    descendant_caps_weaken (le_refl D) (by positivity) hslope hPcap
  have hDη : D * ((aℓ:ℝ)+1) ≤ (2:ℝ)^(η*(n:ℝ)) :=
    incidence_cap_budget hB (mul_le_mul_of_nonneg_right hCPθ hnR) haℓB
      (by simpa only [one_mul] using hN₂ n hn₂)
  have he2 : (2:ℝ)^e ≤ (2:ℝ)^(η*(n:ℝ)) := by
    apply rpow_natCeil_le (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hCTθ hnR
    have h₂ := hN₁ n hn₁
    linarith only [h₁, h₂]
  -- The incidence theorem followed by the scalar logarithmic estimate.
  have hcount : c₀ * (2:ℝ)^((renWangExponent (q:ℝ) t' - ε/4)*(n:ℝ)) *
      (2:ℝ)^k < (2:ℝ)^(aℓ+1) :=
    lineIncidence_count (A := A) (n := n) (γ := renWangExponent (q:ℝ) t')
      (ε' := ε/4) hq0.le ht'0.le hc₀ (hRWc n hnk) p hqrat he2 P' hP'sub ⟨Qx, hxP'⟩ D
      (by positivity) hDη hcapP
  have hγ : renWangExponent s t - ε/4 ≤ renWangExponent (q:ℝ) t' :=
    renWangExponent_perturb hqlow (by linarith only [ht', hμε]) hε
  have hkX : Kc - cT*Real.logb 2 ((n:ℝ)+2) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  change Kc + (renWangExponent s t - ε)*(n:ℝ) -
    cT*Real.logb 2 ((n:ℝ)+2) ≤ (aℓ:ℝ)
  exact complexity_gain_of_incidence_count hc₀ hγ hcount hkX
    (by simpa only [zero_mul, zero_add] using hN₄ n hn₄)

end Kolmogorov.PointToSet
