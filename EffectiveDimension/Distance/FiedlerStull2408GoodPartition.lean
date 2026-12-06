/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedLemma26
import EffectiveDimension.Distance.FiedlerStull2408Yellow
import EffectiveDimension.Projections.FiedlerStull2408ProjectionPartition

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 23

The per-interval cost uses the two endpoints of that interval. In the printed
summand, the variable `t` is unbound. This is the corresponding indexed sum,
under the direction hypothesis of §4.
-/

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal BigOperators

/-- Two-step doubling bounds the sum of the right endpoints by four times
the terminal endpoint. -/
theorem fs2408_good_endpoint_sum (p : ℕ → ℝ) (m : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hm : p m = r)
    (hEnds : ∀ i < m, 0 ≤ p i ∧ p i ≤ p (i + 1) ∧ p (i + 1) ≤ r)
    (hDouble : ∀ i, i + 2 ≤ m → 2 * p i ≤ p (i + 2)) :
    ∑ i ∈ Finset.range m, p (i + 1) ≤ 4 * r := by
  let S (n : ℕ) := ∑ i ∈ Finset.range n, p (i + 1)
  have hS (i : ℕ) : S (i + 1) = S i + p (i + 1) := Finset.sum_range_succ _ _
  have hclaim : ∀ i, i + 1 ≤ m → S (i + 1) ≤ 2 * p (i + 1) + 2 * p i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | i
      · have h := hEnds 0 (by omega)
        have hS1 : S 1 = p 1 := by simp [S]
        linarith only [h.1, h.2.1, hS1]
      · rcases i with _ | i
        · have h1 := (hEnds 0 (by omega)).2.1
          have h0 := (hEnds 0 (by omega)).1
          have h2 := (hEnds 1 (by omega)).2.1
          have hS2 : S 2 = p 1 + p 2 := by simp [S, Finset.sum_range_succ]
          linarith only [h0, h1, h2, hS2]
        · have hprev := ih i (by omega) (by omega)
          have hd₁ := hDouble i (by omega)
          have hd₂ := hDouble (i + 1) (by omega)
          rw [hS (i + 2), hS (i + 1)]
          linarith only [hprev, hd₁, hd₂]
  cases m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; linarith only [hr]
  | succ m =>
    have h1 := hclaim m le_rfl
    rw [hm] at h1
    have h2 := (hEnds m (by omega)).2.1
    rw [hm] at h2
    change S (m + 1) ≤ _
    linarith only [h1, h2]

/-- Reconstruction on a real yellow or teal interval of ratio at most two,
with all information precisions rounded upward. -/
theorem fs2408_pinned_piece (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC4 : FiedlerStull2408C4 A σ x y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 * a → R ≤ ⌈b⌉₊ →
      (Yellow (fun s => rinterpolate (pinnedDistancePrecisionProfile A y) s / σ) a b ∨
        Teal (fun s => rinterpolate (pinnedDistancePrecisionProfile A y) s / σ) a b) →
      ∃ M : ℕ,
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (M : ENat) ∧
        (M : ℝ) ≤ fiedlerStull2408PartitionCharge A y σ a b + δ * (⌈b⌉₊ : ℕ) := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show (0 : ℝ) < δ * σ / 40 by positivity)
  have hq : 0 < q := by exact_mod_cast hq₁
  obtain ⟨ND, hDir⟩ := fiedlerStull2408C4_opposite_lower hC4 ((q : ℝ) / 2) (by positivity)
  obtain ⟨NY, hY⟩ := stull_pinned_lemma23_slope A x y hxy q hq
  obtain ⟨NT, hT⟩ := stull_pinned_lemma24_slope A x y hxy q hq
  obtain ⟨NL, hLen⟩ := fiedlerStull2408_lemma22 A x y hxy (ε := δ / 4) (by positivity)
  obtain ⟨P, hP, hRound⟩ := fiedlerStull2408_profile_ceil_error A y
  obtain ⟨L, hChain⟩ := precisionComplexity_le_coarse_add_conditional 2 (by decide) A
  obtain ⟨U, hU, hUpper⟩ := finiteFibre_self_chain_lower A y
  let Z := P + σ + |L| + U + 1
  have _hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  obtain ⟨NZ, hZ'⟩ := eventually_logarithmic_precision_bound Z (q : ℝ) hq₁
  obtain ⟨c, hc⟩ := stullThreePrecisionComplexity_diagonal_bounded (oracleJoin A (pointOracle x))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((c : ℝ) + σ + 1) / δ)
  let R := max (max ND NY) (max (max NT NZ) (max (2 * NL) N₀))
  refine ⟨R, ?_⟩
  intro a b ha hab hb haR hCol
  let i := ⌈a⌉₊
  let j := ⌈b⌉₊
  let K := pinnedDistancePrecisionProfile A y
  let f := rinterpolate K
  let g : ℝ → ℝ := fun s => f s / σ
  let V := finiteFibreAllowance j
  have hRj : R ≤ j := haR
  have hij : i ≤ j := Nat.ceil_mono hab
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hb0 := ha0.trans hab
  have hai : a ≤ (i : ℝ) := Nat.le_ceil a
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hia : (i : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0
  have hjb : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0
  have hji : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hji2 : j ≤ 2 * i := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith only [hai, hb]
  have hSpan₁ : (j : ℝ) - i ≤ b - a + 1 := by linarith only [hjb, hai]
  have hSpan₂ : b - a ≤ (j : ℝ) - i + 1 := by linarith only [hbj, hia]
  have hN : N₀ ≤ j := ((le_max_right (2 * NL) N₀).trans
    ((le_max_right (max NT NZ) (max (2 * NL) N₀)).trans
      (le_max_right (max ND NY) (max (max NT NZ) (max (2 * NL) N₀))))).trans hRj
  have hjN : (N₀ : ℝ) ≤ j := by exact_mod_cast hN
  have hPay₀ : (c : ℝ) + σ + 1 ≤ δ * j := by
    have h := (div_lt_iff₀ hδ).mp (hN₀.trans_le hjN)
    linarith only [h]
  have hRat : ∀ v : ℝ, 0 ≤ v → 7 * (q : ℝ) * v / σ ≤ δ / 4 * v := by
    intro v hv
    apply (div_le_iff₀ hσ).2
    have h := mul_le_mul_of_nonneg_right hq₂.le hv
    have hv' := mul_nonneg (mul_nonneg hδ.le hσ.le) hv
    nlinarith only [h, hv']
  classical
  have hChargeTeal (ht : Teal g a b) : fiedlerStull2408PartitionCharge A y σ a b = 0 :=
    ite_eq_left ht
  have hChargeYellow (ht : ¬ Teal g a b) : fiedlerStull2408PartitionCharge A y σ a b =
      min (finiteFibreConditionCost A y y j i - σ * (b - a)) (b - a) := ite_eq_right ht
  have hDiag : i = j → ∃ M : ℕ,
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
        j j i [] ≤ (M : ENat) ∧
      (M : ℝ) ≤ fiedlerStull2408PartitionCharge A y σ a b + δ * (j : ℝ) := by
    intro h
    rw [h] at hSpan₂ ⊢
    have hσlen := mul_le_mul_of_nonneg_left hSpan₂ hσ.le
    have hlow : -σ ≤ fiedlerStull2408PartitionCharge A y σ a b := by
      by_cases ht : Teal g a b
      · rw [hChargeTeal ht]; linarith only [hσ]
      · rw [hChargeYellow ht]
        have hCost : 0 ≤ finiteFibreConditionCost A y y j i := by
          unfold finiteFibreConditionCost
          positivity
        exact le_min (by nlinarith only [hσlen, hCost]) (by linarith only [hab, hσ])
    exact ⟨c, hc y (dist x y) j j, by linarith only [hPay₀, hlow]⟩
  rcases eq_or_lt_of_le hij with hEq | hlt
  · exact hDiag hEq
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hsmall := hRat j hj0
  have hRall : ND ≤ j ∧ NY ≤ j ∧ NT ≤ j ∧ NZ ≤ j ∧ NL ≤ i := by
    dsimp only [R] at hRj
    have hA := (max_le_iff.mp hRj)
    rcases max_le_iff.mp hA.1 with ⟨hD₁, hY₁⟩
    rcases max_le_iff.mp hA.2 with ⟨hTZ, hLN⟩
    rcases max_le_iff.mp hTZ with ⟨hT₁, hZ₁⟩
    have hLL := (max_le_iff.mp hLN).1.trans hji2
    exact ⟨hD₁, hY₁, hT₁, hZ₁, by omega⟩
  obtain ⟨hND, hNY, hNT, hNZ, hNL⟩ := hRall
  have hV : V = finiteConditionedLog j + 1 := rfl
  have hVone : 1 ≤ V := by rw [hV]; linarith only [finiteConditionedLog_one_le j]
  have hVnonneg : 0 ≤ V := by linarith only [hVone]
  have hZj := hZ' j hNZ
  change Z * finiteConditionedLog j + Z ≤ (q : ℝ) * (j : ℝ) at hZj
  have hBudget (v : ℝ) (hv : v ≤ Z) : v * V ≤ (q : ℝ) * (j : ℝ) := by
    exact (mul_le_mul_of_nonneg_right hv hVnonneg).trans (by rw [hV, mul_add, mul_one]; exact hZj)
  have hOnePay : 1 ≤ (q : ℝ) * (j : ℝ) := hVone.trans (by
    simpa only [one_mul] using hBudget 1 (by dsimp only [Z]; linarith only [hP,hσ,abs_nonneg L,hU]))
  have hOneδ : 1 ≤ δ * (j : ℝ) / 4 := by
    have hqδ : (q : ℝ) ≤ δ / 4 := by
      nlinarith only [hq₂, mul_le_mul_of_nonneg_left hσ1 hδ.le, hδ]
    nlinarith only [hOnePay, mul_le_mul_of_nonneg_right hqδ hj0]
  have hDir' (s : ℕ) (hs : s ≤ j - i) :
      σ * (s : ℝ) - (q : ℝ) * j / 2 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s j : ℝ) := by
    have h := hDir s j (hs.trans (Nat.sub_le j i)) hND
    nlinarith only [h]
  have hRa := (hRound a ha0).2
  have hRb := (hRound b hb0).2
  change K i - f a ≤ P * finiteFibreAllowance i at hRa
  change K j - f b ≤ P * V at hRb
  have hRa' : K i - f a ≤ P * V := hRa.trans (mul_le_mul_of_nonneg_left
    (add_le_add (stullLocal_log_mono i j hij) (le_rfl (a := (1 : ℝ)))) hP)
  have hmono := rinterpolate_monotoneOn (pinnedDistancePrecisionProfile_monotone A y)
  have hfmin (s : ℕ) : f (min (s : ℝ) b) ≤ K s := by
    have hN : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have h := hmono (le_min hN hb0) hN (min_le_left (s : ℝ) b)
    rw [rinterpolate_natCast] at h
    exact h
  have hgEq (s : ℝ) : g s - s = (f s - σ * s) / σ := by
    dsimp only [g]
    apply (eq_div_iff hσ.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hσ.ne']
    ring
  by_cases ht : Teal g a b
  · have hSelf (s : ℕ) (his : i ≤ s) (hsj : s ≤ j) :
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y j s : ℝ) ≤
          σ * ((j : ℝ) - s) + (q : ℝ) * j := by
      have hsi : (i : ℝ) ≤ s := by exact_mod_cast his
      have hsJ : (s : ℝ) ≤ j := by exact_mod_cast hsj
      have hSlope := ht (show min (s : ℝ) b ∈ Icc a b from
        ⟨le_min (hai.trans hsi) hab, min_le_right _ _⟩)
      change g b - b ≤ g (min (s : ℝ) b) - min (s : ℝ) b at hSlope
      rw [hgEq, hgEq] at hSlope
      have hSlope' := (div_le_div_iff_of_pos_right hσ).mp hSlope
      have hLen' : b - min (s : ℝ) b ≤ (j : ℝ) - s := by
        rcases le_total (s : ℝ) b with h | h
        · rw [min_eq_left h]; linarith only [hbj]
        · rw [min_eq_right h]; linarith only [hsJ]
      have hLen'' := mul_le_mul_of_nonneg_left hLen' hσ.le
      have hInfo := hUpper s j hsj
      change K s + finiteFibreConditionCost A y y j s ≤ K j + U * V at hInfo
      have hBudget' := hBudget (P + U) (by dsimp only [Z]; linarith only [hσ, abs_nonneg L])
      nlinarith only [hSlope', hLen'', hfmin s, hRb, hInfo, hBudget']
    have hUse := hT σ i j hσ hσ1 hlt hji2 hNT hDir' hSelf
    have hFloor := Nat.floor_le (show 0 ≤ 7 * (q : ℝ) * (j : ℝ) / σ by positivity)
    refine ⟨_, hUse, ?_⟩
    rw [hChargeTeal ht]
    linarith only [hFloor, hsmall, mul_nonneg hδ.le hj0]
  · have hy := hCol.resolve_right ht
    have hSelf (s : ℕ) (his : i ≤ s) (hsj : s ≤ j) :
        σ * ((s : ℝ) - i) - (q : ℝ) * j ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y s i : ℝ) := by
      have hsi : (i : ℝ) ≤ s := by exact_mod_cast his
      have hsJ : (s : ℝ) ≤ j := by exact_mod_cast hsj
      have hSlope := hy (show min (s : ℝ) b ∈ Icc a b from
        ⟨le_min (hai.trans hsi) hab, min_le_right _ _⟩)
      change g a - a ≤ g (min (s : ℝ) b) - min (s : ℝ) b at hSlope
      rw [hgEq, hgEq] at hSlope
      have hSlope' := (div_le_div_iff_of_pos_right hσ).mp hSlope
      have hLen' : (s : ℝ) - i ≤ min (s : ℝ) b - a + 1 := by
        rcases le_total (s : ℝ) b with h | h
        · rw [min_eq_left h]; linarith only [hai]
        · rw [min_eq_right h]; linarith only [hai, hsJ, hjb]
      have hLen'' := mul_le_mul_of_nonneg_left hLen' hσ.le
      have hInfo := hChain y s i
      change K s ≤ K i + finiteFibreConditionCost A y y s i + L at hInfo
      have hBudget' := hBudget (P + σ + |L|) (by dsimp only [Z]; linarith only [hU])
      have hPad : σ + |L| ≤ (σ + |L|) * V := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hVone (by positivity : 0 ≤ σ + |L|)
      change _ ≤ finiteFibreConditionCost A y y s i
      nlinarith only [hSlope', hLen'', hfmin s, hRa', hInfo, hBudget', hPad, le_abs_self L]
    have hUse := hY σ i j hσ hσ1 hlt hji2 hNY hDir' hSelf
    let M₁ := ⌊finiteFibreConditionCost A y y j i - σ * ((j : ℝ) - i) +
      7 * (q : ℝ) * j / σ⌋₊
    let M₂ := ⌊((j : ℝ) - i) + δ / 4 * j⌋₊
    have hUse' := hLen i j hNL hij
    have hqj : 0 ≤ (q : ℝ) * (j : ℝ) := by positivity
    have hqMul : (q : ℝ) * j ≤ 7 * (q : ℝ) * j / σ := by
      apply (le_div_iff₀ hσ).2
      nlinarith only [mul_le_mul_of_nonneg_left hσ1 hqj, hqj]
    have hArg : 0 ≤ finiteFibreConditionCost A y y j i - σ * ((j : ℝ) - i) +
        7 * (q : ℝ) * j / σ := by
      have hz := hSelf j hij le_rfl
      change _ ≤ finiteFibreConditionCost A y y j i at hz
      linarith only [hz, hqMul]
    have hM₁ : (M₁ : ℝ) ≤ finiteFibreConditionCost A y y j i - σ * (b - a) +
        δ * (j : ℝ) := by
      have hFloor := Nat.floor_le hArg
      have hσPay := mul_le_mul_of_nonneg_right hσ1 (by norm_num : (0 : ℝ) ≤ 1)
      have hSpanσ := mul_le_mul_of_nonneg_left hSpan₂ hσ.le
      have hδj := mul_nonneg hδ.le hj0
      dsimp only [M₁]
      nlinarith only [hFloor, hsmall, hSpanσ, hOneδ, hσPay, hδj]
    have hM₂ : (M₂ : ℝ) ≤ b - a + δ * (j : ℝ) := by
      have hFloor := Nat.floor_le (show 0 ≤ ((j : ℝ) - i) + δ / 4 * j by
        exact add_nonneg (sub_nonneg.mpr hji) (by positivity))
      dsimp only [M₂]
      linarith only [hFloor, hSpan₁, hOneδ, mul_nonneg hδ.le hj0]
    rw [hChargeYellow ht, min_def]
    rcases le_total M₁ M₂ with h | h
    · have h' : (M₁ : ℝ) ≤ M₂ := by exact_mod_cast h
      refine ⟨M₁, hUse, ?_⟩
      split <;> linarith only [hM₁, hM₂, h']
    · have h' : (M₂ : ℝ) ≤ M₁ := by exact_mod_cast h
      refine ⟨M₂, hUse', ?_⟩
      split <;> linarith only [hM₁, hM₂, h']

/-- Lemma 23 (lines 926–941), with the endpoints and self-information
of each particular non-teal piece in its summand. The colors and
doubling inequalities concern real endpoints. -/
theorem fiedlerStull2408_lemma23 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC4 : FiedlerStull2408C4 A σ x y) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (r m : ℕ) (p : ℕ → ℝ),
      R ≤ r → p 0 = 1 → p m = (r : ℝ) →
      (∀ i < m, 1 ≤ p i ∧ p i ≤ p (i + 1) ∧ p (i + 1) ≤ (r : ℝ) ∧
        p (i + 1) ≤ 2 * p i ∧
        (Yellow (fun s => rinterpolate (pinnedDistancePrecisionProfile A y) s / σ) (p i) (p (i + 1)) ∨
          Teal (fun s => rinterpolate (pinnedDistancePrecisionProfile A y) s / σ) (p i) (p (i + 1)))) →
      (∀ i, i + 2 ≤ m → 2 * p i ≤ p (i + 2)) →
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ≤
        ε * (r : ℝ) +
          ∑ i ∈ Finset.range m, fiedlerStull2408PartitionCharge A y σ (p i) (p (i + 1)) := by
  intro ε hε
  let B := oracleJoin A (pointOracle x)
  let δ := ε / 32
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨N, hPiece⟩ := fs2408_pinned_piece A x y hxy hσ hσ1 hC4 δ hδ
  obtain ⟨c, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  let c₀ := (oracleComplexity B ([] : BitString) : ℝ) + (c : ℝ)
  obtain ⟨L, hL⟩ := exists_nat_gt (c₀ / δ)
  let T := max 1 (max N L)
  obtain ⟨D, hD⟩ := pinnedDistance_conditional_bounded_low_scales B y (dist x y) T
  obtain ⟨Q, hQ⟩ := exists_nat_gt (((D : ℝ) + σ * T) / (ε / 2))
  refine ⟨Q, ?_⟩
  intro r m p hQr hp₀ hp₁ hp hDouble
  let q : ℕ → ℕ := fun i => ⌈p i⌉₊
  let X (j : ℕ) := (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
    B y (euclideanOne (dist x y)) j r : ℝ)
  let w (i : ℕ) := fiedlerStull2408PartitionCharge A y σ (p i) (p (i + 1)) +
    2 * δ * (q (i + 1) : ℝ)
  classical
  have hLow (i : ℕ) (hi : i < m) : -(σ * (p (i + 1) - p i)) ≤ w i := by
    have hlen := sub_nonneg.mpr (hp i hi).2.1
    have hwσ := mul_nonneg hσ.le hlen
    have hwδ : 0 ≤ 2 * δ * (q (i + 1) : ℝ) := by positivity
    dsimp only [w, fiedlerStull2408PartitionCharge]
    split
    · linarith only [hwσ, hwδ]
    · have hCost : 0 ≤ finiteFibreConditionCost A y y (q (i + 1)) (q i) := by
        unfold finiteFibreConditionCost
        positivity
      rw [min_def]
      split <;> linarith only [hwσ, hwδ, hlen, hCost]
  have hLowSum : ∀ i ≤ m, -(σ * (p i - 1)) ≤ ∑ j ∈ Finset.range i, w j := by
    intro i
    induction i with
    | zero =>
        intro _
        simp only [hp₀, sub_self, mul_zero, neg_zero, Finset.range_zero, Finset.sum_empty, le_refl]
    | succ i ih =>
        intro hi
        rw [Finset.sum_range_succ]
        have h₁ := ih (by omega)
        have h₂ := hLow i (by omega)
        linarith only [h₁, h₂]
  have hSum : ∀ i ≤ m, X (q i) ≤ (D : ℝ) + σ * T + ∑ j ∈ Finset.range i, w j := by
    intro i
    induction i with
    | zero =>
        intro _
        have hq₀ : q 0 = 1 := by simp [q, hp₀]
        have hT : 1 ≤ T := le_max_left _ _
        have hX : X (q 0) ≤ (D : ℝ) := by
          rw [hq₀]
          dsimp only [X]
          exact_mod_cast hD 1 r hT
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        linarith only [hX, mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) T)]
    | succ i ih =>
        intro hi
        by_cases hsmall : q (i + 1) ≤ T
        · have hX : X (q (i + 1)) ≤ (D : ℝ) := by
            dsimp only [X]
            exact_mod_cast hD (q (i + 1)) r hsmall
          have hQ : (q (i + 1) : ℝ) ≤ T := by exact_mod_cast hsmall
          have hpQ := (Nat.le_ceil (p (i + 1))).trans hQ
          have hPay := mul_le_mul_of_nonneg_left hpQ hσ.le
          linarith only [hX, hLowSum (i + 1) hi, hPay, hσ]
        · have hik : i < m := by omega
          obtain ⟨ha, hab, hbr, hDouble', hColor⟩ := hp i hik
          have hSmall := le_of_lt (lt_of_not_ge hsmall)
          have hN : N ≤ q (i + 1) :=
            ((le_max_left N L).trans (le_max_right 1 (max N L))).trans hSmall
          have hLr : (L : ℝ) ≤ q (i + 1) := by
            exact_mod_cast (((le_max_right N L).trans (le_max_right 1 (max N L))).trans hSmall)
          have hStep := (div_lt_iff₀ hδ).mp (hL.trans_le hLr)
          have hJr : q (i + 1) ≤ r := Nat.ceil_le.mpr hbr
          obtain ⟨M, hDec, hCost⟩ := hPiece (p i) (p (i + 1)) ha hab hDouble' hN hColor
          have hC := hChain y (dist x y) (q i) (q (i + 1)) r M [] hJr hDec
          have hX : X (q (i + 1)) ≤ X (q i) + M + c₀ := by
            have hCast := (Nat.cast_le (α := ℝ)).2 hC
            push_cast at hCast
            dsimp only [X, c₀]
            linarith only [hCast]
          have hPrev := ih (by omega)
          rw [Finset.sum_range_succ]
          dsimp only [w]
          nlinarith only [hX, hPrev, hStep, hCost]
  have hreal : ∑ i ∈ Finset.range m, p (i + 1) ≤ 4 * (r : ℝ) :=
    fs2408_good_endpoint_sum p m r (Nat.cast_nonneg _) hp₁
      (fun i hi => ⟨by linarith only [(hp i hi).1], (hp i hi).2.1, (hp i hi).2.2.1⟩) hDouble
  have hCast : ∑ i ∈ Finset.range m, (q (i + 1) : ℝ) ≤ 8 * (r : ℝ) := by
    have h := Finset.sum_le_sum (s := Finset.range m) (fun i hi => show (q (i + 1) : ℝ) ≤
      2 * p (i + 1) from by
        have hi' := Finset.mem_range.mp hi
        have hpos : 1 ≤ p (i + 1) := (hp i hi').1.trans (hp i hi').2.1
        have h := Nat.ceil_lt_add_one (show 0 ≤ p (i + 1) by linarith only [hpos])
        change (q (i + 1) : ℝ) < p (i + 1) + 1 at h
        linarith only [hpos, h])
    rw [← Finset.mul_sum] at h
    linarith only [h, hreal]
  have hEnd : q m = r := by simp [q, hp₁]
  have hfinal := hSum m le_rfl
  rw [hEnd] at hfinal
  simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum] at hfinal
  have hQ' : (Q : ℝ) ≤ r := by exact_mod_cast hQr
  have hReserve := (div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp (hQ.trans_le hQ')
  have hδsum := mul_le_mul_of_nonneg_left hCast (show 0 ≤ 2 * δ by positivity)
  change X r ≤ _
  dsimp only [δ] at hδsum hfinal
  nlinarith only [hfinal, hReserve, hδsum]

end Kolmogorov.PointToSet
