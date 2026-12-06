/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullProfileLemmas
import EffectiveDimension.Distance.StullPinnedLemma26
import EffectiveDimension.Projections.UniformBootstrapPremises

/-!
# Fiedler–Stull (arXiv:2309.11701), Lemmas 20 and 22

Reconstruction on short coloured intervals and summation over good
partitions using the conditional information of the pin direction.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- Lemma 20 with real endpoints, affine colours, and each information
precision rounded up. Each bound comes with a finite reconstruction cost. -/
theorem fiedlerStull2309_lemma20 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hdir : PinnedDistanceD3 A x y) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a → R ≤ ⌈b⌉₊ →
      (Yellow f a b → ∃ M : ℕ,
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (M : ENat) ∧
        (M : ℝ) ≤ (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) - (b - a) + (ε : ℝ) * b) ∧
      (Teal f a b → ∃ M : ℕ,
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (M : ENat) ∧ (M : ℝ) ≤ (ε : ℝ) * b) := by
  intro _ ε hε
  let η : ℚ := ε / 32
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have hηEq : (η : ℝ) = (ε : ℝ) / 32 := by
    dsimp only [η]
    push_cast
    rfl
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  have hF : Monotone F := pinnedDistancePrecisionProfile_monotone A y
  obtain ⟨R₂₃, h₂₃⟩ := stull_pinned_lemma23 A x y hxy η hη
  obtain ⟨R₂₄, h₂₄⟩ := stull_pinned_lemma24 A x y hxy η hη
  obtain ⟨Rdir, hDir⟩ := pinnedConditionC5_mixed_lower (pinnedOppositeRadialDirection_unit x y hxy)
    hdir ((η : ℝ) / 2) (by positivity)
  obtain ⟨c₀, h₀⟩ := stullThreePrecisionComplexity_diagonal_bounded B
  obtain ⟨L, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨U, hU, hUpper⟩ := precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨G, hG, hGRow⟩ := stullPrecisionGrowth_le A y
  let C : ℝ := G + U + |L| + c₀ + 4
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨Rlog, hLog⟩ := eventually_logarithmic_precision_bound C (η : ℝ) hη'
  refine ⟨max 2 (max (max R₂₃ R₂₄) (max Rdir Rlog)), ?_⟩
  intro a b ha hab hba hR
  let t := ⌈a⌉₊
  let r := ⌈b⌉₊
  have htr : t ≤ r := Nat.ceil_mono hab
  have ht : a ≤ (t : ℝ) := Nat.le_ceil a
  have ht' : (t : ℝ) < a + 1 := Nat.ceil_lt_add_one ha.le
  have hb : 0 ≤ b := ha.le.trans hab
  have hr : b ≤ (r : ℝ) := Nat.le_ceil b
  have hr' : (r : ℝ) < b + 1 := Nat.ceil_lt_add_one hb
  have hcap : r ≤ 2 * t := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith
  have h2r : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hrb : (r : ℝ) ≤ 2 * b := by linarith only [h2r, hr']
  let l := Real.logb 2 ((r : ℝ) + 2)
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) (by linarith only [h2r])
  have hbLog : C * (l + 1) ≤ (η : ℝ) * r := by
    have h := hLog r (by omega)
    change C * l + C ≤ _ at h
    linarith only [h]
  have hsmall : (c₀ : ℝ) + 1 ≤ (η : ℝ) * r := by
    have hCl := mul_nonneg hC hl
    dsimp only [C] at hbLog hCl
    linarith only [hbLog, hCl, hG, hU, abs_nonneg L]
  have hscale : 8 * (η : ℝ) * r ≤ (ε : ℝ) * b := by
    have hh := mul_le_mul_of_nonneg_left hrb (show 0 ≤ (η : ℝ) by positivity)
    rw [hηEq] at hh ⊢
    linarith only [hh, mul_nonneg (show (0 : ℝ) ≤ ε by exact_mod_cast hε.le) hb]
  have hscale' : (η : ℝ) * r ≤ (ε : ℝ) * b := by
    linarith only [hscale, mul_nonneg hη'.le (Nat.cast_nonneg (α := ℝ) r)]
  rcases Nat.eq_or_lt_of_le htr with heq | hlt
  · have hdiag : stullThreePrecisionComplexity B y (dist x y) r r t [] ≤ (c₀ : ENat) := by
      simpa only [heq] using h₀ y (dist x y) r r
    constructor
    · intro _
      refine ⟨c₀, hdiag, ?_⟩
      have hwidth : b - a ≤ 1 := by rw [heq] at ht'; linarith only [ht', hr]
      linarith only [hscale', hsmall, hwidth,
        Nat.cast_nonneg (α := ℝ) (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A y y r t)]
    · exact fun _ => ⟨c₀, hdiag, by linarith only [hsmall, hscale']⟩
  have haRound := fiedlerStull_ceil_profile_error F hF G hG hGRow ha.le htr
  have hbRound := fiedlerStull_ceil_profile_error F hF G hG hGRow hb (show ⌈b⌉₊ ≤ r from le_rfl)
  change F t - f a ≤ (G + 2) * (l + 1) at haRound
  change F r - f b ≤ (G + 2) * (l + 1) at hbRound
  have hpoint (s : ℕ) (hts : t ≤ s) (hsr : s ≤ r) :
      let v := min (s : ℝ) b
      v ∈ Set.Icc a b ∧ (s : ℝ) - 1 ≤ v ∧ f v ≤ F s ∧ b - v ≤ (r : ℝ) - s := by
    let v := min (s : ℝ) b
    have has : a ≤ (s : ℝ) := ht.trans (by exact_mod_cast hts)
    have hs_le : (s : ℝ) ≤ r := by exact_mod_cast hsr
    have hav : a ≤ v := le_min has hab
    refine ⟨⟨hav, min_le_right _ _⟩, le_min (by linarith) (by linarith), ?_, ?_⟩
    · rw [← rinterpolate_natCast F s]
      exact rinterpolate_monotoneOn hF (Set.mem_Ici.mpr (ha.le.trans hav))
        (Set.mem_Ici.mpr (Nat.cast_nonneg s)) (min_le_left _ _)
    · rcases le_total (s : ℝ) b with hs | hs
      · rw [min_eq_left hs]
        linarith only [hr]
      · rw [min_eq_right hs]
        linarith only [hs_le]
  have hI : ∀ s : ℕ, s ≤ r - t → (s : ℝ) - (η : ℝ) * r / 2 ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedOppositeRadialDirection x y) y s r : ℝ) := by
    intro s hs
    have h := hDir s r (hs.trans (Nat.sub_le _ _)) (by omega)
    linarith only [h]
  constructor
  · intro hy
    have hII : ∀ s : ℕ, t ≤ s → s ≤ r → (s : ℝ) - t - (η : ℝ) * r ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y s t : ℝ) := by
      intro s hts hsr
      obtain ⟨hvs, hstep, hfF, _⟩ := hpoint s hts hsr
      have hcolour := hy hvs
      change f a - a ≤ f (min (s : ℝ) b) - min (s : ℝ) b at hcolour
      have hchain := hL y s t
      change F s ≤ F t + _ + L at hchain
      have hcoef : G + 2 + |L| + 1 ≤ C := by
        dsimp only [C]
        linarith [Nat.cast_nonneg (α := ℝ) c₀]
      linarith only [hcolour, hstep, hfF, haRound, ht, hchain, hbLog, le_abs_self L,
        mul_le_mul_of_nonneg_right hcoef (show 0 ≤ l + 1 by positivity),
        mul_nonneg (add_nonneg (abs_nonneg L) zero_le_one) hl]
    have h := h₂₃ t r hlt hcap (by omega) hI hII
    refine ⟨_, h, ?_⟩
    have hnon : 0 ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r t : ℝ) -
          ((r : ℝ) - t) + 7 * (η : ℝ) * r := by
      linarith only [hII r htr le_rfl, mul_nonneg hη'.le (Nat.cast_nonneg (α := ℝ) r)]
    linarith only [Nat.floor_le hnon, hscale, hsmall, ht', hr, Nat.cast_nonneg (α := ℝ) c₀]
  · intro hteal
    have hII : ∀ s : ℕ, t ≤ s → s ≤ r →
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y r s : ℝ) ≤
          (r : ℝ) - s + (η : ℝ) * r := by
      intro s hts hsr
      obtain ⟨hvs, _, hfF, hgap⟩ := hpoint s hts hsr
      have hcolour := hteal hvs
      change f b - b ≤ f (min (s : ℝ) b) - min (s : ℝ) b at hcolour
      have hchain := hUpper r s hsr
      change F s + _ ≤ F r + U * l + U at hchain
      have hcoef : G + 2 + U ≤ C := by
        dsimp only [C]
        linarith [abs_nonneg L, Nat.cast_nonneg (α := ℝ) c₀]
      linarith only [hcolour, hfF, hgap, hchain, hbRound, hbLog,
        mul_le_mul_of_nonneg_right hcoef (show 0 ≤ l + 1 by positivity)]
    have h := h₂₄ t r hlt hcap (by omega) hI hII
    refine ⟨_, h, ?_⟩
    linarith only [Nat.floor_le (show 0 ≤ 7 * (η : ℝ) * r by positivity), hscale,
      mul_nonneg hη'.le (Nat.cast_nonneg (α := ℝ) r)]

/-- Two-step doubling controls the sum of the upper endpoints. -/
theorem fiedlerStull_good_endpoint_sum {k : ℕ} {a : ℕ → ℝ} (ha : 0 ≤ a 0)
    (hmono : Monotone a) (hG : ∀ i, i + 2 ≤ k → 2 * a i < a (i + 2)) :
    ∀ n ≤ k, (∑ i ∈ Finset.range n, a (i + 1)) ≤ 4 * a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith only [ha]
    | succ n =>
      cases n with
      | zero =>
        rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        linarith only [ha, hmono (show 0 ≤ 1 by omega)]
      | succ n =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h₀ := ih n (by omega) (by omega)
        have h₁ := hG n hn
        have h₂ := hmono (show n + 1 ≤ n + 1 + 1 by omega)
        linarith only [h₀, h₁, h₂]

open Classical in
/-- Lemma 22 for real-endpoint good partitions of `[1,r]`. Every information
precision is rounded up and the sum runs over the non-teal real intervals. -/
theorem fiedlerStull2309_lemma22 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hdir : PinnedDistanceD3 A x y) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ (r k : ℕ) (a : ℕ → ℝ), R ≤ r →
      a 0 = 1 → a k = r → Monotone a →
      (∀ i < k, Yellow f (a i) (a (i + 1)) ∨ Teal f (a i) (a (i + 1))) →
      (∀ i < k, a (i + 1) ≤ 2 * a i) →
      (∀ i, i + 2 ≤ k → 2 * a i < a (i + 2)) →
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ≤
        (ε : ℝ) * r +
          ∑ i ∈ (Finset.range k).filter (fun i => ¬ Teal f (a i) (a (i + 1))),
            ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y
              ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)) := by
  intro _ ε hε
  let B := oracleJoin A (pointOracle x)
  let δ : ℚ := ε / 16
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hδEq : (δ : ℝ) = (ε : ℝ) / 16 := by
    dsimp only [δ]
    push_cast
    rfl
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨R₀, h₀⟩ := fiedlerStull2309_lemma20 A x y hxy hdir δ hδ
  obtain ⟨c₀, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  let c := (oracleComplexity B [] : ℝ) + c₀
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (c / (δ : ℝ))
  let L := max 1 (max R₀ L₀)
  obtain ⟨D, hD⟩ := pinnedDistance_conditional_bounded_low_scales B y (dist x y) L
  obtain ⟨R, hR⟩ := exists_nat_gt (((D : ℝ) + L) / ((ε : ℝ) / 2))
  refine ⟨R, ?_⟩
  intro r k a hr hfirst hlast hmono hcol hG₂ hG₃
  let f := rinterpolate (pinnedDistancePrecisionProfile A y)
  let X (u : ℝ) := (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
    B y (euclideanOne (dist x y)) ⌈u⌉₊ r : ℝ)
  let bad (i : ℕ) := if Teal f (a i) (a (i + 1)) then 0 else
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y
      ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)
  let pay (i : ℕ) := bad i + 2 * (δ : ℝ) * a (i + 1)
  have ha₀ : 0 ≤ a 0 := by rw [hfirst]; norm_num
  have ha (i : ℕ) : 1 ≤ a i := hfirst ▸ hmono (Nat.zero_le i)
  have hlow (i : ℕ) : -(a (i + 1) - a i) ≤ pay i := by
    have hmono' := hmono (Nat.le_succ i)
    have hnon := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ'.le)
      (zero_le_one.trans (ha (i + 1)))
    dsimp only [pay, bad]
    split
    · linarith only [hmono', hnon]
    · linarith only [hnon, Nat.cast_nonneg (α := ℝ) (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) A y y ⌈a (i + 1)⌉₊ ⌈a i⌉₊)]
  have hfine (i : ℕ) (hi : i ≤ k) : ⌈a i⌉₊ ≤ r :=
    Nat.ceil_le.mpr (hlast ▸ hmono hi)
  have htel (i : ℕ) : a 0 - a i ≤ ∑ j ∈ Finset.range i, pay j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hlow i]
  have hcost (i : ℕ) (hi : i ≤ k) :
      X (a i) ≤ (D : ℝ) + L + ∑ j ∈ Finset.range i, pay j := by
    induction i with
    | zero =>
      have hsmall : X (a 0) ≤ D := by
        have hceil : ⌈a 0⌉₊ ≤ L := Nat.ceil_le.mpr (by rw [hfirst]; exact_mod_cast le_max_left 1 _)
        dsimp only [X]
        exact_mod_cast hD ⌈a 0⌉₊ r hceil
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      linarith only [hsmall, Nat.cast_nonneg (α := ℝ) L]
    | succ i ih =>
      have hik : i < k := by omega
      let b := a (i + 1)
      by_cases hsmall : b ≤ L
      · have hX : X b ≤ D := by
          dsimp only [X]
          exact_mod_cast hD ⌈b⌉₊ r (Nat.ceil_le.mpr hsmall)
        have hs := htel (i + 1)
        change a 0 - b ≤ _ at hs
        change X b ≤ _
        linarith only [hX, hs, hsmall, ha₀]
      have hLb : (L : ℝ) ≤ b := le_of_not_ge hsmall
      have hLceil : L ≤ ⌈b⌉₊ := by exact_mod_cast hLb.trans (Nat.le_ceil b)
      have hR₀ : R₀ ≤ ⌈b⌉₊ := ((le_max_left R₀ L₀).trans (le_max_right 1 _)).trans hLceil
      have hL₀b : (L₀ : ℝ) ≤ b := (by
        exact_mod_cast ((le_max_right R₀ L₀).trans (le_max_right 1 (max R₀ L₀))) :
          (L₀ : ℝ) ≤ (L : ℝ)).trans hLb
      have hcharge : c ≤ (δ : ℝ) * b := by
        have h := (div_lt_iff₀ hδ').mp (hL₀.trans_le hL₀b)
        linarith
      obtain ⟨hy, ht⟩ := h₀ (a i) b (by linarith [ha i]) (hmono (Nat.le_succ i)) (hG₂ i hik) hR₀
      have hlocal : ∃ M : ℕ, stullThreePrecisionComplexity B y (dist x y)
          ⌈b⌉₊ ⌈b⌉₊ ⌈a i⌉₊ [] ≤ (M : ENat) ∧ (M : ℝ) ≤ bad i + (δ : ℝ) * b := by
        by_cases hteal : Teal f (a i) (a (i + 1))
        · simpa only [bad, ite_eq_left hteal, zero_add] using ht hteal
        · simpa only [bad, ite_eq_right hteal] using hy ((hcol i hik).resolve_right hteal)
      obtain ⟨M, hM, hMcost⟩ := hlocal
      have hstep : X b ≤ X (a i) + M + c := by
        dsimp only [X, c]
        rw [← add_assoc]
        exact_mod_cast hChain y (dist x y) ⌈a i⌉₊ ⌈b⌉₊ r M [] (hfine (i + 1) hi) hM
      have hprev := ih hik.le
      rw [Finset.sum_range_succ]
      change X b ≤ (D : ℝ) + L + ((∑ j ∈ Finset.range i, pay j) + pay i)
      dsimp only [pay] at hprev ⊢
      linarith only [hstep, hprev, hMcost, hcharge]
  have hLast := hcost k le_rfl
  have hsum := fiedlerStull_good_endpoint_sum ha₀ hmono hG₃ k le_rfl
  rw [hlast] at hLast hsum
  have htarget : X (r : ℝ) =
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        B y (euclideanOne (dist x y)) r r : ℝ) := by simp only [X, Nat.ceil_natCast]
  rw [htarget] at hLast
  have hR' : (R : ℝ) ≤ r := by exact_mod_cast hr
  have hbase := (div_lt_iff₀ (show 0 < (ε : ℝ) / 2 by positivity)).mp (hR.trans_le hR')
  have hpaid : ∑ j ∈ Finset.range k, pay j =
      (∑ j ∈ Finset.range k, bad j) + 2 * (δ : ℝ) * ∑ j ∈ Finset.range k, a (j + 1) := by
    simp only [pay, Finset.sum_add_distrib, Finset.mul_sum]
  have hpaidBound := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * (δ : ℝ) by positivity)
  rw [hpaid] at hLast
  rw [hδEq] at hpaidBound hLast
  have hbad : (∑ i ∈ Finset.range k, bad i) =
      ∑ i ∈ (Finset.range k).filter (fun i => ¬ Teal f (a i) (a (i + 1))),
        ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y
          ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Teal f (a i) (a (i + 1)) <;> simp [bad, hi]
  rw [hbad] at hLast
  linarith only [hLast, hbase, hpaidBound]

end

end Kolmogorov.PointToSet
