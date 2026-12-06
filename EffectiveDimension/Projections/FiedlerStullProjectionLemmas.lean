/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullProfileLemmas
import EffectiveDimension.Projections.FiniteFibreQuantitative
import EffectiveDimension.Projections.StullPinnedLemma4
import EffectiveDimension.Projections.UniformDirectionalTeal

/-!
# Fiedler–Stull (arXiv:2309.11701), Proposition 17 and Lemma 18

Local reconstruction from independent finite projection, direction, and coarse
point conditions, and summation over admissible partitions.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators Computability
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- Quantitative real-endpoint interval reconstruction, in both joint-centre
and independent-centre forms. -/
private theorem projection_interval_bounds
    (A : Set ℕ) (x : PlanePoint) (C : ℕ) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A x)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (e : PlanePoint) (t r : ℝ), ‖e‖ = 1 → 0 < t → t ≤ r →
      (∀ u : ℝ, 0 ≤ u → u ≤ r - t → u - C * Real.logb 2 (r + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius ⌈u⌉₊) : ℝ)) →
      let cost := max (finiteFibreSeparateComplexityNat A x e ⌈r⌉₊ ⌈t⌉₊ : ℝ)
        (fibreConditionalComplexityNat A x e ⌈r⌉₊ ⌈t⌉₊ : ℝ)
      (Yellow f t r → cost ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x ⌈r⌉₊ ⌈t⌉₊ : ℝ) -
          (r - t) + K * finiteFibreAllowance ⌈r⌉₊) ∧
      (Teal f t r → cost ≤ K * finiteFibreAllowance ⌈r⌉₊) := by
  obtain ⟨Z, hZ, hColour⟩ := finiteFibre_colour_error_uniform A x 1 (by norm_num) le_rfl
  obtain ⟨D, E, hD, hE, hDirection⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales
      2 2 (by norm_num) (by norm_num) A x
  obtain ⟨L, hLower⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨U, hU, hUpper⟩ := precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A x
  obtain ⟨G, hG, hGrowth⟩ := stullPrecisionGrowth_le A x
  let F := pinnedDistancePrecisionProfile A x
  let f := rinterpolate F
  have hF : Monotone F := fun _ _ h => pinnedDistancePrecisionProfile_monotone A x h
  let B : ℝ := C + D + E + |L| + U + G + 3
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨Q, hQ, hJoint⟩ := finiteFibre_yellow_teal_log A x 1 B (by norm_num) hB
  let K : ℝ := 4 * B + Z + Q + 1
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro e a b he ha hab hrandom
  let t := ⌈a⌉₊
  let r := ⌈b⌉₊
  have ht : 1 ≤ t := by
    have h := (show 0 < a from ha).trans_le (Nat.le_ceil a)
    exact_mod_cast h
  have htr : t ≤ r := Nat.ceil_mono hab
  have hb : 0 ≤ b := ha.le.trans hab
  have ha₀ : a ≤ (t : ℝ) := Nat.le_ceil a
  have ha₁ : (t : ℝ) < a + 1 := Nat.ceil_lt_add_one ha.le
  have hb₀ : b ≤ (r : ℝ) := Nat.le_ceil b
  have hb₁ : (r : ℝ) < b + 1 := Nat.ceil_lt_add_one hb
  let l := Real.logb 2 ((r : ℝ) + 2)
  let err := B * (l + 1)
  have hl : 0 ≤ l := stullLocal_log_nonneg r
  have herr : 0 ≤ err := by dsimp only [err]; positivity
  have hdir' : ∀ u : ℕ, u ≤ r - t →
      (1 : ℝ) * (u : ℝ) - err ≤ finiteFibreConditionCost A e x u r := by
    intro u hu
    have hdir := hDirection e u r (hu.trans (Nat.sub_le _ _))
    let v := min (u : ℝ) (b - a)
    have hv₀ : 0 ≤ v := le_min (Nat.cast_nonneg _) (sub_nonneg.mpr hab)
    have hv₁ : v ≤ b - a := min_le_right _ _
    have hule : (u : ℝ) ≤ (r : ℝ) - t := by
      have h' : (u : ℝ) ≤ ((r - t : ℕ) : ℝ) := by exact_mod_cast hu
      rwa [Nat.cast_sub htr] at h'
    have huv : (u : ℝ) - 1 < v := by
      exact lt_min (by linarith) (by linarith only [hule, ha₀, hb₁])
    have hceil : ⌈v⌉₊ = u := by
      refine le_antisymm (Nat.ceil_le.mpr (min_le_left _ _)) ?_
      by_contra! h
      have h' : ((⌈v⌉₊ + 1 : ℕ) : ℝ) ≤ u := by exact_mod_cast h
      push_cast at h'
      linarith only [h', Nat.le_ceil v, huv]
    have hrand := hrandom v hv₀ hv₁
    rw [hceil] at hrand
    change _ ≤ finiteFibreConditionCost A e x u r + D * l + E at hdir
    have hlogb : Real.logb 2 (b + 2) ≤ l :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have hB₁ : (C : ℝ) + D ≤ B := by dsimp only [B]; linarith [abs_nonneg L]
    have hB₂ : E + 1 ≤ B := by
      dsimp only [B]
      linarith [abs_nonneg L, Nat.cast_nonneg (α := ℝ) C]
    dsimp only [err]
    rw [one_mul]
    linarith only [hdir, hrand, huv, mul_le_mul_of_nonneg_right hB₁ hl, hB₂,
      mul_le_mul_of_nonneg_left hlogb (Nat.cast_nonneg (α := ℝ) C)]
  have hcost := hColour e t r err he ht htr herr hdir'
  have hcost' := hJoint e t r he ht htr hdir'
  have hQb : 0 ≤ Q * (l + 1) := mul_nonneg hQ (by positivity)
  have hZb : 0 ≤ Z * (l + 1) := mul_nonneg hZ (by positivity)
  have hBb : 0 ≤ B * (l + 1) := herr
  have hstepA := fiedlerStull_ceil_profile_error F hF G hG hGrowth ha.le htr
  have hstepB := fiedlerStull_ceil_profile_error F hF G hG hGrowth hb (show ⌈b⌉₊ ≤ r from le_rfl)
  change F t - f a ≤ (G + 2) * (l + 1) at hstepA
  change F r - f b ≤ (G + 2) * (l + 1) at hstepB
  have hpoint (s : ℕ) (hts : t ≤ s) (hsr : s ≤ r) :
      let v := min (s : ℝ) b
      a ≤ v ∧ v ≤ b ∧ (s : ℝ) - 1 ≤ v ∧ f v ≤ F s := by
    let v := min (s : ℝ) b
    have has : a ≤ (s : ℝ) := ha₀.trans (by exact_mod_cast hts)
    have hs_le : (s : ℝ) ≤ r := by exact_mod_cast hsr
    have hav : a ≤ v := le_min has hab
    refine ⟨hav, min_le_right _ _, le_min (by linarith) (by linarith), ?_⟩
    rw [← rinterpolate_natCast F s]
    exact rinterpolate_monotoneOn hF (Set.mem_Ici.mpr (ha.le.trans hav))
      (Set.mem_Ici.mpr (Nat.cast_nonneg s)) (min_le_left _ _)
  constructor
  · intro hy
    have hY : ∀ s : ℕ, t ≤ s → s ≤ r →
        (1 : ℝ) * ((s - t : ℕ) : ℝ) - err ≤ finiteFibreConditionCost A x x s t := by
      intro s hts hsr
      let v := min (s : ℝ) b
      obtain ⟨hav, hvb, hvs, hvF⟩ := hpoint s hts hsr
      have hy' := hy (show v ∈ Set.Icc a b from ⟨hav, hvb⟩)
      change f a - a ≤ f v - v at hy'
      have hchain := hLower x s t
      change F s ≤ F t + finiteFibreConditionCost A x x s t + L at hchain
      have hBL : G + 2 + |L| + 1 ≤ B := by
        dsimp only [B]
        linarith [Nat.cast_nonneg (α := ℝ) C]
      have hL' := mul_nonneg (add_nonneg (abs_nonneg L) zero_le_one) hl
      rw [Nat.cast_sub hts, one_mul]
      dsimp only [err]
      linarith only [hy', hchain, hstepA, ha₀, hvs, hvF, hL', le_abs_self L,
        mul_le_mul_of_nonneg_right hBL (show 0 ≤ l + 1 by positivity)]
    have h := hcost.1 hY
    have hj := hcost'.1 hY
    rw [Nat.cast_sub htr, one_mul, div_one] at h
    rw [Nat.cast_sub htr, one_mul] at hj
    change _ ≤ (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x r t : ℝ) -
      ((r : ℝ) - t) + 4 * err + Z * finiteFibreAllowance r at h
    apply max_le
    · change _ ≤ _ - (b - a) + K * (l + 1)
      dsimp only [err, K] at h ⊢
      change _ ≤ _ - ((r : ℝ) - t) + 4 * (B * (l + 1)) + Z * (l + 1) at h
      linarith only [h, hQb, hl, ha₁, hb₀]
    · change _ ≤ _ - (b - a) + K * (l + 1)
      change _ ≤ _ - ((r : ℝ) - t) + Q * (l + 1) at hj
      dsimp only [K]
      linarith only [hj, hBb, hZb, hl, ha₁, hb₀]
  · intro ht'
    have hT : ∀ s : ℕ, t ≤ s → s ≤ r →
        finiteFibreConditionCost A x x r s ≤ (1 : ℝ) * ((r - s : ℕ) : ℝ) + err := by
      intro s hts hsr
      let v := min (s : ℝ) b
      obtain ⟨hav, hvb, _, hvF⟩ := hpoint s hts hsr
      have hteal := ht' (show v ∈ Set.Icc a b from ⟨hav, hvb⟩)
      change f b - b ≤ f v - v at hteal
      have hchain := hUpper r s hsr
      change F s + finiteFibreConditionCost A x x r s ≤ F r + U * l + U at hchain
      have hvs : b - v ≤ (r : ℝ) - s := by
        have hs_le : (s : ℝ) ≤ r := by exact_mod_cast hsr
        dsimp only [v]
        rcases le_total (s : ℝ) b with hs | hs
        · rw [min_eq_left hs]
          linarith only [hb₀]
        · rw [min_eq_right hs]
          linarith only [hs_le]
      have hBU : G + 2 + U ≤ B := by
        dsimp only [B]
        linarith [abs_nonneg L, Nat.cast_nonneg (α := ℝ) C]
      rw [Nat.cast_sub hsr, one_mul]
      dsimp only [err]
      linarith only [hchain, hteal, hvs, hvF, hstepB,
        mul_le_mul_of_nonneg_right hBU (show 0 ≤ l + 1 by positivity)]
    have h := hcost.2 hT
    have hj := hcost'.2 hT
    rw [div_one] at h
    apply max_le
    · change _ ≤ K * (l + 1)
      change _ ≤ 4 * (B * (l + 1)) + Z * (l + 1) at h
      dsimp only [K]
      linarith only [h, hQb, hl]
    · change _ ≤ K * (l + 1)
      change _ ≤ Q * (l + 1) at hj
      dsimp only [K]
      linarith only [hj, hBb, hZb, hl]

/-- Proposition 17, with positive real endpoints and each information
precision rounded up. The threshold is uniform in the unit direction and the
lower endpoint. -/
theorem fiedlerStull2309_proposition17
    (A : Set ℕ) (x : PlanePoint) (C : ℕ) (ε : ℚ) (hε : 0 < ε) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A x)
    ∃ R : ℕ, ∀ (e : PlanePoint) (t r : ℝ), ‖e‖ = 1 → 0 < t → t ≤ r → R ≤ ⌈r⌉₊ →
      (∀ u : ℝ, 0 ≤ u → u ≤ r - t → u - C * Real.logb 2 (r + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius ⌈u⌉₊) : ℝ)) →
      (Yellow f t r →
        (finiteFibreSeparateComplexityNat A x e ⌈r⌉₊ ⌈t⌉₊ : ℝ) ≤
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x ⌈r⌉₊ ⌈t⌉₊ : ℝ) -
          (r - t) + (ε : ℝ) * r) ∧
      (Teal f t r →
        (finiteFibreSeparateComplexityNat A x e ⌈r⌉₊ ⌈t⌉₊ : ℝ) ≤ (ε : ℝ) * r) := by
  obtain ⟨K, _hK, h⟩ := projection_interval_bounds A x C
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨N, hN⟩ := eventually_logarithmic_precision_bound K ((ε : ℝ) / 2) (by positivity)
  refine ⟨max 2 N, fun e a b he ha hab hR hdir => ?_⟩
  have hb : 0 ≤ b := ha.le.trans hab
  have hcap : (⌈b⌉₊ : ℝ) ≤ 2 * b := by
    have htwo : (2 : ℝ) ≤ (⌈b⌉₊ : ℝ) := by exact_mod_cast (le_of_max_le_left hR)
    linarith [Nat.ceil_lt_add_one hb]
  have hlog := hN ⌈b⌉₊ (le_of_max_le_right hR)
  have hle : K * finiteFibreAllowance ⌈b⌉₊ ≤ (ε : ℝ) * b := by
    change K * (Real.logb 2 ((⌈b⌉₊ : ℝ) + 2) + 1) ≤ _
    linarith only [hlog, mul_le_mul_of_nonneg_left hcap (show 0 ≤ (ε : ℝ) / 2 by positivity)]
  obtain ⟨hy, ht⟩ := h e a b he ha hab hdir
  constructor
  · intro hY
    linarith only [hy hY, hle, le_max_left
      (finiteFibreSeparateComplexityNat A x e ⌈b⌉₊ ⌈a⌉₊ : ℝ)
      (fibreConditionalComplexityNat A x e ⌈b⌉₊ ⌈a⌉₊ : ℝ)]
  · intro hT
    linarith only [ht hT, hle, le_max_left
      (finiteFibreSeparateComplexityNat A x e ⌈b⌉₊ ⌈a⌉₊ : ℝ)
      (fibreConditionalComplexityNat A x e ⌈b⌉₊ ⌈a⌉₊ : ℝ)]

open Classical in
/-- Lemma 18 for a real-endpoint admissible partition of `[1,r]`. The
direction condition and the bound `M` on the number of pieces suffice. -/
theorem fiedlerStull2309_lemma18
    (A : Set ℕ) (x : PlanePoint) (C M : ℕ) (ε : ℚ) (hε : 0 < ε) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A x)
    ∃ R : ℕ, ∀ (r t : ℕ) (e : PlanePoint) (k : ℕ) (a : ℕ → ℝ),
      R ≤ r → ‖e‖ = 1 → StullDirectionRandom A x C t e → k ≤ M →
      a 0 = 1 → a k = r → Monotone a →
      (∀ i < k, a (i + 1) - a i ≤ t ∧
        (Yellow f (a i) (a (i + 1)) ∨ Teal f (a i) (a (i + 1)))) →
      stullProjectionConditionalInformation A x e r ≤ (ε : ℝ) * r +
        ∑ i ∈ (Finset.range k).filter (fun i => ¬ Teal f (a i) (a (i + 1))),
          ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x
              ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)) := by
  obtain ⟨K, hK, hLocal⟩ := projection_interval_bounds A x C
  obtain ⟨G, hG, hCanonical⟩ := stullProjection_canonicalLocalInformation_le_fibre A
  obtain ⟨cCoarse, hCoarse⟩ := stullProjectionLocalGrid_conditionCoarsening A
  obtain ⟨cChain, hcChain, hChain⟩ := oracle_conditional_prefix_partition_le A
  obtain ⟨cGrid, hGrid⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv
    2 3 (by decide) (by decide) A
  obtain ⟨cIgnore, hIgnore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let S : ℝ := (oracleComplexity A (stullProjectionOutputCode x 1) : ℝ) + cIgnore
  let J := K + G + 4 + |cCoarse|
  let L := S + 8 + |cGrid| + (M : ℝ) * (J + cChain)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have _hL : 0 ≤ L := by dsimp only [L]; positivity
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound L (ε : ℝ) hε'
  refine ⟨R, ?_⟩
  intro r t e k a hr he hd hk hfirst hlast hmono hblocks
  let F := rinterpolate (pinnedDistancePrecisionProfile A x)
  let W (i : ℕ) := stullProjectionOutputCode x ⌈a i⌉₊
  let Y := stullProjectionConditionCode x e r
  let U := finiteFibreAllowance r
  let bad (i : ℕ) : ℝ := if Teal F (a i) (a (i + 1)) then 0 else
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x
      ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)
  have hU : 1 ≤ U := by
    dsimp only [U, finiteFibreAllowance, finiteConditionedLog]
    linarith only [stullLocal_log_nonneg r]
  have hpiece (i : ℕ) (hi : i < k) :
      (oraclePrefixComplexityNat A (W (i + 1)) (pairCode Y (W i)) : ℝ) ≤ bad i + J * U := by
    obtain ⟨hwidth, hcolour⟩ := hblocks i hi
    let b := a (i + 1)
    have ha : 1 ≤ a i := hfirst ▸ hmono (Nat.zero_le i)
    have hab : a i ≤ b := hmono (Nat.le_succ i)
    have hbr : b ≤ r := hlast ▸ hmono (show i + 1 ≤ k by omega)
    have hbr' : ⌈b⌉₊ ≤ r := Nat.ceil_le.mpr hbr
    have hlocal := hLocal e (a i) b he (by linarith) hab (by
      intro u hu hu'
      have hcut : ⌈u⌉₊ ≤ t := Nat.ceil_le.mpr (hu'.trans hwidth)
      have hlog : Real.logb 2 ((⌈u⌉₊ : ℝ) + 2) ≤ Real.logb 2 (b + 2) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        linarith only [Nat.ceil_lt_add_one hu, hu', ha]
      have hd' := hd ⌈u⌉₊ hcut
      linarith only [hd', Nat.le_ceil u,
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) C)])
    have hloc : (fibreConditionalComplexityNat A x e ⌈b⌉₊ ⌈a i⌉₊ : ℝ) ≤
        bad i + K * finiteFibreAllowance ⌈b⌉₊ := by
      have hMax := le_max_right (finiteFibreSeparateComplexityNat A x e ⌈b⌉₊ ⌈a i⌉₊ : ℝ)
        (fibreConditionalComplexityNat A x e ⌈b⌉₊ ⌈a i⌉₊ : ℝ)
      by_cases ht : Teal F (a i) b
      · rw [show bad i = 0 from ite_eq_left ht, zero_add]
        exact hMax.trans (hlocal.2 ht)
      · rw [show bad i = _ from ite_eq_right ht]
        exact hMax.trans (hlocal.1 (hcolour.resolve_right ht))
    have hc := hCanonical x e ⌈b⌉₊ ⌈a i⌉₊ (Nat.ceil_mono hab)
    have hco := hCoarse x e r ⌈a i⌉₊ ⌈b⌉₊ hbr'
    have hlog := stullLocal_log_mono ⌈b⌉₊ r hbr'
    have hlog' : finiteFibreAllowance ⌈b⌉₊ ≤ U := add_le_add hlog le_rfl
    have hG' : G * Real.logb 2 ((⌈b⌉₊ : ℝ) + 2) + G ≤ G * U := by
      have h := mul_le_mul_of_nonneg_left hlog' hG
      change G * (Real.logb 2 ((⌈b⌉₊ : ℝ) + 2) + 1) ≤ G * U at h
      linarith only [h]
    have hFour : 4 * Real.logb 2 ((r : ℝ) + 2) ≤ 4 * U := by
      change 4 * Real.logb 2 ((r : ℝ) + 2) ≤ 4 * (Real.logb 2 ((r : ℝ) + 2) + 1)
      linarith
    change _ ≤ bad i + J * U
    dsimp only [W, Y, J] at hco ⊢
    linarith only [hloc, hc, hco, mul_le_mul_of_nonneg_left hlog' hK,
      hG', hFour, le_abs_self cCoarse,
      mul_le_mul_of_nonneg_left hU (abs_nonneg cCoarse)]
  have hW₀ : W 0 = stullProjectionOutputCode x 1 := by simp [W, hfirst]
  have hWk : W k = stullProjectionOutputCode x r := by simp [W, hlast]
  have hstart : (oraclePrefixComplexityNat A (W 0) Y : ℝ) ≤ S := by
    rw [hW₀]
    change _ ≤ (oracleComplexity A (stullProjectionOutputCode x 1) : ℝ) + cIgnore
    exact_mod_cast hIgnore (stullProjectionOutputCode x 1) Y
  have hfinish : stullProjectionConditionalInformation A x e r ≤
      (oraclePrefixComplexityNat A (W k) Y : ℝ) + 8 * Real.logb 2 ((r : ℝ) + 2) + cGrid := by
    simpa only [hWk, Y, stullProjectionConditionalInformation,
      stullProjectionConditionCode, stullProjectionOutputCode] using
      (hGrid x (stullProjectionConditionPoint x e) r).1
  have hsum : (∑ i ∈ Finset.range k,
      (oraclePrefixComplexityNat A (W (i + 1)) (pairCode Y (W i)) : ℝ)) ≤
        (∑ i ∈ Finset.range k, bad i) + (k : ℝ) * (J * U) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.range k) (fun i hi => hpiece i (Finset.mem_range.mp hi))
  have hsumBad : (∑ i ∈ Finset.range k, bad i) =
      ∑ i ∈ (Finset.range k).filter (fun i => ¬ Teal F (a i) (a (i + 1))),
        ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x
          ⌈a (i + 1)⌉₊ ⌈a i⌉₊ : ℝ) - (a (i + 1) - a i)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Teal F (a i) (a (i + 1)) <;> simp [bad, hi]
  have hnk : (k : ℝ) ≤ M := by exact_mod_cast hk
  have hKU : (k : ℝ) * (J * U) ≤ (M : ℝ) * (J * U) :=
    mul_le_mul_of_nonneg_right hnk (mul_nonneg hJ (by linarith))
  have hC : (k : ℝ) * cChain ≤ (M : ℝ) * cChain := mul_le_mul_of_nonneg_right hnk hcChain
  have hE : S + 8 * Real.logb 2 ((r : ℝ) + 2) + cGrid +
      (M : ℝ) * (J * U) + (M : ℝ) * cChain ≤ L * U := by
    have hcoef : 0 ≤ S + |cGrid| + (M : ℝ) * cChain := by positivity
    have hMul := mul_le_mul_of_nonneg_left hU hcoef
    rw [mul_one] at hMul
    dsimp only [L, U, finiteFibreAllowance, finiteConditionedLog] at hMul ⊢
    linarith only [hMul, le_abs_self cGrid]
  have hlog : L * U ≤ (ε : ℝ) * r := by
    have h := hR r hr
    dsimp only [U, finiteFibreAllowance, finiteConditionedLog]
    linarith only [h]
  rw [hsumBad] at hsum
  linarith only [hfinish, hChain Y W k, hstart, hsum, hKU, hC, hE, hlog]

end

end Kolmogorov.PointToSet
