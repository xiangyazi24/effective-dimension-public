/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionFloor
import EffectiveDimension.Projections.FiniteFibrePartition
import EffectiveDimension.Projections.FiedlerStullNormalLine
import EffectiveDimension.Projections.UniformBootstrapPremises

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 18

A bounded admissible partition gives a sum of costs on the non-teal pieces.
The colors refer to the interpolated profile at the original endpoints.
The information quantities use the ceilings of those endpoints.
-/

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger
open scoped BigOperators

/-- The contribution from a non-teal piece, capped by its real length. -/
noncomputable def fiedlerStull2408PartitionCharge (A : Set ℕ) (x : PlanePoint)
    (σ : ℝ) (a b : ℝ) : ℝ := by
  classical
  let f := rinterpolate (pinnedDistancePrecisionProfile A x)
  exact if Teal (fun s => f s / σ) a b then 0
    else min (finiteFibreConditionCost A x x ⌈b⌉₊ ⌈a⌉₊ - σ * (b - a)) (b - a)

/-- Rounding a real precision up changes the interpolated complexity
profile by at most a logarithmic term. -/
theorem fiedlerStull2408_profile_ceil_error (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 ≤ a →
      let F := pinnedDistancePrecisionProfile A x
      0 ≤ F ⌈a⌉₊ - rinterpolate F a ∧
        F ⌈a⌉₊ - rinterpolate F a ≤ C * finiteFibreAllowance ⌈a⌉₊ := by
  obtain ⟨C, hC, hGrowth⟩ := stullPrecisionGrowth_le A x
  refine ⟨C + 2, by positivity, ?_⟩
  intro a ha
  let F := pinnedDistancePrecisionProfile A x
  have hmono := rinterpolate_monotoneOn (pinnedDistancePrecisionProfile_monotone A x)
  have h0 : 0 ≤ (⌊a⌋₊ : ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ (⌈a⌉₊ : ℝ) := Nat.cast_nonneg _
  have hfloor := hmono h0 ha (Nat.floor_le ha)
  have hceil := hmono ha h1 (Nat.le_ceil a)
  rw [rinterpolate_natCast] at hfloor hceil
  refine ⟨sub_nonneg.mpr hceil, ?_⟩
  have hfc : ⌊a⌋₊ ≤ ⌈a⌉₊ := Nat.floor_le_of_le (Nat.le_ceil a)
  have hcf : ⌈a⌉₊ ≤ ⌊a⌋₊ + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Nat.lt_floor_add_one a).le
  have hcf' : (⌈a⌉₊ : ℝ) ≤ (⌊a⌋₊ : ℝ) + 1 := by exact_mod_cast hcf
  have hG := hGrowth ⌊a⌋₊ ⌈a⌉₊ hfc
  have hLog : 0 ≤ finiteConditionedLog ⌈a⌉₊ := by
    linarith only [finiteConditionedLog_one_le ⌈a⌉₊]
  change F ⌈a⌉₊ - F ⌊a⌋₊ ≤ 2 * ((⌈a⌉₊ : ℝ) - (⌊a⌋₊ : ℝ)) +
    C * finiteConditionedLog ⌈a⌉₊ + C at hG
  change F ⌈a⌉₊ - rinterpolate F a ≤ (C + 2) * (finiteConditionedLog ⌈a⌉₊ + 1)
  nlinarith only [hG, hfloor, hcf', hLog]

private theorem fiedlerStull2408_projection_piece (A : Set ℕ) (x : PlanePoint)
    (σ C : ℝ) (hσ : 0 < σ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (e : PlanePoint) (t : ℕ) (a b : ℝ),
      ‖e‖ = 1 → 1 ≤ a → a ≤ b → b - a ≤ t →
      Admissible (fun s => rinterpolate (pinnedDistancePrecisionProfile A x) s / σ)
        (t : ℝ) a b →
      (∀ s : ℕ, s ≤ t → σ * (s : ℝ) - C * finiteConditionedLog s ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          e (dyadicRadius s) : ℝ)) →
      (fibreConditionalComplexityNat A x e ⌈b⌉₊ ⌈a⌉₊ : ℝ) ≤
        fiedlerStull2408PartitionCharge A x σ a b + D * finiteFibreAllowance ⌈b⌉₊ := by
  obtain ⟨P, hP, hRound⟩ := fiedlerStull2408_profile_ceil_error A x
  obtain ⟨L, hSelf⟩ := precisionComplexity_le_coarse_add_conditional 2 (by decide) A
  obtain ⟨U, hU, hUpper⟩ := finiteFibre_self_chain_lower A x
  obtain ⟨F, G, hF, hG, hTransfer⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales 2 2 (by decide) (by decide) A x
  let E := C + F + G + P + σ + |L| + U
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨D, hD, hColour⟩ := finiteFibre_yellow_teal_log A x σ E hσ hE
  obtain ⟨J, hJ, hNormal⟩ := fiedlerStull2408_lemma16 A x
  refine ⟨D + J + σ + 1, by positivity, ?_⟩
  intro e t a b he ha hab hlen hCol hDir
  let i := ⌈a⌉₊
  let j := ⌈b⌉₊
  let V := finiteFibreAllowance j
  let K := pinnedDistancePrecisionProfile A x
  let f := rinterpolate K
  let g : ℝ → ℝ := fun s => f s / σ
  have hi : 1 ≤ i := by
    have h := Nat.ceil_mono ha
    simpa only [Nat.ceil_one, i] using h
  have hij : i ≤ j := Nat.ceil_mono hab
  have ha0 : 0 ≤ a := by linarith
  have hb0 := ha0.trans hab
  have hai : a ≤ (i : ℝ) := Nat.le_ceil a
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hia : (i : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0
  have hjb : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0
  have hDiff : ((j - i : ℕ) : ℝ) < b - a + 1 := by rw [Nat.cast_sub hij]; linarith
  have hDiff' : b - a ≤ ((j - i : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hij]; linarith
  have hSpan : j - i ≤ t := by
    have hR : ((j - i : ℕ) : ℝ) < (t : ℝ) + 1 := by linarith
    have hN : j - i < t + 1 := by exact_mod_cast hR
    omega
  have hV : V = finiteConditionedLog j + 1 := rfl
  have hlog : 0 ≤ finiteConditionedLog j := by linarith only [finiteConditionedLog_one_le j]
  have hVone : 1 ≤ V := by rw [hV]; linarith only [hlog]
  have hVnonneg : 0 ≤ V := by linarith only [hVone]
  have hEL (v : ℝ) (hv : v ≤ E) : v * V ≤ E * V :=
    mul_le_mul_of_nonneg_right hv hVnonneg
  have hRa := (hRound a ha0).2
  have hRb := (hRound b hb0).2
  change K i - f a ≤ P * finiteFibreAllowance i at hRa
  change K j - f b ≤ P * V at hRb
  have hRa' : K i - f a ≤ P * V := hRa.trans (mul_le_mul_of_nonneg_left
    (add_le_add (stullLocal_log_mono i j hij) (le_rfl (a := (1 : ℝ)))) hP)
  have hmono := rinterpolate_monotoneOn (pinnedDistancePrecisionProfile_monotone A x)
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
  have hDir' (s : ℕ) (hs : s ≤ j - i) :
      σ * (s : ℝ) - E * V ≤ finiteFibreConditionCost A e x s j := by
    have hsj := hs.trans (Nat.sub_le j i)
    have hBase := hDir s (hs.trans hSpan)
    have hFin := hTransfer e s j hsj
    change _ ≤ finiteFibreConditionCost A e x s j + F * finiteConditionedLog j + G at hFin
    have hCl : C * finiteConditionedLog s ≤ C * finiteConditionedLog j :=
      mul_le_mul_of_nonneg_left (stullLocal_log_mono s j hsj) hC
    have hBudget := hEL (C + F + G) (by
      dsimp only [E]
      linarith only [hP, hσ, abs_nonneg L, hU])
    have hExtra : 0 ≤ C + F + G * finiteConditionedLog j := by positivity
    have hCombined : C * finiteConditionedLog s + F * finiteConditionedLog j + G ≤
        (C + F + G) * V := by
      rw [hV]
      nlinarith only [hCl, hExtra]
    linarith only [hBase, hFin, hCombined, hBudget]
  obtain ⟨hY, hT⟩ := hColour e i j he hi hij hDir'
  classical
  have hD₀ := mul_nonneg hD hVnonneg
  have hJ₀ := mul_nonneg hJ hVnonneg
  have hσ₀ := mul_nonneg hσ.le hVnonneg
  change (fibreConditionalComplexityNat A x e j i : ℝ) ≤
    fiedlerStull2408PartitionCharge A x σ a b + (D + J + σ + 1) * V
  by_cases ht : Teal g a b
  · have hLocal := hT (fun s his hsj => by
      have hsi : (i : ℝ) ≤ s := by exact_mod_cast his
      have hsJ : (s : ℝ) ≤ j := by exact_mod_cast hsj
      have hSlope := ht (show min (s : ℝ) b ∈ Icc a b from
        ⟨le_min (hai.trans hsi) hab, min_le_right _ _⟩)
      change g b - b ≤ g (min (s : ℝ) b) - min (s : ℝ) b at hSlope
      rw [hgEq, hgEq] at hSlope
      have hSlope' := (div_le_div_iff_of_pos_right hσ).mp hSlope
      have hLen : b - min (s : ℝ) b ≤ (j : ℝ) - s := by
        rcases le_total (s : ℝ) b with h | h
        · rw [min_eq_left h]; linarith only [hbj]
        · rw [min_eq_right h]; linarith only [hsJ]
      have hLen' := mul_le_mul_of_nonneg_left hLen hσ.le
      have hInfo := hUpper s j hsj
      change K s + finiteFibreConditionCost A x x j s ≤ K j + U * V at hInfo
      have hBudget := hEL (P + U) (by
        dsimp only [E]
        linarith only [hC, hF, hG, hσ, abs_nonneg L])
      rw [Nat.cast_sub hsj]
      nlinarith only [hSlope', hLen', hfmin s, hRb, hInfo, hBudget])
    have hTag : fiedlerStull2408PartitionCharge A x σ a b =
      (if Teal g a b then 0 else
        min (finiteFibreConditionCost A x x j i - σ * (b - a)) (b - a)) := rfl
    rw [hTag, ite_eq_left ht, zero_add]
    nlinarith only [hLocal, hJ₀, hσ₀, hVnonneg]
  · have hy : Yellow g a b := hCol.2.resolve_right ht
    have hLocal := hY (fun s his hsj => by
      have hsi : (i : ℝ) ≤ s := by exact_mod_cast his
      have hsJ : (s : ℝ) ≤ j := by exact_mod_cast hsj
      have hSlope := hy (show min (s : ℝ) b ∈ Icc a b from
        ⟨le_min (hai.trans hsi) hab, min_le_right _ _⟩)
      change g a - a ≤ g (min (s : ℝ) b) - min (s : ℝ) b at hSlope
      rw [hgEq, hgEq] at hSlope
      have hSlope' := (div_le_div_iff_of_pos_right hσ).mp hSlope
      have hLen : (s : ℝ) - i ≤ min (s : ℝ) b - a + 1 := by
        rcases le_total (s : ℝ) b with h | h
        · rw [min_eq_left h]; linarith only [hai]
        · rw [min_eq_right h]; linarith only [hai, hsJ, hjb]
      have hLen' := mul_le_mul_of_nonneg_left hLen hσ.le
      have hInfo := hSelf x s i
      change K s ≤ K i + finiteFibreConditionCost A x x s i + L at hInfo
      have hBudget := hEL (P + σ + |L|) (by
        dsimp only [E]
        linarith only [hC, hF, hG, hU])
      have hConst : σ + |L| ≤ (σ + |L|) * V := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hVone (by positivity : 0 ≤ σ + |L|)
      rw [Nat.cast_sub his]
      change σ * ((s : ℝ) - i) - E * V ≤ _
      nlinarith only [hSlope', hLen', hfmin s, hRa', hInfo, hBudget, hConst, le_abs_self L])
    have hTag : fiedlerStull2408PartitionCharge A x σ a b =
        min (finiteFibreConditionCost A x x j i - σ * (b - a)) (b - a) := ite_eq_right ht
    rw [hTag, min_def]
    have hNormals := hNormal e i j he hij
    have hσDiff := mul_le_mul_of_nonneg_left hDiff' hσ.le
    have hσPay : σ ≤ σ * V := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hVone hσ.le
    split <;> nlinarith only [hLocal, hNormals, hDiff, hσDiff, hσPay, hD₀, hJ₀, hVone, hVnonneg, hσ₀]

/-- Lemma 18 (lines 546–564) for a real admissible partition of
`[1,r]`. Its bound on the number of pieces can be any fixed natural
number. A lower dimension hypothesis is unnecessary for this summation. -/
theorem fiedlerStull2408_lemma18
    (A : Set ℕ) (x : PlanePoint) (σ C ε : ℝ) (M : ℕ)
    (hσ : 0 < σ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (e : PlanePoint) (t r m : ℕ) (p : ℕ → ℝ),
      ‖e‖ = 1 → 1 ≤ r → R ≤ r → m ≤ M → p 0 = 1 → p m = r →
      (∀ s : ℕ, s ≤ t → σ * (s : ℝ) - C * Real.logb 2 ((s : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          e (dyadicRadius s) : ℝ)) →
      (∀ i < m, 1 ≤ p i ∧ p i ≤ p (i + 1) ∧ p (i + 1) ≤ (r : ℝ) ∧
        Admissible (fun s => rinterpolate (pinnedDistancePrecisionProfile A x) s / σ)
          (t : ℝ) (p i) (p (i + 1))) →
      stullProjectionConditionalInformation A x e r ≤
        (∑ i ∈ Finset.range m, fiedlerStull2408PartitionCharge A x σ (p i) (p (i + 1))) + ε * r := by
  obtain ⟨D, hD, hPiece⟩ := fiedlerStull2408_projection_piece A x σ C hσ hC
  obtain ⟨H, hH, hChain⟩ := finiteFibre_partition_sum A
  let Z := finiteFibrePointCost A x 1 + (M : ℝ) * D + H * ((M : ℝ) + 1)
  have _hZ : 0 ≤ Z := by dsimp only [Z, finiteFibrePointCost]; positivity
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound Z ε hε
  refine ⟨R, ?_⟩
  intro e t r m p he hr hRr hm hp₀ hp₁ hDir hp
  let q : ℕ → ℕ := fun i => ⌈p i⌉₊
  have hq₀ : q 0 = 1 := by simp [q, hp₀]
  have hq₁ : q m = r := by simp [q, hp₁]
  have hq (i : ℕ) (hi : i < m) : q i ≤ q (i + 1) ∧ q (i + 1) ≤ r :=
    ⟨Nat.ceil_mono (hp i hi).2.1, Nat.ceil_le.mpr (hp i hi).2.2.1⟩
  have hTerms (i : ℕ) (hi : i < m) :
      (fibreConditionalComplexityNat A x e (q (i + 1)) (q i) : ℝ) ≤
        fiedlerStull2408PartitionCharge A x σ (p i) (p (i + 1)) + D * finiteFibreAllowance r := by
    obtain ⟨ha, hab, _, hAdmissible⟩ := hp i hi
    have h := hPiece e t (p i) (p (i + 1)) he ha hab hAdmissible.1 hAdmissible hDir
    have hL := mul_le_mul_of_nonneg_left
      (add_le_add (stullLocal_log_mono (q (i + 1)) r (hq i hi).2) (le_rfl (a := (1 : ℝ)))) hD
    exact h.trans (add_le_add le_rfl hL)
  have hSum :=
    Finset.sum_le_sum (s := Finset.range m) fun i hi => hTerms i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib] at hSum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSum
  have hGlobal := hChain x e r 1 m q hr hq₀ hq₁ hq
  have hMr : (m : ℝ) ≤ M := by exact_mod_cast hm
  have hAllow : 1 ≤ finiteFibreAllowance r := by
    change 1 ≤ finiteConditionedLog r + 1
    linarith only [finiteConditionedLog_one_le r]
  have hAllow0 : 0 ≤ finiteFibreAllowance r := by linarith only [hAllow]
  have hBase : finiteFibrePointCost A x 1 ≤ finiteFibrePointCost A x 1 * finiteFibreAllowance r := by
    have h : 0 ≤ finiteFibrePointCost A x 1 := by unfold finiteFibrePointCost; positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hAllow h
  have hM₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMr hD) hAllow0
  have hM₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hMr (le_rfl (a := (1 : ℝ)))) hH) hAllow0
  have hb := hR r hRr
  change Z * finiteConditionedLog r + Z ≤ ε * (r : ℝ) at hb
  have hBudget : Z * finiteFibreAllowance r ≤ ε * (r : ℝ) := by
    change Z * (finiteConditionedLog r + 1) ≤ _
    rwa [mul_add, mul_one]
  dsimp only [Z] at hBudget
  nlinarith only [hSum, hGlobal, hBase, hM₁, hM₂, hBudget]

end Kolmogorov.PointToSet
