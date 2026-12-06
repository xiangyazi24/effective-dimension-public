/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullTheorem16
import EffectiveDimension.Projections.FiedlerStullNormalLine
import EffectiveDimension.Projections.FiedlerStullProfileDeficit
import EffectiveDimension.Distance.ProfilePartitionFloor
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Projections.FiniteFibrePartition
import EffectiveDimension.Euclidean.ConditionalOutputSensitivity

/-!
# Fiedler–Stull, Theorem 10: the partition information with a direction slack

Fiedler and Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Section 3, Theorem 10.
The direction hypothesis of Theorem 10 is `K^A_{s,r}(e | x) ≥ s - W` for `s ≤ t`, with a free slack
`W` (printed: `W = ε r`). This module gives the information estimate for a bounded admissible chain
of the profile `K_{· + 1}`: the fibre information of the rounded pieces sums, by symmetry of
information, to the point information at precision one plus the slope-one cost of the chain,
plus `4 W` per piece and logarithmic terms. The estimate is uniform in the direction.
-/

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal Topology

/-- One rounded piece: the fibre information over `[⌊a⌋ + 1, ⌊b⌋ + 1]` is at
most the slope-`σ` cost of the real piece `[a, b]` of the profile `F = K_{·+1}/σ`,
plus the unit step `κ`, the colour and direction tolerance `δ`, and a
logarithm. Fiedler–Stull, Proposition 17 and Lemma 16. -/
private theorem tenPartition_piece (A : Set ℕ) (x : PlanePoint) {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (e : PlanePoint) (F : ℕ → ℝ) (t : ℕ) (a b κ δ : ℝ),
      ‖e‖ = 1 → (∀ n, σ * F n = finiteFibrePointCost A x (n + 1)) → Monotone F →
      0 ≤ a → a < b → Admissible (rinterpolate F) (t : ℝ) a b → ⌊a⌋₊ < ⌊b⌋₊ →
      σ * (F (⌊a⌋₊ + 1) - F ⌊a⌋₊) ≤ κ → κ + σ ≤ δ →
      (∀ u : ℕ, u ≤ ⌊b⌋₊ - ⌊a⌋₊ →
        σ * (u : ℝ) - δ ≤ finiteFibreConditionCost A e x u (⌊b⌋₊ + 1)) →
      (fibreConditionalComplexityNat A x e (⌊b⌋₊ + 1) (⌊a⌋₊ + 1) : ℝ) ≤
        sigmaCost σ (rinterpolate F) t a b + κ + 1 + (2 + 2 / σ) * δ +
          Z * finiteFibreAllowance (⌊b⌋₊ + 1) := by
  obtain ⟨Z₁, hZ₁, hDef⟩ := fiedlerStull_profile_deficit A x σ hσ
  obtain ⟨D₁, hD₁, h16⟩ := fiedlerStull2408_lemma16 A x
  refine ⟨Z₁ + D₁, add_nonneg hZ₁ hD₁, ?_⟩
  intro e F t a b κ δ he hF hFm ha hab hP hlt hstep hδ hdir
  set i := ⌊a⌋₊ with hi
  set j := ⌊b⌋₊ with hj
  set U := finiteFibreAllowance (j + 1) with hU
  have hU0 : 0 ≤ U := by
    have := finiteConditionedLog_one_le (j + 1)
    rw [hU]; unfold finiteFibreAllowance; linarith
  have hκ0 : 0 ≤ κ := by
    have h1 := hFm (Nat.le_succ i)
    have : 0 ≤ σ * (F (i + 1) - F i) := mul_nonneg hσ.le (by linarith)
    linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hw : 0 ≤ (2 + 2 / σ) * δ := mul_nonneg (by positivity) hδ0
  have hstep' : F (i + 1) - F i ≤ κ / σ := by
    rw [le_div_iff₀ hσ]; linarith
  have hcost0 := sigmaCost_nonneg (σ := σ) (f := rinterpolate F) (t := (t : ℝ)) hσ.le hab
  have hdir' : ∀ u : ℕ, u ≤ (j + 1) - (i + 1) →
      σ * (u : ℝ) - δ ≤ finiteFibreConditionCost A e x u (j + 1) := by
    intro u hu
    exact hdir u (by omega)
  have hFi0 : 0 ≤ F i := by
    have h := hF i
    have : 0 ≤ finiteFibrePointCost A x (i + 1) := by
      unfold finiteFibrePointCost; positivity
    nlinarith
  have hij : i ≤ j := hlt.le
  have hZU : 0 ≤ Z₁ * U := mul_nonneg hZ₁ hU0
  have hDU : 0 ≤ D₁ * U := mul_nonneg hD₁ hU0
  have hσκ : σ * (κ / σ) = κ := by field_simp
  -- reindex `k ∈ [i+1, j+1]` as `k' + 1`
  have hreix : ∀ (G : ℕ → Prop), (∀ k' : ℕ, i ≤ k' → k' ≤ j → G (k' + 1)) →
      ∀ k : ℕ, i + 1 ≤ k → k ≤ j + 1 → G k := by
    intro G hG k hk1 hk2
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact hG k' (by omega) (by omega)
  have hcast : ∀ k' : ℕ, k' ≤ j → (((j + 1) - (k' + 1) : ℕ) : ℝ) = (j : ℝ) - k' := by
    intro k' hk
    rw [Nat.add_sub_add_right, Nat.cast_sub hk]
  by_cases hT : Teal (rinterpolate F) a b
  · -- teal: compare with the endpoint `K_{j+1}`
    have hfl := floor_teal hFm ha hab hT hstep'
    have h0T : 0 ≤ σ * F j := by nlinarith [hFm hij]
    have hbd := hDef e (i + 1) (j + 1) (σ * F j) δ he (by omega) (by omega) h0T hδ0 hdir'
      (hreix _ (fun k' hk1 hk2 => by
        rw [hcast k' hk2, ← hF k']
        have := hfl k' hk1 hk2
        have : σ * (F j - j) ≤ σ * (F k' - k' + κ / σ + 1) :=
          mul_le_mul_of_nonneg_left this hσ.le
        nlinarith))
    rw [← hF j, sub_self, max_self] at hbd
    nlinarith
  · -- yellow, not teal
    have hY : Yellow (rinterpolate F) a b := hP.2.resolve_right hT
    rw [sigmaCost_of_not_teal hP hT]
    have hfl := floor_yellow hFm ha hab hY
    have hex := floor_excess hFm ha hab hstep'
    have hex0 : 0 ≤ excess (rinterpolate F) a b := le_max_right _ _
    set T := σ * (F i + (j - i)) with hTdef
    have hji : (0 : ℝ) ≤ (j : ℝ) - i := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    have hT0 : 0 ≤ T := by rw [hTdef]; positivity
    have hbd := hDef e (i + 1) (j + 1) T δ he (by omega) (by omega) hT0 hδ0 hdir'
      (hreix _ (fun k' hk1 hk2 => by
        rw [hcast k' hk2, ← hF k', hTdef]
        have := hfl k' hk1 hk2
        have : σ * (F i - i) ≤ σ * (F k' - k' + 1) :=
          mul_le_mul_of_nonneg_left this hσ.le
        nlinarith))
    rw [← hF j] at hbd
    have hmax : max 0 (σ * F j - T) ≤ σ * excess (rinterpolate F) a b + κ + σ := by
      apply max_le (by positivity)
      have : σ * ((F j - j) - (F i - i)) ≤ σ * (excess (rinterpolate F) a b + κ / σ + 1) :=
        mul_le_mul_of_nonneg_left hex hσ.le
      rw [hTdef]; nlinarith
    have h16' := h16 e (i + 1) (j + 1) he (by omega)
    have hlen : (((j + 1) - (i + 1) : ℕ) : ℝ) ≤ b - a + 1 := by
      rw [Nat.add_sub_add_right, Nat.cast_sub hij]
      have h1 : (j : ℝ) ≤ b := Nat.floor_le (ha.trans hab.le)
      have h2 : a < (i : ℝ) + 1 := Nat.lt_floor_add_one a
      linarith
    rcases le_total (σ * excess (rinterpolate F) a b) (b - a) with hm | hm
    · rw [min_eq_left hm]; nlinarith
    · rw [min_eq_right hm]; nlinarith

/-- Each floor-rounded admissible piece pays its slope-one cost, `4 W` for the direction slack,
and a uniform logarithmic allowance. The direction hypothesis is the finite-condition one of
Theorem 10, at precision `r`. -/
private theorem tenPartition_rounded_piece_cost (A : Set ℕ) (x : PlanePoint) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r t : ℕ) (W : ℝ) (e : PlanePoint) (F : ℕ → ℝ) (a b : ℝ),
      1 ≤ r → 0 ≤ W → ‖e‖ = 1 →
      (∀ n, 1 * F n = finiteFibrePointCost A x (n + 1)) → Monotone F →
      (∀ u : ℕ, u ≤ t → (u : ℝ) - W ≤ finiteFibreConditionCost A e x u r) →
      0 ≤ a → a < b → Admissible (rinterpolate F) (t : ℝ) a b →
      b ≤ ((r - 1 : ℕ) : ℝ) → ⌊a⌋₊ < ⌊b⌋₊ →
      (fibreConditionalComplexityNat A x e (⌊b⌋₊ + 1) (⌊a⌋₊ + 1) : ℝ) ≤
        sigmaCost 1 (rinterpolate F) t a b + 4 * W + B * Real.logb 2 ((r : ℝ) + 2) := by
  obtain ⟨Cg, hCg, hGrow⟩ := stullPrecisionGrowth_le A x
  obtain ⟨Z, hZ, hPiece⟩ := tenPartition_piece A x (σ := 1) one_pos le_rfl
  refine ⟨15 + 10 * Cg + 2 * Z, by positivity, ?_⟩
  intro r t W e F a b hr1 hW he hQ hFm hRand ha hab hP hbR hlt
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL1 : 1 ≤ L := finiteConditionedLog_one_le r
  have hlogle : ∀ k : ℕ, k ≤ r → Real.logb 2 ((k : ℝ) + 2) ≤ L := by
    intro k hk
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (k : ℝ) ≤ r := by exact_mod_cast hk
    linarith
  set κ := 2 + Cg * L + Cg with hκdef
  set δ := κ + 1 + W with hδdef
  have hκ0 : 0 ≤ κ := by positivity
  have hRfl : ⌊((r - 1 : ℕ) : ℝ)⌋₊ = r - 1 := Nat.floor_natCast _
  have hjR : ⌊b⌋₊ ≤ r - 1 := by rw [← hRfl]; exact Nat.floor_mono hbR
  have hjr : ⌊b⌋₊ + 1 ≤ r := by omega
  have hwid : ⌊b⌋₊ ≤ ⌊a⌋₊ + t := floor_width ha hP.1
  have hstep : 1 * (F (⌊a⌋₊ + 1) - F ⌊a⌋₊) ≤ κ := by
    rw [mul_sub, hQ, hQ]
    have hg := hGrow (⌊a⌋₊ + 1) (⌊a⌋₊ + 1 + 1) (Nat.le_succ _)
    have hlg := hlogle (⌊a⌋₊ + 1 + 1) (by omega)
    have := mul_le_mul_of_nonneg_left hlg hCg
    push_cast at hg this ⊢
    change finiteFibrePointCost A x (⌊a⌋₊ + 1 + 1) -
      finiteFibrePointCost A x (⌊a⌋₊ + 1) ≤ _ at hg
    rw [hκdef]
    nlinarith only [hg, this]
  have hδ : κ + 1 ≤ δ := by rw [hδdef]; linarith
  have hdir : ∀ u : ℕ, u ≤ ⌊b⌋₊ - ⌊a⌋₊ →
      1 * (u : ℝ) - δ ≤ finiteFibreConditionCost A e x u (⌊b⌋₊ + 1) := by
    intro u hu
    have hut : u ≤ t := by omega
    have h1 := hRand u hut
    have h2 := conditionalPrecisionComplexityNat_condition_antitone_general 2 2
      (by norm_num) (by norm_num) A e x u (⌊b⌋₊ + 1) r hjr
    have h2' : finiteFibreConditionCost A e x u r ≤
        finiteFibreConditionCost A e x u (⌊b⌋₊ + 1) := by exact_mod_cast h2
    rw [hδdef]
    linarith only [h1, h2', hκ0, hW]
  have hpc := hPiece e F t a b κ δ he hQ hFm ha hab hP hlt hstep hδ hdir
  have hal : finiteFibreAllowance (⌊b⌋₊ + 1) ≤ L + 1 := by
    have := hlogle (⌊b⌋₊ + 1) hjr
    show Real.logb 2 (((⌊b⌋₊ + 1 : ℕ) : ℝ) + 2) + 1 ≤ L + 1
    linarith
  have hZal := mul_le_mul_of_nonneg_left hal hZ
  have hκL : κ ≤ (2 + 2 * Cg) * L := by
    rw [hκdef]
    nlinarith only [hL1, mul_nonneg hCg (sub_nonneg.mpr hL1)]
  have hZL : Z * (L + 1) ≤ 2 * Z * L := by nlinarith only [hZ, hL1]
  have hfinal : κ + 1 + (2 + 2 / 1) * δ + Z * (L + 1) ≤ 4 * W + (15 + 10 * Cg + 2 * Z) * L := by
    rw [hδdef]
    nlinarith only [hκL, hZL, hL1, hCg, hZ]
  linarith only [hpc, hZal, hfinal]

/-- Symmetry of information over the floor-rounded chain. The direction slack is charged
`4 W` per piece of the original chain; the logarithmic charge is uniform in the direction. -/
theorem fiedlerStullTheoremTen_partitionInformation (A : Set ℕ) (x : PlanePoint) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r t n : ℕ) (W : ℝ) (e : PlanePoint) (Q : RealProfile),
      1 ≤ r → 0 ≤ W → ‖e‖ = 1 →
      (∀ j, 1 * Q.value j = finiteFibrePointCost A x (j + 1)) →
      (∀ u : ℕ, u ≤ t → (u : ℝ) - W ≤ finiteFibreConditionCost A e x u r) →
      ∀ p : Chain (Admissible (rinterpolate Q.value) (t : ℝ)) 0 ((r - 1 : ℕ) : ℝ) n,
        stullProjectionConditionalInformation A x e r ≤
          finiteFibrePointCost A x 1 + p.sum (sigmaCost 1 (rinterpolate Q.value) t) +
            4 * (n : ℝ) * W + ((n : ℝ) + 1) * B * Real.logb 2 ((r : ℝ) + 2) := by
  obtain ⟨Bp, hBp, hPiece⟩ := tenPartition_rounded_piece_cost A x
  obtain ⟨Cp, hCp, hPart⟩ := finiteFibre_partition_sum A
  refine ⟨Bp + 2 * Cp, by positivity, ?_⟩
  intro r t n W e Q hr1 hW he hQ hRand p
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL1 : 1 ≤ L := finiteConditionedLog_one_le r
  have hL0 : 0 ≤ L := by linarith only [hL1]
  have hE0 : 0 ≤ 4 * W + Bp * L := by
    have := mul_nonneg hBp hL0
    linarith only [this, hW]
  have hRfl : ⌊((r - 1 : ℕ) : ℝ)⌋₊ = r - 1 := Nat.floor_natCast _
  obtain ⟨m, hm, qc, hqc⟩ := Chain.roundFloor_weighted p.bounded le_rfl
    (fun a b => sigmaCost 1 (rinterpolate Q.value) t a b + (4 * W + Bp * L))
    (fun i j => (fibreConditionalComplexityNat A x e (j + 1) (i + 1) : ℝ))
    (fun a b _ hab _ => add_nonneg (sigmaCost_nonneg zero_le_one hab) hE0)
    (by
      intro a b ha hab hPb hlt
      have h := hPiece r t W e Q.value a b hr1 hW he hQ Q.mono hRand ha hab hPb.1 hPb.2 hlt
      linarith only [h])
  rw [Chain.sum_add_const, Chain.sum_bounded] at hqc
  have hpart := hPart x e r 1 m (fun i => qc.toFun i + 1) hr1
    (by simp only [NatChain.toFun_zero, Nat.floor_zero])
    (by simp only [NatChain.toFun_of_le qc m le_rfl, hRfl]; omega)
    (by
      intro i hi
      have h1 := (NatChain.toFun_pair qc i hi).1
      have h2 := (NatChain.le_toFun qc (i + 1)).2.trans hRfl.le
      constructor <;> omega)
  have hsum : ∑ i ∈ Finset.range m,
      (fibreConditionalComplexityNat A x e (qc.toFun (i + 1) + 1) (qc.toFun i + 1) : ℝ) =
      qc.sum (fun i j => (fibreConditionalComplexityNat A x e (j + 1) (i + 1) : ℝ)) :=
    NatChain.sum_toFun qc (fun i j => (fibreConditionalComplexityNat A x e (j + 1) (i + 1) : ℝ))
  rw [hsum] at hpart
  have hal : finiteFibreAllowance r = L + 1 := rfl
  rw [hal] at hpart
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnW : (n : ℝ) * (4 * W + Bp * L) ≤ 4 * (n : ℝ) * W + ((n : ℝ) + 1) * (Bp * L) := by
    have := mul_nonneg hBp hL0
    nlinarith only [this, hn0]
  have hCpm : Cp * ((m : ℝ) + 1) * (L + 1) ≤ Cp * ((n : ℝ) + 1) * (2 * L) := by
    have h1 : Cp * ((m : ℝ) + 1) ≤ Cp * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmn]) hCp
    have h2 : L + 1 ≤ 2 * L := by linarith only [hL1]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hsumBound : ((n : ℝ) + 1) * (Bp * L) + Cp * ((n : ℝ) + 1) * (2 * L) =
      ((n : ℝ) + 1) * (Bp + 2 * Cp) * L := by ring
  change _ ≤ finiteFibrePointCost A x 1 + p.sum (sigmaCost 1 (rinterpolate Q.value) t) +
    4 * (n : ℝ) * W + ((n : ℝ) + 1) * (Bp + 2 * Cp) * L
  linarith only [hpart, hqc, hnW, hCpm, hsumBound]

end Kolmogorov.PointToSet
