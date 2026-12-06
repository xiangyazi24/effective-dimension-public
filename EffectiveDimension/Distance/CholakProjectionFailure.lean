/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionTrueCentre
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.Distance.CholakDefinitions

/-!
# A failing projection program and the true row

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5, steps 1, 3 and 4.
If the half-information estimate (25) fails at precisions `s ≤ r`, a short
program relative to `O = A ⊕ e` maps the precision-`s` grid word of
`p = ⟨e, x⟩` to its precision-`r` grid word. Through the condition stencil,
this program admits the grid word of `x` into the true row. This file also
records the grid forms of the chain rule and of the retention hypothesis.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability InnerProductSpace RealInnerProductSpace

noncomputable section

theorem exists_program_eq (O : Set ℕ) (x y : BitString) :
    ∃ π : BitString, x ∈ optimalOraclePrefix O (π, y) ∧
      π.length = oraclePrefixComplexityNat O x y := by
  obtain ⟨π, hπ, hlen⟩ := exists_program_of_KP_ne_top (exists_optimalOraclePrefix_finite O x y)
  refine ⟨π, hπ, ?_⟩
  have h := oraclePrefixComplexity_coe O x y
  unfold oraclePrefixComplexity at h
  rw [← h] at hlen
  exact_mod_cast hlen

/-- The precision-`t` grid word of a scalar. -/
def pCode (p : ℝ) (t : ℕ) : BitString :=
  rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne p) t)

/-- The precision-`t` grid word of a planar point. -/
def xCode (x : PlanePoint) (t : ℕ) : BitString := vcode (realDyadicGrid x t)

theorem outValue_pCode (p : ℝ) (t : ℕ) : outValue (pCode p t) = realDyadicFloor p t := by
  simp only [outValue, pCode, rationalEuclideanVectorDecode_code]
  rfl

theorem gridCode_xCode (x : PlanePoint) {s r : ℕ} (h : s ≤ r) :
    gridCode (xCode x r) s = xCode x s := by
  unfold xCode
  rw [gridCode_vcode]
  exact congrArg vcode (rationalDyadicGrid_realDyadicGrid x h)

theorem xCode_XRel (A : Set ℕ) (x : PlanePoint) {a : BitString} {r s : ℕ} (hs : s ≤ r)
    (h0 : param a 0 = r) (h1 : param a 1 = s)
    (h3 : oracleComplexity A (xCode x r) ≤ param a 3)
    (h4 : oracleComplexity A (xCode x s) ≤ param a 4) : XRel A a (xCode x r) := by
  refine ⟨?_, h3, ?_⟩
  · rw [h0]; exact gridCode_xCode x le_rfl
  · rw [h1, gridCode_xCode x hs]; exact h4

/-! ## The condition stencil for the true centre -/

theorem term_bound {e v x g α β M : ℝ} (hev : |e - v| ≤ α) (hv : |v| ≤ 2) (hx : |x| ≤ M)
    (hxg : |x - g| ≤ β) : |e * x - v * g| ≤ α * M + 2 * β := by
  have hα : 0 ≤ α := (abs_nonneg _).trans hev
  have : e * x - v * g = (e - v) * x + v * (x - g) := by ring
  rw [this]
  calc |(e - v) * x + v * (x - g)| ≤ |(e - v) * x| + |v * (x - g)| := abs_add_le _ _
    _ = |e - v| * |x| + |v| * |x - g| := by rw [abs_mul, abs_mul]
    _ ≤ α * M + 2 * β :=
      add_le_add (mul_le_mul hev hx (abs_nonneg _) hα)
        (mul_le_mul hv hxg (abs_nonneg _) (by norm_num))

theorem inner_plane (e x : PlanePoint) : ⟪e, x⟫_ℝ = e 0 * x 0 + e 1 * x 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

theorem trueCentre_coord_le {e : PlanePoint} (he : ‖e‖ = 1) {r : ℕ} (hr : 1 ≤ r) (i : Fin 2) :
    |(trueCentre e r i : ℝ)| ≤ 2 := by
  have h1 := trueCentre_close e r i
  have h2 := unit_coord_le he i
  have hp : (2 : ℝ) ≤ 2 ^ r := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  have h3 : (2 : ℝ) / 2 ^ r ≤ 1 := by rw [div_le_one (by positivity)]; exact hp
  have := abs_sub_abs_le_abs_sub (trueCentre e r i : ℝ) (e i)
  linarith

/-- The scalar `⟨e, x⟩` is close to the scalar product of the true centre
with any grid floor of `x` at a coarser precision. -/
theorem proj_close {e : PlanePoint} (he : ‖e‖ = 1) (x : PlanePoint) (M : ℕ)
    (hM : ∀ i, |(x i : ℝ)| ≤ M) {r s : ℕ} (hr : 1 ≤ r) (hs : s ≤ r) :
    |⟪e, x⟫_ℝ - ((dot (trueCentre e r) (realDyadicGrid x s) : ℚ) : ℝ)| ≤
      (4 * M + 4) / 2 ^ s := by
  have hP : (2 : ℝ) ^ s ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hs
  have hb (i : Fin 2) : |(e i : ℝ) * x i - (trueCentre e r i : ℝ) * (realDyadicGrid x s i : ℚ)| ≤
      2 / 2 ^ s * M + 2 * (1 / 2 ^ s) := by
    refine term_bound ?_ (trueCentre_coord_le he hr i) (hM i) ?_
    · have h := (trueCentre_close e r i).le
      rw [abs_sub_comm] at h
      refine h.trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hP
    · obtain ⟨h1, h2⟩ := realDyadicFloor_error (x i) s
      rw [dyadicRadius_eq] at h2
      change |(x i : ℝ) - (realDyadicFloor (x i) s : ℚ)| ≤ _
      rw [abs_of_nonneg h1]
      exact h2.le
  rw [inner_plane]
  push_cast [dot]
  have : (e 0 : ℝ) * x 0 + e 1 * x 1 - ((trueCentre e r 0 : ℝ) * (realDyadicGrid x s 0 : ℚ) +
      (trueCentre e r 1 : ℝ) * (realDyadicGrid x s 1 : ℚ)) =
      ((e 0 : ℝ) * x 0 - (trueCentre e r 0 : ℝ) * (realDyadicGrid x s 0 : ℚ)) +
      ((e 1 : ℝ) * x 1 - (trueCentre e r 1 : ℝ) * (realDyadicGrid x s 1 : ℚ)) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  have h0 := hb 0
  have h1 := hb 1
  have : (4 * (M : ℝ) + 4) / 2 ^ s = 2 * (2 / 2 ^ s * M + 2 * (1 / 2 ^ s)) := by ring
  rw [this]
  linarith

theorem condCode_eq_pCode (p : ℝ) (v g : Q2) (s K₀ : ℕ)
    (hpy : |p - ((dot v (grid g s) : ℚ) : ℝ)| ≤ ((K₀ : ℝ) - 1) / (2 : ℝ) ^ s) :
    ∃ a : ℕ, a ≤ 2 * K₀ ∧ condCode s K₀ v g a = pCode p s := by
  obtain ⟨a, ha, hfl⟩ := floor_stencil p _ s K₀ hpy
  refine ⟨a, ha, ?_⟩
  unfold condCode pCode
  congr 1
  funext j
  show condValue s K₀ v g a = realDyadicFloor p s
  unfold condValue rationalDyadicFloor realDyadicFloor
  have hc : ⌊dot v (grid g s) * (2 : ℚ) ^ s⌋ = ⌊((dot v (grid g s) : ℚ) : ℝ) * 2 ^ s⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast; rfl
  rw [hc, hfl]
  push_cast
  ring

/-- The grid word of `x` lies in the true row of any parameters that allow
the failing program and the grid complexities of `x`. -/
theorem xCode_trueRow (A : Set ℕ) {e : PlanePoint} (he : ‖e‖ = 1) (x : PlanePoint) (M : ℕ)
    (hM : ∀ i, |(x i : ℝ)| ≤ M) {r s : ℕ} (hr : 1 ≤ r) (hs : s ≤ r) (π : BitString)
    (hπ : pCode ⟪e, x⟫_ℝ r ∈
      optimalOraclePrefix (oracleJoin A (pointOracle e)) (π, pCode ⟪e, x⟫_ℝ s))
    {a : BitString} (h0 : param a 0 = r) (h1 : param a 1 = s)
    (h3 : oracleComplexity A (xCode x r) ≤ param a 3)
    (h4 : oracleComplexity A (xCode x s) ≤ param a 4) (h5 : π.length ≤ param a 5) :
    TrueRowRel A (oracleJoin A (pointOracle e)) (trueCentre e) (4 * M + 5) (4 * M + 5) a
      (xCode x r) := by
  refine ⟨xCode_XRel A x hs h0 h1 h3 h4, ?_⟩
  rw [h0, h1]
  have hg : vdec (xCode x r) = realDyadicGrid x r := vdec_vcode _
  rw [hg]
  have hgs : grid (realDyadicGrid x r) s = realDyadicGrid x s :=
    rationalDyadicGrid_realDyadicGrid x hs
  have hK : ((4 * M + 5 : ℕ) : ℝ) - 1 = 4 * M + 4 := by push_cast; ring
  obtain ⟨i, hi, hcode⟩ := condCode_eq_pCode ⟪e, x⟫_ℝ (trueCentre e r) (realDyadicGrid x r) s
    (4 * M + 5) (by rw [hgs, hK]; exact proj_close he x M hM hr hs)
  refine ⟨i, π, ⟨hi, h5⟩, pCode ⟪e, x⟫_ℝ r, by rw [hcode]; exact hπ, ?_⟩
  rw [outValue_pCode]
  have hp := proj_close he x M hM hr (le_refl r)
  obtain ⟨f1, f2⟩ := realDyadicFloor_error ⟪e, x⟫_ℝ r
  rw [dyadicRadius_eq] at f2
  have hreal : |((realDyadicFloor ⟪e, x⟫_ℝ r : ℚ) : ℝ) -
      ((dot (trueCentre e r) (realDyadicGrid x r) : ℚ) : ℝ)| ≤
      (((4 * M + 5 : ℕ) : ℚ) / (2 : ℚ) ^ r : ℚ) := by
    push_cast
    have := abs_sub_le ((realDyadicFloor ⟪e, x⟫_ℝ r : ℚ) : ℝ) ⟪e, x⟫_ℝ
      ((dot (trueCentre e r) (realDyadicGrid x r) : ℚ) : ℝ)
    rw [abs_sub_comm ((realDyadicFloor ⟪e, x⟫_ℝ r : ℚ) : ℝ) ⟪e, x⟫_ℝ, abs_of_nonneg f1] at this
    have : (4 * (M : ℝ) + 5) / 2 ^ r = 1 / 2 ^ r + (4 * M + 4) / 2 ^ r := by ring
    linarith
  have := Rat.cast_le (K := ℝ).mp (by push_cast at hreal ⊢; exact hreal :
    ((|realDyadicFloor ⟪e, x⟫_ℝ r - dot (trueCentre e r) (realDyadicGrid x r)| : ℚ) : ℝ) ≤
      (((4 * M + 5 : ℕ) : ℚ) / (2 : ℚ) ^ r : ℚ))
  exact this

/-! ## Failure gives a short program -/

theorem failure_program (A : Set ℕ) (e x : PlanePoint) (ε : ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℕ, s ≤ r →
      ¬ MixedHalfAt A e x ⟪e, x⟫_ℝ ε r s →
      ∃ π : BitString, pCode ⟪e, x⟫_ℝ r ∈
          optimalOraclePrefix (oracleJoin A (pointOracle e)) (π, pCode ⟪e, x⟫_ℝ s) ∧
        (π.length : ℝ) ≤ (oraclePrefixComplexityNat A (xCode x r) (xCode x s) : ℝ) / 2 -
          (ε : ℝ) * r + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  set O := oracleJoin A (pointOracle e)
  obtain ⟨C₁, hC₁, h₁⟩ := conditionalGrid_mixed_equiv 1 1 (by decide) (by decide) O
  obtain ⟨C₂, hC₂, h₂⟩ := conditionalGrid_mixed_equiv 2 2 (by decide) (by decide) A
  refine ⟨C₁ + C₂, by positivity, fun r s hs hfail => ?_⟩
  set p := ⟪e, x⟫_ℝ
  obtain ⟨π, hπ, hlen⟩ := exists_program_eq O (pCode p r) (pCode p s)
  refine ⟨π, hπ, ?_⟩
  unfold MixedHalfAt at hfail
  rw [not_le] at hfail
  obtain ⟨-, a1⟩ := h₁ (euclideanOne p) (euclideanOne p) r s
  obtain ⟨b1, -⟩ := h₂ x x r s
  have hmax : ((max r s : ℕ) : ℝ) = r := by rw [max_eq_left hs]
  rw [hmax] at a1 b1
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hlenR : (π.length : ℝ) =
      (oraclePrefixComplexityNat O (pCode p r) (pCode p s) : ℝ) := by exact_mod_cast hlen
  change (oraclePrefixComplexityNat O (pCode p r) (pCode p s) : ℝ) ≤ _ at a1
  change _ ≤ (oraclePrefixComplexityNat A (xCode x r) (xCode x s) : ℝ) + _ + _ at b1
  have hm1 : 0 ≤ C₁ * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hC₁ hL
  have hm2 : 0 ≤ C₂ * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hC₂ hL
  rw [hlenR]
  nlinarith

/-! ## The chain rule on grid words -/

/-- The pair of a coarse floor and a fine grid word. -/
def coarsePair (p : BitString × ℕ) : BitString := pairCode (gridCode p.1 p.2) p.1

theorem coarsePair_computable : Computable coarsePair := by
  have hg : Computable (fun p : BitString × ℕ => gridCode p.1 p.2) :=
    gridCode_computable Computable.fst Computable.snd
  have h := pairCode_computable.comp (hg.pair (Computable.fst (α := BitString) (β := ℕ)))
  exact h.of_eq (fun _ => rfl)

theorem logb_linear_le {M t r : ℝ} (hM : 0 < M) (ht : 0 ≤ t) (htr : t ≤ r) :
    Real.logb 2 (M * (t + 2)) ≤ Real.logb 2 M + Real.logb 2 (r + 2) := by
  rw [← Real.logb_mul hM.ne' (by linarith)]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) hM.le)

theorem grid_chain (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℕ, s ≤ r →
      (oracleComplexity A (xCode x s) : ℝ) +
          (oraclePrefixComplexityNat A (xCode x r) (xCode x s) : ℝ) ≤
        (oracleComplexity A (xCode x r) : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c₁, hc₁⟩ := oracle_string_chain_quantitative A
  obtain ⟨c₂, hc₂⟩ := oracle_precision_parameter_finite_cost A
    (fun _ : Unit => coarsePair) (fun _ => coarsePair_computable)
  obtain ⟨M, hM, hlin⟩ := advisedGridCode_complexity_linear_at_point 2 (by decide) A x
  refine ⟨|c₁| + |c₂| + 2 * |Real.logb 2 M| + 4, by positivity, fun r s hs => ?_⟩
  have hch := (hc₁ (xCode x s) (xCode x r)).2
  have hpair := hc₂ () (xCode x r) s
  have hpe : coarsePair (xCode x r, s) = pairCode (xCode x s) (xCode x r) := by
    simp only [coarsePair, gridCode_xCode x hs]
  rw [hpe] at hpair
  have hKs : (oracleComplexity A (xCode x s) : ℝ) + 1 ≤ M * ((s : ℝ) + 2) := hlin [] s
  have hlog1 : Real.logb 2 ((oracleComplexity A (xCode x s) : ℝ) + 1) ≤
      Real.logb 2 M + Real.logb 2 ((r : ℝ) + 2) := by
    refine (Real.logb_le_logb_of_le (by norm_num) (by positivity) hKs).trans ?_
    exact logb_linear_le hM (Nat.cast_nonneg _) (by exact_mod_cast hs)
  have hlog2 : Real.logb 2 ((s : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have : (s : ℝ) ≤ r := by exact_mod_cast hs
    linarith
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have h1 := le_abs_self c₁
  have h2 := le_abs_self c₂
  have h3 := le_abs_self (Real.logb 2 M)
  nlinarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg (Real.logb 2 M)]

/-! ## Retention on grid words -/

theorem retention_grid (A : Set ℕ) (e x : PlanePoint) (δ : ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, RetainsPointAt A e x δ r →
      (oracleComplexity A (xCode x r) : ℝ) - (δ : ℝ) * r ≤
        (oracleComplexity (oracleJoin A (pointOracle e)) (xCode x r) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c₁, hc₁⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨c₂, hc₂⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv (oracleJoin A (pointOracle e)) 2
  refine ⟨|c₁| + |c₂|, by positivity, fun r hr => ?_⟩
  have a := (hc₁ x r).2
  have b := (hc₂ x r).1
  unfold RetainsPointAt at hr
  change (oracleComplexity A (xCode x r) : ℝ) ≤ _ at a
  change _ ≤ (oracleComplexity _ (xCode x r) : ℝ) + _ + _ at b
  have := le_abs_self c₁
  have := le_abs_self c₂
  linarith

end

end Kolmogorov.PointToSet.Cholak
