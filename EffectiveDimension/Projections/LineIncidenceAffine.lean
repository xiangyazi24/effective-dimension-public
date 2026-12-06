/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidenceGrid
import EffectiveDimension.Distance.CholakDistanceRationalObjects

/-!
# Grid codes under coordinatewise affine maps

A map `z ↦ (α₀ z₀ + β₀, α₁ z₁ + β₁)` with rational coefficients moves a
dyadic grid code at precision `s` to within a bounded number of cells of
the grid code of the image at precision `r`, provided `|αⱼ| 2^r ≤ M 2^s`.
Since the candidate cells are enumerated by `2M+1` offsets per coordinate,
the grid code of the image is computable from the grid code of the point,
the target precision and two short offsets. Both the complexity of the
image and complexities conditioned on the point therefore transfer at
cost `O(log r)`.

These are the normalization maps for Theorem 3.7 of Csörnyei–Stull: a
point and a line through it are moved into the unit square by
translations, a reflection and power-of-two scalings.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- A coordinatewise affine map of the plane with rational coefficients. -/
noncomputable def coordAffine (α β : Fin 2 → ℚ) (z : PlanePoint) : PlanePoint :=
  WithLp.toLp 2 (fun j => (α j : ℝ) * z j + (β j : ℝ))

@[simp] theorem coordAffine_apply (α β : Fin 2 → ℚ) (z : PlanePoint) (j : Fin 2) :
    coordAffine α β z j = (α j : ℝ) * z j + (β j : ℝ) := rfl

private theorem computable_intCastRat : Computable (fun z : ℤ => (z : ℚ)) :=
  computable_of_num_den (N := fun z : ℤ => z) (D := fun _ => 1) Computable.id
    (Computable.const 1) (fun _ => one_pos) (fun z => by simp)

/-- The candidate decoder: target precision `r` and offsets `i₀, i₁` are packed
as `Nat.pair r (Nat.pair i₀ i₁)`. -/
def affineGridDecoder (α β : Fin 2 → ℚ) (M : ℕ) (p : BitString × ℕ) : BitString :=
  rationalEuclideanVectorCode 2 (fun j =>
    ((⌊(α j * rationalEuclideanVectorDecode 2 p.1 j + β j) * ((2 ^ p.2.unpair.1 : ℕ) : ℚ)⌋ : ℚ)
      + ((if j = 0 then p.2.unpair.2.unpair.1 else p.2.unpair.2.unpair.2 : ℕ) : ℚ)
      - (M : ℚ)) * (((2 ^ p.2.unpair.1 : ℕ) : ℚ))⁻¹)

theorem affineGridDecoder_computable (α β : Fin 2 → ℚ) (M : ℕ) :
    Computable (affineGridDecoder α β M) := by
  have hr : Computable (fun p : BitString × ℕ => p.2.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd
  have hpow : Computable (fun p : BitString × ℕ => ((2 ^ p.2.unpair.1 : ℕ) : ℚ)) :=
    computable_nat_to_rat.comp (comp_pow.comp hr)
  have hvec : Computable (fun p : BitString × ℕ => fun j : Fin 2 =>
      ((⌊(α j * rationalEuclideanVectorDecode 2 p.1 j + β j) * ((2 ^ p.2.unpair.1 : ℕ) : ℚ)⌋ : ℚ)
        + ((if j = 0 then p.2.unpair.2.unpair.1 else p.2.unpair.2.unpair.2 : ℕ) : ℚ)
        - (M : ℚ)) * (((2 ^ p.2.unpair.1 : ℕ) : ℚ))⁻¹) := by
    apply computable_rational_coordinates
    intro j
    have hq : Computable (fun p : BitString × ℕ => rationalEuclideanVectorDecode 2 p.1 j) :=
      Computable.fin_app.comp ((rationalEuclideanVectorDecode_computable 2).comp
        Computable.fst) (Computable.const j)
    have haff : Computable (fun p : BitString × ℕ =>
        α j * rationalEuclideanVectorDecode 2 p.1 j + β j) :=
      computable₂_ratAdd.comp (computable₂_ratMul.comp (Computable.const _) hq)
        (Computable.const _)
    have hfl : Computable (fun p : BitString × ℕ =>
        ((⌊(α j * rationalEuclideanVectorDecode 2 p.1 j + β j) *
          ((2 ^ p.2.unpair.1 : ℕ) : ℚ)⌋ : ℤ) : ℚ)) :=
      computable_intCastRat.comp (Cholak.computable_ratFloor.comp
        (computable₂_ratMul.comp haff hpow))
    have hoff : Computable (fun p : BitString × ℕ =>
        ((if j = 0 then p.2.unpair.2.unpair.1 else p.2.unpair.2.unpair.2 : ℕ) : ℚ)) := by
      have h2 : Computable (fun p : BitString × ℕ => p.2.unpair.2) :=
        (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd
      by_cases hj : j = 0
      · exact (computable_nat_to_rat.comp
          ((Primrec.fst.comp Primrec.unpair).to_comp.comp h2)).of_eq (fun p => by simp [hj])
      · exact (computable_nat_to_rat.comp
          ((Primrec.snd.comp Primrec.unpair).to_comp.comp h2)).of_eq (fun p => by simp [hj])
    have hinv : Computable (fun p : BitString × ℕ => (((2 ^ p.2.unpair.1 : ℕ) : ℚ))⁻¹) :=
      Cholak.computable_ratInv.comp hpow
    exact computable₂_ratMul.comp
      (computable₂_ratSub.comp (computable₂_ratAdd.comp hfl hoff) (Computable.const _)) hinv
  exact (rationalEuclideanVectorCode_computable 2).comp hvec

private theorem floor_sub_floor_mem {X Y : ℝ} {M : ℕ} (h : |X - Y| ≤ M) :
    -(M:ℤ) ≤ ⌊X⌋ - ⌊Y⌋ ∧ ⌊X⌋ - ⌊Y⌋ ≤ M := by
  have h1 := Int.floor_le X
  have h2 := Int.lt_floor_add_one X
  have h3 := Int.floor_le Y
  have h4 := Int.lt_floor_add_one Y
  have h5 := abs_le.mp h
  constructor
  · have : (-(M:ℤ):ℝ) - 1 < ((⌊X⌋ - ⌊Y⌋ : ℤ):ℝ) := by push_cast; linarith
    have : -(M:ℤ) - 1 < ⌊X⌋ - ⌊Y⌋ := by exact_mod_cast this
    omega
  · have : ((⌊X⌋ - ⌊Y⌋ : ℤ):ℝ) < (M:ℤ) + 1 := by push_cast; linarith
    have : ⌊X⌋ - ⌊Y⌋ < (M:ℤ) + 1 := by exact_mod_cast this
    omega

/-- The decoder recovers the grid code of the image from the grid code of the
point at precision `s`, for suitable offsets at most `2M`. -/
theorem affineGridDecoder_spec (α β : Fin 2 → ℚ) (M : ℕ) (z : PlanePoint) (s r : ℕ)
    (hα : ∀ j, |(α j : ℝ)| * (2:ℝ)^r ≤ M * (2:ℝ)^s) :
    ∃ i₀ i₁ : ℕ, i₀ ≤ 2*M ∧ i₁ ≤ 2*M ∧
      affineGridDecoder α β M (planeGridCode z s, Nat.pair r (Nat.pair i₀ i₁)) =
        planeGridCode (coordAffine α β z) r := by
  set q := realDyadicGrid z s with hq
  have hdec : rationalEuclideanVectorDecode 2 (planeGridCode z s) = q := by
    rw [planeGridCode, rationalEuclideanVectorDecode_code]
  -- the floors
  let X : Fin 2 → ℝ := fun j => ((α j : ℝ) * z j + β j) * (2:ℝ)^r
  let Y : Fin 2 → ℚ := fun j => (α j * q j + β j) * ((2^r : ℕ) : ℚ)
  have hXY (j : Fin 2) : |X j - (Y j : ℝ)| ≤ M := by
    have herr := realDyadicFloor_error (z j) s
    have hqj : (q j : ℝ) = (realDyadicFloor (z j) s : ℝ) := rfl
    have hrad : dyadicRadius s = ((2:ℝ)^s)⁻¹ := by
      rw [dyadicRadius, inv_pow]
    have e : X j - (Y j : ℝ) = (α j : ℝ) * (z j - q j) * (2:ℝ)^r := by
      simp only [X, Y]; push_cast; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^r)]
    have h0 : |z j - (q j : ℝ)| ≤ ((2:ℝ)^s)⁻¹ := by
      rw [hqj, abs_of_nonneg herr.1, ← hrad]; exact herr.2.le
    have hs : (0:ℝ) < (2:ℝ)^s := by positivity
    calc |(α j : ℝ)| * |z j - (q j : ℝ)| * (2:ℝ)^r
        ≤ |(α j : ℝ)| * ((2:ℝ)^s)⁻¹ * (2:ℝ)^r := by gcongr
      _ = |(α j : ℝ)| * (2:ℝ)^r / (2:ℝ)^s := by ring
      _ ≤ M * (2:ℝ)^s / (2:ℝ)^s := div_le_div_of_nonneg_right (hα j) hs.le
      _ = M := by field_simp
  have hYfl (j : Fin 2) : ⌊(Y j : ℝ)⌋ = ⌊Y j⌋ := Rat.floor_cast _
  let off : Fin 2 → ℕ := fun j => (⌊X j⌋ - ⌊Y j⌋ + M).toNat
  have hmem (j : Fin 2) : -(M:ℤ) ≤ ⌊X j⌋ - ⌊Y j⌋ ∧ ⌊X j⌋ - ⌊Y j⌋ ≤ M := by
    have := floor_sub_floor_mem (hXY j)
    rwa [hYfl] at this
  have hoff (j : Fin 2) : (off j : ℤ) = ⌊X j⌋ - ⌊Y j⌋ + M := by
    have := hmem j
    simp only [off]
    rw [Int.toNat_of_nonneg (by omega)]
  have hoffle (j : Fin 2) : off j ≤ 2*M := by
    have := hmem j
    have h := hoff j
    omega
  refine ⟨off 0, off 1, hoffle 0, hoffle 1, ?_⟩
  unfold affineGridDecoder planeGridCode
  congr 1
  funext j
  simp only [Nat.unpair_pair, rationalEuclideanVectorDecode_code, ← hq]
  have hcoord : (if j = 0 then off 0 else off 1) = off j := by
    fin_cases j <;> simp
  rw [hcoord]
  have hval : ((⌊Y j⌋ : ℚ) + (off j : ℚ) - (M:ℚ)) = (⌊X j⌋ : ℚ) := by
    have h := hoff j
    have : ((off j : ℤ) : ℚ) = ((⌊X j⌋ - ⌊Y j⌋ + M : ℤ) : ℚ) := by rw [h]
    push_cast at this
    linarith
  change ((⌊Y j⌋ : ℚ) + (off j : ℚ) - (M:ℚ)) * (((2^r : ℕ) : ℚ))⁻¹ = _
  rw [hval]
  simp only [realDyadicGrid, realDyadicFloor, coordAffine_apply, X]
  push_cast
  rw [div_eq_mul_inv]

/-! ## Complexity transfer -/

private theorem logb_pair_le (r P : ℕ) :
    Real.logb 2 ((Nat.pair r P : ℝ) + 1) ≤
      2 * Real.logb 2 ((r:ℝ) + 2) + 2 * Real.logb 2 ((P:ℝ) + 1) := by
  have h1 : Nat.pair r P + 1 ≤ (r + P + 1)^2 := by
    have := Nat.pair_lt_max_add_one_sq r P
    have : (max r P + 1)^2 ≤ (r + P + 1)^2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  have h1' : (Nat.pair r P : ℝ) + 1 ≤ ((r:ℝ) + P + 1)^2 := by exact_mod_cast h1
  have h2 : (r:ℝ) + P + 1 ≤ ((r:ℝ) + 2) * ((P:ℝ) + 1) := by
    have : (0:ℝ) ≤ r := Nat.cast_nonneg r
    have : (0:ℝ) ≤ P := Nat.cast_nonneg P
    nlinarith
  calc Real.logb 2 ((Nat.pair r P : ℝ) + 1)
      ≤ Real.logb 2 (((r:ℝ) + P + 1)^2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h1'
    _ = 2 * Real.logb 2 ((r:ℝ) + P + 1) := by
        rw [Real.logb_pow]; push_cast; ring
    _ ≤ 2 * Real.logb 2 (((r:ℝ) + 2) * ((P:ℝ) + 1)) := by
        gcongr
        norm_num
    _ = 2 * Real.logb 2 ((r:ℝ) + 2) + 2 * Real.logb 2 ((P:ℝ) + 1) := by
        rw [Real.logb_mul (by positivity) (by positivity)]; ring

/-- **Transfer under a coordinatewise affine map.** If `|αⱼ| 2^r ≤ M 2^s`, the
grid code of the image at precision `r` costs at most the grid code of the
point at precision `s`, and conditioning on the point at precision `s` is at
least as good as conditioning on the image at precision `r`, both up to
`4 log (r+2)` and a constant. -/
theorem coordAffine_grid_transfer (A : Set ℕ) (α β : Fin 2 → ℚ) (M : ℕ) :
    ∃ c : ℝ, ∀ (z : PlanePoint) (s r : ℕ),
      (∀ j, |(α j : ℝ)| * (2:ℝ)^r ≤ M * (2:ℝ)^s) →
      (∀ v : BitString,
        (oraclePrefixComplexityNat A (planeGridCode (coordAffine α β z) r) v : ℝ) ≤
          (oraclePrefixComplexityNat A (planeGridCode z s) v : ℝ) +
            4 * Real.logb 2 ((r:ℝ) + 2) + c) ∧
      (∀ u : BitString,
        (oraclePrefixComplexityNat A u (planeGridCode z s) : ℝ) ≤
          (oraclePrefixComplexityNat A u (planeGridCode (coordAffine α β z) r) : ℝ) +
            4 * Real.logb 2 ((r:ℝ) + 2) + c) := by
  obtain ⟨c₁, h₁⟩ := oracle_precision_parameter_conditional_cost A (affineGridDecoder α β M)
    (affineGridDecoder_computable α β M)
  obtain ⟨c₂, h₂⟩ := oracle_conditional_remove_short_info A
  have hf : Computable (fun y : BitString =>
      affineGridDecoder α β M (decodeFirst y, decodeBits (decodeSecond y))) :=
    (affineGridDecoder_computable α β M).comp
      (decodeFirst_computable.pair (decodeBits_computable.comp decodeSecond_computable))
  obtain ⟨c₃, h₃⟩ := oracle_condition_map_le A _ hf
  obtain ⟨c₄, h₄⟩ := oracleNatComplexity_log_bound A
  set P₀ : ℕ := (2*M+1)^2 with hP₀
  set Lp : ℝ := 2 * Real.logb 2 ((P₀:ℝ) + 1) with hLp
  have hLp0 : 0 ≤ Lp := by
    have : 0 ≤ Real.logb 2 ((P₀:ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) P₀])
    linarith
  refine ⟨|c₁| + c₂ + c₃ + |c₄| + 2 * Lp, ?_⟩
  intro z s r hα
  obtain ⟨i₀, i₁, hi₀, hi₁, hdec⟩ := affineGridDecoder_spec α β M z s r hα
  set k := Nat.pair r (Nat.pair i₀ i₁) with hk
  have hlogk : 2 * Real.logb 2 ((k:ℝ) + 1) ≤ 4 * Real.logb 2 ((r:ℝ) + 2) + 2 * Lp := by
    have h := logb_pair_le r (Nat.pair i₀ i₁)
    have hP : Nat.pair i₀ i₁ ≤ P₀ := by
      have h1 := Nat.pair_lt_max_add_one_sq i₀ i₁
      have h2 : (max i₀ i₁ + 1)^2 ≤ (2*M+1)^2 :=
        Nat.pow_le_pow_left (by omega) 2
      omega
    have hP' : Real.logb 2 ((Nat.pair i₀ i₁ : ℝ) + 1) ≤ Real.logb 2 ((P₀:ℝ) + 1) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have : (Nat.pair i₀ i₁ : ℝ) ≤ P₀ := by exact_mod_cast hP
      linarith
    rw [hLp]
    linarith
  have hc1 : c₁ ≤ |c₁| := le_abs_self _
  have hc4 : c₄ ≤ |c₄| := le_abs_self _
  have hc1' : 0 ≤ |c₁| := abs_nonneg _
  have hc4' : 0 ≤ |c₄| := abs_nonneg _
  have hc2 : (0:ℝ) ≤ c₂ := Nat.cast_nonneg _
  have hc3 : (0:ℝ) ≤ c₃ := Nat.cast_nonneg _
  constructor
  · intro v
    have h := h₁ (planeGridCode z s) v k
    rw [hdec] at h
    linarith
  · intro u
    have ha := h₂ u (planeGridCode z s) (natBits k)
    have hb := h₃ u (pairCode (planeGridCode z s) (natBits k))
    have hb' (t : ℕ) : decodeBits (natBits t) = t := decodeBits_natBits t
    simp only [decodeFirst_pairCode, decodeSecond_pairCode, hb'] at hb
    rw [hdec] at hb
    have hc := h₄ k
    change (oracleComplexity A (natBits k) : ℝ) ≤ _ at hc
    have hab : (oraclePrefixComplexityNat A u (planeGridCode z s) : ℝ) ≤
        (oraclePrefixComplexityNat A u (planeGridCode (coordAffine α β z) r) : ℝ) +
          (oracleComplexity A (natBits k) : ℝ) + c₂ + c₃ := by
      have : oraclePrefixComplexityNat A u (planeGridCode z s) ≤
          oraclePrefixComplexityNat A u (planeGridCode (coordAffine α β z) r) +
            oracleComplexity A (natBits k) + c₂ + c₃ := by omega
      exact_mod_cast this
    linarith

end Kolmogorov.PointToSet
