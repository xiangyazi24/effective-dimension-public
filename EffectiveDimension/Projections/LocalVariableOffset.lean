/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Oracle.LiteralLength

namespace Kolmogorov.PointToSet

open scoped Topology Computability

noncomputable section

def localOffsetRadius (K r s : ℕ) : ℕ := K * 2^(r-s)

/-- Signed dyadic correction. The bounded index carries both coordinate
translations once, without separately self-delimiting them. -/
def localVariableOffsetCode (K : ℕ) (y : BitString) (r s index : ℕ) : BitString :=
  let p := r + dyadicGridShift 2
  let ij := Nat.unpair index
  rationalEuclideanVectorCode 2 (fun j =>
    rationalDyadicFloor (rationalEuclideanVectorDecode 2 y j) p +
      (((if j = 0 then ij.1 else ij.2 : ℕ) : ℚ) -
        (localOffsetRadius K r s : ℚ)) * ((2 : ℚ)^p)⁻¹)

theorem localVariableOffsetCode_computable (K : ℕ) :
    Computable (fun u : ((BitString × ℕ) × ℕ) × ℕ =>
      localVariableOffsetCode K u.1.1.1 u.1.1.2 u.1.2 u.2) := by
  let T := ((BitString × ℕ) × ℕ) × ℕ
  have h1 : Computable (fun u : T => u.1) := Computable.fst
  have h11 := Computable.fst.comp h1
  have hy := (rationalEuclideanVectorDecode_computable 2).comp (Computable.fst.comp h11)
  have hr := Computable.snd.comp h11
  have hs := Computable.snd.comp h1
  have hp := Primrec.nat_add.to_comp.comp hr (Computable.const (dyadicGridShift 2))
  have hpow := computable_rational_dyadic_unit.comp hp
  have hdiff := Primrec.nat_sub.to_comp.comp hr hs
  have hN := Primrec.nat_mul.to_comp.comp (Computable.const K)
    (nat_pow_primrec₂.to_comp.comp (Computable.const 2) hdiff)
  have hNq := ComputableReals.computable_natCastRat.comp hN
  have hPair : Computable (fun u : T => Nat.unpair u.2) :=
    Primrec.unpair.to_comp.comp Computable.snd
  have hcoord (j : Fin 2) : Computable (fun u : T =>
      rationalDyadicFloor (rationalEuclideanVectorDecode 2 u.1.1.1 j)
        (u.1.1.2 + dyadicGridShift 2) +
      (((if j = 0 then (Nat.unpair u.2).1 else (Nat.unpair u.2).2 : ℕ) : ℚ) -
        (localOffsetRadius K u.1.1.2 u.1.2 : ℚ)) *
        ((2 : ℚ)^(u.1.1.2 + dyadicGridShift 2))⁻¹) := by
    have hsel : Computable (fun u : T =>
        if j = 0 then (Nat.unpair u.2).1 else (Nat.unpair u.2).2) := by
      by_cases hj : j = 0
      · simpa [hj] using Computable.fst.comp hPair
      · simpa [hj] using Computable.snd.comp hPair
    have hv := (Computable.fin_app.comp hy (Computable.const j))
    have hfloor := rationalDyadicFloor_computable.comp (hv.pair hp)
    have hgap := ComputableReals.computable_ratSub.comp
      (ComputableReals.computable_natCastRat.comp hsel) hNq
    have hscaled := computable₂_ratMul.comp hgap hpow
    exact (computable₂_ratAdd.comp hfloor hscaled).of_eq (fun _ => rfl)
  have hV := computable_rational_coordinates _ hcoord
  exact ((rationalEuclideanVectorCode_computable 2).comp hV).of_eq (fun _ => rfl)

private theorem floor_local_displacement (x : ℝ) (q : ℚ) (p N : ℕ)
    (h : |(q : ℝ) * (2 : ℝ)^p - x * (2 : ℝ)^p| + 1 ≤ (N : ℝ)) :
    ∃ e : ℤ, -(N : ℤ) ≤ e ∧ e ≤ (N : ℤ) ∧
      ⌊x * (2 : ℝ)^p⌋ = ⌊(q : ℝ) * (2 : ℝ)^p⌋ + e := by
  let X := x * (2 : ℝ)^p
  let Qr := (q : ℝ) * (2 : ℝ)^p
  let a : ℤ := ⌊X⌋
  let b : ℤ := ⌊Qr⌋
  have hdist : |Qr-X| + 1 ≤ (N : ℝ) := h
  have h₁ := (abs_le.mp (show |Qr-X| ≤ (N : ℝ)-1 by linarith)).1
  have h₂ := (abs_le.mp (show |Qr-X| ≤ (N : ℝ)-1 by linarith)).2
  have hA := Int.floor_le X
  have hA' := Int.lt_floor_add_one X
  have hB := Int.floor_le Qr
  have hB' := Int.lt_floor_add_one Qr
  have hl : -(N : ℝ) ≤ (a : ℝ) - (b : ℝ) := by dsimp only [a,b]; linarith
  have hu : (a : ℝ) - (b : ℝ) ≤ (N : ℝ) := by dsimp only [a,b]; linarith
  exact ⟨a-b, by exact_mod_cast hl, by exact_mod_cast hu, by change a = b+(a-b); omega⟩

private theorem local_scaled_radius (r s k : ℕ) (hs : s ≤ r) :
    dyadicRadius s * (2 : ℝ)^(r+k) = (2 : ℝ)^k * (2 : ℝ)^(r-s) := by
  have hr : r = s + (r-s) := by omega
  conv_lhs => rw [hr]
  rw [Nat.add_assoc, pow_add]
  simp [dyadicRadius, pow_add]
  ring

private theorem coord_local_displacement (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2 → ℚ)
    (M : ℝ) (K r s : ℕ) (hs : s ≤ r)
    (hK : M * (2 : ℝ)^(dyadicGridShift 2) + 2 ≤ (K : ℝ))
    (hnear : dist (rationalEuclideanPoint q) z ≤ M * dyadicRadius s)
    (j : Fin 2) :
    ∃ e : ℤ, -(localOffsetRadius K r s : ℤ) ≤ e ∧
      e ≤ (localOffsetRadius K r s : ℤ) ∧
      ⌊(z j) * (2 : ℝ)^(r+dyadicGridShift 2)⌋ =
        ⌊(q j : ℝ) * (2 : ℝ)^(r+dyadicGridShift 2)⌋ + e := by
  apply floor_local_displacement
  let p := r+dyadicGridShift 2
  have hc := (euclidean_coordinate_dist_le (rationalEuclideanPoint q) z j).trans hnear
  rw [rationalEuclideanPoint_apply, Real.dist_eq] at hc
  have hP : 0 ≤ (2 : ℝ)^p := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hc hP
  rw [← sub_mul, abs_mul, abs_of_nonneg hP]
  have he : M * dyadicRadius s * (2 : ℝ)^p =
      (M * (2 : ℝ)^(dyadicGridShift 2)) * (2 : ℝ)^(r-s) := by
    rw [mul_assoc, local_scaled_radius r s _ hs, mul_assoc]
  rw [he] at hscaled
  have hOne : (1 : ℝ) ≤ 2^(r-s) := one_le_pow₀ (by norm_num)
  have hRank := mul_le_mul_of_nonneg_right hK (show (0 : ℝ) ≤ 2^(r-s) by positivity)
  change |(q j : ℝ) - z j| * (2 : ℝ)^p + 1 ≤ (localOffsetRadius K r s : ℝ)
  simp only [localOffsetRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linarith only [hscaled,hRank,hOne]

/-- A centre at multiplicative radius M·2^-s has an r-precision
correction with an index smaller than (2K·2^(r-s)+1)^2. -/
theorem localVariableOffsetCode_exists (z : EuclideanSpace ℝ (Fin 2)) (y : BitString) (M : ℝ)
    (K r s : ℕ) (hs : s ≤ r)
    (hK : M * (2 : ℝ)^(dyadicGridShift 2) + 2 ≤ (K : ℝ))
    (hnear : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) z ≤
      M * dyadicRadius s) :
    ∃ index : ℕ, index < (2 * localOffsetRadius K r s + 1)^2 ∧
      localVariableOffsetCode K y r s index =
        rationalEuclideanVectorCode 2 (realDyadicGrid z (r+dyadicGridShift 2)) := by
  let p := r+dyadicGridShift 2
  let q := rationalEuclideanVectorDecode 2 y
  let N := localOffsetRadius K r s
  have hchoice := fun j => coord_local_displacement z q M K r s hs hK hnear j
  choose e hlower hupper heq using hchoice
  let v (j : Fin 2) : ℕ := (e j + (N : ℤ)).toNat
  have hv (j : Fin 2) : (v j : ℤ) = e j + (N : ℤ) := by
    have h := hlower j
    exact Int.toNat_of_nonneg (by omega)
  have hB (j : Fin 2) : v j ≤ 2 * N := by
    have hu := hupper j
    have hh := hv j
    omega
  let idx := Nat.pair (v 0) (v 1)
  refine ⟨idx, ?_, ?_⟩
  · apply (Nat.pair_lt_max_add_one_sq _ _).trans_le
    apply Nat.pow_le_pow_left
    have h0 := hB 0
    have h1 := hB 1
    omega
  · unfold localVariableOffsetCode
    dsimp only [idx] 
    rw [Nat.unpair_pair]
    congr 1
    funext j
    have hsel : (if j = 0 then v 0 else v 1) = v j := by
      fin_cases j <;> simp
    rw [hsel]
    have hv' : (v j : ℚ) - (N : ℚ) = (e j : ℚ) := by
      exact_mod_cast (show (v j : ℤ) - (N : ℤ) = e j by rw [hv]; ring)
    change rationalDyadicFloor (q j) p +
      ((v j : ℚ) - (N : ℚ)) * ((2 : ℚ)^p)⁻¹ = realDyadicGrid z p j
    rw [hv']
    have hf : ⌊(q j : ℝ) * (2 : ℝ)^p⌋ = ⌊q j * (2 : ℚ)^p⌋ := by norm_cast
    have he := heq j
    change ⌊(z j) * (2 : ℝ)^p⌋ = ⌊(q j : ℝ) * (2 : ℝ)^p⌋ + e j at he
    rw [hf] at he
    simp only [realDyadicGrid, realDyadicFloor, rationalDyadicFloor]
    rw [he]
    push_cast
    ring

/-- The raw binary word for the offset uses the rank term once, not
twice as would a self-delimiting natural number header. -/
theorem localVariableOffsetCode_bits (K r s index : ℕ)
    (h : index < (2 * localOffsetRadius K r s + 1)^2) :
    ((natBits index).length : ℝ) ≤
      2 * ((r-s : ℕ) : ℝ) + (2 * Real.logb 2 ((2 : ℝ)*K+1) + 1) := by
  have hX : (1 : ℝ) ≤ (2 : ℝ)^(r-s) := one_le_pow₀ (by norm_num)
  have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h1 : ((index : ℝ)+1) ≤ ((2 : ℝ)*localOffsetRadius K r s+1)^2 := by
    exact_mod_cast (Nat.succ_le_of_lt h)
  have hsc : (2 : ℝ)*localOffsetRadius K r s+1 ≤
      ((2 : ℝ)*K+1)*2^(r-s) := by
    simp only [localOffsetRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [hX]
  have hB := h1.trans ((sq_le_sq₀ (by positivity) (by positivity)).2 hsc)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2) (by positivity) hB
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)] at hlog
  have hlen := length_bits_le_logb_add_one index
  dsimp only [natBits]
  push_cast at hlog hlen
  linarith only [hlog, hlen]


end

end Kolmogorov.PointToSet
