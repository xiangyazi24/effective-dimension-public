/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1TwoEnds

/-!
# Orponen–Shmerkin, Theorem A.1: reduction to `T₀ = D([0,Δ)²)` (§A.5)

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A, §A.5–A.6 (text l. 2640–2850).

The paper moves the fixed `Δ`-tube `T₀` to `D([0, Δ)²)` by an affine map and rescales the squares
`Q ∋ p` and the `δ`-tubes inside `T₀` by `Δ^{-1}`. In coordinates the same effect is obtained by
`os_A1_incidence`: for a `δ`-square `p ⊂ Q` (`Q` a `Δ`-square in column `Q.1`) and a `δ`-tube
`T ∋ p` with `Δ`-ancestor `U₀`, put
`x := π_{U₀}(S_Q(p)) + (2^m Q.2 - U₀.1 Q.1 - 2^m U₀.2 + 5)` and `T' := S_{U₀}(T)`.
Then `0 ≤ x < 4 · 2^m`, `T' ∈ [0, 2^m)²`, and the point `(x, Q.1)` lies on the rescaled tube `T'`
up to `10 · 2^m`, i.e. `|T'.1 Q.1 + 2^m T'.2 - 2^m x| ≤ 10 · 2^m`: this is the configuration of
Proposition A.7.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The column shift `2^m Q.2 - U₀.1 Q.1 - 2^m U₀.2 + 5`. -/
def osA1Shift (m : ℕ) (Q U0 : ℤ × ℤ) : ℤ := 2 ^ m * Q.2 - U0.1 * Q.1 - 2 ^ m * U0.2 + 5

private theorem osA1_slope_remainder {D a S t : ℝ} (hD : 0 < D)
    (hside : S * D ^ 2 = 1) (hlo : t * S ≤ a) (hhi : a < (t + 1) * S) :
    0 ≤ a * D ^ 2 - t ∧ a * D ^ 2 - t < 1 := by
  have hl := mul_le_mul_of_nonneg_right hlo (sq_nonneg D)
  have hh := mul_lt_mul_of_pos_right hhi (pow_pos hD 2)
  rw [mul_assoc, hside, mul_one] at hl hh
  exact ⟨sub_nonneg.mpr hl, sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hh)⟩

private theorem osA1_error_identity
    (D p1 p2 t1 t2 q1 q2 u1 u2 r1 r2 T1 T2 π e x G X a B θ ξ β ρ : ℝ)
    (hr1 : r1 = p1 - D * q1) (hr2 : r2 = p2 - D * q2)
    (hT1 : T1 = t1 - D * u1) (hT2 : T2 = t2 - D * u2)
    (he : e = D * r2 - u1 * r1 - D * π)
    (hx : x = π + (D * q2 - u1 * q1 - D * u2 + 5))
    (hG : G = T1 * q1 + T2 * D - x * D)
    (hθ : θ = a * D ^ 2 - t1) (hξ : ξ = X - p1)
    (hβ : β = B - t2) (hρ : ρ = a * X + B - p2) :
    D * G = -5 * D ^ 2 + D * e + D ^ 2 * ρ - D * u1 * ξ - D * θ * q1 -
      (T1 + θ) * (r1 + ξ) - D ^ 2 * β := by
  rw [he, hG, hx, hθ, hξ, hβ, hρ, hr1, hr2, hT1, hT2]
  ring

private theorem osA1_augmented_index_bounds {D k : ℤ} {z : ℝ}
    (hk0 : 0 ≤ k) (hkD : k < D) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ (k : ℝ) + z ∧ (k : ℝ) + z ≤ (D : ℝ) := by
  have hk : (k : ℝ) ≤ (D : ℝ) - 1 := by
    exact_mod_cast (show k ≤ D - 1 by omega)
  exact ⟨add_nonneg (by exact_mod_cast hk0) hz0, by linarith only [hk, hz1]⟩

private theorem osA1_signed_product_bounds {D u z : ℝ} (hD : 0 < D)
    (hu : -D ≤ u ∧ u < D) (hz : 0 ≤ z ∧ z < 1) :
    -(D * D) ≤ D * (u * z) ∧ D * (u * z) ≤ D * D := by
  have h1 := mul_le_mul_of_nonneg_right hu.1 hz.1
  have h2 := mul_le_mul_of_nonneg_right hu.2.le hz.1
  have h3 : D * z ≤ D := mul_le_of_le_one_right hD.le hz.2.le
  have hl : -D ≤ u * z := by linarith only [h1, h3]
  have hh : u * z ≤ D := le_trans h2 h3
  have hl' := mul_le_mul_of_nonneg_left hl hD.le
  exact ⟨by simpa only [mul_neg] using hl', mul_le_mul_of_nonneg_left hh hD.le⟩

private theorem osA1_scaled_error_bounds (D G e ρ u ξ θ q T1 r1 β : ℝ)
    (hD : 0 < D) (he : 0 ≤ e ∧ e < D) (hρ : 0 ≤ ρ ∧ ρ < 1)
    (hu : -D ≤ u ∧ u < D) (hξ : 0 ≤ ξ ∧ ξ < 1)
    (hθ : 0 ≤ θ ∧ θ < 1) (hq : 0 ≤ q ∧ q < D)
    (hTθ : 0 ≤ T1 + θ ∧ T1 + θ ≤ D) (hrξ : 0 ≤ r1 + ξ ∧ r1 + ξ ≤ D)
    (hβ : 0 ≤ β ∧ β < 1)
    (key : D * G = -5 * D ^ 2 + D * e + D ^ 2 * ρ - D * u * ξ - D * θ * q -
      (T1 + θ) * (r1 + ξ) - D ^ 2 * β) :
    -9 * D < G ∧ G < -2 * D := by
  have hprod : 0 ≤ (T1 + θ) * (r1 + ξ) ∧ (T1 + θ) * (r1 + ξ) ≤ D * D :=
    ⟨mul_nonneg hTθ.1 hrξ.1, mul_le_mul hTθ.2 hrξ.2 hrξ.1 hD.le⟩
  have hθq : 0 ≤ θ * q ∧ θ * q ≤ D :=
    ⟨mul_nonneg hθ.1 hq.1, le_trans (mul_le_of_le_one_left hq.1 hθ.2.le) hq.2.le⟩
  have f1 : 0 ≤ D * e ∧ D * e < D * D := ⟨mul_nonneg hD.le he.1, mul_lt_mul_of_pos_left he.2 hD⟩
  have f2 : 0 ≤ D ^ 2 * ρ ∧ D ^ 2 * ρ < D ^ 2 := by
    refine ⟨mul_nonneg (sq_nonneg D) hρ.1, ?_⟩
    simpa only [mul_one] using mul_lt_mul_of_pos_left hρ.2 (pow_pos hD 2)
  have f5 : 0 ≤ D ^ 2 * β ∧ D ^ 2 * β < D ^ 2 := by
    refine ⟨mul_nonneg (sq_nonneg D) hβ.1, ?_⟩
    simpa only [mul_one] using mul_lt_mul_of_pos_left hβ.2 (pow_pos hD 2)
  have f3 := osA1_signed_product_bounds hD hu hξ
  have f4 : 0 ≤ D * (θ * q) ∧ D * (θ * q) ≤ D * D := ⟨mul_nonneg hD.le hθq.1, mul_le_mul_of_nonneg_left hθq.2 hD.le⟩
  constructor
  · apply lt_of_mul_lt_mul_left _ hD.le
    rw [key]
    linarith only [f1.1, f2.1, f3.2, f4.2, hprod.2, f5.2]
  · apply lt_of_mul_lt_mul_left _ hD.le
    rw [key]
    linarith only [f1.2, f2.2, f3.1, f4.1, hprod.1, f5.1]

private theorem osA1_integer_range {D x G T1 T2 q : ℤ} (hD8 : 8 ≤ D)
    (hT1 : 0 ≤ T1 ∧ T1 < D) (hT2 : 0 ≤ T2 ∧ T2 < D) (hq : 0 ≤ q ∧ q < D)
    (hGlo : -9 * D < G) (hGhi : G < -2 * D)
    (hG : G = T1 * q + T2 * D - x * D) :
    0 ≤ x ∧ x < 4 * D ∧ |G| ≤ 10 * D := by
  have hD : 0 < D := by omega
  have hxD : x * D = T1 * q + T2 * D - G := by rw [hG]; ring
  have hA : 0 ≤ T1 * q ∧ T1 * q ≤ D * D :=
    ⟨mul_nonneg hT1.1 hq.1, mul_le_mul hT1.2.le hq.2.le hq.1 hD.le⟩
  have hB : 0 ≤ T2 * D ∧ T2 * D ≤ D * D :=
    ⟨mul_nonneg hT2.1 hD.le, mul_le_mul_of_nonneg_right hT2.2.le hD.le⟩
  have hx0 : 0 ≤ x := by
    by_contra! h
    have hn := mul_neg_of_neg_of_pos h hD
    linarith only [hxD, hA.1, hB.1, hGhi, hD, hn]
  have hx4 : x < 4 * D := by
    apply lt_of_mul_lt_mul_right _ hD.le
    have h9 : (9 : ℤ) ≤ 2 * D := by omega
    have hh := mul_le_mul_of_nonneg_right h9 hD.le
    linarith only [hxD, hA.2, hB.2, hGlo, hh]
  exact ⟨hx0, hx4, abs_le.mpr ⟨by linarith only [hGlo, hD],
    by linarith only [hGhi, hD]⟩⟩

/-- **Incidences after rescaling (§A.5).** -/
theorem os_A1_incidence {m : ℕ} (hm : 3 ≤ m) {p T Q U0 : ℤ × ℤ} (hp : OSUnitCell (2 * m) p)
    (hT : OSSlopeOK (2 * m) T) (hmeet : osMeets (2 * m) p T) (hQ : osAnc m (2 * m) p = Q)
    (hU : osAnc m (2 * m) T = U0) :
    0 ≤ osProj m U0.1 (osResc m (2 * m) Q p) + osA1Shift m Q U0 ∧
      osProj m U0.1 (osResc m (2 * m) Q p) + osA1Shift m Q U0 < 4 * 2 ^ m ∧
      0 ≤ (osResc m (2 * m) U0 T).1 ∧ (osResc m (2 * m) U0 T).1 < 2 ^ m ∧
      0 ≤ (osResc m (2 * m) U0 T).2 ∧ (osResc m (2 * m) U0 T).2 < 2 ^ m ∧
      |(osResc m (2 * m) U0 T).1 * Q.1 + (osResc m (2 * m) U0 T).2 * 2 ^ m -
        (osProj m U0.1 (osResc m (2 * m) Q p) + osA1Shift m Q U0) * 2 ^ m| ≤ 10 * 2 ^ m := by
  have hnm : 2 * m - m = m := by omega
  have hmn : m ≤ 2 * m := by omega
  have hpR := osResc_unitCell hQ
  have hTR := osResc_unitCell hU
  simp only [OSUnitCell, osResc, hnm] at hpR hTR
  have hQc : OSUnitCell m Q := hQ ▸ OSUnitCell_ancestor hmn hp
  have hUs : OSSlopeOK m U0 := hU ▸ OSSlopeOK_ancestor hmn hT
  obtain ⟨hQ1, hQ2, -, -⟩ := hQc
  obtain ⟨hU1, hU2⟩ := hUs
  simp only [osResc, osProj, osA1Shift, hnm]
  set D : ℤ := 2 ^ m with hD
  have hD8 : 8 ≤ D := by
    rw [hD]; calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  set r1 := p.1 - D * Q.1 with hr1
  set r2 := p.2 - D * Q.2 with hr2
  set T1 := T.1 - D * U0.1 with hT1d
  set T2 := T.2 - D * U0.2 with hT2d
  have hr1r : 0 ≤ r1 ∧ r1 < D := ⟨hpR.1, hpR.2.1⟩
  have hT1r : 0 ≤ T1 ∧ T1 < D := ⟨hTR.1, hTR.2.1⟩
  have hT2r : 0 ≤ T2 ∧ T2 < D := ⟨hTR.2.2.1, hTR.2.2.2⟩
  set π := (D * r2 - U0.1 * r1) / D with hπ
  set e := (D * r2 - U0.1 * r1) % D with he
  have he0 : 0 ≤ e := Int.emod_nonneg _ (by omega)
  have heD : e < D := Int.emod_lt_of_pos _ (by omega)
  have heπ : e + D * π = D * r2 - U0.1 * r1 := Int.emod_add_mul_ediv _ _
  set x := π + (D * Q.2 - U0.1 * Q.1 - D * U0.2 + 5) with hx
  set G := T1 * Q.1 + T2 * D - x * D with hG
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hY1, hY2⟩ := hmeet
  have hside : FrostmanDyadic.side (2 * m) * ((D : ℤ) : ℝ) ^ 2 = 1 := by
    have h := osSide_mul_two_pow (2 * m)
    rw [hD]; push_cast; rwa [← pow_mul, mul_comm m 2]
  set Dr : ℝ := ((D : ℤ) : ℝ) with hDr
  have hDr8 : 8 ≤ Dr := by rw [hDr]; exact_mod_cast hD8
  have hDpos : 0 < Dr := by linarith only [hDr8]
  set θ : ℝ := a * Dr ^ 2 - T.1
  have hθb : 0 ≤ θ ∧ θ < 1 := osA1_slope_remainder hDpos hside ha1 ha2
  set ξ : ℝ := X - p.1
  set β : ℝ := B - T.2
  set ρ : ℝ := a * X + B - p.2
  have hξb : 0 ≤ ξ ∧ ξ < 1 := ⟨sub_nonneg.mpr hX1, sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hX2)⟩
  have hβb : 0 ≤ β ∧ β < 1 := ⟨sub_nonneg.mpr hB1, sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hB2)⟩
  have hρb : 0 ≤ ρ ∧ ρ < 1 := ⟨sub_nonneg.mpr hY1, sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hY2)⟩
  have heR : (e : ℝ) = Dr * r2 - U0.1 * r1 - Dr * π := by
    rw [hDr]
    have h := congrArg (fun z : ℤ => (z : ℝ)) heπ
    push_cast at h
    linarith only [h]
  have key : Dr * (G : ℝ) = -5 * Dr ^ 2 + Dr * e + Dr ^ 2 * ρ - Dr * U0.1 * ξ - Dr * θ * Q.1 -
      ((T1 : ℝ) + θ) * ((r1 : ℝ) + ξ) - Dr ^ 2 * β := by
    apply osA1_error_identity Dr (p.1 : ℝ) (p.2 : ℝ) (T.1 : ℝ) (T.2 : ℝ)
      (Q.1 : ℝ) (Q.2 : ℝ) (U0.1 : ℝ) (U0.2 : ℝ) (r1 : ℝ) (r2 : ℝ)
      (T1 : ℝ) (T2 : ℝ) (π : ℝ) (e : ℝ) (x : ℝ) (G : ℝ) X a B θ ξ β ρ
    · rw [hr1, hDr]; push_cast; rfl
    · rw [hr2, hDr]; push_cast; rfl
    · rw [hT1d, hDr]; push_cast; rfl
    · rw [hT2d, hDr]; push_cast; rfl
    · exact heR
    · rw [hx, hDr]; push_cast; rfl
    · rw [hG, hDr]; push_cast; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hQ1R : (0 : ℝ) ≤ Q.1 ∧ (Q.1 : ℝ) < Dr :=
    ⟨by exact_mod_cast hQ1, by rw [hDr]; exact_mod_cast hQ2⟩
  have hU0R : -Dr ≤ (U0.1 : ℝ) ∧ (U0.1 : ℝ) < Dr :=
    ⟨by rw [hDr]; exact_mod_cast hU1, by rw [hDr]; exact_mod_cast hU2⟩
  have her : (0 : ℝ) ≤ e ∧ (e : ℝ) < Dr :=
    ⟨by exact_mod_cast he0, by rw [hDr]; exact_mod_cast heD⟩
  have hTθ := osA1_augmented_index_bounds hT1r.1 hT1r.2 hθb.1 hθb.2
  have hrξ := osA1_augmented_index_bounds hr1r.1 hr1r.2 hξb.1 hξb.2
  obtain ⟨hGlo, hGhi⟩ := osA1_scaled_error_bounds Dr G e ρ U0.1 ξ θ Q.1 T1 r1 β
    hDpos her hρb hU0R hξb hθb hQ1R hTθ hrξ hβb key
  have hGlo' : -9 * D < G := by rw [hDr] at hGlo; exact_mod_cast hGlo
  have hGhi' : G < -2 * D := by rw [hDr] at hGhi; exact_mod_cast hGhi
  obtain ⟨hx0, hx4, habs⟩ := osA1_integer_range hD8 hT1r hT2r ⟨hQ1, hQ2⟩ hGlo' hGhi' hG
  exact ⟨hx0, hx4, hT1r.1, hT1r.2, hT2r.1, hT2r.2, habs⟩

end

end Kolmogorov.PointToSet
