/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryDecoder
import EffectiveDimension.Distance.PinnedLemma12Arithmetic
import EffectiveDimension.Distance.PinnedGeometry
import EffectiveDimension.Line.AdvisedComplexity

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12

private theorem stullDyadic_cast_eq (r : ℕ) : (stullDyadic r : ℝ) = stullRadius r := by
  simp [stullDyadic, stullRadius, inv_pow]

private theorem stullRadius_eq (r : ℕ) : stullRadius r = dyadicRadius r := by
  simp [stullRadius, dyadicRadius, inv_pow]

private theorem stullRadius_positive (r : ℕ) : 0 < stullRadius r := by
  unfold stullRadius
  positivity

private theorem stullRadius_le_one (r : ℕ) : stullRadius r ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem stullRadius_fine_le (r : ℕ) :
    4 * stullRadius (r+12) < stullRadius r := by
  have h : stullRadius r = 4096 * stullRadius (r+12) := by
    simp only [stullRadius, pow_add]
    norm_num
    ring
  linarith [stullRadius_positive (r+12)]

private theorem stullVectorCode_center (q : Fin 2 → ℚ) :
    (euclideanPresentation 2).ι (decodeBits (stullVectorCode 2 q)) = rationalPoint q := by
  apply WithLp.ofLp_injective
  funext i
  change ((stullVectorDecode 2 (stullVectorCode 2 q) i : ℚ) : ℝ) = (q i : ℝ)
  rw [stullVectorDecode_code]

private theorem stullVectorCode_canonical (q : Fin 2 → ℚ) :
    natBits (euclideanCanonicalIndex 2 (decodeBits (stullVectorCode 2 q))) =
      stullVectorCode 2 q := by
  change stullVectorCode 2 (stullVectorDecode 2 (stullVectorCode 2 q)) = _
  rw [stullVectorDecode_code]

private theorem stullAdvisedComplexity_le_of_rational (A : Set ℕ) (z : Plane)
    (r : ℕ) (σ : BitString) (q : Fin 2 → ℚ)
    (hq : dist (rationalPoint q) z < stullRadius r) :
    advisedPrecisionComplexityNat 2 A z r σ ≤
      oraclePrefixComplexityNat A (stullVectorCode 2 q) σ := by
  let i := decodeBits (stullVectorCode 2 q)
  have hi : dist ((euclideanPresentation 2).ι i) z < dyadicRadius r := by
    rw [stullVectorCode_center, ← stullRadius_eq]
    exact hq
  have hc : advisedPrecisionComplexity 2 A z r σ ≤
      (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) σ : ENat) := by
    unfold advisedPrecisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  rw [stullVectorCode_canonical] at hc
  exact (ENat.toNat_le_toNat hc (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)

/-- Recover a small local-grid index from an accepted rational first hit
and the slope-`τ` geometric separation premise (Fiedler–Stull, 2408.00889,
Lemma 20; `τ = 1` is Stull's Lemma 12). The repaired exact-circle point
is only used in the proof, not supplied to the decoder. -/
theorem stull_gridIndex_of_accept_slope (A : Set ℕ) (x y : Plane) (τ : ℝ) (hτ : 0 < τ)
    (r t cap : ℕ) (σ w : BitString) (c : StullRatPoint) (ρ : ℚ)
    (ε η overhead : ℝ) (htr : t < r) (hε : 0 ≤ ε)
    (hoverhead₀ : 0 ≤ overhead) (hoverhead : overhead < ε * (r : ℝ) / 2)
    (hcap : (cap : ℝ) ≤ (η + ε / 2) * (r : ℝ) + overhead)
    (hc : dist (rationalPoint c) y < stullRadius t / 64)
    (hv : |(ρ : ℝ) - dist x y| ≤ stullRadius (r+12) / 4)
    (hw : stullProgramAccept A x ((c,ρ,r,t),cap,σ) w)
    (hsep : ∀ z : Plane, z ≠ y → dist z y < stullRadius t →
      dist x z = dist x y → -Real.logb 2 (dist z y) ≤ (r : ℝ) →
      η * (r : ℝ) + min (ε * (r : ℝ))
        (τ * ((r : ℝ) + Real.logb 2 (dist z y)) - ε * (r : ℝ)) ≤
        (advisedPrecisionComplexityNat 2 A z r σ : ℝ)) :
    ∃ m ≤ r, 2 * τ * (m : ℝ) ≤ 3 * ε * (r : ℝ) + 2 * overhead + 2 * τ ∧
      ∃ u < 2^(2*m+16), ∃ p : StullRatPoint,
        stullLocalGridCode w r m u = stullVectorCode 2 p ∧
        dist (rationalPoint p) y < stullRadius r := by
  obtain ⟨hwcap, hwcode, hp, hr⟩ := (stullProgramAccept_iff _ _ _ _).mp hw
  let p := stullVectorDecode 2 w
  let h := stullRadius (r+12)
  change dist (rationalPoint p) (rationalPoint c) < (stullDyadic t : ℝ) / 8 at hp
  change |dist x (rationalPoint p) - (ρ : ℝ)| < 3 * (stullDyadic (r+12) : ℝ) at hr
  rw [stullDyadic_cast_eq] at hp hr
  have hh : 0 < h := stullRadius_positive _
  have h4 : 4 * h < stullRadius r := stullRadius_fine_le r
  have hratio : h ≤ stullRadius t / 8192 := by
    simpa [h, stullRadius, inv_pow] using dyadic_scale_ratio htr
  have he := radial_first_hit hh hr hv
  rw [abs_sub_comm] at he
  obtain ⟨z,hz,hzp⟩ :=
    pinned_exact_radius_nearby x (rationalPoint p) (dist x y) (4*h)
      dist_nonneg he
  have hzy : dist z y < stullRadius t := by
    exact scaled_enclosure (stullRadius_positive t) hratio
      (by simpa only [dist_comm z] using hzp) hp hc
  have hm : ∃ m ≤ r, 2 * τ * (m : ℝ) ≤ 3 * ε * (r : ℝ) + 2 * overhead + 2 * τ ∧
      dist (rationalPoint p) y < (2 : ℝ)^m * 2 * stullRadius r := by
    have ht := dist_triangle (rationalPoint p) z y
    by_cases hn : dist z y < stullRadius r
    · refine ⟨0,Nat.zero_le _,?_,?_⟩
      · simp only [Nat.cast_zero, mul_zero]
        positivity
      · simp only [pow_zero, one_mul]
        linarith
    · have hzpos : 0 < dist z y := (stullRadius_positive r).trans_le (le_of_not_gt hn)
      have hnorm : dist z y ≤ 1 := hzy.le.trans (stullRadius_le_one t)
      have hs₀ : 0 ≤ -Real.logb 2 (dist z y) := by
        have hl := Real.logb_nonpos (by norm_num : 1 < (2 : ℝ)) hzpos.le hnorm
        linarith
      have hlog : Real.logb 2 (stullRadius r) = -(r : ℝ) := by
        simp [stullRadius, Real.logb_pow, Real.logb_inv]
      have hlogle := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
        (stullRadius_positive r) (le_of_not_gt hn)
      rw [hlog] at hlogle
      have hs₁ : -Real.logb 2 (dist z y) ≤ (r : ℝ) := by linarith
      have hne : z ≠ y := by
        intro hEq
        simp [hEq] at hzpos
      have hcpl := stullAdvisedComplexity_le_of_rational A z r σ p
        (hzp.trans h4)
      change w = stullVectorCode 2 p at hwcode
      rw [← hwcode] at hcpl
      have hcpl' : (advisedPrecisionComplexityNat 2 A z r σ : ℝ) ≤ (cap : ℝ) := by
        exact_mod_cast hcpl.trans hwcap
      have hcost := hsep z hne hzy hz hs₁
      have hcost' : η * (r : ℝ) + min (ε * (r : ℝ))
          (τ * ((r : ℝ) - (-Real.logb 2 (dist z y))) - ε * (r : ℝ)) ≤ (cap : ℝ) := by
        rw [sub_neg_eq_add]
        exact hcost.trans hcpl'
      obtain ⟨m, hmr, hm',hmBits⟩ := separation_budget_slope r τ
        (-Real.logb 2 (dist z y)) ε η overhead cap hτ hs₀ hs₁ hoverhead hcost' hcap
      have hδ := separated_power r m (dist z y) hzpos (by simpa using hm')
      rw [Real.rpow_sub (by norm_num : 0 < (2 : ℝ)), Real.rpow_natCast,
        Real.rpow_natCast, div_eq_mul_inv, ← inv_pow] at hδ
      change dist z y ≤ (2 : ℝ)^m * stullRadius r at hδ
      have hmul : stullRadius r ≤ (2 : ℝ)^m * stullRadius r := by
        simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)))
          (stullRadius_positive r).le
      exact ⟨m, hmr, hmBits, by linarith⟩
  obtain ⟨m,hmr,hmBits,hmDist⟩ := hm
  obtain ⟨u,hu,q,hq,hd⟩ := stullLocalGridCode_witness p y r m hmDist
  change w = stullVectorCode 2 p at hwcode
  exact ⟨m,hmr,hmBits,u,hu,q,hwcode.symm ▸ hq,hd⟩

/-- Recover a small local-grid index from an accepted rational first hit
and the geometric separation premise. The repaired exact-circle point
is only used in the proof, not supplied to the decoder. -/
theorem stull_gridIndex_of_accept (A : Set ℕ) (x y : Plane)
    (r t cap : ℕ) (σ w : BitString) (c : StullRatPoint) (ρ : ℚ)
    (ε η overhead : ℝ) (htr : t < r) (hε : 0 ≤ ε)
    (hoverhead₀ : 0 ≤ overhead) (hoverhead : overhead < ε * (r : ℝ) / 2)
    (hcap : (cap : ℝ) ≤ (η + ε / 2) * (r : ℝ) + overhead)
    (hc : dist (rationalPoint c) y < stullRadius t / 64)
    (hv : |(ρ : ℝ) - dist x y| ≤ stullRadius (r+12) / 4)
    (hw : stullProgramAccept A x ((c,ρ,r,t),cap,σ) w)
    (hsep : ∀ z : Plane, z ≠ y → dist z y < stullRadius t →
      dist x z = dist x y → -Real.logb 2 (dist z y) ≤ (r : ℝ) →
      η * (r : ℝ) + min (ε * (r : ℝ))
        ((r : ℝ) + Real.logb 2 (dist z y) - ε * (r : ℝ)) ≤
        (advisedPrecisionComplexityNat 2 A z r σ : ℝ)) :
    ∃ m ≤ r, 2 * (m : ℝ) ≤ 3 * ε * (r : ℝ) + 2 * overhead + 2 ∧
      ∃ u < 2^(2*m+16), ∃ p : StullRatPoint,
        stullLocalGridCode w r m u = stullVectorCode 2 p ∧
        dist (rationalPoint p) y < stullRadius r := by
  obtain ⟨m, hm, hb, rest⟩ := stull_gridIndex_of_accept_slope A x y 1 one_pos r t cap σ w c ρ
    ε η overhead htr hε hoverhead₀ hoverhead hcap hc hv hw
    (fun z h1 h2 h3 h4 => by simpa only [one_mul] using hsep z h1 h2 h3 h4)
  exact ⟨m, hm, by linarith, rest⟩

end Kolmogorov.PointToSet
