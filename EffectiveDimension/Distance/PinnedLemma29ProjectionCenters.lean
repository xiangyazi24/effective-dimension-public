/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29Decoder

namespace Kolmogorov.PointToSet

open scoped Computability RealInnerProductSpace

noncomputable section

/-- Decode a rational approximation to the joint projection data. -/
def pinnedChordJointRational (n m : Fin 2 → ℚ) : Fin 3 → ℚ :=
  ![n 1 * m 0 - n 0 * m 1, n 1, -n 0]

theorem pinnedChordJointRational_computable :
    Computable (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) =>
      pinnedChordJointRational p.1 p.2) := by
  have evalLeft (j : Fin 2) : Computable (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => p.1 j) :=
    (Computable.fin_app.comp Computable.fst (Computable.const j)).of_eq (fun _ => rfl)
  have evalRight (j : Fin 2) : Computable (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => p.2 j) :=
    (Computable.fin_app.comp Computable.snd (Computable.const j)).of_eq (fun _ => rfl)
  apply computable_rational_coordinates
  intro j
  fin_cases j
  · exact (ComputableReals.computable_ratSub.comp (computable₂_ratMul.comp (evalLeft 1) (evalRight 0))
        (computable₂_ratMul.comp (evalLeft 0) (evalRight 1))).of_eq
          (fun _ => by simp [pinnedChordJointRational])
  · exact (evalLeft 1).of_eq (fun _ => by simp [pinnedChordJointRational])
  · exact (ComputableReals.computable_ratNeg.comp (evalLeft 0)).of_eq
      (fun _ => by simp [pinnedChordJointRational])

private theorem chordRotate_twice (v : PlanePoint) :
    planarRotation (planarRotation v) = -v := by
  ext j
  fin_cases j <;> simp [planarRotation]

theorem pinnedChordJointRational_real (n m : Fin 2 → ℚ) :
    rationalEuclideanPoint (pinnedChordJointRational n m) =
      euclideanAppend
        (euclideanOne (projectionScalar (-planarRotation (rationalEuclideanPoint n))
          (rationalEuclideanPoint m)))
        (-planarRotation (rationalEuclideanPoint n)) := by
  apply PiLp.ext
  intro j
  let v := -planarRotation (rationalEuclideanPoint n)
  let a := euclideanOne (projectionScalar v (rationalEuclideanPoint m))
  refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
  · intro k
    change (rationalEuclideanPoint (pinnedChordJointRational n m)) (Fin.castAdd 2 k) =
      (euclideanAppend a v) (Fin.castAdd 2 k)
    rw [euclideanAppend_castAdd]
    fin_cases k
    simp [pinnedChordJointRational, a, v, euclideanOne, projectionScalar, planarRotation,
      PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · intro k
    change (rationalEuclideanPoint (pinnedChordJointRational n m)) (Fin.natAdd 1 k) =
      (euclideanAppend a v) (Fin.natAdd 1 k)
    rw [euclideanAppend_natAdd]
    fin_cases k <;> simp [pinnedChordJointRational, v, planarRotation]

private theorem chordOne_dist (a b : ℝ) :
    dist (euclideanOne a) (euclideanOne b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanOne, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem chordAppend_dist_le
    (m n : ℕ)
    (a b : EuclideanSpace ℝ (Fin m)) (u v : EuclideanSpace ℝ (Fin n)) :
    dist (euclideanAppend a u) (euclideanAppend b v) ≤ dist a b + dist u v := by
  have h := euclideanAppend_dist_sq a b u v
  have hp := mul_nonneg (dist_nonneg (x := a) (y := b)) (dist_nonneg (x := u) (y := v))
  apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp
  nlinarith only [h, hp]

theorem pinnedChordJointRational_dist
    (x y z : PlanePoint) (hyz : y ≠ z) (heq : dist x y = dist x z)
    (R ε ν : ℝ) (hν : 0 ≤ ν)
    (hm : ‖pinnedChordMidpoint y z‖ ≤ R)
    (n m : Fin 2 → ℚ)
    (hn : ‖rationalEuclideanPoint n - pinnedChordPerpendicular y z‖ ≤ ν)
    (he : dist (rationalEuclideanPoint m) (pinnedChordMidpoint y z) ≤ ε) :
    dist (rationalEuclideanPoint (pinnedChordJointRational n m))
      (euclideanAppend
        (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
        (pinnedChordDirection y z)) ≤
        (1 + ν) * ε + R * ν + ν := by
  rw [pinnedChordJointRational_real]
  let v := rationalEuclideanPoint n
  let e := pinnedChordDirection y z
  let e' := -planarRotation v
  let u := pinnedChordMidpoint y z
  let u' := rationalEuclideanPoint m
  have he' : dist e' e ≤ ν := by
    have hrot : -(planarRotation (pinnedChordPerpendicular y z)) = e := by
      dsimp only [pinnedChordPerpendicular, e]
      rw [chordRotate_twice, neg_neg]
    rw [← hrot, dist_eq_norm]
    change ‖(-planarRotation v) - (-planarRotation (pinnedChordPerpendicular y z))‖ ≤ ν
    have hh : (-planarRotation v) - (-planarRotation (pinnedChordPerpendicular y z)) =
        -(planarRotation v - planarRotation (pinnedChordPerpendicular y z)) := by abel
    rw [hh, norm_neg, ← planarRotation_sub, planarRotation_norm]
    exact hn
  have heNorm : ‖e‖ = 1 := pinnedChordDirection_unit y z hyz
  have he'Norm : ‖e'‖ ≤ 1 + ν := by
    have ht := dist_triangle e' e (0 : PlanePoint)
    rw [dist_zero_right, dist_zero_right, heNorm] at ht
    linarith only [ht, he']
  have hscalar : projectionScalar e x = projectionScalar e u :=
    pinnedChordMidpoint_projection x y z heq
  have hscalarDiff :
      |projectionScalar e' u' - projectionScalar e u| ≤ (1 + ν) * ε + R * ν := by
    have hsplit : projectionScalar e' u' - projectionScalar e u =
        inner ℝ e' (u' - u) + inner ℝ (e' - e) u := by
      simp only [projectionScalar, inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    have hp := abs_add_le (inner ℝ e' (u' - u)) (inner ℝ (e' - e) u)
    have h₁ := abs_real_inner_le_norm e' (u' - u)
    have h₂ := abs_real_inner_le_norm (e' - e) u
    rw [← dist_eq_norm] at h₁ h₂
    have hu' : dist u' u ≤ ε := he
    have hle₁ := mul_le_mul he'Norm hu' dist_nonneg (by linarith only [hν])
    have hle₂ := mul_le_mul he' hm (norm_nonneg _) hν
    linarith only [hp, h₁, h₂, hle₁, hle₂]
  calc
    _ ≤ dist (euclideanOne (projectionScalar e' u')) (euclideanOne (projectionScalar e x)) +
        dist e' e := chordAppend_dist_le 1 2 _ _ _ _
    _ ≤ _ := by
      rw [chordOne_dist, hscalar]
      linarith only [hscalarDiff, he']

/-- A Boolean selects a normal-based candidate or a coarse-scale
fallback. The normal orientation is a separate Boolean. -/
def pinnedChordJointCandidate (r : ℕ) (ctx : BitString) (active sign : Bool) :
    Fin 3 → ℚ :=
  bif active then pinnedChordJointRational
    (rationalEuclideanVectorDecode 2 (pinnedChordNormalCode r ctx sign))
    (rationalEuclideanVectorDecode 2 (pinnedChordMidpointCode ctx))
  else 0

theorem pinnedChordJointCandidate_computable :
    Computable (fun p : ((ℕ × BitString) × Bool) × Bool =>
      pinnedChordJointCandidate p.1.1.1 p.1.1.2 p.2 p.1.2) := by
  let T := ((ℕ × BitString) × Bool) × Bool
  have hf : Computable (fun p : T => p.1) := Computable.fst
  have hctx : Computable (fun p : T => p.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp hf)
  have hnorm := (rationalEuclideanVectorDecode_computable 2).comp
    (pinnedChordNormalCode_computable.comp hf)
  have hmid := (rationalEuclideanVectorDecode_computable 2).comp
    (pinnedChordMidpointCode_computable.comp hctx)
  have hgood := pinnedChordJointRational_computable.comp (hnorm.pair hmid)
  exact (Computable.cond Computable.snd hgood
    (Computable.const (0 : Fin 3 → ℚ))).of_eq (fun _ => rfl)

private theorem chordMidpoint_norm_le {R : ℝ} (y z : PlanePoint)
    (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) : ‖pinnedChordMidpoint y z‖ ≤ R := by
  have h := norm_add_le y z
  rw [pinnedChordMidpoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith only [h, hy, hz]

private theorem chordCandidate_coarse
    (x y z : PlanePoint) (hyz : y ≠ z)
    (R : ℝ) (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (r s : ℕ) (hs : s ≤ 3)
    (ctx : BitString) :
    dist (rationalEuclideanPoint (pinnedChordJointCandidate r ctx false false))
      (euclideanAppend
        (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
        (pinnedChordDirection y z)) ≤ (65 + 32 * R) * dyadicRadius s := by
  have hzero : rationalEuclideanPoint (pinnedChordJointCandidate r ctx false false) =
      euclideanAppend (euclideanOne 0) (0 : PlanePoint) := by
    apply PiLp.ext
    intro j
    refine Fin.addCases (m := 1) (n := 2) ?_ ?_ j
    · intro k
      change _ = (euclideanAppend (euclideanOne 0) (0 : PlanePoint)) (Fin.castAdd 2 k)
      rw [euclideanAppend_castAdd]
      simp [pinnedChordJointCandidate, euclideanOne]
    · intro k
      change _ = (euclideanAppend (euclideanOne 0) (0 : PlanePoint)) (Fin.natAdd 1 k)
      rw [euclideanAppend_natAdd]
      simp [pinnedChordJointCandidate]
  rw [hzero]
  let e := pinnedChordDirection y z
  have hu : ‖e‖ = 1 := pinnedChordDirection_unit y z hyz
  have hsc : |projectionScalar e x| ≤ R := by
    have h := abs_real_inner_le_norm e x
    rw [hu, one_mul] at h
    exact h.trans hx
  have h₀ := chordAppend_dist_le 1 2 (euclideanOne 0)
    (euclideanOne (projectionScalar e x)) 0 e
  rw [chordOne_dist, zero_sub, abs_neg, dist_zero_left, hu] at h₀
  have hδ := dyadicRadius_antitone hs
  rw [show dyadicRadius 3 = 1 / 8 by norm_num [dyadicRadius]] at hδ
  have hmul := mul_le_mul_of_nonneg_left hδ
    (show 0 ≤ 65 + 32 * R by positivity)
  linarith only [h₀, hsc, hmul, hR]

private theorem chordAnnularChoice
    (y z : PlanePoint) (r t : ℕ) (hfine : t + 4 ≤ r)
    (hbelow : dyadicRadius (t + 1) < dist y z)
    (habove : dist y z ≤ dyadicRadius t) (hsmall : dist y z < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k + 3 ≤ r ∧ k - 1 ≤ t ∧
      dyadicRadius k ≤ dist y z ∧ dist y z < dyadicRadius (k - 1) := by
  by_cases he : dist y z = dyadicRadius t
  · have htpos : 1 ≤ t := by
      by_contra h
      have ht0 : t = 0 := by omega
      rw [ht0] at he
      norm_num [dyadicRadius] at he
      linarith only [hsmall, he]
    refine ⟨t, htpos, by omega, by omega, he.ge, ?_⟩
    rw [he]
    have hh : t = (t - 1) + 1 := by omega
    have hhalf : dyadicRadius t = (1 / 2 : ℝ) * dyadicRadius (t - 1) := by
      conv_lhs => rw [hh]
      simp [dyadicRadius, pow_add]
      ring
    rw [hhalf]
    linarith only [dyadicRadius_pos (t - 1)]
  · exact ⟨t+1, by omega, by omega, by omega, hbelow.le,
      by simpa using lt_of_le_of_ne habove he⟩
private theorem chordMidpointCode_dist
    (y z : PlanePoint) (r : ℕ) (qy qz : Fin 2 → ℚ)
    (hyq : dist (rationalEuclideanPoint qy) y < dyadicRadius r)
    (hzq : dist (rationalEuclideanPoint qz) z < dyadicRadius r) :
    dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2
      (pinnedChordMidpointCode
        (pairCode (rationalEuclideanVectorCode 2 qy) (rationalEuclideanVectorCode 2 qz)))))
      (pinnedChordMidpoint y z) < dyadicRadius r := by
  have h := pinnedChordDecoder_midpoint_accuracy qy qz y z r [] hyq hzq
  simpa only [pinnedChordDecoder, decodeFirst_pairCode] using h

private theorem chordCandidate_fine
    (x y z : PlanePoint) (hyz : y ≠ z) (heq : dist x y = dist x z)
    (R : ℝ) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (r t : ℕ) (hfine : t + 4 ≤ r)
    (hbelow : dyadicRadius (t + 1) < dist y z)
    (habove : dist y z ≤ dyadicRadius t) (hsmall : dist y z < 1)
    (qy qz : Fin 2 → ℚ)
    (hyq : dist (rationalEuclideanPoint qy) y < dyadicRadius r)
    (hzq : dist (rationalEuclideanPoint qz) z < dyadicRadius r) :
    ∃ sign : Bool, dist (rationalEuclideanPoint (pinnedChordJointCandidate r
      (pairCode (rationalEuclideanVectorCode 2 qy) (rationalEuclideanVectorCode 2 qz))
      true sign))
      (euclideanAppend
        (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
        (pinnedChordDirection y z)) ≤ (65 + 32 * R) * dyadicRadius (r - t) := by
  let ctx := pairCode (rationalEuclideanVectorCode 2 qy) (rationalEuclideanVectorCode 2 qz)
  have hk := chordAnnularChoice y z r t hfine hbelow habove hsmall
  obtain ⟨k, hk₁, hk₂, hk₃, hk₄, hk₅⟩ := hk
  obtain ⟨sign, hnormal⟩ := pinnedChordDecoder_normal_accuracy
    y z hyz qy qz r k hk₁ hk₂ hk₄ hk₅ hyq.le hzq.le
  refine ⟨sign, ?_⟩
  have hm := chordMidpoint_norm_le y z hy hz
  have hmid := chordMidpointCode_dist y z r qy qz hyq hzq
  have hp : (2 : ℝ) ^ (k - 1) ≤ 2 ^ t := by
    exact pow_le_pow_right₀ (by norm_num) hk₃
  have hscale : (2 : ℝ) ^ t / (2 : ℝ) ^ r = dyadicRadius (r - t) := by
    have hrt : r = t + (r - t) := by omega
    conv_lhs => rw [hrt]
    rw [pow_add]
    unfold dyadicRadius
    field_simp
    rw [← mul_pow]
    norm_num
  have hnorm : ‖rationalEuclideanPoint (rationalEuclideanVectorDecode 2
      (pinnedChordNormalCode r ctx sign)) - pinnedChordPerpendicular y z‖ ≤
      32 * dyadicRadius (r - t) := by
    calc
      _ ≤ 32 * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ r := hnormal
      _ ≤ 32 * (2 : ℝ) ^ t / (2 : ℝ) ^ r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
      _ = _ := by rw [mul_div_assoc, hscale]
  have hν : 0 ≤ 32 * dyadicRadius (r - t) := mul_nonneg (by norm_num) (dyadicRadius_pos _).le
  have hd := pinnedChordJointRational_dist x y z hyz heq R (dyadicRadius r)
    (32 * dyadicRadius (r - t)) hν
    hm _ _ hnorm hmid.le
  have hrad := dyadicRadius_antitone (show r - t ≤ r by omega)
  have hone := dyadicRadius_antitone (show 0 ≤ r - t by omega)
  rw [show dyadicRadius 0 = 1 by norm_num [dyadicRadius]] at hone
  have hmul := mul_le_mul hrad
    (show 1 + 32 * dyadicRadius (r - t) ≤ 33 by
      linarith only [hone])
    (add_nonneg zero_le_one hν) (dyadicRadius_pos (r - t)).le
  have hmul' : (1 + 32 * dyadicRadius (r - t)) * dyadicRadius r ≤
      33 * dyadicRadius (r - t) := by
    simpa only [mul_comm] using hmul
  simp only [pinnedChordJointCandidate, Bool.cond_true]
  linarith only [hd, hmul']

/-- Every valid pair of endpoint centres has a coarse joint candidate
with a multiplicative error depending only on the coordinate bound. -/
theorem pinnedChordJointCandidate_dist
    (x y z : PlanePoint) (hyz : y ≠ z) (heq : dist x y = dist x z)
    (R : ℝ) (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (r : ℕ) (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z)
    (qy qz : Fin 2 → ℚ)
    (hyq : dist (rationalEuclideanPoint qy) y < dyadicRadius r)
    (hzq : dist (rationalEuclideanPoint qz) z < dyadicRadius r) :
    let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
    ∃ active sign : Bool, dist (rationalEuclideanPoint (pinnedChordJointCandidate r
      (pairCode (rationalEuclideanVectorCode 2 qy) (rationalEuclideanVectorCode 2 qz))
      active sign))
      (euclideanAppend
        (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
        (pinnedChordDirection y z)) ≤ (65 + 32 * R) * dyadicRadius (r - t) := by
  intro t
  by_cases hf : t + 4 ≤ r
  · have hs := pinnedChordDyadicPrecision_spec y z hyz r hsmall hr
    obtain ⟨sign, h⟩ := chordCandidate_fine x y z hyz heq R hy hz
      r t hf hs.2.1 hs.2.2 hsmall qy qz hyq hzq
    exact ⟨true, sign, h⟩
  · exact ⟨false, false, chordCandidate_coarse x y z hyz R hR hx
      r (r-t) (by omega) _⟩



end

end Kolmogorov.PointToSet
