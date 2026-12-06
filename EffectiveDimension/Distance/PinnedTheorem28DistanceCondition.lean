/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28
import EffectiveDimension.Distance.PinnedRadialOracle
import EffectiveDimension.Distance.PinnedTheorem28ConditionCoding
import EffectiveDimension.Distance.PinnedTheorem28DistanceGrid
import EffectiveDimension.Distance.PinnedRecoveryComposition

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12

noncomputable section

private def pinned28DistanceConditionCode
    (x : PlanePoint) (a : Fin 17) (w : BitString × ℕ) : BitString :=
  stullVectorCode 1 (fun _ : Fin 1 =>
    pinned28DistanceGridMenu a
      (stullDecodeName (euclideanPointIndex x) (w.2 + 2))
      (stullVectorDecode 2 w.1) (w.2 + 2))

private theorem pinned28DistanceConditionCode_comp (A : Set ℕ)
    (x : PlanePoint) (a : Fin 17) :
    ComputableIn {charOracle (oracleJoin A (pointOracle x))}
      (pinned28DistanceConditionCode x a) := by
  let J := oracleJoin A (pointOracle x)
  let X := BitString × ℕ
  have ht : Computable (fun w : X => w.2 + 2) :=
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)).to_comp
  have hq := (stullDecodeName_pointOracleJoin_comp A x).comp ht.computableIn
  have hp : Computable (fun w : X => stullVectorDecode 2 w.1) :=
    (stullVectorDecode_computable 2).comp Computable.fst
  have h := (pinned28DistanceGridMenu_comp a).computableIn.comp
    ((hq.pair hp.computableIn).pair ht.computableIn)
  have hconst : Computable (fun q : ℚ => fun _ : Fin 1 => q) :=
    computable_rational_coordinates _ (fun _ => Computable.id)
  exact (stullVectorCode_computable 1).computableIn.comp (hconst.computableIn.comp h)

private theorem pinned28Radius_add_two (t : ℕ) :
    dyadicRadius t = 4 * ((2 : ℝ) ^ (t + 2))⁻¹ := by
  unfold dyadicRadius
  rw [pow_add, pow_two]
  change ((2 : ℝ)⁻¹)^t = 4 * ((2 : ℝ)^t * (2*2))⁻¹
  rw [inv_pow]
  field_simp [pow_ne_zero t (by norm_num : (2 : ℝ) ≠ 0)]
  ring

private theorem pinned28One_dist (a b : ℝ) :
    dist (euclideanOne a) (euclideanOne b) = |a-b| := by
  rw [EuclideanSpace.dist_eq]
  simpa [euclideanOne, Real.dist_eq] using (Real.sqrt_sq (abs_nonneg (a - b)))

private theorem pinned28DistanceConditionCode_cover (x y : PlanePoint) (t j : ℕ)
    (hj : dist ((euclideanPresentation 2).ι j) y < dyadicRadius t) :
    ∃ (a : Fin 17) (k : ℕ),
      dist ((euclideanPresentation 1).ι k) (euclideanOne (dist x y)) < dyadicRadius t ∧
      pinned28DistanceConditionCode x a (natBits (euclideanCanonicalIndex 2 j), t) =
        natBits (euclideanCanonicalIndex 1 k) := by
  let q := stullDecodeName (euclideanPointIndex x) (t + 2)
  let p := stullRationalCenter 2 j
  let H : ℝ := ((2 : ℝ) ^ (t+2))⁻¹
  have hH : 0 < H := by dsimp [H]; positivity
  have hx : dist (rationalPoint q) x < H := by
    have h := stullDecodeName_pointOracle_spec x (t+2)
    simpa only [q, H, stullDyadic, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using h
  have hy : dist (rationalPoint p) y < 4 * H := by
    rw [stullRationalCenter_ι] at hj
    rw [pinned28Radius_add_two] at hj
    exact hj
  have hD : |dist (rationalPoint q) (rationalPoint p) - dist x y| < 5 * H := by
    have h₁ := abs_dist_sub_le (rationalPoint q) x (rationalPoint p)
    have h₂ := abs_dist_sub_le (rationalPoint p) y x
    rw [dist_comm (rationalPoint p) x, dist_comm y x] at h₂
    calc
      _ = |(dist (rationalPoint q) (rationalPoint p) - dist x (rationalPoint p)) +
        (dist x (rationalPoint p) - dist x y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ dist (rationalPoint q) x + dist (rationalPoint p) y := add_le_add h₁ h₂
      _ < _ := by linarith only [hx, hy]
  obtain ⟨a, ha⟩ := pinned28DistanceGridMenu_cover q p (t+2) (dist x y) hD
  let s := pinned28DistanceGridMenu a q p (t+2)
  let v : Fin 1 → ℚ := fun _ => s
  let k := decodeBits (stullVectorCode 1 v)
  refine ⟨a, k, ?_, ?_⟩
  · rw [show (euclideanPresentation 1).ι k = euclideanOne (s : ℝ) from
      stullRationalCenter_explicit_ι 1 v, pinned28One_dist, pinned28Radius_add_two]
    exact ha.trans (by change H < 4 * H; linarith only [hH])
  · rw [stullRationalCenter_explicit_code]
    unfold pinned28DistanceConditionCode
    simp only [stullRationalCenter_code, stullVectorDecode_code, v, s, p, q]

/-- The radial condition comparison in Theorem 28. The machine
handles each admissible condition centre through a fixed finite menu,
without increasing the scalar condition's radius. -/
theorem pinned28DistanceConditionMap_proved (A : Set ℕ) (x y : PlanePoint) :
    Pinned28DistanceConditionMap A x y := by
  let J := oracleJoin A (pointOracle x)
  let ρ := euclideanOne (dist x y)
  obtain ⟨C, hC, h⟩ := pinnedRelConditionCenters J 1 2 1
    (by decide) (by decide) (by decide) ρ y ρ (pinned28DistanceConditionCode x)
    (pinned28DistanceConditionCode_comp A x) (pinned28DistanceConditionCode_cover x y)
  exact ⟨C, hC, fun r t htr => h r t htr.le⟩

/-- Theorem 28 assembly with the radius condition-map premise discharged. -/
theorem stullTheorem28_of_eventual22_and_capCertificate
    (d : ℝ) (A : Set ℕ) (x y : PlanePoint)
    (hd : 1 < d) (h : PinnedConditions d A x y)
    (h22 : PinnedDistanceTheorem22Conclusion A x y)
    (hcap : Pinned28CapCertificate d A x y) :
    ENNReal.ofReal (d / 4 + 1 / 2) ≤
      (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y))).1 :=
  stullTheorem28_of_capCertificate d A x y hd h h22 hcap
    (pinned28DistanceConditionMap_proved A x y)

end

end Kolmogorov.PointToSet
