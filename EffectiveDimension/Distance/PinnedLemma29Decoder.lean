/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29
import EffectiveDimension.Projections.RationalNormalReconstruction
import EffectiveDimension.Euclidean.PointChainRule
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational chord-centre coding

Stull, *Pinned Distance Sets Using Effective Dimension*, Lemma 29,
equations (39)--(42). The rational midpoint and the two signed
rational chord normals have total computable descriptions.

A projected scalar and a chord determine the perpendicular-bisector
line, not a point on that line. The second program in equation (38)
must supply the remaining information about the point. The last
component of the finite code below is therefore an independently
supplied rational point code, rather than a point inferred from its
projection.
-/

namespace Kolmogorov.PointToSet

open scoped Computability RealInnerProductSpace

noncomputable section

/-- Extract the two rational planar centres from a paired condition
string. Stull, Lemma 29, equation (39). -/
def pinnedChordContextCenters (ctx : BitString) :
    (Fin 2 → ℚ) × (Fin 2 → ℚ) :=
  (rationalEuclideanVectorDecode 2 (decodeFirst ctx),
    rationalEuclideanVectorDecode 2 (decodeSecond ctx))

/-- Extraction of rational chord centres is total computable.
Stull, Lemma 29, equation (39). -/
theorem pinnedChordContextCenters_computable :
    Computable pinnedChordContextCenters := by
  have hfirstRaw :=
    (rationalEuclideanVectorDecode_computable 2).comp
      decodeFirst_computable
  have hsecondRaw :=
    (rationalEuclideanVectorDecode_computable 2).comp
      decodeSecond_computable
  have hpair := hfirstRaw.pair hsecondRaw
  exact hpair.of_eq (fun _ => rfl)

/-- The exact rational midpoint of two rational chord centres,
for Stull, Lemma 29, equation (39). -/
def pinnedChordRationalMidpoint
    (qy qz : Fin 2 → ℚ) : Fin 2 → ℚ :=
  fun i => (qy i + qz i) * (1 / 2 : ℚ)

/-- Rational midpoint arithmetic is computable coordinatewise.
Stull, Lemma 29, equation (39). -/
theorem pinnedChordRationalMidpoint_computable :
    Computable (fun q : (Fin 2 → ℚ) × (Fin 2 → ℚ) =>
      pinnedChordRationalMidpoint q.1 q.2) := by
  apply computable_rational_coordinates
  intro i
  have hqyRaw := Computable.fin_app.comp
    (Computable.fst : Computable
      (fun q : (Fin 2 → ℚ) × (Fin 2 → ℚ) => q.1))
    (Computable.const i)
  have hqy : Computable
      (fun q : (Fin 2 → ℚ) × (Fin 2 → ℚ) => q.1 i) :=
    hqyRaw.of_eq (fun _ => rfl)
  have hqzRaw := Computable.fin_app.comp
    (Computable.snd : Computable
      (fun q : (Fin 2 → ℚ) × (Fin 2 → ℚ) => q.2))
    (Computable.const i)
  have hqz : Computable
      (fun q : (Fin 2 → ℚ) × (Fin 2 → ℚ) => q.2 i) :=
    hqzRaw.of_eq (fun _ => rfl)
  have hsum := computable₂_ratAdd.comp hqy hqz
  have hhalf := computable₂_ratMul.comp hsum
    (Computable.const (1 / 2 : ℚ))
  exact hhalf.of_eq (fun q => by
    dsimp [pinnedChordRationalMidpoint])

/-- A rational midpoint represents the actual midpoint of the
rational Euclidean points. Stull, Lemma 29, equation (39). -/
theorem pinnedChordRationalMidpoint_real
    (qy qz : Fin 2 → ℚ) :
    rationalEuclideanPoint (pinnedChordRationalMidpoint qy qz) =
      pinnedChordMidpoint
        (rationalEuclideanPoint qy)
        (rationalEuclideanPoint qz) := by
  apply PiLp.ext
  intro i
  simp [pinnedChordRationalMidpoint, pinnedChordMidpoint,
    rationalEuclideanPoint]
  ring

/-- Encode the rational midpoint from the two rational chord
centre codes. Stull, Lemma 29, equation (39). -/
def pinnedChordMidpointCode (ctx : BitString) : BitString :=
  rationalEuclideanVectorCode 2
    (pinnedChordRationalMidpoint
      (pinnedChordContextCenters ctx).1
      (pinnedChordContextCenters ctx).2)

/-- The midpoint code is total computable.
Stull, Lemma 29, equation (39). -/
theorem pinnedChordMidpointCode_computable :
    Computable pinnedChordMidpointCode := by
  have hmid :=
    pinnedChordRationalMidpoint_computable.comp
      pinnedChordContextCenters_computable
  have h := (rationalEuclideanVectorCode_computable 2).comp hmid
  exact h.of_eq (fun _ => rfl)

/-- Encode a signed rational normal to the approximate chord.
Stull, Lemma 29, equation (40), via Lutz–Stull (2018), Lemma 9. -/
def pinnedChordNormalCode
    (r : ℕ) (ctx : BitString) (sign : Bool) : BitString :=
  rationalEuclideanVectorCode 2
    (rationalNormalFromCenters
      (pinnedChordContextCenters ctx).1
      (pinnedChordContextCenters ctx).2 r sign)

/-- A signed rational normal code is computable from precision,
rational centres and a Boolean orientation.
Stull, Lemma 29, equation (40). -/
theorem pinnedChordNormalCode_computable :
    Computable (fun u : (ℕ × BitString) × Bool =>
      pinnedChordNormalCode u.1.1 u.1.2 u.2) := by
  let T := (ℕ × BitString) × Bool
  have hfirst : Computable (fun u : T => u.1) :=
    Computable.fst
  have hsecond : Computable (fun u : T => u.2) :=
    Computable.snd
  have hstring : Computable (fun u : T => u.1.2) :=
    (Computable.snd : Computable
      (fun p : ℕ × BitString => p.2)).comp hfirst
  have hprecision : Computable (fun u : T => u.1.1) :=
    (Computable.fst : Computable
      (fun p : ℕ × BitString => p.1)).comp hfirst
  have hcentres := pinnedChordContextCenters_computable.comp hstring
  have hargs := hcentres.pair (hprecision.pair hsecond)
  have hnormal := rationalNormalFromCenters_computable.comp hargs
  have hcode := (rationalEuclideanVectorCode_computable 2).comp hnormal
  exact hcode.of_eq (fun _ => rfl)

/-- Both orientations of the rational chord normal are encoded
in one total string. Stull, Lemma 29, equation (40); the sign
choice is retained rather than assumed from rational centres. -/
def pinnedChordNormalsCode (r : ℕ) (ctx : BitString) : BitString :=
  pairCode (pinnedChordNormalCode r ctx false)
    (pinnedChordNormalCode r ctx true)

/-- Both rational normal orientations can be computed uniformly.
Stull, Lemma 29, equation (40). -/
theorem pinnedChordNormalsCode_computable :
    Computable (fun u : ℕ × BitString =>
      pinnedChordNormalsCode u.1 u.2) := by
  have hfalseArgs :=
    (Computable.id : Computable
      (fun u : ℕ × BitString => u)).pair
        (Computable.const false)
  have htrueArgs :=
    (Computable.id : Computable
      (fun u : ℕ × BitString => u)).pair
        (Computable.const true)
  have hfalse := pinnedChordNormalCode_computable.comp hfalseArgs
  have htrue := pinnedChordNormalCode_computable.comp htrueArgs
  have h := pairCode_computable.comp (hfalse.pair htrue)
  exact h.of_eq (fun _ => rfl)

/-- A total chord-code decoder returns a rational midpoint,
both possible oriented normals, and a separately supplied point
code. This records exactly the geometric information obtainable
from the input, without identifying that point code with x.
Stull, Lemma 29, equations (39)--(42). -/
def pinnedChordDecoder
    (r : ℕ) (ctx output : BitString) : BitString :=
  pairCode (pinnedChordMidpointCode ctx)
    (pairCode (pinnedChordNormalsCode r ctx) output)

/-- The chord coding operation is total computable.
Stull, Lemma 29, equations (39)--(42). -/
theorem pinnedChordDecoder_computable :
    Computable (fun u : (ℕ × BitString) × BitString =>
      pinnedChordDecoder u.1.1 u.1.2 u.2) := by
  let T := (ℕ × BitString) × BitString
  have hpair : Computable (fun u : T => u.1) :=
    Computable.fst
  have houtput : Computable (fun u : T => u.2) :=
    Computable.snd
  have hprecision : Computable (fun u : T => u.1.1) :=
    (Computable.fst : Computable
      (fun p : ℕ × BitString => p.1)).comp hpair
  have hcontext : Computable (fun u : T => u.1.2) :=
    (Computable.snd : Computable
      (fun p : ℕ × BitString => p.2)).comp hpair
  have hmid := pinnedChordMidpointCode_computable.comp hcontext
  have hnormals := pinnedChordNormalsCode_computable.comp
    (hprecision.pair hcontext)
  have htail := pairCode_computable.comp (hnormals.pair houtput)
  have h := pairCode_computable.comp (hmid.pair htail)
  exact h.of_eq (fun _ => rfl)

/-- The midpoint field of the chord decoder is the exact
rational midpoint. Stull, Lemma 29, equation (39). -/
theorem pinnedChordDecoder_midpoint
    (qy qz : Fin 2 → ℚ) (r : ℕ) (output : BitString) :
    rationalEuclideanVectorDecode 2
      (decodeFirst (pinnedChordDecoder r
        (pairCode (rationalEuclideanVectorCode 2 qy)
          (rationalEuclideanVectorCode 2 qz)) output)) =
      pinnedChordRationalMidpoint qy qz := by
  simp [pinnedChordDecoder, pinnedChordMidpointCode,
    pinnedChordContextCenters, decodeFirst_pairCode, decodeSecond_pairCode]

/-- The midpoint field is within dyadic precision r of
the true chord midpoint when both rational input centres
are within dyadic precision r.
Stull, Lemma 29, equation (39). -/
theorem pinnedChordDecoder_midpoint_accuracy
    (qy qz : Fin 2 → ℚ) (y z : PlanePoint)
    (r : ℕ) (output : BitString)
    (hy : dist (rationalEuclideanPoint qy) y < dyadicRadius r)
    (hz : dist (rationalEuclideanPoint qz) z < dyadicRadius r) :
    dist
      (rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2
          (decodeFirst (pinnedChordDecoder r
            (pairCode (rationalEuclideanVectorCode 2 qy)
              (rationalEuclideanVectorCode 2 qz)) output))))
      (pinnedChordMidpoint y z) < dyadicRadius r := by
  rw [pinnedChordDecoder_midpoint, pinnedChordRationalMidpoint_real]
  have hstab := pinnedChordMidpoint_stability
    (rationalEuclideanPoint qy) (rationalEuclideanPoint qz) y z
  linarith only [hstab, hy, hz]

/-- The two normal fields contain an orientation with the
uniform annular reconstruction error
32·2^(k-1)/2^r.
Stull, Lemma 29, equation (40); Lutz–Stull (2018), Lemma 9. -/
theorem pinnedChordDecoder_normal_accuracy
    (y z : PlanePoint) (hyz : y ≠ z)
    (qy qz : Fin 2 → ℚ) (r k : ℕ)
    (hk : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hlow : dyadicRadius k ≤ dist y z)
    (hhigh : dist y z < dyadicRadius (k - 1))
    (hy : dist (rationalEuclideanPoint qy) y ≤ dyadicRadius r)
    (hz : dist (rationalEuclideanPoint qz) z ≤ dyadicRadius r) :
    ∃ sign : Bool,
      ‖rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2
          (pinnedChordNormalCode r
            (pairCode (rationalEuclideanVectorCode 2 qy)
              (rationalEuclideanVectorCode 2 qz)) sign)) -
          pinnedChordPerpendicular y z‖ ≤
        32 * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ r := by
  obtain ⟨sign, hsign⟩ :=
    pinnedChordPerpendicular_from_centers
      y z hyz qy qz r k hk hkr hlow hhigh hy hz
  refine ⟨sign, ?_⟩
  simpa only [pinnedChordNormalCode, pinnedChordContextCenters,
    decodeFirst_pairCode, decodeSecond_pairCode,
    rationalEuclideanVectorDecode_code] using hsign

/-- The decoder's last field is precisely the supplied point code.
It is not determined by the scalar projection data.
Stull, Lemma 29, equation (38). -/
theorem pinnedChordDecoder_output
    (r : ℕ) (ctx output : BitString) :
    decodeSecond (decodeSecond (pinnedChordDecoder r ctx output)) =
      output := by
  simp [pinnedChordDecoder, decodeSecond_pairCode]

/-- The chord direction and perpendicular direction have
orthogonal projections; Stull, Lemma 29, equation (40). -/
theorem pinnedChordDirection_perpendicular
    (y z : PlanePoint) :
    inner ℝ (pinnedChordDirection y z)
      (pinnedChordPerpendicular y z) = 0 := by
  change inner ℝ (pinnedChordDirection y z)
    (planarRotation (pinnedChordDirection y z)) = 0
  exact planarRotation_inner_self _

/-- Projection along the chord direction is not injective:
zero and the perpendicular unit vector project to the same
scalar but have distance one. Stull, Lemma 29, equation (38),
requires another point-description program for this reason. -/
theorem pinnedChordProjection_noninjective
    (y z : PlanePoint) (hyz : y ≠ z) :
    projectionScalar (pinnedChordDirection y z) (0 : PlanePoint) =
        projectionScalar (pinnedChordDirection y z)
          (pinnedChordPerpendicular y z) ∧
      dist (0 : PlanePoint) (pinnedChordPerpendicular y z) = 1 := by
  constructor
  · change inner ℝ (pinnedChordDirection y z) (0 : PlanePoint) =
      inner ℝ (pinnedChordDirection y z) (pinnedChordPerpendicular y z)
    rw [pinnedChordDirection_perpendicular]
    simp
  · rw [dist_eq_norm, zero_sub, norm_neg,
      pinnedChordPerpendicular_unit y z hyz]

/-- No rational or real output centre can be simultaneously within
precision r of two targets separated by at least 2·2^(-r).
Stull, Lemma 29, equation (38), necessity of the second program. -/
theorem pinnedChord_no_common_output
    (q x₀ x₁ : PlanePoint) (r : ℕ)
    (hsep : 2 * dyadicRadius r ≤ dist x₀ x₁) :
    ¬ (dist q x₀ < dyadicRadius r ∧
        dist q x₁ < dyadicRadius r) := by
  rintro ⟨h₀, h₁⟩
  have h₀' : dist x₀ q < dyadicRadius r := by
    simpa only [dist_comm] using h₀
  have htri := dist_triangle x₀ q x₁
  linarith only [hsep, h₀', h₁, htri]

/-- For any nondegenerate chord and precision 3, a common
projected-coordinate description cannot specify an output
within 2^(-3) of both points in the same projection fibre.
Stull, Lemma 29, equations (38)--(42). -/
theorem pinnedChord_projection_data_insufficient
    (y z : PlanePoint) (hyz : y ≠ z) (q : PlanePoint) :
    ¬ (dist q (0 : PlanePoint) < dyadicRadius 3 ∧
       dist q (pinnedChordPerpendicular y z) < dyadicRadius 3) := by
  have hsep :
      2 * dyadicRadius 3 ≤
        dist (0 : PlanePoint) (pinnedChordPerpendicular y z) := by
    rw [(pinnedChordProjection_noninjective y z hyz).2]
    norm_num [dyadicRadius]
  exact pinnedChord_no_common_output q 0
    (pinnedChordPerpendicular y z) 3 hsep

end

end Kolmogorov.PointToSet
