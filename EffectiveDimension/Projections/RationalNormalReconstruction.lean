/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.NormalRecovery
import EffectiveDimension.Line.AdvisedPrecisionSymmetry
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Computability.Primrec.List
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational normal reconstruction from two planar centers

The geometric part of Lutz–Stull (2018), Lemma 9, with the
finite-advice convention of Lutz–Stull (2020), Lemma 3.3.

The integer square-root and rational dyadic-floor operations
are effective, so the reconstruction uses no real-number oracle.
The sign is a single bit. The advice string is not an input to
this reconstruction and must remain a condition in applications.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped RealInnerProductSpace

noncomputable section

/-- Squared rational Euclidean length of a planar vector.
Lutz–Stull (2018), Lemma 9, finite rational approximation. -/
def rationalPlanarSquaredNorm (v : Fin 2 → ℚ) : ℚ :=
  (v 0) ^ 2 + (v 1) ^ 2

private theorem rationalPlanarSquaredNorm_nonneg (v : Fin 2 → ℚ) :
    0 ≤ rationalPlanarSquaredNorm v := by
  unfold rationalPlanarSquaredNorm
  positivity

private theorem rationalPlanarSquaredNorm_computable :
    Computable rationalPlanarSquaredNorm := by
  have hzeroRaw := Computable.fin_app.comp
    (Computable.id : Computable (fun v : Fin 2 → ℚ => v))
    (Computable.const (0 : Fin 2))
  have hzero : Computable (fun v : Fin 2 → ℚ => v 0) :=
    hzeroRaw.of_eq (fun _ => rfl)
  have honeRaw := Computable.fin_app.comp
    (Computable.id : Computable (fun v : Fin 2 → ℚ => v))
    (Computable.const (1 : Fin 2))
  have hone : Computable (fun v : Fin 2 → ℚ => v 1) :=
    honeRaw.of_eq (fun _ => rfl)
  have hzeroSqRaw := computable₂_ratMul.comp hzero hzero
  have hzeroSq : Computable (fun v : Fin 2 → ℚ => v 0 * v 0) :=
    hzeroSqRaw.of_eq (fun _ => rfl)
  have honeSqRaw := computable₂_ratMul.comp hone hone
  have honeSq : Computable (fun v : Fin 2 → ℚ => v 1 * v 1) :=
    honeSqRaw.of_eq (fun _ => rfl)
  have hsumRaw := computable₂_ratAdd.comp hzeroSq honeSq
  exact hsumRaw.of_eq
    (fun v => by simp only [rationalPlanarSquaredNorm, pow_two])

/-- A positive upper dyadic approximation to the square root
of a nonnegative rational. The integer square root is taken
after multiplying by 2^(2r). Lutz–Stull (2018), Lemma 9. -/
def rationalDyadicSqrtUpper (t : ℚ) (r : ℕ) : ℚ :=
  ((Nat.sqrt (ratDyadicFloor t (r + r)) + 1 : ℕ) : ℚ) /
    ((2 ^ r : ℕ) : ℚ)

/-- The dyadic square-root bound is computable uniformly in a rational
radicand and a natural precision; it needs no real-number oracle. -/
theorem rationalDyadicSqrtUpper_computable :
    Computable (fun p : ℚ × ℕ => rationalDyadicSqrtUpper p.1 p.2) := by
  have hprec : Computable (fun p : ℚ × ℕ => p.2 + p.2) :=
    Primrec.nat_add.to_comp.comp Computable.snd Computable.snd
  have hfloor : Computable (fun p : ℚ × ℕ => ratDyadicFloor p.1 (p.2+p.2)) :=
    computable_ratDyadicFloor.comp Computable.fst hprec
  have hroot : Computable (fun p : ℚ × ℕ => Nat.sqrt (ratDyadicFloor p.1 (p.2+p.2))) :=
    Primrec.nat_sqrt.to_comp.comp hfloor
  have hsucc : Computable
      (fun p : ℚ × ℕ => Nat.sqrt (ratDyadicFloor p.1 (p.2+p.2)) + 1) :=
    Computable.succ.comp hroot
  have hnum : Computable
      (fun p : ℚ × ℕ => ((Nat.sqrt (ratDyadicFloor p.1 (p.2+p.2)) + 1 : ℕ) : ℤ)) :=
    ComputableReals.primrec_natCastInt.to_comp.comp hsucc
  have hden : Computable (fun p : ℚ × ℕ => (2 ^ p.2 : ℕ)) :=
    comp_pow.comp Computable.snd
  refine computable_of_num_den hnum hden (fun p => Nat.two_pow_pos p.2) ?_
  intro p
  simp only [rationalDyadicSqrtUpper]
  push_cast
  ring

/-- The multiplicative reciprocal of the dyadic norm bound,
represented directly as a quotient with a positive natural
denominator. Lutz–Stull (2018), Lemma 9. -/
def rationalNormalScale (v : Fin 2 → ℚ) (r : ℕ) : ℚ :=
  ((2 ^ r : ℕ) : ℚ) /
    ((Nat.sqrt (ratDyadicFloor (rationalPlanarSquaredNorm v)
      (r + r)) + 1 : ℕ) : ℚ)

private theorem rationalNormalScale_computable :
    Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      rationalNormalScale p.1 p.2) := by
  have hsecond : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.2) :=
    (Computable.snd : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.2))
  have hsumRaw := Primrec.nat_add.to_comp.comp hsecond hsecond
  have hsum : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.2 + p.2) :=
    hsumRaw.of_eq (fun _ => rfl)
  have hfirstRaw := rationalPlanarSquaredNorm_computable.comp
    (Computable.fst : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.1))
  have hfirst : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      rationalPlanarSquaredNorm p.1) :=
    hfirstRaw.of_eq (fun _ => rfl)
  have hfloorRaw := computable_ratDyadicFloor.comp hfirst hsum
  have hfloor : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      ratDyadicFloor (rationalPlanarSquaredNorm p.1) (p.2 + p.2)) :=
    hfloorRaw.of_eq (fun _ => rfl)
  have hrootRaw := Primrec.nat_sqrt.to_comp.comp hfloor
  have hroot : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      Nat.sqrt (ratDyadicFloor (rationalPlanarSquaredNorm p.1)
        (p.2 + p.2))) :=
    hrootRaw.of_eq (fun _ => rfl)
  have hdenRaw := Computable.succ.comp hroot
  have hden : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      Nat.sqrt (ratDyadicFloor (rationalPlanarSquaredNorm p.1)
        (p.2 + p.2)) + 1) :=
    hdenRaw.of_eq (fun _ => rfl)
  have hpowRaw := comp_pow.comp hsecond
  have hpow : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      (2 ^ p.2 : ℕ)) :=
    hpowRaw.of_eq (fun _ => rfl)
  have hnumRaw := ComputableReals.primrec_natCastInt.to_comp.comp hpow
  have hnum : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      ((2 ^ p.2 : ℕ) : ℤ)) :=
    hnumRaw.of_eq (fun _ => rfl)
  refine computable_of_num_den hnum hden
    (fun _ => Nat.succ_pos _) ?_
  intro p
  simp only [rationalNormalScale]
  push_cast
  ring

/-- The right-angle rotated chord, scaled by the computable
positive rational denominator. The resulting rational vector
does not require a sign choice. Lutz–Stull (2018), Lemma 9. -/
def rationalPlanarNormal (v : Fin 2 → ℚ) (r : ℕ) : Fin 2 → ℚ :=
  fun i =>
    (if i = 0 then -(v 1) else v 0) * rationalNormalScale v r

/-- Rational normalization is computable uniformly in the
rational chord and the precision, independent of oracle and
advice. Lutz–Stull (2018), Lemma 9. -/
theorem rationalPlanarNormal_computable :
    Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      rationalPlanarNormal p.1 p.2) := by
  have hzeroRaw := Computable.fin_app.comp
    (Computable.fst : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.1))
    (Computable.const (0 : Fin 2))
  have hzero : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.1 0) :=
    hzeroRaw.of_eq (fun _ => rfl)
  have honeRaw := Computable.fin_app.comp
    (Computable.fst : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.1))
    (Computable.const (1 : Fin 2))
  have hone : Computable (fun p : (Fin 2 → ℚ) × ℕ => p.1 1) :=
    honeRaw.of_eq (fun _ => rfl)
  have hminusRaw := computable₂_ratSub.comp (Computable.const (0 : ℚ)) hone
  have hminus : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      (0 : ℚ) - p.1 1) :=
    hminusRaw.of_eq (fun _ => rfl)
  have hleftRaw := computable₂_ratMul.comp hminus rationalNormalScale_computable
  have hleft : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      (-(p.1 1)) * rationalNormalScale p.1 p.2) :=
    hleftRaw.of_eq (fun _ => by ring)
  have hrightRaw := computable₂_ratMul.comp hzero rationalNormalScale_computable
  have hright : Computable (fun p : (Fin 2 → ℚ) × ℕ =>
      p.1 0 * rationalNormalScale p.1 p.2) :=
    hrightRaw.of_eq (fun _ => rfl)
  apply computable_rational_coordinates
  intro i
  fin_cases i
  · exact hleft.of_eq (fun _ => by simp [rationalPlanarNormal])
  · exact hright.of_eq (fun _ => by simp [rationalPlanarNormal])

private def rationalPlanarChord (q₁ q₂ : Fin 2 → ℚ) :
    Fin 2 → ℚ :=
  fun i => q₂ i - q₁ i

private theorem rationalPlanarChord_computable :
    Computable (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) =>
      rationalPlanarChord p.1 p.2) := by
  apply computable_rational_coordinates
  intro i
  have hfirstRaw := Computable.fin_app.comp
    (Computable.fst : Computable
      (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => p.1))
    (Computable.const i)
  have hfirst : Computable
      (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => p.1 i) :=
    hfirstRaw.of_eq (fun _ => rfl)
  have hsecondRaw := Computable.fin_app.comp
    (Computable.snd : Computable
      (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => p.2))
    (Computable.const i)
  have hsecond : Computable
      (fun p : (Fin 2 → ℚ) × (Fin 2 → ℚ) => p.2 i) :=
    hsecondRaw.of_eq (fun _ => rfl)
  have hsubRaw := computable₂_ratSub.comp hsecond hfirst
  exact hsubRaw.of_eq (fun _ => rfl)

/-- The same rational normal reconstructed from two rational
centers; the Boolean input chooses one of its two signs.
The advice condition is absent from the decoder.
Lutz–Stull (2018), Lemma 9, and Lutz–Stull (2020), Lemma 3.3. -/
def rationalNormalFromCenters
    (q₁ q₂ : Fin 2 → ℚ) (r : ℕ) (sign : Bool) : Fin 2 → ℚ :=
  if sign then
    fun i => -(rationalPlanarNormal (rationalPlanarChord q₁ q₂) r i)
  else
    rationalPlanarNormal (rationalPlanarChord q₁ q₂) r

/-- One algorithm computes both signed rational normals,
uniformly in the two rational centers and precision.
Lutz–Stull (2018), Lemma 9, rational normal recovery. -/
theorem rationalNormalFromCenters_computable :
    Computable (fun p :
      ((Fin 2 → ℚ) × (Fin 2 → ℚ)) × (ℕ × Bool) =>
      rationalNormalFromCenters p.1.1 p.1.2 p.2.1 p.2.2) := by
  let T := ((Fin 2 → ℚ) × (Fin 2 → ℚ)) × (ℕ × Bool)
  have hchordRaw :=
    rationalPlanarChord_computable.comp
      (Computable.fst : Computable (fun p : T => p.1))
  have hchord : Computable (fun p : T =>
      rationalPlanarChord p.1.1 p.1.2) :=
    hchordRaw.of_eq (fun _ => rfl)
  have hsecondRaw := (Computable.snd : Computable (fun p : T => p.2))
  have hfstRaw := (Computable.fst : Computable (fun p : ℕ × Bool => p.1))
  have hprecisionRaw := hfstRaw.comp hsecondRaw
  have hprecision : Computable (fun p : T => p.2.1) :=
    hprecisionRaw.of_eq (fun _ => rfl)
  have hnormalRaw :=
    rationalPlanarNormal_computable.comp (hchord.pair hprecision)
  have hnormal : Computable (fun p : T =>
      rationalPlanarNormal
        (rationalPlanarChord p.1.1 p.1.2) p.2.1) :=
    hnormalRaw.of_eq (fun _ => rfl)
  have hnegative : Computable (fun p : T =>
      fun i : Fin 2 =>
        -(rationalPlanarNormal
          (rationalPlanarChord p.1.1 p.1.2) p.2.1 i)) := by
    apply computable_rational_coordinates
    intro i
    have hevalRaw :=
      Computable.fin_app.comp hnormal (Computable.const i)
    have heval : Computable (fun p : T =>
        rationalPlanarNormal
          (rationalPlanarChord p.1.1 p.1.2) p.2.1 i) :=
      hevalRaw.of_eq (fun _ => rfl)
    have hnegativeRaw := computable₂_ratSub.comp
      (Computable.const (0 : ℚ)) heval
    exact hnegativeRaw.of_eq (fun _ => by ring)
  have hsndRaw := (Computable.snd : Computable (fun p : ℕ × Bool => p.2))
  have hsignRaw := hsndRaw.comp hsecondRaw
  have hsign : Computable (fun p : T => p.2.2) :=
    hsignRaw.of_eq (fun _ => rfl)
  have hcond := Computable.cond hsign hnegative hnormal
  exact hcond.of_eq (fun p => by cases p.2.2 <;> rfl)

/-- The positive rational upper bound is within one dyadic grid step. -/
theorem rationalDyadicSqrtUpper_bounds
    (t : ℚ) (ht : 0 ≤ t) (r : ℕ) :
    0 < (rationalDyadicSqrtUpper t r : ℝ) ∧
      Real.sqrt (t : ℝ) ≤ (rationalDyadicSqrtUpper t r : ℝ) ∧
      (rationalDyadicSqrtUpper t r : ℝ) - Real.sqrt (t : ℝ) ≤
        ((2 : ℝ) ^ r)⁻¹ := by
  let N : ℕ := ratDyadicFloor t (r + r)
  let J : ℕ := Nat.sqrt N
  let P : ℝ := (2 : ℝ) ^ r
  let L : ℝ := Real.sqrt (t : ℝ)
  have hP : 0 < P := by dsimp [P]; positivity
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have htr : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hfloorLo :
      (N : ℚ) ≤ t * ((2 ^ (r + r) : ℕ) : ℚ) := by
    dsimp [N]
    rw [ratDyadicFloor_eq_floor]
    exact Nat.floor_le (mul_nonneg ht (by positivity))
  have hfloorHi :
      t * ((2 ^ (r + r) : ℕ) : ℚ) < (N : ℚ) + 1 := by
    dsimp [N]
    rw [ratDyadicFloor_eq_floor]
    exact Nat.lt_floor_add_one _
  have hpowers :
      (((2 ^ (r + r) : ℕ) : ℚ) : ℝ) = P ^ 2 := by
    dsimp [P]
    push_cast
    rw [pow_add]
    ring
  have hLsq : L ^ 2 = (t : ℝ) := Real.sq_sqrt htr
  have hscale :
      ((t * ((2 ^ (r + r) : ℕ) : ℚ) : ℚ) : ℝ) = (L * P) ^ 2 := by
    rw [Rat.cast_mul, hpowers, ← hLsq]
    ring
  have hbelow : (J : ℝ) ^ 2 ≤ (L * P) ^ 2 := by
    have hnat : (J : ℝ) ^ 2 ≤ (N : ℝ) := by
      exact_mod_cast (Nat.sqrt_le' N)
    have hcast : (N : ℝ) ≤
        ((t * ((2 ^ (r + r) : ℕ) : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hfloorLo
    rw [hscale] at hcast
    exact hnat.trans hcast
  have habove : (L * P) ^ 2 ≤ ((J : ℝ) + 1) ^ 2 := by
    have hnat : N + 1 ≤ (J + 1) ^ 2 :=
      Nat.succ_le_of_lt (Nat.lt_succ_sqrt' N)
    have hnatR : ((N : ℝ) + 1) ≤ ((J : ℝ) + 1) ^ 2 := by
      exact_mod_cast hnat
    have hcast : ((t * ((2 ^ (r + r) : ℕ) : ℚ) : ℚ) : ℝ)
        < (N : ℝ) + 1 := by
      exact_mod_cast hfloorHi
    rw [hscale] at hcast
    exact (le_of_lt hcast).trans hnatR
  have hJbelow : (J : ℝ) ≤ L * P :=
    (sq_le_sq₀ (by positivity)
      (mul_nonneg hL hP.le)).mp hbelow
  have hJabove : L * P ≤ (J : ℝ) + 1 :=
    (sq_le_sq₀ (mul_nonneg hL hP.le)
      (by positivity)).mp habove
  have hUpper :
      (rationalDyadicSqrtUpper t r : ℝ) =
        ((J : ℝ) + 1) / P := by
    simp only [rationalDyadicSqrtUpper, Rat.cast_div]
    have hnum :
        (((Nat.sqrt (ratDyadicFloor t (r + r)) + 1 : ℕ) : ℚ) : ℝ) =
          (J : ℝ) + 1 := by
      simp [J, N]
    have hden :
        (((2 ^ r : ℕ) : ℚ) : ℝ) = P := by
      dsimp [P]
      norm_cast
    rw [hnum, hden]
  have hpos : 0 < (rationalDyadicSqrtUpper t r : ℝ) := by
    rw [hUpper]
    positivity
  have hleft : L ≤ (rationalDyadicSqrtUpper t r : ℝ) := by
    rw [hUpper]
    exact (le_div_iff₀ hP).mpr hJabove
  have hright :
      (rationalDyadicSqrtUpper t r : ℝ) ≤ L + P⁻¹ := by
    rw [hUpper]
    have hsmall : (J : ℝ) / P ≤ L :=
      (div_le_iff₀ hP).mpr hJbelow
    calc
      ((J : ℝ) + 1) / P = (J : ℝ) / P + P⁻¹ := by
        rw [add_div, one_div]
      _ ≤ L + P⁻¹ := add_le_add hsmall le_rfl
  refine ⟨hpos, hleft, ?_⟩
  change (rationalDyadicSqrtUpper t r : ℝ) - L ≤ P⁻¹
  linarith only [hright]

/-- Absolute-error form for the rational line-circle branch evaluator. -/
theorem rationalDyadicSqrtUpper_abs_error {t : ℚ} (ht : 0 ≤ t) (r : ℕ) :
    |Real.sqrt (t : ℝ) - (rationalDyadicSqrtUpper t r : ℝ)| ≤ (2 : ℝ)^(-(r : ℤ)) := by
  obtain ⟨_, hlo, hhi⟩ := rationalDyadicSqrtUpper_bounds t ht r
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo), zpow_neg, zpow_natCast]
  exact hhi


private theorem rationalPlanarSquaredNorm_real (v : Fin 2 → ℚ) :
    (rationalPlanarSquaredNorm v : ℝ) =
      ‖rationalEuclideanPoint v‖ ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq (rationalEuclideanPoint v)
  simpa only [rationalPlanarSquaredNorm, Rat.cast_add, Rat.cast_pow,
    Fin.sum_univ_two, rationalEuclideanPoint_apply] using h.symm

private theorem rationalNormalScale_real
    (v : Fin 2 → ℚ) (r : ℕ) :
    (rationalNormalScale v r : ℝ) =
      (rationalDyadicSqrtUpper (rationalPlanarSquaredNorm v) r : ℝ)⁻¹ := by
  have hpositive :
      (0 : ℝ) < ((Nat.sqrt (ratDyadicFloor
        (rationalPlanarSquaredNorm v) (r + r)) + 1 : ℕ) : ℝ) := by
    positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  simp only [rationalNormalScale, rationalDyadicSqrtUpper,
    Rat.cast_div, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp [ne_of_gt hpositive, ne_of_gt hpow]

private theorem rationalPlanarNormal_real
    (v : Fin 2 → ℚ) (r : ℕ) :
    rationalEuclideanPoint (rationalPlanarNormal v r) =
      (rationalDyadicSqrtUpper (rationalPlanarSquaredNorm v) r : ℝ)⁻¹ •
        planarRotation (rationalEuclideanPoint v) := by
  have hscale := rationalNormalScale_real v r
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [rationalPlanarNormal, rationalEuclideanPoint,
      planarRotation, hscale, smul_eq_mul] <;> ring

/-- For a nonzero rational chord, its computably normalized
right-angle rotation differs from the exact Euclidean unit
normal by at most 2^(-r) divided by the chord length.
Lutz–Stull (2018), Lemma 9, rational approximation. -/
theorem rationalPlanarNormal_error
    (v : Fin 2 → ℚ) (hv : rationalEuclideanPoint v ≠ 0)
    (r : ℕ) :
    ‖rationalEuclideanPoint (rationalPlanarNormal v r) -
        (‖rationalEuclideanPoint v‖)⁻¹ •
          planarRotation (rationalEuclideanPoint v)‖ ≤
      ((2 : ℝ) ^ r)⁻¹ / ‖rationalEuclideanPoint v‖ := by
  let a := rationalEuclideanPoint v
  let m : ℝ := ‖a‖
  let U : ℝ :=
    (rationalDyadicSqrtUpper (rationalPlanarSquaredNorm v) r : ℝ)
  have hm : 0 < m := norm_pos_iff.mpr hv
  have hroot : Real.sqrt (rationalPlanarSquaredNorm v : ℝ) = m := by
    rw [rationalPlanarSquaredNorm_real]
    exact Real.sqrt_sq (norm_nonneg _)
  obtain ⟨hUpos, hUle, hUerr⟩ :=
    rationalDyadicSqrtUpper_bounds
      (rationalPlanarSquaredNorm v)
      (rationalPlanarSquaredNorm_nonneg v) r
  rw [hroot] at hUle hUerr
  have hmono : U⁻¹ ≤ m⁻¹ := inv_anti₀ hm hUle
  have habs : |U⁻¹ - m⁻¹| * m = (U - m) / U := by
    calc
      |U⁻¹ - m⁻¹| * m = (m⁻¹ - U⁻¹) * m := by
        rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
        ring
      _ = 1 - m * U⁻¹ := by
        rw [sub_mul, inv_mul_cancel₀ (ne_of_gt hm)]
        ring
      _ = (U - m) / U := by
        rw [sub_div, div_self (ne_of_gt hUpos), div_eq_mul_inv]
  have hdelta : 0 ≤ ((2 : ℝ) ^ r)⁻¹ := by positivity
  have hquot :
      (U - m) / U ≤ ((2 : ℝ) ^ r)⁻¹ / m := by
    apply (div_le_div_iff₀ hUpos hm).mpr
    calc
      (U - m) * m ≤ ((2 : ℝ) ^ r)⁻¹ * m :=
        mul_le_mul_of_nonneg_right hUerr hm.le
      _ ≤ ((2 : ℝ) ^ r)⁻¹ * U :=
        mul_le_mul_of_nonneg_left hUle hdelta
  rw [rationalPlanarNormal_real]
  change ‖U⁻¹ • planarRotation a - m⁻¹ • planarRotation a‖ ≤ _
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, planarRotation_norm]
  change |U⁻¹ - m⁻¹| * m ≤ ((2 : ℝ) ^ r)⁻¹ / m
  rw [habs]
  exact hquot

private theorem rationalPlanarNormal_norm_le_one
    (v : Fin 2 → ℚ) (r : ℕ) :
    ‖rationalEuclideanPoint (rationalPlanarNormal v r)‖ ≤ 1 := by
  let a := rationalEuclideanPoint v
  let m : ℝ := ‖a‖
  let U : ℝ :=
    (rationalDyadicSqrtUpper (rationalPlanarSquaredNorm v) r : ℝ)
  have hroot : Real.sqrt (rationalPlanarSquaredNorm v : ℝ) = m := by
    rw [rationalPlanarSquaredNorm_real]
    exact Real.sqrt_sq (norm_nonneg _)
  obtain ⟨hUpos, hUle, _⟩ :=
    rationalDyadicSqrtUpper_bounds
      (rationalPlanarSquaredNorm v)
      (rationalPlanarSquaredNorm_nonneg v) r
  rw [hroot] at hUle
  rw [rationalPlanarNormal_real]
  change ‖U⁻¹ • planarRotation a‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hUpos, planarRotation_norm]
  change U⁻¹ * m ≤ 1
  calc
    U⁻¹ * m ≤ U⁻¹ * U :=
      mul_le_mul_of_nonneg_left hUle (inv_nonneg.mpr hUpos.le)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hUpos)

private theorem rationalNormalFromCenters_real
    (q₁ q₂ : Fin 2 → ℚ) (r : ℕ) (sign : Bool) :
    rationalEuclideanPoint (rationalNormalFromCenters q₁ q₂ r sign) =
      (if sign then -rationalEuclideanPoint
          (rationalPlanarNormal (rationalPlanarChord q₁ q₂) r)
        else rationalEuclideanPoint
          (rationalPlanarNormal (rationalPlanarChord q₁ q₂) r)) := by
  cases sign
  · rfl
  · apply PiLp.ext
    intro i
    simp [rationalNormalFromCenters, rationalEuclideanPoint]

/-- When the desired precision is no finer than two bits past
the annulus depth, either sign has a trivial uniform normal
error bound. Lutz–Stull (2018), Lemma 9, coarse-precision case. -/
theorem rationalNormalFromCenters_coarse_bound
    (q₁ q₂ : Fin 2 → ℚ) (e : PlanePoint) (he : ‖e‖ = 1)
    (k r : ℕ) (hrk : r ≤ k + 2) (sign : Bool) :
    ‖rationalEuclideanPoint (rationalNormalFromCenters q₁ q₂ r sign) - e‖ ≤
      32 * (2 : ℝ) ^ k / (2 : ℝ) ^ r := by
  have hnorm :
      ‖rationalEuclideanPoint (rationalNormalFromCenters q₁ q₂ r sign)‖ ≤ 1 := by
    rw [rationalNormalFromCenters_real]
    cases sign with
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact rationalPlanarNormal_norm_le_one (rationalPlanarChord q₁ q₂) r
    | true =>
        simpa only [ite_true, norm_neg] using
          (rationalPlanarNormal_norm_le_one (rationalPlanarChord q₁ q₂) r)
  have htwo :
      ‖rationalEuclideanPoint
          (rationalNormalFromCenters q₁ q₂ r sign) - e‖ ≤ 2 := by
    calc
      _ ≤ ‖rationalEuclideanPoint
          (rationalNormalFromCenters q₁ q₂ r sign)‖ + ‖e‖ :=
        norm_sub_le _ _
      _ ≤ 2 := by linarith only [hnorm, he]
  have hpow : (2 : ℝ) ^ r ≤ 4 * (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (k + 2) :=
        pow_le_pow_right₀ (by norm_num) hrk
      _ = 4 * (2 : ℝ) ^ k := by
        rw [pow_add]
        ring
  have hp : 0 < (2 : ℝ) ^ r := by positivity
  have hk : 0 < (2 : ℝ) ^ k := by positivity
  have hlarge : 2 ≤ 32 * (2 : ℝ) ^ k / (2 : ℝ) ^ r := by
    apply (le_div_iff₀ hp).mpr
    nlinarith only [hpow, hk]
  exact htwo.trans hlarge

/-- A pair of dyadically accurate rational centers on one
scalar-projection fibre reconstructs its unit normal, up to
one sign bit, at error C*2^(k-r) with C=32. The assumption
k+3 ≤ r gives the separated-precision case.
Lutz–Stull (2018), Lemma 9. -/
theorem rationalNormalFromCenters_stability
    (z w e : PlanePoint) (q₁ q₂ : Fin 2 → ℚ)
    (he : ‖e‖ = 1)
    (hprojection : projectionScalar e z = projectionScalar e w)
    (k r : ℕ)
    (hq₁ : ‖rationalEuclideanPoint q₁ - w‖ ≤ ((2 : ℝ) ^ r)⁻¹)
    (hq₂ : ‖rationalEuclideanPoint q₂ - z‖ ≤ ((2 : ℝ) ^ r)⁻¹)
    (hlow : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ‖z - w‖)
    (hhigh : ‖z - w‖ < ((2 : ℝ) ^ k)⁻¹)
    (hkr : k + 3 ≤ r) :
    ∃ sign : Bool,
      ‖rationalEuclideanPoint
        (rationalNormalFromCenters q₁ q₂ r sign) - e‖ ≤
        32 * (2 : ℝ) ^ k / (2 : ℝ) ^ r := by
  let a := rationalEuclideanPoint q₂
  let b := rationalEuclideanPoint q₁
  let v := rationalPlanarChord q₁ q₂
  have hvpoint : rationalEuclideanPoint v = a - b := by
    apply PiLp.ext
    intro i
    simp [v, rationalPlanarChord, a, b, rationalEuclideanPoint]
  have hvnonzero : a - b ≠ 0 := by
    exact (planar_normal_stability z w e a b he hprojection
      k r hq₂ hq₁ hlow hhigh hkr).1
  obtain ⟨σ, hσ, hstability⟩ :=
    (planar_normal_stability z w e a b he hprojection
      k r hq₂ hq₁ hlow hhigh hkr).2
  have hpow : 8 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ r := by
    have hh : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) hkr
    rw [pow_add] at hh
    norm_num at hh
    nlinarith only [hh]
  have hrpos : 0 < (2 : ℝ) ^ r := by positivity
  have hkpos : 0 < (2 : ℝ) ^ k := by positivity
  have hsmall :
      2 / (2 : ℝ) ^ r ≤ 1 / (4 * (2 : ℝ) ^ k) := by
    apply (div_le_div_iff₀ hrpos (by positivity)).mpr
    nlinarith only [hpow]
  have hdiff : ‖(a - b) - (z - w)‖ ≤ 2 / (2 : ℝ) ^ r := by
    have heq : (a - b) - (z - w) = (a - z) - (b - w) := by
      abel
    rw [heq]
    calc
      _ ≤ ‖a - z‖ + ‖b - w‖ := norm_sub_le _ _
      _ ≤ ((2 : ℝ) ^ r)⁻¹ + ((2 : ℝ) ^ r)⁻¹ :=
        add_le_add hq₂ hq₁
      _ = 2 / (2 : ℝ) ^ r := by ring
  have hnormtri : ‖z - w‖ ≤ ‖a - b‖ + 2 / (2 : ℝ) ^ r := by
    calc
      ‖z - w‖ = ‖(a - b) - ((a - b) - (z - w))‖ := by
        congr 1
        abel
      _ ≤ ‖a - b‖ + ‖(a - b) - (z - w)‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + 2 / (2 : ℝ) ^ r :=
        add_le_add le_rfl hdiff
  have hlow' : 1 / (2 * (2 : ℝ) ^ k) ≤ ‖z - w‖ := by
    simpa only [pow_succ, mul_comm, one_div] using hlow
  have hmin : 1 / (4 * (2 : ℝ) ^ k) ≤ ‖a - b‖ := by
    have hident :
        1 / (2 * (2 : ℝ) ^ k) =
          2 * (1 / (4 * (2 : ℝ) ^ k)) := by
      field_simp
      ring
    rw [hident] at hlow'
    linarith only [hlow', hnormtri, hsmall]
  have hmpos : 0 < ‖a - b‖ :=
    lt_of_lt_of_le (by positivity) hmin
  have hinv : ‖a - b‖⁻¹ ≤ 4 * (2 : ℝ) ^ k := by
    have hi :=
      inv_anti₀ (show 0 < 1 / (4 * (2 : ℝ) ^ k) by positivity)
        hmin
    simpa only [one_div, inv_inv] using hi
  have hnormalApprox :
      ‖rationalEuclideanPoint (rationalPlanarNormal v r) -
          (‖a - b‖)⁻¹ • planarRotation (a - b)‖ ≤
        ((2 : ℝ) ^ r)⁻¹ / ‖a - b‖ := by
    simpa only [hvpoint] using
      rationalPlanarNormal_error v (by simpa [hvpoint] using hvnonzero) r
  have hboundApprox :
      ((2 : ℝ) ^ r)⁻¹ / ‖a - b‖ ≤
        4 * (2 : ℝ) ^ k / (2 : ℝ) ^ r := by
    rw [div_eq_mul_inv]
    have hh := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ ((2 : ℝ) ^ r)⁻¹ by positivity)
    convert hh using 1; ring
  have hboundStable :
      (2 : ℝ) ^ (k + 3) / (2 : ℝ) ^ r =
        8 * (2 : ℝ) ^ k / (2 : ℝ) ^ r := by
    rw [pow_add]
    ring
  have hσabs : |σ| = 1 := by
    rcases hσ with hs | hs
    · rw [hs]; norm_num
    · rw [hs]; norm_num
  have hsigned :
      ∃ sign : Bool,
        rationalEuclideanPoint
          (rationalNormalFromCenters q₁ q₂ r sign) =
          σ • rationalEuclideanPoint (rationalPlanarNormal v r) := by
    rcases hσ with hs | hs
    · refine ⟨false, ?_⟩
      subst σ
      simp [rationalNormalFromCenters, v]
    · refine ⟨true, ?_⟩
      subst σ
      rw [rationalNormalFromCenters_real]
      simp only [ite_true, neg_one_smul, v]
  obtain ⟨sign, hsign⟩ := hsigned
  refine ⟨sign, ?_⟩
  rw [hsign]
  have hdecomp :
      σ • rationalEuclideanPoint (rationalPlanarNormal v r) - e =
        σ • (rationalEuclideanPoint (rationalPlanarNormal v r) -
          (‖a - b‖)⁻¹ • planarRotation (a - b)) +
          (σ • ((‖a - b‖)⁻¹ • planarRotation (a - b)) - e) := by
    rw [smul_sub]
    abel
  rw [hdecomp]
  calc
    _ ≤ ‖σ • (rationalEuclideanPoint (rationalPlanarNormal v r) -
          (‖a - b‖)⁻¹ • planarRotation (a - b))‖ +
        ‖σ • ((‖a - b‖)⁻¹ • planarRotation (a - b)) - e‖ :=
      norm_add_le _ _
    _ ≤ 4 * (2 : ℝ) ^ k / (2 : ℝ) ^ r +
        (2 : ℝ) ^ (k + 3) / (2 : ℝ) ^ r := by
      have hscaled :
          ‖σ • (rationalEuclideanPoint (rationalPlanarNormal v r) -
            (‖a - b‖)⁻¹ • planarRotation (a - b))‖ ≤
            4 * (2 : ℝ) ^ k / (2 : ℝ) ^ r := by
        rw [norm_smul, Real.norm_eq_abs, hσabs, one_mul]
        exact hnormalApprox.trans hboundApprox
      exact add_le_add hscaled hstability
    _ ≤ 32 * (2 : ℝ) ^ k / (2 : ℝ) ^ r := by
      rw [hboundStable]
      have hp : 0 ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ r := by positivity
      calc
        4 * (2 : ℝ) ^ k / (2 : ℝ) ^ r +
            8 * (2 : ℝ) ^ k / (2 : ℝ) ^ r =
          12 * ((2 : ℝ) ^ k / (2 : ℝ) ^ r) := by ring
        _ ≤ 32 * ((2 : ℝ) ^ k / (2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 32) hp
        _ = 32 * (2 : ℝ) ^ k / (2 : ℝ) ^ r := by ring

end

end Kolmogorov.PointToSet
