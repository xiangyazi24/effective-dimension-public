/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.BlockSwap
import EffectiveDimension.Euclidean.PointChainComparison
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective point dimensions under rational Euclidean shears

The involution taking two coordinate blocks to the first block and
the difference of the blocks is computable on rational ideal centers.
Its Euclidean Lipschitz constant is at most two. Finitely many
dyadic refinements of a coarse rational grid give a center inside
the sheared point's precision ball. The resulting logarithmic
precision overhead vanishes in both effective point dimensions.

Neil Lutz, *Fractal Intersections and Products via Algorithmic
Dimension*, MFCS 2017, Section 5, intersection argument;
Lutz–Lutz (2018), Theorem 3, rational-center coding.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- Shearing two rational coordinate blocks by replacing the second
block with their difference. Lutz (2017), Section 5. -/
def euclideanShearRational (n : ℕ)
    (p : Fin (n + n) → ℚ) : Fin (n + n) → ℚ :=
  Fin.append
    (fun i : Fin n => p (Fin.castAdd n i))
    (fun i : Fin n => p (Fin.castAdd n i) - p (Fin.natAdd n i))

/-- The rational block shear is computable coordinatewise.
Lutz (2017), Section 5, rational coordinate transformations. -/
theorem euclideanShearRational_computable (n : ℕ) :
    Computable (euclideanShearRational n) := by
  have hc : ∀ j : Fin (n + n),
      Computable (fun p : Fin (n + n) → ℚ =>
        euclideanShearRational n p j) := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      have h := Computable.fin_app.comp
        (Computable.id : Computable
          (fun p : Fin (n + n) → ℚ => p))
        (Computable.const (Fin.castAdd n i))
      simpa only [id_eq, euclideanShearRational, Fin.append_left] using h
    · intro i
      have hl : Computable
          (fun p : Fin (n + n) → ℚ => p (Fin.castAdd n i)) :=
        Computable.fin_app.comp Computable.id
          (Computable.const (Fin.castAdd n i))
      have hr : Computable
          (fun p : Fin (n + n) → ℚ => p (Fin.natAdd n i)) :=
        Computable.fin_app.comp Computable.id
          (Computable.const (Fin.natAdd n i))
      have h := computable₂_ratSub.comp hl hr
      simpa only [euclideanShearRational, Fin.append_right] using h
  exact computable_rational_coordinates
    (euclideanShearRational n) hc

/-- A rational block shear sends a concatenation to its first
block and the difference of its blocks.
Lutz (2017), Section 5, rational geometry. -/
@[simp] theorem euclideanShearRational_append
    (n : ℕ) (p q : Fin n → ℚ) :
    euclideanShearRational n (Fin.append p q) =
      Fin.append p (fun i : Fin n => p i - q i) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [euclideanShearRational, Fin.append_left]
  · intro i
    simp only [euclideanShearRational,
      Fin.append_right, Fin.append_left]

/-- The rational shear is an involution on concatenated blocks.
Lutz (2017), Section 5, inverse coordinate transformation. -/
theorem euclideanShearRational_involutive
    (n : ℕ) (p q : Fin n → ℚ) :
    euclideanShearRational n
        (euclideanShearRational n (Fin.append p q)) =
      Fin.append p q := by
  simp only [euclideanShearRational_append]
  congr 1
  funext i
  ring

/-- Computable rational ideal-center code for the shear.
Lutz (2017), Section 5, effective Euclidean coordinate maps. -/
def euclideanShearCode (n : ℕ) (s : BitString) : BitString :=
  rationalEuclideanVectorCode (n + n)
    (euclideanShearRational n
      (rationalEuclideanVectorDecode (n + n) s))

/-- Rational shear code conversion is computable in its input.
Lutz (2017), Section 5. -/
theorem euclideanShearCode_computable (n : ℕ) :
    Computable (euclideanShearCode n) := by
  have h := (rationalEuclideanVectorCode_computable (n + n)).comp
    ((euclideanShearRational_computable n).comp
      (rationalEuclideanVectorDecode_computable (n + n)))
  exact h

/-- On a well-formed rational center code the shear acts exactly.
Lutz (2017), Section 5, rational-center coding. -/
@[simp] theorem euclideanShearCode_vector
    (n : ℕ) (q : Fin (n + n) → ℚ) :
    euclideanShearCode n
        (rationalEuclideanVectorCode (n + n) q) =
      rationalEuclideanVectorCode (n + n)
        (euclideanShearRational n q) := by
  simp only [euclideanShearCode, rationalEuclideanVectorDecode_code]

/-- Twice shearing an encoded rational pair recovers its code.
Lutz (2017), Section 5, involutive information map. -/
theorem euclideanShearCode_involutive_on_append
    (n : ℕ) (p q : Fin n → ℚ) :
    euclideanShearCode n
        (euclideanShearCode n
          (rationalEuclideanVectorCode (n + n) (Fin.append p q))) =
      rationalEuclideanVectorCode (n + n) (Fin.append p q) := by
  simp only [euclideanShearCode_vector,
    euclideanShearRational_involutive]

/-- Rational Euclidean realization commutes with the shear of
two appended blocks. Lutz (2017), Section 5. -/
theorem euclideanShearRational_point
    (n : ℕ) (p q : Fin n → ℚ) :
    rationalEuclideanPoint
        (euclideanShearRational n (Fin.append p q)) =
      euclideanAppend (rationalEuclideanPoint p)
        (rationalEuclideanPoint p - rationalEuclideanPoint q) := by
  rw [euclideanShearRational_append,
    ← euclideanAppend_rationalEuclideanPoint]
  congr 1
  apply PiLp.ext
  intro i
  simp [rationalEuclideanPoint_apply]

/-- The shear on two Euclidean coordinate blocks is
two-Lipschitz for the native Euclidean norm.
Lutz (2017), Section 5, intersection geometry. -/
theorem euclideanAppend_shear_dist_le
    {n : ℕ}
    (u u' v v' : EuclideanSpace ℝ (Fin n)) :
    dist (euclideanAppend u (u - v))
        (euclideanAppend u' (u' - v')) ≤
      2 * dist (euclideanAppend u v) (euclideanAppend u' v') := by
  have hsub :
      dist (u - v) (u' - v') ≤ dist u u' + dist v v' := by
    calc
      dist (u - v) (u' - v') =
          ‖(u - u') - (v - v')‖ := by
            rw [dist_eq_norm]
            congr 1
            abel
      _ ≤ ‖u - u'‖ + ‖v - v'‖ := norm_sub_le _ _
      _ = dist u u' + dist v v' := by
        simp only [dist_eq_norm]
  have hsubsq :
      dist (u - v) (u' - v') ^ 2 ≤
        (dist u u' + dist v v') ^ 2 :=
    (sq_le_sq₀ dist_nonneg
      (add_nonneg dist_nonneg dist_nonneg)).mpr hsub
  have hsq :
      dist u u' ^ 2 + dist (u - v) (u' - v') ^ 2 ≤
        4 * (dist u u' ^ 2 + dist v v' ^ 2) := by
    nlinarith only [hsubsq,
      sq_nonneg (dist u u' - dist v v'),
      sq_nonneg (dist u u'), sq_nonneg (dist v v')]
  apply (sq_le_sq₀ dist_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg)).mp
  calc
    dist (euclideanAppend u (u - v))
        (euclideanAppend u' (u' - v')) ^ 2 =
      dist u u' ^ 2 + dist (u - v) (u' - v') ^ 2 :=
        euclideanAppend_dist_sq u u' (u - v) (u' - v')
    _ ≤ 4 * (dist u u' ^ 2 + dist v v' ^ 2) := hsq
    _ = (2 * dist (euclideanAppend u v)
          (euclideanAppend u' v')) ^ 2 := by
      rw [mul_pow, euclideanAppend_dist_sq u u' v v']
      ring

/-- A fixed dyadic refinement of a coarse rational-vector grid,
followed by the rational shear, is a computable code.
Lutz–Lutz (2018), Theorem 3, finite refinement advice. -/
private def euclideanShearRefinementCode
    (n : ℕ)
    (b : Fin (n + n) → Fin (2 ^ (dyadicGridShift (n + n) + 1)))
    (s : BitString) (r : ℕ) : BitString :=
  euclideanShearCode n
    (rationalEuclideanVectorCode (n + n)
      (fun j =>
        rationalEuclideanVectorDecode (n + n) s j +
          ((b j).val : ℚ) *
            ((2 : ℚ) ^ (r + (dyadicGridShift (n + n) + 1)))⁻¹))

/-- The shear of a rational refinement is computable uniformly
in the input code and precision, for each finite advice vector.
Lutz–Lutz (2018), Theorem 3. -/
private theorem euclideanShearRefinementCode_computable
    (n : ℕ)
    (b : Fin (n + n) →
      Fin (2 ^ (dyadicGridShift (n + n) + 1))) :
    Computable (fun z : BitString × ℕ =>
      euclideanShearRefinementCode n b z.1 z.2) := by
  let k : ℕ := dyadicGridShift (n + n) + 1
  have hfst : Computable (fun z : BitString × ℕ => z.1) :=
    Computable.fst
  have hsnd : Computable (fun z : BitString × ℕ => z.2) :=
    Computable.snd
  have hscale : Computable (fun z : BitString × ℕ => z.2 + k) :=
    Computable₂.comp Primrec.nat_add.to_comp
      hsnd (Computable.const k)
  have hpow : Computable (fun z : BitString × ℕ =>
      ((2 : ℚ) ^ (z.2 + k))⁻¹) :=
    computable_rational_dyadic_unit.comp hscale
  have hcoord : ∀ j : Fin (n + n), Computable
      (fun z : BitString × ℕ =>
        rationalEuclideanVectorDecode (n + n) z.1 j +
          ((b j).val : ℚ) * ((2 : ℚ) ^ (z.2 + k))⁻¹) := by
    intro j
    have hd : Computable (fun z : BitString × ℕ =>
        rationalEuclideanVectorDecode (n + n) z.1 j) :=
      Computable.fin_app.comp
        ((rationalEuclideanVectorDecode_computable (n + n)).comp hfst)
        (Computable.const j)
    have hb := computable₂_ratMul.comp
      (Computable.const ((b j).val : ℚ)) hpow
    exact computable₂_ratAdd.comp hd hb
  have hvec := computable_rational_coordinates
    (fun z : BitString × ℕ => fun j : Fin (n + n) =>
      rationalEuclideanVectorDecode (n + n) z.1 j +
        ((b j).val : ℚ) * ((2 : ℚ) ^ (z.2 + k))⁻¹)
    hcoord
  have henc := (rationalEuclideanVectorCode_computable (n + n)).comp hvec
  have hresult := (euclideanShearCode_computable n).comp henc
  exact hresult.of_eq (fun _ => rfl)

/-- One of finitely many refinements of a coarse dyadic-grid
code is the exact sheared fine-grid code at the dimension shift.
Lutz–Lutz (2018), Theorem 3, finite advice reconstruction. -/
private theorem euclideanShearRefinementCode_exists
    (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + n))) (r : ℕ) :
    ∃ b : Fin (n + n) →
      Fin (2 ^ (dyadicGridShift (n + n) + 1)),
      euclideanShearRefinementCode n b
        (rationalEuclideanVectorCode (n + n) (realDyadicGrid z r)) r =
      rationalEuclideanVectorCode (n + n)
        (euclideanShearRational n
          (realDyadicGrid z
            (r + (dyadicGridShift (n + n) + 1)))) := by
  let k : ℕ := dyadicGridShift (n + n) + 1
  obtain ⟨e, he, hnum⟩ :=
    realDyadicGrid_precision_refinement z r k
  let b : Fin (n + n) → Fin (2 ^ k) :=
    fun j => ⟨(e j).toNat, by
      have hpow : (((2 : ℕ) ^ k : ℕ) : ℤ) =
          (2 : ℤ) ^ k := by norm_cast
      have hnat : ((e j).toNat : ℤ) = e j :=
        Int.toNat_of_nonneg (he j).1
      have hbound := (he j).2
      omega⟩
  refine ⟨b, ?_⟩
  have hcode :
      rationalEuclideanVectorCode (n + n)
        (fun j =>
          realDyadicGrid z r j +
            ((b j).val : ℚ) * ((2 : ℚ) ^ (r + k))⁻¹) =
      rationalEuclideanVectorCode (n + n)
        (realDyadicGrid z (r + k)) := by
    congr 1
    funext j
    have hb : (((b j).val : ℕ) : ℚ) = (e j : ℚ) := by
      have hcast : ((e j).toNat : ℤ) = e j :=
        Int.toNat_of_nonneg (he j).1
      exact_mod_cast hcast
    rw [hb]
    have hcast :
        (⌊z j * (2 : ℝ) ^ (r + k)⌋ : ℚ) =
          (⌊z j * (2 : ℝ) ^ r⌋ : ℚ) * (2 : ℚ) ^ k +
            (e j : ℚ) := by
      exact_mod_cast hnum j
    simp only [realDyadicGrid, realDyadicFloor]
    rw [hcast, pow_add]
    have hr0 : (2 : ℚ) ^ r ≠ 0 := by positivity
    have hk0 : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp [hr0, hk0]
  change euclideanShearCode n
      (rationalEuclideanVectorCode (n + n)
        (fun j =>
          rationalEuclideanVectorDecode (n + n)
            (rationalEuclideanVectorCode (n + n) (realDyadicGrid z r)) j +
            ((b j).val : ℚ) *
              ((2 : ℚ) ^ (r + k))⁻¹)) =
      rationalEuclideanVectorCode (n + n)
        (euclideanShearRational n (realDyadicGrid z (r + k)))
  simp only [rationalEuclideanVectorDecode_code]
  rw [hcode, euclideanShearCode_vector]

/-- The refined rational source grid, after the shear, is
strictly inside the dyadic ball of the sheared real point.
The extra grid bit absorbs the two-Lipschitz distortion.
Lutz (2017), Section 5, finite-scale shear estimate. -/
theorem euclideanAppend_shear_fine_grid_mem_ball
    (n : ℕ) (u v : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    dist
      (rationalEuclideanPoint
        (euclideanShearRational n
          (realDyadicGrid (euclideanAppend u v)
            (r + (dyadicGridShift (n + n) + 1)))))
      (euclideanAppend u (u - v)) < dyadicRadius r := by
  let k : ℕ := dyadicGridShift (n + n)
  let p : Fin n → ℚ := realDyadicGrid u (r + 1 + k)
  let q : Fin n → ℚ := realDyadicGrid v (r + 1 + k)
  have hshift :
      r + (dyadicGridShift (n + n) + 1) = r + 1 + k := by
    dsimp only [k]
    omega
  have hgrid :
      realDyadicGrid (euclideanAppend u v)
        (r + (dyadicGridShift (n + n) + 1)) =
      Fin.append p q := by
    rw [hshift, realDyadicGrid_append]
  have hsource :
      dist (euclideanAppend (rationalEuclideanPoint p)
          (rationalEuclideanPoint q))
        (euclideanAppend u v) < dyadicRadius (r + 1) := by
    have h := Metric.mem_ball.mp
      (realDyadicGrid_mem_ball (euclideanAppend u v) (r + 1))
    simpa only [realDyadicGrid_append,
      ← euclideanAppend_rationalEuclideanPoint, p, q, k,
      Nat.add_assoc] using h
  have htwice :
      2 * dyadicRadius (r + 1) = dyadicRadius r := by
    simp only [dyadicRadius, pow_succ]
    norm_num; ring
  calc
    dist (rationalEuclideanPoint
        (euclideanShearRational n
          (realDyadicGrid (euclideanAppend u v)
            (r + (dyadicGridShift (n + n) + 1)))))
        (euclideanAppend u (u - v)) =
      dist (euclideanAppend (rationalEuclideanPoint p)
          (rationalEuclideanPoint p - rationalEuclideanPoint q))
        (euclideanAppend u (u - v)) := by
      rw [hgrid, euclideanShearRational_point]
    _ ≤ 2 * dist
          (euclideanAppend (rationalEuclideanPoint p)
            (rationalEuclideanPoint q))
          (euclideanAppend u v) :=
      euclideanAppend_shear_dist_le
        (rationalEuclideanPoint p) u
        (rationalEuclideanPoint q) v
    _ < 2 * dyadicRadius (r + 1) :=
      mul_lt_mul_of_pos_left hsource (by norm_num)
    _ = dyadicRadius r := htwice

/-- Finite rational refinement and computable shear cost at most
eight binary logarithms of precision plus one fixed constant,
uniformly over all input points.
Lutz (2017), Section 5; Lutz–Lutz (2018), Theorem 3. -/
private theorem euclideanAppend_shear_precision_forward
    (n : ℕ) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u v : EuclideanSpace ℝ (Fin n)) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation (n + n)) A
          (euclideanAppend u (u - v)) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (n + n)) A
          (euclideanAppend u v) (dyadicRadius r) : ℝ) +
        8 * Real.logb 2 ((r : ℝ) + 2) + C := by
  let k : ℕ := dyadicGridShift (n + n) + 1
  let : Nonempty (Fin (n + n) → Fin (2 ^ k)) :=
    ⟨fun _ => ⟨0, by positivity⟩⟩
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A (n + n)
  obtain ⟨cAdvice, hAdvice⟩ :=
    oracle_precision_parameter_finite_cost A
      (fun b : Fin (n + n) → Fin (2 ^ k) =>
        fun t : BitString × ℕ =>
          euclideanShearRefinementCode n b t.1 t.2)
      (euclideanShearRefinementCode_computable n)
  let C : ℝ := |cGrid| + |cAdvice|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hConst : cGrid + cAdvice ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cGrid, le_abs_self cAdvice]
  refine ⟨C, hC, ?_⟩
  intro u v r
  let z : EuclideanSpace ℝ (Fin (n + n)) := euclideanAppend u v
  let q : Fin (n + n) → ℚ := realDyadicGrid z (r + k)
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  obtain ⟨b, hCode⟩ :=
    euclideanShearRefinementCode_exists n z r
  have hCode' :
      euclideanShearRefinementCode n b
        (rationalEuclideanVectorCode (n + n) (realDyadicGrid z r)) r =
      rationalEuclideanVectorCode (n + n)
        (euclideanShearRational n q) := by
    simpa only [q, z, k] using hCode
  have htarget :
      dist (rationalEuclideanPoint (euclideanShearRational n q))
        (euclideanAppend u (u - v)) < dyadicRadius r := by
    simpa only [z, q, k] using
      euclideanAppend_shear_fine_grid_mem_ball n u v r
  have hTargetCode :
      (precisionComplexityNat (euclideanPresentation (n + n)) A
        (euclideanAppend u (u - v)) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A (rationalEuclideanVectorCode (n + n)
        (euclideanShearRational n q)) : ℝ) := by
    exact_mod_cast
      (euclideanPrecisionComplexity_le_rationalVectorCode
        A (n + n) (euclideanAppend u (u - v)) r
        (euclideanShearRational n q) htarget)
  have hSrcCode :
      (oracleComplexity A
        (rationalEuclideanVectorCode (n + n)
          (realDyadicGrid z r)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (n + n))
        A z (dyadicRadius r) : ℝ) + 4 * L + cGrid := by
    simpa only [L] using (hGrid z r).2
  have hRefined :
      (oracleComplexity A
        (rationalEuclideanVectorCode (n + n)
          (euclideanShearRational n q)) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode (n + n)
          (realDyadicGrid z r)) : ℝ) +
      2 * Real.logb 2 ((r : ℝ) + 1) + cAdvice := by
    simpa only [hCode'] using
      hAdvice b
        (rationalEuclideanVectorCode (n + n) (realDyadicGrid z r)) r
  have hLog :
      2 * Real.logb 2 ((r : ℝ) + 1) ≤ 4 * L := by
    have hm : Real.logb 2 ((r : ℝ) + 1) ≤ L := by
      dsimp only [L]
      apply Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2)
        (by positivity)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    have hp : 0 ≤ L := by
      dsimp only [L]
      apply Real.logb_nonneg
        (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    linarith only [hm, hp]
  change
      (precisionComplexityNat (euclideanPresentation (n + n)) A
        (euclideanAppend u (u - v)) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation (n + n)) A
        z (dyadicRadius r) : ℝ) + 8 * L + C
  linarith only [hTargetCode, hSrcCode, hRefined, hLog, hConst]

/-- The shear compares oracle-relative precision complexities in
both directions with a uniform logarithmic overhead.
Lutz (2017), Section 5, intersection coordinate transformation. -/
theorem euclideanAppend_shear_precision_log
    (n : ℕ) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u v : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation (n + n)) A
        (euclideanAppend u v) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (n + n)) A
          (euclideanAppend u (u - v)) (dyadicRadius r) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + C) ∧
      ((precisionComplexityNat (euclideanPresentation (n + n)) A
        (euclideanAppend u (u - v)) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (n + n)) A
          (euclideanAppend u v) (dyadicRadius r) : ℝ) +
          8 * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨C, hC, hForward⟩ :=
    euclideanAppend_shear_precision_forward n A
  refine ⟨C, hC, ?_⟩
  intro u v r
  have hInv : u - (u - v) = v := by abel
  constructor
  · have h := hForward u (u - v) r
    simpa only [hInv] using h
  · exact hForward u v r

/-- Both oracle-relative effective point dimensions are invariant
under the involutive block shear. Lutz (2017), Section 5,
intersection theorem; Lutz–Lutz (2018), Theorem 3. -/
theorem euclideanAppend_dimensions_shear
    (n : ℕ) (_hn : 0 < n) (A : Set ℕ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    staticPointDimensions (euclideanPresentation (n + n)) A
      (euclideanAppend u v) =
    staticPointDimensions (euclideanPresentation (n + n)) A
      (euclideanAppend u (u - v)) := by
  obtain ⟨C₀, hC₀, hcost₀⟩ :=
    euclideanAppend_shear_precision_log n A
  let C : ℝ := C₀ + 8
  have hcost : ∀ (u v : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation (n + n)) A
        (euclideanAppend u v) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (n + n)) A
          (euclideanAppend u (u - v)) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) ∧
      ((precisionComplexityNat (euclideanPresentation (n + n)) A
        (euclideanAppend u (u - v)) (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (n + n)) A
          (euclideanAppend u v) (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C) := by
    intro u v r
    obtain ⟨h1, h2⟩ := hcost₀ u v r
    have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hr]
    have hm := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC₀ : (8 : ℝ) ≤ C₀ + 8) hl
    dsimp only [C]
    constructor
    · linarith only [h1, hm]
    · linarith only [h2, hm]
  obtain ⟨hlo, hup⟩ :=
    euclideanPointDimensions_le_of_logarithmic_precision
      (n + n) (n + n) A
      (euclideanAppend u v) (euclideanAppend u (u - v))
      C (fun r => (hcost u v r).1)
  obtain ⟨hlo', hup'⟩ :=
    euclideanPointDimensions_le_of_logarithmic_precision
      (n + n) (n + n) A
      (euclideanAppend u (u - v)) (euclideanAppend u v)
      C (fun r => (hcost u v r).2)
  apply Prod.ext
  · exact le_antisymm hlo hlo'
  · exact le_antisymm hup hup'

end Kolmogorov.PointToSet
