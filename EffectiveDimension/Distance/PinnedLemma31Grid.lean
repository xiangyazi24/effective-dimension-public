/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma31Chain
import EffectiveDimension.Euclidean.PointChainGrid
import EffectiveDimension.Projections.NormalRecovery
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite dyadic reconstruction of a perpendicular projection

For the projection condition of Stull (2022), Lemma 31, the dyadic
condition containing a point and its radial unit direction determines
the perpendicular projection condition up to finitely many integer
grid offsets.  The number of offsets is fixed before the precision,
though it may depend on a bound for the fixed point.

The coordinates use signed dyadic floors and rational arithmetic,
as in Lutz–Lutz (2018), Section 4.
-/

namespace Kolmogorov.PointToSet

open scoped Topology Computability RealInnerProductSpace

noncomputable section

/-- The rational quarter-turn projection of a rational point and
direction, in the coordinate order (scalar, normal x, normal y).
Stull (2022), Lemma 31, finite projection condition. -/
def pinnedLemma31_rationalProjection (p : Fin 4 → ℚ) :
    Fin 3 → ℚ :=
  fun j =>
    if j = 0 then -(p 3 * p 0) + p 2 * p 1
    else if j = 1 then -(p 3)
    else p 2

theorem pinnedLemma31_rationalProjection_computable :
    Computable pinnedLemma31_rationalProjection := by
  have hcoord (j : Fin 4) :
      Computable (fun p : Fin 4 → ℚ => p j) := by
    have hid : Computable (fun p : Fin 4 → ℚ => p) :=
      Computable.id
    have h := Computable.fin_app.comp hid (Computable.const j)
    exact h.of_eq (fun _ => rfl)
  have hmul₀ := computable₂_ratMul.comp (hcoord 3) (hcoord 0)
  have hmul₁ := computable₂_ratMul.comp (hcoord 2) (hcoord 1)
  have hnegative :=
    Kolmogorov.ComputableReals.computable_ratNeg.comp hmul₀
  have hsum := computable₂_ratAdd.comp hnegative hmul₁
  have hnegativeDirection :=
    Kolmogorov.ComputableReals.computable_ratNeg.comp (hcoord 3)
  have hcoordinates (j : Fin 3) :
      Computable (fun p : Fin 4 → ℚ =>
        pinnedLemma31_rationalProjection p j) := by
    fin_cases j
    · exact hsum.of_eq (fun p => by
        simp [pinnedLemma31_rationalProjection])
    · exact hnegativeDirection.of_eq (fun p => by
        simp [pinnedLemma31_rationalProjection])
    · exact (hcoord 2).of_eq (fun p => by
        simp [pinnedLemma31_rationalProjection])
  have hv := Computable.vector_ofFn hcoordinates
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun p => by
    funext j
    simp only [List.Vector.get_ofFn])

/-- Signed coordinatewise floor numerators differ by a bounded integer
when their underlying real and rational coordinates are close at
dyadic precision. Lutz–Lutz (2018), Section 4. -/
private theorem pinnedLemma31_dyadicFloor_offset
    (t : ℝ) (q : ℚ) (r N : ℕ)
    (hclose : |t - (q : ℝ)| ≤ (N : ℝ) * dyadicRadius r) :
    ∃ k : ℤ, -(N : ℤ) - 1 ≤ k ∧ k ≤ (N : ℤ) + 1 ∧
      realDyadicFloor t r =
        rationalDyadicFloor q r + (k : ℚ) / (2 : ℚ) ^ r := by
  let P : ℝ := (2 : ℝ) ^ r
  let a : ℤ := ⌊t * P⌋
  let b : ℤ := ⌊q * (2 : ℚ) ^ r⌋
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hradius : dyadicRadius r * P = 1 := by
    dsimp [dyadicRadius, P]
    rw [← mul_pow]
    norm_num
  have hscaled : |t * P - (q : ℝ) * P| ≤ (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hclose hP.le
    have heq :
        |(t - (q : ℝ)) * P| = |t - (q : ℝ)| * P := by
      rw [abs_mul, abs_of_pos hP]
    have hbound : |(t - (q : ℝ)) * P| ≤ (N : ℝ) := by
      rw [heq]
      calc
        |t - (q : ℝ)| * P ≤
            ((N : ℝ) * dyadicRadius r) * P := h
        _ = (N : ℝ) := by rw [mul_assoc, hradius, mul_one]
    simpa only [sub_mul] using hbound
  have ha₀ : (a : ℝ) ≤ t * P := by
    dsimp [a]
    exact Int.floor_le _
  have ha₁ : t * P < (a : ℝ) + 1 := by
    dsimp [a]
    exact Int.lt_floor_add_one _
  have hb₀ : (b : ℝ) ≤ (q : ℝ) * P := by
    dsimp [b, P]
    exact_mod_cast (Int.floor_le (q * (2 : ℚ) ^ r))
  have hb₁ : (q : ℝ) * P < (b : ℝ) + 1 := by
    dsimp [b, P]
    exact_mod_cast (Int.lt_floor_add_one (q * (2 : ℚ) ^ r))
  obtain ⟨hscaled₀, hscaled₁⟩ := abs_le.mp hscaled
  have hupperReal :
      (a : ℝ) - (b : ℝ) ≤ (N : ℝ) + 1 := by
    linarith only [ha₀, hb₁, hscaled₁]
  have hlowerReal :
      -(N : ℝ) - 1 ≤ (a : ℝ) - (b : ℝ) := by
    linarith only [ha₁, hb₀, hscaled₀]
  have hupper : a - b ≤ (N : ℤ) + 1 := by
    exact_mod_cast hupperReal
  have hlower : -(N : ℤ) - 1 ≤ a - b := by
    exact_mod_cast hlowerReal
  refine ⟨a - b, hlower, hupper, ?_⟩
  change (a : ℚ) / (2 : ℚ) ^ r =
    (b : ℚ) / (2 : ℚ) ^ r +
      ((a - b : ℤ) : ℚ) / (2 : ℚ) ^ r
  simp only [Int.cast_sub]
  ring

/-- An approximation to a product has error linear in the dyadic
spacing when one factor has a fixed bound.
Stull (2022), Lemma 31, projection-coordinate estimate. -/
private theorem pinnedLemma31_product_error
    (a a' b b' δ H : ℝ)
    (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ H)
    (haa : |a' - a| ≤ δ) (hbb : |b' - b| ≤ δ) :
    |a' * b' - a * b| ≤ (H + 2) * δ := by
  have ha' : |a'| ≤ 2 := by
    have heq : a' = (a' - a) + a := by ring
    rw [heq]
    calc
      |(a' - a) + a| ≤ |a' - a| + |a| := abs_add_le _ _
      _ ≤ δ + 1 := add_le_add haa ha
      _ ≤ 2 := by linarith only [hδone]
  have hleft : |a' * (b' - b)| ≤ 2 * δ := by
    rw [abs_mul]
    calc
      |a'| * |b' - b| ≤ 2 * |b' - b| :=
        mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
      _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hbb (by norm_num)
  have hright : |(a' - a) * b| ≤ δ * H := by
    rw [abs_mul]
    calc
      |a' - a| * |b| ≤ δ * |b| :=
        mul_le_mul_of_nonneg_right haa (abs_nonneg _)
      _ ≤ δ * H := mul_le_mul_of_nonneg_left hb hδ
  calc
    |a' * b' - a * b| =
        |a' * (b' - b) + (a' - a) * b| := by
          congr 1
          ring
    _ ≤ |a' * (b' - b)| + |(a' - a) * b| := abs_add_le _ _
    _ ≤ 2 * δ + δ * H := add_le_add hleft hright
    _ = (H + 2) * δ := by ring

/-- A natural bound large enough to encode each of the finitely many
three-coordinate signed grid offsets.
Stull (2022), Lemma 31, finite precision coding. -/
noncomputable def pinnedLemma31_gridIndexBound (N : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin 3 → Fin (2 * (N + 1) + 1))).sup
    (fun b => decodeBits (rationalEuclideanVectorCode 3
      (fun j => ((b j).val : ℚ)))) + 1

/-- A finite index supplies an integer offset to the exact rational
projection at the specified signed dyadic precision.
Stull (2022), Lemma 31, conditional grid reconstruction. -/
noncomputable def pinnedLemma31_gridCode (N : ℕ)
    (a : Fin (pinnedLemma31_gridIndexBound N))
    (sr : BitString × ℕ) : BitString :=
  rationalEuclideanVectorCode 3
    (fun j =>
      rationalDyadicFloor
          (pinnedLemma31_rationalProjection
            (rationalEuclideanVectorDecode 4 sr.1) j) sr.2 +
        (rationalEuclideanVectorDecode 3 (natBits a.val) j -
          ((N + 1 : ℕ) : ℚ)) * ((2 : ℚ) ^ sr.2)⁻¹)

theorem pinnedLemma31_gridCode_computable (N : ℕ) :
    ∀ a : Fin (pinnedLemma31_gridIndexBound N),
      Computable (pinnedLemma31_gridCode N a) := by
  intro a
  have hf : Computable (@Prod.fst BitString ℕ) :=
    Computable.fst
  have hs : Computable (@Prod.snd BitString ℕ) :=
    Computable.snd
  have hvector := pinnedLemma31_rationalProjection_computable.comp
    ((rationalEuclideanVectorDecode_computable 4).comp hf)
  have hscale := computable_rational_dyadic_unit.comp hs
  have hcoord (j : Fin 3) :
      Computable (fun sr : BitString × ℕ =>
        rationalDyadicFloor
            (pinnedLemma31_rationalProjection
              (rationalEuclideanVectorDecode 4 sr.1) j) sr.2 +
          (rationalEuclideanVectorDecode 3 (natBits a.val) j -
            ((N + 1 : ℕ) : ℚ)) * ((2 : ℚ) ^ sr.2)⁻¹) := by
    have hvalue :=
      Computable.fin_app.comp hvector (Computable.const j)
    have hfloor :=
      rationalDyadicFloor_computable.comp (hvalue.pair hs)
    have hoffset : Computable
        (fun _ : BitString × ℕ =>
          rationalEuclideanVectorDecode 3 (natBits a.val) j -
            ((N + 1 : ℕ) : ℚ)) :=
      Computable.const _
    have hprod := computable₂_ratMul.comp hoffset hscale
    have hsum := computable₂_ratAdd.comp hfloor hprod
    exact hsum.of_eq (fun _ => rfl)
  have hv := Computable.vector_ofFn hcoord
  have hcoordinates := Primrec.vector_get'.to_comp.comp hv
  have hcode := (rationalEuclideanVectorCode_computable 3).comp hcoordinates
  exact hcode.of_eq (fun sr => by
    congr 1
    funext j
    simp only [List.Vector.get_ofFn])

/-- For a fixed point whose coordinates are bounded by a natural
number, the floor of its perpendicular projection and the rotated
direction is recovered from the joint grid by one of finitely many
rational transformations. Stull (2022), Lemma 31. -/
theorem pinnedLemma31_grid_cover_mixed
    (y e : PlanePoint) (he : ‖e‖ = 1)
    (H : ℕ) (hY : ∀ j : Fin 2, |y j| ≤ (H : ℝ))
    (r r' : ℕ) (hr : r ≤ r') :
    ∃ a : Fin (pinnedLemma31_gridIndexBound (2 * (H + 2))),
      pinnedLemma31_gridCode (2 * (H + 2)) a
          (rationalEuclideanVectorCode 4
            (Fin.append (realDyadicGrid y r') (realDyadicGrid e r)), r) =
        rationalEuclideanVectorCode 3
          (realDyadicGrid
            (euclideanAppend
              (euclideanOne
                (projectionScalar (planarRotation e) y))
              (planarRotation e)) r) := by
  classical
  let N : ℕ := 2 * (H + 2)
  let p : Fin 4 → ℚ := Fin.append (realDyadicGrid y r') (realDyadicGrid e r)
  let z : EuclideanSpace ℝ (Fin 3) :=
    euclideanAppend
      (euclideanOne (projectionScalar (planarRotation e) y))
      (planarRotation e)
  have hδ : 0 ≤ dyadicRadius r := (dyadicRadius_pos r).le
  have hδone : dyadicRadius r ≤ 1 := by
    calc
      dyadicRadius r ≤ dyadicRadius 0 :=
        dyadicRadius_antitone (Nat.zero_le r)
      _ = 1 := by simp [dyadicRadius]
  have hunit (j : Fin 2) : |e j| ≤ 1 := by
    have h := euclidean_coordinate_dist_le e (0 : PlanePoint) j
    simpa [Real.dist_eq, dist_zero_right, Real.norm_eq_abs, he]
      using h
  have hgridq (w : PlanePoint) (j : Fin 2) (q : ℕ) :
      |((realDyadicGrid w q j : ℚ) : ℝ) - w j| ≤
        dyadicRadius q := by
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error (w j) q
    change |(realDyadicFloor (w j) q : ℝ) - w j| ≤
      dyadicRadius q
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi.le
  have hgrid (w : PlanePoint) (j : Fin 2) :
      |((realDyadicGrid w r j : ℚ) : ℝ) - w j| ≤
        dyadicRadius r := hgridq w j r
  have hgridy (j : Fin 2) :
      |((realDyadicGrid y r' j : ℚ) : ℝ) - y j| ≤
        dyadicRadius r := (hgridq y j r').trans (dyadicRadius_antitone hr)
  have hp₀ : p 0 = realDyadicGrid y r' 0 :=
    Fin.append_left (realDyadicGrid y r') (realDyadicGrid e r) (0 : Fin 2)
  have hp₁ : p 1 = realDyadicGrid y r' 1 :=
    Fin.append_left (realDyadicGrid y r') (realDyadicGrid e r) (1 : Fin 2)
  have hp₂ : p 2 = realDyadicGrid e r 0 :=
    Fin.append_right (realDyadicGrid y r') (realDyadicGrid e r) (0 : Fin 2)
  have hp₃ : p 3 = realDyadicGrid e r 1 :=
    Fin.append_right (realDyadicGrid y r') (realDyadicGrid e r) (1 : Fin 2)
  have hmul₀ :=
    pinnedLemma31_product_error
      (e 1) ((realDyadicGrid e r 1 : ℚ) : ℝ)
      (y 0) ((realDyadicGrid y r' 0 : ℚ) : ℝ)
      (dyadicRadius r) (H : ℝ)
      hδ hδone (hunit 1) (hY 0) (hgrid e 1) (hgridy 0)
  have hmul₁ :=
    pinnedLemma31_product_error
      (e 0) ((realDyadicGrid e r 0 : ℚ) : ℝ)
      (y 1) ((realDyadicGrid y r' 1 : ℚ) : ℝ)
      (dyadicRadius r) (H : ℝ)
      hδ hδone (hunit 0) (hY 1) (hgrid e 0) (hgridy 1)
  have hscalar :
      projectionScalar (planarRotation e) y =
        -(e 1 * y 0) + e 0 * y 1 := by
    simp [projectionScalar, planarRotation,
      PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hqscalar :
      ((pinnedLemma31_rationalProjection p 0 : ℚ) : ℝ) =
        -(((realDyadicGrid e r 1 : ℚ) : ℝ) *
          ((realDyadicGrid y r' 0 : ℚ) : ℝ)) +
        ((realDyadicGrid e r 0 : ℚ) : ℝ) *
          ((realDyadicGrid y r' 1 : ℚ) : ℝ) := by
    simp [pinnedLemma31_rationalProjection,
      hp₀, hp₁, hp₂, hp₃]
  have hscalarBound :
      |projectionScalar (planarRotation e) y -
          ((pinnedLemma31_rationalProjection p 0 : ℚ) : ℝ)| ≤
        (N : ℝ) * dyadicRadius r := by
    rw [hscalar, hqscalar]
    have hfirst :
        |e 1 * y 0 -
          ((realDyadicGrid e r 1 : ℚ) : ℝ) *
            ((realDyadicGrid y r' 0 : ℚ) : ℝ)| ≤
          ((H : ℝ) + 2) * dyadicRadius r := by
      simpa only [abs_sub_comm] using hmul₀
    have hsecond :
        |e 0 * y 1 -
          ((realDyadicGrid e r 0 : ℚ) : ℝ) *
            ((realDyadicGrid y r' 1 : ℚ) : ℝ)| ≤
          ((H : ℝ) + 2) * dyadicRadius r := by
      simpa only [abs_sub_comm] using hmul₁
    have hbound :
        |(-(e 1 * y 0) + e 0 * y 1) -
          (-(((realDyadicGrid e r 1 : ℚ) : ℝ) *
              ((realDyadicGrid y r' 0 : ℚ) : ℝ)) +
            ((realDyadicGrid e r 0 : ℚ) : ℝ) *
              ((realDyadicGrid y r' 1 : ℚ) : ℝ))| ≤
            (2 * ((H : ℝ) + 2)) * dyadicRadius r := by
      calc
        _ = |-(e 1 * y 0 -
              ((realDyadicGrid e r 1 : ℚ) : ℝ) *
                ((realDyadicGrid y r' 0 : ℚ) : ℝ)) +
              (e 0 * y 1 -
                ((realDyadicGrid e r 0 : ℚ) : ℝ) *
                  ((realDyadicGrid y r' 1 : ℚ) : ℝ))| := by
                    congr 1
                    ring
        _ ≤ |e 1 * y 0 -
              ((realDyadicGrid e r 1 : ℚ) : ℝ) *
                ((realDyadicGrid y r' 0 : ℚ) : ℝ)| +
            |e 0 * y 1 -
              ((realDyadicGrid e r 0 : ℚ) : ℝ) *
                ((realDyadicGrid y r' 1 : ℚ) : ℝ)| := by
                  simpa only [abs_neg] using
                    (abs_add_le
                      (-(e 1 * y 0 -
                        ((realDyadicGrid e r 1 : ℚ) : ℝ) *
                          ((realDyadicGrid y r' 0 : ℚ) : ℝ)))
                      (e 0 * y 1 -
                        ((realDyadicGrid e r 0 : ℚ) : ℝ) *
                          ((realDyadicGrid y r' 1 : ℚ) : ℝ)))
        _ ≤ ((H : ℝ) + 2) * dyadicRadius r +
            ((H : ℝ) + 2) * dyadicRadius r :=
              add_le_add hfirst hsecond
        _ = (2 * ((H : ℝ) + 2)) * dyadicRadius r := by ring
    simpa only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      using hbound
  have hnormal₀ :
      |(planarRotation e) 0 -
          ((pinnedLemma31_rationalProjection p 1 : ℚ) : ℝ)| ≤
        dyadicRadius r := by
    have heq :
        (planarRotation e) 0 -
            ((pinnedLemma31_rationalProjection p 1 : ℚ) : ℝ) =
          ((realDyadicGrid e r 1 : ℚ) : ℝ) - e 1 := by
      simp [planarRotation, pinnedLemma31_rationalProjection, hp₃]
      ring
    rw [heq]
    exact hgrid e 1
  have hnormal₁ :
      |(planarRotation e) 1 -
          ((pinnedLemma31_rationalProjection p 2 : ℚ) : ℝ)| ≤
        dyadicRadius r := by
    have heq :
        (planarRotation e) 1 -
            ((pinnedLemma31_rationalProjection p 2 : ℚ) : ℝ) =
          e 0 - ((realDyadicGrid e r 0 : ℚ) : ℝ) := by
      simp [planarRotation, pinnedLemma31_rationalProjection, hp₂]
    rw [heq, abs_sub_comm]
    exact hgrid e 0
  have hNnat : 1 ≤ N := by
    dsimp [N]
    omega
  have hN : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hNnat
  have hδN : dyadicRadius r ≤ (N : ℝ) * dyadicRadius r := by
    have h := mul_le_mul_of_nonneg_right hN hδ
    simpa only [one_mul] using h
  have hz₀ : z 0 = projectionScalar (planarRotation e) y := by
    simpa [z, euclideanOne] using
      (euclideanAppend_castAdd
        (euclideanOne (projectionScalar (planarRotation e) y))
        (planarRotation e) (0 : Fin 1))
  have hz₁ : z 1 = (planarRotation e) 0 := by
    simpa [z] using
      (euclideanAppend_natAdd
        (euclideanOne (projectionScalar (planarRotation e) y))
        (planarRotation e) (0 : Fin 2))
  have hz₂ : z 2 = (planarRotation e) 1 := by
    simpa [z] using
      (euclideanAppend_natAdd
        (euclideanOne (projectionScalar (planarRotation e) y))
        (planarRotation e) (1 : Fin 2))
  have hnear (j : Fin 3) :
      |z j -
        ((pinnedLemma31_rationalProjection p j : ℚ) : ℝ)| ≤
        (N : ℝ) * dyadicRadius r := by
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by
      fin_cases j <;> decide
    rcases hcases with rfl | rfl | rfl
    · rw [hz₀]
      exact hscalarBound
    · rw [hz₁]
      exact hnormal₀.trans hδN
    · rw [hz₂]
      exact hnormal₁.trans hδN
  have hOffsets (j : Fin 3) :=
    pinnedLemma31_dyadicFloor_offset (z j)
      (pinnedLemma31_rationalProjection p j) r N (hnear j)
  choose k hklo hkhi hk using hOffsets
  let b : Fin 3 → Fin (2 * (N + 1) + 1) :=
    fun j => ⟨(k j + (N + 1 : ℤ)).toNat, by
      have hlo := hklo j
      have hhi := hkhi j
      omega⟩
  let a : ℕ := decodeBits (rationalEuclideanVectorCode 3
    (fun j => ((b j).val : ℚ)))
  have ha : a < pinnedLemma31_gridIndexBound N := by
    change a <
      (Finset.univ : Finset (Fin 3 → Fin (2 * (N + 1) + 1))).sup
        (fun b' => decodeBits (rationalEuclideanVectorCode 3
          (fun j => ((b' j).val : ℚ)))) + 1
    exact Nat.lt_succ_of_le (Finset.le_sup
      (f := fun b' : Fin 3 → Fin (2 * (N + 1) + 1) =>
        decodeBits (rationalEuclideanVectorCode 3
          (fun j => ((b' j).val : ℚ)))) (Finset.mem_univ b))
  have hdecode :
      rationalEuclideanVectorDecode 3 (natBits a) =
        (fun j => ((b j).val : ℚ)) := by
    have hbits : natBits a = rationalEuclideanVectorCode 3
        (fun j => ((b j).val : ℚ)) := by
      simp [a, rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    rw [hbits]
    exact rationalEuclideanVectorDecode_code 3 _
  have hb (j : Fin 3) :
      ((b j).val : ℚ) - ((N + 1 : ℕ) : ℚ) = (k j : ℚ) := by
    have hnonneg : (0 : ℤ) ≤ k j + (N + 1 : ℤ) := by
      have h := hklo j
      omega
    have hcast : (((k j + (N + 1 : ℤ)).toNat : ℤ)) =
        k j + (N + 1 : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    have hcastQ :
        (((k j + (N + 1 : ℤ)).toNat : ℚ)) =
          (k j : ℚ) + ((N + 1 : ℕ) : ℚ) := by
      exact_mod_cast hcast
    dsimp [b]
    rw [hcastQ]
    ring
  refine ⟨⟨a, ha⟩, ?_⟩
  unfold pinnedLemma31_gridCode
  rw [rationalEuclideanVectorDecode_code, hdecode]
  congr 1
  funext j
  change
    rationalDyadicFloor (pinnedLemma31_rationalProjection p j) r +
      (((b j).val : ℚ) - ((N + 1 : ℕ) : ℚ)) *
        ((2 : ℚ) ^ r)⁻¹ =
      realDyadicFloor (z j) r
  rw [hb j]
  simpa only [div_eq_mul_inv] using (hk j).symm

/-- Equal-precision form of `pinnedLemma31_grid_cover_mixed`. -/
private theorem pinnedLemma31_grid_cover
    (y e : PlanePoint) (he : ‖e‖ = 1)
    (H : ℕ) (hY : ∀ j : Fin 2, |y j| ≤ (H : ℝ))
    (r : ℕ) :
    ∃ a : Fin (pinnedLemma31_gridIndexBound (2 * (H + 2))),
      pinnedLemma31_gridCode (2 * (H + 2)) a
          (rationalEuclideanVectorCode 4
            (realDyadicGrid (euclideanAppend y e) r), r) =
        rationalEuclideanVectorCode 3
          (realDyadicGrid
            (euclideanAppend
              (euclideanOne
                (projectionScalar (planarRotation e) y))
              (planarRotation e)) r) := by
  rw [realDyadicGrid_append]
  exact pinnedLemma31_grid_cover_mixed y e he H hY r r le_rfl

/-- The radial point-and-direction condition computes the
perpendicular scalar-projection condition up to bounded finite
dyadic advice. This supplies the projection-condition comparison
in Stull (2022), Lemma 31. -/
theorem pinnedLemma31_projectionConditionMap
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) :
    PinnedLemma31ProjectionConditionMap A x y := by
  let e : PlanePoint := pinnedRadialDirection x y
  have he : ‖e‖ = 1 := pinnedRadialDirection_unit x y hxy
  have hnonzero : ‖y - x‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    exact sub_ne_zero.mpr hxy.symm
  have hdist : dist x y = ‖y - x‖ := by
    rw [dist_eq_norm, norm_sub_rev]
  have hradial : y - x = dist x y • e := by
    rw [hdist]
    dsimp [e, pinnedRadialDirection]
    rw [smul_smul, mul_inv_cancel₀ hnonzero, one_smul]
  have hve : inner ℝ (planarRotation e) e = 0 := by
    rw [real_inner_comm]
    exact planarRotation_inner_self e
  have hinner : inner ℝ (planarRotation e) (y - x) = 0 := by
    rw [hradial, real_inner_smul_right, hve]
    simp
  have hinner' : inner ℝ (planarRotation e) (x - y) = 0 := by
    have hneg : x - y = -(y - x) := by abel
    rw [hneg, inner_neg_right, hinner]
    simp
  have hprojection :
      projectionScalar (planarRotation e) x =
        projectionScalar (planarRotation e) y := by
    unfold projectionScalar
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    exact hinner'
  obtain ⟨H, hH⟩ :=
    exists_nat_gt (max (|y (0 : Fin 2)|) (|y (1 : Fin 2)|))
  have hY : ∀ j : Fin 2, |y j| ≤ (H : ℝ) := by
    intro j
    fin_cases j
    · exact (le_max_left _ _).trans hH.le
    · exact (le_max_right _ _).trans hH.le
  have hGrid :
      ∀ r : ℕ, ∃ a : Fin
        (pinnedLemma31_gridIndexBound (2 * (H + 2))),
        pinnedLemma31_gridCode (2 * (H + 2)) a
          (rationalEuclideanVectorCode 4
            (realDyadicGrid
              (euclideanAppend y (pinnedRadialDirection x y)) r), r) =
          rationalEuclideanVectorCode 3
            (realDyadicGrid
              (euclideanAppend
                (euclideanOne
                  (projectionScalar
                    (planarRotation (pinnedRadialDirection x y)) x))
                (planarRotation (pinnedRadialDirection x y))) r) := by
    intro r
    obtain ⟨a, ha⟩ :=
      pinnedLemma31_grid_cover y e he H hY r
    refine ⟨a, ?_⟩
    simpa only [e, hprojection] using ha
  have hIndexPositive :
      0 < pinnedLemma31_gridIndexBound (2 * (H + 2)) := by
    unfold pinnedLemma31_gridIndexBound
    exact Nat.zero_lt_succ _
  let : Nonempty
      (Fin (pinnedLemma31_gridIndexBound (2 * (H + 2)))) :=
    ⟨⟨0, hIndexPositive⟩⟩
  exact pinnedLemma31_projectionConditionMap_of_conditionGrid
    A x y (pinnedLemma31_gridCode (2 * (H + 2)))
    (pinnedLemma31_gridCode_computable (2 * (H + 2))) hGrid

end

end Kolmogorov.PointToSet
