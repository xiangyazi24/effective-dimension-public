/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainGrid

/-!
# Rational grid codes for the Euclidean point chain rule

Computable operations on rational-vector codes realize the coarse-grid
description and the finitely many finer-grid descriptions of a point.
This supplies the unconditional coding comparison in the Euclidean norm
used by Lutz–Lutz (2018), Theorem 3: the precision complexity of a point at a dyadic radius and
the complexity of the code of its coarse dyadic grid agree up to a logarithmic term
(`euclideanPrecisionComplexity_coarseGridCode_equiv`), also for a point obtained by appending two
points (`euclideanAppend_coarseGridCode_equiv`). Further: the conditional precision complexity
never exceeds the unconditional one up to a constant
(`conditionalPrecisionComplexityNat_le_precisionComplexityNat`), and conditioning on one of
finitely many computable transformations of the condition and the precision costs a logarithmic
term (`oracle_condition_precision_finite_cost`).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

theorem computable_rational_coordinates
    {α : Type*} [Primcodable α] {d : ℕ}
    (f : α → Fin d → ℚ)
    (hf : ∀ j : Fin d, Computable (fun a => f a j)) :
    Computable f := by
  have hv : Computable (fun a : α =>
      List.Vector.ofFn (fun j : Fin d => f a j)) :=
    Computable.vector_ofFn hf
  exact (Primrec.vector_get'.to_comp.comp hv).of_eq
    (fun a => by funext j; simp only [List.Vector.get_ofFn])

private theorem computable_rational_vector_scale {d : ℕ}
    (t : ℚ) :
    Computable (fun p : Fin d → ℚ => fun j => p j * t) := by
  apply computable_rational_coordinates
  intro j
  have heval : Computable (fun p : Fin d → ℚ => p j) :=
    Computable.fin_app.comp Computable.id (Computable.const j)
  exact computable₂_ratMul.comp heval (Computable.const t)

private def rationalScaleCode
    (d : ℕ) (t : ℚ) (s : BitString) : BitString :=
  rationalEuclideanVectorCode d
    (fun j => rationalEuclideanVectorDecode d s j * t)

private theorem rationalScaleCode_computable (d : ℕ) (t : ℚ) :
    Computable (rationalScaleCode d t) := by
  have hvec := (computable_rational_vector_scale (d := d) t).comp
    (rationalEuclideanVectorDecode_computable d)
  exact (rationalEuclideanVectorCode_computable d).comp hvec

private theorem rationalScaleCode_vector (d : ℕ) (t : ℚ)
    (p : Fin d → ℚ) :
    rationalScaleCode d t (rationalEuclideanVectorCode d p) =
      rationalEuclideanVectorCode d (fun j => p j * t) := by
  simp only [rationalScaleCode, rationalEuclideanVectorDecode_code]

private theorem rationalDyadicFloor_scale_inv
    (t : ℚ) (r k : ℕ) :
    rationalDyadicFloor (t * ((2 : ℚ) ^ k)⁻¹) (r + k) *
        (2 : ℚ) ^ k = rationalDyadicFloor t r := by
  have h0 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have h1 : (2 : ℚ) ^ r ≠ 0 := by positivity
  unfold rationalDyadicFloor
  rw [pow_add]
  have harg :
      t * ((2 : ℚ) ^ k)⁻¹ * ((2 : ℚ) ^ r * (2 : ℚ) ^ k) =
        t * (2 : ℚ) ^ r := by
    field_simp [h0]
  rw [harg]
  field_simp [h0, h1]

/-- A rational vector's coarse dyadic grid is computed from its
primitive-recursive vector code by scaling, applying the existing
fine-grid algorithm, and scaling back.
See Lutz–Lutz (2018), Theorem 3, dyadic coding. -/
noncomputable def rationalCoarseGridCode (d : ℕ) (s : BitString) (r : ℕ) :
    BitString :=
  let t : ℚ := (2 : ℚ) ^ dyadicGridShift d
  rationalScaleCode d t
    (rationalEuclideanGridCode d
      (rationalScaleCode d t⁻¹ s) r)

/-- The coarse rational dyadic-grid code is computable in both its
rational-vector input and its precision.
See Lutz–Lutz (2018), Theorem 3. -/
theorem rationalCoarseGridCode_computable (d : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalCoarseGridCode d z.1 z.2) := by
  let t : ℚ := (2 : ℚ) ^ dyadicGridShift d
  have hin : Computable (fun z : BitString × ℕ =>
      (rationalScaleCode d t⁻¹ z.1, z.2)) :=
    ((rationalScaleCode_computable d t⁻¹).comp
      Computable.fst).pair Computable.snd
  have hgrid := (rationalEuclideanGridCode_computable d).comp hin
  have hout := (rationalScaleCode_computable d t).comp hgrid
  exact hout.of_eq (fun z => rfl)

/-- Coarse-grid coding agrees exactly with the signed rational
dyadic floor in every coordinate. See Lutz–Lutz (2018),
Theorem 3. -/
theorem rationalCoarseGridCode_vector (d : ℕ)
    (p : Fin d → ℚ) (r : ℕ) :
    rationalCoarseGridCode d (rationalEuclideanVectorCode d p) r =
      rationalEuclideanVectorCode d (rationalDyadicGrid p r) := by
  simp only [rationalCoarseGridCode, rationalScaleCode_vector,
    rationalEuclideanGridCode_vector]
  congr 1
  funext j
  change
    rationalDyadicFloor
        (p j * ((2 : ℚ) ^ dyadicGridShift d)⁻¹)
        (r + dyadicGridShift d) * (2 : ℚ) ^ dyadicGridShift d =
      rationalDyadicFloor (p j) r
  exact rationalDyadicFloor_scale_inv (p j) r (dyadicGridShift d)

/-- The dyadic inverse power of two is computable from its exponent.
See Lutz–Lutz (2018), Appendix A, dyadic arithmetic. -/
theorem computable_rational_dyadic_unit :
    Computable (fun r : ℕ => ((2 : ℚ) ^ r)⁻¹) := by
  have h : Computable
      (fun r : ℕ => (1 : ℚ) / ((2 ^ r : ℕ) : ℚ)) :=
    computable_of_num_den
      (N := fun _ : ℕ => (1 : ℤ))
      (D := fun r : ℕ => 2 ^ r)
      (Computable.const 1) comp_pow
      (fun r => pow_pos (by norm_num : 0 < (2 : ℕ)) r)
      (fun _ => rfl)
  exact h.of_eq (fun r => by simp [one_div, Nat.cast_pow])

private def rationalDyadicPerturbCode
    (d : ℕ) (b : Fin d → ℚ) (k : ℕ)
    (s : BitString) (r : ℕ) : BitString :=
  rationalEuclideanVectorCode d
    (fun j => rationalEuclideanVectorDecode d s j +
      b j * ((2 : ℚ) ^ (r + k))⁻¹)

private theorem rationalDyadicPerturbCode_computable
    (d : ℕ) (b : Fin d → ℚ) (k : ℕ) :
    Computable (fun z : BitString × ℕ =>
      rationalDyadicPerturbCode d b k z.1 z.2) := by
  have hk : Computable (fun z : BitString × ℕ => z.2 + k) :=
    Computable₂.comp Primrec.nat_add.to_comp
      Computable.snd (Computable.const k)
  have hpow := computable_rational_dyadic_unit.comp hk
  have hcoord : ∀ j : Fin d,
      Computable (fun z : BitString × ℕ =>
        rationalEuclideanVectorDecode d z.1 j +
        b j * ((2 : ℚ) ^ (z.2 + k))⁻¹) := by
    intro j
    have hd : Computable (fun z : BitString × ℕ =>
        rationalEuclideanVectorDecode d z.1 j) :=
      Computable.fin_app.comp
        ((rationalEuclideanVectorDecode_computable d).comp Computable.fst)
        (Computable.const j)
    have hb := computable₂_ratMul.comp (Computable.const (b j)) hpow
    exact computable₂_ratAdd.comp hd hb
  have hv := computable_rational_coordinates
    (fun z : BitString × ℕ => fun j =>
      rationalEuclideanVectorDecode d z.1 j +
        b j * ((2 : ℚ) ^ (z.2 + k))⁻¹) hcoord
  exact (rationalEuclideanVectorCode_computable d).comp hv

private def rationalGridRefinementCode (d : ℕ)
    (b : Fin d → Fin (2 ^ dyadicGridShift d))
    (s : BitString) (r : ℕ) : BitString :=
  rationalDyadicPerturbCode d
    (fun j => ((b j).val : ℚ)) (dyadicGridShift d) s r

private theorem rationalGridRefinementCode_computable (d : ℕ)
    (b : Fin d → Fin (2 ^ dyadicGridShift d)) :
    Computable (fun z : BitString × ℕ =>
      rationalGridRefinementCode d b z.1 z.2) :=
  rationalDyadicPerturbCode_computable d
    (fun j => ((b j).val : ℚ)) (dyadicGridShift d)

private theorem rationalGridRefinementCode_exists {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∃ b : Fin d → Fin (2 ^ dyadicGridShift d),
      rationalGridRefinementCode d b
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) r =
      rationalEuclideanVectorCode d
        (realDyadicGrid z (r + dyadicGridShift d)) := by
  obtain ⟨e, he, hnum⟩ :=
    realDyadicGrid_precision_refinement z r (dyadicGridShift d)
  let b : Fin d → Fin (2 ^ dyadicGridShift d) :=
    fun j => ⟨(e j).toNat, by
      have hpow :
          (((2 : ℕ) ^ dyadicGridShift d : ℕ) : ℤ) =
            (2 : ℤ) ^ dyadicGridShift d := by norm_cast
      have hnat : ((e j).toNat : ℤ) = e j :=
        Int.toNat_of_nonneg (he j).1
      have hbound := (he j).2
      omega⟩
  refine ⟨b, ?_⟩
  unfold rationalGridRefinementCode rationalDyadicPerturbCode
  rw [rationalEuclideanVectorDecode_code]
  congr 1
  funext j
  have hb : (((b j).val : ℕ) : ℚ) = (e j : ℚ) := by
    have hcast : ((e j).toNat : ℤ) = e j :=
      Int.toNat_of_nonneg (he j).1
    exact_mod_cast hcast
  beta_reduce
  rw [hb]
  have hcast :
      (⌊z j * (2 : ℝ) ^ (r + dyadicGridShift d)⌋ : ℚ) =
      (⌊z j * (2 : ℝ) ^ r⌋ : ℚ) *
        (2 : ℚ) ^ dyadicGridShift d + (e j : ℚ) := by
    exact_mod_cast hnum j
  simp only [realDyadicGrid, realDyadicFloor]
  rw [hcast, pow_add]
  have hzeroR : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hzeroS : (2 : ℚ) ^ dyadicGridShift d ≠ 0 := by positivity
  field_simp [hzeroR, hzeroS]

private noncomputable def rationalGridNearbyCode (d : ℕ)
    (b : Fin d → Fin 3) (s : BitString) (r : ℕ) : BitString :=
  rationalDyadicPerturbCode d
    (fun j => (((b j).val : ℚ) - 1)) 0
    (rationalCoarseGridCode d s r) r

private theorem rationalGridNearbyCode_computable (d : ℕ)
    (b : Fin d → Fin 3) :
    Computable (fun z : BitString × ℕ =>
      rationalGridNearbyCode d b z.1 z.2) := by
  have hc := rationalCoarseGridCode_computable d
  have hargs : Computable (fun z : BitString × ℕ =>
      (rationalCoarseGridCode d z.1 z.2, z.2)) :=
    hc.pair Computable.snd
  have hcomposite := (rationalDyadicPerturbCode_computable d
    (fun j => (((b j).val : ℚ) - 1)) 0).comp hargs
  exact hcomposite

private theorem rationalGridNearbyCode_exists {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d))
    (p : Fin d → ℚ) (r : ℕ)
    (hp : rationalEuclideanPoint p ∈ Metric.ball z (dyadicRadius r)) :
    ∃ b : Fin d → Fin 3,
      rationalGridNearbyCode d b
        (rationalEuclideanVectorCode d p) r =
      rationalEuclideanVectorCode d (realDyadicGrid z r) := by
  obtain ⟨e, he, hgrid⟩ := realDyadicGrid_of_nearby_rational z p r hp
  let b : Fin d → Fin 3 :=
    fun j => ⟨(e j + 1).toNat, by
      have h := he j
      omega⟩
  refine ⟨b, ?_⟩
  unfold rationalGridNearbyCode rationalDyadicPerturbCode
  rw [rationalCoarseGridCode_vector,
    rationalEuclideanVectorDecode_code]
  congr 1
  funext j
  have hej := he j
  have hb : (((b j).val : ℚ) - 1) = (e j : ℚ) := by
    have hv : (((b j).val : ℕ) : ℤ) = e j + 1 := by
      change ((e j + 1).toNat : ℤ) = e j + 1
      exact Int.toNat_of_nonneg (by omega)
    have hi : (((b j).val : ℤ) - 1) = e j := by omega
    exact_mod_cast hi
  have heqj :
      realDyadicGrid z r j =
        ((⌊(p j : ℝ) * (2 : ℝ) ^ r⌋ + e j : ℤ) : ℚ) /
          (2 : ℚ) ^ r :=
    congrArg (fun v : Fin d → ℚ => v j) hgrid
  change rationalDyadicGrid p r j +
      (((b j).val : ℚ) - 1) * ((2 : ℚ) ^ r)⁻¹ =
        realDyadicGrid z r j
  rw [hb, heqj]
  have hfloor :
      ⌊(p j : ℝ) * (2 : ℝ) ^ r⌋ =
        ⌊(p j) * (2 : ℚ) ^ r⌋ := by
    norm_cast
  rw [hfloor]
  simp only [rationalDyadicGrid, rationalDyadicFloor]
  push_cast
  ring

private theorem log_precision_le_four (r : ℕ) :
    2 * Real.logb 2 ((r : ℝ) + 1) ≤
      4 * Real.logb 2 ((r : ℝ) + 2) := by
  have hm :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
      (by linarith)
  have hp : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  linarith

/-- A point's oracle precision complexity is bounded by the
complexity of its coarse dyadic-grid code plus a fixed logarithmic
precision overhead. See Lutz–Lutz (2018), Theorem 3, grid comparison. -/
theorem euclideanPrecisionComplexity_le_coarseGridCode
    (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) : ℝ) +
        4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  let : Nonempty (Fin d → Fin (2 ^ dyadicGridShift d)) :=
    ⟨fun _ => ⟨0, by positivity⟩⟩
  obtain ⟨c, hc⟩ := oracle_precision_parameter_finite_cost A
    (fun b : Fin d → Fin (2 ^ dyadicGridShift d) =>
      fun t : BitString × ℕ =>
        rationalGridRefinementCode d b t.1 t.2)
    (rationalGridRefinementCode_computable d)
  refine ⟨c, ?_⟩
  intro z r
  obtain ⟨b, hb⟩ := rationalGridRefinementCode_exists z r
  have hbound := hc b
    (rationalEuclideanVectorCode d (realDyadicGrid z r)) r
  rw [hb] at hbound
  have hpoint := euclideanPrecisionComplexity_le_fineGridCode A z r
  have hpointR :
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) ≤
      (oracleComplexity A (rationalEuclideanVectorCode d
        (realDyadicGrid z (r + dyadicGridShift d))) : ℝ) := by
    exact_mod_cast hpoint
  linarith [log_precision_le_four r]

/-- The coarse dyadic-grid code has oracle prefix complexity at
most that of a shortest rational-center description plus a fixed
logarithmic precision overhead. See Lutz–Lutz (2018),
Theorem 3, grid comparison. -/
theorem oracle_coarseGridCode_le_euclideanPrecisionComplexity
    (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      (oracleComplexity A
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) +
        4 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c₀, hc₀⟩ :=
    euclideanPrecisionComplexity_canonical_attained A d
  obtain ⟨c₁, hc₁⟩ := oracle_precision_parameter_finite_cost A
    (fun b : Fin d → Fin 3 =>
      fun t : BitString × ℕ =>
        rationalGridNearbyCode d b t.1 t.2)
    (rationalGridNearbyCode_computable d)
  refine ⟨(c₀ : ℝ) + c₁, ?_⟩
  intro z r
  obtain ⟨i, hi, hcost⟩ := hc₀ z r
  let p : Fin d → ℚ :=
    (@Encodable.decode (Fin d → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hp : rationalEuclideanPoint p ∈ Metric.ball z (dyadicRadius r) := by
    exact Metric.mem_ball.mpr (by
      simpa only [p, euclideanPresentation_center_rationalVector] using hi)
  obtain ⟨b, hb⟩ := rationalGridNearbyCode_exists z p r hp
  have hbound := hc₁ b (rationalEuclideanVectorCode d p) r
  rw [hb] at hbound
  have hindex :
      rationalEuclideanVectorCode d p =
        natBits (euclideanCanonicalIndex d i) := by
    rfl
  rw [hindex] at hbound
  have hcostR :
      (oracleComplexity A (natBits (euclideanCanonicalIndex d i)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) A z
          (dyadicRadius r) : ℝ) + (c₀ : ℝ) := by
    exact_mod_cast hcost
  linarith [log_precision_le_four r]

/-- The oracle complexities of a rational Euclidean point at
precision r and of its signed coarse dyadic-grid code agree
up to a logarithmic precision term uniform in the point.
See Lutz–Lutz (2018), Theorem 3, grid comparison. -/
theorem euclideanPrecisionComplexity_coarseGridCode_equiv
    (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation d) A z
        (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A
          (rationalEuclideanVectorCode d (realDyadicGrid z r)) : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((oracleComplexity A
          (rationalEuclideanVectorCode d (realDyadicGrid z r)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) A z
          (dyadicRadius r) : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨c₁, h₁⟩ := euclideanPrecisionComplexity_le_coarseGridCode A d
  obtain ⟨c₂, h₂⟩ := oracle_coarseGridCode_le_euclideanPrecisionComplexity A d
  refine ⟨max c₁ c₂, ?_⟩
  intro z r
  constructor
  · exact (h₁ z r).trans (by gcongr; exact le_max_left c₁ c₂)
  · exact (h₂ z r).trans (by gcongr; exact le_max_right c₁ c₂)

/-- The joint oracle precision complexity of two Euclidean
coordinate blocks agrees with the condition-first pair of their
coarse grid codes up to a logarithmic precision overhead.
See Lutz–Lutz (2018), Theorem 3, joint grid comparison. -/
theorem euclideanAppend_coarseGridCode_equiv
    (A : Set ℕ) (m n : ℕ) :
    ∃ c : ℝ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      ((precisionComplexityNat (euclideanPresentation (m + n)) A
        (euclideanAppend x y) (dyadicRadius r) : ℝ) ≤
        (oracleComplexity A
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid y r))
            (rationalEuclideanVectorCode m (realDyadicGrid x r))) : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c) ∧
      ((oracleComplexity A
          (pairCode
            (rationalEuclideanVectorCode n (realDyadicGrid y r))
            (rationalEuclideanVectorCode m (realDyadicGrid x r))) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation (m + n)) A
          (euclideanAppend x y) (dyadicRadius r) : ℝ) +
          4 * Real.logb 2 ((r : ℝ) + 2) + c) := by
  obtain ⟨c₁, hc₁⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv
    A (m + n)
  obtain ⟨c₂, hc₂⟩ := oracle_realDyadicGrid_condition_first_equiv A m n
  refine ⟨c₁ + (c₂ : ℝ), ?_⟩
  intro x y r
  have hgrid := hc₁ (euclideanAppend x y) r
  have hpair := hc₂ x y r
  have hpairR₁ :
      (oracleComplexity A
        (rationalEuclideanVectorCode (m + n)
          (realDyadicGrid (euclideanAppend x y) r)) : ℝ) ≤
      (oracleComplexity A
        (pairCode
          (rationalEuclideanVectorCode n (realDyadicGrid y r))
          (rationalEuclideanVectorCode m (realDyadicGrid x r))) : ℝ) +
        (c₂ : ℝ) := by exact_mod_cast hpair.1
  have hpairR₂ :
      (oracleComplexity A
        (pairCode
          (rationalEuclideanVectorCode n (realDyadicGrid y r))
          (rationalEuclideanVectorCode m (realDyadicGrid x r))) : ℝ) ≤
      (oracleComplexity A
        (rationalEuclideanVectorCode (m + n)
          (realDyadicGrid (euclideanAppend x y) r)) : ℝ) +
        (c₂ : ℝ) := by exact_mod_cast hpair.2
  constructor <;> linarith


/-- The maximum-over-conditions precision complexity is bounded
by unconditional precision complexity of the output point, up to
a constant independent of both points and of precision.
See Lutz–Lutz (2018), Section 4, equation (4.2). -/
theorem conditionalPrecisionComplexityNat_le_precisionComplexityNat
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀
      (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      conditionalPrecisionComplexityNat m n hm hn A x y r r ≤
        precisionComplexityNat (euclideanPresentation m) A x
          (dyadicRadius r) + c := by
  obtain ⟨c₀, hc₀⟩ := euclideanPrecisionComplexity_canonical_attained A m
  obtain ⟨c₁, hc₁⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨c₀ + c₁, ?_⟩
  intro x y r
  obtain ⟨i, hi, hcost⟩ := hc₀ x r
  apply conditionalPrecisionComplexityNat_le_of_approximants
    m n hm hn A x y r r
    (precisionComplexityNat (euclideanPresentation m) A x
      (dyadicRadius r) + (c₀ + c₁))
  intro j hj
  refine ⟨i, hi, ?_⟩
  have hignore :
      oracleConditionalIndexComplexity A
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) ≤
        oracleNatComplexity A (euclideanCanonicalIndex m i) + c₁ := by
    simpa only [oracleConditionalIndexComplexity, oracleNatComplexity,
      oracleComplexity] using
      hc₁ (natBits (euclideanCanonicalIndex m i))
        (natBits (euclideanCanonicalIndex n j))
  omega


/-- Computing a conditional context from a rational code and a
precision, with one of finitely many prescribed choices, costs at
most one self-delimiting description of the precision.
The bound is uniform in the output and the original condition.
See Lutz–Lutz (2018), Theorem 3, conditional coding. -/
theorem oracle_condition_precision_finite_cost
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set ℕ)
    (f : ι → BitString × ℕ → BitString)
    (hf : ∀ a, Computable (f a)) :
    ∃ c : ℝ, ∀ (a : ι) (u s : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A u s : ℝ) ≤
        (oraclePrefixComplexityNat A u (f a (s, r)) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  classical
  obtain ⟨cremove, hremove⟩ := oracle_conditional_remove_short_info A
  obtain ⟨clog, hlog⟩ := oracleNatComplexity_log_bound A
  let g : ι → BitString → BitString := fun a w =>
    f a (decodeFirst w, decodeBits (decodeSecond w))
  have hg (a : ι) : Computable (g a) := by
    have hargs : Computable (fun w : BitString =>
        (decodeFirst w, decodeBits (decodeSecond w))) :=
      decodeFirst_computable.pair
        (decodeBits_computable.comp decodeSecond_computable)
    exact (hf a).comp hargs
  let C : ι → ℕ := fun a =>
    Classical.choose (oracle_condition_map_le A (g a) (hg a))
  let S : Finset ℕ := Finset.univ.image C
  let a₀ : ι := Classical.choice inferInstance
  have hS : S.Nonempty := by
    refine ⟨C a₀, ?_⟩
    exact Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, rfl⟩
  let cmax := S.max' hS
  have hC (a : ι) : C a ≤ cmax :=
    Finset.le_max' S (C a)
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  refine ⟨(cremove : ℝ) + (cmax : ℝ) + clog, ?_⟩
  intro a u s r
  have heval : g a (pairCode s (natBits r)) = f a (s, r) := by
    simp [g, decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits]
  have hmap :
      oraclePrefixComplexityNat A u (pairCode s (natBits r)) ≤
        oraclePrefixComplexityNat A u (f a (s, r)) + C a := by
    simpa only [heval] using
      (Classical.choose_spec
        (oracle_condition_map_le A (g a) (hg a)))
        u (pairCode s (natBits r))
  have hremoveNat :
      oraclePrefixComplexityNat A u s ≤
        oraclePrefixComplexityNat A u (pairCode s (natBits r)) +
          oracleNatComplexity A r + cremove := by
    simpa only [oracleNatComplexity, oracleComplexity] using
      hremove u s (natBits r)
  have hnat :
      oraclePrefixComplexityNat A u s ≤
        oraclePrefixComplexityNat A u (f a (s, r)) +
          oracleNatComplexity A r + cremove + C a := by
    omega
  have hreal :
      (oraclePrefixComplexityNat A u s : ℝ) ≤
        (oraclePrefixComplexityNat A u (f a (s, r)) : ℝ) +
          (oracleNatComplexity A r : ℝ) +
            (cremove : ℝ) + (C a : ℝ) := by
    exact_mod_cast hnat
  have hlog := hlog r
  have hcle : (C a : ℝ) ≤ (cmax : ℝ) := by exact_mod_cast hC a
  linarith

private theorem oracle_condition_nearbyGrid_cost
    (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀ (b : Fin d → Fin 3)
      (u s : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A u s : ℝ) ≤
        (oraclePrefixComplexityNat A u
          (rationalGridNearbyCode d b s r) : ℝ) +
            2 * Real.logb 2 ((r : ℝ) + 1) + c :=
  oracle_condition_precision_finite_cost A
    (fun b : Fin d → Fin 3 =>
      fun z : BitString × ℕ => rationalGridNearbyCode d b z.1 z.2)
    (rationalGridNearbyCode_computable d)

private theorem oracle_condition_refinementGrid_cost
    (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀
      (b : Fin d → Fin (2 ^ dyadicGridShift d))
      (u s : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A u s : ℝ) ≤
        (oraclePrefixComplexityNat A u
          (rationalGridRefinementCode d b s r) : ℝ) +
            2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  let : Nonempty (Fin d → Fin (2 ^ dyadicGridShift d)) :=
    ⟨fun _ => ⟨0, by positivity⟩⟩
  exact oracle_condition_precision_finite_cost A
    (fun b : Fin d → Fin (2 ^ dyadicGridShift d) =>
      fun z : BitString × ℕ => rationalGridRefinementCode d b z.1 z.2)
    (rationalGridRefinementCode_computable d)

/-- The center of the half-open dyadic cube of side `2^{-r}` that contains `z`: the dyadic
rational `d_{r,i}` of Stull (2021), Section 3.1. -/
noncomputable def realDyadicCenter {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    Fin d → ℚ :=
  fun j => realDyadicGrid z r j + (1 / 2 : ℚ) * ((2 : ℚ) ^ (r + 0))⁻¹

/-- The cube center has the same oracle complexity as the cube corner up to a logarithmic
precision term uniform in the point. -/
theorem oracle_dyadicCenter_corner_equiv (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      (oracleComplexity A (rationalEuclideanVectorCode d (realDyadicCenter z r)) : ℝ) ≤
        (oracleComplexity A (rationalEuclideanVectorCode d (realDyadicGrid z r)) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c ∧
      (oracleComplexity A (rationalEuclideanVectorCode d (realDyadicGrid z r)) : ℝ) ≤
        (oracleComplexity A (rationalEuclideanVectorCode d (realDyadicCenter z r)) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  obtain ⟨c₁, h₁⟩ := oracle_precision_parameter_cost A
    (fun t : BitString × ℕ => rationalDyadicPerturbCode d (fun _ => (1 / 2 : ℚ)) 0 t.1 t.2)
    (rationalDyadicPerturbCode_computable d _ 0)
  obtain ⟨c₂, h₂⟩ := oracle_precision_parameter_cost A
    (fun t : BitString × ℕ => rationalDyadicPerturbCode d (fun _ => (-(1 / 2) : ℚ)) 0 t.1 t.2)
    (rationalDyadicPerturbCode_computable d _ 0)
  refine ⟨max c₁ c₂, fun z r => ⟨?_, ?_⟩⟩
  · have h := h₁ (rationalEuclideanVectorCode d (realDyadicGrid z r)) r
    have he : rationalDyadicPerturbCode d (fun _ => (1 / 2 : ℚ)) 0
        (rationalEuclideanVectorCode d (realDyadicGrid z r)) r =
        rationalEuclideanVectorCode d (realDyadicCenter z r) := by
      unfold rationalDyadicPerturbCode
      rw [rationalEuclideanVectorDecode_code]
      rfl
    simp only [he] at h
    linarith [le_max_left c₁ c₂]
  · have h := h₂ (rationalEuclideanVectorCode d (realDyadicCenter z r)) r
    have he : rationalDyadicPerturbCode d (fun _ => (-(1 / 2) : ℚ)) 0
        (rationalEuclideanVectorCode d (realDyadicCenter z r)) r =
        rationalEuclideanVectorCode d (realDyadicGrid z r) := by
      unfold rationalDyadicPerturbCode
      rw [rationalEuclideanVectorDecode_code]
      congr 1
      funext j
      simp only [realDyadicCenter]
      ring
    simp only [he] at h
    linarith [le_max_right c₁ c₂]

/-- **Stull (2021), Lemma 11 (Case–Lutz).** The oracle precision complexity of a Euclidean
point at precision `r` and the oracle complexity of the center `d_{r,i}` of the dyadic cube
of side `2^{-r}` containing it differ by `O(log r)`, uniformly in the point. Stated for every
point of `ℝⁿ`, not only for `[0,1)ⁿ`. -/
theorem stull_lemma11 (A : Set ℕ) (d : ℕ) :
    ∃ c : ℝ, ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      |(precisionComplexityNat (euclideanPresentation d) A z (dyadicRadius r) : ℝ) -
        (oracleComplexity A (rationalEuclideanVectorCode d (realDyadicCenter z r)) : ℝ)| ≤
        6 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c₁, h₁⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A d
  obtain ⟨c₂, h₂⟩ := oracle_dyadicCenter_corner_equiv A d
  refine ⟨c₁ + c₂, fun z r => ?_⟩
  have hl := log_precision_le_four r
  have hm : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  obtain ⟨a1, a2⟩ := h₁ z r
  obtain ⟨b1, b2⟩ := h₂ z r
  rw [abs_le]
  constructor <;> linarith

end Kolmogorov.PointToSet
