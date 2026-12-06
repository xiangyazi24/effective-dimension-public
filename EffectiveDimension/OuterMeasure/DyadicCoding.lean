/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.DyadicAggregatedPrefixMass
import EffectiveDimension.OuterMeasure.DyadicCubes
import EffectiveDimension.OuterMeasure.SetComplexity

/-! # Coding the prefix-machine mass of half-open dyadic cubes -/

namespace Kolmogorov.PointToSet

open scoped ENNReal

private noncomputable def cubeRepresentative {n : ℕ} (r : ℕ) (m : Fin n → ℤ) :
    Fin n → ℚ := fun i => (m i : ℚ) / (2 : ℚ)^r

private theorem cubeRepresentative_mem {n : ℕ} (r : ℕ) (m : Fin n → ℤ) :
    rationalEuclideanPoint (cubeRepresentative r m) ∈ dyadicCube r m := by
  rw [mem_dyadicCube_iff]
  intro i
  simp only [rationalEuclideanPoint_apply, cubeRepresentative, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ)^r ≠ 0)]
  exact ⟨le_rfl, by linarith⟩

private theorem grid_eq_cubeRepresentative {n : ℕ} (r : ℕ) (m : Fin n → ℤ)
    (q : Fin n → ℚ) (hq : rationalEuclideanPoint q ∈ dyadicCube r m) :
    rationalDyadicGrid q r = cubeRepresentative r m := by
  funext i
  change dyadicCubeAddress r (rationalEuclideanPoint q) = m at hq
  have hi := congrFun hq i
  change ⌊(2 : ℝ)^r * (q i : ℝ)⌋ = m i at hi
  have hj : ⌊q i * (2 : ℚ)^r⌋ = m i := by
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast
    rwa [mul_comm]
  simp [rationalDyadicGrid, rationalDyadicFloor, cubeRepresentative, hj]

private noncomputable def cubeRecode (n : ℕ) (z a : BitString) : BitString :=
  rationalEuclideanVectorCode n (rationalDyadicGrid (rationalEuclideanVectorDecode n a)
    (decodeBits z))

private theorem cubeRecode_comp_vector {α : Type*} [Primcodable α] {n : ℕ}
    (f : α → Fin n → ℚ) (hf : ∀ j : Fin n, Computable (fun a => f a j)) :
    Computable f := by
  have hv : Computable (fun a : α => List.Vector.ofFn (fun j : Fin n => f a j)) :=
    Computable.vector_ofFn hf
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun a => by
    funext j
    simp only [List.Vector.get_ofFn])

private theorem cubeRecode_coord_comp
    {α : Type*} [Primcodable α]
    (f : α → ℚ) (g : α → ℕ)
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => rationalDyadicFloor (f a) (g a)) := by
  have h := rationalDyadicFloor_computable.comp (hf.pair hg)
  exact h

private theorem cubeRecode_rationalGrid_computable (d : ℕ) :
    Computable (fun z : (Fin d → ℚ) × ℕ =>
      rationalDyadicGrid z.1 z.2) := by
  have hcoord : ∀ j : Fin d, Computable
      (fun z : (Fin d → ℚ) × ℕ =>
        rationalDyadicFloor (z.1 j) z.2) := by
    intro j
    have hq : Computable
        (fun z : (Fin d → ℚ) × ℕ => z.1 j) := by
      have hfst : Computable
          (fun z : (Fin d → ℚ) × ℕ => z.1) := Computable.fst
      have h := Computable.fin_app.comp hfst (Computable.const j)
      exact h
    have hsnd : Computable
        (fun z : (Fin d → ℚ) × ℕ => z.2) := Computable.snd
    exact cubeRecode_coord_comp
      (fun z : (Fin d → ℚ) × ℕ => z.1 j) (fun z : (Fin d → ℚ) × ℕ => z.2)
      hq hsnd
  have h := cubeRecode_comp_vector
    (fun z : (Fin d → ℚ) × ℕ => rationalDyadicGrid z.1 z.2)
    (by
      intro j
      simpa only [rationalDyadicGrid] using hcoord j)
  exact h

private theorem cubeRecode_computable (n : ℕ) : Computable₂ (cubeRecode n) := by
  have hq : Computable (fun p : BitString × BitString => rationalEuclideanVectorDecode n p.2) :=
    (rationalEuclideanVectorDecode_computable n).comp Computable.snd
  have hn : Computable (fun p : BitString × BitString => decodeBits p.1) :=
    decodeBits_computable.comp Computable.fst
  have h := (rationalEuclideanVectorCode_computable n).comp
    ((cubeRecode_rationalGrid_computable n).comp (hq.pair hn))
  exact h.to₂

/-- One constant works for every scale and every half-open cube in the given
ambient dimension. In exponential form, aggregating rational prefix-machine
mass over a cube pays the scale's prefix weight once. -/
theorem dyadicCubeMass_mul_scaleWeight_le_setWeight (n : ℕ) (U : Map)
    (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ (r : ℕ) (m : Fin n → ℤ),
      (2 : ℝ≥0∞)⁻¹ ^ c * complexityWeight (KPPlain U (natBits r)) *
        (∑' q : {q : Fin n → ℚ // rationalEuclideanPoint q ∈ dyadicCube r m},
          aprioriMeasure U (rationalEuclideanVectorCode n q.1) []) ≤
          rationalSetWeight U (dyadicCube r m) := by
  classical
  obtain ⟨c, hc⟩ := uniformAggregateMass_mul_parameterWeight_le_prefixWeight
    U hU (cubeRecode n) (cubeRecode_computable n)
  refine ⟨c, fun r m => ?_⟩
  let x := rationalEuclideanVectorCode n (cubeRepresentative r m)
  let g (a : BitString) := if cubeRecode n (natBits r) a = x then aprioriMeasure U a [] else 0
  have hinj : Function.Injective (rationalEuclideanVectorCode n) := fun a b h => by
    simpa only [rationalEuclideanVectorDecode_code] using
      congrArg (rationalEuclideanVectorDecode n) h
  let I := {q : Fin n → ℚ // rationalEuclideanPoint q ∈ dyadicCube r m}
  have hh : (∑' q : I, aprioriMeasure U (rationalEuclideanVectorCode n q.1) []) ≤ ∑' a, g a := by
    refine (ENNReal.tsum_le_tsum (g := fun q : I => g (rationalEuclideanVectorCode n q.1)) ?_).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (hinj.comp Subtype.val_injective) g)
    intro q
    have hg : cubeRecode n (natBits r) (rationalEuclideanVectorCode n q.1) = x := by
      have hr : decodeBits (natBits r) = r := decodeBits_natBits r
      simp only [cubeRecode, rationalEuclideanVectorDecode_code, hr, x]
      rw [grid_eq_cubeRepresentative r m q.1 q.2]
    simp [g, hg]
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ c * complexityWeight (KPPlain U (natBits r)) * (∑' a, g a) := by
      gcongr
    _ ≤ complexityWeight (KPPlain U x) := hc x (natBits r)
    _ ≤ rationalSetWeight U (dyadicCube r m) :=
      prefixWeight_le_rationalSetWeight U (cubeRepresentative_mem r m)

end Kolmogorov.PointToSet
