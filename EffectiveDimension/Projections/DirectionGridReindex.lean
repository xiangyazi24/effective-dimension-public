/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereDeletion

/-! # Reindexing the finite direction grid
Ordered coordinate pairs and remaining grid coordinates in Lutz–Stull,
Section 4.1 and Appendix A.1. -/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The canonical dyadic grid commutes with a reindexing of coordinates. -/
theorem directionGrid_reindex {d : ℕ} (e : EuclideanSpace ℝ (Fin d))
    (π : Equiv.Perm (Fin d)) (u : ℕ) (k : Fin d) :
    realDyadicGrid (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e) u k =
      realDyadicGrid e u (π.symm k) := by
  simp [realDyadicGrid, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The canonical omitted and retained grids are precisely the
corresponding coordinates of the original canonical grid. -/
theorem directionGrid_blocks {n : ℕ} (e : EuclideanSpace ℝ (Fin (2+n)))
    (π : Equiv.Perm (Fin (2+n))) (u : ℕ) :
    let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
    realDyadicGrid (sphereOmittedPair v) u =
      (fun k => realDyadicGrid e u (π.symm (Fin.castAdd n k))) ∧
    realDyadicGrid (sphereRetainedBlock v) u =
      (fun k => realDyadicGrid e u (π.symm (Fin.natAdd 2 k))) := by
  dsimp only
  constructor
  · funext k
    simp [realDyadicGrid, sphereOmittedPair, LinearIsometryEquiv.piLpCongrLeft_apply]
  · funext k
    simp [realDyadicGrid, sphereRetainedBlock, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Pad the two omitted slots by zero and return the retained
rational vector to the original coordinate order. -/
def directionGrid_pad {n : ℕ} (π : Equiv.Perm (Fin (2+n))) (q : Fin n → ℚ) :
    Fin (2+n) → ℚ :=
  fun k => Fin.append (fun _ : Fin 2 => (0 : ℚ)) q (π k)

/-- Padding a rational retained-vector word is a computable finite
operation; no test of real equality or oracle is used. -/
theorem directionGrid_pad_computable {n : ℕ} (π : Equiv.Perm (Fin (2+n))) :
    Computable (fun w : BitString =>
      rationalEuclideanVectorCode (2+n)
        (directionGrid_pad π (rationalEuclideanVectorDecode n w))) := by
  let f := fun w : BitString => directionGrid_pad π (rationalEuclideanVectorDecode n w)
  have hcoord (k : Fin (2+n)) : Computable (fun w : BitString => f w (π.symm k)) := by
    induction k using Fin.addCases with
    | left i =>
      simpa only [f, directionGrid_pad, Equiv.apply_symm_apply, Fin.append_left] using
        (Computable.const (α := BitString) (0 : ℚ))
    | right j =>
      have h := Computable.fin_app.comp (rationalEuclideanVectorDecode_computable n) (Computable.const j)
      simpa only [f, directionGrid_pad, Equiv.apply_symm_apply, Fin.append_right, id_eq] using h
  have hf₀ (k : Fin (2+n)) : Computable (fun w : BitString => f w k) := by
    simpa only [Equiv.symm_apply_apply] using hcoord (π k)
  have hf₁ : Computable (fun w : BitString => List.Vector.ofFn (fun k => f w k)) :=
    Computable.vector_ofFn hf₀
  have hf : Computable f := (Primrec.vector_get'.to_comp.comp hf₁).of_eq
    (fun w => by funext k; simp only [List.Vector.get_ofFn])
  exact (rationalEuclideanVectorCode_computable (2+n)).comp hf

/-- Once the omitted slots of a permutation are placed, the omitted
grid uses the prescribed order and the padded retained grid agrees
with the original in every other coordinate. -/
theorem directionGrid_pair_of_places {n : ℕ} (e : EuclideanSpace ℝ (Fin (2+n)))
    (i j : Fin (2+n)) (π : Equiv.Perm (Fin (2+n)))
    (hi : π.symm (Fin.castAdd n (0 : Fin 2)) = i)
    (hj : π.symm (Fin.castAdd n (1 : Fin 2)) = j) :
      ∀ u : ℕ,
        let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
        let q := directionGrid_pad π (realDyadicGrid (sphereRetainedBlock v) u)
        realDyadicGrid (sphereOmittedPair v) u 0 = realDyadicGrid e u i ∧
        realDyadicGrid (sphereOmittedPair v) u 1 = realDyadicGrid e u j ∧
        q i = 0 ∧ q j = 0 ∧
        ∀ k : Fin (2+n), k ≠ i → k ≠ j → q k = realDyadicGrid e u k := by
  intro u
  dsimp only
  let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
  let q := realDyadicGrid (sphereRetainedBlock v) u
  obtain ⟨hleft, hright⟩ := directionGrid_blocks e π u
  have hi' : π i = Fin.castAdd n (0 : Fin 2) := by rw [← hi, Equiv.apply_symm_apply]
  have hj' : π j = Fin.castAdd n (1 : Fin 2) := by rw [← hj, Equiv.apply_symm_apply]
  rw [hleft]
  change _ ∧ _ ∧ directionGrid_pad π q i = 0 ∧ directionGrid_pad π q j = 0 ∧ _
  refine ⟨congrArg (realDyadicGrid e u) hi, congrArg (realDyadicGrid e u) hj, ?_, ?_, ?_⟩
  · simp only [directionGrid_pad, hi', Fin.append_left]
  · simp only [directionGrid_pad, hj', Fin.append_left]
  · intro k hki hkj
    have hk' : π.symm (π k) ≠ i ∧ π.symm (π k) ≠ j := by
      simpa only [Equiv.symm_apply_apply] using And.intro hki hkj
    suffices H : ∀ l : Fin (2+n), π.symm l ≠ i → π.symm l ≠ j →
        Fin.append (fun _ : Fin 2 => (0 : ℚ)) q l = realDyadicGrid e u (π.symm l) by
      simpa only [directionGrid_pad, Equiv.symm_apply_apply] using H (π k) hk'.1 hk'.2
    intro l
    induction l using Fin.addCases with
    | left a =>
      fin_cases a
      · intro h _
        exact False.elim (h hi)
      · intro _ h
        exact False.elim (h hj)
    | right a =>
      intro _ _
      rw [Fin.append_right]
      exact congrFun hright a

/-- For any selected ordered pair, one permutation works at every
precision: the omitted block uses that order and the padded retained
word equals the original grid in exactly the other coordinates. -/
theorem directionGrid_places_pair {n : ℕ} (e : EuclideanSpace ℝ (Fin (2+n)))
    (i j : Fin (2+n)) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin (2+n)),
      π.symm (Fin.castAdd n (0 : Fin 2)) = i ∧
      π.symm (Fin.castAdd n (1 : Fin 2)) = j ∧
      ∀ u : ℕ,
        let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
        let q := directionGrid_pad π (realDyadicGrid (sphereRetainedBlock v) u)
        realDyadicGrid (sphereOmittedPair v) u 0 = realDyadicGrid e u i ∧
        realDyadicGrid (sphereOmittedPair v) u 1 = realDyadicGrid e u j ∧
        q i = 0 ∧ q j = 0 ∧
        ∀ k : Fin (2+n), k ≠ i → k ≠ j → q k = realDyadicGrid e u k := by
  obtain ⟨π, hi, hj⟩ := spherePermutation_places_pair n i j hij
  exact ⟨π, hi, hj, directionGrid_pair_of_places e i j π hi hj⟩

end Kolmogorov.PointToSet
