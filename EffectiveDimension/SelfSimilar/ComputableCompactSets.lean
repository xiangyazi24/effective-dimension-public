/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ComputableFiniteApproximation
import EffectiveDimension.Euclidean.PointChainComparison
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools

/-!
# Computable distance and effective compactness

A bounded nonempty set with computable distance has computable two-sided
finite rational approximations. A finite dyadic grid is filtered by
rational upper tests on the distance. A containing rational ball supplies
the bounding cube, and the empty set is treated separately.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Theorem 6.1 and Corollary 6.2.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric Set
open scoped Computability

noncomputable section

def rationalLineGrid (B t : ℕ) : List ℚ :=
  (List.range (2 * B * 2 ^ t + 1)).map
    (fun a : ℕ => (a : ℚ) * halfPowQ t - B)

theorem rationalLineGrid_computable (B : ℕ) :
    Computable (rationalLineGrid B) := by
  have hsize := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const (2 * B)) primrec_two_pow_aux)
    (Primrec.const 1)
  have hlist := Primrec.list_range.to_comp.comp hsize.to_comp
  have hfirst : Computable (fun z : ℕ × ℕ => z.1) := Computable.fst
  have hsecond : Computable (fun z : ℕ × ℕ => z.2) := Computable.snd
  have hcast := ComputableReals.computable_natCastRat.comp hsecond
  have hpow := halfPowQ_computable.comp hfirst
  have hmul := computable₂_ratMul.comp hcast hpow
  have hvalue := computable₂_ratSub.comp hmul (Computable.const (B : ℚ))
  have h := computable_finiteList_map
    (fun t => List.range (2 * B * 2 ^ t + 1)) hlist
    (fun z : ℕ × ℕ => (z.2 : ℚ) * halfPowQ z.1 - B) hvalue
  exact h.of_eq (fun t => by
    simp only [rationalLineGrid])

theorem realDyadicFloor_mem_rationalLineGrid
    (B t : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-(B : ℝ)) B) :
    realDyadicFloor x t ∈ rationalLineGrid B t := by
  let N : ℕ := B * 2 ^ t
  have hp : 0 < (2 : ℝ) ^ t := by positivity
  have hN : (N : ℝ) = (B : ℝ) * (2 : ℝ) ^ t := by
    simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hlo : -(N : ℝ) ≤ x * (2 : ℝ) ^ t := by
    rw [hN]
    nlinarith only [mul_le_mul_of_nonneg_right hx.1 hp.le]
  have hhi : x * (2 : ℝ) ^ t ≤ (N : ℝ) := by
    rw [hN]
    exact mul_le_mul_of_nonneg_right hx.2 hp.le
  have hfloorLo : -(N : ℤ) ≤ ⌊x * (2 : ℝ) ^ t⌋ := by
    apply Int.le_floor.mpr
    simpa only [Int.cast_neg, Int.cast_natCast] using hlo
  have hfloorHi : ⌊x * (2 : ℝ) ^ t⌋ ≤ (N : ℤ) := by
    have hlt : ⌊x * (2 : ℝ) ^ t⌋ < (N : ℤ) + 1 := by
      apply Int.floor_lt.mpr
      push_cast
      linarith only [hhi]
    omega
  let a : ℕ := (⌊x * (2 : ℝ) ^ t⌋ + (N : ℤ)).toNat
  have ha : (a : ℤ) = ⌊x * (2 : ℝ) ^ t⌋ + (N : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have habound : a ≤ 2 * B * 2 ^ t := by
    have hz : (a : ℤ) ≤ 2 * (N : ℤ) := by omega
    have hn : a ≤ 2 * N := by exact_mod_cast hz
    simpa only [N, Nat.mul_assoc] using hn
  have hrange : a < 2 * B * 2 ^ t + 1 := Nat.lt_succ_of_le habound
  refine List.mem_map.mpr ⟨a, List.mem_range.mpr hrange, ?_⟩
  have haQ : (a : ℚ) =
      (⌊x * (2 : ℝ) ^ t⌋ : ℚ) + (N : ℚ) := by
    exact_mod_cast ha
  rw [haQ]
  simp only [N, realDyadicFloor, halfPowQ, inv_pow,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [pow_ne_zero t (by norm_num : (2 : ℚ) ≠ 0)]; ring

def rationalCubeGrid : (n : ℕ) → ℕ → ℕ → List (Fin n → ℚ)
  | 0, _, _ => [fun _ => 0]
  | n + 1, B, t =>
      (rationalLineGrid B t).flatMap
        (fun a => (rationalCubeGrid n B t).map (Fin.cons a))

def cubeGridStep (n B : ℕ) (z : ℕ × ℚ) :
    List (Fin (n + 1) → ℚ) :=
  (rationalCubeGrid n B z.1).map (Fin.cons z.2)

theorem cubeGridStep_computable (n B : ℕ)
    (hgrid : Computable (rationalCubeGrid n B)) :
    Computable (cubeGridStep n B) := by
  have hparameter : Computable (fun z : ℕ × ℚ => z.1) :=
    Computable.fst
  have hlist := hgrid.comp hparameter
  have hcons := computable_rational_coordinates
    (fun z : (ℕ × ℚ) × (Fin n → ℚ) =>
      (Fin.cons z.1.2 z.2 : Fin (n + 1) → ℚ))
    (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h := Computable.snd.comp
          (Computable.fst (α := ℕ × ℚ) (β := Fin n → ℚ))
        exact h.of_eq fun _ => by simp only [Fin.cons_zero]
      · have h := Computable.fin_app.comp
          (Computable.snd (α := ℕ × ℚ) (β := Fin n → ℚ))
          (Computable.const j)
        exact h.of_eq fun _ => by simp only [Fin.cons_succ, id])
  have h := computable_finiteList_map
    (fun z : ℕ × ℚ => rationalCubeGrid n B z.1)
    hlist
    (fun z : (ℕ × ℚ) × (Fin n → ℚ) =>
      (Fin.cons z.1.2 z.2 : Fin (n + 1) → ℚ))
    hcons
  exact h.of_eq (fun z => by
    simp only [cubeGridStep])

theorem rationalCubeGrid_computable (n B : ℕ) :
    Computable (rationalCubeGrid n B) := by
  induction n with
  | zero =>
      exact (Computable.const [fun _ : Fin 0 => (0 : ℚ)]).of_eq
        (fun _ => rfl)
  | succ n ih =>
      have hidentity (t : ℕ) :
          rationalCubeGrid (n + 1) B t =
            ((rationalLineGrid B t).map
              (fun a : ℚ => cubeGridStep n B (t, a))).flatten := by
        calc
          rationalCubeGrid (n + 1) B t =
              (rationalLineGrid B t).flatMap
                (fun a : ℚ => cubeGridStep n B (t, a)) := by
                  simp only [rationalCubeGrid, cubeGridStep]
          _ = _ := by
            induction rationalLineGrid B t with
            | nil => rfl
            | cons a xs ih => simp [ih]
      have houter := computable_finiteList_map
        (fun t : ℕ => rationalLineGrid B t)
        (rationalLineGrid_computable B)
        (fun z : ℕ × ℚ => cubeGridStep n B z)
        (cubeGridStep_computable n B ih)
      have h := Primrec.list_flatten.to_comp.comp houter
      exact h.of_eq (fun t => (hidentity t).symm)

theorem rationalCubeGrid_mem_of_coordinates
    (n B t : ℕ) (q : Fin n → ℚ)
    (hq : ∀ i, q i ∈ rationalLineGrid B t) :
    q ∈ rationalCubeGrid n B t := by
  induction n with
  | zero =>
      apply List.mem_singleton.mpr
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      apply List.mem_flatMap.mpr
      refine ⟨q 0, hq 0, ?_⟩
      apply List.mem_map.mpr
      exact ⟨Fin.tail q, ih (Fin.tail q) (fun i => hq i.succ),
        Fin.cons_self_tail q⟩

def rationalCubeIndex (n : ℕ) (q : Fin n → ℚ) : ℕ :=
  @Encodable.encode (Fin n → ℚ) (@Primcodable.toEncodable _ _) q

theorem rationalCubeIndex_computable (n : ℕ) :
    Computable (rationalCubeIndex n) :=
  Computable.encode

theorem rationalCubeIndex_center (n : ℕ) (q : Fin n → ℚ) :
    (euclideanPresentation n).ι (rationalCubeIndex n q) =
      rationalEuclideanPoint q := by
  apply PiLp.ext
  intro i
  simp [rationalCubeIndex, euclideanPresentation, rationalEuclideanPoint]

def rationalCubeIndices (n B r : ℕ) : List ℕ :=
  (rationalCubeGrid n B ((r + 3) + dyadicGridShift n)).map
    (rationalCubeIndex n)

theorem rationalCubeIndices_computable (n B : ℕ) :
    Computable (rationalCubeIndices n B) := by
  have hprec := Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 3))
    (Primrec.const (dyadicGridShift n))
  have hlist := (rationalCubeGrid_computable n B).comp hprec.to_comp
  have hvalue := (rationalCubeIndex_computable n).comp
    (Computable.snd (α := ℕ) (β := Fin n → ℚ))
  have h := computable_finiteList_map
    (fun r => rationalCubeGrid n B ((r + 3) + dyadicGridShift n)) hlist
    (fun z : ℕ × (Fin n → ℚ) => rationalCubeIndex n z.2) hvalue
  exact h.of_eq fun _ => rfl

private def locatedFiniteIndices (n B : ℕ)
    (f : ℕ × ℕ → ℚ) (r : ℕ) : List ℕ :=
  (rationalCubeIndices n B r).filter
    (fun i => decide (f (i, r + 3) < 2 * halfPowQ (r + 3)))

private theorem locatedFiniteIndices_computable (n B : ℕ)
    (f : ℕ × ℕ → ℚ) (hf : Computable f) :
    Computable (locatedFiniteIndices n B f) := by
  have hprec : Primrec (fun z : ℕ × ℕ => z.1 + 3) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 3)
  have hi : Computable (fun z : ℕ × ℕ => z.2) := Computable.snd
  have hleft := hf.comp (hi.pair hprec.to_comp)
  have hpow := halfPowQ_computable.comp hprec.to_comp
  have hright := computable₂_ratMul.comp (Computable.const (2 : ℚ)) hpow
  have htest := ComputableReals.primrec_ratLt.decide.to_comp.comp hleft hright
  have h := computable_list_filter (rationalCubeIndices_computable n B) htest.to₂
  exact h.of_eq fun _ => rfl

private theorem locatedFiniteRadius (r : ℕ) :
    3 * dyadicRadius (r + 3) < dyadicRadius r := by
  have hshift : dyadicRadius (r + 3) = dyadicRadius r / 8 := by
    simp only [dyadicRadius, pow_add]
    norm_num; ring
  rw [hshift]
  linarith only [dyadicRadius_pos r]

/-- A nonempty set with computable distance and a natural cube bound has
computable two-sided finite approximations. The grid is constructed
from distance approximations. Lutz--Mayordomo, Theorem 6.1 and Corollary 6.2. -/
theorem exists_computable_finiteApproximations_of_infDist
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (hne : F.Nonempty)
    (hF : ComputableEuclideanFunction n (fun x => Metric.infDist x F))
    (B : ℕ) (hbox : ∀ x ∈ F, ∀ i : Fin n,
      x i ∈ Set.Icc (-(B : ℝ)) B) :
    ∃ Q : ℕ → List ℕ, Computable Q ∧
      (∀ r j, j ∈ Q r → ∃ y ∈ F,
        dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r) ∧
      (∀ r y, y ∈ F → ∃ j ∈ Q r,
        dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r) := by
  obtain ⟨f, hf, herr⟩ := hF
  have hcomp := computable_of_computableIn_empty hf
  refine ⟨locatedFiniteIndices n B f,
    locatedFiniteIndices_computable n B f hcomp, ?_, ?_⟩
  · intro r j hj
    have htest : f (j, r + 3) < 2 * halfPowQ (r + 3) :=
      of_decide_eq_true (List.mem_filter.mp hj).2
    have htestR : (f (j, r + 3) : ℝ) < 2 * dyadicRadius (r + 3) := by
      have h := (Rat.cast_lt (K := ℝ)).mpr htest
      simpa only [Rat.cast_mul, Rat.cast_ofNat, halfPowQ_cast] using h
    have he : |(f (j, r + 3) : ℝ) -
        Metric.infDist ((euclideanPresentation n).ι j) F| <
      dyadicRadius (r + 3) := herr j (r + 3)
    have hdist :
        Metric.infDist ((euclideanPresentation n).ι j) F < dyadicRadius r := by
      linarith only [htestR, (abs_lt.mp he).1, locatedFiniteRadius r]
    obtain ⟨y, hy, hjy⟩ := (Metric.infDist_lt_iff hne).mp hdist
    exact ⟨y, hy, hjy.le⟩
  · intro r y hy
    have hcoords : ∀ i : Fin n,
        realDyadicGrid y ((r + 3) + dyadicGridShift n) i ∈
          rationalLineGrid B ((r + 3) + dyadicGridShift n) := by
      intro i
      exact realDyadicFloor_mem_rationalLineGrid B
        ((r + 3) + dyadicGridShift n) (y i) (hbox y hy i)
    have hgrid := rationalCubeGrid_mem_of_coordinates n B
      ((r + 3) + dyadicGridShift n)
      (realDyadicGrid y ((r + 3) + dyadicGridShift n)) hcoords
    have hindices :
        rationalCubeIndex n (realDyadicGrid y ((r + 3) + dyadicGridShift n)) ∈
          rationalCubeIndices n B r :=
      List.mem_map.mpr ⟨_, hgrid, rfl⟩
    have hnear :
        dist ((euclideanPresentation n).ι
          (rationalCubeIndex n
            (realDyadicGrid y ((r + 3) + dyadicGridShift n)))) y <
          dyadicRadius (r + 3) := by
      rw [rationalCubeIndex_center]
      exact realDyadicGrid_mem_ball y (r + 3)
    have hsmall :
        Metric.infDist ((euclideanPresentation n).ι
          (rationalCubeIndex n
            (realDyadicGrid y ((r + 3) + dyadicGridShift n)))) F <
          dyadicRadius (r + 3) :=
      (Metric.infDist_le_dist_of_mem hy).trans_lt hnear
    have he :
        |(f (rationalCubeIndex n
          (realDyadicGrid y ((r + 3) + dyadicGridShift n)), r + 3) : ℝ) -
          Metric.infDist ((euclideanPresentation n).ι
            (rationalCubeIndex n
              (realDyadicGrid y ((r + 3) + dyadicGridShift n)))) F| <
          dyadicRadius (r + 3) :=
      herr (rationalCubeIndex n
        (realDyadicGrid y ((r + 3) + dyadicGridShift n))) (r + 3)
    have htestR :
        (f (rationalCubeIndex n
          (realDyadicGrid y ((r + 3) + dyadicGridShift n)), r + 3) : ℝ) <
          2 * dyadicRadius (r + 3) := by
      linarith only [hsmall, (abs_lt.mp he).2]
    have htest :
        f (rationalCubeIndex n
          (realDyadicGrid y ((r + 3) + dyadicGridShift n)), r + 3) <
          2 * halfPowQ (r + 3) := by
      apply (Rat.cast_lt (K := ℝ)).mp
      simpa only [Rat.cast_mul, Rat.cast_ofNat, halfPowQ_cast] using htestR
    refine ⟨_, List.mem_filter.mpr ⟨hindices, decide_eq_true htest⟩, ?_⟩
    exact hnear.le.trans (dyadicRadius_antitone (by omega : r ≤ r + 3))

private theorem rationalBall_cube_bound {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (c : Fin n → ℚ) (R : ℚ)
    (hball : F ⊆ Metric.closedBall (rationalEuclideanPoint c) (R : ℝ)) :
    ∃ B : ℕ, ∀ x ∈ F, ∀ i : Fin n,
      x i ∈ Set.Icc (-(B : ℝ)) B := by
  obtain ⟨B, hB⟩ := exists_nat_gt
    ((R : ℝ) + dist (rationalEuclideanPoint c)
      (0 : EuclideanSpace ℝ (Fin n)))
  refine ⟨B, ?_⟩
  intro x hx i
  have hxc := Metric.mem_closedBall.mp (hball hx)
  have ht := dist_triangle x (rationalEuclideanPoint c)
    (0 : EuclideanSpace ℝ (Fin n))
  have hnorm : dist x (0 : EuclideanSpace ℝ (Fin n)) < (B : ℝ) := by
    linarith only [hxc, ht, hB]
  have hcoord : |x i| ≤ dist x (0 : EuclideanSpace ℝ (Fin n)) := by
    simpa [Real.dist_eq] using euclidean_coordinate_dist_le
      x (0 : EuclideanSpace ℝ (Fin n)) i
  exact abs_le.mp (hcoord.trans hnorm.le)

/-- A compact set with computable distance and a containing rational
ball admits effective finite-cover search in the native cover-code
vocabulary. Lutz--Mayordomo, Theorem 6.1 and Corollary 6.2. -/
theorem exists_computableCompactCoverData_of_computableDistance
    {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hcompact : IsCompact F)
    (hF : ComputableEuclideanFunction n (fun x => Metric.infDist x F))
    (c : Fin n → ℚ) (R : ℚ)
    (hball : F ⊆ Metric.closedBall (rationalEuclideanPoint c) (R : ℝ)) :
    Nonempty (ComputableCompactCoverData n F) := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨B, hB⟩ := rationalBall_cube_bound c R hball
    obtain ⟨Q, hQ, hnear, hdense⟩ :=
      exists_computable_finiteApproximations_of_infDist n F hne hF B hB
    exact ⟨computableCompactCoverData_of_finiteNets hcompact Q hQ hnear hdense⟩
  · refine ⟨computableCompactCoverData_of_finiteNets hcompact
      (fun _ : ℕ => ([] : List ℕ)) (Computable.const []) ?_ ?_⟩
    · intro r j hj
      simp at hj
    · intro r y hy
      exact False.elim (hne ⟨y, hy⟩)

/-- Computable distance, compactness and a rational containing ball
imply effective compactness at the empty oracle.
Lutz--Mayordomo, Corollary 6.2. -/
theorem effectivelyCompactIn_of_computableDistance
    {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hcompact : IsCompact F)
    (hF : ComputableEuclideanFunction n (fun x => Metric.infDist x F))
    (c : Fin n → ℚ) (R : ℚ)
    (hball : F ⊆ Metric.closedBall (rationalEuclideanPoint c) (R : ℝ)) :
    EffectivelyCompactIn n (∅ : Set ℕ) F := by
  obtain ⟨D⟩ := exists_computableCompactCoverData_of_computableDistance
    hcompact hF c R hball
  exact effectivelyCompactIn_of_coverData hcompact D

end

end Kolmogorov.PointToSet
