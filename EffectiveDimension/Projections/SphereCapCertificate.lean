/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereCapPolynomial
import EffectiveDimension.Projections.SphereFairSampler
import EffectiveDimension.Projections.DirectionOracleCells
import EffectiveDimension.Euclidean.PointChainComparison
import KolmogorovMathlib.MonotoneComplexity.Omega.NullRealCantor

/-! # Certified rational cap comparisons

The width of each binary cylinder gives a rational error bound on a
quadratic evaluated at the lower corner of its parameter box.
Lutz--Stull, Projection Theorems Using Effective Dimension,
Theorem 4.4. -/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Set MeasureTheory Metric
open scoped ENNReal Topology Computability BigOperators

/-- A coefficient bound for the variation of a translated quadratic
over a unit cube. It uses only additions and multiplications. -/
def sphereQuadraticSlope {R : Type*} [CommRing R] {d : ℕ}
    (A : R) (B a : Fin d → R) : R :=
  ∑ i, (2*(A^2+1)*(a i^2+2)+(B i^2+1))

private theorem abs_le_sq_add_one (x : ℝ) : |x| ≤ x^2+1 := by
  nlinarith [sq_abs x, sq_nonneg (|x|-1/2)]

/-- The variation between two points in a translated unit cube is
at most the coefficient bound times their coordinatewise distance. -/
theorem sphereQuadratic_variation {d : ℕ} (A C : ℝ)
    (B a x y : Fin d → ℝ) (ε : ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1)
    (hxy : ∀ i, |x i-y i| ≤ ε) :
    |sphereChartQuadratic A B C (fun i => x i+a i) -
      sphereChartQuadratic A B C (fun i => y i+a i)| ≤
        sphereQuadraticSlope A B a * ε := by
  let f (i : Fin d) (t : ℝ) := A*(t+a i)^2+B i*(t+a i)
  have hdiff : sphereChartQuadratic A B C (fun i => x i+a i) -
      sphereChartQuadratic A B C (fun i => y i+a i) =
      ∑ i, (f i (x i)-f i (y i)) := by
    simp only [sphereChartQuadratic, add_sub_add_right_eq_sub, Finset.sum_sub_distrib, f]
  rw [hdiff, sphereQuadraticSlope, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hsum : |x i+a i+(y i+a i)| ≤ 2*(a i^2+2) := by
    have hax := abs_le_sq_add_one (a i)
    have hl := (abs_le.mp hax).1
    have hu := (abs_le.mp hax).2
    exact abs_le.mpr ⟨by linarith [(hx i).1, (hy i).1],
      by linarith [(hx i).2, (hy i).2]⟩
  have hc : |A*(x i+a i+(y i+a i))+B i| ≤
      2*(A^2+1)*(a i^2+2)+(B i^2+1) := by
    calc
      _ ≤ |A| * |x i+a i+(y i+a i)| + |B i| := by
        simpa only [abs_mul] using abs_add_le (A*(x i+a i+(y i+a i))) (B i)
      _ ≤ (A^2+1)*(2*(a i^2+2))+(B i^2+1) := by
        exact add_le_add
          (mul_le_mul (abs_le_sq_add_one A) hsum (abs_nonneg _) (by positivity))
          (abs_le_sq_add_one (B i))
      _ = _ := by ring
  have he : f i (x i)-f i (y i) =
      (A*(x i+a i+(y i+a i))+B i)*(x i-y i) := by
    dsimp [f]
    ring
  rw [he, abs_mul]
  exact mul_le_mul hc (hxy i) (abs_nonneg _) (by positivity)

/-- The output true certifies a strict negative value; false
certifies a nonnegative value. An identically zero polynomial
is resolved without requesting more bits. -/
def sphereQuadraticSign {d : ℕ}
    (A : ℚ) (B : Fin d → ℚ) (C : ℚ) (a y : Fin d → ℚ) (ε : ℚ) :
    Option Bool :=
  if (A,B,C) = (0,0,0) then some false
  else if sphereChartQuadratic A B C (fun i => y i+a i) +
      sphereQuadraticSlope A B a * ε < 0 then some true
  else if 0 < sphereChartQuadratic A B C (fun i => y i+a i) -
      sphereQuadraticSlope A B a * ε then some false
  else none

/-- The rational test is sound on the entire closed box, including
points on its faces. -/
theorem sphereQuadraticSign_sound {d : ℕ}
    (A : ℚ) (B : Fin d → ℚ) (C : ℚ) (a y : Fin d → ℚ)
    (ε : ℚ) (x : Fin d → ℝ) (v : Bool)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i, (y i : ℝ) ∈ Icc (0 : ℝ) 1)
    (hxy : ∀ i, |x i-(y i : ℝ)| ≤ (ε : ℝ))
    (h : sphereQuadraticSign A B C a y ε = some v) :
    v = true ↔ sphereChartQuadratic (A : ℝ) (fun i => (B i : ℝ))
      (C : ℝ) (fun i => x i+(a i : ℝ)) < 0 := by
  have herr := sphereQuadratic_variation (A : ℝ) (C : ℝ)
    (fun i => (B i : ℝ)) (fun i => (a i : ℝ)) x
    (fun i => (y i : ℝ)) (ε : ℝ) hx hy hxy
  have hp : ((sphereChartQuadratic A B C (fun i => y i+a i) : ℚ) : ℝ) =
      sphereChartQuadratic (A : ℝ) (fun i => (B i : ℝ))
        (C : ℝ) (fun i => (y i : ℝ)+(a i : ℝ)) := by
    simp [sphereChartQuadratic]
  have hs : ((sphereQuadraticSlope A B a : ℚ) : ℝ) =
      sphereQuadraticSlope (A : ℝ) (fun i => (B i : ℝ))
        (fun i => (a i : ℝ)) := by
    simp [sphereQuadraticSlope]
  rw [← hp, ← hs] at herr
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  unfold sphereQuadraticSign at h
  split_ifs at h with hz hn hp'
  · have hA : A = 0 := congrArg Prod.fst hz
    have hB : B = 0 := congrArg (fun t : ℚ × (Fin d → ℚ) × ℚ => t.2.1) hz
    have hC : C = 0 := congrArg (fun t : ℚ × (Fin d → ℚ) × ℚ => t.2.2) hz
    have hv : v = false := (Option.some.inj h).symm
    simp [hv, hA, hB, hC, sphereChartQuadratic]
  · have hv : v = true := (Option.some.inj h).symm
    have hnr : ((sphereChartQuadratic A B C (fun i => y i+a i) : ℚ) : ℝ) +
        ((sphereQuadraticSlope A B a : ℚ) : ℝ)*(ε : ℝ) < 0 := by exact_mod_cast hn
    rw [hv]
    exact ⟨fun _ => by linarith only [hu, hnr], fun _ => rfl⟩
  · have hv : v = false := (Option.some.inj h).symm
    have hpr : 0 < ((sphereChartQuadratic A B C (fun i => y i+a i) : ℚ) : ℝ) -
        ((sphereQuadraticSlope A B a : ℚ) : ℝ)*(ε : ℝ) := by exact_mod_cast hp'
    rw [hv]
    exact ⟨fun hbad => (by cases hbad), fun hbad => by linarith only [hl, hpr, hbad]⟩

/-- A nonzero value with a sufficiently small certified error is
resolved by the rational sign test. The zero-polynomial case
is resolved at every precision. -/
theorem sphereQuadraticSign_resolved {d : ℕ}
    (A : ℚ) (B : Fin d → ℚ) (C : ℚ) (a y : Fin d → ℚ)
    (ε : ℚ) (x : Fin d → ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (hy : ∀ i, (y i : ℝ) ∈ Icc (0 : ℝ) 1)
    (hxy : ∀ i, |x i-(y i : ℝ)| ≤ (ε : ℝ))
    (hsep : (A,B,C) = (0,0,0) ∨
      2*((sphereQuadraticSlope A B a : ℚ) : ℝ)*(ε : ℝ) <
        |sphereChartQuadratic (A : ℝ) (fun i => (B i : ℝ))
          (C : ℝ) (fun i => x i+(a i : ℝ))|) :
    (sphereQuadraticSign A B C a y ε).isSome = true := by
  rcases hsep with hz | hsep
  · simp [sphereQuadraticSign, hz]
  have herr := sphereQuadratic_variation (A : ℝ) (C : ℝ)
    (fun i => (B i : ℝ)) (fun i => (a i : ℝ)) x
    (fun i => (y i : ℝ)) (ε : ℝ) hx hy hxy
  have hp : ((sphereChartQuadratic A B C (fun i => y i+a i) : ℚ) : ℝ) =
      sphereChartQuadratic (A : ℝ) (fun i => (B i : ℝ))
        (C : ℝ) (fun i => (y i : ℝ)+(a i : ℝ)) := by
    simp [sphereChartQuadratic]
  have hs : ((sphereQuadraticSlope A B a : ℚ) : ℝ) =
      sphereQuadraticSlope (A : ℝ) (fun i => (B i : ℝ))
        (fun i => (a i : ℝ)) := by
    simp [sphereQuadraticSlope]
  rw [← hp, ← hs] at herr
  obtain ⟨hl,hu⟩ := abs_le.mp herr
  unfold sphereQuadraticSign
  split_ifs with hz hn hpos
  · rfl
  · rfl
  · rfl
  · have hnr : 0 ≤ ((sphereChartQuadratic A B C (fun i => y i+a i) : ℚ) : ℝ) +
        ((sphereQuadraticSlope A B a : ℚ) : ℝ)*(ε : ℝ) := by
      exact_mod_cast le_of_not_gt hn
    have hpr : ((sphereChartQuadratic A B C (fun i => y i+a i) : ℚ) : ℝ) -
        ((sphereQuadraticSlope A B a : ℚ) : ℝ)*(ε : ℝ) ≤ 0 := by
      exact_mod_cast le_of_not_gt hpos
    exfalso
    have hb : |sphereChartQuadratic (A : ℝ) (fun i => (B i : ℝ))
          (C : ℝ) (fun i => x i+(a i : ℝ))| ≤
          2*((sphereQuadraticSlope A B a : ℚ) : ℝ)*(ε : ℝ) :=
      abs_le.mpr ⟨by linarith only [hl, hnr], by linarith only [hu, hpr]⟩
    exact (not_lt_of_ge hb) hsep

private theorem computable_rat_sum {α ι : Type*} [Primcodable α]
    [Fintype ι] (f : α → ι → ℚ) (hf : ∀ i, Computable (fun z => f z i)) :
    Computable (fun z => ∑ i, f z i) := by
  classical
  have h (s : Finset ι) : Computable (fun z => ∑ i ∈ s, f z i) := by
    induction s using Finset.induction_on with
    | empty => exact (Computable.const (0 : ℚ)).of_eq (fun _ => by simp)
    | @insert i s hi ih =>
      exact (computable₂_ratAdd.comp (hf i) ih).of_eq (fun _ => by
        rw [Finset.sum_insert hi])
  exact h Finset.univ

private theorem computable_rat_square {α : Type*} [Primcodable α]
    (f : α → ℚ) (hf : Computable f) :
    Computable (fun z => (f z)^2) :=
  (computable₂_ratMul.comp hf hf).of_eq (fun _ => by rw [pow_two])

/-- The rational quadratic value is computable, uniformly in all
coefficients supplied by computable parameter functions. -/
theorem sphereQuadratic_computable {α : Type*} [Primcodable α] {d : ℕ}
    (A C : α → ℚ) (B u : α → Fin d → ℚ)
    (hA : Computable A) (hC : Computable C)
    (hB : ∀ i, Computable (fun z => B z i))
    (hu : ∀ i, Computable (fun z => u z i)) :
    Computable (fun z => sphereChartQuadratic (A z) (B z) (C z) (u z)) := by
  have hsum := computable_rat_sum
    (fun z i => A z*(u z i)^2+B z i*u z i)
    (fun i => computable₂_ratAdd.comp
      (computable₂_ratMul.comp hA (computable_rat_square _ (hu i)))
      (computable₂_ratMul.comp (hB i) (hu i)))
  exact computable₂_ratAdd.comp hsum hC

/-- The coefficient bound is rational-computable. -/
theorem sphereQuadraticSlope_computable {α : Type*} [Primcodable α] {d : ℕ}
    (A : α → ℚ) (B a : α → Fin d → ℚ)
    (hA : Computable A) (hB : ∀ i, Computable (fun z => B z i))
    (ha : ∀ i, Computable (fun z => a z i)) :
    Computable (fun z => sphereQuadraticSlope (A z) (B z) (a z)) := by
  apply computable_rat_sum
  intro i
  have h₁ := computable₂_ratAdd.comp (computable_rat_square _ hA) (Computable.const 1)
  have h₂ := computable₂_ratAdd.comp (computable_rat_square _ (ha i)) (Computable.const 2)
  have h₃ := computable₂_ratAdd.comp (computable_rat_square _ (hB i)) (Computable.const 1)
  exact computable₂_ratAdd.comp
    (computable₂_ratMul.comp (computable₂_ratMul.comp (Computable.const 2) h₁) h₂) h₃

/-- Uniform computability of the rational sign certificate. -/
theorem sphereQuadraticSign_computable {α : Type*} [Primcodable α] {d : ℕ}
    (A C ε : α → ℚ) (B a y : α → Fin d → ℚ)
    (hA : Computable A) (hC : Computable C) (hε : Computable ε)
    (hB : ∀ i, Computable (fun z => B z i))
    (ha : ∀ i, Computable (fun z => a z i))
    (hy : ∀ i, Computable (fun z => y z i)) :
    Computable (fun z => sphereQuadraticSign (A z) (B z) (C z) (a z) (y z) (ε z)) := by
  have hval := sphereQuadratic_computable A C B
    (fun z i => y z i+a z i) hA hC hB
    (fun i => computable₂_ratAdd.comp (hy i) (ha i))
  have herr := computable₂_ratMul.comp
    (sphereQuadraticSlope_computable A B a hA hB ha) hε
  have hlow := computable₂_ratSub.comp hval herr
  have hhigh := computable₂_ratAdd.comp hval herr
  have hv := hA.pair ((computable_rational_coordinates B hB).pair hC)
  have heq : Computable (fun p : (ℚ × (Fin d → ℚ) × ℚ) ×
      (ℚ × (Fin d → ℚ) × ℚ) => decide (p.1 = p.2)) :=
    Primrec.eq.decide.to_comp
  have hz := heq.comp (hv.pair (Computable.const (0,0,0)))
  have hneg := computable₂_ratLt.comp hhigh (Computable.const 0)
  have hpos := computable₂_ratLt.comp (Computable.const 0) hlow
  have hc := Computable.cond hpos
    (Computable.const (some false : Option Bool)) (Computable.const none)
  have hb := Computable.cond hneg (Computable.const (some true : Option Bool)) hc
  have h := Computable.cond hz (Computable.const (some false : Option Bool)) hb
  exact h.of_eq (fun z => by simp [sphereQuadraticSign])

/-- Number of entire coordinate/program columns in a finite word. -/
def sphereSamplerPrecision (d : ℕ) (p : BitString) : ℕ :=
  p.length/(d+1)

/-- Precision is computable from the finite word. -/
theorem sphereSamplerPrecision_computable (d : ℕ) :
    Computable (sphereSamplerPrecision d) :=
  (Primrec.nat_div.comp Primrec.list_length (Primrec.const (d+1))).to_comp

/-- A finite slice of one of the binary streams in the sampler. -/
def sphereSamplerWord (d : ℕ) (i : Fin (d+1)) (p : BitString) : BitString :=
  deinterleaveCoordinate (d+1) (sphereSamplerPrecision d p) p i

/-- Each finite coordinate/program slice is computable. -/
theorem sphereSamplerWord_computable (d : ℕ) (i : Fin (d+1)) :
    Computable (sphereSamplerWord d i) :=
  (deinterleaveCoordinate_computable (d+1) i).comp
    (Computable.id.pair (sphereSamplerPrecision_computable d))

/-- On every extension of the word, extraction gives the genuine
prefix of the indicated stream. -/
theorem sphereSamplerWord_eq_prefix (d : ℕ) (i : Fin (d+1))
    (p : BitString) (b : CantorSeq) (hp : b ∈ cantorCylinder p) :
    sphereSamplerWord d i p =
      cantorPrefix (sphereStreamSplit d b i) (sphereSamplerPrecision d p) := by
  let s := sphereSamplerPrecision d p
  have hlen : (d+1)*s ≤ p.length := by
    dsimp [s, sphereSamplerPrecision]
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self p.length (d+1)
  apply List.ext_getElem
  · simp [sphereSamplerWord]
  · intro j hj₁ hj₂
    have hj : j < s := by simpa [s] using hj₂
    have hpos : (d+1)*j+i.val < p.length := by
      have hn := Nat.mul_le_mul_left (d+1) (show j+1 ≤ s by omega)
      rw [Nat.mul_add, Nat.mul_one] at hn
      omega
    simp only [sphereSamplerWord, deinterleaveCoordinate, List.getElem_map,
      List.getElem_range]
    rw [List.getD_eq_getElem _ _ hpos]
    have he : p[(d+1)*j+i.val] = b ((d+1)*j+i.val) := by
      change IsCantorPrefix p b at hp
      exact (hp _ hpos).symm
    rw [he, cantorPrefix_getElem]
    rfl

/-- Lower corner of the parameter cube determined by a finite word. -/
def sphereSamplerCorner (d : ℕ) (p : BitString) : Fin d → ℚ :=
  fun i => dyLeft (sphereSamplerWord d i.succ p)

/-- The lower corner is a computable rational vector. -/
theorem sphereSamplerCorner_computable (d : ℕ) :
    Computable (sphereSamplerCorner d) := by
  apply computable_rational_coordinates
  intro i
  exact computable_dyLeft.comp (sphereSamplerWord_computable d i.succ)

/-- The true coordinate is in the closed dyadic cell and its
distance from the lower corner is bounded by the cell width. -/
theorem sphereSamplerCorner_spec (d : ℕ) (p : BitString) (b : CantorSeq)
    (hp : b ∈ cantorCylinder p) (i : Fin d) :
    let x := Kolmogorov.cantorReal (sphereStreamSplit d b i.succ)
    let y : ℝ := sphereSamplerCorner d p i
    x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧
      |x-y| ≤ ((2 : ℝ)⁻¹)^(sphereSamplerPrecision d p) := by
  let w := sphereSamplerWord d i.succ p
  have hw : sphereStreamSplit d b i.succ ∈ cantorCylinder w := by
    apply (isCantorPrefix_iff_cantorPrefix_eq _ _).mpr
    rw [show w.length = sphereSamplerPrecision d p by simp [w, sphereSamplerWord]]
    exact (sphereSamplerWord_eq_prefix d i.succ p b hp).symm
  have hx := cantorReal_mem_binaryClosedInterval_of_mem_cylinder hw
  have hx' := binaryClosedInterval_subset_Icc_zero_one w hx
  rw [binaryClosedInterval_eq_Icc_dy] at hx
  have hy' : ((dyLeft w : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    apply binaryClosedInterval_subset_Icc_zero_one w
    rw [binaryClosedInterval_eq_Icc_dy]
    exact ⟨le_rfl, (dyLeft_lt_dyRight w).le⟩
  have hd := dyRight_sub_dyLeft w
  have hlen : w.length = sphereSamplerPrecision d p := by simp [w, sphereSamplerWord]
  rw [hlen] at hd
  change _ ∧ _ ∧ |Kolmogorov.cantorReal (sphereStreamSplit d b i.succ) -
    ((dyLeft w : ℚ) : ℝ)| ≤ _
  exact ⟨hx',hy', by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith only [hx.2,hd]⟩

end Kolmogorov.PointToSet
