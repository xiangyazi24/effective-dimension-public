/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDefinitions
import EffectiveDimension.Distance.CholakNominationCap
import EffectiveDimension.Distance.CholakTwoAnnulus
import EffectiveDimension.Line.PrecisionSymmetry
import EffectiveDimension.Euclidean.MutualDataProcessing
import EffectiveDimension.Projections.ProjectionScaleConsequences
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transversal strip geometry and bounded incidence fibres

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorems 3 and 4.
The determinant controls the diameter of an intersection of
two strips. Integer grid counting gives a finite rank budget.
Coarse-cell caps control close neighbours independently of
the order in which fine cells are enumerated.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov Filter
open scoped ENNReal BigOperators Computability Topology

noncomputable section

/-- The scalar product used in a planar strip. -/
def stripValue (u x : ℝ × ℝ) : ℝ := u.1 * x.1 + u.2 * x.2

/-- Determinant of two strip normals. -/
def stripDet (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Two nonparallel strips determine both coordinates up to an
error inversely proportional to the absolute determinant. -/
theorem twoStrip_inverse
    (u v x y : ℝ × ℝ) (τ E : ℝ)
    (hτ : 0 < τ) (hE : 0 ≤ E)
    (hu : |u.1| ≤ 1 ∧ |u.2| ≤ 1)
    (hv : |v.1| ≤ 1 ∧ |v.2| ≤ 1)
    (hdet : τ ≤ |stripDet u v|)
    (h₁ : |stripValue u x - stripValue u y| ≤ E)
    (h₂ : |stripValue v x - stripValue v y| ≤ E) :
    |x.1 - y.1| ≤ 2 * E / τ ∧
      |x.2 - y.2| ≤ 2 * E / τ := by
  have hprod (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ E) :
      |a * b| ≤ E := by
    rw [abs_mul]
    calc
      |a| * |b| ≤ |a| * E := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right ha hE
      _ = E := one_mul _
  have hx : stripDet u v * (x.1 - y.1) =
      v.2 * (stripValue u x - stripValue u y) -
        u.2 * (stripValue v x - stripValue v y) := by
    unfold stripDet stripValue
    ring
  have hy : stripDet u v * (x.2 - y.2) =
      u.1 * (stripValue v x - stripValue v y) -
        v.1 * (stripValue u x - stripValue u y) := by
    unfold stripDet stripValue
    ring
  have hbound₁ : |stripDet u v| * |x.1-y.1| ≤ 2*E := by
    rw [← abs_mul, hx]
    have hh := abs_sub_le
      (v.2 * (stripValue u x - stripValue u y)) 0
      (u.2 * (stripValue v x - stripValue v y))
    simp only [sub_zero,zero_sub,abs_neg] at hh
    exact hh.trans (by
      linarith only [hprod v.2 _ hv.2 h₁, hprod u.2 _ hu.2 h₂])
  have hbound₂ : |stripDet u v| * |x.2-y.2| ≤ 2*E := by
    rw [← abs_mul, hy]
    have hh := abs_sub_le
      (u.1 * (stripValue v x - stripValue v y)) 0
      (v.1 * (stripValue u x - stripValue u y))
    simp only [sub_zero,zero_sub,abs_neg] at hh
    exact hh.trans (by
      linarith only [hprod u.1 _ hu.1 h₂, hprod v.1 _ hv.1 h₁])
  constructor
  · apply (le_div_iff₀ hτ).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hdet (abs_nonneg _)).trans hbound₁
  · apply (le_div_iff₀ hτ).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hdet (abs_nonneg _)).trans hbound₂

/-- The determinant of two unit normals controls their separation
on a common semicircle, provided their scalar product is nonnegative.
This avoids the antipodal ambiguity. -/
theorem stripDet_sq_ge_half_separation_sq
    (u v : ℝ × ℝ)
    (hu : u.1^2 + u.2^2 = 1) (hv : v.1^2 + v.2^2 = 1)
    (hacute : 0 ≤ stripValue u v) :
    (u.1-v.1)^2 + (u.2-v.2)^2 ≤ 2 * (stripDet u v)^2 := by
  have hidentity : (stripValue u v)^2 + (stripDet u v)^2 = 1 := by
    calc
      _ = (u.1^2+u.2^2) * (v.1^2+v.2^2) := by
        unfold stripValue stripDet
        ring
      _ = 1 := by rw [hu,hv,one_mul]
  have hdot : stripValue u v ≤ 1 := by
    nlinarith only [hidentity, sq_nonneg (stripDet u v),
      sq_nonneg (stripValue u v - 1)]
  have hsep : (u.1-v.1)^2+(u.2-v.2)^2 = 2-2*stripValue u v := by
    unfold stripValue
    nlinarith only [hu,hv]
  have hp := mul_nonneg hacute (sub_nonneg.mpr hdot)
  rw [hsep]
  nlinarith only [hp,hidentity]

/-- A separated pair of unit normals in an acute sector gives a
determinant lower bound at half their Euclidean separation. -/
theorem stripDet_ge_of_separated
    (u v : ℝ × ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hu : u.1^2 + u.2^2 = 1) (hv : v.1^2 + v.2^2 = 1)
    (hacute : 0 ≤ stripValue u v)
    (hsep : ρ^2 ≤ (u.1-v.1)^2+(u.2-v.2)^2) :
    ρ / 2 ≤ |stripDet u v| := by
  have h := hsep.trans (stripDet_sq_ge_half_separation_sq u v hu hv hacute)
  have hs : (ρ / 2)^2 ≤ |stripDet u v|^2 := by
    rw [sq_abs]
    nlinarith only [h, sq_nonneg (stripDet u v)]
  exact (sq_le_sq₀ (by linarith) (abs_nonneg _)).mp hs

/-- A finite family of fine integer addresses within an integer
box of radius M has at most (2M+1)^2 members. -/
theorem integer_square_card_le
    (F : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (M : ℕ)
    (hF : ∀ q ∈ F, |q.1-p.1| ≤ (M : ℤ) ∧ |q.2-p.2| ≤ (M : ℤ)) :
    F.card ≤ (2*M+1)^2 := by
  classical
  let X := Finset.Icc (p.1-(M:ℤ)) (p.1+(M:ℤ))
  let Y := Finset.Icc (p.2-(M:ℤ)) (p.2+(M:ℤ))
  have hx : X.card = 2*M+1 := by
    dsimp only [X]
    rw [Int.card_Icc]
    omega
  have hy : Y.card = 2*M+1 := by
    dsimp only [Y]
    rw [Int.card_Icc]
    omega
  have hsub : F ⊆ X ×ˢ Y := by
    intro q hq
    obtain ⟨ha,hb⟩ := hF q hq
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  calc
    F.card ≤ (X ×ˢ Y).card := Finset.card_le_card hsub
    _ = (2*M+1)^2 := by rw [Finset.card_product,hx,hy,pow_two]

/-- Integer grid points passing two approximate strip tests have
a bounded finite rank range. The common centre is itself a grid
address passing the same tests. -/
theorem twoStrip_grid_card_le
    (F : Finset (ℤ × ℤ)) (p : ℤ × ℤ)
    (u v : ℝ × ℝ) (τ E : ℝ) (M : ℕ)
    (hτ : 0 < τ) (hE : 0 ≤ E)
    (hu : |u.1| ≤ 1 ∧ |u.2| ≤ 1)
    (hv : |v.1| ≤ 1 ∧ |v.2| ≤ 1)
    (hdet : τ ≤ |stripDet u v|)
    (hM : 2 * E / τ ≤ (M : ℝ))
    (hF : ∀ q ∈ F,
      |stripValue u ((q.1:ℝ), (q.2:ℝ)) -
        stripValue u ((p.1:ℝ),(p.2:ℝ))| ≤ E ∧
      |stripValue v ((q.1:ℝ), (q.2:ℝ)) -
        stripValue v ((p.1:ℝ),(p.2:ℝ))| ≤ E) :
    F.card ≤ (2*M+1)^2 := by
  apply integer_square_card_le F p M
  intro q hq
  obtain ⟨hx,hy⟩ := twoStrip_inverse u v
    ((q.1:ℝ),(q.2:ℝ)) ((p.1:ℝ),(p.2:ℝ)) τ E hτ hE hu hv hdet
    (hF q hq).1 (hF q hq).2
  have hx' : |(q.1:ℝ) - (p.1:ℝ)| ≤ 2 * E / τ := hx
  have hy' : |(q.2:ℝ) - (p.2:ℝ)| ≤ 2 * E / τ := hy
  constructor
  · exact_mod_cast hx'.trans hM
  · exact_mod_cast hy'.trans hM

/-- A one-dimensional slice of an annulus has linear inverse
stability away from the turning point. The factor is independent
of the ordinate, so a row of lattice addresses has bounded width. -/
theorem annulus_slice_inverse
    (a b t x y E c : ℝ) (hc : 0 < c)
    (hx : c ≤ x-a) (hy : c ≤ y-a)
    (hband : |((x-a)^2+(t-b)^2)-((y-a)^2+(t-b)^2)| ≤ E) :
    |x-y| ≤ E/(2*c) := by
  have hid : ((x-a)^2+(t-b)^2)-((y-a)^2+(t-b)^2) =
      (x-y)*((x-a)+(y-a)) := by ring
  rw [hid,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (x-a)+(y-a))] at hband
  apply (le_div_iff₀ (by positivity : 0 < 2*c)).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith : 2*c ≤ (x-a)+(y-a))
    (abs_nonneg _)).trans hband

/-- The row-count form of the annulus rank budget. A vertical
range of radius N and the horizontal inverse bound of radius M
give a linear, rather than quadratic, dependence on N.
The squared-distance tests on each row can come from the
same first annulus of a transversal two-annulus intersection. -/
theorem annulus_grid_rows_card_le
    (F : Finset (ℤ × ℤ)) (a c E : ℝ) (y₀ : ℤ) (M N : ℕ)
    (hc : 0 < c) (hM : E/(2*c) ≤ (M:ℝ))
    (hvert : ∀ q ∈ F, |q.2-y₀| ≤ (N:ℤ))
    (hside : ∀ q ∈ F, c ≤ (q.1:ℝ)-a)
    (hband : ∀ q ∈ F, ∀ p ∈ F, q.2 = p.2 →
      |((q.1:ℝ)-a)^2-((p.1:ℝ)-a)^2| ≤ E) :
    F.card ≤ (2*M+1)*(2*N+1) := by
  classical
  let Y := F.image Prod.snd
  let I := Finset.Icc (y₀-(N:ℤ)) (y₀+(N:ℤ))
  have hI : I.card = 2*N+1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  have hY : Y.card ≤ 2*N+1 := by
    rw [← hI]
    apply Finset.card_le_card
    intro t ht
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hl,hu⟩ := abs_le.mp (hvert q hq)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hrow : ∀ t ∈ Y, (F.filter (fun q => q.2=t)).card ≤ 2*M+1 := by
    intro t ht
    obtain ⟨p,hp,hpt⟩ := Finset.mem_image.mp ht
    let J := Finset.Icc (p.1-(M:ℤ)) (p.1+(M:ℤ))
    have hJ : J.card = 2*M+1 := by
      dsimp only [J]
      rw [Int.card_Icc]
      omega
    rw [← hJ]
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro q hq
      have hq' : q ∈ F.filter (fun q => q.2=t) := hq
      obtain ⟨hqF,hqt⟩ := Finset.mem_filter.mp hq'
      have hqp : q.2=p.2 := hqt.trans hpt.symm
      have hh := annulus_slice_inverse a 0 0 (q.1:ℝ) (p.1:ℝ) E c hc
        (hside q hqF) (hside p hp) (by simpa using hband q hqF p hp hqp)
      have hm : |q.1-p.1| ≤ (M:ℤ) := by exact_mod_cast hh.trans hM
      obtain ⟨hl,hu⟩ := abs_le.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro q hq p' hp' h
      have hq' : q ∈ F.filter (fun q => q.2=t) := hq
      have hp'' : p' ∈ F.filter (fun q => q.2=t) := hp'
      exact Prod.ext h ((Finset.mem_filter.mp hq').2.trans
        (Finset.mem_filter.mp hp'').2.symm)
  have hf : F.filter (fun q => q.2 ∈ Y) = F := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  calc
    F.card = ∑ t ∈ Y, (F.filter (fun q => q.2=t)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter,hf]
    _ ≤ ∑ _t ∈ Y, (2*M+1) := Finset.sum_le_sum hrow
    _ = (2*M+1)*Y.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ (2*M+1)*(2*N+1) := Nat.mul_le_mul_left _ hY

section Caps
variable {V C : Type*} [DecidableEq C]

/-- If all coarse fibres have size at most B, a neighbourhood
meeting at most the listed coarse cells has cardinality at
most B times their number. -/
theorem capped_neighbour_card_le
    (vertices : Finset V) (parent : V → C) (cells : Finset C)
    (near : V → Prop) [DecidablePred near] (B : ℕ)
    (hcap : ∀ c ∈ cells, (vertices.filter (fun x => parent x = c)).card ≤ B)
    (hnear : ∀ v ∈ vertices, near v → parent v ∈ cells) :
    (vertices.filter near).card ≤ B * cells.card := by
  classical
  have hsub : vertices.filter near ⊆ vertices.filter (fun x => parent x ∈ cells) := by
    intro x hx
    obtain ⟨hmem,hn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hmem,hnear x hmem hn⟩
  calc
    _ ≤ (vertices.filter (fun x => parent x ∈ cells)).card := Finset.card_le_card hsub
    _ = ∑ c ∈ cells, (vertices.filter (fun x => parent x = c)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter _ _ _).symm
    _ ≤ ∑ _c ∈ cells, B := Finset.sum_le_sum hcap
    _ = B*cells.card := by simp [Nat.mul_comm]

end Caps

/-- The self-conditional mixed inequality holds whenever the
condition precision is at least the output precision. This
part of Theorems 3 and 4 needs no directional hypothesis. -/
theorem mixedHalf_eventually_of_fine_condition
    (A : Set ℕ) (z x : PlanePoint) (u : ℝ) (ε : ℚ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r s : ℕ, R ≤ r → r ≤ s → MixedHalfAt A z x u ε r s := by
  obtain ⟨c,hc⟩ := conditionalPrecisionComplexityNat_le_gridCode_twoScales
    2 (by decide) A
  obtain ⟨d,hd⟩ := oracle_copyCondition_le A
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (projectionScale_log_error_eventually 8 (c+(d:ℝ)) (show 0 < 2*(ε:ℝ) by positivity))
  refine ⟨R,?_⟩
  intro r s hr hs
  have hmono := conditionalPrecisionComplexityNat_condition_antitone
    2 (by decide) A x r r s hs
  have hm : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A x x r s : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x x r r : ℝ) := by
    exact_mod_cast hmono
  have hgrid := hc x r r le_rfl
  have hcopy : (oraclePrefixComplexityNat A
      (rationalEuclideanVectorCode 2 (realDyadicGrid x r))
      (rationalEuclideanVectorCode 2 (realDyadicGrid x r)) : ℝ) ≤ (d:ℝ) := by
    exact_mod_cast hd (rationalEuclideanVectorCode 2 (realDyadicGrid x r))
  unfold MixedHalfAt
  have hnonneg : 0 ≤ (conditionalPrecisionComplexityNat 1 1
      (by decide) (by decide) (oracleJoin A (pointOracle z))
        (euclideanOne u) (euclideanOne u) r s : ℝ) := by positivity
  linarith only [hm,hgrid,hcopy,hR r hr,hnonneg]

end

end Kolmogorov.PointToSet.Cholak
