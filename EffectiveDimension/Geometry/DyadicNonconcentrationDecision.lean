/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

/-- A finite family of cells at scale n, together with its ancestor maps.
The two ancestor laws encode identity at equal scales and composition across
nested scales. Csörnyei–Stull, Definition 3.1. -/
structure DyadicFamilyIndex (α : Type*) [DecidableEq α] (n : ℕ) where
  cells : Finset α
  ancestor : ℕ → ℕ → α → α
  ancestor_refl : ∀ m q, ancestor m m q = q
  ancestor_comp : ∀ {l m k}, l ≤ m → m ≤ k → ∀ q,
    ancestor l m (ancestor m k q) = ancestor l k q

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The abstract relation saying that a scale-k cell Q' lies inside the
scale-m cell Q, represented by its ancestor address.
Csörnyei–Stull, Definition 3.1. -/
def dyadicCellInside (F : DyadicFamilyIndex α n)
    (m k : ℕ) (Q' Q : α) : Prop :=
  F.ancestor m k Q' = Q

/-- The ancestor-address containment relation is decidable by equality.
Csörnyei–Stull, Remark 3.3. -/
instance instDecidableDyadicCellInside
    (F : DyadicFamilyIndex α n) (m k : ℕ) (Q' Q : α) :
    Decidable (dyadicCellInside F m k Q' Q) := by
  unfold dyadicCellInside
  infer_instance

/-- Equal-scale containment is equality of cell addresses.
Csörnyei–Stull, Definition 3.1. -/
theorem dyadicCellInside_refl
    (F : DyadicFamilyIndex α n) (m : ℕ) (Q : α) :
    dyadicCellInside F m m Q Q := by
  change F.ancestor m m Q = Q
  exact F.ancestor_refl m Q

/-- Containment of a cell in an intermediate cell and of that cell in a
coarser cell composes to containment in the coarser cell.
Csörnyei–Stull, Definition 3.1. -/
theorem dyadicCellInside_comp
    (F : DyadicFamilyIndex α n) {l m k : ℕ}
    (hlm : l ≤ m) (hmk : m ≤ k) {Q R S : α}
    (hQ : dyadicCellInside F m k Q R)
    (hR : dyadicCellInside F l m R S) :
    dyadicCellInside F l k Q S := by
  change F.ancestor m k Q = R at hQ
  change F.ancestor l m R = S at hR
  change F.ancestor l k Q = S
  calc
    F.ancestor l k Q =
        F.ancestor l m (F.ancestor m k Q) :=
      (F.ancestor_comp hlm hmk Q).symm
    _ = F.ancestor l m R := by rw [hQ]
    _ = S := hR

/-- The number of members of the scale-n family whose scale-m ancestor is Q.
This is the cardinality of a Finset.filter, as in Definition 3.1.
Csörnyei–Stull, Definition 3.1. -/
def dyadicDescendantCount (F : DyadicFamilyIndex α n)
    (m : ℕ) (Q : α) : ℕ :=
  (F.cells.filter (fun Q' => dyadicCellInside F m n Q' Q)).card

/-- The only scale-m cells that can have a nonzero descendant count are
the ancestors of members of the finite scale-n family.
Csörnyei–Stull, Definition 3.1 and Remark 3.3. -/
def dyadicCoarseCells (F : DyadicFamilyIndex α n)
    (m : ℕ) : Finset α :=
  F.cells.image (F.ancestor m n)

/-- A nonempty finite family has positive cardinality, the normalization
used in Definition 3.1. Csörnyei–Stull, Definition 3.1. -/
theorem dyadicFamily_card_pos (F : DyadicFamilyIndex α n)
    (hF : F.cells.Nonempty) : 0 < F.cells.card :=
  Finset.card_pos.mpr hF

/-- The exact rational form of dyadic nonconcentration. Here s=a/b with
a natural and b positive; only the finitely many coarse ancestors of family
members need to be tested. The family is required to be nonempty, as in
Csörnyei–Stull, Definition 3.1 and Remark 3.3. -/
def IsDyadicNonconcentratedRational
    (F : DyadicFamilyIndex α n) (a b : ℕ) (C : ℚ) : Prop :=
  F.cells.Nonempty ∧ 0 < b ∧ 0 ≤ C ∧
    ∀ m ∈ Finset.range (n + 1), ∀ Q ∈ dyadicCoarseCells F m,
      (dyadicDescendantCount F m Q : ℚ) ^ b * (2 : ℚ) ^ (a * m) ≤
        C ^ b * (F.cells.card : ℚ) ^ b

/-- The finite coarse-cell test is equivalent to testing every scale-m
cell address. Addresses outside the ancestor image have zero descendants.
Csörnyei–Stull, Definition 3.1. -/
theorem dyadicNonconcentratedRational_iff_all_cells
    (F : DyadicFamilyIndex α n) (a b : ℕ) (C : ℚ) :
    IsDyadicNonconcentratedRational F a b C ↔
      F.cells.Nonempty ∧ 0 < b ∧ 0 ≤ C ∧
        ∀ m : ℕ, m ≤ n → ∀ Q : α,
          (dyadicDescendantCount F m Q : ℚ) ^ b *
              (2 : ℚ) ^ (a * m) ≤
            C ^ b * (F.cells.card : ℚ) ^ b := by
  constructor
  · rintro ⟨hF, hb, hC, hbound⟩
    refine ⟨hF, hb, hC, ?_⟩
    intro m hm Q
    have hm' : m ∈ Finset.range (n + 1) := by
      simp only [Finset.mem_range]
      omega
    by_cases hQ : Q ∈ dyadicCoarseCells F m
    · exact hbound m hm' Q hQ
    · have hfilter :
          F.cells.filter (fun Q' => dyadicCellInside F m n Q' Q) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro Q' hQ' hinside
        apply hQ
        exact Finset.mem_image.mpr ⟨Q', hQ', hinside⟩
      have hfilter' :
          F.cells.filter (fun Q' => F.ancestor m n Q' = Q) = ∅ := by
        simpa only [dyadicCellInside] using hfilter
      have hcount : dyadicDescendantCount F m Q = 0 := by
        unfold dyadicDescendantCount dyadicCellInside
        rw [hfilter']
        simp
      have hnonneg : 0 ≤ C ^ b * (F.cells.card : ℚ) ^ b :=
        mul_nonneg (pow_nonneg hC b)
          (pow_nonneg (Nat.cast_nonneg (F.cells.card : ℕ)) b)
      simpa [hcount, Nat.ne_of_gt hb] using hnonneg
  · rintro ⟨hF, hb, hC, hbound⟩
    refine ⟨hF, hb, hC, ?_⟩
    intro m hm Q hQ
    have hmle : m ≤ n := by
      simp only [Finset.mem_range] at hm
      omega
    rcases Finset.mem_image.mp hQ with ⟨Q', _, rfl⟩
    exact hbound m hmle (F.ancestor m n Q')

/-- The dyadic scale factor with exponent -s m equals the factor with
exponent -s on the m-th dyadic scale. This is the rpow identity used in
the rational-to-real comparison. Csörnyei–Stull, Definition 3.1. -/
theorem dyadicScale_rpow (a b m : ℕ) :
    (2 : ℝ) ^ (-((a : ℝ) / (b : ℝ) * (m : ℝ))) =
      ((2 : ℝ) ^ (m : ℝ)) ^ (-((a : ℝ) / (b : ℝ))) := by
  have hExp :
      -((a : ℝ) / (b : ℝ) * (m : ℝ)) =
        (m : ℝ) * (-((a : ℝ) / (b : ℝ))) := by
    ring
  rw [hExp]
  exact Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)) _ _

/-- Raising the dyadic rpow factor to the denominator b gives the inverse
of 2^(a m), when s=a/b and b is positive.
Csörnyei–Stull, Definition 3.1. -/
theorem dyadicScale_rpow_pow (a b m : ℕ) (hb : 0 < b) :
    (((2 : ℝ) ^ (m : ℝ)) ^ (-((a : ℝ) / (b : ℝ)))) ^ b =
      ((2 : ℝ) ^ (a * m))⁻¹ := by
  have hbR : (b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hb)
  have hExp :
      -((a : ℝ) / (b : ℝ)) * (b : ℝ) = -(a : ℝ) := by
    field_simp [hbR]
  have hbase : 0 ≤ (2 : ℝ) ^ (m : ℝ) :=
    (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _).le
  calc
    (((2 : ℝ) ^ (m : ℝ)) ^ (-((a : ℝ) / (b : ℝ)))) ^ b =
        ((2 : ℝ) ^ (m : ℝ)) ^
          ((-((a : ℝ) / (b : ℝ))) * (b : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    _ = ((2 : ℝ) ^ (m : ℝ)) ^ (-(a : ℝ)) := by rw [hExp]
    _ = (((2 : ℝ) ^ (m : ℝ)) ^ (a : ℝ))⁻¹ := by
      rw [Real.rpow_neg hbase]
    _ = ((2 : ℝ) ^ (a * m))⁻¹ := by
      simp only [Real.rpow_natCast]
      rw [← pow_mul, Nat.mul_comm]

/-- For nonnegative rational C and positive denominator b, the cleared
rational inequality is equivalent to the real rpow inequality. The proof
uses monotonicity of rpow in its base for the positive exponent b. No
positivity assumption on N is needed for this pointwise equivalence.
Csörnyei–Stull, Definition 3.1 and Remark 3.3. -/
theorem dyadicRationalComparison_iff_real
    (a b m d N : ℕ) (C : ℚ) (hb : 0 < b) (hC : 0 ≤ C) :
    ((d : ℚ) ^ b * (2 : ℚ) ^ (a * m) ≤ C ^ b * (N : ℚ) ^ b) ↔
      (d : ℝ) ≤
        (C : ℝ) * (2 : ℝ) ^ (-((a : ℝ) / (b : ℝ) * (m : ℝ))) *
          (N : ℝ) := by
  have hY : 0 ≤
      (C : ℝ) * (2 : ℝ) ^ (-((a : ℝ) / (b : ℝ) * (m : ℝ))) *
        (N : ℝ) := by
    exact mul_nonneg
      (mul_nonneg (Rat.cast_nonneg (K := ℝ).2 hC)
        (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) _))
      (Nat.cast_nonneg N)
  have hYpow :
      ((C : ℝ) * (2 : ℝ) ^ (-((a : ℝ) / (b : ℝ) * (m : ℝ))) *
          (N : ℝ)) ^ b =
        ((C : ℝ) ^ b * (N : ℝ) ^ b) / (2 : ℝ) ^ (a * m) := by
    calc
      _ = ((C : ℝ) *
          (((2 : ℝ) ^ (m : ℝ)) ^ (-((a : ℝ) / (b : ℝ)))) *
          (N : ℝ)) ^ b := by
            rw [dyadicScale_rpow a b m]
      _ = ((C : ℝ) *
          (((2 : ℝ) ^ (m : ℝ)) ^ (-((a : ℝ) / (b : ℝ))))) ^ b *
          (N : ℝ) ^ b := by
            rw [mul_pow]
      _ = (C : ℝ) ^ b *
          (((2 : ℝ) ^ (m : ℝ)) ^ (-((a : ℝ) / (b : ℝ)))) ^ b *
          (N : ℝ) ^ b := by
            rw [mul_pow]
      _ = ((C : ℝ) ^ b * (N : ℝ) ^ b) / (2 : ℝ) ^ (a * m) := by
            rw [dyadicScale_rpow_pow a b m hb, div_eq_mul_inv]
            ring
  have hcomp :
      ((d : ℝ) ^ b ≤
        ((C : ℝ) * (2 : ℝ) ^ (-((a : ℝ) / (b : ℝ) * (m : ℝ))) *
          (N : ℝ)) ^ b) ↔
        (d : ℝ) ^ b * (2 : ℝ) ^ (a * m) ≤
          (C : ℝ) ^ b * (N : ℝ) ^ b := by
    rw [hYpow, le_div_iff₀
      (pow_pos (by norm_num : 0 < (2 : ℝ)) (a * m))]
  have hmono :
      ((d : ℝ) ^ b ≤
        ((C : ℝ) * (2 : ℝ) ^ (-((a : ℝ) / (b : ℝ) * (m : ℝ))) *
          (N : ℝ)) ^ b) ↔
        (d : ℝ) ≤
          (C : ℝ) * (2 : ℝ) ^ (-((a : ℝ) / (b : ℝ) * (m : ℝ))) *
            (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_iff (Nat.cast_nonneg d) hY
      (Nat.cast_pos.mpr hb)
  have hcast :
      ((d : ℚ) ^ b * (2 : ℚ) ^ (a * m) ≤ C ^ b * (N : ℚ) ^ b) ↔
        (d : ℝ) ^ b * (2 : ℝ) ^ (a * m) ≤
          (C : ℝ) ^ b * (N : ℝ) ^ b := by
    constructor
    · intro h
      have hc :
          (((d : ℚ) ^ b * (2 : ℚ) ^ (a * m) : ℚ) : ℝ) ≤
            ((C ^ b * (N : ℚ) ^ b : ℚ) : ℝ) :=
        (Rat.cast_le (K := ℝ)).2 h
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_ofNat] using hc
    · intro h
      have hc :
          (((d : ℚ) ^ b * (2 : ℚ) ^ (a * m) : ℚ) : ℝ) ≤
            ((C ^ b * (N : ℚ) ^ b : ℚ) : ℝ) := by
        simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
          Rat.cast_ofNat] using h
      exact (Rat.cast_le (K := ℝ)).1 hc
  exact hcast.trans (hcomp.symm.trans hmono)

/-- The real-arithmetic form of dyadic nonconcentration, with s=a/b.
The family is nonempty, so its cardinality N is positive as required for
the normalized formulation. Csörnyei–Stull, Definition 3.1. -/
def IsDyadicNonconcentratedReal
    (F : DyadicFamilyIndex α n) (a b : ℕ) (C : ℚ) : Prop :=
  F.cells.Nonempty ∧ 0 < b ∧ 0 ≤ C ∧
    ∀ m : ℕ, m ≤ n → ∀ Q : α,
      (dyadicDescendantCount F m Q : ℝ) ≤
        (C : ℝ) * (2 : ℝ) ^ (-((a : ℝ) / (b : ℝ) * (m : ℝ))) *
          (F.cells.card : ℝ)

/-- The rational finite test and the real inequality for every coarse cell
are equivalent. Nonemptiness supplies N>0; the pointwise algebraic
equivalence in fact does not need that extra positivity.
Csörnyei–Stull, Definition 3.1 and Remark 3.3. -/
theorem dyadicNonconcentratedRational_iff_real
    (F : DyadicFamilyIndex α n) (a b : ℕ) (C : ℚ) :
    IsDyadicNonconcentratedRational F a b C ↔
      IsDyadicNonconcentratedReal F a b C := by
  constructor
  · intro h
    obtain ⟨hF, hb, hC, hbound⟩ :=
      (dyadicNonconcentratedRational_iff_all_cells F a b C).mp h
    refine ⟨hF, hb, hC, ?_⟩
    intro m hm Q
    exact (dyadicRationalComparison_iff_real a b m
      (dyadicDescendantCount F m Q) F.cells.card C hb hC).mp
        (hbound m hm Q)
  · rintro ⟨hF, hb, hC, hbound⟩
    refine ⟨hF, hb, hC, ?_⟩
    intro m hm Q hQ
    rcases Finset.mem_image.mp hQ with ⟨Q', _, rfl⟩
    exact (dyadicRationalComparison_iff_real a b m
      (dyadicDescendantCount F m (F.ancestor m n Q')) F.cells.card C hb hC).mpr
        (hbound m (by have hlt := Finset.mem_range.mp hm; omega)
          (F.ancestor m n Q'))

/-- The rational nonconcentration proposition is decidable by finite
quantification over scales and the finite family of ancestor addresses.
Csörnyei–Stull, Remark 3.3. -/
instance instDecidableDyadicNonconcentrated
    (F : DyadicFamilyIndex α n) (a b : ℕ) (C : ℚ) :
    Decidable (IsDyadicNonconcentratedRational F a b C) := by
  unfold IsDyadicNonconcentratedRational dyadicCoarseCells
    dyadicDescendantCount dyadicCellInside
  infer_instance

/-- The decidability witness for rational dyadic nonconcentration.
Csörnyei–Stull, Remark 3.3. -/
def dyadicNonconcentrated_decidable
    (F : DyadicFamilyIndex α n) (a b : ℕ) (C : ℚ) :
    Decidable (IsDyadicNonconcentratedRational F a b C) :=
  inferInstance

/-- The Boolean decision procedure for rational dyadic nonconcentration.
Its finite decidability follows from the ancestor-image test.
Csörnyei–Stull, Remark 3.3. -/
def dyadicNonconcentratedBool
    (F : DyadicFamilyIndex α n) (a b : ℕ) (C : ℚ) : Bool :=
  decide (IsDyadicNonconcentratedRational F a b C)

/-- The Boolean decision procedure returns true exactly for the rational
dyadic nonconcentrated families. Csörnyei–Stull, Remark 3.3. -/
theorem dyadicNonconcentratedBool_iff
    (F : DyadicFamilyIndex α n) (a b : ℕ) (C : ℚ) :
    dyadicNonconcentratedBool F a b C = true ↔
      IsDyadicNonconcentratedRational F a b C := by
  simp [dyadicNonconcentratedBool]

end Kolmogorov.PointToSet
