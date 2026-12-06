/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationTheorem
import EffectiveDimension.Euclidean.PrecisionPayload

/-!
# A finite family of rational line-observation queries

For Lutz–Stull, arXiv:1612.00143v3, Lemma 6, all the dyadic observations
in a fixed bounded box can be enumerated computably at a given precision.
The logarithm of the family size grows linearly in the precision.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private def queryWidth (B r : ℕ) : ℕ := (2 * B + 1) * 2 ^ r

private def queryCoord (B r i : ℕ) : ℚ := ((i : ℚ) - (B * 2 ^ r : ℕ)) * ((2 : ℚ) ^ r)⁻¹

private def queryVector (B : ℕ) (v : ℕ × ℕ) : Fin 2 → ℚ :=
  ![queryCoord B v.1 (v.2 / queryWidth B v.1), queryCoord B v.1 (v.2 % queryWidth B v.1)]

private def lineQueryAt (B r i : ℕ) : BitString :=
  pairCode (rationalEuclideanVectorCode 2 (queryVector B (r,i))) (natBits r)

/-- All possible encoded observations in the fixed box at dyadic precision `r`. -/
def lineEnumerationQueries (B r : ℕ) : List BitString :=
  (List.range ((queryWidth B r) ^ 2)).map (lineQueryAt B r)

private theorem queryWidth_computable (B : ℕ) : Computable (queryWidth B) :=
  Primrec.nat_mul.to_comp.comp (Computable.const (2 * B + 1)) comp_pow

private theorem queryCoord_computable (B : ℕ) (n : ℕ × ℕ → ℕ) (hn : Computable n) :
    Computable (fun v : ℕ × ℕ => queryCoord B v.1 (n v)) :=
  computable₂_ratMul.comp (computable₂_ratSub.comp (computable_nat_to_rat.comp hn)
    (computable_nat_to_rat.comp (Primrec.nat_mul.to_comp.comp
      (Computable.const B) (comp_pow.comp Computable.fst))))
    (computable_rational_dyadic_unit.comp Computable.fst)

private theorem queryVector_computable (B : ℕ) : Computable (queryVector B) := by
  have hW : Computable (fun v : ℕ × ℕ => queryWidth B v.1) := (queryWidth_computable B).comp Computable.fst
  apply computable_rational_coordinates
  intro j
  fin_cases j
  · change Computable (fun v : ℕ × ℕ => queryCoord B v.1 (v.2 / queryWidth B v.1))
    exact queryCoord_computable B _ (Primrec.nat_div.to_comp.comp Computable.snd hW)
  · change Computable (fun v : ℕ × ℕ => queryCoord B v.1 (v.2 % queryWidth B v.1))
    exact queryCoord_computable B _ (Primrec.nat_mod.to_comp.comp Computable.snd hW)

private theorem lineQueryAt_computable (B : ℕ) :
    Computable (fun v : ℕ × ℕ => lineQueryAt B v.1 v.2) := by
  have hv := (rationalEuclideanVectorCode_computable 2).comp (queryVector_computable B)
  have hr := natBits_computable.comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ))
  have hpair := pairCode_computable.comp (hv.pair hr)
  apply hpair.of_eq
  intro v
  rfl

/-- The entire list of observations is computable from the precision. -/
theorem lineEnumerationQueries_computable (B : ℕ) : Computable (lineEnumerationQueries B) := by
  have hW := queryWidth_computable B
  have hN : Computable (fun r => (queryWidth B r) ^ 2) := by
    simpa only [pow_two] using Primrec.nat_mul.to_comp.comp hW hW
  exact Computable.list_map (Primrec.list_range.to_comp.comp hN) (lineQueryAt_computable B).to₂

/-- The number of queries has the explicit squared dyadic-grid bound. -/
theorem lineEnumerationQueries_length (B r : ℕ) :
    (lineEnumerationQueries B r).length = ((2 * B + 1) * 2 ^ r) ^ 2 := by
  simp [lineEnumerationQueries, queryWidth]

private theorem queryCoord_exists (B r : ℕ) (t : ℝ) (h : |t| < (B : ℝ)) :
    ∃ i < queryWidth B r, queryCoord B r i = realDyadicFloor t r := by
  let S := 2 ^ r
  let J : ℤ := ⌊t * (2 : ℝ) ^ r⌋ + (B * S : ℕ)
  have hS : 0 < (2 : ℝ) ^ r := by positivity
  have hlo : -(B : ℝ) * 2 ^ r ≤ t * 2 ^ r := mul_le_mul_of_nonneg_right (abs_lt.mp h).1.le hS.le
  have hhi : t * 2 ^ r < (B : ℝ) * 2 ^ r := mul_lt_mul_of_pos_right (abs_lt.mp h).2 hS
  have hfl : -((B * S : ℕ) : ℤ) ≤ ⌊t * 2 ^ r⌋ := by
    apply Int.le_floor.mpr
    simpa [S] using hlo
  have hfu : ⌊t * (2 : ℝ) ^ r⌋ < ((B * S : ℕ) : ℤ) := by
    apply Int.floor_lt.mpr
    simpa [S] using hhi
  have hJ : 0 ≤ J := by dsimp [J]; omega
  have hj' := Int.toNat_of_nonneg hJ
  refine ⟨J.toNat, ?_, ?_⟩
  · have hle : J.toNat ≤ 2 * (B * S) := by
      exact_mod_cast (show (J.toNat : ℤ) ≤ (2 : ℤ) * (B * S : ℕ) by rw [hj']; dsimp [J]; omega)
    change J.toNat < (2 * B + 1) * S
    have hpos : 0 < S := by dsimp [S]; positivity
    nlinarith only [hle, hpos]
  · have hq : (J.toNat : ℚ) = (⌊t * 2 ^ r⌋ : ℚ) + (B * S : ℕ) := by
      have he : (J.toNat : ℚ) = (J : ℚ) := by exact_mod_cast hj'
      rw [he]
      simp only [J, Int.cast_add, Int.cast_natCast]
    dsimp only [queryCoord, realDyadicFloor]
    rw [← show (S : ℕ) = 2 ^ r from rfl, hq, add_sub_cancel_right, div_eq_mul_inv]

/-- The actual line-point precision word belongs to the finite family for
every scale, with the box chosen independently of the scale. -/
theorem linePointPrecisionWord_mem_queries (B : ℕ) (a b x : ℝ)
    (hx : |x| < (B : ℝ)) (hy : |a * x + b| < (B : ℝ)) (r : ℕ) :
    linePointPrecisionWord a b x r ∈ lineEnumerationQueries B r := by
  obtain ⟨i, hi, h₁⟩ := queryCoord_exists B r x hx
  obtain ⟨j, hj, h₂⟩ := queryCoord_exists B r (a*x+b) hy
  let W := queryWidth B r
  have hp : 0 < W := (Nat.zero_le _).trans_lt hi
  have hd : (i * W + j) / W = i := by
    rw [Nat.mul_comm i W, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hm : (i * W + j) % W = j := by
    simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hj
  apply List.mem_map.mpr
  refine ⟨i * W + j, List.mem_range.mpr ?_, ?_⟩
  · change i * W + j < W ^ 2
    calc
      i * W + j < i * W + W := Nat.add_lt_add_left hj _
      _ = (i + 1) * W := by ring
      _ ≤ W ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hi
  · change pairCode (rationalEuclideanVectorCode 2
      ![queryCoord B r ((i*W+j)/W), queryCoord B r ((i*W+j)%W)]) (natBits r) = _
    rw [hd, hm, h₁, h₂, linePointPrecisionWord_eq]
    congr 2
    funext q
    fin_cases q <;> rfl

end Kolmogorov.PointToSet
