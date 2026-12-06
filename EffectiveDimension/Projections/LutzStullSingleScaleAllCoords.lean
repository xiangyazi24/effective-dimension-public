/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LutzStullSingleScale
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Projections.SphereDeletion
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable

/-! # Lutz–Stull Theorem 9 for every unit direction

`lutzStull_theorem9_singleScale_allCoords` is `lutzStull_theorem9_singleScale`
(Lutz–Stull, *Projection theorems using effective dimension*, arXiv 1711.02124v2,
Theorem 9, single-scale form in ambient dimension `2+n`) without the hypothesis
that every coordinate of `e` is nonzero.

If some coordinate `e i` vanishes, pick `j` with `e j ≠ 0` and a permutation
putting `i, j` in the omitted pair. On the unit sphere the second omitted
coordinate is `±√(1 - ‖retained block‖²)`, which is recovered from the dyadic
grid of the retained block by a fixed computable decoder with `O(log s)` bits
of advice (the precision `s` and a bounded integer offset). So the conditional
grid complexity in hypothesis (1) is `O(log s)` and (1) fails at every large
scale; for small `r` the conclusion holds with `c` at least the threshold.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-! ### The decoder -/

/-- Sum of squares of a rational vector. -/

def zcSumSq : {n : ℕ} → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | _ + 1, q => q 0 * q 0 + zcSumSq (fun i => q i.succ)

/-- The sum of squares is computable. -/
theorem zcSumSq_computable (n : ℕ) : Computable (@zcSumSq n) := by
  induction n with
  | zero => exact (Computable.const (0:ℚ)).of_eq fun q => by simp [zcSumSq]
  | succ n ih =>
    have h0 : Computable (fun q : Fin (n+1) → ℚ => q 0) :=
      Computable.fin_app.comp Computable.id (Computable.const 0)
    have htail : Computable (fun q : Fin (n+1) → ℚ => fun i : Fin n => q i.succ) := by
      apply Primrec.to_comp
      rw [Primrec.fin_curry]
      exact Primrec.fin_app.comp Primrec.fst
        ((Primrec.dom_finite (fun i : Fin n => i.succ)).comp Primrec.snd)
    have h := computable₂_ratAdd.comp (computable₂_ratMul.comp h0 h0) (ih.comp htail)
    exact h.of_eq fun q => by simp only [zcSumSq]

/-- The sum of squares, read in the reals. -/
theorem zcSumSq_cast {n : ℕ} (q : Fin n → ℚ) :
    ((zcSumSq q : ℚ) : ℝ) = ∑ i, ((q i : ℝ)) ^ 2 := by
  induction n with
  | zero => simp [zcSumSq]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [zcSumSq, Rat.cast_add, Rat.cast_mul]
    rw [ih]
    ring

/-- The decoded numerator: `σ ⌊√⌊(1 - Σ qᵢ²) 4^s⌋₊⌋ + k - K₀`, where the
advice `t` codes the pair `(s, k)`. -/
def zcNumer (n : ℕ) (σ : ℤ) (K₀ : ℕ) (t : ℕ) (q : Fin n → ℚ) : ℤ :=
  σ * (Nat.sqrt (ratDyadicFloor (1 - zcSumSq q) (2 * t.unpair.1)) : ℤ) +
    (t.unpair.2 : ℤ) - (K₀ : ℤ)

/-- The decoded omitted pair `(0, numerator / 2^s)`. -/
def zcDecode (n : ℕ) (σ : ℤ) (K₀ : ℕ) (t : ℕ) (q : Fin n → ℚ) : Fin 2 → ℚ :=
  ![0, (zcNumer n σ K₀ t q : ℚ) / ((2 ^ t.unpair.1 : ℕ) : ℚ)]

/-- The decoded numerator is computable from advice and condition. -/
theorem zcNumer_computable (n : ℕ) (σ : ℤ) (K₀ : ℕ) :
    Computable (fun p : ℕ × (Fin n → ℚ) => zcNumer n σ K₀ p.1 p.2) := by
  have hs : Computable (fun p : ℕ × (Fin n → ℚ) => p.1.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst
  have hk : Computable (fun p : ℕ × (Fin n → ℚ) => p.1.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.fst
  have hQ : Computable (fun p : ℕ × (Fin n → ℚ) => 1 - zcSumSq p.2) :=
    computable₂_ratSub.comp (Computable.const 1) ((zcSumSq_computable n).comp Computable.snd)
  have h2s : Computable (fun p : ℕ × (Fin n → ℚ) => 2 * p.1.unpair.1) :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp.comp hs
  have hX := computable_ratDyadicFloor.comp hQ h2s
  have hu := Primrec.nat_sqrt.to_comp.comp hX
  have huZ := ComputableReals.primrec_natCastInt.to_comp.comp hu
  have hkZ := ComputableReals.primrec_natCastInt.to_comp.comp hk
  have hσu := primrec_intMul.to_comp.comp (Computable.const σ) huZ
  have hsum := primrec_intAdd.to_comp.comp hσu hkZ
  have h := primrec_intSub.to_comp.comp hsum (Computable.const (K₀ : ℤ))
  exact h.of_eq fun p => rfl

/-- The decoded pair is computable from advice and condition. -/
theorem zcDecode_computable (n : ℕ) (σ : ℤ) (K₀ : ℕ) :
    Computable (fun p : ℕ × (Fin n → ℚ) => zcDecode n σ K₀ p.1 p.2) := by
  have hs : Computable (fun p : ℕ × (Fin n → ℚ) => p.1.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst
  have hval : Computable (fun p : ℕ × (Fin n → ℚ) =>
      (zcNumer n σ K₀ p.1 p.2 : ℚ) / ((2 ^ p.1.unpair.1 : ℕ) : ℚ)) :=
    computable_of_num_den (zcNumer_computable n σ K₀) (comp_pow.comp hs)
      (fun p => Nat.two_pow_pos _) (fun p => rfl)
  have hcoord : ∀ j : Fin 2, Computable (fun p : ℕ × (Fin n → ℚ) => zcDecode n σ K₀ p.1 p.2 j) := by
    intro j
    fin_cases j
    · exact (Computable.const (0 : ℚ)).of_eq fun p => by simp [zcDecode]
    · exact hval.of_eq fun p => by simp [zcDecode]
  have hv : Computable (fun p : ℕ × (Fin n → ℚ) =>
      List.Vector.ofFn (fun j : Fin 2 => zcDecode n σ K₀ p.1 p.2 j)) :=
    Computable.vector_ofFn hcoord
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun p => by
    funext j
    simp only [List.Vector.get_ofFn])

/-- The decoder on bit strings: advice and condition code to output code. -/
def zcCode (n : ℕ) (σ : ℤ) (K₀ : ℕ) (x y : BitString) : BitString :=
  rationalEuclideanVectorCode 2
    (zcDecode n σ K₀ (decodeBits x) (rationalEuclideanVectorDecode n y))

/-- The bit-string decoder is computable. -/
theorem zcCode_computable (n : ℕ) (σ : ℤ) (K₀ : ℕ) : Computable₂ (zcCode n σ K₀) := by
  have h1 : Computable (fun p : BitString × BitString => decodeBits p.1) :=
    decodeBits_computable.comp Computable.fst
  have h2 : Computable (fun p : BitString × BitString => rationalEuclideanVectorDecode n p.2) :=
    (rationalEuclideanVectorDecode_computable n).comp Computable.snd
  have h := (rationalEuclideanVectorCode_computable 2).comp
    ((zcDecode_computable n σ K₀).comp (h1.pair h2))
  exact h.of_eq fun p => rfl


/-! ### Complexity of the decoded output -/

/-- The decoder's output has conditional complexity `2 log₂ (t+1) + O(1)`. -/
theorem zcCode_complexity (B : Set ℕ) (n : ℕ) (σ : ℤ) (K₀ : ℕ) :
    ∃ C : ℝ, ∀ (t : ℕ) (y : BitString),
      (oraclePrefixComplexityNat B (zcCode n σ K₀ (natBits t) y) y : ℝ) ≤
        2 * Real.logb 2 ((t : ℝ) + 1) + C := by
  obtain ⟨c₁, h₁⟩ := oracle_output_condition_map_le B (zcCode n σ K₀) (zcCode_computable n σ K₀)
  obtain ⟨c₂, h₂⟩ := oracle_condition_map_le B (fun _ => ([] : BitString)) (Computable.const [])
  obtain ⟨c₃, h₃⟩ := oracleNatComplexity_log_bound B
  refine ⟨c₃ + c₁ + c₂, fun t y => ?_⟩
  have a : (oraclePrefixComplexityNat B (zcCode n σ K₀ (natBits t) y) y : ℝ) ≤
      (oraclePrefixComplexityNat B (natBits t) y : ℝ) + c₁ := by exact_mod_cast h₁ (natBits t) y
  have b : (oraclePrefixComplexityNat B (natBits t) y : ℝ) ≤
      (oraclePrefixComplexityNat B (natBits t) [] : ℝ) + c₂ := by exact_mod_cast h₂ (natBits t) y
  have c := h₃ t
  have hc : (oracleNatComplexity B t : ℝ) = oraclePrefixComplexityNat B (natBits t) [] := rfl
  linarith

/-- With the right bounded offset `k`, the decoder applied to the grid of the
retained block returns exactly the grid of the omitted pair. -/
theorem zc_decode_exact {n : ℕ} (v : EuclideanSpace ℝ (Fin (2+n))) (hv : ‖v‖ = 1)
    (h0 : v (Fin.castAdd n 0) = 0) (hw : v (Fin.castAdd n 1) ≠ 0)
    (σ : ℤ) (hσ1 : σ = 1 ∨ σ = -1) (hσ : (σ : ℝ) * |v (Fin.castAdd n 1)| = v (Fin.castAdd n 1))
    (K₀ : ℕ) (hK₀ : (3 * n + 1) / |v (Fin.castAdd n 1)| + 2 ≤ (K₀ : ℝ)) (s : ℕ) :
    ∃ k : ℕ, k ≤ 2 * K₀ ∧
      zcDecode n σ K₀ (Nat.pair s k) (realDyadicGrid (sphereRetainedBlock v) s) =
        realDyadicGrid (sphereOmittedPair v) s := by
  set w := v (Fin.castAdd n 1) with hwdef
  set δ := |w| with hδdef
  have hδ : 0 < δ := abs_pos.mpr hw
  set y := sphereRetainedBlock v with hydef
  set q := realDyadicGrid y s with hqdef
  -- the sphere identity
  have hnorm : w ^ 2 + ∑ i : Fin n, (y i) ^ 2 = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (2+n) => ℝ) v
    rw [hv, Fin.sum_univ_add, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [h0] at h
    have hy : ∀ i : Fin n, y i = v (Fin.natAdd 2 i) := fun i => rfl
    simp only [hy]
    linarith
  have hyle : ∀ i : Fin n, |y i| ≤ 1 := by
    intro i
    have h1 : (y i) ^ 2 ≤ ∑ j : Fin n, (y j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (y j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : (y i) ^ 2 ≤ 1 := by nlinarith [sq_nonneg w]
    exact (sq_le_one_iff_abs_le_one _).mp h2
  set ρ := dyadicRadius s with hρdef
  set P : ℝ := (2 : ℝ) ^ s with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hρP : ρ * P = 1 := by
    rw [hρdef, hPdef, dyadicRadius, ← mul_pow]; norm_num
  have hρ0 : 0 < ρ := dyadicRadius_pos s
  have hρ1 : ρ ≤ 1 := by nlinarith
  -- coordinatewise square errors
  have hcoord : ∀ i : Fin n, |((q i : ℚ) : ℝ) ^ 2 - (y i) ^ 2| ≤ 3 * ρ := by
    intro i
    obtain ⟨hlo, hhi⟩ := realDyadicFloor_error (y i) s
    have hqi : ((q i : ℚ) : ℝ) = (realDyadicFloor (y i) s : ℝ) := rfl
    rw [hqi]
    set d := y i - (realDyadicFloor (y i) s : ℝ) with hd
    have hq' : (realDyadicFloor (y i) s : ℝ) = y i - d := by rw [hd]; ring
    rw [hq']
    have hy1 := abs_le.mp (hyle i)
    rw [abs_le]
    constructor <;> nlinarith
  have hsum : |(∑ i : Fin n, ((q i : ℚ) : ℝ) ^ 2) - ∑ i : Fin n, (y i) ^ 2| ≤ 3 * n * ρ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin n, (((q i : ℚ) : ℝ) ^ 2 - (y i) ^ 2)|
        ≤ ∑ i : Fin n, |((q i : ℚ) : ℝ) ^ 2 - (y i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 3 * ρ := Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 * n * ρ := by simp; ring
  set Qq : ℚ := 1 - zcSumSq q with hQq
  have hQr : ((Qq : ℚ) : ℝ) = 1 - ∑ i : Fin n, ((q i : ℚ) : ℝ) ^ 2 := by
    rw [hQq, Rat.cast_sub, Rat.cast_one, zcSumSq_cast]
  have hQw : |((Qq : ℚ) : ℝ) - w ^ 2| ≤ 3 * n * ρ := by
    rw [hQr]
    have : 1 - ∑ i : Fin n, ((q i : ℚ) : ℝ) ^ 2 - w ^ 2 =
        -((∑ i : Fin n, ((q i : ℚ) : ℝ) ^ 2) - ∑ i : Fin n, (y i) ^ 2) := by linarith
    rw [this, abs_neg]; exact hsum
  set X : ℕ := ratDyadicFloor Qq (2 * s) with hXdef
  have hXfl : X = ⌊Qq * ((2 ^ (2 * s) : ℕ) : ℚ)⌋₊ := ratDyadicFloor_eq_floor Qq (2 * s)
  have hPP : (((2 ^ (2 * s) : ℕ) : ℚ) : ℝ) = P ^ 2 := by
    rw [hPdef]; push_cast; ring
  have hX1 : ((Qq : ℚ) : ℝ) * P ^ 2 < (X : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Qq * ((2 ^ (2 * s) : ℕ) : ℚ))
    rw [← hXfl] at h
    have h' : (((Qq * ((2 ^ (2 * s) : ℕ) : ℚ)) : ℚ) : ℝ) < (((X : ℚ) + 1 : ℚ) : ℝ) := by
      exact_mod_cast h
    rw [Rat.cast_mul, hPP] at h'
    push_cast at h'
    exact h'
  have hX2 : (X : ℝ) ≤ max (((Qq : ℚ) : ℝ) * P ^ 2) 0 := by
    by_cases hpos : 0 ≤ Qq * ((2 ^ (2 * s) : ℕ) : ℚ)
    · have h := Nat.floor_le hpos
      rw [← hXfl] at h
      have h' : (((X : ℚ)) : ℝ) ≤ (((Qq * ((2 ^ (2 * s) : ℕ) : ℚ)) : ℚ) : ℝ) := by
        exact_mod_cast h
      rw [Rat.cast_mul, hPP] at h'
      push_cast at h'
      exact le_max_of_le_left h'
    · have h := Nat.floor_of_nonpos (le_of_lt (lt_of_not_ge hpos))
      rw [← hXfl] at h
      rw [h]; simp
  -- the target scale
  set A : ℝ := δ * P with hAdef
  have hA0 : 0 < A := by positivity
  have hw2 : w ^ 2 = δ ^ 2 := by rw [hδdef, sq_abs]
  have hA2 : A ^ 2 = w ^ 2 * P ^ 2 := by rw [hAdef, hw2]; ring
  have hQP : |((Qq : ℚ) : ℝ) * P ^ 2 - A ^ 2| ≤ 3 * n * P := by
    rw [hA2, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg P)]
    calc |((Qq : ℚ) : ℝ) - w ^ 2| * P ^ 2 ≤ 3 * n * ρ * P ^ 2 :=
          mul_le_mul_of_nonneg_right hQw (sq_nonneg P)
      _ = 3 * n * P * (ρ * P) := by ring
      _ = 3 * n * P := by rw [hρP, mul_one]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hE1 : (X : ℝ) - A ^ 2 ≤ 3 * n * P := by
    have hQP' := abs_le.mp hQP
    rcases le_total (((Qq : ℚ) : ℝ) * P ^ 2) 0 with h | h
    · rw [max_eq_right h] at hX2
      have h3 : 0 ≤ 3 * (n : ℝ) * P := by positivity
      nlinarith [sq_nonneg A]
    · rw [max_eq_left h] at hX2; linarith
  have hE2 : A ^ 2 - (X : ℝ) < 3 * n * P + 1 := by
    have hQP' := abs_le.mp hQP
    linarith
  set u : ℕ := Nat.sqrt X with hudef
  have hu1 : (u : ℝ) ^ 2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
  have hu2 : (X : ℝ) < ((u : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' X
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hRHS : 0 ≤ (3 * (n : ℝ) + 1) * P := by positivity
  have hRHS' : 3 * (n : ℝ) * P + 1 ≤ (3 * n + 1) * P := by linarith
  have hb1 : ((u : ℝ) - A - 1) * A ≤ (3 * n + 1) * P := by
    rcases le_total (u : ℝ) (A + 1) with h | h
    · have : ((u : ℝ) - A - 1) * A ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hA0.le
      linarith
    · have e1 : ((u : ℝ) - A - 1) * A ≤ ((u : ℝ) - A) * A :=
        mul_le_mul_of_nonneg_right (by linarith) hA0.le
      have e2 : ((u : ℝ) - A) * A ≤ ((u : ℝ) - A) * ((u : ℝ) + A) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e3 : ((u : ℝ) - A) * ((u : ℝ) + A) = (u : ℝ) ^ 2 - A ^ 2 := by ring
      linarith
  have hb2 : (A - (u : ℝ) - 1) * A ≤ (3 * n + 1) * P := by
    rcases le_total A ((u : ℝ) + 1) with h | h
    · have : (A - (u : ℝ) - 1) * A ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hA0.le
      linarith
    · have e2 : (A - (u : ℝ) - 1) * A ≤ (A - (u : ℝ) - 1) * (A + ((u : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e3 : (A - (u : ℝ) - 1) * (A + ((u : ℝ) + 1)) = A ^ 2 - ((u : ℝ) + 1) ^ 2 := by ring
      linarith
  have hR : ∀ t : ℝ, t * A ≤ (3 * n + 1) * P → t ≤ (3 * n + 1) / δ := by
    intro t ht
    rw [le_div_iff₀ hδ]
    have hP0 : 0 < P := by linarith
    have : t * δ * P ≤ (3 * n + 1) * P := by rw [hAdef] at ht; linarith
    exact le_of_mul_le_mul_right this hP0
  have hc1 := hR _ hb1
  have hc2 := hR _ hb2
  -- the true numerator
  set mt : ℤ := ⌊w * (2 : ℝ) ^ s⌋ with hmt
  have hm1 : (mt : ℝ) ≤ w * P := Int.floor_le _
  have hm2 : w * P < (mt : ℝ) + 1 := Int.lt_floor_add_one _
  have hwP : w * P = (σ : ℝ) * A := by rw [hAdef, ← mul_assoc, hσ]
  have hdiff1 : ((mt - σ * (u : ℤ) : ℤ) : ℝ) ≤ (K₀ : ℝ) := by
    push_cast
    rcases hσ1 with h | h <;> subst h <;> push_cast at hwP ⊢ <;> linarith
  have hdiff2 : -(K₀ : ℝ) ≤ ((mt - σ * (u : ℤ) : ℤ) : ℝ) := by
    push_cast
    rcases hσ1 with h | h <;> subst h <;> push_cast at hwP ⊢ <;> linarith
  have hd1 : mt - σ * (u : ℤ) ≤ (K₀ : ℤ) := by exact_mod_cast hdiff1
  have hd2 : -(K₀ : ℤ) ≤ mt - σ * (u : ℤ) := by exact_mod_cast hdiff2
  set kZ : ℤ := mt - σ * (u : ℤ) + K₀ with hkZ
  have hkZ0 : 0 ≤ kZ := by omega
  refine ⟨kZ.toNat, by omega, ?_⟩
  have hnum : zcNumer n σ K₀ (Nat.pair s kZ.toNat) q = mt := by
    simp only [zcNumer, Nat.unpair_pair]
    rw [← hQq, ← hXdef, ← hudef, Int.toNat_of_nonneg hkZ0, hkZ]
    ring
  funext j
  fin_cases j
  · simp [zcDecode, realDyadicGrid, sphereOmittedPair, realDyadicFloor, h0]
  · simp only [zcDecode, Nat.unpair_pair]
    rw [hnum]
    simp [realDyadicGrid, sphereOmittedPair, realDyadicFloor, hmt, hwdef]


/-! ### The main theorem -/

/-- If the first omitted coordinate is zero and the second is nonzero, the
conditional grid complexity of hypothesis (1) is eventually below `s - log₂ s`. -/
theorem zc_eventually_small {n : ℕ} (B : Set ℕ) (v : EuclideanSpace ℝ (Fin (2+n)))
    (hv : ‖v‖ = 1) (h0 : v (Fin.castAdd n 0) = 0) (hw : v (Fin.castAdd n 1) ≠ 0) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) s))
          (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) s)) : ℝ) <
        (s : ℝ) - Real.logb 2 s := by
  set w := v (Fin.castAdd n 1) with hwdef
  let σ : ℤ := if 0 < w then 1 else -1
  have hσ1 : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < w
    · left; simp [σ, h]
    · right; simp [σ, h]
  have hσ : (σ : ℝ) * |w| = w := by
    by_cases h : 0 < w
    · simp [σ, h, abs_of_pos h]
    · have hneg : w < 0 := lt_of_le_of_ne (not_lt.mp h) hw
      simp [σ, h, abs_of_neg hneg]
  let K₀ : ℕ := ⌈(3 * n + 1) / |w|⌉₊ + 2
  have hK₀ : (3 * n + 1) / |w| + 2 ≤ (K₀ : ℝ) := by
    simp only [K₀]; push_cast
    linarith [Nat.le_ceil ((3 * (n : ℝ) + 1) / |w|)]
  obtain ⟨C, hC⟩ := zcCode_complexity B n σ K₀
  set A : ℝ := max 4 (4 * Real.logb 2 (2 * K₀ + 1) + C) with hA
  have hA0 : 0 ≤ A := le_trans (by norm_num) (le_max_left _ _)
  obtain ⟨R, hR⟩ := ss_log_linear A hA0
  refine ⟨R, fun s hs => ?_⟩
  obtain ⟨k, hk, hdec⟩ := zc_decode_exact v hv h0 hw σ hσ1 hσ K₀ hK₀ s
  have hcode : rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) s) =
      zcCode n σ K₀ (natBits (Nat.pair s k))
        (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) s)) := by
    have hb : decodeBits (natBits (Nat.pair s k)) = Nat.pair s k := decodeBits_natBits _
    simp only [zcCode, rationalEuclideanVectorDecode_code, hb, hdec]
  rw [hcode]
  have hK := hC (Nat.pair s k)
    (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) s))
  -- size of the advice
  have hpair : ((Nat.pair s k : ℕ) : ℝ) + 1 ≤ (((2 * K₀ + 1 : ℕ) : ℝ) * ((s : ℝ) + 2)) ^ 2 := by
    have h1 := Nat.pair_lt_max_add_one_sq s k
    have h2 : max s k + 1 ≤ (2 * K₀ + 1) * (s + 2) := by
      rcases le_total s k with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have h3 : Nat.pair s k + 1 ≤ ((2 * K₀ + 1) * (s + 2)) ^ 2 := by
      calc Nat.pair s k + 1 ≤ (max s k + 1) ^ 2 := h1
        _ ≤ ((2 * K₀ + 1) * (s + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
    exact_mod_cast h3
  have hpos1 : (0 : ℝ) < ((Nat.pair s k : ℕ) : ℝ) + 1 := by positivity
  have hK0pos : (1 : ℝ) ≤ ((2 * K₀ + 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 * K₀ + 1 := by omega
    exact_mod_cast this
  have hs2 : (2 : ℝ) ≤ (s : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hlog : Real.logb 2 (((Nat.pair s k : ℕ) : ℝ) + 1) ≤
      2 * (Real.logb 2 ((2 * K₀ + 1 : ℕ) : ℝ) + Real.logb 2 ((s : ℝ) + 2)) := by
    calc Real.logb 2 (((Nat.pair s k : ℕ) : ℝ) + 1)
        ≤ Real.logb 2 ((((2 * K₀ + 1 : ℕ) : ℝ) * ((s : ℝ) + 2)) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) hpos1 hpair
      _ = 2 * (Real.logb 2 ((2 * K₀ + 1 : ℕ) : ℝ) + Real.logb 2 ((s : ℝ) + 2)) := by
          rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity)]
          push_cast; ring
  have hlogs : Real.logb 2 (s : ℝ) ≤ Real.logb 2 ((s : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, Nat.cast_zero, Real.logb_zero]
      exact Real.logb_nonneg (by norm_num) (by norm_num)
    · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h) (by linarith)
  have hL : 0 ≤ Real.logb 2 ((s : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlin := hR s hs
  have hA4 : 4 ≤ A := le_max_left _ _
  have hAC : 4 * Real.logb 2 (2 * K₀ + 1) + C ≤ A := le_max_right _ _
  have hcastK : ((2 * K₀ + 1 : ℕ) : ℝ) = 2 * (K₀ : ℝ) + 1 := by push_cast; ring
  rw [hcastK] at hlog
  have h5 : 5 * Real.logb 2 ((s : ℝ) + 2) ≤ (A + 1) * Real.logb 2 ((s : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hL
  linarith

/-- **Lutz–Stull, Projection theorems using effective dimension, Theorem 9**,
single-scale form in ambient dimension `2+n`, for every unit direction `e`
(no nonzero-coordinate hypothesis). -/
theorem lutzStull_theorem9_singleScale_allCoords {n : ℕ} (B A : Set ℕ)
    (hBA : charOracle B ≤ᵀ charOracle A)
    (e z : EuclideanSpace ℝ (Fin (2+n))) (he : ‖e‖ = 1)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation (2+n)) B z).1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ε : ℝ) (r : ℕ), 0 ≤ ε →
      (∀ s : ℕ, s ≤ r → ∀ π : Equiv.Perm (Fin (2+n)),
        let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
        (s : ℝ) - Real.logb 2 s ≤
          (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) s))
            (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) s)) : ℝ)) →
      (precisionComplexityNat (euclideanPresentation (2+n)) B z (dyadicRadius r) : ℝ) - ε * r ≤
        (precisionComplexityNat (euclideanPresentation (2+n))
          (oracleJoin A (pointOracle e)) z (dyadicRadius r) : ℝ) →
      η * r - ε * r - (2 * ((2+n : ℕ) : ℝ) * ε / (1 - η)) * r -
          (c * Real.logb 2 ((r : ℝ) + 2) + c) ≤
        (precisionComplexityNat realPresentation (oracleJoin A (pointOracle e))
          (inner ℝ e z) (dyadicRadius r) : ℝ) := by
  by_cases hne : ∀ i, e i ≠ 0
  · exact lutzStull_theorem9_singleScale B A hBA e z he hne η hη0 hη1 hηdim
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  have hj : ∃ j, e j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : e = 0 := by
      ext k
      simp [hall k]
    rw [h0, norm_zero] at he
    exact zero_ne_one he
  obtain ⟨j, hj⟩ := hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  obtain ⟨π, hπ0, hπ1⟩ := spherePermutation_places_pair n i j hij
  set v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e with hvdef
  have hv : ‖v‖ = 1 := by rw [hvdef, LinearIsometryEquiv.norm_map, he]
  have hv0 : v (Fin.castAdd n 0) = 0 := by
    rw [hvdef, LinearIsometryEquiv.piLpCongrLeft_apply]
    simp [Equiv.piCongrLeft', hπ0, hi]
  have hv1 : v (Fin.castAdd n 1) ≠ 0 := by
    rw [hvdef, LinearIsometryEquiv.piLpCongrLeft_apply]
    simpa [Equiv.piCongrLeft', hπ1] using hj
  obtain ⟨s₀, hs₀⟩ := zc_eventually_small B v hv hv0 hv1
  refine ⟨(s₀ : ℝ), Nat.cast_nonneg _, fun ε r hε hslope _ => ?_⟩
  by_cases hr : s₀ ≤ r
  · exfalso
    have h1 := hslope r le_rfl π
    have h2 := hs₀ r hr
    dsimp only at h1
    rw [← hvdef] at h1
    linarith
  · have hrs : (r : ℝ) < s₀ := by exact_mod_cast lt_of_not_ge hr
    have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hgap : 0 < 1 - η := by linarith
    have hηr : η * (r : ℝ) ≤ r := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hεr := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) r)
    have h4 : 0 ≤ 2 * ((2+n : ℕ) : ℝ) * ε / (1 - η) * r := by
      apply mul_nonneg (div_nonneg (by positivity) hgap.le) (Nat.cast_nonneg _)
    have hcL := mul_nonneg (Nat.cast_nonneg (α := ℝ) s₀) hL
    have hpos := Nat.cast_nonneg (α := ℝ)
      (precisionComplexityNat realPresentation (oracleJoin A (pointOracle e))
        (inner ℝ e z) (dyadicRadius r))
    linarith

end Kolmogorov.PointToSet
