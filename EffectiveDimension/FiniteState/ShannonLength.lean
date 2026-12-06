/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.FiniteState.PrefixCode
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Shannon code lengths for a mixed block distribution

For a probability vector `p` on a finite index type of size `2^K`, the mixture
`mixedProb K p = p/2 + 2^{-K}/2` with the uniform distribution is strictly positive, and the
Shannon lengths `⌈-log₂ mixedProb⌉` satisfy Kraft's inequality, are at most
`-log₂ p u + 2` where `p u > 0`, and at most `K + 2` everywhere; an injective prefix-free code
with exactly these lengths exists (`exists_shannon_code`). Mixing keeps blocks of probability
zero codable. Dai–Lathrop–Lutz–Mayordomo (2004), Section 7.
-/

namespace Kolmogorov.Gale

open scoped BigOperators

/-- The mixture of a probability distribution with the uniform distribution
on the 2^K block indices. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
noncomputable def mixedProb {ι : Type*} [Fintype ι]
    (K : ℕ) (p : ι → ℝ) (u : ι) : ℝ :=
  p u / 2 + (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹

/-- The mixed block probability is strictly positive.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem mixedProb_pos {ι : Type*} [Fintype ι]
    (K : ℕ) (p : ι → ℝ) (hp : ∀ u, 0 ≤ p u) (u : ι) :
    0 < mixedProb K p u := by
  unfold mixedProb
  have hfirst : 0 ≤ p u / 2 := div_nonneg (hp u) (by norm_num)
  have hsecond : 0 < (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by positivity
  linarith

/-- The mixed block probabilities sum to one when the index set has
cardinality 2^K. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem mixedProb_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (p : ι → ℝ)
    (hsum : ∑ u, p u = 1) (hcard : Fintype.card ι = 2 ^ K) :
    ∑ u, mixedProb K p u = 1 := by
  have hcardR : (Fintype.card ι : ℝ) = (2 : ℝ) ^ K := by
    exact_mod_cast hcard
  calc
    (∑ u : ι, mixedProb K p u)
        = (∑ u : ι, p u) / 2 +
            (Fintype.card ι : ℝ) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹) := by
              simp only [mixedProb, Finset.sum_add_distrib]
              rw [← Finset.sum_div]
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 1 := by
          rw [hsum, hcardR]
          have hpow : (2 : ℝ) ^ K ≠ 0 := by positivity
          field_simp [hpow]
          ring

/-- Each mixed block probability is at most one.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem mixedProb_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (p : ι → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hsum : ∑ u, p u = 1) (hcard : Fintype.card ι = 2 ^ K)
    (u : ι) :
    mixedProb K p u ≤ 1 := by
  calc
    mixedProb K p u ≤ ∑ v : ι, mixedProb K p v :=
      Finset.single_le_sum
        (fun v hv => (mixedProb_pos K p hp v).le)
        (Finset.mem_univ u)
    _ = 1 := mixedProb_sum K p hsum hcard

/-- The Shannon length associated with the mixed block distribution.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
noncomputable def shannonLength {ι : Type*} [Fintype ι]
    (K : ℕ) (p : ι → ℝ) (u : ι) : ℕ :=
  ⌈-Real.logb 2 (mixedProb K p u)⌉₊

private theorem natCeil_le_add_one (x : ℝ) (hx : 0 ≤ x) :
    (Nat.ceil x : ℝ) ≤ x + 1 := by
  calc
    (Nat.ceil x : ℝ) ≤ (Nat.floor x : ℝ) + 1 := by
      exact_mod_cast Nat.ceil_le_floor_add_one x
    _ ≤ x + 1 := by linarith [Nat.floor_le hx]

/-- The dyadic weight at the Shannon length is bounded by the mixed
probability. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
private theorem dyadic_shannonLength_le_mixedProb
    {ι : Type*} [Fintype ι] (K : ℕ) (p : ι → ℝ)
    (hp : ∀ u, 0 ≤ p u) (u : ι) :
    (1 / 2 : ℝ) ^ shannonLength K p u ≤ mixedProb K p u := by
  let x : ℝ := mixedProb K p u
  have hx : 0 < x := mixedProb_pos K p hp u
  have hceil : -Real.logb 2 x ≤ (shannonLength K p u : ℝ) := by
    change -Real.logb 2 x ≤ (Nat.ceil (-Real.logb 2 x) : ℝ)
    exact Nat.le_ceil _
  have hpow :
      (1 / 2 : ℝ) ^ shannonLength K p u =
        (2 : ℝ) ^ (-(shannonLength K p u : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    (1 / 2 : ℝ) ^ shannonLength K p u
        = (2 : ℝ) ^ (-(shannonLength K p u : ℝ)) := hpow
    _ ≤ (2 : ℝ) ^ Real.logb 2 x :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = x := Real.rpow_logb (by norm_num) (by norm_num) hx

/-- The Shannon lengths satisfy Kraft's inequality.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem shannonLength_kraft {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (p : ι → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hsum : ∑ u, p u = 1) (hcard : Fintype.card ι = 2 ^ K) :
    ∑ u, (1 / 2 : ℝ) ^ shannonLength K p u ≤ 1 := by
  calc
    (∑ u, (1 / 2 : ℝ) ^ shannonLength K p u)
        ≤ ∑ u, mixedProb K p u :=
      Finset.sum_le_sum
        (fun u hu => dyadic_shannonLength_le_mixedProb K p hp u)
    _ = 1 := mixedProb_sum K p hsum hcard

/-- The Shannon length is at most two more than the ideal length for
the original positive probability. See Dai–Lathrop–Lutz–Mayordomo (2004),
Section 7. -/
theorem shannonLength_le_log {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (p : ι → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hsum : ∑ u, p u = 1) (hcard : Fintype.card ι = 2 ^ K)
    (u : ι) (hpu : 0 < p u) :
    (shannonLength K p u : ℝ) ≤ -Real.logb 2 (p u) + 2 := by
  have hpos : 0 < mixedProb K p u := mixedProb_pos K p hp u
  have hhalf : p u / 2 ≤ mixedProb K p u := by
    unfold mixedProb
    have hconst : 0 ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by positivity
    linarith
  have hlogmono :
      Real.logb 2 (p u / 2) ≤ Real.logb 2 (mixedProb K p u) :=
    Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
      (by positivity) hhalf
  have hlogdiv : Real.logb 2 (p u / 2) = Real.logb 2 (p u) - 1 := by
    rw [Real.logb_div hpu.ne' (by norm_num),
      Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
  have hlogbound :
      -Real.logb 2 (mixedProb K p u) ≤ -Real.logb 2 (p u) + 1 := by
    linarith
  have hlognonpos :
      Real.logb 2 (mixedProb K p u) ≤ 0 :=
    Real.logb_nonpos (by norm_num : 1 < (2 : ℝ))
      (le_of_lt hpos) (mixedProb_le_one K p hp hsum hcard u)
  have hnonneg : 0 ≤ -Real.logb 2 (mixedProb K p u) := by
    linarith
  have hceil := natCeil_le_add_one
    (-Real.logb 2 (mixedProb K p u)) hnonneg
  calc
    (shannonLength K p u : ℝ)
        ≤ -Real.logb 2 (mixedProb K p u) + 1 := by
          simpa [shannonLength] using hceil
    _ ≤ -Real.logb 2 (p u) + 2 := by linarith

private theorem shannonLength_le_K_add_two_real
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (p : ι → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hsum : ∑ u, p u = 1) (hcard : Fintype.card ι = 2 ^ K)
    (u : ι) :
    (shannonLength K p u : ℝ) ≤ (K : ℝ) + 2 := by
  have hpos : 0 < mixedProb K p u := mixedProb_pos K p hp u
  have hbasepos : 0 < (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by positivity
  have hbasele :
      (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ ≤ mixedProb K p u := by
    unfold mixedProb
    have hpterm : 0 ≤ p u / 2 := div_nonneg (hp u) (by norm_num)
    linarith
  have hlogmono :
      Real.logb 2 ((1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹) ≤
        Real.logb 2 (mixedProb K p u) :=
    Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
      hbasepos hbasele
  have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      Real.logb_one,
      Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
    norm_num
  have hpow : Real.logb 2 ((2 : ℝ) ^ K) = (K : ℝ) := by
    rw [Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
    norm_num
  have hlogbase :
      Real.logb 2 ((1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹) =
        -((K : ℝ) + 1) := by
    rw [Real.logb_mul (by norm_num) (by positivity),
      hhalf, Real.logb_inv, hpow]
    ring
  have hlognonpos :
      Real.logb 2 (mixedProb K p u) ≤ 0 :=
    Real.logb_nonpos (by norm_num : 1 < (2 : ℝ))
      (le_of_lt hpos) (mixedProb_le_one K p hp hsum hcard u)
  have hnonneg : 0 ≤ -Real.logb 2 (mixedProb K p u) := by
    linarith
  have hceil := natCeil_le_add_one
    (-Real.logb 2 (mixedProb K p u)) hnonneg
  calc
    (shannonLength K p u : ℝ)
        ≤ -Real.logb 2 (mixedProb K p u) + 1 := by
          simpa [shannonLength] using hceil
    _ ≤ (K : ℝ) + 2 := by linarith

/-- The uniform component of the mixture bounds every Shannon length by
K + 2. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem shannonLength_le_K_add_two {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (p : ι → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hsum : ∑ u, p u = 1) (hcard : Fintype.card ι = 2 ^ K)
    (u : ι) :
    shannonLength K p u ≤ K + 2 := by
  exact_mod_cast
    shannonLength_le_K_add_two_real K p hp hsum hcard u

/-- Every probability distribution on a 2^K-element index set has an
injective prefix-free code with the mixed Shannon lengths.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem exists_shannon_code {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (p : ι → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hsum : ∑ u, p u = 1) (hcard : Fintype.card ι = 2 ^ K) :
    ∃ code : ι → BitString,
      Function.Injective code ∧
      Kolmogorov.IsPrefixFree (Set.range code) ∧
      ∀ u, (code u).length = shannonLength K p u := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ℓ : Fin (Fintype.card ι) → ℕ :=
    fun i => shannonLength K p (e.symm i)
  have hK : ∑ i : Fin (Fintype.card ι), (1 / 2 : ℝ) ^ ℓ i ≤ 1 := by
    calc
      (∑ i : Fin (Fintype.card ι), (1 / 2 : ℝ) ^ ℓ i)
          = ∑ u : ι, (1 / 2 : ℝ) ^ shannonLength K p u := by
              symm
              exact Fintype.sum_equiv e
                (fun u : ι => (1 / 2 : ℝ) ^ shannonLength K p u)
                (fun i : Fin (Fintype.card ι) => (1 / 2 : ℝ) ^ ℓ i)
                (by intro u; simp [ℓ])
      _ ≤ 1 := shannonLength_kraft K p hp hsum hcard
  obtain ⟨c, hlen, hinj, hpf⟩ :=
    exists_finite_prefix_code_of_kraft ℓ hK
  refine ⟨fun u => c (e u), ?_, ?_, ?_⟩
  · intro u v huv
    exact e.injective (hinj huv)
  · intro a ha b hb hab
    rcases ha with ⟨u, rfl⟩
    rcases hb with ⟨v, rfl⟩
    exact hpf (Set.mem_range_self (e u))
      (Set.mem_range_self (e v)) hab
  · intro u
    simpa [ℓ] using hlen (e u)

end Kolmogorov.Gale
