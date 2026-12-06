/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedIntervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Kolmogorov.PointToSet

noncomputable section

/-- The base-two logarithm used in the precision-profile error term.
Stull, Section 4.1, Corollary 25, p. 27. -/
noncomputable def pinnedLogTwo (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- The logarithmic error L(n)=c log₂(n+2)+c fixed before the
precision parameters. Stull, Section 4.1, Corollary 25, p. 27. -/
noncomputable def pinnedProfileLogLoss (c : ℝ) (n : ℕ) : ℝ :=
  c * pinnedLogTwo ((n + 2 : ℕ) : ℝ) + c

/-- The one-step profile hypothesis used in the rounding argument:
f is nondecreasing and
0 ≤ f(n+1)-f(n) ≤ 2+L(n+1), where
L(k)=c log₂(k+2)+c and c is fixed independently of n.
This is the uniform two-dimensional refinement estimate (28) in
Stull, Section III.3, p. 27. -/
def PinnedProfileSlope (f : ℕ → ℝ) (c : ℝ) : Prop :=
  Monotone f ∧
    0 ≤ c ∧
    ∀ n : ℕ,
      0 ≤ f (n + 1) - f n ∧
        f (n + 1) - f n ≤ 2 + pinnedProfileLogLoss c (n + 1)

/-- The piecewise-linear interpolation of a natural-scale profile.
On each unit interval it is the affine interpolation between the
two endpoint values. Stull, Section III.3, p. 27. -/
def PinnedPiecewiseLinearInterpolation
    (f : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x : ℝ,
    (n : ℝ) ≤ x →
    x ≤ ((n + 1 : ℕ) : ℝ) →
    F x =
      f n + (x - (n : ℝ)) * (f (n + 1) - f n)

/-- An interpolated profile agrees with its natural-scale values
at every integer. Stull, Section III.3, p. 27. -/
theorem pinnedProfileInterpolation_nat
    (f : ℕ → ℝ) (F : ℝ → ℝ)
    (hF : PinnedPiecewiseLinearInterpolation f F)
    (n : ℕ) :
    F (n : ℝ) = f n := by
  have h := hF n (n : ℝ) le_rfl
    (by exact_mod_cast Nat.le_succ n)
  simpa using h

/-- The cost of rounding one real endpoint up to the next integer.
The factor two is the two-dimensional one-step precision cost.
Stull, Section III.3, equations (28) and (30)–(36), p. 27. -/
def pinnedProfileStepCost (c : ℝ) (n : ℕ) : ℝ :=
  2 + pinnedProfileLogLoss c (n + 1)

/-- A single interpolation step costs at most 2+L(n+1), uniformly
over every point in the unit interval. Stull, Section III.3,
equations (28) and (30)–(36), p. 27. -/
theorem pinnedProfileInterpolation_oneStep
    (f : ℕ → ℝ) (c : ℝ) (F : ℝ → ℝ)
    (hF : PinnedPiecewiseLinearInterpolation f F)
    (hslope : PinnedProfileSlope f c)
    (n : ℕ) (x : ℝ)
    (hnx : (n : ℝ) ≤ x)
    (hxn : x ≤ ((n + 1 : ℕ) : ℝ)) :
    0 ≤ F ((n + 1 : ℕ) : ℝ) - F x ∧
      F ((n + 1 : ℕ) : ℝ) - F x ≤ pinnedProfileStepCost c n := by
  have hEnd :
      F ((n + 1 : ℕ) : ℝ) = f (n + 1) := by
    calc
      F ((n + 1 : ℕ) : ℝ) =
          f n +
            (((n + 1 : ℕ) : ℝ) - (n : ℝ)) *
              (f (n + 1) - f n) :=
        hF n ((n + 1 : ℕ) : ℝ)
          (by exact_mod_cast Nat.le_succ n) le_rfl
      _ = f (n + 1) := by push_cast; ring
  have hEq :
      F ((n + 1 : ℕ) : ℝ) - F x =
        (((n + 1 : ℕ) : ℝ) - x) *
          (f (n + 1) - f n) := by
    rw [hEnd, hF n x hnx hxn]
    push_cast
    ring
  have hfactor0 :
      0 ≤ ((n + 1 : ℕ) : ℝ) - x :=
    sub_nonneg.mpr hxn
  have hfactor1 :
      ((n + 1 : ℕ) : ℝ) - x ≤ 1 := by
    push_cast
    linarith
  rcases hslope.2.2 n with ⟨hstep0, hstep1⟩
  constructor
  · rw [hEq]
    exact mul_nonneg hfactor0 hstep0
  · rw [hEq]
    calc
      (((n + 1 : ℕ) : ℝ) - x) * (f (n + 1) - f n)
          ≤ 1 * (f (n + 1) - f n) :=
        mul_le_mul_of_nonneg_right hfactor1 hstep0
      _ ≤ pinnedProfileStepCost c n := by
        simpa [pinnedProfileStepCost] using hstep1

/-- The real-endpoint yellow condition for the continuous
piecewise-linear profile. Stull, Corollary 25, p. 27. -/
def PinnedRealYellowInterval
    (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧
    ∀ s : ℝ, a ≤ s → s ≤ b →
      s - a ≤ F s - F a

/-- The real-endpoint teal condition for the continuous
piecewise-linear profile. Stull, Corollary 25, p. 27. -/
def PinnedRealTealInterval
    (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧
    ∀ s : ℝ, a ≤ s → s ≤ b →
      F b - F s ≤ b - s

/-- Correct yellow rounding: the lower integer endpoint is rounded
up, and the lost profile increment is charged by one step.
The subtraction direction is essential. Stull, Corollary 25,
equations (29)–(32), p. 27. -/
theorem pinnedProfileYellow_rounding
    (f : ℕ → ℝ) (c : ℝ) (F : ℝ → ℝ)
    (hF : PinnedPiecewiseLinearInterpolation f F)
    (hslope : PinnedProfileSlope f c)
    {t r : ℝ} {a s : ℕ}
    (hYellow : PinnedRealYellowInterval F t r)
    (ha : 1 ≤ a)
    (haLower : ((a - 1 : ℕ) : ℝ) ≤ t)
    (haUpper : t ≤ (a : ℝ))
    (has : (a : ℝ) ≤ (s : ℝ))
    (hsr : (s : ℝ) ≤ r) :
    (s : ℝ) - (a : ℝ) - pinnedProfileStepCost c (a - 1)
      ≤ f s - f a := by
  have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hstep := pinnedProfileInterpolation_oneStep
    f c F hF hslope (a - 1) t haLower
    (by simpa [hsub] using haUpper)
  have hstep' :
      F (a : ℝ) - F t ≤ pinnedProfileStepCost c (a - 1) := by
    simpa [hsub] using hstep.2
  have hFa := pinnedProfileInterpolation_nat f F hF a
  have hFs := pinnedProfileInterpolation_nat f F hF s
  have hy := hYellow.2 (s : ℝ)
    (by linarith [haUpper, has]) hsr
  linarith

/-- Correct teal rounding: the upper integer endpoint is rounded
up, and the extra profile increment is charged by one step.
Stull, Corollary 25, equations (34)–(36), p. 27. -/
theorem pinnedProfileTeal_rounding
    (f : ℕ → ℝ) (c : ℝ) (F : ℝ → ℝ)
    (hF : PinnedPiecewiseLinearInterpolation f F)
    (hslope : PinnedProfileSlope f c)
    {t r : ℝ} {b s : ℕ}
    (hTeal : PinnedRealTealInterval F t r)
    (hb : 1 ≤ b)
    (hbLower : ((b - 1 : ℕ) : ℝ) ≤ r)
    (hbUpper : r ≤ (b : ℝ))
    (hts : t ≤ (s : ℝ))
    (hsr : (s : ℝ) ≤ r) :
    f b - f s ≤
      (b : ℝ) - (s : ℝ) + pinnedProfileStepCost c (b - 1) := by
  have hsub : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hstep := pinnedProfileInterpolation_oneStep
    f c F hF hslope (b - 1) r hbLower
    (by simpa [hsub] using hbUpper)
  have hstep' :
      F (b : ℝ) - F r ≤ pinnedProfileStepCost c (b - 1) := by
    simpa [hsub] using hstep.2
  have hFb := pinnedProfileInterpolation_nat f F hF b
  have hFs := pinnedProfileInterpolation_nat f F hF s
  have ht := hTeal.2 (s : ℝ) hts hsr
  linarith

/-- A natural-endpoint partition of [1,r]. G1 is the imported
yellow-or-teal condition, G2 is a_{i+1}≤2a_i, and G3* is the
strict two-step condition a_{i+2}>2a_i. The paper's real-endpoint
partition is a different object. Stull, Lemma 27, pp. 29–30. -/
structure PinnedGoodPartition (f : ℕ → ℝ) (r : ℕ) where
  pieces : ℕ
  endpoint : ℕ → ℕ
  first : endpoint 0 = 1
  last : endpoint pieces = r
  endpoint_mono : Monotone endpoint
  strict : ∀ i : ℕ, i < pieces → endpoint i < endpoint (i + 1)
  colored : ∀ i : ℕ, i < pieces →
    PinnedDistanceYellowInterval f (endpoint i) (endpoint (i + 1)) ∨
      PinnedDistanceTealInterval f (endpoint i) (endpoint (i + 1))
  doubling : ∀ i : ℕ, i < pieces →
    endpoint (i + 1) ≤ 2 * endpoint i
  strong_doubling : ∀ i : ℕ, i + 2 ≤ pieces →
    2 * endpoint i < endpoint (i + 2)

/-- A natural number logarithmic scale: the least k with r<2^k.
It differs from log₂(r) by at most an additive constant for r≥1.
Stull, Lemma 27, equation (41), pp. 29–30. -/
noncomputable def pinnedBinaryLogCeil (r : ℕ) : ℕ :=
  Nat.find (exists_pow_two_gt r)
where
  exists_pow_two_gt (r : ℕ) : ∃ k : ℕ, r < 2 ^ k := by
    refine ⟨r + 1, ?_⟩
    have h : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
          norm_num
      | succ n ih =>
          have hpositive : 0 < 2 ^ (n + 1) := by positivity
          have hone : 1 ≤ 2 ^ (n + 1) := by omega
          calc
            n + 1 + 1 ≤ 2 ^ (n + 1) + 1 :=
              Nat.add_le_add_right ih 1
            _ ≤ 2 ^ (n + 1) * 2 := by omega
            _ = 2 ^ (n + 1 + 1) := by simp [pow_succ]
    have hr := h r
    omega

/-- The defining upper-power bound for the binary logarithmic scale.
Stull, Lemma 27, equation (41), pp. 29–30. -/
theorem pinnedBinaryLogCeil_spec (r : ℕ) :
    r < 2 ^ pinnedBinaryLogCeil r := by
  exact Nat.find_spec (pinnedBinaryLogCeil.exists_pow_two_gt r)

/-- Powers of two are monotone in the exponent. Stull, Lemma 27,
equation (41), pp. 29–30. -/
private theorem two_pow_mono (a : ℕ) :
    ∀ b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := by
  intro b
  induction b with
  | zero =>
      intro h
      have ha : a = 0 := by omega
      simp [ha]
  | succ b ih =>
      intro h
      by_cases hab : a ≤ b
      · have hpow : 2 ^ b ≤ 2 ^ (b + 1) := by
          simp [pow_succ]
        exact (ih hab).trans hpow
      · have ha : a = b + 1 := by omega
        subst a
        exact le_rfl

/-- Every second endpoint in a strong partition is at least the
corresponding power of two. Stull, Lemma 27, equation (41),
pp. 29–30. -/
private theorem pinnedGoodPartition_even_endpoint
    {f : ℕ → ℝ} {r : ℕ} (P : PinnedGoodPartition f r) :
    ∀ k : ℕ, 2 * k ≤ P.pieces →
      2 ^ k ≤ P.endpoint (2 * k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa only [mul_zero, pow_zero, P.first] using
        (show (1 : ℕ) ≤ 1 from le_rfl)
  | succ k ih =>
      intro hk
      have hprev : 2 * k ≤ P.pieces := by omega
      have hstrong :
          2 * P.endpoint (2 * k) < P.endpoint (2 * k + 2) := by
        apply P.strong_doubling
        omega
      have hpow := ih hprev
      have hnext :
          2 ^ (k + 1) ≤ P.endpoint (2 * k + 2) := by
        calc
          2 ^ (k + 1) = 2 ^ k * 2 := by simp [pow_succ]
          _ ≤ P.endpoint (2 * k) * 2 :=
            Nat.mul_le_mul_right 2 hpow
          _ ≤ P.endpoint (2 * k + 2) :=
            le_of_lt (by simpa [Nat.mul_comm] using hstrong)
      have hindex : 2 * (k + 1) = 2 * k + 2 := by omega
      simpa only [hindex] using hnext

/-- The number of pieces of a strong natural-endpoint partition is
at most twice a binary logarithmic scale. Stull, Lemma 27,
equation (41), pp. 29–30. -/
theorem PinnedGoodPartition.pieces_le_log
    {f : ℕ → ℝ} {r : ℕ} (P : PinnedGoodPartition f r) :
    P.pieces ≤ 2 * pinnedBinaryLogCeil r := by
  have hindex : 2 * (P.pieces / 2) ≤ P.pieces := by omega
  have heven := pinnedGoodPartition_even_endpoint P
    (P.pieces / 2) hindex
  have hmono := P.endpoint_mono hindex
  have hpow : 2 ^ (P.pieces / 2) ≤ r := by
    calc
      2 ^ (P.pieces / 2) ≤
          P.endpoint (2 * (P.pieces / 2)) := heven
      _ ≤ P.endpoint P.pieces := hmono
      _ = r := P.last
  have hlog : P.pieces / 2 < pinnedBinaryLogCeil r := by
    by_contra h
    have hk : pinnedBinaryLogCeil r ≤ P.pieces / 2 := by omega
    have hpow' := two_pow_mono (pinnedBinaryLogCeil r)
      (P.pieces / 2) hk
    have hle :
        2 ^ pinnedBinaryLogCeil r ≤ r := hpow'.trans hpow
    have hspec := pinnedBinaryLogCeil_spec r
    omega
  omega

/-- The sum of consecutive endpoint differences telescopes.
Stull, Lemma 26, equation (44), and Lemma 27, pp. 28–30. -/
private theorem sum_range_endpoint_differences
    (a : ℕ → ℕ) :
    ∀ m : ℕ,
      (∑ i ∈ Finset.range m,
        ((a (i + 1) : ℝ) - (a i : ℝ))) =
          (a m : ℝ) - (a 0 : ℝ) := by
  intro m
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- The lengths of all pieces of a partition of [1,r] sum to r-1.
Stull, Lemma 26, equation (44), pp. 28–29. -/
theorem PinnedGoodPartition.sum_lengths
    {f : ℕ → ℝ} {r : ℕ} (P : PinnedGoodPartition f r) :
    (∑ i ∈ Finset.range P.pieces,
      ((P.endpoint (i + 1) : ℝ) - (P.endpoint i : ℝ))) =
        (r : ℝ) - 1 := by
  simpa [P.first, P.last] using
    sum_range_endpoint_differences P.endpoint P.pieces

/-- A uniform per-piece error bound sums to at most the number of
pieces times that bound. Stull, Lemma 26, equations (47)–(48),
pp. 28–29. -/
private theorem sum_range_le_constant
    (m : ℕ) :
    ∀ (E : ℝ) (e : ℕ → ℝ),
      (∀ i : ℕ, i < m → e i ≤ E) →
      (∑ i ∈ Finset.range m, e i) ≤ (m : ℝ) * E := by
  intro E e he
  calc
    (∑ i ∈ Finset.range m, e i) ≤
        (∑ _i ∈ Finset.range m, E) := by
      apply Finset.sum_le_sum
      intro i hi
      exact he i (Finset.mem_range.mp hi)
    _ = (m : ℝ) * E := by simp

/-- The total of per-piece errors is bounded by the number of
pieces times a common error bound. Stull, Lemma 26,
equations (47)–(48), pp. 28–29. -/
theorem PinnedGoodPartition.sum_piece_errors_le
    {f : ℕ → ℝ} {r : ℕ} (P : PinnedGoodPartition f r)
    (E : ℝ) (errors : ℕ → ℝ)
    (herrors : ∀ i : ℕ, i < P.pieces → errors i ≤ E) :
    (∑ i ∈ Finset.range P.pieces, errors i) ≤
      (P.pieces : ℝ) * E := by
  exact sum_range_le_constant P.pieces E errors herrors

/-- Per-piece O(log(r+2)) errors aggregate to O((log(r+2))²)
under G3*. The explicit logarithmic scale is the least k with
r<2^k. Stull, Lemma 26, equations (47)–(48), and Lemma 27,
equations (41)–(43), pp. 28–30. -/
theorem PinnedGoodPartition.sum_logarithmic_errors
    {f : ℕ → ℝ} {r : ℕ} (P : PinnedGoodPartition f r)
    (C : ℝ) (hC : 0 ≤ C)
    (errors : ℕ → ℝ)
    (herrors : ∀ i : ℕ, i < P.pieces →
      errors i ≤ C * (pinnedBinaryLogCeil (r + 2) : ℝ)) :
    (∑ i ∈ Finset.range P.pieces, errors i) ≤
      (2 : ℝ) * (pinnedBinaryLogCeil r : ℝ) *
        (C * (pinnedBinaryLogCeil (r + 2) : ℝ)) := by
  let E : ℝ := C * (pinnedBinaryLogCeil (r + 2) : ℝ)
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg hC (Nat.cast_nonneg _)
  have hsum := P.sum_piece_errors_le E errors (by
    intro i hi
    simpa only [E] using herrors i hi)
  have hcount :
      (P.pieces : ℝ) ≤
        (2 : ℝ) * (pinnedBinaryLogCeil r : ℝ) := by
    exact_mod_cast P.pieces_le_log
  calc
    (∑ i ∈ Finset.range P.pieces, errors i)
        ≤ (P.pieces : ℝ) * E := hsum
    _ ≤ (2 : ℝ) * (pinnedBinaryLogCeil r : ℝ) * E :=
      mul_le_mul_of_nonneg_right hcount hE
    _ = (2 : ℝ) * (pinnedBinaryLogCeil r : ℝ) *
        (C * (pinnedBinaryLogCeil (r + 2) : ℝ)) := by
      rfl

/-- A small profile witnessing the failure of strict G3* for
natural-number endpoints. Its values at 1,2,3,4 are 1,3,3,5,
and its increments alternate between 0 and 2. Stull, Lemma 27,
pp. 29–30, under the integer-endpoint interpretation. -/
def alternatingProfile (n : ℕ) : ℝ :=
  (n : ℝ) + if n % 2 = 0 then 1 else 0

/-- The one-step increments of the alternating profile are
exactly zero or two. Stull, Lemma 27, pp. 29–30. -/
theorem alternatingProfile_step (n : ℕ) :
    alternatingProfile (n + 1) - alternatingProfile n =
      if n % 2 = 0 then 0 else 2 := by
  have hmod :
      (n + 1) % 2 = if n % 2 = 0 then 1 else 0 := by
    by_cases hn : n % 2 = 0
    · simp only [ite_eq_left hn]
      omega
    · simp only [ite_eq_right hn]
      omega
  by_cases hn : n % 2 = 0
  · simp [alternatingProfile, hn, hmod]
  · simp [alternatingProfile, hn, hmod]
    ring

/-- The alternating profile is nondecreasing. Stull, Lemma 27,
pp. 29–30, for the counterexample profile. -/
theorem alternatingProfile_monotone :
    Monotone alternatingProfile := by
  apply monotone_nat_of_le_succ
  intro n
  have h := alternatingProfile_step n
  by_cases hn : n % 2 = 0
  · simp [hn] at h
    linarith
  · simp [hn] at h
    linarith

/-- The alternating profile satisfies the stated slope hypothesis
with c=0. Stull, Section III.3, equation (28), p. 27. -/
theorem alternatingProfile_slope :
    PinnedProfileSlope alternatingProfile 0 := by
  refine ⟨alternatingProfile_monotone, by norm_num, ?_⟩
  intro n
  have h := alternatingProfile_step n
  have hzero : pinnedProfileLogLoss 0 (n + 1) = 0 := by
    simp [pinnedProfileLogLoss]
  constructor
  · rw [h]
    split_ifs <;> norm_num
  · rw [h, hzero]
    split_ifs <;> norm_num

/-- There is no natural-endpoint strong good partition of [1,4]
for the alternating profile. G2 forces the first endpoint to be
2; [2,4] is uncolored, so the next endpoint is 3 and the final
endpoint is 4, contradicting G3*. Stull, Lemma 27,
pp. 29–30, under the integer-endpoint interpretation. -/
theorem alternatingProfile_no_strong_partition :
    ¬ Nonempty (PinnedGoodPartition alternatingProfile 4) := by
  rintro ⟨P⟩
  have hmpos : 0 < P.pieces := by
    by_contra h
    have hm : P.pieces = 0 := by omega
    have hlast := P.last
    rw [hm, P.first] at hlast
    norm_num at hlast
  have hstrict01 : 1 < P.endpoint 1 := by
    have h := P.strict 0 hmpos
    simpa [P.first] using h
  have hscale01 : P.endpoint 1 ≤ 2 := by
    have h := P.doubling 0 hmpos
    simpa [P.first] using h
  have ha1 : P.endpoint 1 = 2 := by omega
  have hm2 : 2 ≤ P.pieces := by
    by_contra h
    have hm : P.pieces = 1 := by omega
    have hlast := P.last
    rw [hm, ha1] at hlast
    norm_num at hlast
  have hstrict12 : P.endpoint 1 < P.endpoint 2 := by
    simpa using P.strict 1 (by omega)
  have hscale12 : P.endpoint 2 ≤ 2 * P.endpoint 1 := by
    simpa using P.doubling 1 (by omega)
  have ha2lo : 3 ≤ P.endpoint 2 := by
    rw [ha1] at hstrict12
    omega
  have ha2hi : P.endpoint 2 ≤ 4 := by
    rw [ha1] at hscale12
    omega
  by_cases ha2 : P.endpoint 2 = 4
  · have hcolor :
        PinnedDistanceYellowInterval alternatingProfile 2 4 ∨
          PinnedDistanceTealInterval alternatingProfile 2 4 := by
      simpa [ha1, ha2] using P.colored 1 (by omega)
    rcases hcolor with hy | ht
    · have h := hy.2 3 (by norm_num) (by norm_num)
      norm_num [alternatingProfile] at h
    · have h := ht.2 3 (by norm_num) (by norm_num)
      norm_num [alternatingProfile] at h
  · have ha2' : P.endpoint 2 = 3 := by omega
    have hm3 : 3 ≤ P.pieces := by
      by_contra h
      have hm : P.pieces = 2 := by omega
      have hlast := P.last
      rw [hm, ha2'] at hlast
      norm_num at hlast
    have hstrong : 4 < P.endpoint 3 := by
      have h := P.strong_doubling 1 (by omega)
      simpa [ha1] using h
    have h3le : P.endpoint 3 ≤ 4 := by
      calc
        P.endpoint 3 ≤ P.endpoint P.pieces :=
          P.endpoint_mono (by omega)
        _ = 4 := P.last
    exact (not_lt_of_ge h3le) hstrong

/-- The universal natural-endpoint version of strong Lemma 27
is false, even under the monotonicity and slope hypotheses.
Stull, Lemma 27, pp. 29–30, with the endpoint convention of
PinnedIntervals.lean. -/
theorem pinnedGoodPartition_integer_existence_false :
    ¬ (∀ (f : ℕ → ℝ) (c : ℝ),
      PinnedProfileSlope f c →
      ∀ r : ℕ, 1 ≤ r →
        Nonempty (PinnedGoodPartition f r)) := by
  intro h
  exact alternatingProfile_no_strong_partition
    (h alternatingProfile 0 alternatingProfile_slope 4 (by norm_num))

end

end Kolmogorov.PointToSet
