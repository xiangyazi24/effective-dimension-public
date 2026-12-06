/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformSummation
import EffectiveDimension.Projections.UniformBootstrap
import EffectiveDimension.Projections.UniformFirstHitRank
import EffectiveDimension.Projections.UniformNormalRow
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer precision partitions and planar projection information

Stull, Theorem 13, Sections 3.2--3.3, uses the affine
interpolation of the integer precision-complexity profile.
The integer endpoints of the finite summation partition
therefore also give a real-endpoint partition.

A genuine green interval has both the yellow and teal
properties. The canonical-grid summation bound, its
comparison with profile increments, and the planar growth
estimate are distinguished as separate finite-precision
premises. The uniform fibre and normal propositions alone
do not supply those comparisons.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

/-- The affine interpolation of the integer precision-complexity
profile. Stull, Theorem 13, Section 3.2, profile definition. -/
noncomputable def stullPrecisionAffineProfile
    (A : Set ℕ) (x : PlanePoint) (u : ℝ) : ℝ :=
  let n : ℕ := ⌊u⌋₊
  pinnedDistancePrecisionProfile A x n +
    (u - (n : ℝ)) *
      (pinnedDistancePrecisionProfile A x (n + 1) -
        pinnedDistancePrecisionProfile A x n)

/-- At an integer precision, affine interpolation returns its
original precision complexity. Stull, Theorem 13, Section 3.2. -/
theorem stullPrecisionAffineProfile_nat
    (A : Set ℕ) (x : PlanePoint) (n : ℕ) :
    stullPrecisionAffineProfile A x (n : ℝ) =
      pinnedDistancePrecisionProfile A x n := by
  simp [stullPrecisionAffineProfile, Nat.floor_natCast]

namespace StullPrecisionPartition

/-- Cast the integer endpoints of the bounded precision partition
to real endpoints, retaining each assigned yellow, teal or green
color. Stull, Lemma 18 and Theorem 13, Section 3.3. -/
def toBootstrap {r t M : ℕ}
    (P : StullPrecisionPartition r t M)
    (F : ℝ → ℝ) (colors : ℕ → StullBootstrapColor) :
    StullBootstrapPartition F (r : ℝ) (t : ℝ) where
  count := P.pieces
  point := fun i => (P.endpoint i : ℝ)
  color := colors
  first := by
    rw [P.left]
    norm_num
  last := by
    rw [P.right]
  step_pos := by
    intro i hi
    exact_mod_cast P.strict i hi
  step_bound := by
    intro i hi
    have hWidth :
        ((P.endpoint (i + 1) - P.endpoint i : ℕ) : ℝ) ≤
          (t : ℝ) := by
      exact_mod_cast P.width i hi
    change (P.endpoint (i + 1) : ℝ) -
      (P.endpoint i : ℝ) ≤ (t : ℝ)
    simpa only [Nat.cast_sub (Nat.le_of_lt (P.strict i hi))]
      using hWidth

/-- Casting a precision partition preserves each endpoint.
Stull, Lemma 18, endpoint accounting. -/
@[simp] theorem toBootstrap_point {r t M : ℕ}
    (P : StullPrecisionPartition r t M)
    (F : ℝ → ℝ) (colors : ℕ → StullBootstrapColor)
    (i : ℕ) :
    (P.toBootstrap F colors).point i = (P.endpoint i : ℝ) := rfl

/-- The real interval length is the cast of the integer endpoint
difference. Stull, Lemma 18, width accounting. -/
theorem toBootstrap_length {r t M : ℕ}
    (P : StullPrecisionPartition r t M)
    (F : ℝ → ℝ) (colors : ℕ → StullBootstrapColor)
    (i : ℕ) (hi : i < P.pieces) :
    (P.toBootstrap F colors).length i =
      ((P.endpoint (i + 1) - P.endpoint i : ℕ) : ℝ) := by
  change (P.endpoint (i + 1) : ℝ) -
      (P.endpoint i : ℝ) =
      ((P.endpoint (i + 1) - P.endpoint i : ℕ) : ℝ)
  exact (Nat.cast_sub (Nat.le_of_lt (P.strict i hi))).symm

/-- A profile increment on a cast partition is the difference
of its values at the original integer endpoints.
Stull, Theorem 13, equation (3.2). -/
@[simp] theorem toBootstrap_increment {r t M : ℕ}
    (P : StullPrecisionPartition r t M)
    (F : ℝ → ℝ) (colors : ℕ → StullBootstrapColor)
    (i : ℕ) :
    (P.toBootstrap F colors).increment i =
      F (P.endpoint (i + 1) : ℝ) -
        F (P.endpoint i : ℝ) := rfl

/-- For the affine precision profile, the bootstrap increment
is the difference of the two integer precision complexities.
Stull, Theorem 13, equation (3.2). -/
theorem toBootstrap_precision_increment {r t M : ℕ}
    (A : Set ℕ) (x : PlanePoint)
    (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor) (i : ℕ) :
    (P.toBootstrap (stullPrecisionAffineProfile A x) colors).increment i =
      pinnedDistancePrecisionProfile A x (P.endpoint (i + 1)) -
        pinnedDistancePrecisionProfile A x (P.endpoint i) := by
  rw [P.toBootstrap_increment]
  rw [stullPrecisionAffineProfile_nat, stullPrecisionAffineProfile_nat]

end StullPrecisionPartition

/-- The three colors have their mathematical interval meanings:
yellow-only is yellow, teal-only is teal, and green is both yellow
and teal. Stull, Theorem 13, Section 3.2, definitions and
Observation 20. -/
def StullPrecisionIntervalColors
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor) : Prop :=
  ∀ i : ℕ, i < P.pieces →
    (colors i = .yellow →
      PinnedDistanceYellowInterval
        (pinnedDistancePrecisionProfile A x)
        (P.endpoint i) (P.endpoint (i + 1))) ∧
    (colors i = .teal →
      PinnedDistanceTealInterval
        (pinnedDistancePrecisionProfile A x)
        (P.endpoint i) (P.endpoint (i + 1))) ∧
    (colors i = .green →
      PinnedDistanceYellowInterval
        (pinnedDistancePrecisionProfile A x)
        (P.endpoint i) (P.endpoint (i + 1)) ∧
      PinnedDistanceTealInterval
        (pinnedDistancePrecisionProfile A x)
        (P.endpoint i) (P.endpoint (i + 1)))

namespace StullPrecisionPartition

/-- The yellow and teal inequalities on a genuine green interval
force its profile increment to equal its length exactly.
Stull, Theorem 13, green identity (3.3). -/
theorem toBootstrap_green_increment_eq_length
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor)
    (hcolors : StullPrecisionIntervalColors A x P colors)
    (i : ℕ) (hi : i < P.pieces)
    (hgreen : colors i = .green) :
    (P.toBootstrap (stullPrecisionAffineProfile A x) colors).increment i =
      (P.toBootstrap (stullPrecisionAffineProfile A x) colors).length i := by
  obtain ⟨hyellow, hteal⟩ := (hcolors i hi).2.2 hgreen
  have hab : P.endpoint i ≤ P.endpoint (i + 1) :=
    Nat.le_of_lt (P.strict i hi)
  have hlower :
      (P.endpoint (i + 1) : ℝ) - (P.endpoint i : ℝ) ≤
      pinnedDistancePrecisionProfile A x (P.endpoint (i + 1)) -
        pinnedDistancePrecisionProfile A x (P.endpoint i) :=
    hyellow.2 (P.endpoint (i + 1)) hab le_rfl
  have hupper :
      pinnedDistancePrecisionProfile A x (P.endpoint (i + 1)) -
        pinnedDistancePrecisionProfile A x (P.endpoint i) ≤
      (P.endpoint (i + 1) : ℝ) - (P.endpoint i : ℝ) :=
    hteal.2 (P.endpoint i) le_rfl hab
  have heq := le_antisymm hupper hlower
  change stullPrecisionAffineProfile A x (P.endpoint (i + 1) : ℝ) -
      stullPrecisionAffineProfile A x (P.endpoint i : ℝ) =
      (P.endpoint (i + 1) : ℝ) - (P.endpoint i : ℝ)
  simpa only [stullPrecisionAffineProfile_nat] using heq

end StullPrecisionPartition

/-- Green pieces are treated as teal by the Boolean summation
partition; only yellow-only pieces are charged as bad.
Stull, Lemma 17 and Theorem 13, equation (3.1). -/
def stullPrecisionBadTag
    (colors : ℕ → StullBootstrapColor) (i : ℕ) : Bool :=
  decide (colors i = .yellow)

/-- A genuine three-color assignment supplies the yellow/teal
Boolean partition hypothesis required by the canonical
summation theorem. Stull, Lemma 17 and Theorem 13 (3.1). -/
theorem StullPrecisionIntervalColors.badTag_admissible
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor)
    (hcolors : StullPrecisionIntervalColors A x P colors) :
    ∀ i : ℕ, i < P.pieces →
      (stullPrecisionBadTag colors i = true →
        PinnedDistanceYellowInterval
          (pinnedDistancePrecisionProfile A x)
          (P.endpoint i) (P.endpoint (i + 1))) ∧
      (stullPrecisionBadTag colors i = false →
        PinnedDistanceTealInterval
          (pinnedDistancePrecisionProfile A x)
          (P.endpoint i) (P.endpoint (i + 1))) := by
  intro i hi
  obtain ⟨hyellow, hteal, hgreen⟩ := hcolors i hi
  constructor
  · intro hbad
    have hc : colors i = .yellow := by
      simpa [stullPrecisionBadTag] using hbad
    exact hyellow hc
  · intro hbad
    cases hc : colors i with
    | yellow =>
        simp [stullPrecisionBadTag, hc] at hbad
    | teal =>
        exact hteal hc
    | green =>
        exact (hgreen hc).2

/-- The yellow-only cost is bounded by the excess profile
increment. Stull, Lemma 14 and Theorem 13, equation (3.1). -/
private theorem stullBootstrap_yellow_cost
    {F : ℝ → ℝ} {r t : ℝ}
    (B : StullBootstrapPartition F r t)
    (η : ℝ) (i : ℕ)
    (hcolor : B.color i = .yellow) :
    B.badContribution i + η ≤
      B.increment i - B.length i + η := by
  simp [StullBootstrapPartition.badContribution, hcolor]

/-- The teal-only cost is bounded by the local tolerance.
Stull, Lemma 15 and Theorem 13, equation (3.1). -/
private theorem stullBootstrap_teal_cost
    {F : ℝ → ℝ} {r t : ℝ}
    (B : StullBootstrapPartition F r t)
    (η : ℝ) (i : ℕ)
    (hcolor : B.color i = .teal) :
    B.badContribution i + η ≤ η := by
  simp [StullBootstrapPartition.badContribution, hcolor]

/-- The green cost uses the teal estimate because a green interval
is both yellow and teal. Stull, Lemma 15 and Observation 20. -/
private theorem stullBootstrap_green_cost
    {F : ℝ → ℝ} {r t : ℝ}
    (B : StullBootstrapPartition F r t)
    (η : ℝ) (i : ℕ)
    (hcolor : B.color i = .green) :
    B.badContribution i + η ≤ η := by
  simp [StullBootstrapPartition.badContribution, hcolor]

/-- The canonical conditional chain inequality transfers to the
sum of the local excess costs on the real partition.
Stull, Lemma 17 and Theorem 13, equation (3.1). -/
private theorem stullBootstrap_chain_bound
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor) (η χ : ℝ)
    (e : PlanePoint)
    (hChain :
        stullProjectionConditionalInformation A x e r ≤
          (∑ i ∈ Finset.range P.pieces,
            stullProjectionBadContribution A x P
              (stullPrecisionBadTag colors) i) + χ)
    (hSelf :
      ∀ i : ℕ, i < P.pieces →
        stullProjectionBadContribution A x P
          (stullPrecisionBadTag colors) i ≤
          (P.toBootstrap
            (stullPrecisionAffineProfile A x) colors).badContribution i + η) :
    stullProjectionConditionalInformation A x e r ≤
      (∑ i ∈ Finset.range
        (P.toBootstrap (stullPrecisionAffineProfile A x) colors).count,
        ((P.toBootstrap
          (stullPrecisionAffineProfile A x) colors).badContribution i + η)) +
        χ := by
  let B := P.toBootstrap (stullPrecisionAffineProfile A x) colors
  have hSum :
      (∑ i ∈ Finset.range P.pieces,
        stullProjectionBadContribution A x P
          (stullPrecisionBadTag colors) i) ≤
      (∑ i ∈ Finset.range P.pieces,
        (B.badContribution i + η)) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact hSelf i (Finset.mem_range.mp hi)
  have hcount : B.count = P.pieces := rfl
  calc
    stullProjectionConditionalInformation A x e r ≤
        (∑ i ∈ Finset.range P.pieces,
          stullProjectionBadContribution A x P
            (stullPrecisionBadTag colors) i) + χ :=
      hChain
    _ ≤
        (∑ i ∈ Finset.range P.pieces,
          (B.badContribution i + η)) + χ :=
      by linarith only [hSum]
    _ =
        (∑ i ∈ Finset.range B.count,
          (B.badContribution i + η)) + χ := by
      rw [← hcount]

/-- The planar growth estimate on integer intervals is the growth
row on the real partition. Stull, Theorem 13, equation (3.2). -/
private theorem stullBootstrap_growth_bound
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor) (κ : ℝ)
    (hGrowth :
      ∀ i : ℕ, i < P.pieces →
        (P.toBootstrap
          (stullPrecisionAffineProfile A x) colors).increment i ≤
          2 * (P.toBootstrap
            (stullPrecisionAffineProfile A x) colors).length i + κ) :
    ∀ i : ℕ,
      i < (P.toBootstrap
        (stullPrecisionAffineProfile A x) colors).count →
      (P.toBootstrap
        (stullPrecisionAffineProfile A x) colors).increment i ≤
        2 * (P.toBootstrap
          (stullPrecisionAffineProfile A x) colors).length i + κ := by
  have hcount :
      (P.toBootstrap
        (stullPrecisionAffineProfile A x) colors).count = P.pieces := rfl
  intro i hi
  have hi' : i < P.pieces := by
    simpa only [hcount] using hi
  exact hGrowth i hi'

/-- Green interval coloring forces the increment and length to
agree within the prescribed error. Stull, Theorem 13, equation (3.3). -/
private theorem stullBootstrap_green_increment_bound
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor)
    (hcolors : StullPrecisionIntervalColors A x P colors)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ∀ i : ℕ,
      i < (P.toBootstrap
        (stullPrecisionAffineProfile A x) colors).count →
      (P.toBootstrap
        (stullPrecisionAffineProfile A x) colors).color i = .green →
      |(P.toBootstrap
        (stullPrecisionAffineProfile A x) colors).increment i -
        (P.toBootstrap
          (stullPrecisionAffineProfile A x) colors).length i| ≤ γ := by
  have hcount :
      (P.toBootstrap
        (stullPrecisionAffineProfile A x) colors).count = P.pieces := rfl
  intro i hi hc
  have hi' : i < P.pieces := by
    simpa only [hcount] using hi
  have hc' : colors i = .green := by
    simpa [StullPrecisionPartition.toBootstrap] using hc
  have heq :=
    StullPrecisionPartition.toBootstrap_green_increment_eq_length
      A x P colors hcolors i hi' hc'
  rw [heq]
  simpa using hγ

/-- A uniform canonical conditional-summation inequality, the
profile-to-two-scale comparison, and the planar growth inequality
produce all six bootstrap rows. The summation, profile comparison
and growth premises are explicit; the fibre-local and normal
conditional propositions by themselves do not establish them.
All error parameters are chosen before the unit direction.
Stull, Theorem 13, equations (3.1)--(3.3). -/
noncomputable def stullBootstrapRows_of_local
    (A : Set ℕ) (x : PlanePoint)
    {r t M : ℕ} (P : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor)
    (hcolors : StullPrecisionIntervalColors A x P colors)
    (η κ γ χ : ℝ) (hγ : 0 ≤ γ)
    (e : PlanePoint)
    (hChain :
        stullProjectionConditionalInformation A x e r ≤
          (∑ i ∈ Finset.range P.pieces,
            stullProjectionBadContribution A x P
              (stullPrecisionBadTag colors) i) + χ)
    (hSelf :
      ∀ i : ℕ, i < P.pieces →
        stullProjectionBadContribution A x P
          (stullPrecisionBadTag colors) i ≤
          (P.toBootstrap
            (stullPrecisionAffineProfile A x) colors).badContribution i + η)
    (hGrowth :
      ∀ i : ℕ, i < P.pieces →
        (P.toBootstrap
          (stullPrecisionAffineProfile A x) colors).increment i ≤
          2 * (P.toBootstrap
            (stullPrecisionAffineProfile A x) colors).length i + κ) :
    StullBootstrapRows
      (P.toBootstrap (stullPrecisionAffineProfile A x) colors)
      (stullProjectionConditionalInformation A x e r)
      η κ γ χ := by
  let B := P.toBootstrap (stullPrecisionAffineProfile A x) colors
  have hChainField :
      stullProjectionConditionalInformation A x e r ≤
        (∑ i ∈ Finset.range B.count,
          (B.badContribution i + η)) + χ :=
    stullBootstrap_chain_bound A x P colors η χ e
      hChain hSelf
  have hYellowField :
      ∀ i : ℕ, i < B.count → B.color i = .yellow →
        B.badContribution i + η ≤
          B.increment i - B.length i + η :=
    fun i _ => stullBootstrap_yellow_cost B η i
  have hTealField :
      ∀ i : ℕ, i < B.count → B.color i = .teal →
        B.badContribution i + η ≤ η :=
    fun i _ => stullBootstrap_teal_cost B η i
  have hGreenField :
      ∀ i : ℕ, i < B.count → B.color i = .green →
        B.badContribution i + η ≤ η :=
    fun i _ => stullBootstrap_green_cost B η i
  have hGrowthField :
      ∀ i : ℕ, i < B.count →
        B.increment i ≤ 2 * B.length i + κ :=
    stullBootstrap_growth_bound A x P colors κ hGrowth
  have hGreenIncrementField :
      ∀ i : ℕ, i < B.count → B.color i = .green →
        |B.increment i - B.length i| ≤ γ :=
    stullBootstrap_green_increment_bound A x P colors
      hcolors γ hγ
  exact {
    cost := fun i => B.badContribution i + η
    chain := hChainField
    yellow := hYellowField
    teal := hTealField
    green := hGreenField
    growth := hGrowthField
    green_increment := hGreenIncrementField
  }

/-- A single genuine unit-slope green interval, used to test
whether a global conditional cost can be bounded without the
summation-chain hypothesis. Stull, Theorem 13, (3.1). -/
def stullSingleGreenPartition (F : ℝ → ℝ) :
    StullBootstrapPartition F 1 1 where
  count := 1
  point := fun i : ℕ => (i : ℝ)
  color := fun _ => .green
  first := by norm_num
  last := by norm_num
  step_pos := by
    intro i hi
    exact_mod_cast Nat.lt_succ_self i
  step_bound := by
    intro i hi
    push_cast
    linarith

/-- Even a true green interval of unit profile slope cannot
absorb a positive global cost with zero local and chain errors.
Thus the summation-chain field is not a consequence of the
partition and color information alone.
Stull, Theorem 13, Lemma 17. -/
theorem stullSingleGreen_no_zero_error_chain :
    ¬ Nonempty (StullBootstrapRows
      (stullSingleGreenPartition (fun u : ℝ => u))
      (1 : ℝ) 0 0 0 0) := by
  rintro ⟨R⟩
  have hgreen : R.cost 0 ≤ 0 :=
    R.green 0 (by norm_num [stullSingleGreenPartition]) rfl
  have hchain : (1 : ℝ) ≤ R.cost 0 := by
    simpa [stullSingleGreenPartition] using R.chain
  linarith only [hgreen, hchain]

/-- An arbitrary green tag does not certify a green interval:
a slope-two profile gives increment two and length one.
The yellow-and-teal color predicate is therefore essential.
Stull, Theorem 13, green definition (3.3). -/
theorem stullGreenTag_requires_interval_property :
    ¬ ((stullSingleGreenPartition
        (fun u : ℝ => 2 * u)).increment 0 =
      (stullSingleGreenPartition
        (fun u : ℝ => 2 * u)).length 0) := by
  norm_num [stullSingleGreenPartition,
    StullBootstrapPartition.increment,
    StullBootstrapPartition.length]

end

end Kolmogorov.PointToSet

