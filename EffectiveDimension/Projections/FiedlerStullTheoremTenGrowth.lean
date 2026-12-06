/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullTheoremTenPartition
import EffectiveDimension.Distance.ProfilePartitionExtraction
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Euclidean.AlmostEveryFullDimension

/-!
# Fiedler–Stull, Theorem 10 with a growth hypothesis on the point

Fiedler and Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Section 3, Theorem 10,
is false as printed (`not_fiedlerStullTheoremTenPrinted`). The printed statement omits the
hypothesis of the theorem it is derived from, Stull's projection theorem for a direction random up
to precision `t`: the point has dimension greater than one.

With `K_u = K^A_u(x)`, the repaired statement assumes a threshold `s₀` with
`u + K_1 < K_u` for `u ≥ s₀` (this holds for every point with `dim^A(x) > 1`) and proves, for large
`r`,

  `K^A_r(x | p_e x, e) ≤ max{K_r - r, (K_r - t)/2, 0} + 60 C ε r`

under the printed hypotheses on the direction and on `t`. The constant `10` of the print is replaced
by `60`; the threshold depends only on `A`, `x`, `ε` and `C`, not on the direction or on `t`.

The proof follows the partition argument of the source theorem: the dichotomy of the profile
`u ↦ K_{u+1}` into a chain with non-yellow length at most `s₀` or a chain with green length at least
`t`, the score and length bounds on the chain, and the partition information estimate of
`fiedlerStullTheoremTen_partitionInformation`.
-/

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal

/-- The conclusion of Fiedler–Stull, Theorem 10 for a fixed oracle and point, with the constants
`C`, `ε` and the threshold `N` for `r`: for every unit direction `e` and all `t ≤ r` with
`t ≥ r/C` and `K^A_{s,r}(e | x) ≥ s - ε r` for `s ≤ t`,
`K^A_r(x | p_e x, e) ≤ max{K^A_r(x) - r, (K^A_r(x) - t)/2, 0} + 60 C ε r`. -/
def FiedlerStullTheoremTenBound (A : Set ℕ) (x : PlanePoint) (C ε : ℝ) (N : ℕ) : Prop :=
  ∀ (e : PlanePoint) (r t : ℕ), ‖e‖ = 1 → N ≤ r → t ≤ r → (r : ℝ) / C ≤ t →
    (∀ s : ℕ, s ≤ t → (s : ℝ) - ε * r ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x s r : ℝ)) →
    (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x
        (euclideanAppend (euclideanOne (projectionScalar e x)) e) r r : ℝ) ≤
      max (max ((precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) - r)
        (((precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) : ℝ) - t) / 2)) 0
        + 60 * C * ε * r

/-- The integer complexity profile `u ↦ K^A_{u+1}(x)` as a real profile. -/
private theorem tenGrowth_profile (A : Set ℕ) (x : PlanePoint) :
    ∃ Q : RealProfile, ∀ n, Q.value n = finiteFibrePointCost A x (n + 1) := by
  have hmono : Monotone (fun n : ℕ => finiteFibrePointCost A x (n + 1)) := fun a b h => by
    simp only [finiteFibrePointCost]
    exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 A x (a + 1) (b + 1)
      (Nat.add_le_add_right h 1)
  refine ⟨⟨fun n => finiteFibrePointCost A x (n + 1), hmono, fun n => ?_⟩, fun _ => rfl⟩
  have hle := euclideanPrecisionComplexityNat_scale_monotone 2 A x (n + 1) (n + 1 + 1)
    (Nat.le_succ _)
  rcases eq_or_lt_of_le hle with h | h
  · left
    show finiteFibrePointCost A x (n + 1 + 1) = finiteFibrePointCost A x (n + 1)
    simp only [finiteFibrePointCost]
    exact_mod_cast h.symm
  · right
    show finiteFibrePointCost A x (n + 1) + 1 ≤ finiteFibrePointCost A x (n + 1 + 1)
    have hnat := Nat.succ_le_of_lt h
    simp only [finiteFibrePointCost]
    simp only [Nat.succ_eq_add_one] at hnat
    exact_mod_cast hnat

/-- **Fiedler–Stull, Theorem 10 with a growth hypothesis.** If `u + K^A_1(x) < K^A_u(x)` for all
`u ≥ s₀`, then for large `r`, every unit direction `e` and every `t` with `r/C ≤ t ≤ r` and
`K^A_{s,r}(e | x) ≥ s - ε r` for `s ≤ t`,
`K^A_r(x | p_e x, e) ≤ max{K^A_r(x) - r, (K^A_r(x) - t)/2, 0} + 60 C ε r`. -/
theorem fiedlerStullTheoremTen_ofGrowth (A : Set ℕ) (x : PlanePoint) (s₀ : ℕ)
    (hgrow : ∀ u : ℕ, s₀ ≤ u → (u : ℝ) + finiteFibrePointCost A x 1 < finiteFibrePointCost A x u)
    (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, FiedlerStullTheoremTenBound A x C ε N := by
  obtain ⟨B, hB, hInfo⟩ := fiedlerStullTheoremTen_partitionInformation A x
  obtain ⟨Q, hQval⟩ := tenGrowth_profile A x
  have hQ : ∀ j, 1 * Q.value j = finiteFibrePointCost A x (j + 1) := by
    intro j; rw [one_mul, hQval]
  have hK0 : ∀ u, 0 ≤ finiteFibrePointCost A x u := fun u => by
    simp only [finiteFibrePointCost]; positivity
  obtain ⟨C', hC'def⟩ : ∃ C' : ℕ, C' = max 2 ⌈C⌉₊ := ⟨_, rfl⟩
  have hC'2 : 2 ≤ C' := by rw [hC'def]; exact le_max_left _ _
  have hCpos : 0 < C := by linarith only [hC]
  have hceilC' : ⌈C⌉₊ ≤ C' := by rw [hC'def]; exact le_max_right _ _
  have hCC' : C ≤ (C' : ℝ) := by
    have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have h2 : (⌈C⌉₊ : ℝ) ≤ (C' : ℝ) := by exact_mod_cast hceilC'
    linarith only [h1, h2]
  have hC'C : (C' : ℝ) ≤ 2 * C := by
    have h1 : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one hCpos.le
    rcases max_choice 2 ⌈C⌉₊ with h | h
    · rw [hC'def, h]; push_cast; linarith only [hC]
    · rw [hC'def, h]; linarith only [h1, hC]
  set n₀ : ℕ := 6 * C' + 2 with hn₀def
  have hn₀C : (n₀ : ℝ) ≤ 14 * C := by
    rw [hn₀def]; push_cast; linarith only [hC'C, hC]
  set X := finiteFibrePointCost A x 1 + 1 + (s₀ : ℝ) + ((n₀ : ℝ) + 1) * B with hXdef
  have hX0 : 0 ≤ X := by
    have := hK0 1
    rw [hXdef]; positivity
  obtain ⟨NLog, hLog⟩ := eventually_logarithmic_precision_bound X ε hε
  refine ⟨max NLog (⌈C⌉₊ * (s₀ + 1)), ?_⟩
  intro e r t he hr htr hrC hdir
  have hNLog : NLog ≤ r := (le_max_left _ _).trans hr
  have hCs : ⌈C⌉₊ * (s₀ + 1) ≤ r := (le_max_right _ _).trans hr
  have hceil1 : 1 ≤ ⌈C⌉₊ := Nat.ceil_pos.mpr hCpos
  have hs0r : s₀ + 1 ≤ r := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hCs
  have hr1 : 1 ≤ r := by omega
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrCt : (r : ℝ) ≤ C * t := by
    have := (div_le_iff₀ hCpos).mp hrC
    linarith only [this]
  have hCsR : C * ((s₀ : ℝ) + 1) ≤ r := by
    have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have h2 : (⌈C⌉₊ : ℝ) * ((s₀ : ℝ) + 1) ≤ r := by exact_mod_cast hCs
    have h3 : 0 ≤ (s₀ : ℝ) + 1 := by positivity
    nlinarith only [h1, h2, h3]
  have ht1R : (s₀ : ℝ) + 1 ≤ t := by
    have : C * ((s₀ : ℝ) + 1) ≤ C * t := hCsR.trans hrCt
    exact le_of_mul_le_mul_left this hCpos
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := by
      have : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
      linarith only [ht1R, this]
    exact_mod_cast this
  have hs₀t : (s₀ : ℝ) ≤ t := by linarith only [ht1R]
  have hrCt' : (r : ℝ) ≤ (C' : ℝ) * t := by
    have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith only [hrCt, hCC', h0]
  set R : ℝ := ((r - 1 : ℕ) : ℝ) with hRdef
  have hRr : R = r - 1 := by rw [hRdef, Nat.cast_sub hr1]; simp
  have hR0 : 0 ≤ R := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    rw [hRr]; linarith only [this]
  have hlenR : R ≤ (C' : ℝ) * t := by rw [hRr]; linarith only [hrCt']
  have hs₀R : (s₀ : ℝ) ≤ R := by
    rw [hRr]
    have : (s₀ : ℝ) + 1 ≤ r := by exact_mod_cast hs0r
    linarith only [this]
  -- the profile grows strictly after `s₀`
  have hf0 : rinterpolate Q.value 0 = finiteFibrePointCost A x 1 := by
    rw [rinterpolate_zero, hQval]
  have hGrowth : ∀ y ≥ (s₀ : ℝ), rinterpolate Q.value 0 < rinterpolate Q.value y - y := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg _) hy
    have hfl : s₀ ≤ ⌊y⌋₊ := Nat.le_floor hy
    have h1 := floor_le_rinterpolate Q.mono hy0
    have h2 := hgrow (⌊y⌋₊ + 1) (by omega)
    have h3 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    rw [hQval] at h1
    push_cast at h2
    rw [hf0]
    linarith only [h1, h2, h3]
  have hfR : rinterpolate Q.value R = finiteFibrePointCost A x r := by
    rw [hRdef, rinterpolate_natCast, hQval]
    have : r - 1 + 1 = r := by omega
    rw [this]
  have hscore : rinterpolate Q.value R - R = finiteFibrePointCost A x r - r + 1 := by
    rw [hfR, hRr]; ring
  set Kr := finiteFibrePointCost A x r with hKrdef
  set M := max (max (Kr - r) ((Kr - t) / 2)) 0 with hMdef
  have hMa : Kr - r ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMb : (Kr - t) / 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hmono : MonotoneOn (rinterpolate Q.value) (Set.Ici 0) := rinterpolate_monotoneOn Q.mono
  -- the dichotomy of the profile
  obtain ⟨n, hn, p, hp⟩ : ∃ n ≤ n₀, ∃ p : Chain (Admissible (rinterpolate Q.value) (t : ℝ)) 0 R n,
      p.sum (sigmaCost 1 (rinterpolate Q.value) t) ≤ M + 1 + s₀ := by
    rcases lemma21_dichotomy_real Q (t := (t : ℝ)) (r := R) (s := (s₀ : ℝ)) C' hC'2
        (by exact_mod_cast ht1) hs₀t hs₀R hR0 hlenR hGrowth with
      ⟨n, hn, q, hq⟩ | ⟨n, hn, q, hq⟩
    · refine ⟨n, by omega, q, ?_⟩
      have h1 := sum_sigmaCost_le_excess (σ := 1) q
      have h2 := sum_excess_le_score hmono le_rfl q
      rw [hscore, hf0] at h2
      have := hK0 1
      linarith only [h1, h2, hq, hMa, this]
    · refine ⟨n, by omega, q, ?_⟩
      have h1 := sum_sigmaCost_le_excess (σ := 1) q
      have h2 := sum_excess_le_score hmono le_rfl q
      have h3 := sum_sigmaCost_le_length (σ := 1) q
      have h4 := nonYellowSum_nonneg q
      rw [hscore, hf0] at h2
      have := hK0 1
      have hRt : R = r - 1 := hRr
      have hs₀0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
      linarith only [h1, h2, h3, h4, hq, hMb, this, hRt, hs₀0]
  have hεr : 0 ≤ ε * r := mul_nonneg hε.le hrR
  have hinfo := hInfo r t n (ε * r) e Q hr1 hεr he hQ (fun u hu => hdir u hu) p
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL1 : 1 ≤ L := finiteConditionedLog_one_le r
  have hL0 : 0 ≤ L := by linarith only [hL1]
  have hnn : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcount : ((n : ℝ) + 1) * B * L ≤ ((n₀ : ℝ) + 1) * B * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hnn]) hB) hL0
  have hconst : finiteFibrePointCost A x 1 + 1 + (s₀ : ℝ) ≤ (finiteFibrePointCost A x 1 + 1 + (s₀ : ℝ)) * L := by
    have hbase : 0 ≤ finiteFibrePointCost A x 1 + 1 + (s₀ : ℝ) := by
      have := hK0 1
      positivity
    exact le_mul_of_one_le_right hbase hL1
  have hXL : X * L + X ≤ ε * r := hLog r hNLog
  have hXexp : X * L = (finiteFibrePointCost A x 1 + 1 + (s₀ : ℝ)) * L + ((n₀ : ℝ) + 1) * B * L := by
    rw [hXdef]; ring
  have hbudget : finiteFibrePointCost A x 1 + 1 + (s₀ : ℝ) + ((n : ℝ) + 1) * B * L ≤ ε * r := by
    have : 0 ≤ X := hX0
    linarith only [hconst, hcount, hXL, hXexp, this]
  have h4n : 4 * (n : ℝ) * (ε * r) ≤ 4 * (n₀ : ℝ) * (ε * r) := by
    have := mul_le_mul_of_nonneg_right hnn hεr
    nlinarith only [this]
  have h4C : 4 * (n₀ : ℝ) * (ε * r) + ε * r ≤ 60 * C * ε * r := by
    have h5 : 4 * (n₀ : ℝ) + 1 ≤ 60 * C := by linarith only [hn₀C, hC]
    have := mul_le_mul_of_nonneg_right h5 hεr
    nlinarith only [this]
  change stullProjectionConditionalInformation A x e r ≤ M + 60 * C * ε * r
  linarith only [hinfo, hp, hbudget, h4n, h4C]

/-- Every point of lower dimension greater than one, relative to `A`, satisfies the growth
hypothesis of `fiedlerStullTheoremTen_ofGrowth` for some threshold. -/
theorem exists_growthThreshold_of_dimension (A : Set ℕ) (x : PlanePoint)
    (hdim : ENNReal.ofReal 1 < (staticPointDimensions (euclideanPresentation 2) A x).1) :
    ∃ s₀ : ℕ, ∀ u : ℕ, s₀ ≤ u →
      (u : ℝ) + finiteFibrePointCost A x 1 < finiteFibrePointCost A x u := by
  obtain ⟨b, hb0, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdim
  have hb : 1 < b := (ENNReal.ofReal_lt_ofReal_iff'.mp hb1).1
  obtain ⟨N₀, hN₀⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A x hb2
  obtain ⟨M, hM⟩ := exists_nat_ge ((finiteFibrePointCost A x 1 + 1) / (b - 1))
  refine ⟨max N₀ M, fun u hu => ?_⟩
  have h1 := hN₀ u ((le_max_left _ _).trans hu)
  have hMu : (M : ℝ) ≤ u := by exact_mod_cast (le_max_right _ _).trans hu
  have hb1' : 0 < b - 1 := by linarith only [hb]
  have h2 : finiteFibrePointCost A x 1 + 1 ≤ (b - 1) * M := by
    have := (div_le_iff₀ hb1').mp hM
    linarith only [this]
  have h3 : (b - 1) * (M : ℝ) ≤ (b - 1) * u := mul_le_mul_of_nonneg_left hMu hb1'.le
  change b * (u : ℝ) ≤ finiteFibrePointCost A x u at h1
  linarith only [h1, h2, h3]

/-- **Fiedler–Stull, Theorem 10 for a point of dimension greater than one.** If
`1 < dim^A(x)`, then for large `r`, every unit direction `e` and every `t` with `r/C ≤ t ≤ r`
and `K^A_{s,r}(e | x) ≥ s - ε r` for `s ≤ t`,
`K^A_r(x | p_e x, e) ≤ max{K^A_r(x) - r, (K^A_r(x) - t)/2, 0} + 60 C ε r`. -/
theorem fiedlerStullTheoremTen_ofDimension (A : Set ℕ) (x : PlanePoint)
    (hdim : ENNReal.ofReal 1 < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, FiedlerStullTheoremTenBound A x C ε N := by
  obtain ⟨s₀, hs₀⟩ := exists_growthThreshold_of_dimension A x hdim
  exact fiedlerStullTheoremTen_ofGrowth A x s₀ hs₀ C ε hC hε

end Kolmogorov.PointToSet
