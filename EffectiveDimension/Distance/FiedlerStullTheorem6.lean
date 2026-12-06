/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem7
import EffectiveDimension.Distance.FiedlerStullYellowPartition

/-!
# Fiedler–Stull (2309.11701), Proposition 23 and Theorem 6

**Proposition 23.** Under C1–C4 (and C5, which follows from them), if
`Dim^A y < 2 dim^A y - 1` then `dim^{A,x} |x - y| = 1`.

**Theorem 6.** Let `Y ⊆ ℝ²` be analytic with `dim_H Y > 1` and
`dim_P Y < 2 dim_H Y - 1`. Then `dim_H(Δ_x Y) = 1` for every `x` outside a set
of Hausdorff dimension at most one.

The proof of Proposition 23 sums yellow pieces of ratio two (Stull's
Corollary 25, from D3 alone) over the partition of
`FiedlerStullYellowPartition`; the gap `Dim < 2 dim - 1` is exactly what makes
`φ(⌈u/2⌉) ≤ φ(u)` for `φ(u) = K^A_u(y) - u`. Theorem 6 is the reduction of
Theorem 7 with a packing oracle for `Y` in place of one for `X`.

The printed Theorem 6 also assumes a set `X` with `dim_H X > 1` of pins; the
exceptional set does not depend on it, and it is dropped here.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Computability

noncomputable section

/-- `K^{A,x}_{r,r}(y | |x - y|) ≤ K^A_r(y) - r + ζ r` eventually, from D3 and
`φ(⌈u/2⌉) ≤ φ(u)`: the summation in Fiedler–Stull, Proposition 23. -/
theorem fiedlerStull_conditional_yellow (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hD3 : PinnedDistanceD3 A x y)
    (hhalfF : ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      pinnedDistancePrecisionProfile A y ((u + 1) / 2) - (((u + 1) / 2 : ℕ) : ℝ) ≤
        pinnedDistancePrecisionProfile A y u - u)
    (hlowF : ∃ N : ℕ, ∀ u : ℕ, N ≤ u → (u : ℝ) ≤ pinnedDistancePrecisionProfile A y u) :
    ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ≤
        pinnedDistancePrecisionProfile A y r - r + ζ * (r : ℝ) := by
  intro ζ hζ
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let φ : ℕ → ℝ := fun u => F u - u
  let δ : ℝ := ζ / 100
  have hδ : 0 < δ := by positivity
  obtain ⟨RY, hY⟩ := fiedlerStullYellowReconstruction A x y hxy hD3 (δ / 2) (by positivity)
  obtain ⟨c, hChain⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  obtain ⟨Nh, hNh⟩ := hhalfF
  obtain ⟨Nlow, hNlow⟩ := hlowF
  have hFnn : ∀ u, 0 ≤ F u := fun u => by
    dsimp [F, pinnedDistancePrecisionProfile]; positivity
  let cE : ℝ := (oracleComplexity B [] : ℝ)
  obtain ⟨N₂, hN₂⟩ := pinnedLemma31LogAbsorption_proved 0 (cE + c) (δ / 2) le_rfl
    (by positivity) (by positivity)
  let M₀ : ℕ := max (max RY Nh) (max N₂ Nlow)
  let L : ℕ := max 4 (2 * M₀)
  have hL4 : 4 ≤ L := le_max_left _ _
  have hLb : ∀ b, L ≤ 2 * b → M₀ ≤ b := by
    intro b hb
    have := le_max_right 4 (2 * M₀)
    omega
  have hNlowL : Nlow ≤ L := by
    have h1 := le_max_right 4 (2 * M₀)
    have h2 : Nlow ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  obtain ⟨D, hD⟩ := pinnedDistance_conditional_bounded_scales B y (dist x y) L
  obtain ⟨S, hS⟩ := exists_nat_gt (((D : ℝ) + L) / (ζ / 2))
  refine ⟨S + 1, ?_⟩
  intro r hr
  let X : ℕ → ℝ := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  have hsum := fiedlerStull_yellowPartition_sum X φ r L δ D L hδ.le hL4
    (fun u hu => by dsimp only [X]; exact_mod_cast hD u r hu)
    (by
      intro u
      dsimp only [φ]
      by_cases hu : Nlow ≤ u
      · have := hNlow u hu
        have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        linarith
      · have hul : u ≤ L := by omega
        have : (u : ℝ) ≤ L := by exact_mod_cast hul
        linarith [hFnn u])
    (by
      intro u hu
      have hN : Nh ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hLb u hu)
      exact hNh u hN)
    (by
      intro a b hb hbr ha hab hba hφ
      have hbig := hLb b hb
      have hRY : RY ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
      have hN2 : N₂ ≤ b :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig
      have hyel : PinnedDistanceYellowInterval F a b :=
        ⟨hab.le, fun s hs hs' => by have := hφ s hs hs'; dsimp only [φ] at this; linarith⟩
      obtain ⟨M, hdec, hM⟩ := hY a b hab.le hba hRY hyel
      have hstep := hChain y (dist x y) a b r M [] hbr hdec
      have hstepR : X b ≤ X a + M + cE + c := by
        dsimp only [X, cE]
        exact_mod_cast hstep
      have habs := hN₂ b hN2
      simp only [zero_mul, zero_add] at habs
      dsimp only [φ]
      change (M : ℝ) ≤ (F b - b) - (F a - a) + δ / 2 * b at hM
      linarith)
    r le_rfl
  have hrS : (S : ℝ) ≤ r := by exact_mod_cast (show S ≤ r by omega)
  have hconst : (D : ℝ) + L ≤ ζ / 2 * r := by
    have := (div_lt_iff₀ (show (0 : ℝ) < ζ / 2 by positivity)).mp (hS.trans_le hrS)
    linarith
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  change X r ≤ F r - r + ζ * r
  dsimp only [φ, δ] at hsum
  nlinarith

/-- **Fiedler–Stull (2309.11701), Proposition 23.** If C1–C4 and C5 hold and
`Dim^A y < D_y < 2 d_y - 1` with `d_y ≤ dim^A y` and `d_y > 1`, then
`K^{A,x}_r(|x - y|) ≥ r - εr` for all large `r`. -/
theorem fiedlerStullProposition23 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc4 : PinnedConditionC4 A x y) (hc5 : PinnedConditionC5 A (pinnedRadialDirection x y) y)
    {dy Dy : ℝ} (hdy1 : 1 < dy) (hc3 : PinnedConditionC3 dy A y)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 < ENNReal.ofReal Dy)
    (hgap : Dy < 2 * dy - 1) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (r : ℝ) - ε * r ≤
        (precisionComplexityNat (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) := by
  intro ε hε
  let F := pinnedDistancePrecisionProfile A y
  have hDy1 : 1 < Dy := by
    have h1 : ENNReal.ofReal 1 < ENNReal.ofReal Dy :=
      calc ENNReal.ofReal 1 < ENNReal.ofReal dy :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hdy1
        _ ≤ _ := hc3
        _ ≤ _ := staticPointDimensions_fst_le_snd_plane A y
        _ < _ := hDy
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h1).1
  let ε' : ℝ := min ((2 * dy - 1 - Dy) / 8) ((dy - 1) / 2)
  have hε'pos : 0 < ε' := lt_min (by linarith) (by linarith)
  have hε'1 : ε' ≤ (2 * dy - 1 - Dy) / 8 := min_le_left _ _
  have hε'2 : ε' ≤ (dy - 1) / 2 := min_le_right _ _
  -- Lower bound `(d_y - ε') u ≤ K_u(y)`.
  have hb : ENNReal.ofReal (dy - ε') < (staticPointDimensions (euclideanPresentation 2) A y).1 :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hc3
  obtain ⟨Nlo, hNlo⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y
    hb
  -- Upper bound `K_u(y) ≤ D_y u`.
  obtain ⟨Nup, hNup⟩ := eventually_atTop.mp
    (precisionDyadic_eventually_le_of_upperDimension_lt (euclideanPresentation 2) A y hDy)
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge ((Dy - 1) / (6 * ε'))
  have hhalfF : ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      F ((u + 1) / 2) - (((u + 1) / 2 : ℕ) : ℝ) ≤ F u - u := by
    refine ⟨max (max Nlo (2 * Nup)) N₃, fun u hu => ?_⟩
    have hlo := hNlo u (by omega)
    have hup := hNup ((u + 1) / 2) (by omega)
    have hu3 : (Dy - 1) / (6 * ε') ≤ u :=
      hN₃.trans (by exact_mod_cast (show N₃ ≤ u by omega))
    have hu3' : Dy - 1 ≤ 6 * ε' * u := by
      rw [div_le_iff₀ (by positivity)] at hu3
      linarith
    have hh : (((u + 1) / 2 : ℕ) : ℝ) * 2 ≤ u + 1 := by
      have : (u + 1) / 2 * 2 ≤ u + 1 := Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hh0 : (0 : ℝ) ≤ (((u + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [F, pinnedDistancePrecisionProfile]
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    nlinarith
  have hlowF : ∃ N : ℕ, ∀ u : ℕ, N ≤ u → (u : ℝ) ≤ F u := by
    refine ⟨Nlo, fun u hu => ?_⟩
    have := hNlo u hu
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    dsimp only [F, pinnedDistancePrecisionProfile]
    nlinarith
  obtain ⟨Rc, hRc⟩ := fiedlerStull_conditional_yellow A x y hxy hc5.neg hhalfF hlowF
    (ε / 2) (by positivity)
  obtain ⟨C, hC, Rretain, hRetain⟩ := hc4
  let B := oracleJoin A (pointOracle x)
  obtain ⟨c, hc, hPay⟩ :=
    precisionComplexity_le_condition_add_conditional 2 1 (by decide) (by decide) B
  obtain ⟨Rlog, hLog⟩ :=
    eventually_logarithmic_precision_bound (C + c) (ε / 2) (by positivity)
  refine ⟨max Rc (max Rretain Rlog), ?_⟩
  intro r hr
  have hcond := hRc r (by omega)
  have hretain := hRetain r (by omega)
  have hlog := hLog r (by omega)
  have hpay := hPay y (euclideanOne (dist x y)) r r
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hextra : 0 ≤ c * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hc hl
  dsimp only [B] at hpay
  dsimp only [pinnedDistancePrecisionProfile] at hcond
  linarith only [hcond, hretain, hlog, hpay, hextra]

/-- **Fiedler–Stull (2309.11701), Theorem 6.** If `Y ⊆ ℝ²` is analytic with
`dim_H Y > 1` and `dim_P Y < 2 dim_H Y - 1`, then `dim_H(Δ_x Y) = 1` for every
`x` outside a set of Hausdorff dimension at most one. -/
theorem fiedlerStullTheorem6 (Y : Set PlanePoint) (hY : AnalyticSet Y)
    (hY1 : 1 < dimH Y) (hgap : metricPackingDimension Y + 1 < 2 * dimH Y) :
    ∃ B : Set PlanePoint, dimH B ≤ 1 ∧
      ∀ x, x ∉ B → dimH (pinnedDistanceSet x Y) = 1 := by
  have hle2 : ∀ Z : Set PlanePoint, dimH Z ≤ 2 := fun Z => by
    calc dimH Z ≤ dimH (Set.univ : Set PlanePoint) := dimH_mono (Set.subset_univ Z)
      _ = 2 := by rw [Real.dimH_univ_eq_finrank]; simp [PlanePoint]
  have hfin : ∀ Z : Set PlanePoint, dimH Z ≠ ⊤ := fun Z =>
    ((hle2 Z).trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  set sY : ℝ := (dimH Y).toReal with hsY_def
  have hsYY : dimH Y = ENNReal.ofReal sY := (ENNReal.ofReal_toReal (hfin Y)).symm
  have hsY1 : 1 < sY := by
    by_contra hc
    push Not at hc
    have : ENNReal.ofReal sY ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hc
    rw [← hsYY, ENNReal.ofReal_one] at this
    exact absurd this (not_le.mpr hY1)
  have hsY2 : sY ≤ 2 := by
    have h := hle2 Y
    rw [hsYY, ← ENNReal.ofReal_ofNat] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  -- The packing dimension.
  have hPfin : metricPackingDimension Y ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hgap
    exact not_top_lt hgap
  set DP : ℝ := (metricPackingDimension Y).toReal with hDP_def
  have hDPY : metricPackingDimension Y = ENNReal.ofReal DP :=
    (ENNReal.ofReal_toReal hPfin).symm
  have hDP0 : 0 ≤ DP := ENNReal.toReal_nonneg
  have hgapR : DP + 1 < 2 * sY := by
    rw [hDPY, hsYY] at hgap
    have h : ENNReal.ofReal (DP + 1) < ENNReal.ofReal (2 * sY) := by
      rw [ENNReal.ofReal_add hDP0 zero_le_one, ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact hgap
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  -- Exponents.
  let dy : ℝ := (sY + max ((DP + 1) / 2) 1) / 2
  have hmax1 : 1 ≤ max ((DP + 1) / 2) 1 := le_max_right _ _
  have hmaxDP : (DP + 1) / 2 ≤ max ((DP + 1) / 2) 1 := le_max_left _ _
  have hmaxs : max ((DP + 1) / 2) 1 < sY := max_lt (by linarith) hsY1
  have hdy : 1 < dy := by dsimp [dy]; linarith
  have hdys : dy < sY := by dsimp [dy]; linarith
  let Dy : ℝ := (DP + 2 * dy - 1) / 2
  have hgapD : Dy < 2 * dy - 1 := by dsimp [Dy, dy] at *; linarith
  have hDPD : DP < Dy := by dsimp [Dy, dy] at *; linarith
  let t : ℝ≥0 := ⟨(dy + sY) / 2, by linarith⟩
  have ht₁ : 1 < (t : ℝ) := by change 1 < (dy + sY) / 2; linarith
  have ht₂ : (t : ℝ) ≤ 2 := by change (dy + sY) / 2 ≤ 2; linarith
  have htpos : 0 < t := by exact_mod_cast (show (0 : ℝ) < t by linarith)
  have htdef : (t : ℝ≥0∞) = ENNReal.ofReal ((dy + sY) / 2) :=
    (ENNReal.ofReal_coe_nnreal (p := t)).symm
  have htY : (t : ℝ≥0∞) < dimH Y := by
    rw [htdef, hsYY]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hdyt : ENNReal.ofReal dy ≤ (t : ℝ≥0∞) := by
    rw [htdef]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨K, hKY, hK, _, hμ⟩ := exists_compact_frostman_of_analytic hY htpos htY
  -- The common oracle: above a packing oracle for `Y`.
  obtain ⟨P, hP⟩ := packingAchievingOracle (euclideanPresentation 2) Y
  obtain ⟨A, B₁, hPA, hAK, hB₁, hW⟩ := pinnedCompactWitness_above hK hμ ht₁ ht₂ hdyt P
  have hpack := packingAchievingOracle_stable (euclideanPresentation 2) Y P A hP hPA
  refine ⟨B₁, hB₁, ?_⟩
  intro x hxB₁
  obtain ⟨y, hyK, hC⟩ := hW x hxB₁
  have hPC := pinned28Lemma31_of_projection hC (stullProjectionUniform A x)
  have hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 < ENNReal.ofReal Dy := by
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hDPD)
    rw [← hDPY]
    exact (le_iSup₂ (f := fun y (_ : y ∈ Y) =>
      (staticPointDimensions (euclideanPresentation 2) A y).2) y (hKY hyK)).trans hpack
  have hlow := fiedlerStullProposition23 A x y hC.1 hC.2.2.2.2 hPC.2 hdy hC.2.2.2.1 hDimy hgapD
  have hdist : ENNReal.ofReal 1 ≤
      (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
        (euclideanOne (dist x y))).1 := by
    apply pinnedDyadicLowerDimension_of_eventual
    intro ε hε
    obtain ⟨R, hR⟩ := hlow ε hε
    exact ⟨R, fun r hr => by have := hR r hr; linarith⟩
  apply le_antisymm
  · calc dimH (pinnedDistanceSet x Y) ≤ dimH (Set.univ : Set ℝ) :=
          dimH_mono (Set.subset_univ _)
      _ = 1 := Real.dimH_univ
  · calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := hdist
      _ ≤ dimH (pinnedDistanceSet x K) := by
        rw [pinnedDistanceSet_pointToSet A x K hAK]
        exact le_iSup_of_le y (le_iSup_of_le hyK le_rfl)
      _ ≤ _ := dimH_mono (pinnedDistanceSet_mono x hKY)

end

end Kolmogorov.PointToSet
