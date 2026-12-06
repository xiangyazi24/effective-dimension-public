/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedDistanceIntervalCap
import EffectiveDimension.Distance.PinnedDistancePartitionInformation
import EffectiveDimension.Distance.PinnedTheorem28Growth
import EffectiveDimension.Oracle.LiteralLength

namespace Kolmogorov.PointToSet

open scoped ENNReal

noncomputable section

private def intervalLog (b : ℕ) : ℝ := Real.logb 2 ((b : ℝ) + 2)

private theorem intervalLog_nonneg (b : ℕ) : 0 ≤ intervalLog b :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) b])

private theorem intervalLog_mono {a b : ℕ} (h : a ≤ b) : intervalLog a ≤ intervalLog b :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)

/-- Planar coarse-to-fine precision growth, with one oracle-dependent
constant fixed before both precisions. Lutz–Stull (2020),
Lemma 3.1; Lutz–Lutz (2018), Theorem 3. -/
theorem intervalPrecisionGrowth_le
    (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a b : ℕ), a ≤ b →
        pinned28PointK A x b -
          pinned28PointK A x a ≤
          2 * ((b : ℝ) - (a : ℝ)) +
            C * Real.logb 2 ((b : ℝ) + 2) + C := by
  obtain ⟨cGrid, hGrid⟩ :=
    euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨cAdvice, hAdvice⟩ :=
    advisedPrecisionComplexity_gridCode_equiv 2 (by decide) A
  obtain ⟨cRefine, hRefine⟩ :=
    advisedPrecisionComplexityNat_le_coarse_rationalCode
      2 (by decide) A (Real.sqrt 2)
  let C : ℝ := 16 + 2 * |cGrid| + |cAdvice| + |cRefine|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro a b hab
  let Ga := rationalEuclideanVectorCode 2 (realDyadicGrid x a)
  let Gb := rationalEuclideanVectorCode 2 (realDyadicGrid x b)
  let La := Real.logb 2 ((a : ℝ) + 2)
  let Lb := Real.logb 2 ((b : ℝ) + 2)
  have hFine :
      (precisionComplexityNat (euclideanPresentation 2) A x
        (dyadicRadius b) : ℝ) ≤
        (oracleComplexity A Gb : ℝ) + 4 * Lb + cGrid := by
    simpa only [Gb, Lb] using (hGrid x b).1
  have hCoarse :
      (oracleComplexity A Ga : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A x
          (dyadicRadius a) : ℝ) + 4 * La + cGrid := by
    simpa only [Ga, La] using (hGrid x a).2
  have hFineAdvice :
      (oracleComplexity A Gb : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A x b
          ([] : BitString) : ℝ) +
          cAdvice * Lb + cAdvice := by
    simpa only [Gb, Lb, oracleComplexity] using
      (hAdvice ([] : BitString) x b).2
  have hRefinement :
      (advisedPrecisionComplexityNat 2 A x b
        ([] : BitString) : ℝ) ≤
        (oracleComplexity A Ga : ℝ) +
          2 * ((b : ℝ) - (a : ℝ)) +
          cRefine * Lb + cRefine := by
    simpa only [Ga, Lb, oracleComplexity, Nat.cast_ofNat] using
      (hRefine ([] : BitString) x (realDyadicGrid x a) b a
        hab (realDyadicGrid_dist_le x a))
  have hLogCoarse : 4 * La ≤ 4 * Lb :=
    mul_le_mul_of_nonneg_left
      (intervalLog_mono (a := a) (b := b) hab) (by norm_num)
  have hRaw :
      pinned28PointK A x b -
        pinned28PointK A x a ≤
        2 * ((b : ℝ) - (a : ℝ)) +
          (8 + cAdvice + cRefine) * Lb +
          (2 * cGrid + cAdvice + cRefine) := by
    dsimp only [pinned28PointK]
    linarith only [hFine, hCoarse, hFineAdvice,
      hRefinement, hLogCoarse]
  have hCoefficient : 8 + cAdvice + cRefine ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cAdvice, le_abs_self cRefine,
      abs_nonneg cGrid]
  have hConstant :
      2 * cGrid + cAdvice + cRefine ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cGrid, le_abs_self cAdvice,
      le_abs_self cRefine]
  have hLogCoefficient :
      (8 + cAdvice + cRefine) * Lb ≤ C * Lb :=
    mul_le_mul_of_nonneg_right hCoefficient
      (intervalLog_nonneg b)
  have hClosing :
      pinned28PointK A x b -
        pinned28PointK A x a ≤
        2 * ((b : ℝ) - (a : ℝ)) + C * Lb + C := by
    linarith only [hRaw, hLogCoefficient, hConstant]
  exact hClosing

/-- The yellow baseline uses the initial profile plus one bit per scale;
the teal baseline uses the final profile. Yellow is used in a tie. -/
def pinnedDistanceCapBaseline (f : ℕ → ℝ) (a b : ℕ) : ℝ :=
  by classical exact if PinnedDistanceYellowInterval f a b then f a + ((b : ℝ) - a) else f b

private theorem interval_baseline_properties (A : Set ℕ) (y : PlanePoint) (a b : ℕ)
    (hab : a ≤ b) (C : ℝ) (hC : 0 ≤ C)
    (hgrow : pinnedDistancePrecisionProfile A y b - pinnedDistancePrecisionProfile A y a ≤
      2 * ((b : ℝ) - a) + C * intervalLog b + C)
    (hgood : PinnedDistanceYellowInterval (pinnedDistancePrecisionProfile A y) a b ∨
      PinnedDistanceTealInterval (pinnedDistancePrecisionProfile A y) a b) :
    let f := pinnedDistancePrecisionProfile A y
    let P := pinnedDistanceCapBaseline f a b
    f a ≤ P ∧ P ≤ f b ∧
      (∀ s : ℕ, a ≤ s → s ≤ b → P ≤ f s + ((b : ℝ) - s)) ∧
      f b - P ≤ (f b - f a) / 2 + (C * intervalLog b + C) / 2 := by
  classical
  let f := pinnedDistancePrecisionProfile A y
  change f a ≤ pinnedDistanceCapBaseline f a b ∧
    pinnedDistanceCapBaseline f a b ≤ f b ∧
    (∀ s : ℕ, a ≤ s → s ≤ b → pinnedDistanceCapBaseline f a b ≤ f s + ((b : ℝ) - s)) ∧
    f b - pinnedDistanceCapBaseline f a b ≤ (f b - f a) / 2 +
      (C * intervalLog b + C) / 2
  have hmono : f a ≤ f b := pinnedDistancePrecisionProfile_monotone A y hab
  change f b - f a ≤ 2 * ((b : ℝ) - a) + C * intervalLog b + C at hgrow
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  by_cases hy : PinnedDistanceYellowInterval f a b
  · simp only [pinnedDistanceCapBaseline, ite_eq_left hy]
    have hb := pinnedDistanceYellow_cap_baseline f hy hab le_rfl
    refine ⟨by linarith, by linarith, fun s hs ht =>
      pinnedDistanceYellow_cap_baseline f hy hs ht, ?_⟩
    linarith only [hgrow]
  · have ht : PinnedDistanceTealInterval f a b := hgood.resolve_left hy
    simp only [pinnedDistanceCapBaseline, ite_eq_right hy]
    refine ⟨hmono, le_rfl, fun s hs hs' => pinnedDistanceTeal_cap_baseline f ht hs hs', ?_⟩
    -- In this branch the paid excess relative to the cap baseline is zero.
    have hE : 0 ≤ C * intervalLog b + C :=
      add_nonneg (mul_nonneg hC (intervalLog_nonneg b)) hC
    linarith only [hmono, hE]

theorem interval_cap_parameter (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (P : ℝ) (b : ℕ), 0 < b →
      4 * (ε : ℝ) * (b : ℝ) ≤ P → P ≤ 3 * (b : ℝ) →
      ∃ η : ℚ, 0 ≤ η ∧
        P - 4 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) ∧
        (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P ∧
        oracleComplexity ∅ (stullParameterWord ε η) ≤ C := by
  let M : ℕ := ⌈3 / (ε : ℝ)⌉₊
  let codeCost : ℕ → ℕ := fun m =>
    oracleComplexity ∅ (stullParameterWord ε ((m : ℚ) * ε))
  refine ⟨(Finset.range (M + 1)).sup codeCost, ?_⟩
  intro P b hb hlow hupp
  let e : ℝ := ε
  let q : ℝ := P / (e * b) - 3
  let m : ℕ := ⌊q⌋₊
  have he : 0 < e := by dsimp [e]; exact_mod_cast hε
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd : 0 < e * (b : ℝ) := mul_pos he hb'
  have hq : 0 ≤ q := by
    dsimp [q]
    have h := (le_div_iff₀ hd).2 (show (3 : ℝ) * (e * (b : ℝ)) ≤ P by
      nlinarith only [hlow, hd])
    linarith
  have hmfloor : (m : ℝ) ≤ q := Nat.floor_le hq
  have hmceil : q < (m : ℝ) + 1 := Nat.lt_floor_add_one q
  have hqu : q + 3 ≤ 3 / e := by
    dsimp [q]
    have h := (div_le_div_iff_of_pos_right hd).2 hupp
    have hh : 3 * (b : ℝ) / (e * (b : ℝ)) = 3 / e := by
      field_simp
    linarith
  have hM : m < M + 1 := by
    have hs : (m : ℝ) ≤ (M : ℝ) := by linarith [Nat.le_ceil (3 / e)]
    exact Nat.lt_succ_of_le (by exact_mod_cast hs)
  have hml := (div_lt_iff₀ hd).1 (show P / (e * (b : ℝ)) < (m : ℝ) + 4 by
    dsimp [q] at hmceil
    linarith)
  have hmu := (le_div_iff₀ hd).1 (show (m : ℝ) + 3 ≤ P / (e * (b : ℝ)) by
    dsimp [q] at hmfloor
    linarith)
  refine ⟨(m : ℚ) * ε, by positivity, ?_, ?_,
    Finset.le_sup (f := codeCost) (Finset.mem_range.mpr hM)⟩
  · push_cast
    nlinarith only [hml]
  · push_cast
    nlinarith only [hmu]

/-- For the actual cap advice, the local competitor row required by
the paid interval reconstruction. The bound uses the same base oracle
and holds for every exact-circle point in the coarse open ball.
A signed-chord code and a mixed-precision direction lower bound
would produce this row; it does not include a reconstruction budget. -/
def PinnedDistanceClippedCompetitors (A : Set ℕ) (x y : PlanePoint) : Prop :=
  let F := pinnedDistancePrecisionProfile A y
  ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 2 * a → R ≤ b →
    (PinnedDistanceYellowInterval F a b ∨ PinnedDistanceTealInterval F a b) →
    ∀ η : ℚ, 0 ≤ η →
      let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
      ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
        dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
        ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
          min (F s) ((η : ℝ) * (b : ℝ)) + ((b : ℝ) + Real.logb 2 (dist w y)) -
            (ε : ℝ) * (b : ℝ) ≤
          (advisedPrecisionComplexityNat 2 A w b σ : ℝ)

/-- The clipped all-competitor row yields the actual paid local
reconstruction. For a small baseline the cap is zero and every
competitor is in the saturated branch. Both the Lemma 12 advice and
the literal charge use the same bit string. No condition centre is chosen. -/
theorem pinnedDistanceIntervalReconstruction_of_clippedCompetitors
    (A : Set ℕ) (x y : PlanePoint)
    (hComp : PinnedDistanceClippedCompetitors A x y) :
    PinnedDistanceIntervalReconstruction A x y := by
  let F := pinnedDistancePrecisionProfile A y
  let B := oracleJoin A (pointOracle x)
  obtain ⟨CG, hCG, hG⟩ := intervalPrecisionGrowth_le A y
  obtain ⟨CC, hCC, hC⟩ := advisedCapAdvice_profile_uniform 2 (by decide) A y
  obtain ⟨CL, hCL, hL⟩ := stull_pinnedLemma12 A x
  obtain ⟨CS, hS⟩ := oracleComplexity_le_length_add_log B
  intro δ hδ
  obtain ⟨ε, hε₀, hε₁⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (δ / 12) (1 / 16) by positivity)
  have hε : 0 < ε := by exact_mod_cast hε₀
  have hεs : (ε : ℝ) < 1 / 16 := hε₁.trans_le (min_le_right _ _)
  have hεδ : (ε : ℝ) < δ / 12 := hε₁.trans_le (min_le_left _ _)
  obtain ⟨CP₀, hP⟩ := interval_cap_parameter ε hε
  let Czero := oracleComplexity ∅ (stullParameterWord ε (0 : ℚ))
  let CP := max CP₀ Czero
  obtain ⟨NL, hNL⟩ := hL ε hε
  obtain ⟨NH, hNH⟩ := hComp ε hε
  have hF₀ : 0 ≤ F 0 := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  obtain ⟨NG, hNG⟩ := pinnedLemma31LogAbsorption_proved CG (CG + F 0)
    ((ε : ℝ) / 2) hCG (by positivity) (by positivity)
  obtain ⟨NC, hNC⟩ := pinnedLemma31LogAbsorption_proved CC CC
    ((ε : ℝ) / 2) hCC hCC (by positivity)
  obtain ⟨NR, hNR⟩ := pinnedLemma31LogAbsorption_proved
    (CL + 2) (CL + (CP : ℝ) + |CS| + 4) (ε : ℝ)
    (by positivity) (by positivity) hε₀
  refine ⟨max (max NL NH) (max NG (max NC NR)), ?_⟩
  intro a b ha hab hba hR hgood
  have hB : 0 < b := by omega
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hB
  have hG' : ∀ i : ℕ, i ≤ b →
      F b - F i ≤ 2 * ((b : ℝ) - i) + CG * intervalLog b + CG := by
    intro i hi
    exact hG i b hi
  have hGlog : CG * intervalLog b + (CG + F 0) ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNG b (by omega)
  have hClog : CC * intervalLog b + CC ≤
      (ε : ℝ) / 2 * (b : ℝ) := hNC b (by omega)
  have hRlog : (CL + 2) * intervalLog b + (CL + (CP : ℝ) + |CS| + 4) ≤
      (ε : ℝ) * (b : ℝ) := hNR b (by omega)
  have hFub : F b ≤ 3 * (b : ℝ) := by
    have hg := hG' 0 (Nat.zero_le b)
    push_cast at hg
    nlinarith only [hg, hGlog, mul_le_mul_of_nonneg_right (show (ε : ℝ) / 2 ≤ 1 by linarith) hbr.le]
  let P := pinnedDistanceCapBaseline F a b
  obtain ⟨_, hPb, hbase, hinc⟩ :=
    interval_baseline_properties A y a b hab.le CG hCG (hG' a hab.le) hgood
  have hparam : ∃ η : ℚ, 0 ≤ η ∧
      P - 4 * (ε : ℝ) * (b : ℝ) ≤ (η : ℝ) * (b : ℝ) ∧
      (η = 0 ∨ (η : ℝ) * (b : ℝ) + 3 * (ε : ℝ) * (b : ℝ) ≤ P) ∧
      oracleComplexity ∅ (stullParameterWord ε η) ≤ CP := by
    by_cases hlarge : 4 * (ε : ℝ) * (b : ℝ) ≤ P
    · obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hP P b hB hlarge (hPb.trans hFub)
      exact ⟨η, hη, hηl, Or.inr hηu, hηcost.trans (le_max_left _ _)⟩
    · refine ⟨0, le_rfl, ?_, Or.inl rfl, le_max_right CP₀ Czero⟩
      push_cast
      linarith only [lt_of_not_ge hlarge]
  obtain ⟨η, hη, hηl, hηu, hηcost⟩ := hparam
  have hκb : 0 ≤ (ε : ℝ) * (b : ℝ) := mul_nonneg hε₀.le hbr.le
  let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
  have hη' : 0 ≤ (η : ℝ) := by exact_mod_cast hη
  have hcap := hC (η : ℝ) hη' b
  have hcap' : (advisedPrecisionComplexityNat 2 A y b σ : ℝ) ≤
      ((η : ℝ) + (ε : ℝ) / 2) * (b : ℝ) := by
    have hf := le_abs_self ((advisedPrecisionComplexityNat 2 A y b σ : ℝ) -
      min ((η : ℝ) * (b : ℝ)) (F b))
    have hu : |(advisedPrecisionComplexityNat 2 A y b σ : ℝ) -
      min ((η : ℝ) * (b : ℝ)) (F b)| ≤ CC * intervalLog b + CC :=
      hcap.2 b le_rfl
    linarith only [hf, hu, hClog, min_le_left ((η : ℝ) * (b : ℝ)) (F b)]
  have hcomp := hNH a b ha hab hba (by omega) hgood η hη
  have hsep : StullCircleSeparation A x y b a ε η σ := by
    rcases hηu with hzero | hmargin
    · subst η
      intro w hwy hnear hwcircle hdeep
      obtain ⟨s, _, _, _, hs⟩ := hcomp w hwy hnear hwcircle hdeep
      have hFs : 0 ≤ F s := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
      change 0 ≤ pinnedDistancePrecisionProfile A y s at hFs
      simp only [Rat.cast_zero, zero_mul, min_eq_right hFs, zero_add] at hs ⊢
      exact (min_le_right _ _).trans (by simpa only [σ, Rat.cast_zero] using hs)
    · apply stullCircleSeparation_of_capped_profile A x y a b ε η σ F P hbase
      · linarith only [hmargin, hκb]
      · exact hcomp
  have hword : (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) ≤ CP := by
    exact_mod_cast hηcost
  let budget := (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (b : ℝ) + CL * intervalLog b + CL
  have hbudget : 0 ≤ budget := by dsimp only [budget]; have := intervalLog_nonneg b; positivity
  have hfirst : stullThreePrecisionComplexity B y (dist x y) b b a σ ≤
      (⌊budget⌋₊ : ENat) := (hNL y η σ b a hη (by omega) hab hcap' hsep).1
  have hMax : max 0 (F b - (η : ℝ) * (b : ℝ)) = F b - (η : ℝ) * (b : ℝ) := by
    apply max_eq_right
    rcases hηu with hzero | hmargin
    · subst η
      have hFb : 0 ≤ F b := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
      simpa using hFb
    · linarith only [hPb, hmargin, hκb]
  have hlength : (σ.length : ℝ) ≤ F b - (η : ℝ) * (b : ℝ) + CC * intervalLog b + CC := by
    have hl : (σ.length : ℝ) ≤ max 0 (F b - (η : ℝ) * (b : ℝ)) +
        CC * intervalLog b + CC := hcap.1
    simpa only [hMax] using hl
  have hlength' : (σ.length : ℝ) ≤ 4 * (b : ℝ) := by
    nlinarith only [hlength, hFub, hClog, mul_nonneg hη' hbr.le,
      mul_le_mul_of_nonneg_right (show (ε : ℝ) / 2 ≤ 1 by linarith) hbr.le]
  have hlengthlog : Real.logb 2 ((σ.length : ℝ) + 1) ≤ 2 + intervalLog b := by
    have hexp : (σ.length : ℝ) + 1 ≤ 4 * ((b : ℝ) + 2) := by linarith only [hlength']
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (σ.length : ℝ) + 1 by positivity) hexp
    rw [Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity : (b : ℝ) + 2 ≠ 0)] at hh
    have hfour : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hfour] at hh
    exact hh
  refine ⟨σ, ⌊budget⌋₊, hfirst, ?_⟩
  have hfloor : (⌊budget⌋₊ : ℝ) ≤ budget := Nat.floor_le hbudget
  have hcharge := hS σ
  change (⌊budget⌋₊ : ℝ) ≤ (oracleComplexity ∅ (stullParameterWord ε η) : ℝ) +
    3 * (ε : ℝ) * (b : ℝ) + CL * intervalLog b + CL at hfloor
  change F b - P ≤ (F b - F a) / 2 + (CG * intervalLog b + CG) / 2 at hinc
  change (⌊budget⌋₊ : ℝ) + (oracleComplexity B σ : ℝ) ≤
      (F b - F a) / 2 + δ * (b : ℝ)
  nlinarith only [hfloor, hword, hcharge, hlengthlog, hlength, hClog, hηl,
    hinc, hκb, hGlog, hF₀, hRlog, le_abs_self CS, mul_le_mul_of_nonneg_right (show 12 * (ε : ℝ) ≤ δ by linarith) hbr.le]

end

end Kolmogorov.PointToSet
