/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullPrintedSets

/-!
# Random angles with masked directions of high complexity

Fiedler--Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Lemmas 18 and 19:
for every countable family of oracles `A_j` and every erased set `M` of bit positions there
is one angle `θ` such that `θ` is random relative to every `A_j` (`K^{A_j}_r(θ) ≥ r - c_j`),
and the direction `(cos d_θ, sin d_θ)` of the masked angle `d_θ` has retained-digit
complexity relative to every `A_j`, with constants `10 + j`.

The angle is found by a Kraft estimate: the angles for which some `A_j`-description is
too short, for the real line or for the splitting relation of the masked direction, form
a set of small measure.
-/

namespace Kolmogorov.PointToSet

open Classical MeasureTheory
open scoped ENNReal Computability

noncomputable section

private theorem plBinarySummable (w : ℕ → Bool) :
    Summable (fun i : ℕ => (if w i then (1 : ℝ) else 0) / 2 ^ (i + 1)) := by
  let d : ℕ → Fin 2 := fun i => if w i then 1 else 0
  have h : (fun i : ℕ => (if w i then (1 : ℝ) else 0) / 2 ^ (i + 1)) =
      Real.ofDigitsTerm d := by
    funext i
    cases hw : w i <;> simp [d, Real.ofDigitsTerm, hw, div_eq_mul_inv]
  rw [h]
  exact Real.summable_ofDigitsTerm

/-- Splitting `θ ∈ [0,1)` into its masked angle and the erased digits.
Fiedler--Stull, Lemma 18. -/
theorem fiedlerStull_maskedAngle_split (M : Set ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    fiedlerStullMaskedAngle M θ ∈ binaryImage Mᶜ ∧
      ∃ v ∈ binaryImage M, θ = fiedlerStullMaskedAngle M θ + v := by
  have hfl : ⌊θ⌋ = 0 := Int.floor_eq_zero_iff.mpr hθ
  let u := signedBinaryBit θ
  let w : ℕ → Bool := fun i => if i ∈ M then false else u i
  let v : ℕ → Bool := fun i => if i ∈ M then u i else false
  have hang : fiedlerStullMaskedAngle M θ = binaryReal w := by
    unfold fiedlerStullMaskedAngle
    rw [hfl, Int.cast_zero, zero_add]
  rw [hang]
  refine ⟨⟨u, ?_⟩, binaryReal v, ⟨u, rfl⟩, ?_⟩
  · apply congrArg binaryReal
    funext i
    by_cases hi : i ∈ M <;> simp [w, u, hi]
  · calc
      θ = binaryReal u := (binaryReal_signedBinaryBit θ hθ.1 hθ.2).symm
      _ = binaryReal w + binaryReal v := by
        unfold binaryReal
        rw [← (plBinarySummable w).tsum_add (plBinarySummable v)]
        apply tsum_congr
        intro i
        by_cases hi : i ∈ M <;> simp [w, v, u, hi]

private theorem plKraftBall {A : Set ℕ} (F : ℕ → Set ℝ) (C : ℝ≥0∞)
    (hF : ∀ i, (volume : Measure ℝ) (F i) ≤ C * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i) :
    (volume : Measure ℝ) (⋃ i, F i) ≤ C := by
  calc
    _ ≤ ∑' i, (volume : Measure ℝ) (F i) := measure_iUnion_le _
    _ ≤ ∑' i, C * (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := ENNReal.tsum_le_tsum hF
    _ = C * ∑' i, (2 : ℝ≥0∞)⁻¹ ^ oracleNatComplexity A i := ENNReal.tsum_mul_left
    _ ≤ C * 1 := by gcongr; exact oracle_kraft A
    _ = C := mul_one _

private theorem plBall_volume (n : ℕ) (x : ℝ) :
    (volume : Measure ℝ) (Metric.ball x (dyadicRadius n)) = 2 * (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [Real.volume_ball]
  unfold dyadicRadius
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num only [ENNReal.ofReal_ofNat]

/-- One angle in `[1/2, 3/4)` that is random relative to every oracle of a countable family,
whose masked direction has retained-digit complexity relative to every oracle of the family.
Fiedler--Stull, Lemmas 18 and 19. -/
theorem exists_fiedlerStull_maskedAngle_random (M : Set ℕ) (A : ℕ → Set ℕ) :
    ∃ θ : ℝ, θ ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) ∧
      (∀ j r : ℕ, r ≤ precisionComplexityNat realPresentation (A j) θ (dyadicRadius r) +
        (10 + j)) ∧
      (∀ j r : ℕ, fiedlerStullRetainedCount M r ≤
        precisionComplexityNat (euclideanPresentation 2) (A j)
          (stullProjectionAngle (fiedlerStullMaskedAngle M θ)) (dyadicRadius r) + (10 + j)) := by
  let P := euclideanPresentation 2
  let k (j i : ℕ) := oracleNatComplexity (A j) i
  let U (j i : ℕ) : Set ℝ :=
    if h : ∃ r : ℕ, k j i + (10 + j) ≤ fiedlerStullRetainedCount M r then
      fiedlerStullSplitBall M (P.ι i) (Nat.find h)
    else ∅
  let V (j i : ℕ) : Set ℝ := Metric.ball (realPresentation.ι i) (dyadicRadius (k j i + (10 + j)))
  let ρ (j : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (10 + j)
  have hU (j i : ℕ) :
      (volume : Measure ℝ) (U j i) ≤ 17 * ρ j * (2 : ℝ≥0∞)⁻¹ ^ k j i := by
    dsimp only [U]
    split_ifs with hi
    · have hp : (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M (Nat.find hi) ≤
          (2 : ℝ≥0∞)⁻¹ ^ (k j i + (10 + j)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.find_spec hi)
      calc
        _ ≤ 17 * (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M (Nat.find hi) :=
          fiedlerStull_splitBall_volume_le M _ _
        _ ≤ 17 * (2 : ℝ≥0∞)⁻¹ ^ (k j i + (10 + j)) := by gcongr
        _ = 17 * ρ j * (2 : ℝ≥0∞)⁻¹ ^ k j i := by
          dsimp only [ρ]
          rw [pow_add (2 : ℝ≥0∞)⁻¹ (k j i) (10 + j)]
          ring
    · simp
  have hV (j i : ℕ) :
      (volume : Measure ℝ) (V j i) ≤ 2 * ρ j * (2 : ℝ≥0∞)⁻¹ ^ k j i := by
    dsimp only [V]
    rw [plBall_volume]
    dsimp only [ρ]
    rw [pow_add (2 : ℝ≥0∞)⁻¹ (k j i) (10 + j)]
    exact le_of_eq (by ring)
  have hW (j : ℕ) : (volume : Measure ℝ) (⋃ i, U j i) ≤ 17 * ρ j :=
    plKraftBall (A := A j) (U j) (17 * ρ j) (hU j)
  have hX (j : ℕ) : (volume : Measure ℝ) (⋃ i, V j i) ≤ 2 * ρ j :=
    plKraftBall (A := A j) (V j) (2 * ρ j) (hV j)
  have hall : (volume : Measure ℝ) (⋃ j, ((⋃ i, U j i) ∪ (⋃ i, V j i))) ≤
      38 * (2 : ℝ≥0∞)⁻¹ ^ 10 := by
    calc
      _ ≤ ∑' j, (volume : Measure ℝ) ((⋃ i, U j i) ∪ (⋃ i, V j i)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, 19 * ((2 : ℝ≥0∞)⁻¹ ^ 10 * (2 : ℝ≥0∞)⁻¹ ^ j) :=
        ENNReal.tsum_le_tsum fun j => by
          calc
            _ ≤ (volume : Measure ℝ) (⋃ i, U j i) + (volume : Measure ℝ) (⋃ i, V j i) :=
              measure_union_le _ _
            _ ≤ 17 * ρ j + 2 * ρ j := add_le_add (hW j) (hX j)
            _ = 19 * ((2 : ℝ≥0∞)⁻¹ ^ 10 * (2 : ℝ≥0∞)⁻¹ ^ j) := by
              dsimp only [ρ]
              rw [pow_add (2 : ℝ≥0∞)⁻¹ 10 j]
              ring
      _ = 38 * (2 : ℝ≥0∞)⁻¹ ^ 10 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.one_sub_inv_two, inv_inv]
        ring
  have hsmall : (38 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 10 < (1 / 4 : ℝ≥0∞) := by
    have hρ : (2 : ℝ≥0∞)⁻¹ ^ 10 = (1024 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.inv_pow]
      norm_num
    rw [hρ, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have hq : (1 / 4 : ℝ≥0∞) * 1024 = 256 := by
      rw [show (1024 : ℝ≥0∞) = 4 * 256 by norm_num, ← mul_assoc,
        ENNReal.div_mul_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)]
      norm_num
    rw [hq]
    norm_num
  have hproper : ¬ Set.Ico (1 / 2 : ℝ) (3 / 4) ⊆ ⋃ j, ((⋃ i, U j i) ∪ (⋃ i, V j i)) := by
    intro hsub
    have hvol : (volume : Measure ℝ) (Set.Ico (1 / 2 : ℝ) (3 / 4)) = 1 / 4 := by
      rw [Real.volume_Ico, show (3 / 4 : ℝ) - 1 / 2 = (4 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat, one_div]
    have h := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans hall
    rw [hvol] at h
    exact (not_lt_of_ge h) hsmall
  obtain ⟨θ, hθ, havoid⟩ := Set.not_subset.mp hproper
  have hθ01 : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨hφ, v, hv, hsplit⟩ := fiedlerStull_maskedAngle_split M hθ01
  refine ⟨θ, hθ, ?_, ?_⟩
  · intro j r
    obtain ⟨i, hi, hki⟩ := staticPointDimensions_attained realPresentation (A j) θ
      (dyadicRadius r) (dyadicRadius_pos r)
    have hcost : precisionComplexityNat realPresentation (A j) θ (dyadicRadius r) =
        oracleNatComplexity (A j) i := by
      unfold precisionComplexityNat
      rw [hki, ENat.toNat_natCast]
    rw [hcost]
    by_contra! hbad
    have hmem : θ ∈ V j i := by
      apply Metric.mem_ball.mpr
      rw [dist_comm]
      exact hi.trans_le (dyadicRadius_antitone (show k j i + (10 + j) ≤ r by
        change oracleNatComplexity (A j) i + (10 + j) ≤ r
        omega))
    exact havoid (Set.mem_iUnion.mpr ⟨j, Or.inr (Set.mem_iUnion.mpr ⟨i, hmem⟩)⟩)
  · intro j r
    obtain ⟨i, hi, hki⟩ := staticPointDimensions_attained P (A j)
      (stullProjectionAngle (fiedlerStullMaskedAngle M θ)) (dyadicRadius r) (dyadicRadius_pos r)
    have hcost : precisionComplexityNat P (A j)
        (stullProjectionAngle (fiedlerStullMaskedAngle M θ)) (dyadicRadius r) = k j i := by
      unfold precisionComplexityNat
      rw [hki, ENat.toNat_natCast]
    rw [hcost]
    by_contra! hbad
    have hcond : k j i + (10 + j) ≤ fiedlerStullRetainedCount M r := hbad.le
    have hex : ∃ s : ℕ, k j i + (10 + j) ≤ fiedlerStullRetainedCount M s := ⟨r, hcond⟩
    have hmin : Nat.find hex ≤ r := Nat.find_le hcond
    have hmem : θ ∈ U j i := by
      dsimp only [U]
      rw [dite_eq_left hex]
      exact ⟨_, hφ, v, hv, hsplit, by
        rw [dist_comm]
        exact hi.trans_le (dyadicRadius_antitone hmin)⟩
    exact havoid (Set.mem_iUnion.mpr ⟨j, Or.inl (Set.mem_iUnion.mpr ⟨i, hmem⟩)⟩)

/-- A uniform deficiency bound for `K^A_r(θ)` gives the printed set `ML` relative to `A`:
the printed inequality for `r = 0, 1` holds because `K^A_1(θ) ≥ 1`. -/
theorem fiedlerStullML_of_deficiency {A : Set ℕ} {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi)
    (c : ℕ) (h : ∀ r : ℕ, r ≤ precisionComplexityNat realPresentation A θ (dyadicRadius r) + c) :
    FiedlerStullML A θ := by
  refine ⟨h0, hπ, (c : ℝ), Nat.cast_nonneg c, fun r => ?_⟩
  by_cases hr1 : r = 0
  · subst hr1
    simp
  by_cases hr2 : r = 1
  · subst hr2
    obtain ⟨i, -, hi⟩ := staticPointDimensions_attained realPresentation A θ
      (dyadicRadius 1) (dyadicRadius_pos 1)
    have hk : precisionComplexityNat realPresentation A θ (dyadicRadius 1) =
        oracleNatComplexity A i := by
      unfold precisionComplexityNat
      rw [hi, ENat.toNat_natCast]
    rw [hk]
    norm_num
    exact_mod_cast lsT9_complexity_pos A i
  have hr : 2 ≤ r := by omega
  have hlog : 1 ≤ Real.logb 2 (r : ℝ) := by
    have hpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    simpa using (by exact_mod_cast hr : (2 : ℝ) ≤ r)
  have hk : (r : ℝ) ≤ (precisionComplexityNat realPresentation A θ (dyadicRadius r) : ℝ) + c := by
    exact_mod_cast h r
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hlog)]

end

end Kolmogorov.PointToSet
