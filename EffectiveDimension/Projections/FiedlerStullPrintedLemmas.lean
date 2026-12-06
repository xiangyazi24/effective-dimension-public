/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullPrintedRandom
import EffectiveDimension.Projections.FiedlerStullPrintedCovers
import EffectiveDimension.Projections.FiedlerStullAnalyticHalf
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Line.CompetingLines

/-!
# Lemmas 18 and 19 and the universality of the printed sets `D_0` and `D_s`

Fiedler--Stull, *Universal Sets for Projections* (arXiv:2411.16001v2).

* Lemma 18, as printed: the lower box dimension of `D_0` is zero, and for every countable
  sequence of oracles `A_i` some `e ∈ D_0` lies in every `D_0(A_i)`.
* Lemma 19: the lower box dimension of `D_s` is `s`; the second sentence holds as printed
  for `s = 1/K` and for general `s` with the deficit `⌊r_n/s⌋ - r_n` in condition (2)
  (the printed deficit `⌊(1-s)/s⌋ r_n` is refuted in `FiedlerStullPrintedCounterexample`).
* Theorems 21, 24 and 26, second sentences: `D_s` is universal for weakly regular sets, and
  `D_0` is universal for AD-regular sets and Bourgain universal for analytic sets.
-/

namespace Kolmogorov.PointToSet

open Classical MeasureTheory
open scoped ENNReal Computability

noncomputable section

/-- The oracle sequence `∅, A_0, A_1, …`. -/
private def plOracles (A : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | j + 1 => A j

/-- One angle in `ML`, random relative to every `A_i`, whose masked direction has retained-digit
complexity relative to every `A_i`. Fiedler--Stull, proofs of Lemmas 18 and 19. -/
theorem exists_fiedlerStullDirectionSet_member (u : ℕ → ℕ) (A : ℕ → Set ℕ) :
    ∃ θ : ℝ, FiedlerStullML ∅ θ ∧ (∀ i, FiedlerStullML (A i) θ) ∧
      (∀ i r : ℕ, fiedlerStullRetainedCount (fiedlerStullBlockErasure u) r ≤
        precisionComplexityNat (euclideanPresentation 2) (A i)
          (stullProjectionAngle (fiedlerStullMaskedAngle (fiedlerStullBlockErasure u) θ))
          (dyadicRadius r) + (10 + (i + 1))) := by
  obtain ⟨θ, hθ, hR, hT⟩ :=
    exists_fiedlerStull_maskedAngle_random (fiedlerStullBlockErasure u) (plOracles A)
  have h0 : 0 < θ := by linarith [hθ.1]
  have hπ : θ < Real.pi := by linarith [hθ.2, Real.pi_gt_three]
  exact ⟨θ, fiedlerStullML_of_deficiency h0 hπ (10 + 0) (fun r => hR 0 r),
    fun i => fiedlerStullML_of_deficiency h0 hπ (10 + (i + 1)) (fun r => hR (i + 1) r),
    fun i r => hT (i + 1) r⟩

theorem fiedlerStullSparseEnd_le_pow (n : ℕ) :
    fiedlerStullSparseEnd n ≤ 2 ^ fiedlerStullSparsePrecision n := by
  cases n with
  | zero => norm_num [fiedlerStullSparseEnd, fiedlerStullSparsePrecision]
  | succ n =>
    apply (fiedlerStullSparseEnd_le_square (n + 1)).trans
    apply fsSquare_le_pow
    have h := fiedlerStullSparsePrecision_strictMono.monotone (show 1 ≤ n + 1 by omega)
    have h₁ : fiedlerStullSparsePrecision 1 = 16 := by
      norm_num [fiedlerStullSparsePrecision]
    omega

/-- The printed conditions (1) and (2) for `D_0(A)` follow from a retained-digit bound. -/
theorem fiedlerStullD0Member_of_retained {A : Set ℕ} {e : PlanePoint} {c0 : ℕ}
    (h : ∀ r : ℕ, fiedlerStullRetainedCount (fiedlerStullBlockErasure fiedlerStullSparseEnd) r ≤
      precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) + c0) :
    FiedlerStullD0Member A e :=
  (fiedlerStull_windowMember_of_retained (U0 := 0)
    (fun k => by rw [zero_add]; exact fiedlerStullSparseEnd_le_pow k)
    fiedlerStullSparsePrecision_le_end A e c0 h).congr
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [fiedlerStullSparseEnd, fiedlerStullPrintedPrecision])
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [fiedlerStullSparseEnd, fiedlerStullPrintedPrecision, Nat.add_sub_cancel]
      push_cast
      ring)

/-- The printed conditions (1) and (2) of `D_0(A)` imply the sparse direction profile of the
library (the hypothesis of the projection estimates for `e ∈ D_0(A)`). -/
theorem FiedlerStullD0Member.profile {A : Set ℕ} {e : PlanePoint}
    (h : FiedlerStullD0Member A e) : FiedlerStullZeroDensityDirection A e := by
  obtain ⟨c, hc0, hn⟩ := h
  have hlog : ∀ b : ℕ, 0 < b → Real.logb 2 (b : ℝ) ≤ finiteFibreAllowance b := by
    intro b hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hb' (by linarith : (b : ℝ) ≤ b + 2)
    unfold finiteFibreAllowance finiteConditionedLog
    linarith
  refine ⟨c, hc0, fun n => ⟨fun r hr => ?_, fun r hlow hhigh => ?_⟩⟩
  · have h1 : (r : ℝ) - c * Real.logb 2 (fiedlerStullSparsePrecision n : ℝ) ≤
        finiteFibrePointCost A e r := (hn (n + 1) (by omega)).1 r hr
    have ha : 0 < fiedlerStullSparsePrecision n := by have := fsPrecision_ge n; omega
    have h2 := mul_le_mul_of_nonneg_left (hlog _ ha) hc0
    show 1 * (r : ℝ) - c * finiteFibreAllowance (fiedlerStullSparsePrecision n) ≤ _
    linarith
  · have h1 : (r : ℝ) - (((n + 1 : ℕ) : ℝ) - 1) * (fiedlerStullSparsePrecision n : ℝ) -
        c * Real.logb 2 (r : ℝ) ≤ finiteFibrePointCost A e r := (hn (n + 1) (by omega)).2 r hlow hhigh
    have hr : 0 < r := by
      have := fsPrecision_ge n
      have := fiedlerStullSparsePrecision_le_end n
      omega
    have h2 := mul_le_mul_of_nonneg_left (hlog r hr) hc0
    have hend : (fiedlerStullSparseEnd n : ℝ) = ((n : ℝ) + 1) * fiedlerStullSparsePrecision n := by
      unfold fiedlerStullSparseEnd
      push_cast
      ring
    have hcast : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    rw [hcast] at h1
    show 1 * (r : ℝ) - (fiedlerStullSparseEnd n : ℝ) - c * finiteFibreAllowance r ≤ _
    have ha0 : (0 : ℝ) ≤ fiedlerStullSparsePrecision n := Nat.cast_nonneg _
    rw [hend]
    nlinarith [h1, h2, ha0]

/-- Fiedler--Stull, **Lemma 18**, as printed. -/
theorem fiedlerStull_lemma18 :
    HasLowerBoxDimensionZero fiedlerStullD0 ∧ dimH fiedlerStullD0 = 0 ∧
      ∀ A : ℕ → Set ℕ, ∃ e ∈ fiedlerStullD0, ∀ i, FiedlerStullD0Member (A i) e := by
  refine ⟨fiedlerStullD0_lowerBox, ?_, fun A => ?_⟩
  · have h := dimH_le_of_hasLowerBoxDimensionAtMost fiedlerStullD0_lowerBox
    rw [ENNReal.ofReal_zero] at h
    exact le_antisymm h bot_le
  · obtain ⟨θ, hML, -, hT⟩ := exists_fiedlerStullDirectionSet_member fiedlerStullSparseEnd A
    exact ⟨_, ⟨θ, hML, rfl⟩, fun i => fiedlerStullD0Member_of_retained (hT i)⟩

/-- Every directions family `D_0` realizes the sparse profile against every oracle. -/
theorem fiedlerStullD0_profileFamily :
    FiedlerStullProfileFamily fiedlerStullD0 1 fiedlerStullSparsePrecision
      fiedlerStullSparseEnd := by
  intro A
  obtain ⟨θ, hML, -, hT⟩ := exists_fiedlerStullDirectionSet_member fiedlerStullSparseEnd
    (fun _ => A)
  refine ⟨_, ⟨θ, hML, rfl⟩, fsAngle_norm _, ?_⟩
  exact fiedlerStull_blockProfile_of_retained (U0 := 0)
    (fun k => by rw [zero_add]; exact fiedlerStullSparseEnd_le_pow k)
    fiedlerStullSparsePrecision_le_end A _ (10 + (0 + 1)) (hT 0)

/-- Fiedler--Stull, **Theorem 24**, second sentence: `D_0` is universal for AD-regular sets. -/
theorem fiedlerStullTheoremTwentyFour_printedSet (E : Set PlanePoint) (α C : ℝ)
    (hE : IsADRegular E α C) :
    ∃ e ∈ fiedlerStullD0, ‖e‖ = 1 ∧ dimH (projectionImage e E) = min (dimH E) 1 :=
  fiedlerStullTheoremTwentyFour_of_profile fiedlerStullD0 fiedlerStullD0_profileFamily E α C hE

/-- Fiedler--Stull, **Theorem 26**, second sentence: `D_0` is Bourgain universal for
analytic sets. -/
theorem fiedlerStullTheoremTwentySix_printedSet (E : Set PlanePoint) (hE : AnalyticSet E) :
    ∃ e ∈ fiedlerStullD0, ‖e‖ = 1 ∧ dimH E / 2 ≤ dimH (projectionImage e E) :=
  fiedlerStull_analyticHalfProjection_of_profile fiedlerStullD0 fiedlerStullD0_profileFamily
    E hE

/-! ### The sets `D_s` -/

theorem fiedlerStullDs_floor_le (s : ℝ) (n : ℕ) :
    ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊ ≤ ⌈1 / s⌉₊ * fiedlerStullSparsePrecision n := by
  apply Nat.floor_le_of_le
  have h1 : 1 / s ≤ (⌈1 / s⌉₊ : ℝ) := Nat.le_ceil _
  have h0 : (0 : ℝ) ≤ fiedlerStullSparsePrecision n := Nat.cast_nonneg _
  push_cast
  calc (fiedlerStullSparsePrecision n : ℝ) / s
      = (1 / s) * fiedlerStullSparsePrecision n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h0

theorem fiedlerStullDs_bound (s : ℝ) :
    ∃ U0 : ℕ, ∀ k, ⌊(fiedlerStullSparsePrecision k : ℝ) / s⌋₊ ≤
      U0 + 2 ^ fiedlerStullSparsePrecision k := by
  refine ⟨⌈1 / s⌉₊ * max 4 ⌈1 / s⌉₊, fun k => ?_⟩
  have h1 := fiedlerStullDs_floor_le s k
  by_cases h : max 4 ⌈1 / s⌉₊ ≤ fiedlerStullSparsePrecision k
  · have h4 : 4 ≤ fiedlerStullSparsePrecision k := (le_max_left _ _).trans h
    have hK : ⌈1 / s⌉₊ ≤ fiedlerStullSparsePrecision k := (le_max_right _ _).trans h
    have h2 := fsSquare_le_pow _ h4
    have h3 : ⌈1 / s⌉₊ * fiedlerStullSparsePrecision k ≤
        fiedlerStullSparsePrecision k ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ hK
    have hpow := Nat.two_pow_pos (fiedlerStullSparsePrecision k)
    omega
  · have h' : fiedlerStullSparsePrecision k ≤ max 4 ⌈1 / s⌉₊ := by omega
    have h3 : ⌈1 / s⌉₊ * fiedlerStullSparsePrecision k ≤ ⌈1 / s⌉₊ * max 4 ⌈1 / s⌉₊ :=
      Nat.mul_le_mul_left _ h'
    have hpow := Nat.two_pow_pos (fiedlerStullSparsePrecision k)
    omega

theorem fiedlerStullDs_family {s : ℝ} (A : ℕ → Set ℕ) :
    ∃ θ : ℝ, FiedlerStullML ∅ θ ∧ (∀ i, FiedlerStullML (A i) θ) ∧
      (∀ i r : ℕ, fiedlerStullRetainedCount (fiedlerStullBlockErasure
        (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊)) r ≤
        precisionComplexityNat (euclideanPresentation 2) (A i)
          (stullProjectionAngle (fiedlerStullMaskedAngle (fiedlerStullBlockErasure
            (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊)) θ))
          (dyadicRadius r) + (10 + (i + 1))) :=
  exists_fiedlerStullDirectionSet_member _ A

/-- The printed `D_s` realizes the sparse profile against every oracle. -/
theorem fiedlerStullDs_profileFamily {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    FiedlerStullProfileFamily (fiedlerStullDs s) 1 fiedlerStullSparsePrecision
      (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊) := by
  intro A
  obtain ⟨U0, hu⟩ := fiedlerStullDs_bound s
  obtain ⟨θ, hML, -, hT⟩ := fiedlerStullDs_family (fun _ => A)
  refine ⟨_, ⟨θ, hML, rfl⟩, fsAngle_norm _, ?_⟩
  exact fiedlerStull_blockProfile_of_retained (U0 := U0) hu
    (fiedlerStullDs_precision_le_floor hs hs1.le) A _ (10 + (0 + 1)) (hT 0)

/-- Fiedler--Stull, **Theorem 21**, second sentence: for `0 < s < 1` the printed set `D_s`
is universal for weakly regular sets. -/
theorem fiedlerStullTheoremTwentyOne_printedSet {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (E : Set PlanePoint) (hE : dimH E = metricPackingDimension E) :
    ∃ e ∈ fiedlerStullDs s, ‖e‖ = 1 ∧ dimH (projectionImage e E) = min (dimH E) 1 :=
  fiedlerStullTheoremTwentyOne_of_profile (fiedlerStullDs s) fiedlerStullSparsePrecision
    (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊) ⌈1 / s⌉₊
    fiedlerStullSparsePrecision_strictMono (by norm_num [fiedlerStullSparsePrecision])
    (fun n => fiedlerStullDs_floor_le s n) (fiedlerStullDs_profileFamily hs hs1) E hE

private theorem plChain {s ε r Ret K X c0 T : ℝ} (h1 : s * r - X ≤ Ret) (h2 : Ret ≤ K + c0)
    (h4 : X + c0 ≤ T) (h3 : T ≤ ε * r) : (s - ε) * r ≤ K := by
  linarith

/-- The Hausdorff dimension of `D_s` is at least `s`: against a Hausdorff oracle of `D_s` it
contains a direction of effective dimension at least `s`. -/
theorem fiedlerStullDs_dimH_ge {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal s ≤ dimH (fiedlerStullDs s) := by
  obtain ⟨B, hB⟩ := hausdorffAchievingOracle (euclideanPresentation 2) (fiedlerStullDs s)
  obtain ⟨U0, hu⟩ := fiedlerStullDs_bound s
  obtain ⟨θ, hML, -, hT⟩ := fiedlerStullDs_family (fun _ => B)
  have he : stullProjectionAngle (fiedlerStullMaskedAngle (fiedlerStullBlockErasure
      (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊)) θ) ∈ fiedlerStullDs s :=
    ⟨θ, hML, rfl⟩
  have hus : ∀ k, s * ((⌊(fiedlerStullSparsePrecision k : ℝ) / s⌋₊ : ℕ) : ℝ) ≤
      fiedlerStullSparsePrecision k := by
    intro k
    have h := Nat.floor_le (show 0 ≤ (fiedlerStullSparsePrecision k : ℝ) / s by positivity)
    calc s * _ ≤ s * ((fiedlerStullSparsePrecision k : ℝ) / s) :=
          mul_le_mul_of_nonneg_left h hs.le
      _ = _ := by field_simp
  have hdim : ENNReal.ofReal s ≤ (staticPointDimensions (euclideanPresentation 2) B
      (stullProjectionAngle (fiedlerStullMaskedAngle (fiedlerStullBlockErasure
        (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊)) θ))).1 := by
    apply pinnedDyadicLowerDimension_of_eventual
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound
      ((U0 : ℝ) + 1 + ((10 + (0 + 1) : ℕ) : ℝ)) ε hε
    refine ⟨R, fun r hr => ?_⟩
    have h1 := fiedlerStull_retained_slope hs hs1.le hu hus
      (fiedlerStullDs_precision_le_floor hs hs1.le) r
    have h2 : (fiedlerStullRetainedCount (fiedlerStullBlockErasure
        (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊)) r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B
          (stullProjectionAngle (fiedlerStullMaskedAngle (fiedlerStullBlockErasure
            (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊)) θ))
          (dyadicRadius r) : ℝ) + ((10 + (0 + 1) : ℕ) : ℝ) := by
      exact_mod_cast hT 0 r
    have h3 := hR r hr
    have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hU0 : (0 : ℝ) ≤ U0 := Nat.cast_nonneg U0
    have hc0 : (0 : ℝ) ≤ ((10 + (0 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : ((U0 : ℝ) + 1) * finiteFibreAllowance r + ((10 + (0 + 1) : ℕ) : ℝ) ≤
        ((U0 : ℝ) + 1 + ((10 + (0 + 1) : ℕ) : ℝ)) * Real.logb 2 ((r : ℝ) + 2) +
          ((U0 : ℝ) + 1 + ((10 + (0 + 1) : ℕ) : ℝ)) := by
      unfold finiteFibreAllowance finiteConditionedLog
      nlinarith [mul_nonneg hc0 hlog]
    exact plChain h1 h2 h4 h3
  exact hdim.trans ((le_iSup₂ (f := fun x _ =>
    (staticPointDimensions (euclideanPresentation 2) B x).1) _ he).trans hB)

/-- Fiedler--Stull, **Lemma 19**, first sentence: the lower box dimension of `D_s` is `s`,
and so is its Hausdorff dimension. -/
theorem fiedlerStullDs_lowerBox {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    HasLowerBoxDimension (fiedlerStullDs s) s ∧ dimH (fiedlerStullDs s) = ENNReal.ofReal s :=
  ⟨hasLowerBoxDimension_of_le_dimH hs (fiedlerStullDs_lowerBox_atMost hs hs1)
      (fiedlerStullDs_dimH_ge hs hs1),
    le_antisymm (dimH_le_of_hasLowerBoxDimensionAtMost (fiedlerStullDs_lowerBox_atMost hs hs1))
      (fiedlerStullDs_dimH_ge hs hs1)⟩

/-- Fiedler--Stull, **Lemma 19**, repaired: the lower box dimension of `D_s` is `s`, and for
every countable sequence of oracles some `e ∈ D_s` satisfies the printed condition (1) and
condition (2) with the deficit `⌊r_n/s⌋ - r_n` of the erased block, for every `A_i`. -/
theorem fiedlerStull_lemma19_repaired {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    HasLowerBoxDimension (fiedlerStullDs s) s ∧
      ∀ A : ℕ → Set ℕ, ∃ e ∈ fiedlerStullDs s, ∀ i, FiedlerStullDsMemberRepaired s (A i) e := by
  refine ⟨(fiedlerStullDs_lowerBox hs hs1).1, fun A => ?_⟩
  obtain ⟨U0, hu⟩ := fiedlerStullDs_bound s
  obtain ⟨θ, hML, -, hT⟩ := fiedlerStullDs_family A
  refine ⟨_, ⟨θ, hML, rfl⟩, fun i => ?_⟩
  exact (fiedlerStull_windowMember_of_retained (U0 := U0) hu
    (fiedlerStullDs_precision_le_floor hs hs1.le) (A i) _ (10 + (i + 1)) (hT i)).congr
    (fun n _ => rfl) (fun n _ => rfl)

/-- Fiedler--Stull, **Lemma 19**, second sentence, as printed, for `s = 1/K`. -/
theorem fiedlerStull_lemma19_reciprocal {K : ℕ} (hK : 2 ≤ K) (A : ℕ → Set ℕ) :
    ∃ e ∈ fiedlerStullDs (1 / (K : ℝ)), ∀ i, FiedlerStullDsMember (1 / (K : ℝ)) (A i) e := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : 0 < 1 / (K : ℝ) := by positivity
  have hs1 : 1 / (K : ℝ) < 1 := by
    rw [div_lt_one hKpos]
    linarith
  obtain ⟨e, he, hmem⟩ := (fiedlerStull_lemma19_repaired hs hs1).2 A
  refine ⟨e, he, fun i => (hmem i).congr (fun n _ => rfl) (fun n hn => ?_)⟩
  have h1K : 1 ≤ K := by omega
  have hdef : (1 - 1 / (K : ℝ)) / (1 / (K : ℝ)) = ((K - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h1K, Nat.cast_one]
    field_simp
  have hfl : ⌊(fiedlerStullPrintedPrecision n : ℝ) / (1 / (K : ℝ))⌋₊ =
      K * fiedlerStullPrintedPrecision n := by
    have : (fiedlerStullPrintedPrecision n : ℝ) / (1 / (K : ℝ)) =
        ((K * fiedlerStullPrintedPrecision n : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [this, Nat.floor_natCast]
  rw [hfl, hdef, Nat.floor_natCast]
  rw [Nat.cast_sub h1K]
  push_cast
  ring

end

end Kolmogorov.PointToSet
