/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullPropositionFour
import EffectiveDimension.Projections.FiedlerStullPropositionSix

/-!
# Fiedler–Stull: direction sets of dimension exactly `ε`

Fiedler and Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), state Theorem 3/21,
Proposition 4(2) and Proposition 6 with direction sets of lower box (respectively Hausdorff)
dimension *equal* to `ε`. The block constructions give only "at most `ε`". This file pads the
direction sets with a set on the unit circle of dimension exactly `ε`:

* `fiedlerStullPadding ε`: angles whose binary parameter digits live on the Beatty set of
  density `ε`. It has Hausdorff dimension at least `ε` (point-to-set principle against the
  masked-direction lower bound) and covers by `2 · 2^(ε n)` balls of radius `2⁻ⁿ` at every
  scale.
* `dimH_le_of_hasLowerBoxDimensionAtMost`: lower box dimension at most `ε` bounds the
  Hausdorff dimension by `ε`.
* `HasLowerBoxDimension D ε`: at most `ε` and not at most any `δ < ε`.

For Proposition 4(2) the padding itself would raise the packing dimension, so a countable dense
subset of it is used instead: packing dimension `0`, closure containing the padding.

Main results: `fiedlerStullTheoremTwentyOne_exact`, `fiedlerStullPropositionSix_exact`,
`fiedlerStullPropositionFour_weaklyRegular_exact`, each for `0 < ε ≤ 1`.
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open Classical
open scoped ENNReal NNReal Topology Computability

noncomputable section

/-- Lower box dimension exactly `ε`, in the dyadic open-ball formulation. -/
def HasLowerBoxDimension (D : Set PlanePoint) (ε : ℝ) : Prop :=
  HasLowerBoxDimensionAtMost D ε ∧ ∀ δ < ε, ¬ HasLowerBoxDimensionAtMost D δ

theorem fsPad_zpow_eq (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ)⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-! ### Lower box dimension and Hausdorff dimension -/

/-- Lower box dimension at most `ε` bounds Hausdorff dimension by `ε`. -/
theorem dimH_le_of_hasLowerBoxDimensionAtMost {D : Set PlanePoint} {ε : ℝ}
    (h : HasLowerBoxDimensionAtMost D ε) : dimH D ≤ ENNReal.ofReal ε := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  by_cases hct : c = ⊤
  · rw [hct]; exact le_top
  set d : ℝ≥0 := c.toNNReal
  have hdc : (d : ℝ≥0∞) = c := ENNReal.coe_toNNReal hct
  have hεd : ε < (d : ℝ) := by
    by_contra hle
    push Not at hle
    have h1 := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_coe_nnreal, hdc] at h1
    exact (not_le_of_gt hc) h1
  rw [← hdc]
  choose n hn S hS hD using h d hεd
  let ρ : ℕ → ℝ := fun N => (2 : ℝ)⁻¹ ^ n N
  have hρpos : ∀ N, 0 < ρ N := fun N => by positivity
  let t : ∀ N : ℕ, (S N) → Set PlanePoint := fun N x => Metric.ball (x : PlanePoint) (ρ N)
  have hr : Tendsto (fun N => ENNReal.ofReal (2 * ρ N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => (2 : ℝ)⁻¹ ^ n N) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop_mono hn tendsto_id)
    have h2 := h1.const_mul 2
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3
  have hdiam : ∀ N (x : S N), Metric.ediam (t N x) ≤ ENNReal.ofReal (2 * ρ N) := by
    intro N x
    refine Metric.ediam_le fun y hy z hz => ?_
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have htri := dist_triangle_right y z (x : PlanePoint)
    have hy' : dist y x < ρ N := hy
    have hz' : dist z x < ρ N := hz
    linarith
  have hsum : ∀ N, (∑ x : S N, Metric.ediam (t N x) ^ (d : ℝ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ)) := by
    intro N
    have hρ' : 2 * ρ N = (2 : ℝ) ^ ((1 : ℝ) - n N) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
      simp [ρ, div_eq_mul_inv, inv_pow]
    calc (∑ x : S N, Metric.ediam (t N x) ^ (d : ℝ))
        ≤ ∑ _x : S N, ENNReal.ofReal (2 * ρ N) ^ (d : ℝ) :=
          Finset.sum_le_sum fun x _ => ENNReal.rpow_le_rpow (hdiam N x) (NNReal.coe_nonneg d)
      _ = ((S N).card : ℝ≥0∞) * ENNReal.ofReal (2 * ρ N) ^ (d : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S N).card * (2 * ρ N) ^ (d : ℝ)) := by
          rw [ENNReal.ofReal_mul (p := ((S N).card : ℝ)) (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (x := 2 * ρ N) (by positivity) (NNReal.coe_nonneg d)]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hρ', ← Real.rpow_mul (by norm_num)]
          calc ((S N).card : ℝ) * (2 : ℝ) ^ ((1 - (n N : ℝ)) * (d : ℝ))
              ≤ (2 : ℝ) ^ ((d : ℝ) * n N) * 2 ^ ((1 - (n N : ℝ)) * (d : ℝ)) :=
                mul_le_mul_of_nonneg_right (hS N) (by positivity)
            _ = (2 : ℝ) ^ (d : ℝ) := by
                rw [← Real.rpow_add (by norm_num)]
                congr 1
                ring
  have hH := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) D (l := atTop)
    (fun N => ENNReal.ofReal (2 * ρ N)) hr t
    (Eventually.of_forall fun N x => hdiam N x) (Eventually.of_forall fun N => by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hD N hy)
      refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      show y ∈ Metric.ball x ((2 : ℝ)⁻¹ ^ n N)
      rw [← fsPad_zpow_eq]
      exact hyx)
  have hlim : liminf (fun N => ∑ x : S N, Metric.ediam (t N x) ^ (d : ℝ)) atTop ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ)) := by
    refine (liminf_le_liminf (Eventually.of_forall hsum)).trans ?_
    rw [liminf_const]
  exact dimH_le_of_hausdorffMeasure_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hH.trans hlim))

/-- A set of lower box dimension at most `ε` and Hausdorff dimension at least `ε` has lower box
dimension exactly `ε`. -/
theorem hasLowerBoxDimension_of_le_dimH {D : Set PlanePoint} {ε : ℝ} (hε : 0 < ε)
    (h : HasLowerBoxDimensionAtMost D ε) (hdim : ENNReal.ofReal ε ≤ dimH D) :
    HasLowerBoxDimension D ε := by
  refine ⟨h, fun δ hδ hD => ?_⟩
  have h1 := hdim.trans (dimH_le_of_hasLowerBoxDimensionAtMost hD)
  have h2 : ENNReal.ofReal δ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hδ
  exact (not_le_of_gt h2) h1

/-- Adding a set with `C · 2^(ε n)` covers at every scale keeps lower box dimension `≤ ε`. -/
theorem HasLowerBoxDimensionAtMost.union_of_covers {D P : Set PlanePoint} {ε C : ℝ}
    (hD : HasLowerBoxDimensionAtMost D ε) (hC : 0 ≤ C)
    (hP : ∀ n : ℕ, ∃ S : Finset PlanePoint, (S.card : ℝ) ≤ C * (2 : ℝ) ^ (ε * (n : ℝ)) ∧
      P ⊆ ⋃ x ∈ S, Metric.ball x ((2 : ℝ) ^ (-(n : ℤ)))) :
    HasLowerBoxDimensionAtMost (D ∪ P) ε := by
  intro δ hδ N
  set δ' := (ε + δ) / 2 with hδ'def
  have hεδ' : ε < δ' := by rw [hδ'def]; linarith
  have hδ'δ : δ' < δ := by rw [hδ'def]; linarith
  have hgap0 : 0 < δ - δ' := sub_pos.mpr hδ'δ
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.logb 2 (1 + C) / (δ - δ'))
  obtain ⟨n, hn, S₁, hS₁, hD₁⟩ := hD δ' hεδ' (max N N₁)
  obtain ⟨S₂, hS₂, hP₂⟩ := hP n
  refine ⟨n, le_of_max_le_left hn, S₁ ∪ S₂, ?_, ?_⟩
  · have hcard : ((S₁ ∪ S₂).card : ℝ) ≤ S₁.card + S₂.card := by
      exact_mod_cast Finset.card_union_le _ _
    have hnR : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hεn : (2 : ℝ) ^ (ε * (n : ℝ)) ≤ 2 ^ (δ' * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hεδ'.le (Nat.cast_nonneg n))
    have hgap : 1 + C ≤ (2 : ℝ) ^ ((δ - δ') * (n : ℝ)) := by
      have hlog : Real.logb 2 (1 + C) ≤ (δ - δ') * (n : ℝ) := by
        have h1 := (div_lt_iff₀ hgap0).mp hN₁
        have h2 := mul_le_mul_of_nonneg_right hnR hgap0.le
        nlinarith
      calc 1 + C = (2 : ℝ) ^ (Real.logb 2 (1 + C)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    have hsplit : (2 : ℝ) ^ (δ * (n : ℝ)) =
        2 ^ ((δ - δ') * (n : ℝ)) * 2 ^ (δ' * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hpos : 0 < (2 : ℝ) ^ (δ' * (n : ℝ)) := by positivity
    calc ((S₁ ∪ S₂).card : ℝ) ≤ S₁.card + S₂.card := hcard
      _ ≤ 2 ^ (δ' * (n : ℝ)) + C * 2 ^ (δ' * (n : ℝ)) :=
          add_le_add hS₁ (hS₂.trans (mul_le_mul_of_nonneg_left hεn hC))
      _ = (1 + C) * 2 ^ (δ' * (n : ℝ)) := by ring
      _ ≤ 2 ^ ((δ - δ') * (n : ℝ)) * 2 ^ (δ' * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hgap hpos.le
      _ = _ := hsplit.symm
  · rintro y (hy | hy)
    · obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hD₁ hy)
      exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_union_left _ hx, hyx⟩
    · obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hP₂ hy)
      exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_union_right _ hx, hyx⟩

/-- Lower box dimension at most `ε` passes to the closure. -/
theorem HasLowerBoxDimensionAtMost.closure {D : Set PlanePoint} {ε : ℝ}
    (h : HasLowerBoxDimensionAtMost D ε) : HasLowerBoxDimensionAtMost (closure D) ε := by
  intro δ hδ N
  set δ' := (ε + δ) / 2 with hδ'def
  have hεδ' : ε < δ' := by rw [hδ'def]; linarith
  have hδ'δ : δ' < δ := by rw [hδ'def]; linarith
  have hgap0 : 0 < δ - δ' := sub_pos.mpr hδ'δ
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|δ'| / (δ - δ'))
  obtain ⟨n, hn, S, hS, hcov⟩ := h δ' hεδ' (max N N₁ + 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨m, by omega, S, ?_, ?_⟩
  · refine hS.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hmR : (N₁ : ℝ) ≤ m := by exact_mod_cast (show N₁ ≤ m by omega)
    have h1 := (div_lt_iff₀ hgap0).mp hN₁
    have h2 := mul_le_mul_of_nonneg_right hmR hgap0.le
    have h3 := le_abs_self δ'
    push_cast
    nlinarith
  · have hclosed : IsClosed (⋃ x ∈ S, Metric.closedBall x ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) :=
      isClosed_biUnion_finset fun x _ => Metric.isClosed_closedBall
    refine (closure_minimal (hcov.trans ?_) hclosed).trans ?_
    · exact Set.iUnion₂_mono fun x _ => Metric.ball_subset_closedBall
    · refine Set.iUnion₂_mono fun x _ => Metric.closedBall_subset_ball ?_
      exact zpow_lt_zpow_right₀ one_lt_two (by push_cast; omega)

/-! ### The padding set -/

/-- Angles whose parameter digits are supported on the Beatty set of density `ε`. -/
def fiedlerStullPadding (ε : ℝ) : Set PlanePoint := fiedlerStullThinDirections ε ∅

theorem fiedlerStullPadding_unit (ε : ℝ) : ∀ e ∈ fiedlerStullPadding ε, ‖e‖ = 1 :=
  fiedlerStullThinDirections_unit ε ∅

/-- Open-ball covers of a thinned family: `2 ^ (s (n + 1))` balls of radius `2⁻ⁿ`. -/
theorem fiedlerStullThinDirections_ballCover (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : Set ℕ) (n : ℕ) :
    ∃ S : Finset PlanePoint, (S.card : ℝ) ≤ (2 : ℝ) ^ (s * ((n + 1 : ℕ) : ℝ)) ∧
      fiedlerStullThinDirections s M ⊆ ⋃ x ∈ S, Metric.ball x ((2 : ℝ) ^ (-(n : ℤ))) := by
  obtain ⟨L, hL, W, hW, hcover, _hdiam⟩ :=
    binaryImage_level_cover (fiedlerStullThinMask s M)ᶜ (n + 1)
  have hL' : L ≤ 2 ^ ((Finset.range (n + 1)).filter
      (fun i => i ∈ (fiedlerStullThinMask s M)ᶜ)).card := by
    convert hL using 3
    ext i
    simp
  choose d hd using hW
  let S : Finset PlanePoint :=
    Finset.univ.image (fun j : Fin L => stullProjectionAngle (d j))
  have hcard : S.card ≤ L := by
    calc S.card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
      _ = L := by simp
  have hret := fiedlerStullThinMask_retained_le s hs0 hs1 M (n + 1)
  refine ⟨S, ?_, ?_⟩
  · have h1 : (S.card : ℝ) ≤ (2 : ℝ) ^
        ((Finset.range (n + 1)).filter (fun i => i ∈ (fiedlerStullThinMask s M)ᶜ)).card := by
      exact_mod_cast hcard.trans hL'
    refine h1.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hret
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover ht)
    rw [hd j] at hj
    have hdist : dist t (d j) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
      linarith only [hj.2]
    have hlt : (2 : ℝ)⁻¹ ^ (n + 1) < (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [fsPad_zpow_eq]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
    refine Set.mem_iUnion₂.mpr ⟨stullProjectionAngle (d j),
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Metric.mem_ball]
    exact (fsAngle_forward t (d j)).trans_lt (hdist.trans_lt hlt)

/-- The padding covers by `2 · 2^(ε n)` balls of radius `2⁻ⁿ` at every scale. -/
theorem fiedlerStullPadding_covers (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ∃ S : Finset PlanePoint, (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ (ε * (n : ℝ)) ∧
      fiedlerStullPadding ε ⊆ ⋃ x ∈ S, Metric.ball x ((2 : ℝ) ^ (-(n : ℤ))) := by
  obtain ⟨S, hS, hcov⟩ := fiedlerStullThinDirections_ballCover ε hε0 hε1 ∅ n
  refine ⟨S, hS.trans ?_, hcov⟩
  have hsplit : (2 : ℝ) ^ (ε * ((n + 1 : ℕ) : ℝ)) = 2 ^ ε * 2 ^ (ε * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (2 : ℝ) ^ ε ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
    _ = 2 := Real.rpow_one 2

/-- The padding has Hausdorff dimension at least `ε`. -/
theorem fiedlerStullPadding_dimH_ge (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal ε ≤ dimH (fiedlerStullPadding ε) := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle (euclideanPresentation 2) (fiedlerStullPadding ε)
  obtain ⟨e, he, -, hlow⟩ := exists_fiedlerStull_thinDirection ε hε0 hε1 ∅ A
  refine le_trans ?_ ((le_iSup₂ (f := fun z _ =>
    (staticPointDimensions (euclideanPresentation 2) A z).1) e he).trans hA)
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨b, hb0, hcb, hbε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  have hbε' : b < ε := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0).mp hbε
  refine hcb.le.trans ?_
  apply projectionScale_lower_dimension (euclideanPresentation 2) A e (C := 0) (D := 6) hbε'
  refine Eventually.of_forall fun r => ?_
  have h := hlow r
  have h0 : fiedlerStullErasedCount ∅ r = 0 := by simp [fiedlerStullErasedCount]
  rw [h0] at h
  change _ ≤ (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) : ℝ) at h
  push_cast at h
  linarith

/-- The padding has lower box dimension at most `ε`. -/
theorem fiedlerStullPadding_lowerBox (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    HasLowerBoxDimensionAtMost (fiedlerStullPadding ε) ε := by
  intro δ hδ N
  obtain ⟨S, hS, hcov⟩ := fiedlerStullPadding_covers ε hε0 hε1 N
  have hall : HasLowerBoxDimensionAtMost (∅ ∪ fiedlerStullPadding ε) ε :=
    HasLowerBoxDimensionAtMost.union_of_covers
      (fun δ _ N => ⟨N, le_rfl, ∅, by simp; positivity, Set.empty_subset _⟩)
      (by norm_num) (fiedlerStullPadding_covers ε hε0 hε1)
  simpa using hall δ hδ N

theorem fiedlerStullPadding_dimH (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    dimH (fiedlerStullPadding ε) = ENNReal.ofReal ε :=
  le_antisymm (dimH_le_of_hasLowerBoxDimensionAtMost (fiedlerStullPadding_lowerBox ε hε0 hε1))
    (fiedlerStullPadding_dimH_ge ε hε0 hε1)

/-- Padding a set of lower box dimension at most `ε`. -/
theorem fiedlerStullPadding_union_atMost {D : Set PlanePoint} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hD : HasLowerBoxDimensionAtMost D ε) :
    HasLowerBoxDimensionAtMost (D ∪ fiedlerStullPadding ε) ε :=
  hD.union_of_covers (by norm_num) (fiedlerStullPadding_covers ε hε0 hε1)

theorem fiedlerStullPadding_union_dimH {D : Set PlanePoint} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hD : HasLowerBoxDimensionAtMost D ε) :
    dimH (D ∪ fiedlerStullPadding ε) = ENNReal.ofReal ε :=
  le_antisymm (dimH_le_of_hasLowerBoxDimensionAtMost (fiedlerStullPadding_union_atMost hε0 hε1 hD))
    ((fiedlerStullPadding_dimH_ge ε hε0 hε1).trans (dimH_mono Set.subset_union_right))

theorem fiedlerStullPadding_union_lowerBox {D : Set PlanePoint} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hD : HasLowerBoxDimensionAtMost D ε) :
    HasLowerBoxDimension (D ∪ fiedlerStullPadding ε) ε :=
  hasLowerBoxDimension_of_le_dimH hε (fiedlerStullPadding_union_atMost hε.le hε1 hD)
    (fiedlerStullPadding_union_dimH hε.le hε1 hD).ge

/-! ### Countable sets have packing dimension zero -/

theorem fsPad_upperBox_singleton (x : PlanePoint) :
    upperBoxDimension ({x} : Set PlanePoint) = 0 := by
  rw [packingEqModifiedUpperBox_coveringNumber]
  simp [Metric.externalCoveringNumber_singleton, pressureRate, pressureLog]
  have hev : ∀ᶠ n : ℕ in atTop,
      ((if n = 0 then (⊥ : EReal) else 0).toENNReal) = (0 : ℝ≥0∞) :=
    eventually_atTop.2 ⟨1, fun n hn =>
      by simp [Nat.one_le_iff_ne_zero.mp hn]⟩
  rw [limsup_congr hev, limsup_const]

theorem fsPad_packing_mono {S T : Set PlanePoint} (hST : S ⊆ T) :
    metricPackingDimension S ≤ metricPackingDimension T := by
  obtain ⟨A, hA⟩ := packingAchievingOracle (euclideanPresentation 2) T
  exact (packingLeSupPointDimension (euclideanPresentation 2) S A).trans
    ((iSup₂_le fun x hx => le_iSup_of_le x (le_iSup_of_le (hST hx) le_rfl)).trans hA)

theorem metricPackingDimension_eq_zero_of_countable {Q : Set PlanePoint} (hQ : Q.Countable) :
    metricPackingDimension Q = 0 := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hQ
  refine le_antisymm ?_ bot_le
  have hsub : Q ⊆ ⋃ n, ({f n} : Set PlanePoint) := by
    intro x hx
    obtain ⟨n, rfl⟩ := hf hx
    exact Set.mem_iUnion.mpr ⟨n, rfl⟩
  refine (fsPad_packing_mono hsub).trans ?_
  rw [packingDimension_iUnion_eq_iSup (euclideanPresentation 2)]
  exact iSup_le fun n =>
    (metricPackingDimension_le_upperBoxDimension _).trans (fsPad_upperBox_singleton _).le

/-- A countable subset of the padding whose closure contains the padding. -/
theorem exists_fiedlerStullPadding_countableDense (ε : ℝ) :
    ∃ Q ⊆ fiedlerStullPadding ε, Q.Countable ∧ fiedlerStullPadding ε ⊆ closure Q := by
  obtain ⟨Q, hQ, hc, hd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (fiedlerStullPadding ε)).exists_countable_dense_subset
  exact ⟨Q, hQ, hc, hd⟩

/-! ### Exact forms -/

/-- **Fiedler–Stull, Theorem 3/21 (exact form).** For `0 < ε ≤ 1` there is a set of unit
directions of lower box dimension exactly `ε` that is universal for weakly regular planar sets. -/
theorem fiedlerStullTheoremTwentyOne_exact (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Set PlanePoint, HasLowerBoxDimension D ε ∧ (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ E : Set PlanePoint, dimH E = metricPackingDimension E →
        ∃ e ∈ D, ‖e‖ = 1 ∧ dimH (projectionImage e E) = min (dimH E) 1 := by
  obtain ⟨D, hbox, hunit, hE⟩ := fiedlerStullTheoremTwentyOne_universal ε hε
  refine ⟨D ∪ fiedlerStullPadding ε, fiedlerStullPadding_union_lowerBox hε hε1 hbox,
    ?_, fun E h => ?_⟩
  · rintro e (he | he)
    · exact hunit e he
    · exact fiedlerStullPadding_unit ε e he
  · obtain ⟨e, he, h1, h2⟩ := hE E h
    exact ⟨e, Or.inl he, h1, h2⟩

/-- **Fiedler–Stull, Proposition 6 (exact form).** For `0 < ε ≤ 1` there is a set of unit
directions of Hausdorff dimension exactly `ε` (and lower box dimension exactly `ε`) such that
every set with an optimal Hausdorff oracle has a projection in one of these directions of
Hausdorff dimension at least half its own. -/
theorem fiedlerStullPropositionSix_exact (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Set PlanePoint, dimH D = ENNReal.ofReal ε ∧ HasLowerBoxDimension D ε ∧
      (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ (E : Set PlanePoint) (A : Set ℕ), OptimalHausdorffOracle (euclideanPresentation 2) E A →
        ∃ e ∈ D, dimH E / 2 ≤ dimH (projectionImage e E) := by
  obtain ⟨D, hbox, hunit, hE⟩ := fiedlerStullPropositionSix ε hε
  refine ⟨D ∪ fiedlerStullPadding ε, fiedlerStullPadding_union_dimH hε.le hε1 hbox,
    fiedlerStullPadding_union_lowerBox hε hε1 hbox, ?_, fun E A hA => ?_⟩
  · rintro e (he | he)
    · exact hunit e he
    · exact fiedlerStullPadding_unit ε e he
  · obtain ⟨e, he, h⟩ := hE E A hA
    exact ⟨e, Or.inl he, h⟩

/-- **Fiedler–Stull, Proposition 4(2) (exact form).** For `0 < s ≤ 1` and `0 < ε ≤ 1` there is
a set of unit directions of lower box dimension exactly `ε` and packing dimension `s` that is
universal for weakly regular planar sets of Hausdorff dimension at most `s`. -/
theorem fiedlerStullPropositionFour_weaklyRegular_exact (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Set PlanePoint, HasLowerBoxDimension D ε ∧
      metricPackingDimension D = ENNReal.ofReal s ∧ (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ E : Set PlanePoint, dimH E = metricPackingDimension E → dimH E ≤ ENNReal.ofReal s →
        ∃ e ∈ D, dimH (projectionImage e E) = dimH E := by
  obtain ⟨D, hbox, hpack, hunit, hE⟩ := fiedlerStullPropositionFour_weaklyRegular s hs hs1 ε hε
  obtain ⟨Q, hQP, hQc, hPQ⟩ := exists_fiedlerStullPadding_countableDense ε
  refine ⟨D ∪ Q, ⟨?_, fun δ hδ hD => ?_⟩, ?_, ?_, fun E h1 h2 => ?_⟩
  · refine (fiedlerStullPadding_union_atMost hε.le hε1 hbox).subset ?_
    exact Set.union_subset_union_right D hQP
  · have hP : HasLowerBoxDimensionAtMost (fiedlerStullPadding ε) δ :=
      ((hD.subset Set.subset_union_right).closure).subset hPQ
    have h1 := (fiedlerStullPadding_dimH_ge ε hε.le hε1).trans
      (dimH_le_of_hasLowerBoxDimensionAtMost hP)
    have h2 : ENNReal.ofReal δ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hδ
    exact (not_le_of_gt h2) h1
  · refine le_antisymm ?_ (hpack ▸ fsPad_packing_mono Set.subset_union_left)
    refine (metricPackingDimension_union_le (euclideanPresentation 2) D Q).trans ?_
    rw [hpack, metricPackingDimension_eq_zero_of_countable hQc]
    exact max_le le_rfl bot_le
  · rintro e (he | he)
    · exact hunit e he
    · exact fiedlerStullPadding_unit ε e (hQP he)
  · obtain ⟨e, he, h⟩ := hE E h1 h2
    exact ⟨e, Or.inl he, h⟩

end

end Kolmogorov.PointToSet
