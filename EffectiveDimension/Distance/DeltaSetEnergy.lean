/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.MetricEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Energy gives a large non-concentrated piece (O'Regan–Shmerkin–Wang, Lemma 2.7, repaired)

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, Lemma 2.7: if `I_s(μ) ≤ K` then some
`(δ, s/2, O(KL))`-set carries mass `1 − O(1/L)`. The proof removes dyadic cells of large `μ`-mass, which
controls `μ`-mass, not Lebesgue measure. Here, for a probability `μ` on `ℝ`:

1. `exists_good_set`: Markov at the dyadic radii gives a measurable `X` with `μ X ≥ 1/2` and
   `μ(B(x,ρ)) ≤ Λ ρ^{s/2}` for `x ∈ X` and all `ρ > 0`, `Λ` explicit in `K` and `s`.
2. Grid cells `[kδ, (k+1)δ]` meeting `X` are sorted into dyadic bands of `μ(cell ∩ X)`; one band carries
   mass `≥ 1/(4J)` with `J = log₂(4N) + 1` (`N` cells cover `spt μ`). Inside one band Lebesgue measure and
   `μ`-mass are proportional, which gives the Lebesgue non-concentration `|A ∩ B(y,r)| ≤ C r^{s/2} |A|`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

variable {μ : Measure ℝ} {s K : ℝ}

theorem measurable_measure_ball (μ : Measure ℝ) [SFinite μ] (r : ℝ) :
    Measurable fun x => μ (ball x r) := by
  have hm : MeasurableSet {p : ℝ × ℝ | dist p.2 p.1 < r} :=
    measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const
  exact measurable_measure_prodMk_left hm

/-- Balls against the energy: `∫ μ(B(x,r)) dμ(x) ≤ r^s I_s(μ)`. -/
theorem lintegral_measure_ball_le (μ : Measure ℝ) [SFinite μ] (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, μ (ball x r) ∂μ ≤ ENNReal.ofReal (r ^ s) * metricEnergy μ s := by
  unfold metricEnergy
  have hk : Measurable fun q : ℝ × ℝ => (ENNReal.ofReal (dist q.1 q.2)) ^ (-s) :=
    (continuous_dist.measurable.ennreal_ofReal).pow_const _
  rw [← lintegral_const_mul _ hk.lintegral_prod_right']
  apply lintegral_mono
  intro x
  show μ (ball x r) ≤ ENNReal.ofReal (r ^ s) * ∫⁻ y, (ENNReal.ofReal (dist x y)) ^ (-s) ∂μ
  have hkx : Measurable fun y : ℝ => (ENNReal.ofReal (dist x y)) ^ (-s) :=
    ((continuous_const.dist continuous_id).measurable.ennreal_ofReal).pow_const _
  rw [← lintegral_const_mul _ hkx, ← lintegral_indicator_one measurableSet_ball]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ ball x r
  · rw [indicator_of_mem hy, Pi.one_apply]
    show 1 ≤ ENNReal.ofReal (r ^ s) * (ENNReal.ofReal (dist x y)) ^ (-s)
    rw [mem_ball, dist_comm] at hy
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.mul_top (by simp; positivity)]
      exact le_top
    · rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_rpow hpos.le hy.le hs.le
  · rw [indicator_of_notMem hy]; exact zero_le

/-- `q = 2^{−s/2}`, the ratio of the dyadic Markov bounds. -/
noncomputable def halfPow (s : ℝ) : ℝ := (1 / 2 : ℝ) ^ (s / 2)

theorem halfPow_pos (s : ℝ) : 0 < halfPow s := Real.rpow_pos_of_pos (by norm_num) _

theorem halfPow_lt_one (hs : 0 < s) : halfPow s < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

/-- The threshold of the good set. -/
noncomputable def goodLam (s K : ℝ) : ℝ := 2 * K / (1 - halfPow s)

/-- The good set: `μ(B(x, 2^{−j})) ≤ λ q^j` for all `j`. -/
def goodSet (μ : Measure ℝ) (s K : ℝ) : Set ℝ :=
  {x | ∀ j : ℕ, μ (ball x ((1 / 2 : ℝ) ^ j)) ≤ ENNReal.ofReal (goodLam s K * halfPow s ^ j)}

theorem measurableSet_goodSet (μ : Measure ℝ) [SFinite μ] (s K : ℝ) :
    MeasurableSet (goodSet μ s K) := by
  have : goodSet μ s K = ⋂ j : ℕ, {x | μ (ball x ((1 / 2 : ℝ) ^ j)) ≤
      ENNReal.ofReal (goodLam s K * halfPow s ^ j)} := by
    ext x; simp [goodSet]
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_measure_ball μ _) measurable_const

private theorem halfPow_sq (s : ℝ) (j : ℕ) :
    ((1 / 2 : ℝ) ^ j) ^ s = (halfPow s ^ j) ^ 2 := by
  unfold halfPow
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- The good set carries at least half of the mass. -/
theorem compl_goodSet_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : 0 < s) (hK : 0 < K)
    (hE : metricEnergy μ s ≤ ENNReal.ofReal K) :
    μ (goodSet μ s K)ᶜ ≤ 1 / 2 := by
  set q := halfPow s
  have hq0 := halfPow_pos s
  have hq1 := halfPow_lt_one hs
  set lam := goodLam s K
  have hlam : 0 < lam := div_pos (by positivity) (by linarith)
  have hcompl : (goodSet μ s K)ᶜ = ⋃ j : ℕ, {x | ENNReal.ofReal (lam * q ^ j) <
      μ (ball x ((1 / 2 : ℝ) ^ j))} := by
    ext x; simp [goodSet, lam, q]
  have hbad : ∀ j : ℕ, μ {x | ENNReal.ofReal (lam * q ^ j) < μ (ball x ((1 / 2 : ℝ) ^ j))} ≤
      ENNReal.ofReal (K / lam * q ^ j) := by
    intro j
    have hqj : 0 < q ^ j := pow_pos hq0 j
    have hne : ENNReal.ofReal (lam * q ^ j) ≠ 0 := by simp; positivity
    calc μ {x | ENNReal.ofReal (lam * q ^ j) < μ (ball x ((1 / 2 : ℝ) ^ j))}
        ≤ μ {x | ENNReal.ofReal (lam * q ^ j) ≤ μ (ball x ((1 / 2 : ℝ) ^ j))} :=
          measure_mono fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; exact hx.le
      _ ≤ (∫⁻ x, μ (ball x ((1 / 2 : ℝ) ^ j)) ∂μ) / ENNReal.ofReal (lam * q ^ j) :=
          meas_ge_le_lintegral_div (measurable_measure_ball μ _).aemeasurable hne
            ENNReal.ofReal_ne_top
      _ ≤ (ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ s) * ENNReal.ofReal K) /
            ENNReal.ofReal (lam * q ^ j) := by
          gcongr
          exact (lintegral_measure_ball_le μ hs (by positivity)).trans (by gcongr)
      _ = ENNReal.ofReal (K / lam * q ^ j) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
            halfPow_sq]
          congr 1
          simp only [q]
          field_simp
  rw [hcompl]
  calc μ (⋃ j : ℕ, _) ≤ ∑' j : ℕ, μ {x | ENNReal.ofReal (lam * q ^ j) <
        μ (ball x ((1 / 2 : ℝ) ^ j))} := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (K / lam) * ENNReal.ofReal q ^ j := by
        gcongr with j
        refine (hbad j).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq0.le]
    _ = ENNReal.ofReal (K / lam) * (1 - ENNReal.ofReal q)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = 1 / 2 := by
        have h1q : (1 : ℝ≥0∞) - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
          rw [ENNReal.ofReal_sub _ hq0.le, ENNReal.ofReal_one]
        have hval : K / lam * (1 - q)⁻¹ = 1 / 2 := by
          simp only [lam, goodLam, q]
          have : 1 - halfPow s ≠ 0 := by linarith
          field_simp
        rw [h1q, ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
          hval, ENNReal.ofReal_div_of_pos (by norm_num)]
        simp

/-- The ball constant of points of the good set. -/
noncomputable def goodBallConst (s K : ℝ) : ℝ := goodLam s K * 2 ^ (s / 2) + 1

/-- Points of the good set satisfy `μ(B(x,ρ)) ≤ Λ ρ^{s/2}` at every radius. -/
theorem measure_ball_le_of_mem_goodSet [IsProbabilityMeasure μ] (hs : 0 < s) (hK : 0 < K)
    {x : ℝ} (hx : x ∈ goodSet μ s K) {ρ : ℝ} (hρ : 0 < ρ) :
    μ (ball x ρ) ≤ ENNReal.ofReal (goodBallConst s K * ρ ^ (s / 2)) := by
  have hq0 := halfPow_pos s
  have hlam : 0 < goodLam s K := div_pos (by positivity) (by linarith [halfPow_lt_one hs])
  rcases le_or_gt 1 ρ with h1 | h1
  · calc μ (ball x ρ) ≤ 1 := prob_le_one
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
        have : 1 ≤ ρ ^ (s / 2) := Real.one_le_rpow h1 (by positivity)
        have : 0 ≤ goodLam s K * 2 ^ (s / 2) := by positivity
        unfold goodBallConst; nlinarith
  · -- `2^{−(j+1)} ≤ ρ < 2^{−j}`
    classical
    have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ ρ := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨m, hm.le⟩
    have h0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h, pow_zero] at this
      linarith
    set j := Nat.find hex - 1
    have hj1 : (1 / 2 : ℝ) ^ (j + 1) ≤ ρ := by
      simp only [j]; rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
      exact Nat.find_spec hex
    have hj2 : ρ < (1 / 2 : ℝ) ^ j := lt_of_not_ge (Nat.find_min hex (by omega))
    calc μ (ball x ρ) ≤ μ (ball x ((1 / 2 : ℝ) ^ j)) := measure_mono (ball_subset_ball hj2.le)
      _ ≤ ENNReal.ofReal (goodLam s K * halfPow s ^ j) := hx j
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hqj : halfPow s ^ j = 2 ^ (s / 2) * ((1 / 2 : ℝ) ^ (j + 1)) ^ (s / 2) := by
          have e1 : halfPow s ^ j = ((1 / 2 : ℝ) ^ j) ^ (s / 2) := by
            unfold halfPow
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((1 / 2 : ℝ)) j, ← Real.rpow_mul (by norm_num), mul_comm]
          have e2 : ((1 / 2 : ℝ) ^ (j + 1)) ^ (s / 2) =
              ((1 / 2 : ℝ) ^ j) ^ (s / 2) * (1 / 2 : ℝ) ^ (s / 2) := by
            rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
          have e3 : (2 : ℝ) ^ (s / 2) * (1 / 2 : ℝ) ^ (s / 2) = 1 := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          rw [e1, e2]
          linear_combination (-(((1 / 2 : ℝ) ^ j) ^ (s / 2))) * e3
        rw [hqj]
        have hmono : ((1 / 2 : ℝ) ^ (j + 1)) ^ (s / 2) ≤ ρ ^ (s / 2) :=
          Real.rpow_le_rpow (by positivity) hj1 (by positivity)
        have : 0 ≤ ρ ^ (s / 2) := by positivity
        unfold goodBallConst
        calc goodLam s K * (2 ^ (s / 2) * ((1 / 2 : ℝ) ^ (j + 1)) ^ (s / 2))
            ≤ goodLam s K * (2 ^ (s / 2) * ρ ^ (s / 2)) := by gcongr
          _ ≤ (goodLam s K * 2 ^ (s / 2) + 1) * ρ ^ (s / 2) := by nlinarith

/-! ### Grid cells -/

/-- The half-open grid cell `[kδ, (k+1)δ)`. -/
def cellIco (δ : ℝ) (k : ℤ) : Set ℝ := Ico (k * δ) ((k + 1) * δ)

/-- The closed grid cell `[kδ, (k+1)δ]`. -/
def cellIcc (δ : ℝ) (k : ℤ) : Set ℝ := Icc (k * δ) ((k + 1) * δ)

/-- The union of the closed cells with indices in `S`. -/
def cellUnion (δ : ℝ) (S : Finset ℤ) : Set ℝ := ⋃ k ∈ S, cellIcc δ k

theorem mem_cellIco_iff {δ : ℝ} (hδ : 0 < δ) {x : ℝ} {k : ℤ} :
    x ∈ cellIco δ k ↔ ⌊x / δ⌋ = k := by
  rw [Int.floor_eq_iff, cellIco, mem_Ico, le_div_iff₀ hδ, div_lt_iff₀ hδ]

theorem cellIco_subset_cellIcc (δ : ℝ) (k : ℤ) : cellIco δ k ⊆ cellIcc δ k := Ico_subset_Icc_self

theorem pairwiseDisjoint_cellIco {δ : ℝ} (hδ : 0 < δ) (S : Finset ℤ) :
    (S : Set ℤ).PairwiseDisjoint (cellIco δ) := by
  intro k _ l _ hkl
  rw [Function.onFun, Set.disjoint_left]
  intro x hk hl
  rw [mem_cellIco_iff hδ] at hk hl
  exact hkl (hk.symm.trans hl)

theorem dist_le_of_mem_cellIcc {δ : ℝ} {k : ℤ} {x y : ℝ} (hx : x ∈ cellIcc δ k)
    (hy : y ∈ cellIcc δ k) : dist x y ≤ δ := by
  rw [Real.dist_eq, abs_le]
  simp only [cellIcc, mem_Icc] at hx hy
  constructor <;> nlinarith

theorem volume_cellIcc (δ : ℝ) (k : ℤ) : volume (cellIcc δ k) = ENNReal.ofReal δ := by
  rw [cellIcc, Real.volume_Icc]; congr 1; ring

theorem volume_cellIco (δ : ℝ) (k : ℤ) : volume (cellIco δ k) = ENNReal.ofReal δ := by
  rw [cellIco, Real.volume_Ico]; congr 1; ring

theorem volume_cellUnion {δ : ℝ} (hδ : 0 < δ) (S : Finset ℤ) :
    volume (cellUnion δ S) = ENNReal.ofReal (δ * S.card) := by
  apply le_antisymm
  · calc volume (cellUnion δ S) ≤ ∑ k ∈ S, volume (cellIcc δ k) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (δ * S.card) := by
        simp only [volume_cellIcc δ, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_natCast, mul_comm]
  · calc ENNReal.ofReal (δ * S.card) = ∑ k ∈ S, volume (cellIco δ k) := by
          simp only [volume_cellIco δ, Finset.sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_natCast, mul_comm]
      _ = volume (⋃ k ∈ S, cellIco δ k) :=
          (measure_biUnion_finset (pairwiseDisjoint_cellIco hδ S) fun k _ => measurableSet_Ico).symm
      _ ≤ volume (cellUnion δ S) :=
          measure_mono (iUnion₂_mono fun k _ => cellIco_subset_cellIcc δ k)

theorem isCompact_cellUnion (δ : ℝ) (S : Finset ℤ) : IsCompact (cellUnion δ S) :=
  S.isCompact_biUnion fun _ _ => isCompact_Icc

/-- The index range covering `[−R, R]`. -/
noncomputable def cellRange (δ R : ℝ) : Finset ℤ := Finset.Icc ⌊-R / δ⌋ ⌊R / δ⌋

/-- The number of bands. -/
noncomputable def bandCount (δ R : ℝ) : ℕ := Nat.log 2 (4 * (cellRange δ R).card) + 1

theorem subset_cellRange {δ R : ℝ} (hδ : 0 < δ) :
    Icc (-R) R ⊆ ⋃ k ∈ cellRange δ R, cellIco δ k := by
  intro x hx
  simp only [mem_iUnion, exists_prop]
  refine ⟨⌊x / δ⌋, ?_, (mem_cellIco_iff hδ).2 rfl⟩
  simp only [cellRange, Finset.mem_Icc]
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hx.1 hδ.le),
    Int.floor_mono (div_le_div_of_nonneg_right hx.2 hδ.le)⟩

/-- The band of `m ∈ ((1/2)^J, 1]`. -/
private theorem exists_band {m : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hlow : (1 / 2 : ℝ) ^ J < m) (hm : m ≤ 1) :
    ∃ j < J, (1 / 2 : ℝ) ^ (j + 1) < m ∧ m ≤ (1 / 2 : ℝ) ^ j := by
  classical
  have hex : ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) < m := ⟨J - 1, by rwa [Nat.sub_add_cancel hJ]⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have := Nat.find_min' hex (show (1 / 2 : ℝ) ^ (J - 1 + 1) < m by rwa [Nat.sub_add_cancel hJ])
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, pow_zero]; exact hm
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h] at this
      exact le_of_not_gt this

/-- **Lemma 2.7, repaired**. Let `μ` be a probability on `[−R,R]` with `I_s(μ) ≤ K`. Then a
nonempty union `A` of closed `δ`-cells, each of positive `μ`-mass, carries `μ(A) ≥ 1/(4J)`
(`J = bandCount δ R`, logarithmic in `R/δ`) and satisfies the Lebesgue non-concentration
`|A ∩ B(y,r)| ≤ 8 J Λ 5^{s/2} r^{s/2} |A|` for `y ∈ A`, `r ≥ δ/2` (`Λ = goodBallConst s K`). -/
theorem exists_cell_piece (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : 0 < s) (hK : 0 < K)
    (hE : metricEnergy μ s ≤ ENNReal.ofReal K) {δ R : ℝ} (hδ : 0 < δ)
    (hμR : μ (Icc (-R) R)ᶜ = 0) :
    ∃ S : Finset ℤ, S.Nonempty ∧ (∀ k ∈ S, 0 < μ (cellIcc δ k)) ∧
      ENNReal.ofReal (1 / (4 * bandCount δ R)) ≤ μ (cellUnion δ S) ∧
      ∀ y ∈ cellUnion δ S, ∀ r : ℝ, δ / 2 ≤ r →
        volume (cellUnion δ S ∩ ball y r) ≤
          ENNReal.ofReal (8 * bandCount δ R * goodBallConst s K * 5 ^ (s / 2) * r ^ (s / 2)) *
            volume (cellUnion δ S) := by
  classical
  set X := goodSet μ s K with hXdef
  have hXm : MeasurableSet X := measurableSet_goodSet μ s K
  set I := cellRange δ R
  set J := bandCount δ R
  have hJ1 : 1 ≤ J := Nat.le_add_left 1 _
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  set m : ℤ → ℝ := fun k => (μ (cellIco δ k ∩ X)).toReal with hmdef
  have hm0 : ∀ k, 0 ≤ m k := fun k => ENNReal.toReal_nonneg
  have hm1 : ∀ k, m k ≤ 1 := fun k =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hdisj : ∀ T : Finset ℤ, (T : Set ℤ).PairwiseDisjoint fun k => cellIco δ k ∩ X :=
    fun T => (pairwiseDisjoint_cellIco hδ T).mono fun k => inter_subset_left
  have hadd : ∀ T : Finset ℤ, ∑ k ∈ T, m k = (μ (⋃ k ∈ T, cellIco δ k ∩ X)).toReal := by
    intro T
    rw [measure_biUnion_finset (hdisj T) (fun k _ => measurableSet_Ico.inter hXm),
      ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
  -- the good set has mass `≥ 1/2`, all of it in the cells of `I`
  have hhalf : 1 / 2 ≤ ∑ k ∈ I, m k := by
    have hc := compl_goodSet_le μ hs hK hE
    have h1 : (μ X).toReal + (μ Xᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hXm, measure_univ, ENNReal.toReal_one]
    have h2 : (μ Xᶜ).toReal ≤ 1 / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) (hc.trans (by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp))
    have h3 : μ X ≤ μ (⋃ k ∈ I, cellIco δ k ∩ X) := by
      calc μ X ≤ μ ((⋃ k ∈ I, cellIco δ k ∩ X) ∪ (Icc (-R) R)ᶜ) := by
            apply measure_mono
            intro x hx
            by_cases hR : x ∈ Icc (-R) R
            · left
              obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (subset_cellRange hδ hR)
              exact mem_iUnion₂.2 ⟨k, hk, hxk, hx⟩
            · right; exact hR
        _ ≤ μ (⋃ k ∈ I, cellIco δ k ∩ X) + μ (Icc (-R) R)ᶜ := measure_union_le _ _
        _ = μ (⋃ k ∈ I, cellIco δ k ∩ X) := by rw [hμR, add_zero]
    rw [hadd]
    have := ENNReal.toReal_mono (measure_ne_top _ _) h3
    linarith
  -- bands
  set B : ℕ → Finset ℤ := fun j => I.filter fun k => (1 / 2 : ℝ) ^ (j + 1) < m k ∧ m k ≤ (1 / 2 : ℝ) ^ j
  have hlow : (I.card : ℝ) * (1 / 2 : ℝ) ^ J < 1 / 4 := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (4 * I.card)
    have h' : (4 * (I.card : ℝ)) < 2 ^ J := by exact_mod_cast h
    rw [one_div_pow, mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hsplit : ∑ k ∈ I, m k ≤ I.card * (1 / 2 : ℝ) ^ J + ∑ j ∈ Finset.range J, ∑ k ∈ B j, m k := by
    have hpt : ∀ k ∈ I, m k ≤ (1 / 2 : ℝ) ^ J +
        ∑ j ∈ Finset.range J, if (1 / 2 : ℝ) ^ (j + 1) < m k ∧ m k ≤ (1 / 2 : ℝ) ^ j then m k else 0 := by
      intro k _
      have hnn : 0 ≤ ∑ j ∈ Finset.range J,
          (if (1 / 2 : ℝ) ^ (j + 1) < m k ∧ m k ≤ (1 / 2 : ℝ) ^ j then m k else 0) :=
        Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hm0 k]
      rcases le_or_gt (m k) ((1 / 2 : ℝ) ^ J) with h | h
      · linarith
      · obtain ⟨j, hj, hband⟩ := exists_band hJ1 h (hm1 k)
        have := Finset.single_le_sum (f := fun j =>
            if (1 / 2 : ℝ) ^ (j + 1) < m k ∧ m k ≤ (1 / 2 : ℝ) ^ j then m k else 0)
          (fun j _ => by split_ifs <;> simp [hm0 k]) (Finset.mem_range.2 hj)
        rw [ite_eq_left hband] at this
        have : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
        linarith
    calc ∑ k ∈ I, m k ≤ ∑ k ∈ I, ((1 / 2 : ℝ) ^ J + ∑ j ∈ Finset.range J,
          if (1 / 2 : ℝ) ^ (j + 1) < m k ∧ m k ≤ (1 / 2 : ℝ) ^ j then m k else 0) :=
          Finset.sum_le_sum hpt
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]
  have hbands : 1 / 4 ≤ ∑ j ∈ Finset.range J, ∑ k ∈ B j, m k := by linarith
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.range J, 1 / (4 * (J : ℝ)) ≤ ∑ k ∈ B j, m k := by
    refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 hJ1⟩ ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (J : ℝ) * (1 / (4 * J)) = 1 / 4 := by field_simp
      _ ≤ _ := hbands
  set S := B j
  have hSm : ∀ k ∈ S, (1 / 2 : ℝ) ^ (j + 1) < m k ∧ m k ≤ (1 / 2 : ℝ) ^ j := fun k hk =>
    (Finset.mem_filter.1 hk).2
  have hpos' : ∀ k ∈ S, μ (cellIco δ k ∩ X) ≠ 0 := by
    intro k hk h
    have := (hSm k hk).1
    simp only [hmdef, h, ENNReal.toReal_zero] at this
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 1)]
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hj
    have : 0 < 1 / (4 * (J : ℝ)) := by positivity
    linarith
  · intro k hk
    exact (pos_iff_ne_zero.2 (hpos' k hk)).trans_le
      (measure_mono (inter_subset_left.trans (cellIco_subset_cellIcc δ k)))
  · calc ENNReal.ofReal (1 / (4 * J)) ≤ μ (⋃ k ∈ S, cellIco δ k ∩ X) := by
          apply ENNReal.ofReal_le_of_le_toReal
          rw [← hadd]; exact hj
      _ ≤ μ (cellUnion δ S) :=
          measure_mono (iUnion₂_mono fun k _ => inter_subset_left.trans (cellIco_subset_cellIcc δ k))
  · intro y hy r hr
    have hr0 : 0 < r := by linarith
    obtain ⟨k0, hk0, hyk0⟩ := mem_iUnion₂.1 hy
    obtain ⟨x0, hx0c, hx0X⟩ := nonempty_of_measure_ne_zero (hpos' k0 hk0)
    have hyx0 : dist y x0 ≤ δ := dist_le_of_mem_cellIcc hyk0 (cellIco_subset_cellIcc δ k0 hx0c)
    set T := S.filter fun k => (cellIcc δ k ∩ ball y r).Nonempty
    have hsub1 : cellUnion δ S ∩ ball y r ⊆ cellUnion δ T := by
      rintro z ⟨hz, hzb⟩
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, z, hzk, hzb⟩, hzk⟩
    have hsub2 : (⋃ k ∈ T, cellIco δ k ∩ X) ⊆ ball x0 (5 * r) := by
      intro z hz
      obtain ⟨k, hk, hzk, -⟩ := mem_iUnion₂.1 hz
      obtain ⟨-, w, hwk, hwb⟩ := Finset.mem_filter.1 hk
      have hzw := dist_le_of_mem_cellIcc (cellIco_subset_cellIcc δ k hzk) hwk
      rw [mem_ball] at hwb ⊢
      calc dist z x0 ≤ dist z w + dist w y + dist y x0 := dist_triangle4 _ _ _ _
        _ < 5 * r := by linarith
    have hT : (T.card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤
        goodBallConst s K * 5 ^ (s / 2) * r ^ (s / 2) := by
      calc (T.card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤ ∑ k ∈ T, m k := by
            rw [← nsmul_eq_mul]
            exact Finset.card_nsmul_le_sum _ _ _ fun k hk =>
              (hSm k (Finset.mem_filter.1 hk).1).1.le
        _ = (μ (⋃ k ∈ T, cellIco δ k ∩ X)).toReal := hadd T
        _ ≤ goodBallConst s K * (5 * r) ^ (s / 2) := by
            apply ENNReal.toReal_le_of_le_ofReal
            · have : 0 ≤ goodLam s K := (div_pos (by positivity)
                (by linarith [halfPow_lt_one hs])).le
              unfold goodBallConst; positivity
            · exact (measure_mono hsub2).trans
                (measure_ball_le_of_mem_goodSet hs hK hx0X (by positivity))
        _ = goodBallConst s K * 5 ^ (s / 2) * r ^ (s / 2) := by
            rw [Real.mul_rpow (by norm_num) hr0.le, mul_assoc]
    have hS : 1 / (4 * (J : ℝ)) ≤ (S.card : ℝ) * (1 / 2 : ℝ) ^ j := by
      calc 1 / (4 * (J : ℝ)) ≤ ∑ k ∈ S, m k := hj
        _ ≤ S.card • (1 / 2 : ℝ) ^ j := Finset.sum_le_card_nsmul _ _ _ fun k hk => (hSm k hk).2
        _ = _ := nsmul_eq_mul _ _
    set P := goodBallConst s K * 5 ^ (s / 2) * r ^ (s / 2)
    have ha : 0 < (1 / 2 : ℝ) ^ j := by positivity
    have hTc : (T.card : ℝ) ≤ 8 * J * P * S.card := by
      have e : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by rw [pow_succ]; ring
      rw [e] at hT
      have h1 : 1 ≤ 4 * (J : ℝ) * (S.card * (1 / 2 : ℝ) ^ j) := by
        rw [div_le_iff₀ (by positivity)] at hS; linarith
      have hTn : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      calc (T.card : ℝ) ≤ T.card * (4 * J * (S.card * (1 / 2 : ℝ) ^ j)) := by nlinarith
        _ = 8 * J * S.card * (T.card * ((1 / 2 : ℝ) ^ j / 2)) := by ring
        _ ≤ 8 * J * S.card * P := by gcongr
        _ = 8 * J * P * S.card := by ring
    calc volume (cellUnion δ S ∩ ball y r) ≤ volume (cellUnion δ T) := measure_mono hsub1
      _ = ENNReal.ofReal (δ * T.card) := volume_cellUnion hδ T
      _ ≤ ENNReal.ofReal (8 * J * P * (δ * S.card)) := by
          apply ENNReal.ofReal_le_ofReal
          calc δ * T.card ≤ δ * (8 * J * P * S.card) := by gcongr
            _ = _ := by ring
      _ = _ := by
          rw [volume_cellUnion hδ S, ← ENNReal.ofReal_mul (by
            have : 0 ≤ goodLam s K := (div_pos (by positivity)
              (by linarith [halfPow_lt_one hs])).le
            unfold goodBallConst; positivity)]
          congr 1; simp only [P]; ring

end Kolmogorov.PointToSet
