/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.LocalUpperMinkowski
import EffectiveDimension.Metric.MaskedCantorCoveringNumbers
import EffectiveDimension.Gauge.GaugeFamily

/-!
# Lutz–Lutz–Mayordomo, Lemma D.6, lower clause: a nonempty compact counterexample

The lower clause of Lemma D.6 (arXiv:2004.07798v3) asserts that a compact
set `E` has a point `x` with `dim_M^φ(E ∩ B(x,r)) = dim_M^φ(E)` (lower
Minkowski dimension) for every `r > 0`.  Lower Minkowski dimension is not
finitely stable, and this breaks the clause even for nonempty compact sets.

Ambient space: Cantor space `ℕ → Bool` with the standard ultrametric
`PiNat.metricSpace` (distance `2^{-j}` at the first differing coordinate `j`).
Gauge: the power family (classical lower box dimension).

Let `G` be the positive integers `i` with `⌊log₂ ⌊log₂ i⌋⌋` even and `H` the
other positive integers.  `E` is the set of sequences that are zero off `G`
after a leading `0`, or zero off `H` after a leading `1`.  The two halves
are the two open unit balls in `E`; each half has lower Minkowski
dimension `0` (along the ends of blocks of the wrong parity), while `E`
has lower Minkowski dimension at least `1/4`, because at every scale one
of the two halves carries at least half of the free bits.

-/

namespace Kolmogorov.PointToSet

open Filter Metric Set EffectiveDimension.CantorMetric
open scoped Topology ENNReal NNReal

noncomputable section

local instance d6CantorMetric : MetricSpace CantorSeq := PiNat.metricSpace

/-! ### Open balls and covering numbers in Cantor space -/

theorem d6_mem_ball_iff {n : ℕ} {r : ℝ} (hlo : (1 / 2 : ℝ) ^ (n + 1) < r)
    (hhi : r ≤ (1 / 2 : ℝ) ^ n) (y c : CantorSeq) :
    y ∈ ball c r ↔ cantorPrefix y (n + 1) = cantorPrefix c (n + 1) := by
  rw [mem_ball]
  constructor
  · intro h
    exact dist_lt_dyadic_iff_prefix_eq_succ.mp (h.trans_le hhi)
  · intro h
    exact (dist_le_dyadic_iff_prefix_eq.mpr h).trans_lt hlo

theorem d6_openBallCoveringNumber_le_prefix {n : ℕ} {r : ℝ}
    (hlo : (1 / 2 : ℝ) ^ (n + 1) < r) (hhi : r ≤ (1 / 2 : ℝ) ^ n)
    (S : Set CantorSeq) :
    openBallCoveringNumber S r ≤
      (((fun x => cantorPrefix x (n + 1)) '' S).encard : ℝ≥0∞) := by
  classical
  set P := (fun x => cantorPrefix x (n + 1)) '' S
  have hch : ∀ p ∈ P, ∃ x ∈ S, cantorPrefix x (n + 1) = p := by
    rintro p ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  choose! g hgS hgp using hch
  unfold openBallCoveringNumber
  refine (iInf₂_le (g '' P) ?_).trans ?_
  · intro x hx
    refine mem_iUnion₂.mpr ⟨g (cantorPrefix x (n + 1)), ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    rw [d6_mem_ball_iff hlo hhi]
    exact (hgp _ ⟨x, hx, rfl⟩).symm
  · exact_mod_cast Set.encard_image_le g P

theorem d6_prefix_le_openBallCoveringNumber {n : ℕ} {r : ℝ}
    (hlo : (1 / 2 : ℝ) ^ (n + 1) < r) (hhi : r ≤ (1 / 2 : ℝ) ^ n)
    (S : Set CantorSeq) :
    (((fun x => cantorPrefix x (n + 1)) '' S).encard : ℝ≥0∞) ≤
      openBallCoveringNumber S r := by
  unfold openBallCoveringNumber
  refine le_iInf₂ fun C hC => ?_
  have hsub : (fun x => cantorPrefix x (n + 1)) '' S ⊆
      (fun x => cantorPrefix x (n + 1)) '' C := by
    rintro p ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hC hx)
    exact ⟨c, hc, ((d6_mem_ball_iff hlo hhi x c).mp hxc).symm⟩
  exact_mod_cast (Set.encard_le_encard hsub).trans (Set.encard_image_le _ C)

theorem d6_maskedCantor_openBallCoveringNumber {n : ℕ} {r : ℝ}
    (hlo : (1 / 2 : ℝ) ^ (n + 1) < r) (hhi : r ≤ (1 / 2 : ℝ) ^ n)
    (F : Set ℕ) :
    openBallCoveringNumber (maskedCantor F) r =
      (2 : ℝ≥0∞) ^ maskedRetainedCount F (n + 1) := by
  apply le_antisymm
  · refine (d6_openBallCoveringNumber_le_prefix hlo hhi _).trans_eq ?_
    rw [maskedCantor_prefix_encard]
    simp
  · refine le_trans (le_of_eq ?_) (d6_prefix_le_openBallCoveringNumber hlo hhi _)
    rw [maskedCantor_prefix_encard]
    simp

/-- Covering numbers do not increase under a nonexpanding surjection
onto the covered set. -/
theorem openBallCoveringNumber_le_of_nonexpanding {Y : Type*} [MetricSpace Y]
    (f : Y → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {S T : Set Y} (hST : S ⊆ f '' T) (r : ℝ) :
    openBallCoveringNumber S r ≤ openBallCoveringNumber T r := by
  unfold openBallCoveringNumber
  refine le_iInf₂ fun C hC => (iInf₂_le (f '' C) ?_).trans ?_
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := hST hx
    obtain ⟨c, hc, htc⟩ := mem_iUnion₂.mp (hC ht)
    exact mem_iUnion₂.mpr ⟨f c, ⟨c, hc, rfl⟩,
      mem_ball.mpr ((hf t c).trans_lt (mem_ball.mp htc))⟩
  · exact_mod_cast Set.encard_image_le f C

/-- Clear the leading bit. -/
def d6ClearHead (x : CantorSeq) : CantorSeq :=
  fun i => if i = 0 then false else x i

theorem d6ClearHead_dist (x y : CantorSeq) :
    dist (d6ClearHead x) (d6ClearHead y) ≤ dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hmem : x ∈ PiNat.cylinder y (PiNat.firstDiff x y) :=
      PiNat.mem_cylinder_firstDiff x y
    have hcyl : d6ClearHead x ∈
        PiNat.cylinder (d6ClearHead y) (PiNat.firstDiff x y) := by
      intro i hi
      simp only [d6ClearHead]
      split_ifs
      · rfl
      · exact hmem i hi
    have h1 := (PiNat.mem_cylinder_iff_dist_le).mp hcyl
    have h2 : dist x y = (1 / 2 : ℝ) ^ PiNat.firstDiff x y :=
      PiNat.dist_eq_of_ne hxy
    rw [h2]
    exact h1

/-! ### The two index sets -/

/-- The block parity of a coordinate: blocks are `[2^{2^j}, 2^{2^{j+1}})`. -/
def d6EvenBlock (i : ℕ) : Prop := Even (Nat.log 2 (Nat.log 2 i))

/-- Free coordinates of the half with leading bit `0`. -/
def d6G : Set ℕ := {i | 1 ≤ i ∧ d6EvenBlock i}

/-- Free coordinates of the half with leading bit `1`. -/
def d6H : Set ℕ := {i | 1 ≤ i ∧ ¬ d6EvenBlock i}

theorem d6_block_log {j i : ℕ} (hlo : 2 ^ 2 ^ j ≤ i) (hhi : i < 2 ^ 2 ^ (j + 1)) :
    Nat.log 2 (Nat.log 2 i) = j := by
  have hi0 : i ≠ 0 := by
    have : 0 < 2 ^ 2 ^ j := by positivity
    omega
  have hk1 : 2 ^ j ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by norm_num) hlo
  have hk2 : Nat.log 2 i < 2 ^ (j + 1) := Nat.log_lt_of_lt_pow hi0 hhi
  exact Nat.log_eq_of_pow_le_of_lt_pow hk1 hk2

theorem d6_count_add (m : ℕ) (_hm : 1 ≤ m) :
    maskedRetainedCount d6G m + maskedRetainedCount d6H m = m - 1 := by
  classical
  rw [maskedRetainedCount_eq_ncard, maskedRetainedCount_eq_ncard]
  have hdisj : Disjoint (Iio m ∩ d6G) (Iio m ∩ d6H) := by
    rw [Set.disjoint_left]
    rintro i ⟨_, _, hG⟩ ⟨_, _, hH⟩
    exact hH hG
  have hunion : (Iio m ∩ d6G) ∪ (Iio m ∩ d6H) = ((Finset.Ico 1 m : Finset ℕ) : Set ℕ) := by
    ext i
    simp only [d6G, d6H, mem_union, mem_inter_iff, mem_Iio, mem_ofPred_eq, Finset.coe_Ico,
      mem_Ico]
    by_cases h : d6EvenBlock i <;> simp [h] <;> omega
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
    Set.ncard_coe_finset, Nat.card_Ico]

theorem d6_count_le_of_block (F : Set ℕ) (j : ℕ)
    (hF : ∀ i, 2 ^ 2 ^ j ≤ i → i < 2 ^ 2 ^ (j + 1) → i ∉ F) :
    maskedRetainedCount F (2 ^ 2 ^ (j + 1)) ≤ 2 ^ 2 ^ j := by
  rw [maskedRetainedCount_eq_ncard]
  have hsub : Iio (2 ^ 2 ^ (j + 1)) ∩ F ⊆ ((Finset.range (2 ^ 2 ^ j) : Finset ℕ) : Set ℕ) := by
    rintro i ⟨hi, hiF⟩
    simp only [Finset.coe_range, mem_Iio] at hi ⊢
    by_contra hge
    exact hF i (Nat.le_of_not_lt hge) hi hiF
  calc (Iio (2 ^ 2 ^ (j + 1)) ∩ F).ncard ≤
        (((Finset.range (2 ^ 2 ^ j) : Finset ℕ) : Set ℕ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = 2 ^ 2 ^ j := by rw [Set.ncard_coe_finset, Finset.card_range]

theorem d6G_count_odd (t : ℕ) :
    maskedRetainedCount d6G (2 ^ 2 ^ (2 * t + 1 + 1)) ≤ 2 ^ 2 ^ (2 * t + 1) := by
  refine d6_count_le_of_block _ _ fun i hlo hhi hi => ?_
  have := hi.2
  unfold d6EvenBlock at this
  rw [d6_block_log hlo hhi] at this
  exact (Nat.not_even_iff_odd.mpr ⟨t, rfl⟩) this

theorem d6H_count_even (t : ℕ) :
    maskedRetainedCount d6H (2 ^ 2 ^ (2 * t + 1)) ≤ 2 ^ 2 ^ (2 * t) := by
  refine d6_count_le_of_block _ _ fun i hlo hhi hi => ?_
  have := hi.2
  unfold d6EvenBlock at this
  rw [d6_block_log hlo hhi] at this
  exact this ⟨t, by ring⟩

/-! ### Dimension computations -/

theorem gaugedLowerMinkowskiDimension_eq' {X : Type*} [MetricSpace X]
    (φ : GaugeFamily) (E : Set X) :
    gaugedLowerMinkowskiDimension φ E =
      ⨅ s : PositiveGaugeIndex,
        ⨅ (_ : liminf (fun r : ℝ => openBallCoveringNumber E r *
            (φ.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] 0) = 0),
          ENNReal.ofReal s.1 := rfl

theorem d6_powerGauge_weight (s : PositiveGaugeIndex) (r : ℝ≥0∞) :
    (powerGauge.gaugeAt s).weight r = r ^ s.1 := rfl

/-- Real-variable estimate: `2^T · 2^{-s(T²-1)} → 0`. -/
theorem d6_eventually_small (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      (2 : ℝ) ^ (T : ℝ) * (2 : ℝ) ^ (-(s * ((T : ℝ) ^ 2 - 1))) ≤ ε := by
  have h1 : ∀ᶠ T : ℕ in atTop, 2 / s ≤ (T : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h2 : ∀ᶠ T : ℕ in atTop, s - Real.logb 2 ε ≤ (T : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2] with T hT1 hT2
  rw [← Real.rpow_add (by norm_num)]
  have hT0 : 0 ≤ (T : ℝ) := T.cast_nonneg
  have hsT : 2 ≤ s * T := by
    have := mul_le_mul_of_nonneg_left hT1 hs.le
    rwa [mul_div_cancel₀ _ hs.ne'] at this
  have hexp : (T : ℝ) + -(s * ((T : ℝ) ^ 2 - 1)) ≤ Real.logb 2 ε := by
    nlinarith
  calc (2 : ℝ) ^ ((T : ℝ) + -(s * ((T : ℝ) ^ 2 - 1))) ≤ (2 : ℝ) ^ (Real.logb 2 ε) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ε := Real.rpow_logb (by norm_num) (by norm_num) hε

/-- A set inside a masked Cantor set whose free count is sparse at
infinitely many dyadic scales has lower Minkowski dimension zero. -/
theorem d6_lowerDim_eq_zero (P : Set CantorSeq) (F : Set ℕ) (hP : P ⊆ maskedCantor F)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hcount : ∀ᶠ k in atTop, maskedRetainedCount F (u k ^ 2) ≤ u k)
    (hpos : ∀ k, 2 ≤ u k) :
    gaugedLowerMinkowskiDimension powerGauge P = 0 := by
  rw [gaugedLowerMinkowskiDimension_eq']
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  rw [zero_add]
  let s : PositiveGaugeIndex := ⟨η, hη⟩
  have hsq : ∀ k, u k ≤ u k ^ 2 - 1 := fun k => by
    have h2 := hpos k
    have : 2 * u k ≤ u k ^ 2 := by nlinarith
    omega
  let N : ℕ → ℕ := fun k => u k ^ 2 - 1
  let ρ : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ N k
  have hρ : Tendsto ρ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => by
      simp only [ρ, mem_Ioi]; positivity⟩
    have hN : Tendsto N atTop atTop := tendsto_atTop_mono hsq hu
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hN
  have hlim : liminf (fun r : ℝ => openBallCoveringNumber P r *
      (powerGauge.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] 0) = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hsmall := hu.eventually (d6_eventually_small η hη (ε / 2) (by positivity))
    have hev : ∀ᶠ k in atTop,
        openBallCoveringNumber P (ρ k) *
          (powerGauge.gaugeAt s).weight (ENNReal.ofReal (ρ k)) ≤ ε := by
      filter_upwards [hsmall, hcount] with k hk hc
      have hNk : N k + 1 = u k ^ 2 := by
        have := hpos k
        have : 1 ≤ u k ^ 2 := Nat.one_le_pow _ _ (by omega)
        simp only [N]; omega
      have hlo : (1 / 2 : ℝ) ^ (N k + 1) < ρ k := by
        simp only [ρ]; exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hcov : openBallCoveringNumber P (ρ k) ≤ (2 : ℝ≥0∞) ^ u k := by
        refine (openBallCoveringNumber_mono hP _).trans ?_
        rw [d6_maskedCantor_openBallCoveringNumber hlo le_rfl, hNk]
        exact pow_le_pow_right₀ (by norm_num) hc
      have hw : (powerGauge.gaugeAt s).weight (ENNReal.ofReal (ρ k)) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(η * ((u k : ℝ) ^ 2 - 1)))) := by
        rw [d6_powerGauge_weight, ENNReal.ofReal_rpow_of_nonneg (by simp [ρ])
          (by exact_mod_cast hη.le)]
        congr 1
        have hcast : ((N k : ℕ) : ℝ) = (u k : ℝ) ^ 2 - 1 := by
          have : (N k : ℝ) + 1 = (u k : ℝ) ^ 2 := by exact_mod_cast hNk
          linarith
        simp only [ρ, s]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hcast, one_div,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        ring_nf
      calc openBallCoveringNumber P (ρ k) *
            (powerGauge.gaugeAt s).weight (ENNReal.ofReal (ρ k))
          ≤ (2 : ℝ≥0∞) ^ u k * ENNReal.ofReal ((2 : ℝ) ^ (-(η * ((u k : ℝ) ^ 2 - 1)))) := by
            rw [hw]; exact mul_le_mul_of_nonneg_right hcov bot_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((u k : ℕ) : ℝ) *
              (2 : ℝ) ^ (-(η * ((u k : ℝ) ^ 2 - 1)))) := by
            rw [ENNReal.ofReal_mul (by positivity), Real.rpow_natCast,
              ENNReal.ofReal_pow (by norm_num)]
            simp
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hk
        _ ≤ ε := by
            rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
            simp only [ENNReal.coe_toReal]
            linarith [ε.coe_nonneg]
    exact Filter.liminf_le_of_frequently_le' (hρ.frequently hev.frequently)
  calc (⨅ s : PositiveGaugeIndex,
        ⨅ (_ : liminf (fun r : ℝ => openBallCoveringNumber P r *
            (powerGauge.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] 0) = 0),
          ENNReal.ofReal s.1) ≤ ENNReal.ofReal s.1 := (iInf_le _ s).trans (iInf_le _ hlim)
    _ = η := by simp [s]

/-- A set whose open-ball covering numbers carry at least half the
dyadic scale exponent has lower Minkowski dimension at least `1/4`. -/
theorem d6_lowerDim_ge (E : Set CantorSeq)
    (h : ∀ (n : ℕ) (r : ℝ), (1 / 2 : ℝ) ^ (n + 1) < r → r ≤ (1 / 2 : ℝ) ^ n →
      ∃ k : ℕ, n ≤ 2 * k ∧ (2 : ℝ≥0∞) ^ k ≤ openBallCoveringNumber E r) :
    ENNReal.ofReal (1 / 4) ≤ gaugedLowerMinkowskiDimension powerGauge E := by
  rw [gaugedLowerMinkowskiDimension_eq']
  refine le_iInf₂ fun s hs => ?_
  by_contra hlt
  have hs4 : s.1 ≤ 1 / 4 := by
    by_contra h'
    exact hlt (ENNReal.ofReal_le_ofReal (le_of_lt (not_le.mp h')))
  have hone : (1 : ℝ≥0∞) ≤ liminf (fun r : ℝ => openBallCoveringNumber E r *
      (powerGauge.gaugeAt s).weight (ENNReal.ofReal r)) (𝓝[>] 0) := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / r) (y := (2 : ℝ))
      (by rw [le_div_iff₀ hr.1]; linarith [hr.2]) (by norm_num)
    have hr0 := hr.1
    have hlo : (1 / 2 : ℝ) ^ (n + 1) < r := by
      rw [one_div_pow, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hr0] at hn2; linarith
    have hhi : r ≤ (1 / 2 : ℝ) ^ n := by
      rw [one_div_pow, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hr0] at hn1; linarith
    have hn : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      norm_num at hhi
      linarith [hr.2]
    obtain ⟨k, hk, hcov⟩ := h n r hlo hhi
    have hw : ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℝ) * s.1))) ≤
        (powerGauge.gaugeAt s).weight (ENNReal.ofReal r) := by
      rw [d6_powerGauge_weight, ENNReal.ofReal_rpow_of_nonneg hr0.le s.2.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (2 : ℝ) ^ (-((n + 1 : ℝ) * s.1)) = ((1 / 2 : ℝ) ^ (n + 1)) ^ s.1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        push_cast; ring_nf
      rw [this]
      exact Real.rpow_le_rpow (by positivity) hlo.le s.2.le
    have hreal : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℝ) * s.1)) := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.one_le_rpow (by norm_num)
      have hk' : (n : ℝ) ≤ 2 * k := by exact_mod_cast hk
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hs0 := s.2
      nlinarith
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℝ) * s.1))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = (2 : ℝ≥0∞) ^ k * ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℝ) * s.1))) := by
          rw [ENNReal.ofReal_mul (by positivity), Real.rpow_natCast,
            ENNReal.ofReal_pow (by norm_num)]
          simp
      _ ≤ openBallCoveringNumber E r *
            (powerGauge.gaugeAt s).weight (ENNReal.ofReal r) :=
          mul_le_mul' hcov hw
  rw [hs] at hone
  exact absurd hone (by simp)

/-! ### The counterexample set -/

/-- Zero off `G` after a leading `0`, zero off `H` after a leading `1`. -/
def d6E : Set CantorSeq :=
  {x | ∀ i, 1 ≤ i → (x 0 = false → i ∈ d6G ∨ x i = false) ∧
    (x 0 = true → i ∈ d6H ∨ x i = false)}

theorem d6_masked_G_subset : maskedCantor d6G ⊆ d6E := by
  intro x hx i hi
  have h0 : x 0 = false := hx 0 (fun h => by simp [d6G] at h)
  refine ⟨fun _ => ?_, fun h => by simp [h0] at h⟩
  by_cases hiG : i ∈ d6G
  · exact Or.inl hiG
  · exact Or.inr (hx i hiG)

/-- Set the leading bit. -/
def d6SetHead (x : CantorSeq) : CantorSeq :=
  fun i => if i = 0 then true else x i

theorem d6_masked_H_subset : maskedCantor d6H ⊆ d6ClearHead '' d6E := by
  intro y hy
  have h0 : y 0 = false := hy 0 (fun h => by simp [d6H] at h)
  refine ⟨d6SetHead y, ?_, ?_⟩
  · intro i hi
    have hi0 : i ≠ 0 := by omega
    refine ⟨fun h => by simp [d6SetHead] at h, fun _ => ?_⟩
    by_cases hiH : i ∈ d6H
    · exact Or.inl hiH
    · exact Or.inr (by simp [d6SetHead, hi0, hy i hiH])
  · funext i
    by_cases hi : i = 0
    · subst hi; simp [d6ClearHead, h0]
    · simp [d6ClearHead, d6SetHead, hi]

theorem d6_piece_subset {x : CantorSeq} (_hx : x ∈ d6E) :
    d6E ∩ ball x 1 ⊆ maskedCantor (insert 0 d6G) ∨
      d6E ∩ ball x 1 ⊆ maskedCantor (insert 0 d6H) := by
  have hhead : ∀ y ∈ ball x 1, y 0 = x 0 := by
    intro y hy
    have : dist y x < (1 / 2 : ℝ) ^ 0 := by simpa using mem_ball.mp hy
    exact PiNat.apply_eq_of_dist_lt this le_rfl
  cases hx0 : x 0
  · left
    rintro y ⟨hyE, hyb⟩ i hi
    have hy0 : y 0 = false := (hhead y hyb).trans hx0
    have hi1 : 1 ≤ i := by
      by_contra h; exact hi (by simp [show i = 0 by omega])
    rcases (hyE i hi1).1 hy0 with hG | hz
    · exact absurd (mem_insert_of_mem _ hG) hi
    · exact hz
  · right
    rintro y ⟨hyE, hyb⟩ i hi
    have hy0 : y 0 = true := (hhead y hyb).trans hx0
    have hi1 : 1 ≤ i := by
      by_contra h; exact hi (by simp [show i = 0 by omega])
    rcases (hyE i hi1).2 hy0 with hH | hz
    · exact absurd (mem_insert_of_mem _ hH) hi
    · exact hz

theorem d6E_isCompact : IsCompact d6E := by
  refine IsClosed.isCompact ?_
  have : d6E = ⋂ i, {x : CantorSeq | 1 ≤ i → (x 0 = false → i ∈ d6G ∨ x i = false) ∧
      (x 0 = true → i ∈ d6H ∨ x i = false)} := by
    ext x; simp [d6E]
  rw [this]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous (fun x : CantorSeq => (x 0, x i)) :=
    (continuous_apply 0).prodMk (continuous_apply i)
  exact (isClosed_discrete {p : Bool × Bool | 1 ≤ i → (p.1 = false → i ∈ d6G ∨ p.2 = false) ∧
      (p.1 = true → i ∈ d6H ∨ p.2 = false)}).preimage hc

theorem d6E_nonempty : d6E.Nonempty :=
  ⟨fun _ => false, fun i _ => ⟨fun _ => Or.inr rfl, fun h => by simp at h⟩⟩

theorem d6_two_le (j : ℕ) : 2 ≤ 2 ^ 2 ^ j :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow (n := j)))

theorem d6_tendsto (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k) :
    Tendsto (fun k => 2 ^ 2 ^ f k) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ 2 ^ 2 ^ f k := Nat.pow_le_pow_right (by norm_num)
    ((hf k).trans (Nat.lt_two_pow_self).le)
  exact (h1.trans_le h2).le

theorem d6_sq (j : ℕ) : (2 ^ 2 ^ j) ^ 2 = 2 ^ 2 ^ (j + 1) := by
  rw [← pow_mul, pow_succ]

theorem d6_lowerDim_piece_G (P : Set CantorSeq) (hP : P ⊆ maskedCantor (insert 0 d6G)) :
    gaugedLowerMinkowskiDimension powerGauge P = 0 := by
  refine d6_lowerDim_eq_zero P _ hP (fun k => 2 ^ 2 ^ (2 * k + 1))
    (d6_tendsto _ fun k => by omega) (Eventually.of_forall fun t => ?_)
    (fun k => d6_two_le _)
  rw [d6_sq]
  refine d6_count_le_of_block _ _ fun i hlo hhi hi => ?_
  have hpos : 0 < 2 ^ 2 ^ (2 * t + 1) := by positivity
  rcases hi with h0 | hG
  · omega
  · have := hG.2
    unfold d6EvenBlock at this
    rw [d6_block_log hlo hhi] at this
    exact (Nat.not_even_iff_odd.mpr ⟨t, rfl⟩) this

theorem d6_lowerDim_piece_H (P : Set CantorSeq) (hP : P ⊆ maskedCantor (insert 0 d6H)) :
    gaugedLowerMinkowskiDimension powerGauge P = 0 := by
  refine d6_lowerDim_eq_zero P _ hP (fun k => 2 ^ 2 ^ (2 * k))
    (d6_tendsto _ fun k => by omega) (Eventually.of_forall fun t => ?_)
    (fun k => d6_two_le _)
  rw [d6_sq]
  refine d6_count_le_of_block _ _ fun i hlo hhi hi => ?_
  have hpos : 0 < 2 ^ 2 ^ (2 * t) := by positivity
  rcases hi with h0 | hH
  · omega
  · have := hH.2
    unfold d6EvenBlock at this
    rw [d6_block_log hlo hhi] at this
    exact this ⟨t, by ring⟩

theorem d6E_lowerDim_ge : ENNReal.ofReal (1 / 4) ≤ gaugedLowerMinkowskiDimension powerGauge d6E := by
  refine d6_lowerDim_ge d6E fun n r hlo hhi => ?_
  have hG : (2 : ℝ≥0∞) ^ maskedRetainedCount d6G (n + 1) ≤ openBallCoveringNumber d6E r := by
    rw [← d6_maskedCantor_openBallCoveringNumber hlo hhi]
    exact openBallCoveringNumber_mono d6_masked_G_subset r
  have hH : (2 : ℝ≥0∞) ^ maskedRetainedCount d6H (n + 1) ≤ openBallCoveringNumber d6E r := by
    rw [← d6_maskedCantor_openBallCoveringNumber hlo hhi]
    exact openBallCoveringNumber_le_of_nonexpanding d6ClearHead d6ClearHead_dist
      d6_masked_H_subset r
  have hsum := d6_count_add (n + 1) (by omega)
  by_cases hle : maskedRetainedCount d6H (n + 1) ≤ maskedRetainedCount d6G (n + 1)
  · exact ⟨_, by omega, hG⟩
  · exact ⟨_, by omega, hH⟩

/-- **Lutz–Lutz–Mayordomo, Lemma D.6, lower clause, is false for nonempty
compact sets.** In Cantor space with its standard ultrametric and the
power gauge family, the compact set `d6E` has lower Minkowski dimension at
least `1/4`, while its intersection with the open unit ball around any of
its points has lower Minkowski dimension `0`. -/
theorem lutzLutzMayordomo_lemmaD6_lower_nonempty_counterexample :
    IsCompact d6E ∧ d6E.Nonempty ∧
      ENNReal.ofReal (1 / 4) ≤ gaugedLowerMinkowskiDimension powerGauge d6E ∧
      (∀ x ∈ d6E, gaugedLowerMinkowskiDimension powerGauge (d6E ∩ ball x 1) = 0) ∧
      ¬ ∃ x ∈ d6E, ∀ r : ℝ, 0 < r →
        gaugedLowerMinkowskiDimension powerGauge (d6E ∩ ball x r) =
          gaugedLowerMinkowskiDimension powerGauge d6E := by
  have hpiece : ∀ x ∈ d6E, gaugedLowerMinkowskiDimension powerGauge (d6E ∩ ball x 1) = 0 := by
    intro x hx
    rcases d6_piece_subset hx with h | h
    · exact d6_lowerDim_piece_G _ h
    · exact d6_lowerDim_piece_H _ h
  refine ⟨d6E_isCompact, d6E_nonempty, d6E_lowerDim_ge, hpiece, ?_⟩
  rintro ⟨x, hx, hall⟩
  have h1 := hall 1 one_pos
  rw [hpiece x hx] at h1
  have h2 := d6E_lowerDim_ge
  rw [← h1] at h2
  norm_num at h2

/-- The printed lower clause of Lemma D.6, for the power gauge family and
nonempty compact subsets of metric spaces, is false. -/
theorem lutzLutzMayordomo_lemmaD6_lower_printed_false :
    ¬ ∀ (X : Type) [MetricSpace X] (E : Set X), IsCompact E → E.Nonempty →
      ∃ x ∈ E, ∀ r : ℝ, 0 < r →
        gaugedLowerMinkowskiDimension powerGauge (E ∩ ball x r) =
          gaugedLowerMinkowskiDimension powerGauge E := by
  intro h
  obtain ⟨hc, hne, -, -, hno⟩ := lutzLutzMayordomo_lemmaD6_lower_nonempty_counterexample
  exact hno (h CantorSeq d6E hc hne)

end

end Kolmogorov.PointToSet
