/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.AnchoredHyperspace
import EffectiveDimension.Hyperspace.GaugedMinkowskiCriticalIndex
import EffectiveDimension.Hyperspace.JumpScaleComparison
import EffectiveDimension.Hyperspace.LocalUpperMinkowski

/-!
# Local fullness of the anchored hyperspace

Lutz, Lutz and Mayordomo (2023), Theorem 5.2, repaired proof, equations (4.17)–(4.23).

Let `Ψ` be the jump of a gauge family `φ`, let `E` be compact and let `x ∈ E` be a point at
which `E` is locally full: every ball about `x` meets `E` in a set of upper `φ`-Minkowski
dimension `d`. Then every nonempty relatively open part `U` of the anchored hyperspace has
upper `Ψ`-Minkowski dimension at least any `b < d`. The proof deletes the part of a member `K ∈ U`
near `x` and adds back an arbitrary subset of a separated net around `x`; this yields
`2^(|P|-1)` members of `U` pairwise far apart, while a net of `r`-scale carries
`|P| ≥ N(V, 8r)` points, which beats `1/φ_u(r)` by the cross-parameter scale condition.
-/

namespace Kolmogorov.PointToSet

open Filter Metric TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- Arithmetic of the exponent comparison: a large net beats the reciprocal of the jump
argument. Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention),
equation (4.23). -/
theorem one_le_two_rpow_sub_one_sub_inv_mul {n : ℕ} {c q s : ℝ} (hn : 1 ≤ n) (hc : 0 < c)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hNs : c < n * s) (hs : s ≤ c / 2 * q) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) - 1) + -(1 : ℝ) / q) := by
  have h1 : c < n * (c / 2 * q) := lt_of_lt_of_le hNs (by gcongr)
  have h2 : 2 < n * q := by
    have : c * 2 < c * (n * q) := by nlinarith
    exact lt_of_mul_lt_mul_left this hc.le
  have h3 : (2 : ℝ) / q < n := by rw [div_lt_iff₀ hq0]; exact h2
  have h4 : (1 : ℝ) ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
  have h5 : 0 ≤ ((n : ℝ) - 1) + -(1 : ℝ) / q := by
    have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
    have h6 : -(1 : ℝ) / q = -(1 / q) := by ring
    rw [h6]
    linarith
  exact Real.one_le_rpow (by norm_num) h5

/-- Frequent smallness at scale `8r` transfers from frequent smallness at scale `r`.
Lutz–Lutz–Mayordomo (2023), Theorem 5.2 (specified-radius convention). -/
theorem frequently_nhdsGT_zero_mul_left {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ ρ in 𝓝[>] (0 : ℝ), P ρ) : ∃ᶠ r in 𝓝[>] (0 : ℝ), P (c * r) := by
  intro hev
  have h2 := eventually_nhdsGT_zero_mul_left (inv_pos.mpr hc) hev
  refine h (h2.mono fun ρ hρ => ?_)
  simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using hρ

/-- **Local fullness of the anchored hyperspace.** Lutz–Lutz–Mayordomo (2023), Theorem 5.2
(specified-radius convention), equation (4.17). -/
theorem ofReal_le_gaugedUpperMinkowskiDimension_anchored {φ Ψ : GaugeFamily}
    (hJ : IsJumpOf φ Ψ)
    (hφ : ∀ u t : PositiveGaugeIndex, u.1 < t.1 → ∀ c : ℝ≥0, 0 < c →
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (φ.gaugeAt t).weight (ENNReal.ofReal (8 * r)) ≤
        (c : ℝ≥0∞) * (φ.gaugeAt u).weight (ENNReal.ofReal r))
    {E : Set X} (hE : IsCompact E) {x : X} (hx : x ∈ E)
    (hloc : ∀ a : ℝ, 0 < a →
      gaugedUpperMinkowskiDimension φ E ≤ gaugedUpperMinkowskiDimension φ (E ∩ ball x a))
    {b : ℝ} (hb : ENNReal.ofReal b < gaugedUpperMinkowskiDimension φ E)
    {U : Set (NonemptyCompacts X)} (hU : IsOpen U)
    (hne : (U ∩ anchoredHyperspace E x).Nonempty) :
    ENNReal.ofReal b ≤ gaugedUpperMinkowskiDimension Ψ (U ∩ anchoredHyperspace E x) := by
  classical
  refine le_gaugedUpperMinkowskiDimension_of_limsup_ne_zero Ψ _ b fun u hu hlim => ?_
  obtain ⟨K, hKU, hKE, hxK⟩ := hne
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU K hKU
  -- an intermediate index `t`
  obtain ⟨t, -, hbt, htd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
  have hbt' : b < t := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (by linarith [u.2] : 0 ≤ b)).mp hbt)
  have ht0 : 0 < t := lt_of_le_of_lt (u.2.le.trans hu) hbt'
  let tt : PositiveGaugeIndex := ⟨t, ht0⟩
  have hut : u.1 < tt.1 := lt_of_le_of_lt hu hbt'
  -- the local piece around `x`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = η / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  set V : Set X := E ∩ ball x (a / 4) with hV
  have hVd : ENNReal.ofReal t < gaugedUpperMinkowskiDimension φ V :=
    htd.trans_le (hloc (a / 4) (by positivity))
  have hV0 := limsup_ne_zero_of_lt_gaugedUpperMinkowskiDimension φ V hVd tt le_rfl
  obtain ⟨c, hc0, hclt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hV0)
  have hcpos : 0 < c := by exact_mod_cast hc0
  have hfreq0 := frequently_lt_of_lt_limsup (by isBoundedDefault) hclt
  have hfreq := frequently_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 8) hfreq0
  -- eventual estimates
  have hEa : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ a / 32 :=
    (eventually_le_nhds (by positivity : (0 : ℝ) < a / 32)).filter_mono nhdsWithin_le_nhds
  have hEb := hφ u tt hut (c / 2) (by positivity)
  have hEc : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (φ.gaugeAt u).weight (ENNReal.ofReal r) < 1 :=
    (φ.gaugeAt u).weight_tendsto_zero_ofReal.eventually (gt_mem_nhds one_pos)
  have hev := hEa.and (hEb.and (hEc.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))))
  have hfinal : ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ openBallCoveringNumber (U ∩ anchoredHyperspace E x) r *
        (Ψ.gaugeAt u).weight (ENNReal.ofReal r) := by
    refine (hfreq.and_eventually hev).mono ?_
    rintro r ⟨hQ, hra, hrb, hrc, hr0⟩
    have hr : 0 < r := hr0
    have hρ : (0 : ℝ) < 8 * r := by positivity
    -- a net of `V` at scale `8 r` containing `x`
    obtain ⟨B, hB⟩ := exists_bound_separated_of_isCompact hE hρ
    have hxV : x ∈ V := ⟨hx, mem_ball_self (by positivity)⟩
    obtain ⟨P, hPV, hxP, hsep, hcov⟩ := exists_separated_net V hxV hρ B
      (fun P hP _ hs => hB V Set.inter_subset_left P hP hs)
    have hPx : ∀ p ∈ P, dist p x ≤ a / 4 := fun p hp => (mem_ball.mp (hPV hp).2).le
    have hPE : (↑P : Set X) ⊆ E := fun p hp => (hPV hp).1
    have hnet := openBallCoveringNumber_le_of_net P hcov
    -- the family of replaced sets
    have hS : ∀ I : Finset X, I ⊆ P.erase x → replaceNear K x a I ∈ U ∩ anchoredHyperspace E x := by
      intro I hI
      have hIP : ∀ i ∈ I, i ∈ P := fun i hi => Finset.mem_of_mem_erase (hI hi)
      refine ⟨hball ?_, mem_anchoredHyperspace.mpr ⟨?_, mem_replaceNear_self K x a I⟩⟩
      · rw [mem_ball]
        exact lt_of_le_of_lt (dist_replaceNear_le hxK ha0.le
          (fun i hi => (hPx i (hIP i hi)).trans (by linarith))) (by rw [ha]; linarith)
      · exact replaceNear_subset hKE hx (fun i hi => hPE (hIP i hi))
    have hcover := two_pow_le_openBallCoveringNumber_of_replaceNear (K := K) hr
      (by linarith) P hxP hPx hsep _ hS
    -- the arithmetic
    have hn1 : 1 ≤ P.card := Finset.card_pos.mpr ⟨x, hxP⟩
    have hwt := (φ.gaugeAt tt).pos_finite (ENNReal.ofReal (8 * r)) (ENNReal.ofReal_pos.mpr hρ)
      ENNReal.ofReal_lt_top
    have hwu := (φ.gaugeAt u).pos_finite (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
      ENNReal.ofReal_lt_top
    set wt := (φ.gaugeAt tt).weight (ENNReal.ofReal (8 * r)) with hwtdef
    set wu := (φ.gaugeAt u).weight (ENNReal.ofReal r) with hwudef
    have hQ' : (c : ℝ≥0∞) < (P.card : ℝ≥0∞) * wt :=
      hQ.trans_le (by gcongr)
    have hQr : (c : ℝ) < P.card * wt.toReal := by
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hwt.2.ne)).mpr hQ'
      simpa [ENNReal.toReal_mul] using h1
    have hwtu : wt.toReal ≤ (c : ℝ) / 2 * wu.toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hwu.2.ne) hrb
      simpa [ENNReal.toReal_mul] using h1
    have hq0 : 0 < wu.toReal := ENNReal.toReal_pos hwu.1.ne' hwu.2.ne
    have hq1 : wu.toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hrc.le
      simpa using this
    have hreal := one_le_two_rpow_sub_one_sub_inv_mul hn1 (by exact_mod_cast hcpos) hq0 hq1
      hQr hwtu
    -- assemble
    have hjump := hJ u r hr
    rw [← hwudef] at hjump
    rw [hjump]
    calc (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (P.card - 1) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℝ) / wu.toReal)) := by
          have h2 : (2 : ℝ≥0∞) ^ (P.card - 1) = ENNReal.ofReal ((2 : ℝ) ^ (P.card - 1)) := by
            rw [ENNReal.ofReal_pow (by norm_num)]
            simp
          rw [h2, ← ENNReal.ofReal_mul (by positivity)]
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : (2 : ℝ) ^ (P.card - 1) * (2 : ℝ) ^ (-(1 : ℝ) / wu.toReal) =
              (2 : ℝ) ^ (((P.card : ℝ) - 1) + -(1 : ℝ) / wu.toReal) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one]
          rw [h3]
          exact hreal
      _ ≤ openBallCoveringNumber (U ∩ anchoredHyperspace E x) r *
          ENNReal.ofReal ((2 : ℝ) ^ (-(1 : ℝ) / wu.toReal)) := by gcongr
  -- a frequent lower bound contradicts vanishing limsup
  have hlt : limsup (fun r : ℝ => openBallCoveringNumber (U ∩ anchoredHyperspace E x) r *
      (Ψ.gaugeAt u).weight (ENNReal.ofReal r)) (𝓝[>] (0 : ℝ)) < 1 := by
    rw [hlim]; exact zero_lt_one
  exact hfinal (( eventually_lt_of_limsup_lt hlt).mono fun r hr => not_le.mpr hr)

end Kolmogorov.PointToSet
