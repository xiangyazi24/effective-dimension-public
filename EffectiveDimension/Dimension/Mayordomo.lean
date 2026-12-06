/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.Gale
import KolmogorovMathlib.AlgorithmicStatistics.TwoPart.PaperTheorems
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Prefix-free complexity and constructive dimension

For an optimal prefix decompressor, the natural-number complexity of a
finite Boolean word agrees with its extended-natural prefix complexity.
The exponential weight of this complexity gives the pointwise lower
bound for the constructive exact prefix-machine gale.

The headline results are the upper bounds of Mayordomo's theorem:
for an optimal prefix decompressor `U`, the constructive dimension of a
Cantor sequence is at most its lower asymptotic prefix-free complexity
rate (`cdim_le_lowerComplexityRate`), and its constructive strong
dimension is at most the upper rate (`cDim_le_upperComplexityRate`).
The proofs use the prefix-machine gale at rational exponents above the
rate, together with generic liminf/limsup lemmas for length-normalized
natural-number sequences.

References: Mayordomo (2002); Lutz (2003), Corollary 6.3;
Athreya–Hitchcock–Lutz–Mayordomo (2007), Corollary 6.2.
-/

namespace Kolmogorov.Gale

open Kolmogorov
open scoped ENNReal Topology

/-- Optimal prefix-free complexity is finite in the empty context.
See Lutz (2003), Corollary 6.3. -/
theorem KP_empty_ne_top_of_optimal
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (w : BitString) :
    KP U w [] ≠ ⊤ :=
  Kolmogorov.KP_ne_top_of_optimal U hU w []

/-- The natural-number prefix complexity embeds as the actual
extended-natural prefix complexity for an optimal machine.
See Mayordomo (2002) and Lutz (2003), Corollary 6.3. -/
theorem wordComplexity_eq_KP
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (w : BitString) :
    (wordComplexity U w : ENat) = KP U w [] := by
  change ((KP U w []).toNat : ENat) = KP U w []
  exact ENat.natCast_toNat (KP_empty_ne_top_of_optimal U hU w)

/-- The finite-word complexity has the same value after embedding
in the extended nonnegative reals.
See Lutz (2003), Corollary 6.3. -/
theorem wordComplexity_cast_eq_KP
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (w : BitString) :
    (wordComplexity U w : Capital) = (KP U w [] : Capital) := by
  have h := congrArg (fun k : ENat => (k : Capital))
    (wordComplexity_eq_KP U hU w)
  simpa only [ENat.toENNReal_coe] using h

/-- The prefix-complexity weight is exactly the negative
binary exponential of the natural-number complexity.
See Lutz (2003), Corollary 6.3. -/
theorem prefixComplexityWeight_eq_inv_two_pow_wordComplexity
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (w : BitString) :
    prefixComplexityWeight U w =
      (2 : Capital)⁻¹ ^ wordComplexity U w := by
  change complexityWeight (KP U w []) =
    (2 : Capital)⁻¹ ^ wordComplexity U w
  rw [← wordComplexity_eq_KP U hU w, complexityWeight_coe]

/-- The exact prefix-machine gale dominates the exponential
weight of the finite-word complexity.
See Lutz (2003), Corollary 6.3, and
Athreya–Hitchcock–Lutz–Mayordomo (2007), Corollary 6.2. -/
theorem prefixGale_wordComplexity_lower
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (s : ℚ) (w : BitString) :
    scale (s : ℝ) w.length *
        (2 : Capital)⁻¹ ^ wordComplexity U w ≤
      prefixGale U s w := by
  simpa only [prefixComplexityWeight_eq_inv_two_pow_wordComplexity U hU w]
    using prefixGale_complexity_lower U s w

/-- A complexity saving of at least δ bits yields a gale
capital of at least 2^δ.
See Lutz (2003), Corollary 6.3, and
Athreya–Hitchcock–Lutz–Mayordomo (2007), Corollary 6.2. -/
theorem prefixGale_ge_two_rpow_of_complexity_le
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (s : ℚ) (w : BitString) (δ : ℝ)
    (h : (wordComplexity U w : ℝ) + δ ≤
      (s : ℝ) * (w.length : ℝ)) :
    (2 : Capital) ^ δ ≤ prefixGale U s w := by
  have hexp : δ ≤
      (s : ℝ) * (w.length : ℝ) -
        (wordComplexity U w : ℝ) := by
    linarith
  have hpow :
      (2 : Capital) ^ δ ≤
        (2 : Capital) ^
          ((s : ℝ) * (w.length : ℝ) -
            (wordComplexity U w : ℝ)) :=
    ENNReal.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : Capital) ≤ 2) hexp
  calc
    (2 : Capital) ^ δ ≤
        (2 : Capital) ^
          ((s : ℝ) * (w.length : ℝ) -
            (wordComplexity U w : ℝ)) := hpow
    _ = scale (s : ℝ) w.length *
          (2 : Capital)⁻¹ ^ wordComplexity U w := by
        rw [scale_eq_two_rpow,
          ENNReal.rpow_sub _ _ (by norm_num) (by norm_num),
          ENNReal.rpow_natCast, div_eq_mul_inv, ENNReal.inv_pow]
    _ ≤ prefixGale U s w :=
      prefixGale_wordComplexity_lower U hU s w


/-- Length-normalized natural complexity, with the extended-real
convention at length zero. See Lutz (2003), Corollary 6.3. -/
noncomputable def natRate (a : ℕ → ℕ) (n : ℕ) : Capital :=
  (a n : Capital) / (n : Capital)

private theorem natRate_eq_ofReal_div
    (a : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    natRate a n = ENNReal.ofReal ((a n : ℝ) / (n : ℝ)) := by
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simp only [natRate, ENNReal.ofReal_div_of_pos hnreal,
    ENNReal.ofReal_natCast]

private theorem natRate_lt_iff_linear_lt
    (a : ℕ → ℕ) (n : ℕ) (t : ℝ) (hn : 0 < n) :
    natRate a n < ENNReal.ofReal t ↔
      (a n : ℝ) < t * (n : ℝ) := by
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [natRate_eq_ofReal_div a n hn,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (div_nonneg (by positivity) hnreal.le)]
  exact div_lt_iff₀ hnreal

private theorem natRate_le_of_linear_le
    (a : ℕ → ℕ) (n : ℕ) (t : ℝ) (hn : 0 < n)
    (h : (a n : ℝ) ≤ t * (n : ℝ)) :
    natRate a n ≤ ENNReal.ofReal t := by
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : (a n : ℝ) / (n : ℝ) ≤ t :=
    (div_le_iff₀ hnreal).mpr h
  rw [natRate_eq_ofReal_div a n hn]
  exact ENNReal.ofReal_le_ofReal hdiv

/-- A strict liminf upper threshold gives arbitrarily late
strictly sublinear-complexity inequalities.
See Mayordomo (2002) and Lutz (2003), Corollary 6.3. -/
theorem frequently_real_lt_of_liminf_natRate_lt
    (a : ℕ → ℕ) (t : ℝ)
    (h : Filter.liminf (natRate a) Filter.atTop <
      ENNReal.ofReal t) :
    ∃ᶠ n : ℕ in Filter.atTop, (a n : ℝ) < t * (n : ℝ) := by
  have hf :
      ∃ᶠ n : ℕ in Filter.atTop,
        natRate a n < ENNReal.ofReal t :=
    Filter.frequently_lt_of_liminf_lt
      (by isBoundedDefault) h
  exact (hf.and_eventually (Filter.eventually_ge_atTop (1 : ℕ))).mono
    (fun n hn => (natRate_lt_iff_linear_lt a n t (by omega)).mp hn.1)

/-- A strict limsup upper threshold gives an eventual
strictly sublinear-complexity inequality.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Corollary 6.2. -/
theorem eventually_real_lt_of_limsup_natRate_lt
    (a : ℕ → ℕ) (t : ℝ)
    (h : Filter.limsup (natRate a) Filter.atTop <
      ENNReal.ofReal t) :
    ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) < t * (n : ℝ) := by
  have he :
      ∀ᶠ n : ℕ in Filter.atTop,
        natRate a n < ENNReal.ofReal t :=
    Filter.eventually_lt_of_limsup_lt h
  filter_upwards [he, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hnpos
  exact (natRate_lt_iff_linear_lt a n t (by omega)).mp hn

private theorem eventually_const_le_mul_nat
    (c δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, c ≤ δ * (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / δ)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : c / δ ≤ (n : ℝ) := (hN.trans_le hnreal).le
  have hmul := (div_le_iff₀ hδ).mp hdiv
  simpa only [mul_comm] using hmul

/-- Arbitrarily late affine complexity bounds at every exponent
above t force the lower complexity rate to be at most t.
The constant is independent of the length.
See Mayordomo (2002) and Lutz (2003), Corollary 6.3. -/
theorem liminf_natRate_le_of_frequently_linear_slack
    (a : ℕ → ℕ) (t c : ℝ)
    (h : ∀ u : ℝ, t < u →
      ∃ᶠ n : ℕ in Filter.atTop,
        (a n : ℝ) ≤ u * (n : ℝ) + c) :
    Filter.liminf (natRate a) Filter.atTop ≤
      ENNReal.ofReal t := by
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro y hy
  by_cases hy_top : y = ⊤
  · simp [hy_top]
  have hreal : (ENNReal.ofReal t).toReal < y.toReal :=
    (ENNReal.toReal_lt_toReal (by simp) hy_top).mpr hy
  have ht_le : t ≤ (ENNReal.ofReal t).toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  have hty : t < y.toReal := lt_of_le_of_lt ht_le hreal
  let u : ℝ := (t + y.toReal) / 2
  have htu : t < u := by dsimp [u]; linarith
  have huy : u < y.toReal := by dsimp [u]; linarith
  have hδ : 0 < y.toReal - u := sub_pos.mpr huy
  have hfrequent : ∃ᶠ n : ℕ in Filter.atTop,
      natRate a n ≤ ENNReal.ofReal y.toReal := by
    have hf := h u htu
    have hc := eventually_const_le_mul_nat c (y.toReal - u) hδ
    have hp := Filter.eventually_ge_atTop (1 : ℕ)
    exact (hf.and_eventually (hc.and hp)).mono (fun n hn => by
      apply natRate_le_of_linear_le a n y.toReal (by omega)
      nlinarith [hn.1, hn.2.1])
  calc
    Filter.liminf (natRate a) Filter.atTop ≤
        ENNReal.ofReal y.toReal :=
      Filter.liminf_le_of_frequently_le' hfrequent
    _ = y := ENNReal.ofReal_toReal hy_top

/-- Eventual affine complexity bounds at every exponent
above t force the upper complexity rate to be at most t.
See Athreya–Hitchcock–Lutz–Mayordomo (2007),
Corollary 6.2. -/
theorem limsup_natRate_le_of_eventually_linear_slack
    (a : ℕ → ℕ) (t c : ℝ)
    (h : ∀ u : ℝ, t < u →
      ∀ᶠ n : ℕ in Filter.atTop,
        (a n : ℝ) ≤ u * (n : ℝ) + c) :
    Filter.limsup (natRate a) Filter.atTop ≤
      ENNReal.ofReal t := by
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro y hy
  by_cases hy_top : y = ⊤
  · simp [hy_top]
  have hreal : (ENNReal.ofReal t).toReal < y.toReal :=
    (ENNReal.toReal_lt_toReal (by simp) hy_top).mpr hy
  have ht_le : t ≤ (ENNReal.ofReal t).toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  have hty : t < y.toReal := lt_of_le_of_lt ht_le hreal
  let u : ℝ := (t + y.toReal) / 2
  have htu : t < u := by dsimp [u]; linarith
  have huy : u < y.toReal := by dsimp [u]; linarith
  have hδ : 0 < y.toReal - u := sub_pos.mpr huy
  have heventual : ∀ᶠ n : ℕ in Filter.atTop,
      natRate a n ≤ ENNReal.ofReal y.toReal := by
    have hf := h u htu
    have hc := eventually_const_le_mul_nat c (y.toReal - u) hδ
    have hp := Filter.eventually_ge_atTop (1 : ℕ)
    exact (hf.and (hc.and hp)).mono (fun n hn => by
      apply natRate_le_of_linear_le a n y.toReal (by omega)
      nlinarith [hn.1, hn.2.1])
  calc
    Filter.limsup (natRate a) Filter.atTop ≤
        ENNReal.ofReal y.toReal :=
      Filter.limsup_le_of_le (by isBoundedDefault) heventual
    _ = y := ENNReal.ofReal_toReal hy_top

private theorem exists_rat_ofReal_between
    {x y : Capital} (hxy : x < y) :
    ∃ q : ℚ,
      x < ENNReal.ofReal (q : ℝ) ∧
      ENNReal.ofReal (q : ℝ) ≤ y := by
  have hx : x ≠ ⊤ := hxy.ne_top
  by_cases hy : y = ⊤
  · have hlarge : x.toReal < x.toReal + 1 := by linarith
    obtain ⟨q, hq, _⟩ := exists_rat_btwn hlarge
    refine ⟨q, ?_, by rw [hy]; exact le_top⟩
    rw [← ENNReal.ofReal_toReal hx]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by positivity)).mpr hq
  · have hreal : x.toReal < y.toReal :=
      (ENNReal.toReal_lt_toReal hx hy).mpr hxy
    obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn hreal
    refine ⟨q, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hx]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by positivity)).mpr hqx
    · exact ENNReal.ofReal_le_of_le_toReal hqy.le

/-- Rational supergale exponents suffice to bound constructive
dimension from above, including when the comparison bound is infinite.
See Lutz (2003), Corollary 6.3. -/
theorem cdim_le_of_rational_witness
    (S : CantorSeq) (x : Capital)
    (h : ∀ t : ℚ, x < ENNReal.ofReal (t : ℝ) →
      ∃ d : BitString → Capital,
        IsSupergale (t : ℝ) d ∧ Constructive d ∧ Succeeds d S) :
    cdim S ≤ x := by
  by_cases hx : x = ⊤
  · simp [hx]
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro y hxy
  obtain ⟨t, hxt, hty⟩ := exists_rat_ofReal_between hxy
  obtain ⟨d, hd, hc, hw⟩ := h t hxt
  have hdim : cdim S ≤ ENNReal.ofReal (t : ℝ) := by
    unfold cdim
    exact iInf_le_of_le (t : ℝ)
      (iInf_le_of_le hd.1
        (iInf_le _ ⟨d, hd, hc, hw⟩))
  exact hdim.trans hty

/-- Rational strong-success witnesses suffice to bound
constructive strong dimension from above.
See Athreya–Hitchcock–Lutz–Mayordomo (2007),
Corollary 6.2. -/
theorem cDim_le_of_rational_witness
    (S : CantorSeq) (x : Capital)
    (h : ∀ t : ℚ, x < ENNReal.ofReal (t : ℝ) →
      ∃ d : BitString → Capital,
        IsSupergale (t : ℝ) d ∧ Constructive d ∧
          StronglySucceeds d S) :
    cDim S ≤ x := by
  by_cases hx : x = ⊤
  · simp [hx]
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro y hxy
  obtain ⟨t, hxt, hty⟩ := exists_rat_ofReal_between hxy
  obtain ⟨d, hd, hc, hw⟩ := h t hxt
  have hdim : cDim S ≤ ENNReal.ofReal (t : ℝ) := by
    unfold cDim
    exact iInf_le_of_le (t : ℝ)
      (iInf_le_of_le hd.1
        (iInf_le _ ⟨d, hd, hc, hw⟩))
  exact hdim.trans hty

private theorem eventually_le_two_rpow_length
    (δ : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (B : Capital) ≤ (2 : Capital) ^ (δ * (n : ℝ)) := by
  have hlinear :
      Filter.Tendsto (fun n : ℕ => δ * (n : ℝ))
        Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv : b / δ ≤ (n : ℝ) := (hN.trans_le hnreal).le
    have hmul := (div_le_iff₀ hδ).mp hdiv
    simpa only [mul_comm] using hmul
  have hgrowth :
      Filter.Tendsto
        (fun n : ℕ => (2 : Capital) ^ (δ * (n : ℝ)))
        Filter.atTop (𝓝 ⊤) :=
    (ENNReal.tendsto_rpow_atTop_of_one_lt_base
      (by norm_num : (1 : Capital) < 2)).comp hlinear
  exact ((ENNReal.tendsto_nhds_top_iff_nat.mp hgrowth) B).mono
    (fun n hn => hn.le)

private theorem prefixGale_succeeds_of_frequently_below
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (q s : ℚ) (hqs : (q : ℝ) < (s : ℝ))
    (S : CantorSeq)
    (h : ∃ᶠ n : ℕ in Filter.atTop,
      (wordComplexity U (cantorPrefix S n) : ℝ) <
        (q : ℝ) * (n : ℝ)) :
    Succeeds (prefixGale U s) S := by
  intro B N
  have hδ : 0 < (s : ℝ) - (q : ℝ) := sub_pos.mpr hqs
  have hg := eventually_le_two_rpow_length
    ((s : ℝ) - (q : ℝ)) hδ B
  have hn : ∀ᶠ n : ℕ in Filter.atTop, N ≤ n :=
    Filter.eventually_ge_atTop N
  obtain ⟨n, hsmall, hcapital, hlength⟩ :=
    (h.and_eventually (hg.and hn)).exists
  refine ⟨n, hlength, ?_⟩
  have hlinear :
      (wordComplexity U (cantorPrefix S n) : ℝ) +
        (((s : ℝ) - (q : ℝ)) * (n : ℝ)) ≤
      (s : ℝ) * (n : ℝ) := by
    nlinarith [hsmall]
  have hgain :=
    prefixGale_ge_two_rpow_of_complexity_le U hU s
      (cantorPrefix S n)
      (((s : ℝ) - (q : ℝ)) * (n : ℝ))
      (by simpa only [cantorPrefix_length] using hlinear)
  exact hcapital.trans hgain

private theorem prefixGale_stronglySucceeds_of_eventually_below
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (q s : ℚ) (hqs : (q : ℝ) < (s : ℝ))
    (S : CantorSeq)
    (h : ∀ᶠ n : ℕ in Filter.atTop,
      (wordComplexity U (cantorPrefix S n) : ℝ) <
        (q : ℝ) * (n : ℝ)) :
    StronglySucceeds (prefixGale U s) S := by
  intro B
  have hδ : 0 < (s : ℝ) - (q : ℝ) := sub_pos.mpr hqs
  have hg := eventually_le_two_rpow_length
    ((s : ℝ) - (q : ℝ)) hδ B
  obtain ⟨N, htail⟩ := Filter.eventually_atTop.mp (h.and hg)
  refine ⟨N, fun n hn => ?_⟩
  have hsmall := (htail n hn).1
  have hcapital := (htail n hn).2
  have hlinear :
      (wordComplexity U (cantorPrefix S n) : ℝ) +
        (((s : ℝ) - (q : ℝ)) * (n : ℝ)) ≤
      (s : ℝ) * (n : ℝ) := by
    nlinarith [hsmall]
  have hgain :=
    prefixGale_ge_two_rpow_of_complexity_le U hU s
      (cantorPrefix S n)
      (((s : ℝ) - (q : ℝ)) * (n : ℝ))
      (by simpa only [cantorPrefix_length] using hlinear)
  exact hcapital.trans hgain

private theorem exists_rat_above_rate_below
    {x : Capital} {s : ℚ}
    (h : x < ENNReal.ofReal (s : ℝ)) :
    ∃ q : ℚ,
      x < ENNReal.ofReal (q : ℝ) ∧
      (q : ℝ) < (s : ℝ) := by
  have hspos : (0 : ℝ) < (s : ℝ) :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
  have hreal : x.toReal < (s : ℝ) := by
    have he := (ENNReal.toReal_lt_toReal h.ne_top (by simp)).mpr h
    simpa only [ENNReal.toReal_ofReal hspos.le] using he
  obtain ⟨q, hxq, hqs⟩ := exists_rat_btwn hreal
  refine ⟨q, ?_, hqs⟩
  rw [← ENNReal.ofReal_toReal h.ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (by positivity)).mpr hxq

/-- The constructive dimension of a Cantor sequence does not
exceed its lower asymptotic prefix-free complexity rate.
See Mayordomo (2002) and Lutz (2003), Corollary 6.3. -/
theorem cdim_le_lowerComplexityRate
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (S : CantorSeq) :
    cdim S ≤ lowerComplexityRate U S := by
  apply cdim_le_of_rational_witness S (lowerComplexityRate U S)
  intro s hxs
  obtain ⟨q, hxq, hqs⟩ := exists_rat_above_rate_below hxs
  have hlim : Filter.liminf
      (natRate (fun n : ℕ =>
        wordComplexity U (cantorPrefix S n)))
      Filter.atTop < ENNReal.ofReal (q : ℝ) := by
    change lowerComplexityRate U S < ENNReal.ofReal (q : ℝ)
    exact hxq
  have hfrequency :=
    frequently_real_lt_of_liminf_natRate_lt
      (fun n : ℕ => wordComplexity U (cantorPrefix S n))
      (q : ℝ) hlim
  have hsreal : (0 : ℝ) ≤ (s : ℝ) :=
    (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hxs)).le
  have hs : (0 : ℚ) ≤ s := by exact_mod_cast hsreal
  have hg := prefixGale_exact_constructive
    U hU.isPrefixDecompressor s hs
  exact ⟨prefixGale U s, hg.1.isSupergale, hg.2,
    prefixGale_succeeds_of_frequently_below
      U hU q s hqs S hfrequency⟩

/-- Constructive strong dimension does not exceed the upper
asymptotic prefix-free complexity rate.
See Athreya–Hitchcock–Lutz–Mayordomo (2007),
Corollary 6.2. -/
theorem cDim_le_upperComplexityRate
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (S : CantorSeq) :
    cDim S ≤ upperComplexityRate U S := by
  apply cDim_le_of_rational_witness S (upperComplexityRate U S)
  intro s hxs
  obtain ⟨q, hxq, hqs⟩ := exists_rat_above_rate_below hxs
  have hlim : Filter.limsup
      (natRate (fun n : ℕ =>
        wordComplexity U (cantorPrefix S n)))
      Filter.atTop < ENNReal.ofReal (q : ℝ) := by
    change upperComplexityRate U S < ENNReal.ofReal (q : ℝ)
    exact hxq
  have heventual :=
    eventually_real_lt_of_limsup_natRate_lt
      (fun n : ℕ => wordComplexity U (cantorPrefix S n))
      (q : ℝ) hlim
  have hsreal : (0 : ℝ) ≤ (s : ℝ) :=
    (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hxs)).le
  have hs : (0 : ℚ) ≤ s := by exact_mod_cast hsreal
  have hg := prefixGale_exact_constructive
    U hU.isPrefixDecompressor s hs
  exact ⟨prefixGale U s, hg.1.isSupergale, hg.2,
    prefixGale_stronglySucceeds_of_eventually_below
      U hU q s hqs S heventual⟩

end Kolmogorov.Gale
