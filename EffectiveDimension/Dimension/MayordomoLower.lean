/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.Gale
import KolmogorovMathlib.AlgorithmicStatistics.TwoPart.PaperTheorems
import Mathlib.Basic.Real.ENatENNReal

/-!
# Pointwise coding and lower bounds for constructive dimension

The coding inequality for a constructive supergale gives uniform upper
bounds on the prefix-free complexity of finite words. Ordinary and strong
success then imply upper bounds on the lower and upper complexity rates,
respectively.

References: Mayordomo (2002); Lutz (2003), Theorem 6.2 and
Corollary 6.3; Athreya–Hitchcock–Lutz–Mayordomo (2007),
Corollary 6.2.
-/

namespace Kolmogorov.Gale

open Kolmogorov
open Filter
open scoped ENNReal

/-- Every capital of a finite-root supergale is finite.
See Lutz (2003), Lemma 3.3. -/
private theorem capital_lt_top_of_supergale
    {s : ℝ} {d : BitString → Capital}
    (hd : IsSupergale s d) (w : BitString) : d w < ⊤ := by
  induction w using List.reverseRecOn with
  | nil =>
      exact hd.2.1
  | append_singleton w b ih =>
      have hscale : scale s 1 < ⊤ := by simp [scale]
      have hchild : d (w ++ [b]) ≤ scale s 1 * d w := by
        cases b with
        | false =>
            exact le_self_add.trans (hd.2.2 w)
        | true =>
            exact le_add_self.trans (hd.2.2 w)
      exact lt_of_le_of_lt hchild (ENNReal.mul_lt_top hscale ih)

/-- For an optimal prefix machine, the natural complexity gives exactly
the inverse-binary complexity weight.
See Lutz (2003), Corollary 6.3. -/
private theorem prefixComplexityWeight_eq_inv_two_pow_optimal
    (U : Map) (hU : IsOptimalPrefixConditional U) (w : BitString) :
    prefixComplexityWeight U w =
      (2 : Capital)⁻¹ ^ wordComplexity U w := by
  have hfinite : (wordComplexity U w : ENat) = KP U w [] := by
    change ((KP U w []).toNat : ENat) = KP U w []
    exact ENat.natCast_toNat
      (Kolmogorov.KP_ne_top_of_optimal U hU w [])
  change complexityWeight (KP U w []) =
    (2 : Capital)⁻¹ ^ wordComplexity U w
  rw [← hfinite, complexityWeight_coe]

/-- A constructive s-supergale yields the uniform pointwise estimate
K(w) ≤ t |w| - log₂ d(w) + c for every rational t > s and every
word with nonzero capital. The exponent t is the exponent in the
discounted discrete mass 2^(-t|w|) d(w).
See Lutz (2003), Theorem 6.2, and Mayordomo (2002). -/
theorem IsSupergale.wordComplexity_le_discounted_log
    {s : ℝ} {d : BitString → Capital}
    (hd : IsSupergale s d) (hc : Constructive d)
    (t : ℚ) (hst : s < (t : ℝ))
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℝ, ∀ w : BitString, d w ≠ 0 →
      (wordComplexity U w : ℝ) ≤
        (t : ℝ) * (w.length : ℝ) -
          Real.logb 2 (d w).toReal + c := by
  have ht : (0 : ℚ) ≤ t := by
    exact_mod_cast (hd.1.trans hst.le)
  obtain ⟨c, hcode⟩ := hd.discountedMass_coding hc t ht hst U hU
  refine ⟨(c : ℝ), ?_⟩
  intro w hw
  have hfinite : d w ≠ ⊤ := (capital_lt_top_of_supergale hd w).ne
  have hdpos : 0 < (d w).toReal := ENNReal.toReal_pos hw hfinite
  have hweight :=
    prefixComplexityWeight_eq_inv_two_pow_optimal U hU w
  have hpoint :
      (2 : Capital)⁻¹ ^ c * discountedMass (t : ℝ) d w ≤
        (2 : Capital)⁻¹ ^ wordComplexity U w := by
    simpa only [hweight] using hcode w
  have hweightfinite :
      (2 : Capital)⁻¹ ^ wordComplexity U w ≠ ⊤ := by
    finiteness
  have hreal :
      ((2 : ℝ)⁻¹) ^ c *
          ((2 : ℝ) ^ (-(t : ℝ) * (w.length : ℝ)) *
            (d w).toReal) ≤
        ((2 : ℝ)⁻¹) ^ wordComplexity U w := by
    have h := ENNReal.toReal_mono hweightfinite hpoint
    simpa [discountedMass, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_inv,
      ← ENNReal.toReal_rpow] using h
  have hfactorpos : 0 < ((2 : ℝ)⁻¹) ^ c := by positivity
  have hexppos :
      0 < (2 : ℝ) ^ (-(t : ℝ) * (w.length : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hinnerpos :
      0 < (2 : ℝ) ^ (-(t : ℝ) * (w.length : ℝ)) *
          (d w).toReal := mul_pos hexppos hdpos
  have hleftpos :
      0 < ((2 : ℝ)⁻¹) ^ c *
          ((2 : ℝ) ^ (-(t : ℝ) * (w.length : ℝ)) *
            (d w).toReal) :=
    mul_pos hfactorpos hinnerpos
  have hleft :
      Real.logb 2
          (((2 : ℝ)⁻¹) ^ c *
            ((2 : ℝ) ^ (-(t : ℝ) * (w.length : ℝ)) *
              (d w).toReal)) =
        -(c : ℝ) - (t : ℝ) * (w.length : ℝ) +
          Real.logb 2 (d w).toReal := by
    rw [Real.logb_mul hfactorpos.ne' hinnerpos.ne',
      Real.logb_mul hexppos.ne' hdpos.ne',
      Real.logb_pow (2 : ℝ) ((2 : ℝ)⁻¹) c,
      Real.logb_inv (2 : ℝ) (2 : ℝ),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  have hright :
      Real.logb 2 (((2 : ℝ)⁻¹) ^ wordComplexity U w) =
        -(wordComplexity U w : ℝ) := by
    rw [Real.logb_pow (2 : ℝ) ((2 : ℝ)⁻¹)
      (wordComplexity U w),
      Real.logb_inv (2 : ℝ) (2 : ℝ),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) hleftpos hreal
  rw [hleft, hright] at hlog
  linarith

/-- Beyond a length threshold, a capital of at least one forces
complexity below every strict enlargement of the coding exponent.
See Lutz (2003), Theorem 6.2. -/
private theorem complexity_le_of_capital_ge_one
    {s : ℝ} {d : BitString → Capital}
    (hd : IsSupergale s d)
    (U : Map) (S : CantorSeq) (t c u : ℝ) (htu : t < u)
    (hcode : ∀ w : BitString, d w ≠ 0 →
      (wordComplexity U w : ℝ) ≤
        t * (w.length : ℝ) - Real.logb 2 (d w).toReal + c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 : Capital) ≤ d (cantorPrefix S n) →
      (wordComplexity U (cantorPrefix S n) : ℝ) ≤
        u * (n : ℝ) := by
  have hδ : 0 < u - t := sub_pos.mpr htu
  obtain ⟨N, hN⟩ := exists_nat_gt (c / (u - t))
  refine ⟨N, ?_⟩
  intro n hn hcapital
  have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgain : c ≤ (u - t) * (n : ℝ) := by
    have hdiv : c / (u - t) ≤ (n : ℝ) :=
      (le_of_lt hN).trans hnreal
    have hmul := (div_le_iff₀ hδ).mp hdiv
    nlinarith
  have hwpos : d (cantorPrefix S n) ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : Capital) < 1).trans_le hcapital)
  have hbound := hcode (cantorPrefix S n) hwpos
  have hfinite : d (cantorPrefix S n) ≠ ⊤ :=
    (capital_lt_top_of_supergale hd (cantorPrefix S n)).ne
  have hdreal : 1 ≤ (d (cantorPrefix S n)).toReal := by
    have h :=
      (ENNReal.toReal_le_toReal
        (by norm_num : (1 : Capital) ≠ ⊤) hfinite).mpr hcapital
    simpa using h
  have hlog : 0 ≤ Real.logb 2 (d (cantorPrefix S n)).toReal :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hdreal
  simp only [cantorPrefix_length] at hbound
  linarith

/-- Success of a constructive supergale gives arbitrarily late
prefix-complexity bounds at any real exponent strictly larger
than the rational coding exponent.
See Mayordomo (2002) and Lutz (2003), Corollary 6.3. -/
theorem IsSupergale.succeeds_complexity_frequently
    {s : ℝ} {d : BitString → Capital}
    (hd : IsSupergale s d) (hc : Constructive d)
    (t : ℚ) (hst : s < (t : ℝ))
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (S : CantorSeq) (hsuccess : Succeeds d S) :
    ∀ u : ℝ, (t : ℝ) < u →
      ∃ᶠ n in Filter.atTop,
        (wordComplexity U (cantorPrefix S n) : ℝ) ≤
          u * (n : ℝ) := by
  obtain ⟨c, hcode⟩ :=
    hd.wordComplexity_le_discounted_log hc t hst U hU
  intro u htu
  obtain ⟨N, hN⟩ :=
    complexity_le_of_capital_ge_one hd U S (t : ℝ) c u htu hcode
  refine Filter.frequently_atTop.mpr (fun M => ?_)
  obtain ⟨n, hn, hcapital⟩ := hsuccess 1 (max N M)
  refine ⟨n, (le_max_right N M).trans hn, ?_⟩
  exact hN n ((le_max_left N M).trans hn) (by simpa using hcapital)

/-- Strong success of a constructive supergale gives an eventual
prefix-complexity bound at every real exponent strictly above
the rational coding exponent.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Corollary 6.2. -/
theorem IsSupergale.stronglySucceeds_complexity_eventually
    {s : ℝ} {d : BitString → Capital}
    (hd : IsSupergale s d) (hc : Constructive d)
    (t : ℚ) (hst : s < (t : ℝ))
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (S : CantorSeq) (hstrong : StronglySucceeds d S) :
    ∀ u : ℝ, (t : ℝ) < u →
      ∀ᶠ n in Filter.atTop,
        (wordComplexity U (cantorPrefix S n) : ℝ) ≤
          u * (n : ℝ) := by
  obtain ⟨c, hcode⟩ :=
    hd.wordComplexity_le_discounted_log hc t hst U hU
  intro u htu
  obtain ⟨N, hN⟩ :=
    complexity_le_of_capital_ge_one hd U S (t : ℝ) c u htu hcode
  obtain ⟨M, hM⟩ := hstrong 1
  refine Filter.eventually_atTop.mpr ⟨max N M, ?_⟩
  intro n hn
  exact hN n ((le_max_left N M).trans hn)
    (by simpa using hM n ((le_max_right N M).trans hn))

/-- A linear upper bound on a nonnegative integer sequence induces
the corresponding upper bound on its extended-real quotient,
including the length-zero convention.
See the asymptotic rates in Mayordomo (2002). -/
private theorem nat_ratio_le_of_linear_bound
    (a : ℕ → ℕ) {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (h : (a n : ℝ) ≤ u * (n : ℝ)) :
    (a n : Capital) / (n : Capital) ≤ ENNReal.ofReal u := by
  have hreal := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hu] at hreal
  have hmass :
      (a n : Capital) ≤ ENNReal.ofReal u * (n : Capital) := by
    simpa using hreal
  exact ENNReal.div_le_of_le_mul hmass

/-- Arbitrarily late linear bounds of a natural-valued sequence
force its real threshold to be nonnegative.
See the complexity-rate argument in Mayordomo (2002). -/
private theorem nonneg_of_frequently_linear_bounds
    (a : ℕ → ℕ) (t : ℝ)
    (h : ∀ u : ℝ, t < u →
      ∃ᶠ n in Filter.atTop, (a n : ℝ) ≤ u * (n : ℝ)) :
    0 ≤ t := by
  by_contra ht
  have htneg : t < 0 := lt_of_not_ge ht
  have hhalf : t < t / 2 := by linarith
  obtain ⟨n, hn, hbound⟩ :=
    (Filter.frequently_atTop.mp (h (t / 2) hhalf)) 1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnegative : (t / 2) * (n : ℝ) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hnpos
  have hanonneg : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _
  linarith

/-- Infinitely often satisfying every strict linear upper bound
implies a bound on the lower extended-real rate.
See Mayordomo (2002) and Lutz (2003), Corollary 6.3. -/
theorem liminf_nat_ratio_le_of_frequently_linear
    (a : ℕ → ℕ) (t : ℝ)
    (h : ∀ u : ℝ, t < u →
      ∃ᶠ n in Filter.atTop, (a n : ℝ) ≤ u * (n : ℝ)) :
    Filter.liminf
        (fun n : ℕ => (a n : Capital) / (n : Capital))
        Filter.atTop ≤ ENNReal.ofReal t := by
  have ht : 0 ≤ t := nonneg_of_frequently_linear_bounds a t h
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεreal : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hu : 0 ≤ t + (ε : ℝ) := by linarith
  have hfreq :
      ∃ᶠ n in Filter.atTop,
        (a n : Capital) / (n : Capital) ≤
          ENNReal.ofReal (t + (ε : ℝ)) :=
    (h (t + (ε : ℝ)) (by linarith)).mono
      (fun n hn => nat_ratio_le_of_linear_bound a hu hn)
  calc
    Filter.liminf
        (fun n : ℕ => (a n : Capital) / (n : Capital))
        Filter.atTop ≤ ENNReal.ofReal (t + (ε : ℝ)) :=
      Filter.liminf_le_of_frequently_le' hfreq
    _ = ENNReal.ofReal t + (ε : Capital) := by
      rw [ENNReal.ofReal_add ht (by exact_mod_cast hε.le)]
      simp

/-- Eventually satisfying every strict linear upper bound
implies a bound on the upper extended-real rate.
See Athreya–Hitchcock–Lutz–Mayordomo (2007),
Corollary 6.2. -/
theorem limsup_nat_ratio_le_of_eventually_linear
    (a : ℕ → ℕ) (t : ℝ)
    (h : ∀ u : ℝ, t < u →
      ∀ᶠ n in Filter.atTop, (a n : ℝ) ≤ u * (n : ℝ)) :
    Filter.limsup
        (fun n : ℕ => (a n : Capital) / (n : Capital))
        Filter.atTop ≤ ENNReal.ofReal t := by
  have hfreq : ∀ u : ℝ, t < u →
      ∃ᶠ n in Filter.atTop, (a n : ℝ) ≤ u * (n : ℝ) := by
    intro u hu
    exact (h u hu).frequently
  have ht : 0 ≤ t := nonneg_of_frequently_linear_bounds a t hfreq
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεreal : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hu : 0 ≤ t + (ε : ℝ) := by linarith
  have hevent :
      ∀ᶠ n in Filter.atTop,
        (a n : Capital) / (n : Capital) ≤
          ENNReal.ofReal (t + (ε : ℝ)) :=
    (h (t + (ε : ℝ)) (by linarith)).mono
      (fun n hn => nat_ratio_le_of_linear_bound a hu hn)
  calc
    Filter.limsup
        (fun n : ℕ => (a n : Capital) / (n : Capital))
        Filter.atTop ≤ ENNReal.ofReal (t + (ε : ℝ)) :=
      Filter.limsup_le_of_le (by isBoundedDefault) hevent
    _ = ENNReal.ofReal t + (ε : Capital) := by
      rw [ENNReal.ofReal_add ht (by exact_mod_cast hε.le)]
      simp

/-- The lower prefix-free complexity rate is at most constructive
dimension. This is the gale-to-complexity inequality in
Mayordomo (2002) and Lutz (2003), Corollary 6.3. -/
theorem lowerComplexityRate_le_cdim
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (S : CantorSeq) :
    lowerComplexityRate U S ≤ cdim S := by
  unfold cdim
  refine le_iInf fun s => ?_
  refine le_iInf fun hs => ?_
  refine le_iInf fun hwitness => ?_
  obtain ⟨d, hd, hc, hsuccess⟩ := hwitness
  have hfreq :
      ∀ u : ℝ, s < u →
        ∃ᶠ n in Filter.atTop,
          (wordComplexity U (cantorPrefix S n) : ℝ) ≤
            u * (n : ℝ) := by
    intro u hsu
    obtain ⟨t, hst, htu⟩ := exists_rat_btwn hsu
    exact hd.succeeds_complexity_frequently
      hc t hst U hU S hsuccess u htu
  simpa only [lowerComplexityRate] using
    (liminf_nat_ratio_le_of_frequently_linear
      (fun n : ℕ => wordComplexity U (cantorPrefix S n))
      s hfreq)

/-- The upper prefix-free complexity rate is at most constructive
strong dimension. This is the gale-to-complexity inequality in
Athreya–Hitchcock–Lutz–Mayordomo (2007), Corollary 6.2. -/
theorem upperComplexityRate_le_cDim
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (S : CantorSeq) :
    upperComplexityRate U S ≤ cDim S := by
  unfold cDim
  refine le_iInf fun s => ?_
  refine le_iInf fun hs => ?_
  refine le_iInf fun hwitness => ?_
  obtain ⟨d, hd, hc, hstrong⟩ := hwitness
  have hevent :
      ∀ u : ℝ, s < u →
        ∀ᶠ n in Filter.atTop,
          (wordComplexity U (cantorPrefix S n) : ℝ) ≤
            u * (n : ℝ) := by
    intro u hsu
    obtain ⟨t, hst, htu⟩ := exists_rat_btwn hsu
    exact hd.stronglySucceeds_complexity_eventually
      hc t hst U hU S hstrong u htu
  simpa only [upperComplexityRate] using
    (limsup_nat_ratio_le_of_eventually_linear
      (fun n : ℕ => wordComplexity U (cantorPrefix S n))
      s hevent)

end Kolmogorov.Gale
