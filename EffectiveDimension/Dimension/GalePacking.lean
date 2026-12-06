/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.GaleClassical
import EffectiveDimension.Complexity.CapitalCoverThreshold
import EffectiveDimension.Metric.CantorCoveringNumbers
import KolmogorovMathlib.PointToSet.Conformal.Classical.PackingModifiedBox
import KolmogorovMathlib.PointToSet.Conformal.Classical.PackingPointDimension

/-!
# Strong gales and packing dimension on Cantor space

For a set `Z` of binary sequences, `cantorPrefixCount Z n` is the number of
distinct length-`n` prefixes of members of `Z`. With the first-difference
metric on Cantor space, the closed ball of radius `2⁻ⁿ` is a cylinder, so the
external covering number at radius `2⁻ⁿ` equals this prefix count
(`cantorPrefixCount_eq_externalCoveringNumber`). Consequently the upper box
dimension of `Z` is the limsup of `log₂ (prefix count) / n`
(`upperBoxDimension_eq_prefixCount_pressureRate`,
`upperBoxDimension_eq_prefixCount_logRate`); the packing dimension is the
countably modified upper box dimension (Tricot 1982).

The second part translates strong success of an exact `s`-gale into
divergence of an exact capital with multiplier `2^s`: a gale that is finite on
every word strongly succeeds on a sequence iff its real value along the
prefixes tends to infinity
(`galeStronglySucceeds_iff_tendsto_toReal`,
`exists_isGale_stronglySucceeds_iff_exactCapitalOn`).

Finally, countable covers whose pieces have eventually subcritical prefix
counts at every multiplier above `2^s` correspond to modified upper box
dimension at most `s`
(`forall_gt_subcriticalPrefixCover_iff_modifiedUpperBoxDimension_le`, via the
single-set rate lemmas `upperBoxDimension_le_of_prefixGrowth` and
`exists_prefixGrowth_of_upperBoxDimension_lt`). Combined with the capital
translation and the identification of metric packing dimension with the
modified upper box dimension on a separable space, this gives the headline
theorem of Athreya–Hitchcock–Lutz–Mayordomo (2007), Theorem 4.4:

`galePackingDimension_eq_metricPackingDimension :
  galePackingDimension X = metricPackingDimension X` for every `X : Set CantorSeq`,

that is, the strong-gale exponent equals the classical packing dimension of
Cantor space.

## References

* K. B. Athreya, J. M. Hitchcock, J. H. Lutz, E. Mayordomo, *Effective
  strong dimension in algorithmic information and computational complexity*,
  SIAM J. Comput. 37 (2007), Section 4.
* C. Tricot, *Two definitions of fractional dimension*, Math. Proc. Cambridge
  Philos. Soc. 91 (1982).
-/

namespace Kolmogorov

open Filter PointToSet
open scoped ENNReal NNReal Topology

noncomputable local instance : MetricSpace CantorSeq := PiNat.metricSpace

/-- The number of distinct length-n prefixes realized by a set of
Cantor sequences, read as a nonnegative extended real.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 4. -/
noncomputable def cantorPrefixCount (Z : Set CantorSeq)
    (n : ℕ) : ℝ≥0∞ :=
  (((fun x => cantorPrefix x n) '' Z).ncard : ℝ≥0∞)

/-- The positive dyadic radius has the same value when represented
in the nonnegative reals as in the reals.
See the Cantor-space covering convention in AHLM (2007), Section 4. -/
private theorem toNNReal_dyadicRadius (n : ℕ) :
    Real.toNNReal (dyadicRadius n) = (1 / 2 : ℝ≥0) ^ n := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (dyadicRadius_pos n).le]
  simp [dyadicRadius, one_div]

/-- The canonical dyadic closed-ball covering number is exactly the
number of realized length-n binary prefixes, including the empty set.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 4. -/
theorem cantorPrefixCount_eq_externalCoveringNumber
    (Z : Set CantorSeq) (n : ℕ) :
    cantorPrefixCount Z n =
      (Metric.externalCoveringNumber
        (Real.toNNReal (dyadicRadius n)) Z : ℝ≥0∞) := by
  unfold cantorPrefixCount
  rw [toNNReal_dyadicRadius]
  rw [EffectiveDimension.CantorMetric.externalCoveringNumber_dyadic_eq_prefix_encard]
  have hfinite :
      ((fun x => cantorPrefix x n) '' Z).Finite :=
    EffectiveDimension.CantorMetric.finite_prefix_image Z n
  have hcard := congrArg (fun e : ENat => (e : ℝ≥0∞))
    hfinite.encard_eq_coe_toFinset_card
  simpa only [Set.ncard_eq_toFinset_card _ hfinite,
    ENat.toENNReal_coe] using hcard.symm

/-- The Cantor-space upper box dimension is the limsup of projected
base-two logarithmic rates of realized prefix counts.
The projection sends the logarithm of zero to zero.
See AHLM (2007), Section 4, and Tricot (1982). -/
theorem upperBoxDimension_eq_prefixCount_pressureRate
    (Z : Set CantorSeq) :
    upperBoxDimension Z =
      limsup (fun n : ℕ =>
        (pressureRate (cantorPrefixCount Z) n).toENNReal) atTop := by
  have hq :
      (fun k : ℕ =>
        (Metric.externalCoveringNumber
          (Real.toNNReal (dyadicRadius k)) Z : ℝ≥0∞)) =
          cantorPrefixCount Z := by
    funext k
    exact (cantorPrefixCount_eq_externalCoveringNumber Z k).symm
  simpa only [hq] using (packingEqModifiedUpperBox_coveringNumber Z)

/-- At every positive precision, the nonnegative logarithmic prefix
rate is the base-two logarithm divided by that precision; the
zero-precision term is defined to be zero.
See AHLM (2007), Section 4, and Tricot (1982). -/
theorem upperBoxDimension_eq_prefixCount_logRate
    (Z : Set CantorSeq) :
    upperBoxDimension Z =
      limsup (fun n : ℕ =>
        if n = 0 then (0 : ℝ≥0∞) else
          (ENNReal.log (cantorPrefixCount Z n) *
            ((((Real.log 2)⁻¹ * (n : ℝ)⁻¹ : ℝ)) : EReal)).toENNReal)
        atTop := by
  rw [upperBoxDimension_eq_prefixCount_pressureRate]
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [hn, pressureRate]
  · have hrate :=
      pressureRate_eq_log_mul (cantorPrefixCount Z) (n := n) hn
    simpa only [hn, ite_false] using congrArg EReal.toENNReal hrate

/-- For a capital finite on every finite binary word, eventual
crossing of every natural threshold is equivalent to the real
capital tending to infinity along a Cantor sequence.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 4. -/
theorem galeStronglySucceeds_iff_tendsto_toReal
    (d : BitString → ℝ≥0∞)
    (hfinite : ∀ w, d w ≠ ⊤)
    (S : CantorSeq) :
    GaleStronglySucceeds d S ↔
      Tendsto (fun n : ℕ => (d (cantorPrefix S n)).toReal)
        atTop atTop := by
  constructor
  · intro hstrong
    apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨B, hb⟩ := exists_nat_ge b
    obtain ⟨N, hN⟩ := hstrong B
    refine ⟨N, ?_⟩
    intro n hn
    have hreal :
        (B : ℝ) ≤ (d (cantorPrefix S n)).toReal := by
      simpa only [ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (hfinite (cantorPrefix S n)) (hN n hn)
    exact hb.trans hreal
  · intro hlim B
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hlim) (B : ℝ)
    refine ⟨N, fun n hn => ?_⟩
    apply (ENNReal.toReal_le_toReal
      (by simp) (hfinite (cantorPrefix S n))).mp
    simpa only [ENNReal.toReal_natCast] using hN n hn

/-- Exact finite-root s-gales strongly succeeding on a set are
precisely the finite-root exact capitals with multiplier 2^s
whose real-valued capital diverges along that set.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Theorem 4.4. -/
theorem exists_isGale_stronglySucceeds_iff_exactCapitalOn
    (X : Set CantorSeq) (s : ℝ) (_hs : 0 ≤ s) :
    (∃ d : BitString → ℝ≥0∞,
      IsGale s d ∧ ∀ S ∈ X, GaleStronglySucceeds d S) ↔
      EffectiveDimension.CapitalCoverThreshold.ExactCapitalOn
        X ((2 : ℝ) ^ s) := by
  constructor
  · rintro ⟨d, hd, hstrong⟩
    refine ⟨d, hd.1, ?_, ?_⟩
    · simpa only [galeScale] using hd.2
    · intro S hS
      exact (galeStronglySucceeds_iff_tendsto_toReal
        d (fun w => hd.isSupergale.capital_ne_top w) S).mp
          (hstrong S hS)
  · rintro ⟨d, hroot, hchildren, hlim⟩
    have hd : IsGale s d :=
      ⟨hroot, by simpa only [galeScale] using hchildren⟩
    refine ⟨d, hd, ?_⟩
    intro S hS
    exact (galeStronglySucceeds_iff_tendsto_toReal
      d (fun w => hd.isSupergale.capital_ne_top w) S).mpr
        (hlim S hS)

/-- For the first-difference metric, the cylinders give a countable
topological basis of binary Cantor space.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 4. -/
theorem cantorSecondCountable : SecondCountableTopology CantorSeq := by
  have hcount : (Set.range cantorCylinder).Countable := Set.countable_range _
  exact isTopologicalBasis_cantorCylinders.secondCountableTopology hcount

/-- The first-difference metric on binary Cantor space is separable.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 4. -/
private theorem cantorSeparable :
    TopologicalSpace.SeparableSpace CantorSeq := by
  have : SecondCountableTopology CantorSeq := cantorSecondCountable
  infer_instance

/-- A uniform eventual exponential bound on prefix counts bounds the
nonnegative upper box dimension by the base-two logarithm of the rate.
The empty set is included since its projected logarithmic rate is zero.
See AHLM (2007), Theorem 4.4, and Tricot (1982). -/
theorem upperBoxDimension_le_of_prefixGrowth
    (Y : Set CantorSeq) (p C : ℝ) (N : ℕ)
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hcount : ∀ n, N ≤ n →
      (((fun x => cantorPrefix x n) '' Y).ncard : ℝ) ≤ C * p ^ n) :
    upperBoxDimension Y ≤ ENNReal.ofReal (Real.logb 2 p) := by
  let D : ℝ := C + 1
  let t : ℝ := Real.logb 2 p
  let B : ℝ := Real.logb 2 D
  have hD : 0 < D := by dsimp [D]; linarith
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpower (n : ℕ) :
      (2 : ℝ) ^ (B + t * (n : ℝ)) = D * p ^ n := by
    dsimp [B, t]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.rpow_natCast]
    rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1) hD]
    rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1) hp0]
  have hbound (n : ℕ) (hn : N ≤ n) :
      cantorPrefixCount Y n ≤ (2 : ℝ≥0∞) ^ (B + t * (n : ℝ)) := by
    have hreal :
        (((fun x => cantorPrefix x n) '' Y).ncard : ℝ) ≤
          D * p ^ n := by
      calc
        _ ≤ C * p ^ n := hcount n hn
        _ ≤ D * p ^ n :=
          mul_le_mul_of_nonneg_right (by dsimp [D]; linarith)
            (pow_nonneg hp0.le n)
    calc
      cantorPrefixCount Y n ≤ ENNReal.ofReal (D * p ^ n) := by
        simpa only [cantorPrefixCount, ENNReal.ofReal_natCast]
          using (ENNReal.ofReal_le_ofReal hreal)
      _ = (2 : ℝ≥0∞) ^ (B + t * (n : ℝ)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
          ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact congrArg ENNReal.ofReal (hpower n).symm
  have hrate (n : ℕ) (hn : max N 1 ≤ n) :
      pressureRate (cantorPrefixCount Y) n ≤
        (((B / (n : ℝ) + t : ℝ)) : EReal) := by
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hr := pressureRate_le_of_le_rpow (q := cantorPrefixCount Y)
      (n := n) hn1 (hbound n hnN)
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hfrac : (B + t * (n : ℝ)) / (n : ℝ) =
        B / (n : ℝ) + t := by
      field_simp [hnR]
    simpa only [hfrac] using hr
  have hlim : Tendsto (fun n : ℕ => B / (n : ℝ) + t) atTop (𝓝 t) := by
    simpa only [zero_add] using
      (tendsto_const_div_atTop_nhds_zero_nat B).add_const t
  rw [upperBoxDimension_eq_prefixCount_pressureRate]
  calc
    limsup (fun n : ℕ => (pressureRate (cantorPrefixCount Y) n).toENNReal)
        atTop ≤
      limsup (fun n : ℕ => ENNReal.ofReal (B / (n : ℝ) + t)) atTop := by
        refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_ge_atTop (max N 1)] with n hn
        exact EReal.toENNReal_le_toENNReal (hrate n hn)
    _ = ENNReal.ofReal t :=
      ((ENNReal.continuous_ofReal.tendsto t).comp hlim).limsup_eq

/-- A strict projected base-two pressure bound at positive order bounds
the corresponding count by a real dyadic power, even when that count is zero.
See AHLM (2007), Theorem 4.4, and Tricot (1982). -/
theorem prefixCount_le_two_rpow_of_pressureRate_lt
    {q : ℕ → ℝ≥0∞} {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : (pressureRate q n).toENNReal < ENNReal.ofReal t) :
    q n ≤ ENNReal.ofReal ((2 : ℝ) ^ (t * (n : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hle : pressureRate q n ≤ (t : EReal) := by
    by_contra hnot
    have hgt : (t : EReal) < pressureRate q n := lt_of_not_ge hnot
    exact (not_le_of_gt h) (EReal.toENNReal_le_toENNReal hgt.le)
  have hr : ENNReal.log (q n) *
      ((((Real.log 2)⁻¹ * (n : ℝ)⁻¹ : ℝ)) : EReal) ≤ (t : EReal) := by
    simpa only [pressureRate_eq_log_mul q hn0] using hle
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  apply ENNReal.log_strictMono.le_iff_le.mp
  calc
    ENNReal.log (q n) =
        (ENNReal.log (q n) *
          ((((Real.log 2)⁻¹ * (n : ℝ)⁻¹ : ℝ)) : EReal)) *
        (((n : ℝ) * Real.log 2 : ℝ) : EReal) := by
      rw [mul_assoc, ← EReal.coe_mul]
      have he : (Real.log 2)⁻¹ * (n : ℝ)⁻¹ *
          ((n : ℝ) * Real.log 2) = 1 := by
        field_simp [hnR, hlog2]
      rw [he, EReal.coe_one, mul_one]
    _ ≤ (t : EReal) * (((n : ℝ) * Real.log 2 : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_right hr
        (EReal.coe_nonneg.mpr
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))))
    _ = ENNReal.log (ENNReal.ofReal ((2 : ℝ) ^ (t * (n : ℝ)))) := by
      have hpositive : 0 < (2 : ℝ) ^ (t * (n : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      rw [ENNReal.log_ofReal, ite_eq_right (not_le.mpr hpositive),
        ← EReal.coe_mul]
      congr 1
      rw [Real.log_rpow two_pos]
      ring

/-- A strict upper box bound below the logarithm of a rate larger than
one yields an eventual prefix-count bound with a smaller rate.
This includes the empty set and the projection of logarithms at zero.
See AHLM (2007), Theorem 4.4, and Tricot (1982). -/
theorem exists_prefixGrowth_of_upperBoxDimension_lt
    (Y : Set CantorSeq) (r : ℝ) (hr : 1 < r)
    (hbox : upperBoxDimension Y < ENNReal.ofReal (Real.logb 2 r)) :
    ∃ (p C : ℝ) (N : ℕ),
      1 ≤ p ∧ p < r ∧ 0 ≤ C ∧
      ∀ n, N ≤ n →
        (((fun x => cantorPrefix x n) '' Y).ncard : ℝ) ≤ C * p ^ n := by
  obtain ⟨t, ht, hbox_t, ht_r⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp hbox
  have htr : t < Real.logb 2 r :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp ht_r
  let p : ℝ := (2 : ℝ) ^ t
  have hp1 : 1 ≤ p := by
    have hmono := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) ht
    simpa only [p, Real.rpow_zero] using hmono
  have hpr : p < r := by
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    calc
      p < (2 : ℝ) ^ (Real.logb 2 r) :=
        Real.rpow_lt_rpow_of_exponent_lt
          (by norm_num : (1 : ℝ) < 2) htr
      _ = r := Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1) hr0
  rw [upperBoxDimension_eq_prefixCount_pressureRate] at hbox_t
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (eventually_lt_of_limsup_lt hbox_t)
  refine ⟨p, 1, max N 1, hp1, hpr, by norm_num, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hcount := prefixCount_le_two_rpow_of_pressureRate_lt
    (q := cantorPrefixCount Y) hn1 (hN n hnN)
  have hpow : (2 : ℝ) ^ (t * (n : ℝ)) = p ^ n := by
    dsimp [p]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
  have hnonneg : 0 ≤ (2 : ℝ) ^ (t * (n : ℝ)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcount
  have hpn : 0 ≤ p ^ n := hpow ▸ hnonneg
  simpa only [cantorPrefixCount, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hnonneg, hpow, ENNReal.toReal_ofReal hpn,
    one_mul] using hreal

/-- The eventual prefix-growth bound implies the strict upper box
bound at every larger base. See AHLM (2007), Theorem 4.4. -/
theorem upperBoxDimension_lt_of_prefixGrowth
    (Y : Set CantorSeq) (p C r : ℝ) (N : ℕ)
    (hp : 1 ≤ p) (hpr : p < r) (hC : 0 ≤ C)
    (hcount : ∀ n, N ≤ n →
      (((fun x => cantorPrefix x n) '' Y).ncard : ℝ) ≤ C * p ^ n) :
    upperBoxDimension Y < ENNReal.ofReal (Real.logb 2 r) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hlog : Real.logb 2 p < Real.logb 2 r :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hp0 hpr
  exact (upperBoxDimension_le_of_prefixGrowth Y p C N hp hC hcount).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hp)).mpr hlog)

/-- If a nonnegative extended-real quantity is no larger than
every strictly larger real bound, it is bounded by the limit.
See the infimum bookkeeping in AHLM (2007), Theorem 4.4. -/
theorem le_ofReal_of_forall_gt_ofReal
    {a : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t : ℝ, s < t → a ≤ ENNReal.ofReal t) :
    a ≤ ENNReal.ofReal s := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  rcases eq_top_or_lt_top b with rfl | hlt
  · exact le_top
  rw [← ENNReal.ofReal_toReal hlt.ne] at hb ⊢
  obtain ⟨t, hst, htb⟩ :=
    exists_between ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hb)
  exact (h t hst).trans (ENNReal.ofReal_le_ofReal htb.le)

/-- Countable covers with eventually subcritical prefix counts at every
multiplier above 2^s are equivalent to modified upper box dimension at
most s. Empty covering pieces and zero prefix counts are retained.
See AHLM (2007), Theorem 4.4; Tricot (1982). -/
theorem forall_gt_subcriticalPrefixCover_iff_modifiedUpperBoxDimension_le
    (X : Set CantorSeq) (s : ℝ) (hs : 0 ≤ s) :
    (∀ r : ℝ, (2 : ℝ) ^ s < r →
      EffectiveDimension.CapitalCoverThreshold.SubcriticalPrefixCover X r) ↔
      modifiedUpperBoxDimension X ≤ ENNReal.ofReal s := by
  constructor
  · intro h
    apply le_ofReal_of_forall_gt_ofReal hs
    intro t hst
    have hrpow : (2 : ℝ) ^ s < (2 : ℝ) ^ t :=
      Real.rpow_lt_rpow_of_exponent_lt
        (by norm_num : (1 : ℝ) < 2) hst
    obtain ⟨A, hcover, hgrowth⟩ := h ((2 : ℝ) ^ t) hrpow
    have hbox (j : ℕ) :
        upperBoxDimension (A j) ≤ ENNReal.ofReal t := by
      obtain ⟨p, C, N, hp, hpt, hC, hcount⟩ := hgrowth j
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
      have hlog : Real.logb 2 p < t := by
        calc
          Real.logb 2 p < Real.logb 2 ((2 : ℝ) ^ t) :=
            Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hp0 hpt
          _ = t := Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (2 : ℝ) ≠ 1)
      exact (upperBoxDimension_le_of_prefixGrowth (A j) p C N hp hC hcount).trans
        (ENNReal.ofReal_le_ofReal hlog.le)
    unfold modifiedUpperBoxDimension
    exact iInf_le_of_le A (iInf_le_of_le hcover (iSup_le hbox))
  · intro hmod r hr
    have hr0 : 0 < r := (Real.rpow_pos_of_pos (by norm_num) _).trans hr
    have hlog : s < Real.logb 2 r := by
      calc
        s = Real.logb 2 ((2 : ℝ) ^ s) :=
          (Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (2 : ℝ) ≠ 1)).symm
        _ < Real.logb 2 r :=
          Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
            (Real.rpow_pos_of_pos (by norm_num) _) hr
    obtain ⟨t, hst, htr⟩ := exists_between hlog
    have ht : 0 ≤ t := hs.trans hst.le
    have hmodt : modifiedUpperBoxDimension X < ENNReal.ofReal t :=
      hmod.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mpr hst)
    have htpos : 0 < t := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hmodt)
    have hrpow : (2 : ℝ) ^ t < r := by
      calc
        (2 : ℝ) ^ t < (2 : ℝ) ^ (Real.logb 2 r) :=
          Real.rpow_lt_rpow_of_exponent_lt
            (by norm_num : (1 : ℝ) < 2) htr
        _ = r := Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1) hr0
    have hrpow1 : (1 : ℝ) < (2 : ℝ) ^ t := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_lt_rpow_of_exponent_lt
          (by norm_num : (1 : ℝ) < 2) htpos)
    unfold modifiedUpperBoxDimension at hmodt
    obtain ⟨Y, hY⟩ := iInf_lt_iff.mp hmodt
    obtain ⟨hcover, hsup⟩ := iInf_lt_iff.mp hY
    refine ⟨Y, hcover, ?_⟩
    intro j
    have hj : upperBoxDimension (Y j) < ENNReal.ofReal t :=
      (le_iSup (fun k => upperBoxDimension (Y k)) j).trans_lt hsup
    obtain ⟨p, C, N, hp, hpt, hC, hcount⟩ :=
      exists_prefixGrowth_of_upperBoxDimension_lt (Y j) ((2 : ℝ) ^ t)
        hrpow1
        (by rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1)])
    exact ⟨p, C, N, hp, hpt.trans hrpow, hC, hcount⟩

/-- The exponent-change map from nonnegative gale exponents to
positive capital multipliers gives the classical metric packing
dimension in Cantor space.
Athreya–Hitchcock–Lutz–Mayordomo (2007), Theorem 4.4. -/
theorem galePackingDimension_eq_metricPackingDimension (X : Set CantorSeq) :
    galePackingDimension X = metricPackingDimension X := by
  have : TopologicalSpace.SeparableSpace CantorSeq := cantorSeparable
  rw [packingEqModifiedUpperBox X]
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
    rcases eq_or_ne z ⊤ with rfl | hzt
    · exact le_top
    · obtain ⟨s, hs, hmod, hsz⟩ :=
        ENNReal.lt_iff_exists_real_btwn.mp hz
      have hcover :=
        (forall_gt_subcriticalPrefixCover_iff_modifiedUpperBoxDimension_le
          X s hs).mpr hmod.le
      have hdim : galePackingDimension X ≤ ENNReal.ofReal s := by
        apply le_ofReal_of_forall_gt_ofReal hs
        intro t hst
        have ht : 0 ≤ t := hs.trans hst.le
        have hspow : (2 : ℝ) ^ s < (2 : ℝ) ^ t :=
          Real.rpow_lt_rpow_of_exponent_lt
            (by norm_num : (1 : ℝ) < 2) hst
        have hcapital :=
          EffectiveDimension.CapitalCoverThreshold.subcriticalPrefixCover_to_exactCapitalOn
            X ((2 : ℝ) ^ t) (hcover ((2 : ℝ) ^ t) hspow)
        have hgale :=
          (exists_isGale_stronglySucceeds_iff_exactCapitalOn X t ht).mpr hcapital
        unfold galePackingDimension
        exact iInf_le_of_le t
          (iInf_le_of_le ht (iInf_le_of_le hgale le_rfl))
      exact hdim.trans hsz.le
  · refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
    rcases eq_or_ne z ⊤ with rfl | hzt
    · exact le_top
    · obtain ⟨s, hs, hgale, hsz⟩ :=
        ENNReal.lt_iff_exists_real_btwn.mp hz
      have hcover :
          ∀ r : ℝ, (2 : ℝ) ^ s < r →
            EffectiveDimension.CapitalCoverThreshold.SubcriticalPrefixCover X r := by
        intro r hr
        unfold galePackingDimension at hgale
        obtain ⟨u, hu₁⟩ := iInf_lt_iff.mp hgale
        obtain ⟨hu, hu₂⟩ := iInf_lt_iff.mp hu₁
        obtain ⟨hwitness, hu₃⟩ := iInf_lt_iff.mp hu₂
        have hus : u < s :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu).mp hu₃
        have hur : (2 : ℝ) ^ u < r := by
          exact (Real.rpow_lt_rpow_of_exponent_lt
            (by norm_num : (1 : ℝ) < 2) hus).trans hr
        have hu1 : (1 : ℝ) ≤ (2 : ℝ) ^ u := by
          have hmono := Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 2) hu
          simpa only [Real.rpow_zero] using hmono
        have hcapital :=
          (exists_isGale_stronglySucceeds_iff_exactCapitalOn X u hu).mp hwitness
        exact
          EffectiveDimension.CapitalCoverThreshold.exactCapitalOn_to_subcriticalPrefixCover
            X hu1 hur hcapital
      have hmod :=
        (forall_gt_subcriticalPrefixCover_iff_modifiedUpperBoxDimension_le
          X s hs).mp hcover
      exact hmod.trans hsz.le

end Kolmogorov
