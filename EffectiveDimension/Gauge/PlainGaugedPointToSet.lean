/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.GaugedHausdorffPointToSet
import EffectiveDimension.Gauge.JumpGaugeDimension
import EffectiveDimension.Gauge.DecoratedTreeCounterexample
import KolmogorovMathlib.Complexity.Properties
import KolmogorovMathlib.Foundation.RecursivelyEnumerable
import KolmogorovMathlib.AlgorithmicStatistics.NonStochastic

/-!
# Gauged Hausdorff point-to-set principle with plain complexity

Lutz–Lutz–Mayordomo (2023), Theorem 4.1, uses *plain* Kolmogorov complexity:
`C^A_r(x)` is the least plain program length, relative to `A`, of an ideal point
within open radius `r` of `x`.  The rest of the library works with prefix
complexity.  This file proves the theorem in the paper's plain convention,
with the radius-compatibility repair.

* The achieving oracle transfers from the prefix theorem, because plain
  complexity is at most prefix complexity plus a constant.
* The reverse inequality replaces Kraft's inequality by program counting:
  at most `2^(m+1)` strings have plain complexity at most `m`.  The cost of one
  sampled radius grows by a factor 2, which leaves the summable tail summable.
-/

namespace Kolmogorov.PointToSet

open Filter Metric MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X]

noncomputable section

/-! ### Plain gauged point dimension -/

/-- Plain information mass `2^(C^A_δ(x)) φ_s(δ)`. -/
def plainGaugedPointMass (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (s : PositiveGaugeIndex) (δ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (plainPrecisionComplexityNat P A x δ) *
    (φ.gaugeAt s).weight (ENNReal.ofReal δ)

/-- Vanishing liminf of plain information mass along positive radii. -/
def PlainGaugedPointZero (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (s : PositiveGaugeIndex) : Prop :=
  Filter.liminf (plainGaugedPointMass P φ A x s) (𝓝[>] (0 : ℝ)) = 0

/-! ### Comparison with prefix complexity -/

theorem plainGaugedPointZero_of_prefix (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) (s : PositiveGaugeIndex) (h : GaugedPointZero P φ A x s) :
    PlainGaugedPointZero P φ A x s := by
  obtain ⟨c, hc⟩ := plainPrecisionComplexityNat_le_prefix A
  have hle : plainGaugedPointMass P φ A x s ≤ᶠ[𝓝[>] (0 : ℝ)]
      fun δ => (2 : ℝ≥0∞) ^ c * gaugedPointMass P φ A x s δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    unfold plainGaugedPointMass gaugedPointMass
    have hp : (2 : ℝ≥0∞) ^ plainPrecisionComplexityNat P A x δ ≤
        (2 : ℝ≥0∞) ^ c * (2 : ℝ≥0∞) ^ precisionComplexityNat P A x δ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by have := hc P x δ hδ; omega)
    calc _ ≤ ((2 : ℝ≥0∞) ^ c * (2 : ℝ≥0∞) ^ precisionComplexityNat P A x δ) *
          (φ.gaugeAt s).weight (ENNReal.ofReal δ) := by gcongr
      _ = _ := by ring
  unfold PlainGaugedPointZero
  unfold GaugedPointZero at h
  apply le_antisymm _ bot_le
  calc _ ≤ liminf (fun δ => (2 : ℝ≥0∞) ^ c * gaugedPointMass P φ A x s δ) (𝓝[>] (0 : ℝ)) :=
        liminf_le_liminf hle
    _ = (2 : ℝ≥0∞) ^ c * liminf (gaugedPointMass P φ A x s) (𝓝[>] (0 : ℝ)) :=
        ENNReal.liminf_const_mul_of_ne_top (by simp)
    _ = 0 := by rw [h, mul_zero]

/-- The plain point dimension is at most the prefix point dimension. -/
theorem plainGaugedPointDimension_le (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) : plainGaugedPointDimension P φ A x ≤ gaugedPointDimension P φ A x :=
  le_iInf fun s => le_iInf fun hs =>
    iInf_le_of_le s (iInf_le_of_le (plainGaugedPointZero_of_prefix P φ A x s hs) le_rfl)

/-- Achieving oracle for the plain convention. -/
theorem plainGaugedHausdorff_achieving [MeasurableSpace X] [BorelSpace X] (P : Presentation X) (φ : GaugeFamily) (E : Set X) :
    ∃ A : Set ℕ, (⨆ x ∈ E, plainGaugedPointDimension P φ A x) ≤ gaugedHausdorffDimension φ E := by
  obtain ⟨A, hA⟩ := gaugedHausdorff_achieving P φ E
  exact ⟨A, (iSup₂_mono fun x _ => plainGaugedPointDimension_le P φ A x).trans hA⟩

/-! ### Index order and sampling -/

theorem plainGaugedPointZero_mono_index (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (x : X) {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (hs : PlainGaugedPointZero P φ A x s) : PlainGaugedPointZero P φ A x t := by
  have hf : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ)) |>.mono_left nhdsWithin_le_nhds)
  have h := hf.eventually (φ.little_o s t hst 1 (by norm_num))
  have hm : plainGaugedPointMass P φ A x t ≤ᶠ[𝓝[>] (0 : ℝ)] plainGaugedPointMass P φ A x s := by
    filter_upwards [h] with r hr
    have hw : (φ.gaugeAt t).weight (ENNReal.ofReal r) ≤
        (φ.gaugeAt s).weight (ENNReal.ofReal r) := by simpa using hr
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  unfold PlainGaugedPointZero at hs ⊢
  exact le_antisymm ((liminf_le_liminf hm).trans_eq hs) bot_le

theorem plainGaugedPointZero_of_dimension_lt (P : Presentation X) (φ : GaugeFamily)
    (A : Set ℕ) (x : X) (t : PositiveGaugeIndex)
    (ht : plainGaugedPointDimension P φ A x < ENNReal.ofReal t.1) :
    PlainGaugedPointZero P φ A x t := by
  have hex : ∃ s : PositiveGaugeIndex, PlainGaugedPointZero P φ A x s ∧
      ENNReal.ofReal s.1 < ENNReal.ofReal t.1 := by
    by_contra! h
    exact (not_le_of_gt ht) (le_iInf fun s => le_iInf fun hs => h s hs)
  obtain ⟨s, hs, hst⟩ := hex
  apply plainGaugedPointZero_mono_index P φ A x ?_ hs
  exact lt_of_not_ge fun h => (not_le_of_gt hst) (ENNReal.ofReal_le_ofReal h)

private theorem plainPrecision_crossing (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hN : δ ≤ a N) :
    ∃ k : ℕ, N ≤ k ∧ δ ≤ a k ∧ a (k+1) < δ := by
  have hx : ∃ j : ℕ, N ≤ j ∧ a j < δ :=
    ((eventually_ge_atTop N).and (ha.eventually (eventually_lt_nhds hδ))).exists
  have hm := Nat.find_spec hx
  have hlt : N < Nat.find hx := lt_of_le_of_ne hm.1 (by
    intro he
    exact (not_lt_of_ge hN) (he ▸ hm.2))
  let k := Nat.find hx - 1
  have hk : k+1 = Nat.find hx := by dsimp [k]; omega
  have hkN : N ≤ k := by dsimp [k]; omega
  have hab : δ ≤ a k := by
    by_contra! h
    have hh : Nat.find hx ≤ k := Nat.find_min' hx ⟨hkN,h⟩
    omega
  exact ⟨k,hkN,hab,hk ▸ hm.2⟩

theorem plainPrecisionComplexityNat_antitone (P : Presentation X) (A : Set ℕ) (x : X)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    plainPrecisionComplexityNat P A x s ≤ plainPrecisionComplexityNat P A x r := by
  obtain ⟨i, hi, heq⟩ := plainPrecisionComplexityNat_attained P A x r hr
  rw [heq]
  exact Nat.sInf_le ⟨i, hi.trans_le hrs, rfl⟩

theorem plainGaugedPointZero_precisionFamily_frequently_lt
    (P : Presentation X) (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (A : Set ℕ) (x : X) (s : PositiveGaugeIndex)
    (h : PlainGaugedPointZero P φ A x s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, plainGaugedPointMass P φ A x s (α.alpha s k : ℝ) < ε := by
  obtain ⟨M,hM,hnext⟩ := α.next_cost s
  let C := ENNReal.ofReal M
  have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
  have hC' : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmall : 0 < ε / C := ENNReal.div_pos_iff.mpr ⟨hε.ne',hC'⟩
  have hz : liminf (plainGaugedPointMass P φ A x s) (𝓝[>] (0:ℝ)) < ε/C :=
    h.trans_lt hsmall
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp hnext
  apply frequently_atTop.mpr
  intro L
  let K := max L N
  have hK : 0 < (α.alpha s K : ℝ) := by exact_mod_cast α.alpha_pos s K
  have hδevent : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < (α.alpha s K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hK)] with δ hδ hδK
    exact ⟨hδ,hδK⟩
  obtain ⟨δ,hδmass,hδ,hδK⟩ := (hfreq.and_eventually hδevent).exists
  obtain ⟨k,hk,hδk,hkδ⟩ := plainPrecision_crossing
    (fun j => (α.alpha s j : ℝ)) (α.alpha_zero s) K hδ hδK.le
  refine ⟨k,(le_max_left _ _).trans hk,?_⟩
  have hcost := plainPrecisionComplexityNat_antitone P A x hδ hδk
  have hw := (φ.gaugeAt s).mono (ENNReal.ofReal_le_ofReal hkδ.le)
  have hm : C * (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s (k+1) : ℝ)) ≤
      C * (φ.gaugeAt s).weight (ENNReal.ofReal δ) := by gcongr
  have hnext' := (hN k ((le_max_right _ _).trans hk)).trans hm
  have hmass : plainGaugedPointMass P φ A x s (α.alpha s k : ℝ) ≤
      C * plainGaugedPointMass P φ A x s δ := by
    unfold plainGaugedPointMass
    calc
      _ ≤ (2 : ℝ≥0∞) ^ plainPrecisionComplexityNat P A x δ *
          (C * (φ.gaugeAt s).weight (ENNReal.ofReal δ)) :=
        by gcongr; norm_num
      _ = _ := by ac_rfl
  refine hmass.trans_lt ?_
  have hh := ENNReal.mul_lt_mul_right hC hC' hδmass
  rwa [ENNReal.mul_div_cancel hC hC'] at hh

/-! ### Program counting and sampled covers -/

/-- Descriptions of length at most `n` produce at most as many outputs as
there are programs of length at most `n`. -/
private theorem plain_card_condK_le
    (V : Map) (y : BitString) (n : Nat) (S : Finset BitString)
    (h : ∀ x ∈ S, condK V x y ≤ (n : ENat)) :
    S.card ≤ (boundedPrograms n).length := by
  classical
  have h_exists : ∀ x ∈ S, ∃ p, p.length ≤ n ∧ produces V p y x := by
    intro x hx
    exact (condK_le_iff V x y n).mp (h x hx)
  let pOf : BitString → BitString := fun x ↦
    if hx : x ∈ S then Classical.choose (h_exists x hx) else []
  have hpOf_mem :
      Set.MapsTo pOf (S : Set BitString) ((boundedPrograms n).toFinset : Set BitString) := by
    intro x hx
    have hxf : x ∈ S := by simpa using hx
    have hspec := Classical.choose_spec (h_exists x hxf)
    change pOf x ∈ (boundedPrograms n).toFinset
    rw [show pOf x = Classical.choose (h_exists x hxf) by simp [pOf, hxf]]
    rw [List.mem_toFinset]
    exact (mem_boundedPrograms_iff (Classical.choose (h_exists x hxf)) n).mpr hspec.1
  have hpOf_inj : (S : Set BitString).InjOn pOf := by
    intro x hx z hz hxz
    have hxf : x ∈ S := by simpa using hx
    have hzf : z ∈ S := by simpa using hz
    have hxspec := Classical.choose_spec (h_exists x hxf)
    have hzspec := Classical.choose_spec (h_exists z hzf)
    have hxprod : produces V (pOf x) y x := by
      rw [show pOf x = Classical.choose (h_exists x hxf) by simp [pOf, hxf]]
      exact hxspec.2
    have hzprod : produces V (pOf x) y z := by
      rw [hxz]
      rw [show pOf z = Classical.choose (h_exists z hzf) by simp [pOf, hzf]]
      exact hzspec.2
    exact Part.mem_unique hxprod hzprod
  calc
    S.card ≤ ((boundedPrograms n).toFinset).card :=
      Finset.card_le_card_of_injOn pOf hpOf_mem hpOf_inj
    _ = (boundedPrograms n).length := by
      rw [List.toFinset_card_of_nodup (boundedPrograms_nodup n)]

/-- At most `2^(m+1)` ideal-point indices have plain complexity at most `m`. -/
theorem card_le_of_oraclePlainNatComplexity_le (A : Set ℕ) (m : ℕ) (F : Finset ℕ)
    (h : ∀ i ∈ F, oraclePlainNatComplexity A i ≤ m) : F.card ≤ 2 ^ (m + 1) := by
  classical
  have hinj : Set.InjOn natBits (F : Set ℕ) := fun a _ b _ hab => natBits_injective hab
  have hcard : (F.image natBits).card = F.card := Finset.card_image_of_injOn hinj
  have hS : ∀ y ∈ F.image natBits,
      condK (oraclePlainMachine A) y [] ≤ (m : ENat) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rw [← oraclePlainComplexity_coe]
    exact_mod_cast h i hi
  have := plain_card_condK_le (oraclePlainMachine A) [] m _ hS
  rw [hcard] at this
  exact this.trans (length_boundedPrograms_le m)

/-- An ideal ball is selected at a sampled radius when its centre's plain
complexity meets the gauge mass threshold. -/
def plainSampleBall (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s : PositiveGaugeIndex) (r : ℝ) (i : ℕ) : Set X := by
  classical
  exact if (2 : ℝ≥0∞) ^ oraclePlainNatComplexity A i *
      (φ.gaugeAt s).weight (ENNReal.ofReal r) ≤ 1 then
    Metric.eball (P.ι i) (ENNReal.ofReal r) else ∅

theorem plainSampleBall_ediam_le (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s : PositiveGaugeIndex) (r : ℝ) (i : ℕ) :
    ediam (plainSampleBall P φ A s r i) ≤ ENNReal.ofReal (2*r) := by
  classical
  unfold plainSampleBall
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ENNReal.ofReal_ofNat]
  split
  · exact Metric.ediam_eball_le
  · rw [ediam_empty]
    exact bot_le

theorem mem_plainSampleBall_of_mass_le (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s : PositiveGaugeIndex) {r : ℝ} (hr : 0 < r) (x : X)
    (h : plainGaugedPointMass P φ A x s r ≤ 1) :
    ∃ i, x ∈ plainSampleBall P φ A s r i := by
  classical
  obtain ⟨i, hi, heq⟩ := plainPrecisionComplexityNat_attained P A x r hr
  unfold plainGaugedPointMass at h
  rw [heq] at h
  refine ⟨i,?_⟩
  rw [plainSampleBall, ite_eq_left h]
  change edist x (P.ι i) < ENNReal.ofReal r
  rw [edist_dist, dist_comm]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hi

/-- Program counting bounds the total actual-diameter cost at one sampled
radius by twice the doubled target weight divided by the sample weight. -/
theorem plainSampleBall_tsum_le (P : Presentation X) (φ : GaugeFamily) (A : Set ℕ)
    (s t : PositiveGaugeIndex) {r : ℝ} (_hr : 0 < r) :
    (∑' i, (φ.gaugeAt t).weight (ediam (plainSampleBall P φ A s r i))) ≤
      2 * ((φ.gaugeAt t).weight (ENNReal.ofReal (2*r)) /
        (φ.gaugeAt s).weight (ENNReal.ofReal r)) := by
  classical
  let a := (φ.gaugeAt s).weight (ENNReal.ofReal r)
  let b := (φ.gaugeAt t).weight (ENNReal.ofReal (2*r))
  let sel : ℕ → Prop := fun i => (2 : ℝ≥0∞) ^ oraclePlainNatComplexity A i * a ≤ 1
  have hterm (i : ℕ) : (φ.gaugeAt t).weight (ediam (plainSampleBall P φ A s r i)) ≤
      if sel i then b else 0 := by
    by_cases h : sel i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact (φ.gaugeAt t).mono (plainSampleBall_ediam_le P φ A s r i)
    · have he : plainSampleBall P φ A s r i = ∅ := by
        simp only [plainSampleBall]
        exact ite_eq_right_of_eq_false _ _ (eq_false h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), he, ediam_empty, (φ.gaugeAt t).zero]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let G := F.filter sel
  have hsum : (∑ i ∈ F, (φ.gaugeAt t).weight (ediam (plainSampleBall P φ A s r i))) ≤
      (G.card : ℝ≥0∞) * b := by
    calc _ ≤ ∑ i ∈ F, (if sel i then b else 0) := Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ i ∈ G, b := (Finset.sum_filter _ _).symm
      _ = (G.card : ℝ≥0∞) * b := by rw [Finset.sum_const, nsmul_eq_mul]
  refine hsum.trans ?_
  rcases G.eq_empty_or_nonempty with hG | hG
  · rw [hG, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact bot_le
  obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup G hG (fun i => oraclePlainNatComplexity A i)
  set m := G.sup (fun i => oraclePlainNatComplexity A i)
  have hcard : G.card ≤ 2 ^ (m + 1) :=
    card_le_of_oraclePlainNatComplexity_le A m G fun i hi =>
      Finset.le_sup (f := fun i => oraclePlainNatComplexity A i) hi
  have hsel : (2 : ℝ≥0∞) ^ m * a ≤ 1 := by
    rw [hjm]
    exact (Finset.mem_filter.mp hj).2
  have hpow : (2 : ℝ≥0∞) ^ m ≤ a⁻¹ := ENNReal.le_inv_iff_mul_le.mpr hsel
  have hcardR : (G.card : ℝ≥0∞) ≤ 2 * (2 : ℝ≥0∞) ^ m := by
    calc (G.card : ℝ≥0∞) ≤ ((2 ^ (m + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard
      _ = 2 * (2 : ℝ≥0∞) ^ m := by push_cast; ring
  calc (G.card : ℝ≥0∞) * b ≤ (2 * (2 : ℝ≥0∞) ^ m) * b := by gcongr
    _ ≤ (2 * a⁻¹) * b := by gcongr
    _ = 2 * (b / a) := by rw [div_eq_mul_inv]; ring

private theorem plain_sample_ratio_tsum_ne_top (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) {s t : PositiveGaugeIndex} (hst : s.1 < t.1) :
    (∑' k, (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
      (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ))) ≠ ⊤ := by
  have hs := hα s t hst
  have hEq (k : ℕ) :
      ENNReal.ofReal (((φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ)))).toReal /
          ((φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ))).toReal) =
        (φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
          (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ)) := by
    rw [← ENNReal.toReal_div]
    apply ENNReal.ofReal_toReal
    have hpos : 0 < (α.alpha s k : ℝ) := by exact_mod_cast α.alpha_pos s k
    have h₁ := (φ.gaugeAt s).pos_finite _ (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_lt_top
    have h₂ := (φ.gaugeAt t).pos_finite _
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*(α.alpha s k : ℝ))) ENNReal.ofReal_lt_top
    exact ENNReal.div_ne_top h₂.2.ne h₁.1.ne'
  exact (tsum_congr hEq) ▸ hs.tsum_ofReal_ne_top

private theorem plain_sample_tail_le (P : Presentation X) (φ : GaugeFamily)
    (α : PaperPrecisionFamily φ) (A : Set ℕ) (s t : PositiveGaugeIndex) (n : ℕ) :
    (∑' p : ℕ × ℕ, (φ.gaugeAt t).weight
      (ediam (plainSampleBall P φ A s (α.alpha s (p.1+n) : ℝ) p.2))) ≤
      ∑' k : ℕ, 2 * ((φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s (k+n) : ℝ))) /
        (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s (k+n) : ℝ))) := by
  let F (p : ℕ × ℕ) := (φ.gaugeAt t).weight
    (ediam (plainSampleBall P φ A s (α.alpha s (p.1+n) : ℝ) p.2))
  change (∑' p, F p) ≤ _
  rw [ENNReal.tsum_prod' (f := F)]
  refine ENNReal.tsum_le_tsum ?_
  intro k
  let q : ℝ := α.alpha s (k+n)
  have hk : 0 < q := Rat.cast_pos.mpr (α.alpha_pos s (k+n))
  change (∑' i : ℕ, (φ.gaugeAt t).weight (ediam (plainSampleBall P φ A s q i))) ≤
    2 * ((φ.gaugeAt t).weight (ENNReal.ofReal (2*q)) /
      (φ.gaugeAt s).weight (ENNReal.ofReal q))
  exact plainSampleBall_tsum_le (X := X) P φ A s t (r := q) hk

theorem plainGaugedHausdorffMeasure_zero_of_sampled_mass [MeasurableSpace X] [BorelSpace X]
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (A : Set ℕ) (E : Set X)
    {s t : PositiveGaugeIndex} (hst : s.1 < t.1)
    (h : ∀ x ∈ E, ∃ᶠ k : ℕ in atTop, plainGaugedPointMass P φ A x s (α.alpha s k : ℝ) ≤ 1) :
    gaugedHausdorffMeasure φ t E = 0 := by
  let w (k : ℕ) :=
    2 * ((φ.gaugeAt t).weight (ENNReal.ofReal (2*(α.alpha s k : ℝ))) /
      (φ.gaugeAt s).weight (ENNReal.ofReal (α.alpha s k : ℝ)))
  let U (n : ℕ) (p : ℕ × ℕ) :=
    plainSampleBall P φ A s (α.alpha s (p.1+n) : ℝ) p.2
  let r (n : ℕ) := ⨆ k : ℕ, ENNReal.ofReal (2*(α.alpha s (k+n) : ℝ))
  have hR : Tendsto (fun k : ℕ => ENNReal.ofReal (2*(α.alpha s k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal ((α.alpha_zero s).const_mul 2))
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim,?_⟩
    intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hR.eventually (gt_mem_nhds hc))
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (iSup_le fun k : ℕ => ?_).trans_lt hcb
    exact (hN (k+n) (hn.trans (Nat.le_add_left n k))).le
  have hdiam (n : ℕ) (p : ℕ × ℕ) : ediam (U n p) ≤ r n :=
    (plainSampleBall_ediam_le P φ A s _ _).trans
      (le_iSup (fun k : ℕ => ENNReal.ofReal (2*(α.alpha s (k+n) : ℝ))) p.1)
  have hcover (n : ℕ) : E ⊆ ⋃ p, U n p := by
    intro x hx
    obtain ⟨k,hk,hn⟩ := ((h x hx).and_eventually (eventually_ge_atTop n)).exists
    obtain ⟨i,hi⟩ := mem_plainSampleBall_of_mass_le P φ A s
      (by exact_mod_cast α.alpha_pos s k) x hk
    refine Set.mem_iUnion.mpr ⟨(k-n,i),?_⟩
    simpa only [U, Nat.sub_add_cancel hn] using hi
  have hcost (n : ℕ) :
      (∑' p, (φ.gaugeAt t).weight (ediam (U n p))) ≤ ∑' k, w (k+n) :=
    plain_sample_tail_le P φ α A s t n
  have hfin : (∑' k, w k) ≠ ⊤ := by
    simp only [w]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) (plain_sample_ratio_tsum_ne_top φ α hα hst)
  have htail : Tendsto (fun n : ℕ => ∑' k, w (k+n)) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add w hfin
  have hlim : Tendsto (fun n : ℕ => ∑' p, (φ.gaugeAt t).weight (ediam (U n p))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall (fun _ => bot_le)) (Eventually.of_forall hcost)
  apply le_antisymm ?_ bot_le
  exact (Measure.mkMetric_le_liminf_tsum E r hr U (Eventually.of_forall hdiam)
    (Eventually.of_forall hcover) _).trans_eq hlim.liminf_eq

/-! ### The theorem -/

variable [MeasurableSpace X] [BorelSpace X]

/-- For every oracle, the gauged Hausdorff dimension is at most the
supremum of the plain lower gauged point dimensions. -/
theorem plainGaugedHausdorff_le_sup_of_radiusCompatible
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (A : Set ℕ) (E : Set X) :
    gaugedHausdorffDimension φ E ≤ ⨆ x ∈ E, plainGaugedPointDimension P φ A x := by
  by_contra! h
  obtain ⟨t,ht,hsupt,hHaus⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨s,hs,hsup,hst⟩ := ENNReal.lt_iff_exists_real_btwn.mp hsupt
  have hspos : 0 < s := ENNReal.ofReal_pos.mp (bot_lt_of_lt hsup)
  have hst' : s < t := lt_of_not_ge fun hab =>
    (not_le_of_gt hst) (ENNReal.ofReal_le_ofReal hab)
  let si : PositiveGaugeIndex := ⟨s, hspos⟩
  let ti : PositiveGaugeIndex := ⟨t, hspos.trans hst'⟩
  have hsample (x : X) (hx : x ∈ E) :
      ∃ᶠ k : ℕ in Filter.atTop, plainGaugedPointMass P φ A x si (α.alpha si k : ℝ) ≤ 1 := by
    have hk : plainGaugedPointDimension P φ A x ≤ ⨆ x ∈ E, plainGaugedPointDimension P φ A x :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    have hz := plainGaugedPointZero_of_dimension_lt P φ A x si (hk.trans_lt hsup)
    exact (plainGaugedPointZero_precisionFamily_frequently_lt P φ α A x si hz zero_lt_one).mono
      fun _ hm => hm.le
  have hz := plainGaugedHausdorffMeasure_zero_of_sampled_mass P φ α hα A E
    (s := si) (t := ti) hst' hsample
  exact (not_le_of_gt hHaus) (gaugedHausdorffDimension_le_of_zero φ E ti hz)

/-- **Lutz–Lutz–Mayordomo (2023), Theorem 4.1, plain complexity**, with the
radius-compatibility repair: the gauged Hausdorff dimension is
the minimum over oracles of the supremum of plain lower gauged point
dimensions, and the minimum is attained. -/
theorem plainGaugedHausdorff_pointToSet_of_radiusCompatible
    (P : Presentation X) (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    (hα : RadiusCompatible φ α) (E : Set X) :
    (gaugedHausdorffDimension φ E = ⨅ A : Set ℕ, ⨆ x ∈ E, plainGaugedPointDimension P φ A x) ∧
      ∃ A : Set ℕ, (⨆ x ∈ E, plainGaugedPointDimension P φ A x) = gaugedHausdorffDimension φ E := by
  have hl := fun A => plainGaugedHausdorff_le_sup_of_radiusCompatible P φ α hα A E
  obtain ⟨A,ha⟩ := plainGaugedHausdorff_achieving P φ E
  exact ⟨(le_iInf hl).antisymm ((iInf_le _ A).trans ha), A, ha.antisymm (hl A)⟩

noncomputable local instance plainGaugedDecoratedMeasurableSpace :
    MeasurableSpace EffectiveDimension.DecoratedBinaryTree.Space :=
  borel _
local instance plainGaugedDecoratedBorelSpace :
    BorelSpace EffectiveDimension.DecoratedBinaryTree.Space := ⟨rfl⟩

/-- The radius-compatibility repair is needed in the plain convention too:
on the decorated binary tree, with a gauge family that has a precision
family, every oracle's supremum of plain lower point dimensions is strictly
below the gauged Hausdorff dimension. -/
theorem decoratedTree_plainGaugedHausdorff_counterexample :
    HasPrecisionFamily exponentialGauge ∧
      (∀ A : Set ℕ,
        (⨆ x ∈ Set.range EffectiveDimension.DecoratedBinaryTree.leaf,
          plainGaugedPointDimension EffectiveDimension.DecoratedBinaryTree.presentation
            exponentialGauge A x)
        < gaugedHausdorffDimension exponentialGauge
          (Set.range EffectiveDimension.DecoratedBinaryTree.leaf)) := by
  obtain ⟨hfam, hlt⟩ := decoratedTree_gaugedHausdorff_counterexample
  exact ⟨hfam, fun A => (iSup₂_mono fun x _ =>
    plainGaugedPointDimension_le _ _ A x).trans_lt (hlt A)⟩

end

end Kolmogorov.PointToSet
