/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullSelectedTealInformation
import EffectiveDimension.Distance.FiedlerStullFullDimensionPairs
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Exact rates on selected teal intervals

Fiedler–Stull (2309.11701), Lemma 28 and Observation 29.
The exact equality at saturation fails on genuine selected real intervals.
-/

namespace Kolmogorov.PointToSet

open Set Kolmogorov Filter MeasureTheory
open scoped ENNReal Computability Topology
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- Fiedler–Stull (2309.11701), Lemma 28 at the printed strength
whenever the requested rate is strictly below one. In particular this
covers every positive tolerance when the algebraic rate is at most one. -/
theorem fs2309_lemma28_below_saturation (A : Set ℕ) (y : PlanePoint)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (hlo : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hhi : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    let ρ := d*(2*D-d-1)/(D^2+D-D*d-1)
    ∀ ε : ℝ, 0 < ε → ρ - ε < 1 → ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
      FS2309SelectedTeal f d D a b →
      min 1 (ρ - ε) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y ⌈b⌉₊ ⌈a⌉₊ : ℝ)/(b-a) := by
  intro f ρ ε hε hbelow
  let δ := min 1 ρ - (ρ-ε)
  have hδ : 0 < δ := sub_pos.mpr (lt_min hbelow (by linarith))
  obtain ⟨R, hR⟩ := fs2309_lemma28_eventual A y hd hdD hD hlo hhi δ hδ
  refine ⟨R, fun a b hb hs => ?_⟩
  have h := hR a b hb hs
  change min 1 ρ - δ ≤ _ at h
  rw [min_eq_right hbelow.le]
  dsimp only [δ] at h
  linarith only [h]

/-- Fiedler–Stull (2309.11701), Lemma 28: at strict algebraic
saturation the interpolated profile (not the conditional complexity)
has exactly unit gain on every sufficiently late selected interval.
The teal baseline rules out the tilted crossing. -/
theorem fs2309_lemma28_strict_saturation_profile (A : Set ℕ) (y : PlanePoint)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (hlo : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hhi : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D)
    (hρ : 1 < d*(2*D-d-1)/(D^2+D-D*d-1)) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
      FS2309SelectedTeal f d D a b → f b-f a = b-a := by
  intro f
  let c := fiedlerStullC d D
  let p := 2*D-d-1
  have hp : 0 < p := by dsimp [p]; linarith
  have hDpos : 0 < D := by linarith
  have hc1 : c < 1 := fiedlerStullC_lt_one hd hdD
  have hden : 0 < D*(1-c) := mul_pos hDpos (by linarith)
  have hg : 1 < fiedlerStullGrowth d D c := by
    rw [show c = fiedlerStullC d D from rfl, fiedlerStullGrowth_C hd hdD]
    exact hρ
  unfold fiedlerStullGrowth at hg
  have hh := (lt_div_iff₀ hden).mp hg
  have hH : D-d < p*c := by
    dsimp only [p]
    nlinarith only [hh]
  let κ := (p*c-(D-d))/(2*p)
  have hκ : 0 < κ := div_pos (sub_pos.mpr hH) (by positivity)
  have hκeq : p*κ = (p*c-(D-d))/2 := by
    dsimp only [κ]
    field_simp [hp.ne']
  have hstrict : D-d < p*(c-κ) := by nlinarith only [hκeq,hH]
  obtain ⟨R,hR⟩ := fs2309_lemma26 A y hd hdD hD hlo hhi κ hκ
  refine ⟨R,fun a b hb hs => ?_⟩
  have hbpos : 0 < b := hs.1.trans_lt hs.2.1
  have hbound := (hR a b hb hs).1
  have hteal := (fs2309_lemma25
    (continuous_rinterpolate (pinnedDistancePrecisionProfile A y))
    hd hdD hD hs).2.1
  have he := hteal (show a ∈ Icc a b from ⟨le_rfl,hs.2.1.le⟩)
  obtain ⟨t,t',ht,ht',ha⟩ := hs.2.2.2
  rcases le_total t t' with hle | hle
  · rw [ha,max_eq_right hle]
    have h := ht'.1.2.2
    linarith only [h]
  · exfalso
    have hcross : f b = f a+(d*b-(d+1-D)*a)/D := by
      rw [ha,max_eq_left hle]
      exact ht.1.2.2
    change f b-b ≤ f a-a at he
    have hline : (d*b-(d+1-D)*a)/D ≤ b-a := by linarith only [he,hcross]
    have hl := (div_le_iff₀ hDpos).mp hline
    have hupper : p*a ≤ (D-d)*b := by
      dsimp only [p]
      nlinarith only [hl]
    have hlow := mul_le_mul_of_nonneg_left hbound hp.le
    have hs' := mul_lt_mul_of_pos_right hstrict hbpos
    nlinarith only [hlow,hupper,hs']

private theorem profile_center_le (A : Set ℕ) (y : PlanePoint) (r i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i) y < dyadicRadius r) :
    pinnedDistancePrecisionProfile A y r ≤ (oracleNatComplexity A i : ℝ) := by
  have h : precisionComplexity (euclideanPresentation 2) A y (dyadicRadius r) ≤
      (oracleNatComplexity A i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hn : precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) ≤
      oracleNatComplexity A i := by
    simpa only [precisionComplexityNat, ENat.toNat_natCast] using
      ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
  change (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius r) : ℝ) ≤ _
  exact_mod_cast hn

-- A continuous baseline with a crossing before the midpoint, and
-- no crossing beyond it, has a greatest crossing, at least one.
private theorem baseline_crossing {g : ℝ → ℝ} (hg : Continuous g)
    {v b : ℝ} (hb : 2 < b) (hstart : g 1 < v)
    (hupper : ∀ s : ℝ, b/2 ≤ s → s < b → v < g s) :
    ∃ t, 1 ≤ t ∧ IsGreatest {s : ℝ | 0 ≤ s ∧ s < b ∧ v = g s} t := by
  have hhalf : b/2 < b := by linarith
  let K : Set ℝ := Icc 0 (b/2) ∩ {s : ℝ | v = g s}
  have hclosed : IsClosed K :=
    isClosed_Icc.inter (isClosed_eq continuous_const hg)
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hclosed (fun _ hs => hs.1)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc
    (show (1 : ℝ) ≤ b/2 by linarith) hg.continuousOn
    (show v ∈ Icc (g 1) (g (b/2)) from ⟨hstart.le,(hupper _ le_rfl hhalf).le⟩)
  have hmem : s ∈ K := ⟨⟨by linarith [hs.1],hs.2⟩,he.symm⟩
  have hset : {s : ℝ | 0 ≤ s ∧ s < b ∧ v = g s} = K := by
    ext u
    constructor
    · rintro ⟨hu0,hub,heq⟩
      have hu : u ≤ b/2 := by
        by_contra! hn
        exact (hupper u hn.le hub).ne heq
      exact ⟨⟨hu0,hu⟩,heq⟩
    · rintro ⟨hu,heq⟩
      exact ⟨hu.1,hu.2.trans_lt hhalf,heq⟩
  rw [hset]
  obtain ⟨t,ht,hm⟩ := hK.exists_isMaxOn ⟨s,hmem⟩
    (continuous_id : Continuous (fun s : ℝ => s)).continuousOn
  exact ⟨t,hs.1.trans (hm hmem),ht,fun _ hu => hm hu⟩

private theorem select_at_drop {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ}
    (hb : 2 < b) (hstart : f 1 < f b-b)
    (hupper : ∀ u : ℝ, b/2 ≤ u → u < b → f b-b < f u-u) :
    ∃ a, 1 ≤ a ∧ FS2309SelectedTeal f 2 2 a b ∧ f b-f a = b-a := by
  obtain ⟨t',ht'1,ht'⟩ := baseline_crossing (hf.sub continuous_id) hb
    (show f 1-1 < f b-b by linarith) hupper
  obtain ⟨t,ht1,ht⟩ := baseline_crossing
    (g := fun u => f u-u/2) (by fun_prop) hb
    (show f 1-1/2 < f b-b by linarith)
    (fun u hu hub => by have h := hupper u hu hub; linarith)
  have hunit : IsGreatest {u : ℝ | 0 ≤ u ∧ u < b ∧ f b = f u + (b-u)} t' := by
    convert ht' using 1
    ext u
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, id_eq]
    constructor
    · rintro ⟨h0,hb,he⟩
      exact ⟨h0,hb,by linarith⟩
    · rintro ⟨h0,hb,he⟩
      exact ⟨h0,hb,by linarith⟩
  have htilt : IsGreatest {u : ℝ | 0 ≤ u ∧ u < b ∧
      f b = f u + (2*b-(2+1-2)*u)/2} t := by
    convert ht using 1
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0,hb,he⟩
      exact ⟨h0,hb,by linarith⟩
    · rintro ⟨h0,hb,he⟩
      exact ⟨h0,hb,by linarith⟩
  let a := max t t'
  have ha : 1 ≤ a := ht1.trans (le_max_left _ _)
  have hs : FS2309SelectedTeal f 2 2 a b := by
    refine ⟨by linarith, max_lt htilt.1.2.1 hunit.1.2.1, ?_,t,t',htilt,hunit,rfl⟩
    intro u hu hub hy
    have hh := hy (show b ∈ Icc u b from ⟨hub.le,le_rfl⟩)
    exact (not_le_of_gt (hupper u hu hub)) hh
  have h25 := fs2309_lemma25 hf (by norm_num : (1 : ℝ) < 2) le_rfl le_rfl hs
  have hend := h25.2.1 (show a ∈ Icc a b from ⟨le_rfl,hs.2.1.le⟩)
  change f b-b ≤ f a-a at hend
  have hle : t ≤ t' := by
    by_contra! hn
    have he : a = t := max_eq_left hn.le
    have heq := htilt.1.2.2
    rw [he] at hend ha
    linarith
  refine ⟨a,ha,hs,?_⟩
  have he : a = t' := max_eq_right hle
  rw [he]
  have h := hunit.1.2.2
  linarith


-- Prefix-free Kraft mass implies an eventually unbounded additive
-- excess over the ambient linear rate for almost every point.
private theorem ae_precision_excess (A : Set ℕ) (C : ℕ) :
    ∀ᵐ z ∂(volume : Measure PlanePoint), ∃ M : ℕ, ∀ r : ℕ, M ≤ r →
      2*r+C < precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) := by
  let P := euclideanPresentation 2
  let K := oracleNatComplexity A
  let U (i : ℕ) := Metric.ball (P.ι i) (dyadicRadius ((K i-C)/2))
  let W := (volume : Measure PlanePoint) (Metric.ball 0 1)
  let w : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hrad (r : ℕ) : ENNReal.ofReal (dyadicRadius r) = w^r := by
    unfold dyadicRadius
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num [w]
  have hvol (z : PlanePoint) (r : ℕ) :
      (volume : Measure PlanePoint) (Metric.ball z (dyadicRadius r)) = W*w^(2*r) := by
    simp only [W, EuclideanSpace.volume_ball_fin_two, hrad,
      ENNReal.ofReal_one, one_pow, one_mul, ← pow_mul]
    rw [Nat.mul_comm r 2, mul_comm]
  have hcanc : (2 : ℝ≥0∞)^(C+1) * w^(C+1) = 1 := by
    dsimp only [w]
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hmass (i : ℕ) : (volume : Measure PlanePoint) (U i) ≤
      (W*(2 : ℝ≥0∞)^(C+1))*w^(K i) := by
    let n := (K i-C)/2
    have hi : K i ≤ 2*n+(C+1) := by dsimp [n]; omega
    have hp := ENNReal.ofReal_le_ofReal (dyadicRadius_antitone hi)
    rw [hrad,hrad] at hp
    change volume (Metric.ball (P.ι i) (dyadicRadius n)) ≤ _
    rw [hvol]
    calc
      W*w^(2*n) = W*(w^(2*n)*((2 : ℝ≥0∞)^(C+1)*w^(C+1))) := by rw [hcanc,mul_one]
      _ = (W*(2 : ℝ≥0∞)^(C+1))*w^(2*n+(C+1)) := by
        rw [show w^(2*n+(C+1)) = w^(2*n)*w^(C+1) from pow_add _ _ _]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hW : W ≠ ⊤ := measure_ball_lt_top.ne
  have hsum : (∑' i, (volume : Measure PlanePoint) (U i)) ≠ ⊤ := by
    have hfin : W*(2 : ℝ≥0∞)^(C+1) ≠ ⊤ := ENNReal.mul_ne_top hW (by finiteness)
    apply ne_top_of_le_ne_top hfin
    calc
      _ ≤ ∑' i, (W*(2 : ℝ≥0∞)^(C+1))*w^(K i) := ENNReal.tsum_le_tsum hmass
      _ = (W*(2 : ℝ≥0∞)^(C+1))*(∑' i, w^(K i)) := ENNReal.tsum_mul_left
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (oracle_kraft A)
            (show 0 ≤ W*(2 : ℝ≥0∞)^(C+1) by positivity)
  have hnull := measure_limsup_atTop_eq_zero hsum
  have hae := measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hae, euclidean_ae_full_relative_dimension 2 A] with z hz hdim
  have hn : ¬ ∃ᶠ i in atTop, z ∈ U i := by
    rwa [← mem_limsup_iff_frequently_mem]
  rw [Filter.not_frequently] at hn
  obtain ⟨I,hI⟩ := eventually_atTop.mp hn
  let B := (Finset.range I).sup K
  have hdim' : ENNReal.ofReal 1 < (staticPointDimensions P A z).1 := by
    change ENNReal.ofReal 1 < (staticPointDimensions (euclideanPresentation 2) A z).1
    rw [hdim]
    norm_num
  obtain ⟨M,hM⟩ := pinnedDyadicEventually_of_dimension_gt P A z hdim'
  refine ⟨max M (B+1),fun r hr => ?_⟩
  by_contra! hb
  obtain ⟨i,hi,he⟩ := staticPointDimensions_attained P A z (dyadicRadius r) (dyadicRadius_pos _)
  have heq : precisionComplexityNat P A z (dyadicRadius r) = K i := by
    simp [precisionComplexityNat,he,K]
  have hKi : K i ≤ 2*r+C := by
    change precisionComplexityNat P A z (dyadicRadius r) ≤ _ at hb
    rwa [heq] at hb
  have hu : z ∈ U i := by
    change dist z (P.ι i) < dyadicRadius ((K i-C)/2)
    rw [dist_comm]
    exact hi.trans_le (dyadicRadius_antitone (by omega))
  have hiI : i < I := by
    by_contra! hn
    exact hI i hn hu
  have hiB : K i ≤ B := Finset.le_sup (f := K) (Finset.mem_range.mpr hiI)
  have hlow := hM r ((le_max_left _ _).trans hr)
  rw [heq] at hlow
  have hrB : B+1 ≤ r := (le_max_right _ _).trans hr
  have hKr : r ≤ K i := by
    exact_mod_cast (show (r : ℝ) ≤ (K i : ℝ) by linarith)
  omega

-- Away from the countably many rational-center spheres, every finite
-- prefix of the integer precision profile is locally constant.
private theorem profile_locally_constant (A : Set ℕ) (z : PlanePoint)
    (hz : ∀ r i : ℕ, dist ((euclideanPresentation 2).ι i) z ≠ dyadicRadius r)
    (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ y ∈ Metric.ball z η, ∀ r : ℕ, r ≤ m →
      pinnedDistancePrecisionProfile A y r = pinnedDistancePrecisionProfile A z r := by
  classical
  let P := euclideanPresentation 2
  let F (y : PlanePoint) (r : ℕ) := precisionComplexityNat P A y (dyadicRadius r)
  have hstable (r : ℕ) : ∀ᶠ y in 𝓝 z, F y r = F z r := by
    let S := {i : ℕ | oracleNatComplexity A i ≤ F z r}
    have hS : S.Finite := oracle_kraft_finite_sublevels A (F z r)
    let T := hS.toFinset
    have hpoint (i : ℕ) : ∀ᶠ y in 𝓝 z,
        (dist (P.ι i) y < dyadicRadius r) ↔ (dist (P.ι i) z < dyadicRadius r) := by
      by_cases h : dist (P.ι i) z < dyadicRadius r
      · have hopen : IsOpen {y : PlanePoint | dist (P.ι i) y < dyadicRadius r} :=
          isOpen_lt (continuous_const.dist continuous_id) continuous_const
        have he : {y : PlanePoint | dist (P.ι i) y < dyadicRadius r} ∈ 𝓝 z :=
          hopen.mem_nhds h
        filter_upwards [he] with y hy
        exact iff_of_true hy h
      · have hh : dyadicRadius r < dist (P.ι i) z :=
          lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hz r i))
        have hopen : IsOpen {y : PlanePoint | dyadicRadius r < dist (P.ι i) y} :=
          isOpen_lt continuous_const (continuous_const.dist continuous_id)
        have he : {y : PlanePoint | dyadicRadius r < dist (P.ι i) y} ∈ 𝓝 z :=
          hopen.mem_nhds hh
        filter_upwards [he] with y hy
        exact iff_of_false (not_lt_of_gt hy) h
    have hfin : ∀ᶠ y in 𝓝 z, ∀ i ∈ T,
        (dist (P.ι i) y < dyadicRadius r) ↔ (dist (P.ι i) z < dyadicRadius r) := by
      rw [Filter.eventually_all_finset]
      exact fun i _ => hpoint i
    filter_upwards [hfin] with y hy
    obtain ⟨i,hi,he⟩ := staticPointDimensions_attained P A z (dyadicRadius r) (dyadicRadius_pos _)
    have heq : F z r = oracleNatComplexity A i := by simp [F,precisionComplexityNat,he]
    have hiT : i ∈ T := hS.mem_toFinset.mpr (show oracleNatComplexity A i ≤ F z r by rw [heq])
    have hle := profile_center_le A y r i ((hy i hiT).mpr hi)
    change (F y r : ℝ) ≤ oracleNatComplexity A i at hle
    have hle' : F y r ≤ F z r := by rw [heq]; exact_mod_cast hle
    obtain ⟨j,hj,hj'⟩ := staticPointDimensions_attained P A y (dyadicRadius r) (dyadicRadius_pos _)
    have hjq : F y r = oracleNatComplexity A j := by simp [F,precisionComplexityNat,hj']
    have hjT : j ∈ T := hS.mem_toFinset.mpr (show oracleNatComplexity A j ≤ F z r by rwa [← hjq])
    have hge := profile_center_le A z r j ((hy j hjT).mp hj)
    change (F z r : ℝ) ≤ oracleNatComplexity A j at hge
    have hge' : F z r ≤ F y r := by rw [hjq]; exact_mod_cast hge
    exact le_antisymm hle' hge'
  have hfin : ∀ᶠ y in 𝓝 z, ∀ r ∈ Finset.range (m+1), F y r = F z r := by
    rw [Filter.eventually_all_finset]
    exact fun r _ => hstable r
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hfin
  refine ⟨η,hη,fun y hy r hr => ?_⟩
  exact congrArg (fun n : ℕ => (n : ℝ)) (hball hy r (Finset.mem_range.mpr (by omega)))

private theorem missing_level (F : ℕ → ℕ) (C M : ℕ)
    (h : ∀ k : ℕ, M ≤ k → 2*k+C+5 < F k) :
    ∃ L : ℕ, C < L ∧ L ≤ M+C+2 ∧ ∀ k : ℕ, F k ≠ k+L := by
  classical
  let S := Finset.Icc (C+1) (M+C+2)
  let T := (Finset.range (M+1)).image (fun k => F k-k)
  have hS : S.card = M+2 := by simp [S,Nat.card_Icc]; omega
  have hT : T.card ≤ M+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hn : ¬ S ⊆ T := by
    intro hh
    have hh' := Finset.card_le_card hh
    omega
  obtain ⟨L,hLS,hLT⟩ := Finset.not_subset.mp hn
  have hL := Finset.mem_Icc.mp hLS
  refine ⟨L,by omega,hL.2,fun k hk => ?_⟩
  by_cases hkM : k ≤ M
  · apply hLT
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),by omega⟩
  · have hh := h k (by omega)
    omega

private theorem integer_profile_witness :
    ∃ (A : Set ℕ) (x : PlanePoint), ∀ R : ℕ,
      ∃ (y : PlanePoint) (b : ℕ) (a : ℝ), FS2309FullPair A x y ∧
        R ≤ b ∧ 1 ≤ a ∧
        FS2309SelectedTeal (rinterpolate (pinnedDistancePrecisionProfile A y)) 2 2 a b ∧
        ∀ K : ℕ, (K : ℝ) ≠ (b : ℝ)-a := by
  classical
  obtain ⟨A,x,hpair⟩ := fs2309_fullPair_every_ball
  let P := euclideanPresentation 2
  let C := oracleNatComplexity A 0
  have hball : 0 < (volume : Measure PlanePoint) (Metric.ball (P.ι 0) (dyadicRadius 1)) :=
    Metric.measure_ball_pos _ _ (dyadicRadius_pos _)
  have hsphere : ∀ᵐ z ∂(volume : Measure PlanePoint),
      ∀ r i : ℕ, dist (P.ι i) z ≠ dyadicRadius r := by
    apply ae_all_iff.mpr
    intro r
    apply ae_all_iff.mpr
    intro i
    have hnull := Measure.addHaar_sphere_of_ne_zero (volume : Measure PlanePoint)
      (P.ι i) (dyadicRadius_pos r).ne'
    have hh := measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [hh] with z hz
    intro he
    apply hz
    exact Metric.mem_sphere.mpr (by rwa [dist_comm])
  have hae : ∀ᵐ z ∂((volume : Measure PlanePoint).restrict (Metric.ball (P.ι 0) (dyadicRadius 1))),
      (∃ M : ℕ, ∀ r : ℕ, M ≤ r → 2*r+(C+5) < precisionComplexityNat P A z (dyadicRadius r)) ∧
      (∀ r i : ℕ, dist (P.ι i) z ≠ dyadicRadius r) :=
    ae_restrict_of_ae ((ae_precision_excess A (C+5)).and hsphere)
  obtain ⟨z,hz,hhigh,hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hball.ne' hae
  obtain ⟨M,hM⟩ := hhigh
  let F (r : ℕ) := precisionComplexityNat P A z (dyadicRadius r)
  have hM' (r : ℕ) (hr : M ≤ r) : 2*r+C+5 < F r := by
    have hh := hM r hr
    change 2*r+(C+5) < F r at hh
    omega
  obtain ⟨L,hLC,hLmax,hL⟩ := missing_level F C M hM'
  have hF1 : pinnedDistancePrecisionProfile A z 1 ≤ C := by
    apply profile_center_le A z 1 0
    rw [dist_comm]
    exact Metric.mem_ball.mp hz
  refine ⟨A,x,fun R => ?_⟩
  let m := max (2*M+4) (R+4)
  have hm : M ≤ m := by dsimp [m]; omega
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  obtain ⟨η,hη,hstable⟩ := profile_locally_constant A z hs m
  obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp P.dense z (η/2) (by positivity)
  rw [dist_comm] at hq
  let n := max (m+1) (oracleNatComplexity A q+1)
  obtain ⟨y,hy,hpy⟩ := hpair (P.ι q) (min (η/2) (dyadicRadius n))
    (lt_min (by positivity) (dyadicRadius_pos _))
  have hyq := Metric.mem_ball.mp hy
  have hyz : y ∈ Metric.ball z η := by
    apply Metric.mem_ball.mpr
    have h := dist_triangle y (P.ι q) z
    have hh := hyq.trans_le (min_le_left _ _)
    linarith
  let G (r : ℕ) := precisionComplexityNat P A y (dyadicRadius r)
  have heq (r : ℕ) (hr : r ≤ m) : G r = F r := by
    have h := hstable y hyz r hr
    change (G r : ℝ) = (F r : ℝ) at h
    exact_mod_cast h
  have hlow (r : ℕ) (hr : M ≤ r) (hr' : r ≤ m) : r+L < G r := by
    rw [heq r hr']
    have hh := hM' r hr
    omega
  have hG1 : (G 1 : ℝ) ≤ C := by
    rw [heq 1 hm1]
    exact hF1
  have hyqn : dist (P.ι q) y < dyadicRadius n := by
    rw [dist_comm]
    exact hyq.trans_le (min_le_right _ _)
  have hupper := profile_center_le A y n q hyqn
  have hGn : G n ≤ oracleNatComplexity A q := by
    change (G n : ℝ) ≤ _ at hupper
    exact_mod_cast hupper
  have hnm : m ≤ n := by dsimp [n]; omega
  have hnk : oracleNatComplexity A q < n := by dsimp [n]; omega
  have hex : ∃ b : ℕ, m ≤ b ∧ G b ≤ b+L := ⟨n,hnm,by omega⟩
  let b := Nat.find hex
  have hb : m ≤ b ∧ G b ≤ b+L := Nat.find_spec hex
  have hbgt : m < b := by
    by_contra! h
    have he : b = m := le_antisymm h hb.1
    have hh := hlow m hm le_rfl
    rw [he] at hb
    omega
  have hprev (r : ℕ) (hr : M ≤ r) (hr' : r < b) : r+L < G r := by
    by_cases h : r ≤ m
    · exact hlow r hr h
    · by_contra! hn
      exact (not_le_of_gt hr') (Nat.find_min' hex ⟨by omega,hn⟩)
  have hmon : Monotone G := fun _ _ h => euclideanPrecisionComplexityNat_scale_monotone 2 A y _ _ h
  have hstep := hmon (show b-1 ≤ b by omega)
  have hlast := hprev (b-1) (by omega) (by omega)
  have hbval : G b = b+L := by omega
  let f := rinterpolate (fun r => (G r : ℝ))
  have hf : Continuous f := continuous_rinterpolate _
  have hfb : f (b : ℝ) = (G b : ℝ) := rinterpolate_natCast _ b
  have hgb : f (b : ℝ)-(b : ℝ) = L := by
    have hh : (G b : ℝ) = (b : ℝ)+L := by exact_mod_cast hbval
    linarith
  have hbM : (M : ℝ)+1 ≤ (b : ℝ)/2 := by
    have hh : 2*M+2 ≤ b := by dsimp [m] at *; omega
    have hh' : 2*(M : ℝ)+2 ≤ b := by exact_mod_cast hh
    linarith
  have hb2 : (2 : ℝ) < b := by
    have hh : 2 < b := by dsimp [m] at *; omega
    exact_mod_cast hh
  have hstrict (u : ℝ) (hu : (M : ℝ) ≤ u) (hub : u < (b : ℝ)) :
      (L : ℝ) < f u-u := by
    let k := ⌊u⌋₊
    have hk : M ≤ k := Nat.le_floor hu
    have hku : (k : ℝ) ≤ u := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have huk : u < (k : ℝ)+1 := Nat.lt_floor_add_one _
    have hkb : k < b := by exact_mod_cast hku.trans_lt hub
    have h0 : (k : ℝ)+(L : ℝ)+1 ≤ G k := by
      have hh := hprev k hk hkb
      exact_mod_cast (show k+L+1 ≤ G k by omega)
    have h1 : (k : ℝ)+1+(L : ℝ) ≤ G (k+1) := by
      rcases lt_or_eq_of_le (show k+1 ≤ b by omega) with h | h
      · have hh := hprev (k+1) (by omega) h
        exact_mod_cast (show k+1+L ≤ G (k+1) by omega)
      · rw [h,hbval]
        have hh : (k : ℝ)+1 = b := by exact_mod_cast h
        push_cast
        linarith
    change (L : ℝ) < rinterpolate (fun r => (G r : ℝ)) u-u
    rw [rinterpolate_cell_nat _ k ⟨hku,huk.le⟩]
    have hA := mul_pos (show 0 < 1-(u-k) by linarith)
      (show 0 < (G k : ℝ)-(k+L) by linarith)
    have hB := mul_nonneg (show 0 ≤ u-k by linarith)
      (show 0 ≤ (G (k+1) : ℝ)-(k+1+L) by linarith)
    nlinarith only [hA,hB]
  have hstart : f 1 < f (b : ℝ)-(b : ℝ) := by
    have hh : f 1 = G 1 := by
      simpa only [Nat.cast_one] using (rinterpolate_natCast (fun r => (G r : ℝ)) 1)
    have hl : (C : ℝ) < L := by exact_mod_cast hLC
    linarith
  obtain ⟨a,ha,hsel,hgain⟩ := select_at_drop hf hb2 hstart
    (fun u hu hub => by rw [hgb]; exact hstrict u (by linarith) hub)
  have haM : a < M := by
    by_contra! hn
    have hh := hstrict a hn hsel.2.1
    linarith
  have hR : R ≤ b := by dsimp [m] at *; omega
  refine ⟨y,b,a,hpy,hR,ha,hsel,fun K hK => ?_⟩
  have hKleR : (K : ℝ) ≤ b := by linarith
  have hKle : K ≤ b := by exact_mod_cast hKleR
  let k := b-K
  have hak : a = (k : ℝ) := by
    change a = ((b-K : ℕ) : ℝ)
    rw [Nat.cast_sub hKle]
    linarith
  have hkM : k ≤ M := by
    have hh : (k : ℝ) ≤ M := by linarith
    exact_mod_cast hh
  have hfak : f a = (G k : ℝ) := by rw [hak]; exact rinterpolate_natCast _ _
  have hGk : G k = k+L := by
    have hh : (G k : ℝ) = (k : ℝ)+L := by linarith
    exact_mod_cast hh
  rw [heq k (hkM.trans hm)] at hGk
  exact hL k hGk

/-- Fiedler–Stull (2309.11701), Observation 29: the exact equality
fails even for the first selected interval of the partition starting at
an integer precision. The base oracle and pin are fixed, the target
can depend on the integer precision threshold, and both points have
effective lower and upper dimension two. -/
theorem fs2309_observation29_counterexample :
    ∃ (A : Set ℕ) (x : PlanePoint), ∀ R : ℕ,
      ∃ (y : PlanePoint) (b : ℕ) (a : ℝ), FS2309FullPair A x y ∧
        R ≤ b ∧ 1 ≤ a ∧
        (2 : ℝ) ≤ ((3+Real.sqrt 5)*2-1-Real.sqrt 5)/2 ∧
        FS2309SelectedTeal (rinterpolate (pinnedDistancePrecisionProfile A y)) 2 2 a b ∧
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y b ⌈a⌉₊ : ℝ)/((b : ℝ)-a) ≠ 1 := by
  obtain ⟨A,x,h⟩ := integer_profile_witness
  refine ⟨A,x,fun R => ?_⟩
  obtain ⟨y,b,a,hpair,hR,ha,hs,hnot⟩ := h R
  refine ⟨y,b,a,hpair,hR,ha,by linarith [Real.sqrt_nonneg 5],hs,?_⟩
  intro he
  have hh := (div_eq_iff (sub_pos.mpr hs.2.1).ne').mp he
  rw [one_mul] at hh
  exact hnot _ hh

end

end Kolmogorov.PointToSet
